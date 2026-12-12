//! What recovery does with a corrupt file (DESIGN.md, "Corrupt reads").
//!
//! The simulator corrupts reads at random; these tests pin the cases one
//! by one.
#![expect(clippy::disallowed_methods, reason = "test driver")]
use clank::durability::{ckpt_name, log_name, MANIFEST};
use clank::vfs::{SimVfs, VFile, Vfs};
use clank::{Database, Error, Options, Value};
use clank_durable::recovery::pick;
use std::io;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::Arc;

const BLOCK: usize = 4096;

fn open(vfs: &SimVfs) -> clank::Result<Database> {
    Database::open_with(Arc::new(vfs.clone()), Options::default())
}

fn insert(db: &Database, keys: std::ops::RangeInclusive<i64>) {
    let mut c = db.connect();
    for k in keys {
        c.execute_with("INSERT INTO t (id, a, b) VALUES (?, ?, 'x')", &[k.into(), k.into()]).unwrap();
    }
}

/// A new database with table `t` on `vfs`.
fn create(vfs: &SimVfs) -> Database {
    let db = open(vfs).unwrap();
    db.connect().execute("CREATE TABLE t (id INTEGER PRIMARY KEY, a INTEGER, b TEXT)").unwrap();
    db
}

/// The keys of `t`.
fn keys(db: &Database) -> Vec<i64> {
    let r = db.connect().query("SELECT id FROM t ORDER BY id", &[]).unwrap();
    r.rows
        .iter()
        .map(|row| match row.first() {
            Some(Value::Int(k)) => *k,
            v => panic!("bad key {v:?}"),
        })
        .collect()
}

fn read(vfs: &SimVfs, name: &str) -> Vec<u8> {
    vfs.open(name).unwrap().read_all().unwrap()
}

/// Replace the file `name` with `bytes`, durably.
fn write(vfs: &SimVfs, name: &str, bytes: &[u8]) {
    let f = vfs.create(name).unwrap();
    f.write_at(0, bytes).unwrap();
    f.sync().unwrap();
    vfs.sync_dir().unwrap();
}

/// Flip one bit at `at` in the file `name`.
fn flip(vfs: &SimVfs, name: &str, at: usize) {
    let mut b = read(vfs, name);
    b[at] ^= 1;
    write(vfs, name, &b);
}

/// The log generations in `vfs`, in order.
fn logs(vfs: &SimVfs) -> Vec<String> {
    vfs.list().unwrap().into_iter().filter(|n| n.starts_with("log.")).collect()
}

/// A `Vfs` that cannot create a checkpoint file, so every checkpoint fails.
struct NoCheckpoint(SimVfs);

impl Vfs for NoCheckpoint {
    fn lock_database(&self) -> io::Result<clank::vfs::DatabaseLock> {
        self.0.lock_database()
    }

    fn open(&self, name: &str) -> io::Result<Arc<dyn VFile>> {
        self.0.open(name)
    }
    fn create(&self, name: &str) -> io::Result<Arc<dyn VFile>> {
        if name.starts_with("ckpt.") {
            return Err(io::Error::other("no checkpoints"));
        }
        self.0.create(name)
    }
    fn exists(&self, name: &str) -> bool {
        self.0.exists(name)
    }
    fn remove(&self, name: &str) -> io::Result<()> {
        self.0.remove(name)
    }
    fn list(&self) -> io::Result<Vec<String>> {
        self.0.list()
    }
    fn sync_dir(&self) -> io::Result<()> {
        self.0.sync_dir()
    }
}

/// A one-shot bad read of a good disk.
#[derive(Clone, Copy)]
enum Fault {
    Flip(usize),
    Confirm { at: usize, eof: bool },
    Eof(usize),
    Interrupted,
    Short,
    Overcount,
    RecoverySync,
    AfterSync(PageFault),
    PartialCheckpoint,
    Length(u64),
    Omit(usize),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum PageFault {
    Read,
    Write,
}

/// With no cache frames, rebuilding two populated tables' indexes must
/// read and write pages. Fail after at least one such operation succeeded.
struct LatePage {
    file: Arc<dyn VFile>,
    armed: Arc<AtomicBool>,
    seen: AtomicBool,
    fault: PageFault,
}

impl LatePage {
    fn check(&self, op: PageFault) -> io::Result<()> {
        if self.fault == op && self.armed.load(Ordering::SeqCst) && self.seen.swap(true, Ordering::SeqCst) {
            return Err(io::Error::other("late index I/O failure"));
        }
        Ok(())
    }
}

impl VFile for LatePage {
    fn read_at(&self, off: u64, buf: &mut [u8]) -> io::Result<usize> {
        self.check(PageFault::Read)?;
        self.file.read_at(off, buf)
    }
    fn write_at(&self, off: u64, bytes: &[u8]) -> io::Result<()> {
        self.check(PageFault::Write)?;
        self.file.write_at(off, bytes)
    }
    fn sync(&self) -> io::Result<()> {
        self.file.sync()
    }
    fn len(&self) -> io::Result<u64> {
        self.file.len()
    }
}

struct BadRead {
    name: String,
    vfs: SimVfs,
    fault: Fault,
    armed: Arc<AtomicBool>,
}

struct BadFile {
    f: Arc<dyn VFile>,
    fault: Fault,
    armed: Arc<AtomicBool>,
}

impl VFile for BadFile {
    fn read_all(&self) -> io::Result<Vec<u8>> {
        panic!("recovery delegated whole-file validation to the backend");
    }

    fn read_at(&self, off: u64, buf: &mut [u8]) -> io::Result<usize> {
        if !self.armed.load(Ordering::SeqCst) {
            return self.f.read_at(off, buf);
        }
        let start = off as usize;
        match self.fault {
            Fault::PartialCheckpoint => return self.f.read_at(off, buf),
            Fault::RecoverySync => {
                assert!(buf.len() <= 16 * BLOCK, "oversized recovery read");
                return self.f.read_at(off, buf);
            },
            Fault::Eof(at) if start < at => {
                let n = buf.len().min(at - start);
                return self.f.read_at(off, &mut buf[..n]);
            },
            Fault::Confirm { at, eof } => {
                if start != at || buf.len() != BLOCK {
                    return self.f.read_at(off, buf);
                }
                self.armed.store(false, Ordering::SeqCst);
                return if eof { Ok(0) } else { self.f.read_at(off, &mut buf[..13]) };
            },
            Fault::Flip(at) => {
                let n = self.f.read_at(off, buf)?;
                if start <= at && at < start + n && self.armed.swap(false, Ordering::SeqCst) {
                    buf[at - start] ^= 1;
                }
                return Ok(n);
            },
            _ => {},
        }
        self.armed.store(false, Ordering::SeqCst);
        match self.fault {
            Fault::Eof(_) => Ok(0),
            Fault::Interrupted => Err(io::ErrorKind::Interrupted.into()),
            Fault::Short => self.f.read_at(off, &mut buf[..1]),
            Fault::Overcount => Ok(buf.len() + 1),
            Fault::AfterSync(_)
            | Fault::PartialCheckpoint
            | Fault::RecoverySync
            | Fault::Length(_)
            | Fault::Confirm { .. }
            | Fault::Flip(_)
            | Fault::Omit(_) => {
                unreachable!()
            },
        }
    }
    fn write_at(&self, off: u64, data: &[u8]) -> io::Result<()> {
        if matches!(self.fault, Fault::PartialCheckpoint) {
            assert!(data.len() <= 1 << 20, "wide rows grouped into an oversized write");
            if off > BLOCK as u64 && self.armed.swap(false, Ordering::SeqCst) {
                self.f.write_at(off, &data[..512])?;
                return Err(io::Error::other("partial checkpoint write"));
            }
        }
        self.f.write_at(off, data)
    }
    fn sync(&self) -> io::Result<()> {
        if matches!(self.fault, Fault::RecoverySync) && self.armed.swap(false, Ordering::SeqCst) {
            return Err(io::Error::other("late recovery sync failure"));
        }
        self.f.sync()?;
        if matches!(self.fault, Fault::AfterSync(_)) {
            self.armed.store(true, Ordering::SeqCst);
        }
        Ok(())
    }
    fn len(&self) -> io::Result<u64> {
        if let Fault::Length(n) = self.fault {
            if self.armed.swap(false, Ordering::SeqCst) {
                return Ok(n);
            }
        }
        self.f.len()
    }
}

impl Vfs for BadRead {
    fn lock_database(&self) -> io::Result<clank::vfs::DatabaseLock> {
        self.vfs.lock_database()
    }

    fn open(&self, name: &str) -> io::Result<Arc<dyn VFile>> {
        let f = self.vfs.open(name)?;
        if name != self.name {
            return Ok(f);
        }
        Ok(Arc::new(BadFile { f, fault: self.fault, armed: self.armed.clone() }))
    }
    fn create(&self, name: &str) -> io::Result<Arc<dyn VFile>> {
        if let Fault::AfterSync(fault) = self.fault {
            assert!(!name.starts_with("log."), "new log created before final index build succeeded");
            if name == clank::pages::PAGE_FILE {
                return Ok(Arc::new(LatePage {
                    file: self.vfs.create(name)?,
                    armed: self.armed.clone(),
                    seen: AtomicBool::new(false),
                    fault,
                }));
            }
        }
        let f = self.vfs.create(name)?;
        if matches!(self.fault, Fault::PartialCheckpoint) && name.starts_with("ckpt.") {
            return Ok(Arc::new(BadFile { f, fault: self.fault, armed: self.armed.clone() }));
        }
        Ok(f)
    }
    fn exists(&self, name: &str) -> bool {
        self.vfs.exists(name)
    }
    fn remove(&self, name: &str) -> io::Result<()> {
        self.vfs.remove(name)
    }
    fn list(&self) -> io::Result<Vec<String>> {
        let mut names = self.vfs.list()?;
        if let Fault::Omit(mut mask) = self.fault {
            if self.armed.swap(false, Ordering::SeqCst) {
                names.retain(|n| {
                    if n == clank::durability::DATA {
                        return true;
                    }
                    let keep = mask & 1 == 0;
                    mask >>= 1;
                    keep
                });
            }
        }
        Ok(names)
    }
    fn sync_dir(&self) -> io::Result<()> {
        self.vfs.sync_dir()
    }
}

/// A corrupt record in the last batch of a log that a later log with
/// records follows. No later block of its log shows that it was synced, but
/// the later log's first epoch does not follow the cut, and recovery
/// reports the gap.
#[test]
fn corrupt_log_record_before_a_later_log_is_reported() {
    let vfs = SimVfs::new();
    let db = Database::open_with(Arc::new(NoCheckpoint(vfs.clone())), Options::default()).unwrap();
    db.connect().execute("CREATE TABLE t (id INTEGER PRIMARY KEY, a INTEGER, b TEXT)").unwrap();
    insert(&db, 1..=5);
    // The checkpoint starts a new log generation, then fails.
    assert!(db.checkpoint().is_err());
    insert(&db, 6..=10);
    drop(db);
    let logs = logs(&vfs);
    assert_eq!(logs, [log_name(1), log_name(2)], "two log generations with records");
    // Block 5, the last of the first log, holds a synced record.
    assert_eq!(read(&vfs, &logs[0]).len(), 6 * BLOCK);
    flip(&vfs, &logs[0], 5 * BLOCK + 100);
    match open(&vfs) {
        Err(Error::Corrupt(m)) => assert!(m.contains("expected"), "{m}"),
        Ok(db) => panic!("opened with keys {:?}", keys(&db)),
        Err(e) => panic!("{e}"),
    }
}

/// A corrupt checkpoint has fewer valid blocks than the manifest names.
#[test]
fn corrupt_checkpoint_is_reported() {
    let vfs = SimVfs::new();
    let db = create(&vfs);
    insert(&db, 1..=10);
    db.checkpoint().unwrap();
    drop(db);
    let ckpt = vfs.list().unwrap().into_iter().find(|n| n.starts_with("ckpt.")).unwrap();
    flip(&vfs, &ckpt, 100);
    match open(&vfs) {
        Err(Error::Corrupt(m)) => assert!(m.contains("valid blocks"), "{m}"),
        Ok(db) => panic!("opened with keys {:?}", keys(&db)),
        Err(e) => panic!("{e}"),
    }
}

/// A manifest with no valid slot is reported.
#[test]
fn corrupt_manifest_is_reported() {
    let vfs = SimVfs::new();
    let db = create(&vfs);
    insert(&db, 1..=3);
    db.checkpoint().unwrap();
    drop(db);
    flip(&vfs, MANIFEST, 8);
    flip(&vfs, MANIFEST, BLOCK + 8);
    match open(&vfs) {
        Err(Error::Corrupt(m)) => assert!(m.contains("superblock"), "{m}"),
        Ok(db) => panic!("opened with keys {:?}", keys(&db)),
        Err(e) => panic!("{e}"),
    }
}

/// A corrupt record in the synced part of the last log with records. Each
/// insert below is acknowledged only after its record is synced, so the
/// open must not take the bad block for the torn tail of a crash: the
/// block after it records that six blocks were synced when it was written,
/// so recovery reports the log as corrupt.
#[test]
fn corrupt_synced_log_record_is_not_cut() {
    let vfs = SimVfs::new();
    let db = create(&vfs);
    insert(&db, 1..=10);
    drop(db);
    let logs = logs(&vfs);
    assert_eq!(logs, [log_name(1)]);
    // Block 0 holds the table, block k the insert of key k.
    flip(&vfs, &logs[0], 5 * BLOCK + 100);
    match open(&vfs) {
        Err(Error::Corrupt(m)) => assert!(m.contains("log generation 1 stops at block 5"), "{m}"),
        Ok(db) => panic!("opened with keys {:?}", keys(&db)),
        Err(e) => panic!("{e}"),
    }
}

/// A bad read of the newer manifest slot, after a crash between a
/// checkpoint's manifest sync and the removal of the files it replaced.
/// The open falls back to the older superblock, whose checkpoint and logs
/// still give the full state. It removes the newer checkpoint as garbage,
/// but first it writes the older superblock, with the sequence number one
/// lower, over the newer slot and syncs it. So when the slot reads well
/// again, no slot names the removed checkpoint, and the open succeeds.
#[test]
fn manifest_rollback_keeps_the_newer_checkpoint() {
    let vfs = SimVfs::new();
    let db = create(&vfs);
    insert(&db, 1..=3);
    db.checkpoint().unwrap();
    insert(&db, 4..=6);
    let old: Vec<(String, Vec<u8>)> = vfs
        .list()
        .unwrap()
        .into_iter()
        .filter(|n| n.starts_with("log.") || n.starts_with("ckpt."))
        .map(|n| {
            let b = read(&vfs, &n);
            (n, b)
        })
        .collect();
    db.checkpoint().unwrap();
    insert(&db, 7..=9);
    drop(db);
    // The crash undid the removal of the older checkpoint and logs.
    for (n, b) in &old {
        if !vfs.exists(n) {
            write(&vfs, n, b);
        }
    }
    let newer = pick(&read(&vfs, MANIFEST)).unwrap();
    assert!(vfs.exists(&ckpt_name(newer.ckpt_id)));
    let armed = Arc::new(AtomicBool::new(true));
    let bad = BadRead {
        name: MANIFEST.into(),
        vfs: vfs.clone(),
        fault: Fault::Flip((newer.seq % 2) as usize * BLOCK + 8),
        armed: armed.clone(),
    };
    let all: Vec<i64> = (1..=9).collect();
    let db = Database::open_with(Arc::new(bad), Options::default()).unwrap();
    assert!(!armed.load(Ordering::SeqCst), "the newer slot was read bad");
    assert_eq!(keys(&db), all, "the older superblock gives the full state");
    drop(db);
    // The slot reads well again.
    let now = pick(&read(&vfs, MANIFEST)).unwrap();
    assert_eq!(now.seq + 1, newer.seq, "the manifest names the older superblock");
    assert!(!vfs.exists(&ckpt_name(newer.ckpt_id)), "the newer checkpoint is garbage");
    let db = open(&vfs).unwrap_or_else(|e| panic!("after the rollback: {e}"));
    assert_eq!(keys(&db), all);
}

#[test]
fn recovery_never_treats_an_incomplete_read_as_a_torn_log() {
    let vfs = SimVfs::new();
    let db = create(&vfs);
    insert(&db, 1..=4);
    drop(db);
    let name = logs(&vfs).pop().unwrap();
    let bytes = read(&vfs, &name);
    assert!(bytes.len() > BLOCK);
    for fault in [Fault::Eof(BLOCK), Fault::Eof(0), Fault::Overcount, Fault::Short, Fault::Interrupted] {
        let armed = Arc::new(AtomicBool::new(true));
        let bad = BadRead { name: name.clone(), vfs: vfs.clone(), fault, armed: armed.clone() };
        let result = Database::open_with(Arc::new(bad), Options::default());
        assert!(!armed.load(Ordering::SeqCst));
        match fault {
            Fault::Short | Fault::Interrupted => assert_eq!(keys(&result.unwrap()), vec![1, 2, 3, 4]),
            _ => {
                if let Ok(db) = &result {
                    panic!("opened with keys {:?}", keys(db));
                }
                assert!(matches!(result, Err(Error::Io(_))));
                assert_eq!(read(&vfs, &name), bytes);
            },
        }
    }
    assert_eq!(keys(&open(&vfs).unwrap()), vec![1, 2, 3, 4]);
}

#[test]
fn an_incomplete_listing_cannot_truncate_durable_files() {
    for checkpoint in [false, true] {
        let vfs = SimVfs::new();
        let db = create(&vfs);
        insert(&db, 1..=4);
        if checkpoint {
            db.checkpoint().unwrap();
        }
        insert(&db, 5..=8);
        drop(db);
        // A second generation makes omissions of middle logs possible.
        let db = open(&vfs).unwrap();
        insert(&db, 9..=10);
        drop(db);
        // SimVfs lists in sorted order. Exhaust every nonempty subset of
        // missing durable names on an independent copy of the same disk.
        let image = vfs.crash_image(7);
        let before: Vec<_> = image
            .list()
            .unwrap()
            .into_iter()
            .filter(|n| n != clank::durability::DATA)
            .map(|n| (n.clone(), read(&image, &n)))
            .collect();
        let latest = before.iter().rposition(|(n, _)| n.starts_with("log.")).unwrap();
        let expected = (1..=10).collect::<Vec<_>>();
        for mask in 1..(1 << before.len()) {
            let vfs = image.crash_image(7);
            let armed = Arc::new(AtomicBool::new(true));
            let bad = BadRead { name: String::new(), vfs: vfs.clone(), fault: Fault::Omit(mask), armed: armed.clone() };
            let result = Database::open_with(Arc::new(bad), Options::default());
            assert!(!armed.load(Ordering::SeqCst));
            if mask & (1 << latest) != 0 {
                assert!(result.is_err(), "accepted missing latest log, mask {mask:b}");
            }
            if let Ok(db) = result {
                assert_eq!(keys(&db), expected, "mask {mask:b}");
            }
            for (file, bytes) in &before {
                let after = read(&vfs, file);
                assert_eq!(after.len(), bytes.len(), "{file} changed length, mask {mask:b}");
                assert_eq!(&after, bytes, "{file} changed contents, mask {mask:b}");
            }
            assert_eq!(keys(&open(&vfs).unwrap()), expected, "retry after mask {mask:b}");
        }
    }
}

#[test]
fn exclusive_creation_preserves_existing_disk_file() {
    let dir = tempfile::tempdir().unwrap();
    let vfs = clank::vfs::StdVfs::new(dir.path()).unwrap();
    let _guard = vfs.lock_database().unwrap();
    vfs.create_new(MANIFEST).unwrap().write_at(0, b"saved").unwrap();
    assert!(matches!(vfs.create_new(MANIFEST), Err(e) if e.kind() == io::ErrorKind::AlreadyExists));
    assert_eq!(vfs.open(MANIFEST).unwrap().read_all().unwrap(), b"saved");
}

#[test]
fn recovery_checks_length_against_observed_eof() {
    let vfs = SimVfs::new();
    let db = create(&vfs);
    insert(&db, 1..=4);
    db.checkpoint().unwrap();
    insert(&db, 5..=8);
    drop(db);
    let ckpt = ckpt_name(pick(&read(&vfs, MANIFEST)).unwrap().ckpt_id);
    for name in [MANIFEST.to_owned(), ckpt, logs(&vfs).pop().unwrap()] {
        let bytes = read(&vfs, &name);
        let len = bytes.len();
        assert!(len >= BLOCK);
        // Every shorter block-aligned prefix, plus off-by-one in both directions.
        for n in (0..len).step_by(BLOCK).chain([len - 1, len + 1]) {
            let armed = Arc::new(AtomicBool::new(true));
            let bad =
                BadRead { name: name.clone(), vfs: vfs.clone(), fault: Fault::Length(n as u64), armed: armed.clone() };
            let result = Database::open_with(Arc::new(bad), Options::default());
            assert!(!armed.load(Ordering::SeqCst));
            assert!(matches!(result, Err(Error::Io(_))), "{name} length {n} instead of {len}");
            assert_eq!(read(&vfs, &name), bytes);
        }
    }
    assert_eq!(keys(&open(&vfs).unwrap()), (1..=8).collect::<Vec<_>>());
}

#[test]
fn checkpoint_recovery_streams_and_discards_failed_staging() {
    let vfs = SimVfs::new();
    let db = create(&vfs);
    let mut c = db.connect();
    c.execute("BEGIN").unwrap();
    let text = Value::from("x".repeat(1024));
    for id in 1..=160i64 {
        c.execute_with("INSERT INTO t VALUES (?, ?, ?)", &[id.into(), id.into(), text.clone()]).unwrap();
    }
    c.execute("COMMIT").unwrap();
    c.execute("CREATE INDEX ix ON t(a)").unwrap();
    db.checkpoint().unwrap();
    c.execute("UPDATE t SET a=999 WHERE id=2").unwrap();
    drop(c);
    drop(db);
    let manifest = read(&vfs, MANIFEST);
    let name = ckpt_name(pick(&manifest).unwrap().ckpt_id);
    let image = read(&vfs, &name);
    assert!(image.len() > 2 * 16 * BLOCK);
    let log_names = logs(&vfs);
    // The final block holds the index definition. All table rows have
    // already been staged when validation of that block or sync fails.
    for fault in [Fault::Flip(image.len() - 1), Fault::Eof(image.len() - 1), Fault::RecoverySync] {
        let armed = Arc::new(AtomicBool::new(true));
        let bad = BadRead { name: name.clone(), vfs: vfs.clone(), fault, armed: armed.clone() };
        let result = Database::open_with(Arc::new(bad), Options { pool_pages: 2, ..Options::default() });
        assert!(!armed.load(Ordering::SeqCst));
        match fault {
            Fault::Flip(_) => assert!(matches!(result, Err(Error::Corrupt(_)))),
            _ => assert!(matches!(result, Err(Error::Io(_)))),
        }
        assert_eq!(read(&vfs, MANIFEST), manifest);
        assert_eq!(read(&vfs, &name), image);
        assert_eq!(logs(&vfs), log_names);
    }
    let db = open(&vfs).unwrap();
    assert_eq!(keys(&db), (1..=160).collect::<Vec<_>>());
    let mut c = db.connect();
    assert_eq!(c.query("SELECT id FROM t WHERE a=999", &[]).unwrap().rows, vec![vec![Value::Int(2)]]);
    assert!(c.query("SELECT id FROM t WHERE a=2", &[]).unwrap().rows.is_empty());
}

#[test]
fn failed_streamed_checkpoint_preserves_the_previous_cut() {
    let vfs = SimVfs::new();
    let db = create(&vfs);
    insert(&db, 1..=2);
    db.checkpoint().unwrap();
    drop(db);
    let armed = Arc::new(AtomicBool::new(true));
    let fs = BadRead { name: String::new(), vfs: vfs.clone(), fault: Fault::PartialCheckpoint, armed: armed.clone() };
    let db = Database::open_with(Arc::new(fs), Options { pool_pages: 2, ..Options::default() }).unwrap();
    let mut c = db.connect();
    c.execute("BEGIN").unwrap();
    let wide = Value::from("x".repeat(2048));
    for id in 3..=1200i64 {
        c.execute_with("INSERT INTO t VALUES (?, ?, ?)", &[id.into(), id.into(), wide.clone()]).unwrap();
    }
    c.execute("COMMIT").unwrap();
    c.execute("CREATE INDEX ix ON t(a)").unwrap();
    let manifest = read(&vfs, MANIFEST);
    let old = ckpt_name(pick(&manifest).unwrap().ckpt_id);
    let original = read(&vfs, &old);
    assert!(matches!(db.checkpoint(), Err(Error::Io(e)) if e.contains("partial checkpoint write")));
    assert!(!armed.load(Ordering::SeqCst));
    assert_eq!(read(&vfs, MANIFEST), manifest);
    assert_eq!(read(&vfs, &old), original);
    // A later directory sync can make the incomplete file visible.
    vfs.sync_dir().unwrap();
    let want = (1..=1200).collect::<Vec<_>>();
    for seed in [1, 7, 42] {
        let image = vfs.crash_image(seed);
        let reopened = open(&image).unwrap();
        assert_eq!(keys(&reopened), want);
        let result = reopened.connect().query("SELECT id FROM t WHERE a=1199", &[]).unwrap();
        assert_eq!(result.rows, vec![vec![Value::Int(1199)]]);
    }
    c.execute("INSERT INTO t VALUES (1201,1201,'ok')").unwrap();
    db.checkpoint().unwrap();
    drop(c);
    drop(db);
    assert_eq!(keys(&open(&vfs).unwrap()), (1..=1201).collect::<Vec<_>>());
}

#[test]
fn log_stream_discards_staging_on_late_damage_eof_and_sync_failure() {
    let vfs = SimVfs::new();
    let db = create(&vfs);
    let mut c = db.connect();
    c.execute("CREATE INDEX ix ON t(a)").unwrap();
    db.checkpoint().unwrap();
    insert(&db, 1..=35);
    // One record crosses several read windows. A subsequent commit
    // witnesses the entire record, even if its first block is damaged.
    c.execute("BEGIN").unwrap();
    let text = Value::from("x".repeat(1024));
    for id in 36..=196i64 {
        c.execute_with("INSERT INTO t VALUES(?,?,?)", &[id.into(), id.into(), text.clone()]).unwrap();
    }
    c.execute("COMMIT").unwrap();
    c.execute("UPDATE t SET a=999 WHERE id=2").unwrap();
    drop(c);
    drop(db);
    let names = logs(&vfs);
    let name = names.last().unwrap();
    let image = read(&vfs, name);
    let manifest = read(&vfs, MANIFEST);
    assert!(image.len() > 4 * 16 * BLOCK);
    for fault in [
        Fault::Flip(35 * BLOCK + 100),
        Fault::Flip(image.len() - BLOCK - 1),
        Fault::Eof(image.len() - 1),
        Fault::Length((image.len() - BLOCK) as u64),
        Fault::RecoverySync,
    ] {
        let armed = Arc::new(AtomicBool::new(true));
        let bad = BadRead { name: name.clone(), vfs: vfs.clone(), fault, armed: armed.clone() };
        let result = Database::open_with(Arc::new(bad), Options { pool_pages: 2, ..Options::default() });
        assert!(!armed.load(Ordering::SeqCst));
        match fault {
            Fault::Flip(_) => assert!(matches!(result,Err(Error::Corrupt(m)) if m.contains("stops at block 35"))),
            _ => assert!(matches!(result, Err(Error::Io(_)))),
        }
        assert_eq!(read(&vfs, MANIFEST), manifest);
        assert_eq!(read(&vfs, name), image);
        assert_eq!(logs(&vfs), names);
    }
    let (db, info) =
        Database::open_info(Arc::new(vfs.clone()), Options { pool_pages: 2, ..Options::default() }).unwrap();
    assert_eq!(info.replayed_records, 37);
    assert_eq!(keys(&db), (1..=196).collect::<Vec<_>>());
    let mut c = db.connect();
    assert_eq!(c.query("SELECT id FROM t WHERE a=999", &[]).unwrap().rows, vec![vec![Value::Int(2)]]);
    assert!(c.query("SELECT id FROM t WHERE a=2", &[]).unwrap().rows.is_empty());
}

/// A single epoch changes the catalog, an existing key and several windows
/// of new rows. Return its start block and the full, committed log.
fn indexed_epoch() -> (SimVfs, u64, Vec<u8>) {
    let vfs = SimVfs::new();
    let db = create(&vfs);
    insert(&db, 1..=1);
    let first = read(&vfs, &log_name(1)).len() / BLOCK;
    let mut c = db.connect();
    c.execute("BEGIN").unwrap();
    c.execute("CREATE UNIQUE INDEX ix ON t(a)").unwrap();
    c.execute("UPDATE t SET a=999 WHERE id=1").unwrap();
    let text = Value::from("x".repeat(2048));
    for id in 2..=72i64 {
        c.execute_with("INSERT INTO t VALUES(?,?,?)", &[id.into(), id.into(), text.clone()]).unwrap();
    }
    c.execute("COMMIT").unwrap();
    drop(c);
    drop(db);
    let image = read(&vfs, &log_name(1));
    assert!(image.len() > (first + 32) * BLOCK);
    assert_eq!(clank_wal::recover(1, &image).0.len(), 3);
    (vfs, first as u64, image)
}

fn invalid_operation(image: &[u8]) -> Vec<u8> {
    let mut rec = clank_wal::recover(1, image).0.pop().unwrap();
    rec.ops.insert(rec.ops.len() / 2, clank_wal::LogOp::DropTable { table: u32::MAX });
    let mut payload = Vec::new();
    clank_wal::encode_record(&rec, &mut payload);
    payload
}

fn append_frame(image: &mut Vec<u8>, payload: &[u8]) -> u64 {
    let first = (image.len() / BLOCK) as u64;
    clank_wal::frame_record_checked(1, first, first, payload, image).unwrap();
    first
}

#[test]
fn log_stream_indexed_epoch_is_atomic() {
    let (vfs, first, image) = indexed_epoch();
    let db = open(&vfs.crash_image(0)).unwrap();
    assert_eq!(keys(&db), (1..=72).collect::<Vec<_>>());
    let mut c = db.connect();
    assert_eq!(c.query("SELECT id FROM t WHERE a=999", &[]).unwrap().rows, vec![vec![Value::Int(1)]]);
    assert!(c.query("SELECT id FROM t WHERE a=1", &[]).unwrap().rows.is_empty());
    assert!(matches!(c.execute("INSERT INTO t VALUES (500,72,'y')"), Err(Error::Constraint(_))));

    let check_prefix = |bytes: &[u8]| {
        let fs = vfs.crash_image(1);
        write(&fs, &log_name(1), bytes);
        let db = open(&fs).unwrap();
        assert_eq!(db.epoch(), 2);
        assert_eq!(keys(&db), [1]);
        let mut c = db.connect();
        assert_eq!(c.query("SELECT a FROM t", &[]).unwrap().rows, vec![vec![Value::Int(1)]]);
        c.execute("CREATE UNIQUE INDEX ix ON t(a)").unwrap();
        c.execute("INSERT INTO t VALUES (2,999,'ok')").unwrap();
        drop(c);
        drop(db);
        assert_eq!(keys(&open(&fs).unwrap()), [1, 2]);
    };
    for block in first as usize + 1..=image.len() / BLOCK {
        check_prefix(&image[..block * BLOCK - 1]);
    }
    // Even a replay error is tentative until the *whole* epoch decodes.
    // Append junk after a bad operation, then recompute all block checksums.
    let mut payload = invalid_operation(&image);
    payload.push(0);
    let mut damaged = image[..first as usize * BLOCK].to_vec();
    append_frame(&mut damaged, &payload);
    assert_eq!(clank_wal::recover(1, &damaged).1, first);
    check_prefix(&damaged);
}

#[test]
fn log_stream_prioritizes_late_damage_over_replay_errors() {
    let (vfs, first, image) = indexed_epoch();
    let name = log_name(1);
    let mut payload = invalid_operation(&image);
    let mut bad = image[..first as usize * BLOCK].to_vec();
    append_frame(&mut bad, &payload);
    let check_error = |bytes: &[u8], want: &str| {
        write(&vfs, &name, bytes);
        match open(&vfs) {
            Err(Error::Corrupt(m)) => assert_eq!(m, want),
            Err(e) => panic!("unexpected error {e:?}"),
            Ok(_) => panic!("accepted corrupt log"),
        }
        assert_eq!(read(&vfs, &name), bytes);
        assert_eq!(logs(&vfs), [log_name(1)]);
    };

    // The bad operation belongs to a complete epoch. A malformed tail
    // cannot erase that error, but a gap in the decoded prefix outranks it.
    let mut tail = bad.clone();
    payload.push(0);
    append_frame(&mut tail, &payload);
    check_error(&tail, "a logged operation does not apply to the tables");
    let mut gap = Vec::new();
    clank_wal::encode_record(&clank_wal::EpochRecord { epoch: 5, ops: vec![] }, &mut gap);
    append_frame(&mut bad, &gap);
    let cut = append_frame(&mut bad, &payload);
    check_error(&bad, "epoch 5 found where 4 expected");

    // A later sync mark makes the malformed frame a durable cut. Reading
    // that witness must itself succeed before we can report corruption.
    let witness = append_frame(&mut bad, &gap);
    assert_eq!(clank_wal::tail_witness(1, &bad, cut), Some((witness, witness)));
    let want = format!(
        "log generation 1 stops at block {cut}, but its block {witness} was written after {witness} blocks were synced"
    );
    check_error(&bad, &want);
    let armed = Arc::new(AtomicBool::new(true));
    let fs = BadRead { name: name.clone(), vfs: vfs.clone(), fault: Fault::Eof(bad.len() - 1), armed: armed.clone() };
    assert!(matches!(Database::open_with(Arc::new(fs), Options::default()), Err(Error::Io(_))));
    assert!(!armed.load(Ordering::SeqCst));
    assert_eq!(read(&vfs, &name), bad);
    assert_eq!(logs(&vfs), [name]);
}

/// Recovery must build just the indexes that survive, on the last row
/// versions, even when a dropped table and its index are both recreated.
fn index_history() -> (SimVfs, u64) {
    let vfs = SimVfs::new();
    let db = create(&vfs);
    let mut c = db.connect();
    c.execute("INSERT INTO t VALUES (1,10,'old'), (2,20,'stay'), (3,30,'gone')").unwrap();
    c.execute("CREATE UNIQUE INDEX by_a ON t(a)").unwrap();
    c.execute("CREATE TABLE u (id INTEGER PRIMARY KEY, score INTEGER)").unwrap();
    c.execute("INSERT INTO u VALUES (7,42)").unwrap();
    c.execute("CREATE UNIQUE INDEX reused ON u(score)").unwrap();
    db.checkpoint().unwrap();
    c.execute("UPDATE t SET id=11, a=110, b='new' WHERE id=1").unwrap();
    c.execute("DELETE FROM t WHERE id=3").unwrap();
    c.execute("CREATE UNIQUE INDEX by_b ON t(b)").unwrap();
    c.execute("DROP TABLE u").unwrap();
    drop(c);
    drop(db);

    // Reopening starts another log generation without a new checkpoint.
    let db = open(&vfs).unwrap();
    let mut c = db.connect();
    c.execute("CREATE TABLE u (id INTEGER PRIMARY KEY, label TEXT)").unwrap();
    c.execute("CREATE UNIQUE INDEX reused ON u(label)").unwrap();
    c.execute("INSERT INTO u VALUES (8,'fresh')").unwrap();
    c.execute("UPDATE t SET a=120, b='changed' WHERE id=2").unwrap();
    c.execute("INSERT INTO t VALUES (4,40,'last')").unwrap();
    assert!(logs(&vfs).len() >= 2);
    (vfs, db.epoch())
}

fn check_final_indexes(fs: &SimVfs, epoch: u64) {
    let db = Database::open_with(Arc::new(fs.clone()), Options { pool_pages: 0, ..Options::default() }).unwrap();
    assert_eq!(db.epoch(), epoch);
    let mut c = db.connect();
    for (sql, id) in [
        ("SELECT id FROM t WHERE a=110", 11),
        ("SELECT id FROM t WHERE a=120", 2),
        ("SELECT id FROM t WHERE b='changed'", 2),
        ("SELECT id FROM t WHERE b='last'", 4),
        ("SELECT id FROM u WHERE label='fresh'", 8),
    ] {
        assert_eq!(c.query(sql, &[]).unwrap().rows, vec![vec![Value::Int(id)]], "{sql}");
    }
    assert_eq!(keys(&db), [2, 4, 11]);
    // Reject live values and reuse keys whose old versions disappeared.
    for sql in [
        "INSERT INTO t VALUES (5,120,'other')",
        "INSERT INTO t VALUES (6,125,'changed')",
        "INSERT INTO u VALUES (9,'fresh')",
    ] {
        assert!(matches!(c.execute(sql), Err(Error::Constraint(_))), "{sql}");
    }
    c.execute("INSERT INTO t VALUES (1,10,'old'), (3,30,'gone'), (5,20,'stay')").unwrap();
    c.execute("INSERT INTO u VALUES (7,'42')").unwrap();
}

#[test]
fn final_indexes_span_checkpoint_and_log_generations() {
    let (fs, epoch) = index_history();
    check_final_indexes(&fs.crash_image(7), epoch);
    check_final_indexes(&fs, epoch);
}

#[test]
fn final_index_io_failure_precedes_new_log_and_is_retryable() {
    let (fs, epoch) = index_history();
    let names = logs(&fs);
    let last = names.last().unwrap();
    let durable = || {
        fs.list()
            .unwrap()
            .into_iter()
            .filter(|n| n == MANIFEST || n.starts_with("log.") || n.starts_with("ckpt."))
            .map(|n| (n.clone(), read(&fs, &n)))
            .collect::<Vec<_>>()
    };
    let before = durable();
    for page in [PageFault::Read, PageFault::Write] {
        let armed = Arc::new(AtomicBool::new(false));
        let bad = BadRead { name: last.clone(), vfs: fs.clone(), fault: Fault::AfterSync(page), armed: armed.clone() };
        let res = Database::open_with(Arc::new(bad), Options { pool_pages: 0, ..Options::default() });
        assert!(armed.load(Ordering::SeqCst), "final WAL sync never completed");
        assert!(matches!(res, Err(Error::Io(_))), "expected late {page:?} failure");
        assert_eq!(logs(&fs), names);
        assert_eq!(durable(), before);
        check_final_indexes(&fs.crash_image(8), epoch);
    }
    check_final_indexes(&fs, epoch);
}

/// Replace one row of a genuine durable log or checkpoint, preserving
/// primary keys, record counts, epochs, sync marks and file length.
fn malformed_constraint(checkpoint: bool, duplicate: bool) -> (SimVfs, String) {
    use clank_wal::{encode_record, frame_record_checked, recover, LogOp};
    let fs = SimVfs::new();
    let db = open(&fs).unwrap();
    let mut c = db.connect();
    c.execute(
        "CREATE TABLE t(id INTEGER PRIMARY KEY, a INTEGER, b TEXT NOT NULL);
               CREATE UNIQUE INDEX ix ON t(a);
               INSERT INTO t VALUES (1,7,'x'),(2,8,'y'),(3,NULL,'a'),(4,NULL,'b')",
    )
    .unwrap();
    assert!(matches!(c.execute("UPDATE t SET a=7 WHERE id=2"), Err(Error::Constraint(_))));
    assert!(matches!(c.execute("UPDATE t SET b=NULL WHERE id=2"), Err(Error::Constraint(_))));
    let (generation, name) = if checkpoint {
        db.checkpoint().unwrap();
        let id = pick(&read(&fs, MANIFEST)).unwrap().ckpt_id;
        (id, ckpt_name(id))
    } else {
        (1, log_name(1))
    };
    drop(c);
    drop(db);
    let bytes = read(&fs, &name);
    let (mut records, blocks) = recover(generation, &bytes);
    assert_eq!(blocks as usize * BLOCK, bytes.len());
    let mut image = Vec::new();
    let mut altered = 0;
    for rec in &mut records {
        for op in &mut rec.ops {
            if let LogOp::Put { row, .. } = op {
                if row[0] == Value::Int(2) {
                    if duplicate {
                        row[1] = Value::Int(7);
                    } else {
                        row[2] = Value::Null;
                    }
                    altered += 1;
                }
            }
        }
        let mut payload = Vec::new();
        encode_record(rec, &mut payload);
        let at = image.len();
        let mark = u64::from_le_bytes(bytes[at + 28..at + 36].try_into().unwrap());
        frame_record_checked(generation, (at / BLOCK) as u64, mark, &payload, &mut image).unwrap();
    }
    assert_eq!(altered, 1);
    assert_eq!(image.len(), bytes.len());
    assert_eq!(recover(generation, &image).1, blocks);
    write(&fs, &name, &image);
    (fs, name)
}

#[test]
fn recovery_checks_not_null_and_unique_before_publication() {
    for ckpt in [false, true] {
        for dup in [false, true] {
            let (fs, name) = malformed_constraint(ckpt, dup);
            let durable = read(&fs, &name);
            let prior = logs(&fs);
            let manifest = read(&fs, MANIFEST);
            let want = if dup { "duplicate key in unique index" } else { "NULL in required column" };
            for _ in 0..2 {
                assert!(matches!(open(&fs), Err(Error::Corrupt(m)) if m.contains(want)));
                assert_eq!(logs(&fs), prior);
                assert_eq!(read(&fs, &name), durable);
                assert_eq!(read(&fs, MANIFEST), manifest);
            }
        }
    }
}

#[test]
fn replay_allows_key_swaps_and_repeated_nulls() {
    let fs = SimVfs::new();
    let db = open(&fs).unwrap();
    let mut c = db.connect();
    c.execute(
        "CREATE TABLE t(id INTEGER PRIMARY KEY, a INTEGER, b TEXT NOT NULL);
               CREATE UNIQUE INDEX ix ON t(a,b);
               INSERT INTO t VALUES (1,7,'x'),(2,8,'x'),(3,NULL,'x'),(4,NULL,'x')",
    )
    .unwrap();
    db.checkpoint().unwrap();
    c.execute("UPDATE t SET a=15-a WHERE id<=2").unwrap();
    drop(c);
    drop(db);
    for _ in 0..2 {
        let db = open(&fs).unwrap();
        let mut c = db.connect();
        assert_eq!(
            c.query("SELECT a FROM t ORDER BY id", &[]).unwrap().rows,
            vec![vec![Value::Int(8)], vec![Value::Int(7)], vec![Value::Null], vec![Value::Null]]
        );
        assert!(matches!(c.execute("UPDATE t SET a=7 WHERE id=1"), Err(Error::Constraint(_))));
        db.checkpoint().unwrap();
    }
}

/// Start with genuine DDL and append one canonical, checksummed epoch.
/// Bypass SQL so malformed writes actually reach recovery.
fn constraint_epoch(rows: impl Iterator<Item = (i64, Value)>) -> (SimVfs, u32, u64, Vec<u8>) {
    use clank_wal::{encode_record, recover, EpochRecord, Key, LogOp};

    let fs = SimVfs::new();
    let db = open(&fs).unwrap();
    db.connect()
        .execute(
            "CREATE TABLE t(id INTEGER PRIMARY KEY, a INTEGER, b TEXT NOT NULL);
         CREATE UNIQUE INDEX ix ON t(a)",
        )
        .unwrap();
    let base = db.epoch();
    drop(db);
    let mut image = read(&fs, &log_name(1));
    let (ddl, blocks) = recover(1, &image);
    assert_eq!(blocks as usize * BLOCK, image.len());
    let table = ddl
        .iter()
        .flat_map(|r| &r.ops)
        .find_map(|op| match op {
            LogOp::CreateTable(def) if def.on == 0 => {
                assert!(def.cols[2].not_null);
                Some(def.id)
            },
            _ => None,
        })
        .unwrap();
    assert!(ddl.iter().flat_map(|r| &r.ops).any(|op| matches!(op, LogOp::CreateTable(d) if d.on == table && d.unique)));
    let ops = rows
        .enumerate()
        .map(|(i, (a, b))| LogOp::Put {
            table,
            key: Key::int(i as i64),
            row: vec![Value::Int(i as i64), Value::Int(a), b],
        })
        .collect();
    let mut payload = vec![];
    encode_record(&EpochRecord { epoch: base + 1, ops }, &mut payload);
    append_frame(&mut image, &payload);
    assert_eq!(recover(1, &image).1 as usize * BLOCK, image.len());
    (fs, table, base, image)
}

#[test]
fn recovery_checks_unique_across_adjacent_index_leaves() {
    use clank::pages::PageCache;
    use clank_spec::{index_key_of, Key};
    use clank_store::{LEAF_MAX, LEAF_TARGET};

    let cut = LEAF_TARGET as i64;
    let (fs, table, _, image) =
        constraint_epoch((0..=LEAF_MAX as i64).map(|i| (if i == cut { i - 1 } else { i }, Value::from("x"))));
    // Check the physical fixture using the same index builder as recovery.
    // The only repeated value must straddle the two one-page scan windows.
    let scratch: Arc<dyn Vfs> = Arc::new(SimVfs::new());
    let pages = Arc::new(PageCache::open(&scratch, 0, false).unwrap());
    let budget = clank::mem::Budget::new(usize::MAX, None);
    let mut build = clank_state::ReplayTables::<clank::state::Backend>::empty();
    for record in clank_wal::recover(1, &image).0 {
        build = build.replay(&pages, record.ops, budget.alloc()).unwrap().0;
    }
    let tables = build.finish(&pages, budget.alloc()).unwrap();
    let ix = &tables.indexed(table).unwrap().indexes()[0];
    let leaves = ix.tree.scan(&Key::empty(), &None, budget.alloc()).unwrap();
    assert_eq!(leaves.len(), 2);
    let expected =
        |id| index_key_of(&ix.def, &Key::int(id), &[Value::Int(id), Value::Int(cut - 1), Value::from("x")]).unwrap();
    assert_eq!(leaves[0].leaf.key(leaves[0].end - 1), expected(cut - 1));
    assert_eq!(leaves[1].leaf.key(leaves[1].start), expected(cut));

    write(&fs, &log_name(1), &image);
    let result = Database::open_with(Arc::new(fs.clone()), Options { pool_pages: 0, ..Options::default() });
    assert!(matches!(result, Err(Error::Corrupt(m)) if m.contains("duplicate key in unique index")));
    assert_eq!(logs(&fs), [log_name(1)]);
    assert_eq!(read(&fs, &log_name(1)), image);
}

#[test]
fn recovery_checks_uniqueness_after_wal_repairs_a_checkpoint() {
    use clank_wal::{encode_record, frame_record_checked, recover, EpochRecord, LogOp};

    let (fs, name) = malformed_constraint(true, true);
    let sb = pick(&read(&fs, MANIFEST)).unwrap();
    let (records, blocks) = recover(sb.ckpt_id, &read(&fs, &name));
    assert_eq!(blocks, sb.ckpt_blocks);
    let mut dup: Vec<_> = records
        .into_iter()
        .flat_map(|r| r.ops)
        .filter(|op| matches!(op, LogOp::Put {row, ..} if row[1] == Value::Int(7)))
        .collect();
    assert_eq!(dup.len(), 2);
    let mut repair = dup.pop().unwrap();
    if let LogOp::Put { row, .. } = &mut repair {
        assert_eq!(row[0], Value::Int(2));
        row[1] = Value::Int(8);
    }
    let log = log_name(sb.log_gen);
    assert!(read(&fs, &log).is_empty());
    let mut payload = vec![];
    encode_record(&EpochRecord { epoch: sb.ckpt_epoch + 1, ops: vec![repair] }, &mut payload);
    let mut image = vec![];
    frame_record_checked(sb.log_gen, 0, 0, &payload, &mut image).unwrap();
    write(&fs, &log, &image);

    let db = open(&fs).unwrap();
    assert_eq!(db.epoch(), sb.ckpt_epoch + 1);
    let mut c = db.connect();
    assert_eq!(
        c.query("SELECT id,a FROM t WHERE a IS NOT NULL ORDER BY id", &[]).unwrap().rows,
        vec![vec![Value::Int(1), Value::Int(7)], vec![Value::Int(2), Value::Int(8)]]
    );
    assert!(matches!(c.execute("UPDATE t SET a=7 WHERE id=2"), Err(Error::Constraint(_))));
}

#[test]
fn recovery_discards_provisional_not_null_error_on_incomplete_group() {
    use clank_durable::log_stream::{LogEvent, LogStream};
    use clank_wal::LogOp;

    let (fs, _, base, image) =
        constraint_epoch((0..40).map(|i| (i, if i == 0 { Value::Null } else { Value::Text(vec![42; BLOCK]) })));
    let torn = &image[..image.len() - BLOCK];
    assert!(torn.len() > read(&fs, &log_name(1)).len() + (64 << 10));
    let mut stream = LogStream::new(1, 0);
    let mut staged = false;
    for block in torn.as_chunks::<BLOCK>().0 {
        let (next, event) = stream.feed(block).unwrap();
        if let LogEvent::Stage(ops) = event {
            staged |= ops.iter().any(|op| matches!(op, LogOp::Put {row, ..} if row[2] == Value::Null));
        }
        stream = next;
    }
    assert!(staged, "required-column error must occur before LAST");
    assert_eq!(stream.finish(&[]).ok().unwrap().1, base);
    write(&fs, &log_name(1), &image);
    assert!(matches!(open(&fs), Err(Error::Corrupt(m)) if m.contains("NULL in required column")));
    assert_eq!(logs(&fs), [log_name(1)]);
    write(&fs, &log_name(1), torn);
    let db = open(&fs).unwrap();
    assert_eq!(db.epoch(), base);
    assert!(keys(&db).is_empty());
    db.connect().execute("INSERT INTO t VALUES (0,0,'ok')").unwrap();
    drop(db);
    assert_eq!(keys(&open(&fs).unwrap()), [0]);
}

/// Flip one byte in each possible block of the final acknowledged
/// transaction. There is no later mark to witness the damaged record.
#[test]
fn transient_wal_tail_cannot_erase_an_acknowledged_epoch() {
    let (disk, first, image) = indexed_epoch();
    let name = log_name(1);
    let manifest = read(&disk, MANIFEST);
    for block in first as usize..image.len() / BLOCK {
        let vfs = disk.crash_image(0);
        let armed = Arc::new(AtomicBool::new(true));
        let bad = BadRead {
            name: name.clone(),
            vfs: vfs.clone(),
            fault: Fault::Flip(block * BLOCK + 100),
            armed: armed.clone(),
        };
        let result = Database::open_with(Arc::new(bad), Options { pool_pages: 0, ..Options::default() });
        assert!(!armed.load(Ordering::SeqCst));
        match result {
            Err(Error::Corrupt(m)) => assert!(m.contains("inconsistent WAL"), "{m}"),
            Ok(db) => panic!("block {block}: opened with keys {:?}", keys(&db)),
            Err(e) => panic!("{e}"),
        }
        assert_eq!(read(&vfs, MANIFEST), manifest);
        assert_eq!(read(&vfs, &name), image);
        assert_eq!(logs(&vfs), std::slice::from_ref(&name));
        let db = open(&vfs).unwrap();
        assert_eq!(keys(&db), (1..=72).collect::<Vec<_>>());
        assert_eq!(db.connect().query("SELECT id FROM t WHERE a=999", &[]).unwrap().rows, vec![vec![Value::Int(1)]]);
    }
}

/// Identical damage on disk and a torn final write can produce the same
/// bytes. A stable tear still opens at the previous complete epoch. A
/// failed consistency read must not grant permission to discard anything.
#[test]
fn wal_tail_confirmation_requires_a_complete_block() {
    let (disk, first, mut image) = indexed_epoch();
    let name = log_name(1);
    let at = first as usize * BLOCK;
    image[at + 100] ^= 1;
    write(&disk, &name, &image);
    for eof in [true, false] {
        let vfs = disk.crash_image(0);
        let armed = Arc::new(AtomicBool::new(true));
        let bad =
            BadRead { name: name.clone(), vfs: vfs.clone(), fault: Fault::Confirm { at, eof }, armed: armed.clone() };
        let result = Database::open_with(Arc::new(bad), Options::default());
        assert!(!armed.load(Ordering::SeqCst));
        if eof {
            assert!(matches!(result, Err(Error::Io(_))));
            assert_eq!(logs(&vfs), std::slice::from_ref(&name));
            assert_eq!(read(&vfs, &name), image);
        } else {
            assert_eq!(keys(&result.unwrap()), [1]);
        }
        assert_eq!(keys(&open(&vfs).unwrap()), [1]);
    }
}
