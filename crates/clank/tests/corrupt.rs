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
    Eof(usize),
    Interrupted,
    Short,
    Overcount,
    RecoverySync,
    PartialCheckpoint,
    Length(u64),
    Omit(usize),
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
            Fault::PartialCheckpoint | Fault::RecoverySync | Fault::Length(_) | Fault::Flip(_) | Fault::Omit(_) => {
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
        self.f.sync()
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
