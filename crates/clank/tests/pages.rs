//! A page read that returns the wrong bytes is detected, never used.
//!
//! The page file is a cache, but a checkpoint is built from what it reads,
//! so a wrong page that still decodes as a leaf would reach the checkpoint
//! and outlive the log that could repair it. Each test makes the page
//! file's reads lie and checks that queries and checkpoints fail with
//! `Error::Corrupt` instead of returning or saving other rows.
#![expect(clippy::disallowed_methods, reason = "test driver")]
use clank::vfs::{SimVfs, VFile, Vfs};
use clank::{Database, Error, Options, Value};
use std::collections::BTreeMap;
use std::io;
use std::sync::atomic::{AtomicU64, AtomicU8, Ordering};
use std::sync::{Arc, Mutex};

const HONEST: u8 = 0;
/// Flip one bit of every read.
const FLIP: u8 = 1;
/// Read another page of the same length instead of the one asked for:
/// bytes that decode as a leaf of the same table.
const MISDIRECT: u8 = 2;
/// Start corrupting reads once the first private index pages spill.
const FLIP_AFTER_WRITE: u8 = 3;
const SHORT_LENGTH: u8 = 4;
const LONG_LENGTH: u8 = 5;
const WRONG_LENGTH: u8 = 6;
const FALSE_EOF: u8 = 7;
const OVERSIZED_READ: u8 = 8;
/// Validate the root, then lose access to a directory or leaf below it.
const FAIL_BELOW_ROOT: u8 = 9;
const FAIL_READ_NUMBER: u8 = 10;

/// How the page file lies, and what it saw.
#[derive(Default)]
struct Lies {
    mode: AtomicU8,
    claimed: AtomicU64,
    reads: AtomicU64,
    requested: AtomicU64,
    written: AtomicU64,
    /// The length of the last write at each offset of the page file.
    writes: Mutex<BTreeMap<u64, usize>>,
    /// Reads answered with another page's bytes.
    misdirected: AtomicU64,
}

#[derive(Clone)]
struct LyingVfs<V> {
    inner: V,
    lies: Arc<Lies>,
}

struct LyingFile {
    inner: Arc<dyn VFile>,
    lies: Arc<Lies>,
}

impl<V> LyingVfs<V> {
    fn wrap(&self, name: &str, f: Arc<dyn VFile>) -> Arc<dyn VFile> {
        if name == clank::pages::PAGE_FILE {
            Arc::new(LyingFile { inner: f, lies: self.lies.clone() })
        } else {
            f
        }
    }
}

impl<V: Vfs> Vfs for LyingVfs<V> {
    fn lock_database(&self) -> io::Result<clank::vfs::DatabaseLock> {
        self.inner.lock_database()
    }

    fn open(&self, name: &str) -> io::Result<Arc<dyn VFile>> {
        Ok(self.wrap(name, self.inner.open(name)?))
    }
    fn create(&self, name: &str) -> io::Result<Arc<dyn VFile>> {
        Ok(self.wrap(name, self.inner.create(name)?))
    }
    fn exists(&self, name: &str) -> bool {
        self.inner.exists(name)
    }
    fn remove(&self, name: &str) -> io::Result<()> {
        self.inner.remove(name)
    }
    fn list(&self) -> io::Result<Vec<String>> {
        self.inner.list()
    }
    fn sync_dir(&self) -> io::Result<()> {
        self.inner.sync_dir()
    }
}

impl VFile for LyingFile {
    fn read_at(&self, off: u64, buf: &mut [u8]) -> io::Result<usize> {
        let prior = self.lies.reads.fetch_add(1, Ordering::SeqCst);
        self.lies.requested.fetch_add(buf.len() as u64, Ordering::Relaxed);
        match self.lies.mode.load(Ordering::SeqCst) {
            FAIL_READ_NUMBER if prior == self.lies.claimed.load(Ordering::SeqCst) => {
                Err(io::Error::other("injected late read failure"))
            },
            FAIL_BELOW_ROOT if off < self.lies.claimed.load(Ordering::SeqCst) => {
                Err(io::Error::other("unreadable child"))
            },
            FALSE_EOF if off >= self.lies.claimed.load(Ordering::SeqCst) => Ok(0),
            OVERSIZED_READ => Ok(buf.len() + 1),
            FLIP => {
                let n = self.inner.read_at(off, buf)?;
                if let Some(b) = buf[..n].last_mut() {
                    *b ^= 1;
                }
                Ok(n)
            },
            MISDIRECT => {
                let other = self
                    .lies
                    .writes
                    .lock()
                    .unwrap()
                    .iter()
                    .find(|&(&o, &l)| o != off && l == buf.len())
                    .map(|(&o, &l)| (o, l));
                match other {
                    Some((o, _)) => {
                        self.lies.misdirected.fetch_add(1, Ordering::SeqCst);
                        self.inner.read_at(o, buf)
                    },
                    None => self.inner.read_at(off, buf),
                }
            },
            _ => self.inner.read_at(off, buf),
        }
    }
    fn write_at(&self, off: u64, data: &[u8]) -> io::Result<()> {
        self.lies.written.fetch_add(data.len() as u64, Ordering::Relaxed);
        self.lies.writes.lock().unwrap().insert(off, data.len());
        self.inner.write_at(off, data)?;
        let _ = self.lies.mode.compare_exchange(FLIP_AFTER_WRITE, FLIP, Ordering::SeqCst, Ordering::SeqCst);
        Ok(())
    }
    fn sync(&self) -> io::Result<()> {
        self.inner.sync()
    }
    fn len(&self) -> io::Result<u64> {
        let n = self.inner.len()?;
        Ok(match self.lies.mode.load(Ordering::SeqCst) {
            SHORT_LENGTH => n.saturating_sub(4096),
            LONG_LENGTH => n + 4096,
            WRONG_LENGTH | FALSE_EOF => self.lies.claimed.load(Ordering::SeqCst),
            _ => n,
        })
    }
}

#[test]
fn one_frame_promotion_retries_dirty_writeback_and_pinned_bypass() {
    use clank::pages::PageCache;
    use clank_spec::{ColType, Key, KeyOp};
    use clank_store::{Keyed, StorageError, Tree};
    use std::alloc::Global;

    for pinned in [false, true] {
        let disk = SimVfs::new();
        let lies = Arc::new(Lies::default());
        let vfs: Arc<dyn Vfs> = Arc::new(LyingVfs { inner: disk.clone(), lies: lies.clone() });
        let cache = Arc::new(PageCache::open(&vfs, 1, false).unwrap());
        let empty = Keyed::<Tree<PageCache>>::new(&cache, vec![ColType::Int], None).unwrap();
        // Two independent versions with identical keys and different payloads.
        // Building the second never loads or pins the first.
        let key = Key::int(7);
        let build = |v| empty.apply_checked(&[KeyOp { key: key.clone_key(), row: Some(vec![Value::Int(v)]) }]).unwrap();
        let first = build(11).unwrap();
        let pin = pinned.then(|| first.scan(&key, &None, Global).unwrap());
        assert_eq!(lies.written.load(Ordering::SeqCst), 0);
        disk.fail_after(0);
        assert!(matches!(build(22), Err(StorageError::Io)));
        let attempted = lies.written.load(Ordering::SeqCst);
        assert!(attempted > 0);
        assert_eq!(first.get(&key).unwrap(), Some(vec![Value::Int(11)]));
        assert_eq!(lies.reads.load(Ordering::SeqCst), 0);

        // Permit exactly one write. Without a pin it must save the first
        // dirty page. With a pin it must write the second page through.
        disk.fail_after(1);
        let second = build(22).unwrap();
        assert_eq!(lies.written.load(Ordering::SeqCst), 2 * attempted);
        let (resident, spilled, hot, cold) = if pinned { (&first, &second, 11, 22) } else { (&second, &first, 22, 11) };
        assert_eq!(resident.get(&key).unwrap(), Some(vec![Value::Int(hot)]));
        assert_eq!(lies.reads.load(Ordering::SeqCst), 0);
        drop(pin);

        // A read still succeeds when its attempt to evict the dirty
        // resident fails. Neither page may be lost or swapped.
        assert_eq!(spilled.get(&key).unwrap(), Some(vec![Value::Int(cold)]));
        assert_eq!(lies.reads.load(Ordering::SeqCst), 1);
        assert_eq!(lies.written.load(Ordering::SeqCst), 3 * attempted);
        assert_eq!(resident.get(&key).unwrap(), Some(vec![Value::Int(hot)]));
        assert_eq!(lies.reads.load(Ordering::SeqCst), 1);
        disk.fail_after(1);
        assert_eq!(spilled.get(&key).unwrap(), Some(vec![Value::Int(cold)]));
        assert_eq!(lies.written.load(Ordering::SeqCst), 4 * attempted);
        assert_eq!(resident.get(&key).unwrap(), Some(vec![Value::Int(hot)]));
        assert_eq!(lies.reads.load(Ordering::SeqCst), 3);
    }
}

/// A database whose table spans many leaves, nearly all of them in the
/// page file only. Returns it with the sum that the honest file gives.
fn setup(lies: &Arc<Lies>) -> (Database, i64) {
    let vfs = LyingVfs { inner: SimVfs::new(), lies: lies.clone() };
    let opts = Options { pool_pages: 1, checkpoint_bytes: u64::MAX, ..Options::default() };
    let db = Database::open_with(Arc::new(vfs) as Arc<dyn Vfs>, opts).unwrap();
    let mut c = db.connect();
    c.execute("CREATE TABLE t (id INTEGER PRIMARY KEY, a INTEGER)").unwrap();
    c.execute("BEGIN").unwrap();
    for i in 0..20_000i64 {
        c.execute_with("INSERT INTO t VALUES (?, ?)", &[i.into(), (i * 7 % 1000).into()]).unwrap();
    }
    c.execute("COMMIT").unwrap();
    let sum = total(&db).unwrap();
    (db, sum)
}

fn total(db: &Database) -> clank::Result<i64> {
    let r = db.connect().query("SELECT sum(a) FROM t", &[])?;
    match r.rows.as_slice() {
        [row] => match row.as_slice() {
            [Value::Int(s)] => Ok(*s),
            other => panic!("unexpected row {other:?}"),
        },
        other => panic!("unexpected rows {other:?}"),
    }
}

fn assert_corrupt(r: clank::Result<impl std::fmt::Debug>) {
    match r {
        Err(Error::Corrupt(_)) => {},
        other => panic!("expected Error::Corrupt, got {other:?}"),
    }
}

#[test]
fn flipped_page_bit_is_detected() {
    let lies = Arc::new(Lies::default());
    let (db, _) = setup(&lies);
    lies.mode.store(FLIP, Ordering::SeqCst);
    assert_corrupt(total(&db));
}

#[test]
fn misdirected_page_read_is_detected() {
    let lies = Arc::new(Lies::default());
    let (db, sum) = setup(&lies);
    lies.mode.store(MISDIRECT, Ordering::SeqCst);
    assert_corrupt(total(&db));
    assert!(lies.misdirected.load(Ordering::SeqCst) > 0, "no read was misdirected");
    lies.mode.store(HONEST, Ordering::SeqCst);
    assert_eq!(total(&db).unwrap(), sum);
}

#[test]
fn checkpoint_from_a_wrong_page_fails() {
    let lies = Arc::new(Lies::default());
    let (db, _) = setup(&lies);
    lies.mode.store(MISDIRECT, Ordering::SeqCst);
    assert_corrupt(db.checkpoint());
    assert!(lies.misdirected.load(Ordering::SeqCst) > 0, "no read was misdirected");
}

#[test]
fn limit_stops_page_reads_and_group_state_crosses_windows() {
    let lies = Arc::new(Lies::default());
    let (db, sum) = setup(&lies);
    let mut c = db.connect();
    lies.reads.store(0, Ordering::SeqCst);
    assert_eq!(c.query("SELECT id FROM t ORDER BY id LIMIT 1", &[]).unwrap().rows, vec![vec![Value::Int(0)]]);
    let first = lies.reads.swap(0, Ordering::SeqCst);
    assert!(first <= 1);
    let rows = c.query("SELECT count(*), count(DISTINCT a), sum(a) FROM t", &[]).unwrap().rows;
    assert_eq!(rows, vec![vec![Value::Int(20000), 1000.into(), sum.into()]]);
    let full = lies.reads.load(Ordering::SeqCst);
    assert!(full > 4);
    eprintln!("page reads for LIMIT 1 = {first}, full aggregation = {full}");
    let rows = c.query("SELECT id FROM t WHERE a = 0 ORDER BY id LIMIT 3 OFFSET 7", &[]).unwrap().rows;
    assert_eq!(rows, vec![vec![Value::Int(7000)], vec![8000.into()], vec![9000.into()]]);
    let rows = c.query("SELECT a, count(*) FROM t GROUP BY a ORDER BY a", &[]).unwrap().rows;
    assert_eq!(rows, (0..1000i64).map(|i| vec![i.into(), Value::Int(20)]).collect::<Vec<_>>());
}

#[test]
fn failed_later_index_window_is_never_published() {
    let lies = Arc::new(Lies::default());
    let (db, sum) = setup(&lies);
    let mut c = db.connect();
    let create = "CREATE INDEX by_a ON t(a, id)";
    // With one frame and a clean source, only a new index can write.
    // The full-table builder would finish reading before its first write.
    lies.reads.store(0, Ordering::SeqCst);
    lies.mode.store(FLIP_AFTER_WRITE, Ordering::SeqCst);
    assert_corrupt(c.execute(create));
    assert_eq!(lies.mode.swap(HONEST, Ordering::SeqCst), FLIP);
    assert!(lies.reads.load(Ordering::SeqCst) > 1);
    assert_eq!(total(&db).unwrap(), sum);
    c.execute(create).unwrap();
    // Secondary order interleaves rows from opposite ends of the table.
    for i in [0i64, 1, 16_383, 16_384, 19_999] {
        let r = c.query("SELECT id FROM t WHERE a = ? AND id = ?", &[(i * 7 % 1000).into(), i.into()]).unwrap();
        assert_eq!(r.rows, vec![vec![Value::Int(i)]]);
    }
}

#[test]
fn page_handles_do_not_alias_across_caches() {
    use clank::pages::PageCache;
    use clank_spec::{ColType, Key, KeyOp};
    use clank_store::{Pages, Storage, StorageError, Tree};

    for frames in [1, 0] {
        let make = |value| {
            let vfs: Arc<dyn Vfs> = Arc::new(SimVfs::new());
            let cache = Arc::new(PageCache::open(&vfs, frames, false).unwrap());
            let tree = Tree::new(&cache, vec![ColType::Int]).unwrap();
            let op = KeyOp { key: Key::int(42), row: Some(vec![Value::Int(value)]) };
            (cache, tree.apply(&[op]).unwrap())
        };
        // Same page number, shape, schema and key bounds, different data.
        let (a, first) = make(11);
        let (b, second) = make(22);
        first
            .fold_pages((), &|(), r| {
                assert_eq!(a.load(r)?.row(0).unwrap(), [Value::Int(11)]);
                assert_eq!(b.load(r).map(|l| l.row(0).unwrap()), Err(StorageError::Corrupt));
                Ok::<_, StorageError>(())
            })
            .unwrap();
        assert_eq!(second.get(&Key::int(42)).unwrap(), Some(vec![Value::Int(22)]));
    }
}

#[test]
fn count_reads_the_snapshot_root_without_fetching_leaves() {
    let lies = Arc::new(Lies::default());
    let (db, _) = setup(&lies);
    let mut c = db.connect();
    lies.reads.store(0, Ordering::SeqCst);
    assert_eq!(c.query("SELECT count(*) FROM t", &[]).unwrap().rows, vec![vec![Value::Int(20_000)]]);
    assert_eq!(c.query("SELECT count(*) + ? FROM t", &[3.into()]).unwrap().rows, vec![vec![Value::Int(20_003)]]);
    assert!(c.query("SELECT count(*) FROM t LIMIT 1 OFFSET 1", &[]).unwrap().rows.is_empty());
    assert_eq!(lies.reads.load(Ordering::SeqCst), 0);
    assert_eq!(c.query("SELECT count(*) FROM t WHERE a = 0", &[]).unwrap().rows, vec![vec![Value::Int(20)]]);
    assert!(lies.reads.load(Ordering::SeqCst) > 0);
}

#[test]
fn count_tracks_phantoms_and_local_changes_after_recovery() {
    let dir = tempfile::tempdir().unwrap();
    let sql = "SELECT count(*) FROM t";
    let count = |c: &mut clank::Connection, n: i64| {
        assert_eq!(c.query(sql, &[]).unwrap().rows, vec![vec![Value::Int(n)]]);
    };
    {
        let db = Database::open(dir.path()).unwrap();
        let mut a = db.connect();
        a.execute("CREATE TABLE t(k TEXT, id INTEGER, v INTEGER, PRIMARY KEY(k,id))").unwrap();
        a.execute("CREATE INDEX i ON t(v)").unwrap();
        a.execute("BEGIN").unwrap();
        count(&mut a, 0);
        db.connect().execute("INSERT INTO t VALUES ('A',1,NULL)").unwrap();
        count(&mut a, 0);
        a.execute("INSERT INTO t VALUES ('B',2,3)").unwrap();
        count(&mut a, 1);
        assert_eq!(a.execute("COMMIT").unwrap_err(), Error::Conflict);
        count(&mut a, 1);
        db.checkpoint().unwrap();
        a.execute("INSERT INTO t VALUES ('C',3,4)").unwrap();
    }
    let db = Database::open(dir.path()).unwrap();
    let mut c = db.connect();
    count(&mut c, 2);
    assert_eq!(c.query("SELECT count(v) FROM t", &[]).unwrap().rows, vec![vec![Value::Int(1)]]);
    c.execute("BEGIN").unwrap();
    c.execute("DELETE FROM t WHERE v = 4").unwrap();
    count(&mut c, 1);
    c.execute("ROLLBACK").unwrap();
    count(&mut c, 2);
    c.execute("BEGIN").unwrap();
    count(&mut c, 2);
    db.connect().execute("DELETE FROM t WHERE v = 4").unwrap();
    count(&mut c, 2);
    c.execute("INSERT INTO t VALUES ('B',2,3)").unwrap();
    assert_eq!(c.execute("COMMIT").unwrap_err(), Error::Conflict);
}

#[test]
fn competing_indexes_avoid_full_scan_after_wide_match() {
    // Reprice and re-evaluate the same cached query. Limit the pool to
    // one frame, so the first range alone would force a full base scan.
    #[derive(Debug, Default)]
    struct Policy(std::sync::atomic::AtomicBool);
    impl clank::ScanPolicy for Policy {
        fn use_index(&self, _: u32, _: u32, columns: &[usize]) -> bool {
            columns == [1] || self.0.load(Ordering::SeqCst)
        }
    }
    let lies = Arc::new(Lies::default());
    let policy = Arc::new(Policy::default());
    let vfs = LyingVfs { inner: SimVfs::new(), lies: lies.clone() };
    let opts = Options { pool_pages: 1, scan_policy: Some(policy.clone()), ..Options::default() };
    let db = Database::open_with(Arc::new(vfs), opts).unwrap();
    let mut c = db.connect();
    c.execute("CREATE TABLE t(id INTEGER PRIMARY KEY, x INTEGER, y TEXT)").unwrap();
    c.execute("BEGIN").unwrap();
    for i in 0..10_000i64 {
        c.execute_with("INSERT INTO t VALUES (?,1,?)", &[i.into(), format!("k{i}").into()]).unwrap();
    }
    c.execute("COMMIT").unwrap();
    c.execute("CREATE INDEX broad ON t(x)").unwrap();
    c.execute("CREATE INDEX narrow ON t(y)").unwrap();
    let sql = "SELECT id FROM t WHERE x=1 AND y=?";
    let mut run = |both| {
        policy.0.store(both, Ordering::SeqCst);
        lies.reads.store(0, Ordering::SeqCst);
        assert_eq!(c.query(sql, &["k4321".into()]).unwrap().rows, vec![vec![Value::Int(4321)]]);
        lies.reads.load(Ordering::SeqCst)
    };
    let first = run(false);
    let chosen = run(true);
    eprintln!("page reads with broad index alone {first}, competing indexes {chosen}");
    assert!(chosen < first);
    assert!(chosen <= 3); // one page from each index, one base page
}

#[test]
fn incremental_tree_roundtrip() {
    use clank::pages::{image::TreeFile, PageCache};
    use clank::vfs::StdVfs;
    use clank_spec::{ColType::*, KeyCol, KeyDef, KeyOp};
    use clank_store::{Keyed, Tree};
    let dir = tempfile::tempdir().unwrap();
    let vfs: Arc<dyn Vfs> = Arc::new(StdVfs::new(dir.path()).unwrap());
    let schema = || vec![Int, Int, Text];
    let pk = KeyDef {
        cols: vec![KeyCol { ty: Text, desc: true, nullable: false }, KeyCol { ty: Int, desc: false, nullable: false }],
        idx: vec![2, 0],
    };
    let op = |i, value| {
        let row = vec![Value::Int(i), Value::Int(value), Value::Text(vec![0, 255, 1])];
        KeyOp { key: pk.key_of(&row).unwrap(), row: Some(row) }
    };
    let (old, full) = {
        let cache = Arc::new(PageCache::open(&vfs, 0, false).unwrap());
        let tree = Keyed::<Tree<PageCache>>::new(&cache, schema(), Some(pk.clone())).unwrap();
        let ops: Vec<_> = (0..40000).map(|i| op(i, i)).collect();
        let tree = tree.apply_checked(&ops).unwrap().unwrap();
        let f = vfs.create("images").unwrap();
        let mut images = TreeFile::new(f.clone());
        let root = images.append(&cache, &tree, 1).unwrap();
        vfs.sync_dir().unwrap();
        (root, f.len().unwrap())
    };
    let f = vfs.open("images").unwrap();
    let mut images = TreeFile::new(f.clone());
    let cache = Arc::new(PageCache::open(&vfs, 0, false).unwrap());
    let read = |images: &mut TreeFile, root| images.restore(root, cache.clone(), schema(), Some(pk.clone()));
    let tree = read(&mut images, old).unwrap();
    assert_eq!(tree.row_count(), 40000);
    for i in [0, 511, 512, 1024, 21567, 39999] {
        assert_eq!(tree.get(&op(i, i).key).unwrap(), op(i, i).row);
    }
    images.append(&cache, &tree, 2).unwrap();
    let before = f.len().unwrap();
    assert_eq!(before - full, 4096);
    let edit = op(21567, -1);
    let updated = tree.apply_checked(&[edit]).unwrap().unwrap();
    let new = images.append(&cache, &updated, 3).unwrap();
    let delta = f.len().unwrap() - before;
    eprintln!("full {full}, one edit {delta}");
    assert!(delta < full / 16);
    let key = op(21567, 0).key;
    assert_eq!(read(&mut images, new).unwrap().get(&key).unwrap(), op(21567, -1).row);
    assert_eq!(read(&mut images, old).unwrap().get(&key).unwrap(), op(21567, 21567).row);
    let mut wrong = pk.clone();
    wrong.idx[1] = 1;
    assert!(matches!(images.restore(new, cache.clone(), schema(), Some(wrong)), Err(Error::Corrupt(_))));
    assert!(matches!(images.restore(old, cache.clone(), vec![Text, Int, Int], None), Err(Error::Corrupt(_))));
    f.write_at(before, &[0]).unwrap();
    assert!(matches!(read(&mut images, new), Err(Error::Corrupt(_))));
    assert_eq!(read(&mut images, old).unwrap().get(&key).unwrap(), op(21567, 21567).row);
    f.write_at(full - 4096, &[0]).unwrap();
    assert!(matches!(read(&mut images, old), Err(Error::Corrupt(_))));
}

#[test]
fn index_tree_roundtrip() {
    use clank::pages::{image::TreeFile, PageCache};
    use clank_spec::{Key, KeyOp};
    use clank_store::{Keyed, Tree};
    let vfs: Arc<dyn Vfs> = Arc::new(SimVfs::new());
    let cache = Arc::new(PageCache::open(&vfs, 1, false).unwrap());
    let mut images = TreeFile::new(vfs.create("images").unwrap());
    let tree = Keyed::<Tree<PageCache>>::new(&cache, vec![], None).unwrap();
    let empty = images.append(&cache, &tree, 1).unwrap();
    let ops: Vec<_> =
        (0u32..2049).map(|i| KeyOp { key: Key::B(i.to_be_bytes().to_vec()), row: Some(vec![]) }).collect();
    let tree = tree.apply_checked(&ops).unwrap().unwrap();
    let root = images.append(&cache, &tree, 2).unwrap();
    let restored = images.restore(root, cache.clone(), vec![], None).unwrap();
    assert_eq!(restored.row_count(), ops.len());
    for op in ops {
        assert_eq!(restored.get(&op.key).unwrap(), op.row);
    }
    assert_eq!(images.restore(empty, cache, vec![], None).unwrap().row_count(), 0);
}

#[test]
fn tree_append_power_cuts() {
    use clank::pages::{image::TreeFile, PageCache};
    use clank_spec::{ColType, Key, KeyOp};
    use clank_store::{Keyed, Tree};

    let scratch: Arc<dyn Vfs> = Arc::new(SimVfs::new());
    let cache = Arc::new(PageCache::open(&scratch, 0, false).unwrap());
    let schema = || vec![ColType::Int];
    let op = |i, v| KeyOp { key: Key::int(i), row: Some(vec![Value::Int(v)]) };
    let tree = Keyed::<Tree<PageCache>>::new(&cache, schema(), None).unwrap();
    let rows: Vec<_> = (0..2048).map(|i| op(i, i)).collect();
    let tree = tree.apply_checked(&rows).unwrap().unwrap();
    let changed = tree.apply_checked(&[op(0, -1), op(2047, -2)]).unwrap().unwrap();
    let sim = SimVfs::new();
    let mut image = TreeFile::new(sim.create("data").unwrap());
    let old = image.append(&cache, &tree, 1).unwrap();
    sim.sync_dir().unwrap();
    let start = sim.ops();
    image.append(&cache, &changed, 2).unwrap();
    let steps = sim.ops() - start;
    assert!(steps >= 4);
    for cut in 0..=steps {
        let disk = SimVfs::new();
        let mut writer = TreeFile::new(disk.create("data").unwrap());
        let first = writer.append(&cache, &tree, 1).unwrap();
        disk.sync_dir().unwrap();
        disk.fail_after(cut);
        let last = writer.append(&cache, &changed, 2);
        assert_eq!(last.is_ok(), cut == steps);
        for seed in 0..8 {
            let after = disk.crash_image(seed);
            let mut reader = TreeFile::new(after.open("data").unwrap());
            let prior = reader.restore(first, cache.clone(), schema(), None).unwrap();
            assert_eq!(prior.get(&Key::int(0)).unwrap(), op(0, 0).row);
            assert_eq!(prior.get(&Key::int(2047)).unwrap(), op(2047, 2047).row);
            if let Ok(root) = last {
                let current = reader.restore(root, cache.clone(), schema(), None).unwrap();
                assert_eq!(current.get(&Key::int(0)).unwrap(), op(0, -1).row);
                assert_eq!(current.get(&Key::int(2047)).unwrap(), op(2047, -2).row);
            }
        }
    }
    assert_eq!(image.restore(old, cache, schema(), None).unwrap().row_count(), 2048);
}

#[test]
fn loader_rejects_bad_page_boundaries() {
    use clank::pages::PageCache;
    use clank_spec::Key;
    use clank_store::{Leaf, StorageError, TreeLoader, LEAF_MAX};
    let vfs: Arc<dyn Vfs> = Arc::new(SimVfs::new());
    let cache = Arc::new(PageCache::open(&vfs, 0, false).unwrap());
    let loader = || TreeLoader::new(cache.clone(), vec![], None);
    let leaf = |start, n| {
        let keys: Vec<_> = (start..).take(n).map(Key::int).collect();
        Arc::new(Leaf::from_rows(&[], &keys, &vec![vec![]; n]))
    };
    for bad in [leaf(0, 0), leaf(0, LEAF_MAX + 1)] {
        assert!(matches!(loader().push(bad), Err(StorageError::Corrupt)));
    }
    for start in [-2, 0, 1] {
        let left = loader().push(leaf(0, 2)).unwrap();
        assert!(matches!(left.push(leaf(start, 2)), Err(StorageError::Corrupt)));
    }
    assert!(loader().push(leaf(0, LEAF_MAX)).unwrap().push(leaf(1024, 1)).is_ok());
}

#[test]
fn join_pricing_uses_physical_leaf_occupancy() {
    use clank::optimizer::{JoinCosts, JoinInputs, JoinWork};
    #[derive(Debug, Default)]
    struct Counts(AtomicU64);
    impl clank::ScanPolicy for Counts {
        fn join_cost(&self, input: JoinInputs, work: JoinWork) -> u128 {
            self.0.store(input.leaves as u64, Ordering::SeqCst);
            JoinCosts::default().price(input, work, 0)
        }
    }
    let lies = Arc::new(Lies::default());
    let policy = Arc::new(Counts::default());
    let vfs = LyingVfs { inner: SimVfs::new(), lies: lies.clone() };
    let opts = Options { pool_pages: 0, scan_policy: Some(policy.clone()), ..Options::default() };
    let db = Database::open_with(Arc::new(vfs), opts).unwrap();
    let mut c = db.connect();
    c.execute("CREATE TABLE t(id INTEGER PRIMARY KEY, v TEXT)").unwrap();
    let values: Vec<_> = (0..140).map(|i| format!("({i},'')")).collect();
    c.execute(&format!("INSERT INTO t VALUES {}", values.join(","))).unwrap();
    for wide in [false, true] {
        if wide {
            c.execute(&format!("UPDATE t SET v='{}'", "x".repeat(4096))).unwrap();
        }
        // With no resident frames a full scan must read each leaf once.
        lies.reads.store(0, Ordering::SeqCst);
        c.query("SELECT sum(id) FROM t", &[]).unwrap();
        let full = lies.reads.load(Ordering::SeqCst);
        assert_eq!(full > 1, wide);
        policy.0.store(0, Ordering::SeqCst);
        c.query("SELECT a.id FROM t a JOIN t b ON a.id=b.id WHERE a.id<3", &[]).unwrap();
        assert_eq!(policy.0.load(Ordering::SeqCst), full);
    }
}

#[test]
fn join_cost_avoids_repeated_page_decodes() {
    use clank::optimizer::{JoinCosts, JoinInputs, JoinWork, DEFAULT_PAGE_READ};
    #[derive(Debug, Default)]
    struct Policy(std::sync::atomic::AtomicBool);
    impl clank::ScanPolicy for Policy {
        fn join_cost(&self, input: JoinInputs, work: JoinWork) -> u128 {
            assert_eq!(input.frames, 0);
            let read = if self.0.load(Ordering::SeqCst) { DEFAULT_PAGE_READ } else { 0 };
            JoinCosts::default().price(input, work, read)
        }
    }
    let lies = Arc::new(Lies::default());
    let policy = Arc::new(Policy::default());
    let vfs = LyingVfs { inner: SimVfs::new(), lies: lies.clone() };
    let opts = Options { pool_pages: 0, scan_policy: Some(policy.clone()), ..Options::default() };
    let db = Database::open_with(Arc::new(vfs), opts).unwrap();
    let mut c = db.connect();
    c.execute("CREATE TABLE t(id INTEGER PRIMARY KEY, g INTEGER, v INTEGER)").unwrap();
    let permute = |i: i64| i * 7919 % 10000;
    for start in (0..10000).step_by(500) {
        let values: Vec<_> = (start..start + 500).map(|i| format!("({i},{},{i})", permute(i))).collect();
        c.execute(&format!("INSERT INTO t VALUES {}", values.join(","))).unwrap();
    }
    c.execute("CREATE INDEX iv ON t(v)").unwrap();
    for (key, n) in [("id", 512), ("v", 256)] {
        let sql = format!("SELECT b.g FROM t a JOIN t b ON a.g=b.{key} WHERE a.id<?");
        let mut run = |read, count| {
            policy.0.store(read, Ordering::SeqCst);
            lies.reads.store(0, Ordering::SeqCst);
            let rows = c.query(&sql, &[Value::Int(count)]).unwrap().rows;
            let want: Vec<_> = (0..count).map(|i| vec![Value::Int(permute(permute(i)))]).collect();
            assert_eq!(rows, want);
            lies.reads.load(Ordering::SeqCst)
        };
        let cpu = run(false, n);
        let priced = run(true, n);
        let small = run(true, 2);
        eprintln!("{key}: CPU only {cpu}, priced {priced}, rebound {small}");
        assert!(priced * 8 < cpu);
        assert!(small < priced);
    }
    // A right-only equality selects one row. Price that range as the
    // build alternative even when a different key supplies the probe.
    policy.0.store(true, Ordering::SeqCst);
    let mut max_reads = 0;
    for (fixed, binding) in [("id", "v"), ("v", "id")] {
        let sql = format!("SELECT a.id FROM t a JOIN t b ON a.g=b.{binding} WHERE a.id<? AND b.{fixed}=?");
        for n in [8, 32] {
            lies.reads.store(0, Ordering::SeqCst);
            let rows = c.query(&sql, &[Value::Int(n), Value::Int(permute(2))]).unwrap().rows;
            assert_eq!(rows, vec![vec![Value::Int(2)]]);
            let reads = lies.reads.load(Ordering::SeqCst);
            eprintln!("fixed {fixed}, {n} bindings: {reads} page reads");
            max_reads = max_reads.max(reads);
        }
    }
    // A one-sided bound can also describe an empty range even though
    // its integer span is greater than the table cardinality.
    for n in [8, 32] {
        lies.reads.store(0, Ordering::SeqCst);
        let sql = "SELECT a.id FROM t a JOIN t b ON a.g=b.v WHERE a.id<? AND b.id>10000";
        assert!(c.query(sql, &[Value::Int(n)]).unwrap().rows.is_empty());
        max_reads = max_reads.max(lies.reads.load(Ordering::SeqCst));
    }
    // Many consecutive candidates in one leaf cost one leaf to build.
    lies.reads.store(0, Ordering::SeqCst);
    let sql = "SELECT a.id FROM t a JOIN t b ON a.g=b.v WHERE a.id<8 AND b.id BETWEEN 0 AND 99";
    assert_eq!(c.query(sql, &[]).unwrap().rows, vec![vec![Value::Int(0)]]);
    max_reads = max_reads.max(lies.reads.load(Ordering::SeqCst));
    // One left leaf, one index leaf and one base leaf, with room
    // for a separate range estimate before the build.
    assert!(max_reads <= 5, "filtered joins took up to {max_reads} reads");
}

#[test]
fn join_feedback_distinguishes_local_and_scattered_probes() {
    let lies = Arc::new(Lies::default());
    let vfs = LyingVfs { inner: SimVfs::new(), lies: lies.clone() };
    let db = Database::open_with(Arc::new(vfs), Options { pool_pages: 8, ..Options::default() }).unwrap();
    let mut c = db.connect();
    c.execute("CREATE TABLE t(id INTEGER PRIMARY KEY, target INTEGER)").unwrap();
    let permute = |i: i64| i * 7919 % 10000;
    for start in (0..10000).step_by(500) {
        let values: Vec<_> = (start..start + 500).map(|i| format!("({i},{})", permute(i))).collect();
        c.execute(&format!("INSERT INTO t VALUES {}", values.join(","))).unwrap();
    }
    // Same prepared statement, different input order. Observe page I/O
    // through the file, independently of the optimizer's counters.
    c.execute("CREATE TABLE l(id INTEGER PRIMARY KEY, target INTEGER)").unwrap();
    let sql = "SELECT l.id,t.target FROM l JOIN t ON l.target=t.id ORDER BY l.id";
    for stride in [1, 7919, 0] {
        let key = |i: i64| i * stride % 10000;
        c.execute("DELETE FROM l").unwrap();
        let rows: Vec<_> = (0..512).map(|i| format!("({i},{})", key(i))).collect();
        c.execute(&format!("INSERT INTO l VALUES {}", rows.join(","))).unwrap();
        lies.reads.store(0, Ordering::SeqCst);
        let got = c.query(sql, &[]).unwrap().rows;
        let want: Vec<_> = (0..512).map(|i| vec![Value::Int(i), Value::Int(permute(key(i)))]).collect();
        assert_eq!(got, want);
        let reads = lies.reads.load(Ordering::SeqCst);
        eprintln!("stride {stride}: {reads} page reads");
        if stride == 7919 {
            assert!(reads < 40, "expected one scan after initial probes");
        } else {
            assert!(reads <= 4, "expected reuse without a full scan");
        }
    }
}

#[test]
fn snapshot_catalog_and_indexes_roundtrip() {
    use clank::pages::{image::TreeFile, PageCache};
    use clank::vfs::StdVfs;
    use clank::MemLimits;
    let dir = tempfile::tempdir().unwrap();
    let vfs: Arc<dyn Vfs> = Arc::new(StdVfs::new(dir.path()).unwrap());
    let by_tag = "SELECT k,n FROM t WHERE tag=? ORDER BY k,n";
    let args = [Value::from("new")];
    let (epoch, expected) = {
        let db = Database::open_with(Arc::new(SimVfs::new()), Options { pool_pages: 0, ..Options::default() }).unwrap();
        let mut c = db.connect();
        c.execute("CREATE TABLE t(k TEXT, n INTEGER, tag TEXT, PRIMARY KEY(k,n))").unwrap();
        c.execute("CREATE TABLE other(id INTEGER PRIMARY KEY, label TEXT)").unwrap();
        c.execute("CREATE TABLE empty(x INTEGER)").unwrap();
        c.execute("INSERT INTO other VALUES (1,'one'),(2,'two'),(3,NULL),(4,NULL)").unwrap();
        c.execute("CREATE UNIQUE INDEX ux ON other(label)").unwrap();
        for start in (0..10000).step_by(500) {
            let values: Vec<_> = (start..start + 500).map(|i| format!("('k',{i},'tag{}')", i % 19)).collect();
            c.execute(&format!("INSERT INTO t VALUES {}", values.join(","))).unwrap();
        }
        c.execute("CREATE INDEX ix ON t(tag)").unwrap();
        c.execute("CREATE TABLE gone(id INTEGER)").unwrap();
        c.execute("DROP TABLE gone").unwrap();
        let file = vfs.create("images").unwrap();
        let mut images = TreeFile::new(file.clone());
        let old = db.write_snapshot(&mut images).unwrap();
        vfs.sync_dir().unwrap();
        let full = file.len().unwrap();
        c.execute("UPDATE t SET tag='new' WHERE k='k' AND n=42").unwrap();
        c.execute("BEGIN").unwrap();
        c.execute("DELETE FROM other").unwrap();
        let new = db.write_snapshot(&mut images).unwrap();
        c.execute("ROLLBACK").unwrap();
        let delta = file.len().unwrap() - full;
        eprintln!("database image {full} bytes, changed {delta}");
        assert!(delta < full / 4);
        let expected = c.query(by_tag, &args).unwrap().rows;
        assert_eq!(expected, vec![vec![Value::from("k"), Value::Int(42)]]);
        for (name, token) in [("prior", old), ("latest", new)] {
            let f = vfs.create_new(name).unwrap();
            f.write_at(0, &token).unwrap();
            f.sync().unwrap();
        }
        vfs.sync_dir().unwrap();
        (db.epoch(), expected)
    };
    drop(vfs);
    let vfs: Arc<dyn Vfs> = Arc::new(StdVfs::new(dir.path()).unwrap());
    let old = vfs.open("prior").unwrap().read_all().unwrap();
    let new = vfs.open("latest").unwrap().read_all().unwrap();
    let mut images = TreeFile::new(vfs.open("images").unwrap());
    let cache = Arc::new(PageCache::open(&vfs, 0, false).unwrap());
    let read = |file: &mut TreeFile, token: &[u8]| file.restore_snapshot(token, cache.clone(), MemLimits::default());
    let a = read(&mut images, &old).unwrap();
    let b = read(&mut images, &new).unwrap();
    assert!(a.epoch() < b.epoch());
    assert_eq!(b.epoch(), epoch);
    assert_eq!(b.query(by_tag, &args).unwrap().rows, expected);
    assert!(a.query(by_tag, &args).unwrap().rows.is_empty());
    assert_eq!(b.query("SELECT count(*) FROM t", &[]).unwrap().rows, vec![vec![Value::Int(10000)]]);
    assert_eq!(b.query("SELECT id FROM other WHERE label='two'", &[]).unwrap().rows, vec![vec![Value::Int(2)]]);
    assert!(b.query("SELECT * FROM empty", &[]).unwrap().rows.is_empty());
    assert!(b.query("DELETE FROM other", &[]).is_err());
    assert!(b.query("SELECT 1; DELETE FROM t", &[]).is_err());
    for i in 0..new.len() {
        let mut bad = new.clone();
        bad[i] ^= 1;
        assert!(matches!(read(&mut images, &bad), Err(Error::Corrupt(_))));
        assert!(matches!(read(&mut images, &new[..i]), Err(Error::Corrupt(_))));
    }
    assert!(matches!(
        images
            .restore_snapshot(&new, cache, MemLimits { query: 1, ..MemLimits::default() })
            .unwrap()
            .query("SELECT * FROM t", &[]),
        Err(Error::OutOfMemory)
    ));
    let state = b.into_state();
    assert_eq!(state.catalog.indexes().count(), 2);
    assert_eq!(state.catalog.next_id, 7);
    assert_eq!(state.tables.indexed(state.catalog.lookup("t").unwrap().id).unwrap().indexes().len(), 1);
}

#[test]
fn snapshot_power_cuts_keep_catalog_and_data_together() {
    use clank::pages::{image::TreeFile, PageCache};
    use clank::MemLimits;
    let db = Database::open_with(Arc::new(SimVfs::new()), Options::default()).unwrap();
    let mut c = db.connect();
    c.execute("CREATE TABLE t(id INTEGER PRIMARY KEY, label TEXT)").unwrap();
    c.execute("INSERT INTO t VALUES (1,'old')").unwrap();
    c.execute("CREATE INDEX ix ON t(label)").unwrap();
    // Start each cut with the same synced file. Reopening the writer
    // discards all cache hints, so even the new leaves must reach disk.
    let initial = SimVfs::new();
    let old = db.write_snapshot(&mut TreeFile::new(initial.create("image").unwrap())).unwrap();
    initial.sync_dir().unwrap();
    c.execute("BEGIN").unwrap();
    c.execute("UPDATE t SET label='new' WHERE id=1").unwrap();
    c.execute("CREATE TABLE another(id INTEGER PRIMARY KEY)").unwrap();
    c.execute("INSERT INTO another VALUES (2)").unwrap();
    c.execute("COMMIT").unwrap();
    let export = |disk: &SimVfs| {
        let mut file = TreeFile::new(disk.open("image").unwrap());
        db.write_snapshot(&mut file)
    };
    let scratch: Arc<dyn Vfs> = Arc::new(SimVfs::new());
    let cache = Arc::new(PageCache::open(&scratch, 1, false).unwrap());
    let measure = initial.crash_image(0);
    let start = measure.ops();
    let new = export(&measure).unwrap();
    let steps = measure.ops() - start;
    assert!(steps >= 6);
    for cut in 0..=steps {
        let disk = initial.crash_image(0);
        disk.fail_after(cut);
        let token = export(&disk);
        assert_eq!(token.is_ok(), cut == steps);
        for seed in 0..8 {
            let after = disk.crash_image(seed);
            let mut reader = TreeFile::new(after.open("image").unwrap());
            let read = |file: &mut TreeFile, t: &[u8]| file.restore_snapshot(t, cache.clone(), MemLimits::default());
            let prior = read(&mut reader, &old).unwrap();
            assert_eq!(prior.query("SELECT id FROM t WHERE label='old'", &[]).unwrap().rows, vec![vec![Value::Int(1)]]);
            assert!(prior.query("SELECT * FROM another", &[]).is_err());
            // Even when the caller tries the future root from the intact
            // reference run, it must either fail or give a complete cut.
            match read(&mut reader, &new) {
                Ok(snapshot) => {
                    assert_eq!(snapshot.epoch(), db.epoch());
                    assert_eq!(
                        snapshot.query("SELECT id FROM t WHERE label='new'", &[]).unwrap().rows,
                        vec![vec![Value::Int(1)]]
                    );
                    assert_eq!(snapshot.query("SELECT * FROM another", &[]).unwrap().rows, vec![vec![Value::Int(2)]]);
                },
                Err(Error::Corrupt(_)) if token.is_err() => {},
                _ => panic!("invalid recovery at cut {cut}, seed {seed}"),
            }
        }
    }
}

#[test]
fn snapshot_replay_maintains_secondary_keys() {
    use clank::pages::{image::TreeFile, PageCache};
    use clank::txn::{RowIds, Txn};
    use clank::{MemLimits, Output};
    use clank_spec::Key;
    use clank_wal::{EpochRecord, LogOp};
    let db = Database::open_with(Arc::new(SimVfs::new()), Options::default()).unwrap();
    let mut c = db.connect();
    c.execute("CREATE TABLE t(id INTEGER PRIMARY KEY, v TEXT)").unwrap();
    c.execute("INSERT INTO t VALUES (1,'x'),(2,'x'),(3,NULL)").unwrap();
    c.execute("CREATE INDEX ix ON t(v)").unwrap();
    let vfs: Arc<dyn Vfs> = Arc::new(SimVfs::new());
    let mut image = TreeFile::new(vfs.create("images").unwrap());
    let token = db.write_snapshot(&mut image).unwrap();
    let cache = Arc::new(PageCache::open(&vfs, 0, false).unwrap());
    let mut state = image.restore_snapshot(&token, cache, MemLimits::default()).unwrap().into_state();
    let table = state.catalog.lookup("t").unwrap().id;
    let put = |id| LogOp::Put { table, key: Key::int(id), row: vec![Value::Int(id), Value::from("y")] };
    let record =
        EpochRecord { epoch: state.epoch + 1, ops: vec![put(1), LogOp::Del { table, key: Key::int(2) }, put(4)] };
    clank::state::replay_records(&mut state, [record]).unwrap();
    let mut txn = Txn::begin_query(Arc::new(state), None, MemLimits::default());
    let mut sql = clank::sql::prepare("SELECT id FROM t WHERE v=? ORDER BY id").unwrap();
    for (tag, expected) in [("x", vec![]), ("y", vec![vec![Value::Int(1)], vec![Value::Int(4)]])] {
        let out =
            clank::sql::exec_stmt(&mut txn, &RowIds::default(), &mut sql[0], &[Value::from(tag)], &mut 0).unwrap();
        let Output::Rows(rows) = out else { panic!("expected rows") };
        assert_eq!(rows.rows, expected);
    }
}

#[test]
fn snapshot_stale_length_cannot_overwrite_a_root() {
    use clank::pages::{image::TreeFile, PageCache};
    let db = Database::open_with(Arc::new(SimVfs::new()), Options::default()).unwrap();
    let vfs: Arc<dyn Vfs> = Arc::new(SimVfs::new());
    let file = vfs.create("images").unwrap();
    let mut c = db.connect();
    c.execute("CREATE TABLE t(id INTEGER PRIMARY KEY)").unwrap();
    c.execute("INSERT INTO t VALUES (1)").unwrap();
    let token = db.write_snapshot(&mut TreeFile::new(file.clone())).unwrap();
    let bytes = file.read_all().unwrap();
    c.execute("INSERT INTO t VALUES (2)").unwrap();
    for mode in [SHORT_LENGTH, LONG_LENGTH] {
        let lies = Arc::new(Lies::default());
        lies.mode.store(mode, Ordering::SeqCst);
        let mut images = TreeFile::new(Arc::new(LyingFile { inner: file.clone(), lies }));
        assert!(db.write_snapshot(&mut images).is_err());
        assert_eq!(file.read_all().unwrap(), bytes);
    }
    let cache = Arc::new(PageCache::open(&vfs, 0, false).unwrap());
    let cut = TreeFile::new(file).restore_snapshot(&token, cache, Default::default()).unwrap();
    assert_eq!(cut.query("SELECT * FROM t", &[]).unwrap().rows, vec![vec![Value::Int(1)]]);
}

#[test]
fn snapshot_append_preserves_every_known_prefix() {
    use clank::pages::{image::TreeFile, PageCache};
    use clank::vfs::SimRng;
    let vfs: Arc<dyn Vfs> = Arc::new(SimVfs::new());
    let cache = Arc::new(PageCache::open(&vfs, 0, false).unwrap());
    let db = Database::open_with(Arc::new(SimVfs::new()), Options::default()).unwrap();
    let mut c = db.connect();
    c.execute("CREATE TABLE t(id INTEGER PRIMARY KEY, v TEXT)").unwrap();
    let inner = vfs.create("data").unwrap();
    let lies = Arc::new(Lies::default());
    let file = Arc::new(LyingFile { inner: inner.clone(), lies: lies.clone() });
    let mut writer = TreeFile::new(file.clone());
    let first = db.write_snapshot(&mut writer).unwrap();
    let mut rng = SimRng::new(0x415050454e44);
    for id in 0..12 {
        c.execute_with("INSERT INTO t VALUES(?,?)", &[Value::Int(id), Value::Text(vec![42; rng.below(8192) as usize])])
            .unwrap();
        let latest = db.write_snapshot(&mut writer).unwrap();
        let original = inner.read_all().unwrap();
        let n = inner.len().unwrap();
        let mut reopened = TreeFile::new(file.clone());
        // Restoring an older snapshot cannot reduce the protected prefix.
        for token in [&latest, &first] {
            reopened.restore_snapshot(token, cache.clone(), Default::default()).unwrap();
        }
        // The root alone establishes a lower bound. Subsequent child
        // read failure must not make an older offset safe to write.
        let mut interrupted = TreeFile::new(file.clone());
        let root = u64::from_le_bytes(latest[..8].try_into().unwrap());
        lies.claimed.store(root * clank_wal::BLOCK_SIZE as u64, Ordering::SeqCst);
        lies.mode.store(FAIL_BELOW_ROOT, Ordering::SeqCst);
        assert!(matches!(interrupted.restore_snapshot(&latest, cache.clone(), Default::default()), Err(Error::Io(_))));
        let mut fresh = TreeFile::new(file.clone());
        let claims = [0, 1, 4095, 4096, n - 1, n - 4096, rng.below(n), rng.below(n), n + 1, n + 4096, u64::MAX];
        lies.writes.lock().unwrap().clear();
        for claimed in claims {
            lies.claimed.store(claimed, Ordering::SeqCst);
            for mode in [WRONG_LENGTH, FALSE_EOF, OVERSIZED_READ] {
                lies.mode.store(mode, Ordering::SeqCst);
                for f in [&mut writer, &mut reopened, &mut interrupted] {
                    assert!(db.write_snapshot(f).is_err(), "len {n}, claim {claimed}, mode {mode}");
                }
                // A fresh writer has no floor, so here the end probe
                // must report whether the claimed boundary is real.
                if mode != FALSE_EOF {
                    assert!(db.write_snapshot(&mut fresh).is_err());
                }
            }
        }
        assert!(lies.writes.lock().unwrap().is_empty());
        assert_eq!(inner.read_all().unwrap(), original);
        lies.mode.store(HONEST, Ordering::SeqCst);
        let snap = writer.restore_snapshot(&latest, cache.clone(), Default::default()).unwrap();
        assert_eq!(snap.query("SELECT count(*) FROM t", &[]).unwrap().rows, vec![vec![Value::Int(id + 1)]]);
    }
}

/// Measure recovery traffic through the page store, including rewrites to
/// recycled offsets. Capture the unindexed baseline on the same table.
#[test]
#[ignore = "large disk workload, run in release mode with --nocapture"]
fn indexed_reopen_page_traffic() {
    use clank::vfs::StdVfs;
    for stride in [1, 7919] {
        let dir = tempfile::tempdir().unwrap();
        {
            let db = Database::open(dir.path()).unwrap();
            let mut c = db.connect();
            c.execute("CREATE TABLE t(k TEXT PRIMARY KEY, s INTEGER)").unwrap();
            for start in (0..30_000).step_by(200) {
                let rows =
                    (start..start + 200).map(|i| format!("('{i:04096}',{})", i * stride % 30_000)).collect::<Vec<_>>();
                c.execute(&format!("INSERT INTO t VALUES {}", rows.join(","))).unwrap();
            }
            db.checkpoint().unwrap();
        }
        for indexed in [false, true] {
            let lies = Arc::new(Lies::default());
            let vfs = LyingVfs { inner: StdVfs::new(dir.path()).unwrap(), lies: lies.clone() };
            let db = Database::open_with(Arc::new(vfs), Options { pool_pages: 0, ..Options::default() }).unwrap();
            let read = lies.requested.load(Ordering::Relaxed);
            let written = lies.written.load(Ordering::Relaxed);
            eprintln!("stride={stride} indexed={indexed} read={read} written={written}");
            let mut c = db.connect();
            let rows = c.query("SELECT k FROM t WHERE s=?", &[Value::Int(123 * stride % 30_000)]).unwrap().rows;
            assert_eq!(rows, vec![vec![Value::Text(format!("{:04096}", 123).into_bytes())]]);
            if !indexed {
                c.execute("CREATE INDEX ix ON t(s)").unwrap();
                db.checkpoint().unwrap();
            }
        }
    }
}

#[test]
fn aggregate_is_independent_of_window_partition() {
    use std::sync::atomic::AtomicUsize;
    #[derive(Debug)]
    struct Window(AtomicUsize);
    impl clank::ScanPolicy for Window {
        fn window_pages(&self, _: u32, _: usize) -> usize {
            self.0.load(Ordering::Relaxed)
        }
    }

    let window = Arc::new(Window(AtomicUsize::new(1)));
    let db = Database::open_with(
        Arc::new(SimVfs::new()),
        Options { scan_policy: Some(window.clone()), ..Options::default() },
    )
    .unwrap();
    let mut c = db.connect();
    c.execute("CREATE TABLE t(id INTEGER PRIMARY KEY, g INTEGER, x INTEGER)").unwrap();
    let insert = format!("INSERT INTO t VALUES {}", vec!["(?,?,?)"; 512].join(","));
    c.execute("BEGIN").unwrap();
    for batch in 0..256i64 {
        let mut args = Vec::new();
        for j in 0..512 {
            let i = batch * 512 + j;
            // Each half overflows a narrow sum, but the complete sum is zero.
            let x = if batch < 128 { i64::MAX } else { -i64::MAX };
            args.extend([i.into(), if i % 13 == 0 { Value::Null } else { (i % 7).into() }, x.into()]);
        }
        c.execute_with(&insert, &args).unwrap();
    }
    c.execute("COMMIT").unwrap();
    let grouped =
        "SELECT g, count(*), count(DISTINCT id % 17), sum(DISTINCT x), min(id), max(id) FROM t GROUP BY g ORDER BY g";
    let expected = c.query(grouped, &[]).unwrap();
    assert_eq!(expected.rows.len(), 8);
    let regular = "SELECT g, count(*), sum(id), min(x), max(x) FROM t WHERE id % 3 <> 0 GROUP BY g ORDER BY g";
    let regular_expected = c.query(regular, &[]).unwrap();
    let fail = "SELECT sum(1 / (id - 110000)) FROM t";
    let error = c.query(fail, &[]).unwrap_err();
    assert!(matches!(error, Error::Eval(_)));
    // Include tiny serial windows, parallel windows with a short tail,
    // and a complete scan. Reuse the same cached plans throughout.
    for pages in [1, 41, 65, 79, 1024] {
        window.0.store(pages, Ordering::Relaxed);
        assert_eq!(c.query(grouped, &[]).unwrap(), expected);
        assert_eq!(c.query(regular, &[]).unwrap(), regular_expected);
        assert_eq!(c.query("SELECT sum(x) FROM t", &[]).unwrap().rows, vec![vec![0.into()]]);
        assert_eq!(
            c.query("SELECT sum(x), count(DISTINCT g) FROM t", &[]).unwrap().rows,
            vec![vec![0.into(), 7.into()]]
        );
        assert_eq!(c.query(fail, &[]).unwrap_err(), error);
    }
}

#[test]
fn unique_build_scans_pages_instead_of_probing_rows() {
    let lies = Arc::new(Lies::default());
    let vfs = LyingVfs { inner: SimVfs::new(), lies: lies.clone() };
    let db = Database::open_with(Arc::new(vfs), Options { pool_pages: 0, ..Options::default() }).unwrap();
    let mut c = db.connect();
    c.execute("CREATE TABLE t(id INTEGER PRIMARY KEY, label TEXT, n INTEGER)").unwrap();
    let values = (0..4096).map(|i| format!("({i},'x{}',{})", i % 16, i / 16)).collect::<Vec<_>>();
    c.execute(&format!("INSERT INTO t VALUES {}", values.join(","))).unwrap();
    lies.reads.store(0, Ordering::SeqCst);
    c.execute("CREATE UNIQUE INDEX ux ON t(label,n)").unwrap();
    let reads = lies.reads.load(Ordering::SeqCst);
    eprintln!("4096 rows, {reads} page reads");
    assert!(reads < 32);
    assert!(matches!(c.execute("INSERT INTO t VALUES (5000,'x0',0)"), Err(Error::Constraint(_))));
}

#[test]
fn snapshot_loader_checks_non_key_nulls() {
    use clank::pages::PageCache;
    use clank_spec::{ColDef, ColType, Key, TableDef};
    use clank_state::TableLoader;
    use clank_store::{Leaf, StorageError};

    let vfs: Arc<dyn Vfs> = Arc::new(SimVfs::new());
    let cache = Arc::new(PageCache::open(&vfs, 0, false).unwrap());
    for (ty, value) in [(ColType::Text, Value::from("")), (ColType::Int, Value::Int(0))] {
        let mut def = TableDef {
            id: 1,
            name: b"t".to_vec(),
            cols: vec![
                ColDef { name: b"id".to_vec(), ty: ColType::Int, not_null: true },
                ColDef { name: b"v".to_vec(), ty, not_null: false },
            ],
            pk: vec![0],
            on: 0,
            unique: false,
        };
        let schema = [ColType::Int, ty];
        let first = Arc::new(Leaf::from_rows(&schema, &[Key::int(0)], &[vec![Value::Int(0), value.clone()]]));
        let leaf = Arc::new(Leaf::from_rows(
            &schema,
            &[Key::int(1), Key::int(2)],
            &[vec![Value::Int(1), value], vec![Value::Int(2), Value::Null]],
        ));
        TableLoader::new(cache.clone(), &def).unwrap().push(leaf.clone()).unwrap();
        def.cols[1].not_null = true;
        let loader = TableLoader::new(cache.clone(), &def).unwrap().push(first).unwrap();
        let result = loader.push(leaf);
        assert!(matches!(result, Err(StorageError::Corrupt)));
    }
}

#[test]
fn cache_and_database_exclude_each_other() {
    use clank::pages::PageCache;
    use clank_spec::{ColType, Key};
    use clank_store::{Leaf, Pages};
    let vfs: Arc<dyn Vfs> = Arc::new(SimVfs::new());
    let open = || Database::open_with(vfs.clone(), Options { pool_pages: 0, ..Options::default() });
    let cache = || PageCache::open(&vfs, 0, false);
    let db = open().unwrap();
    let mut c = db.connect();
    c.execute("CREATE TABLE t(id INTEGER PRIMARY KEY, s TEXT)").unwrap();
    c.execute("INSERT INTO t VALUES (1,'persist')").unwrap();
    let second = cache();
    let rows = c.query("SELECT s FROM t", &[]).unwrap().rows;
    assert_eq!(rows, vec![vec![Value::from("persist")]]);
    assert!(matches!(second, Err(e) if e.kind() == std::io::ErrorKind::WouldBlock));
    drop(c);
    drop(db);
    let pages = cache().unwrap();
    let leaf = Leaf::from_rows(&[ColType::Int], &[Key::int(1)], &[vec![Value::Int(1)]]);
    let page = pages.store(Arc::new(leaf)).unwrap();
    assert!(open().is_err());
    drop(pages);
    assert!(matches!(cache(), Err(e) if e.kind() == std::io::ErrorKind::WouldBlock));
    assert!(open().is_err());
    drop(page);
    let reopened = open().unwrap();
    assert_eq!(reopened.connect().query("SELECT s FROM t", &[]).unwrap().rows, rows);
}

#[test]
fn wide_secondary_probe_does_not_repeat_the_local_primary_range() {
    #[derive(Debug, Default)]
    struct Offers(AtomicU64);
    impl clank::ScanPolicy for Offers {
        fn use_index(&self, _: u32, _: u32, _: &[usize]) -> bool {
            self.0.fetch_add(1, Ordering::SeqCst);
            true
        }
    }
    let lies = Arc::new(Lies::default());
    let offers = Arc::new(Offers::default());
    let vfs = LyingVfs { inner: SimVfs::new(), lies: lies.clone() };
    let opts = Options {
        // A's primary range must fit in one window or scan.more()
        // already forces a build. Together the two trees exceed the pool.
        pool_pages: 4,
        memory: clank::MemLimits { query: 64 << 10, ..Default::default() },
        scan_policy: Some(offers.clone()),
        ..Options::default()
    };
    let db = Database::open_with(Arc::new(vfs), opts).unwrap();
    let mut c = db.connect();
    c.execute("CREATE TABLE l(id INTEGER PRIMARY KEY, alt INTEGER)").unwrap();
    let left: Vec<_> = (0..32).map(|i| format!("({i},7)")).collect();
    c.execute(&format!("INSERT INTO l VALUES {}", left.join(","))).unwrap();
    c.execute("CREATE TABLE r(tenant TEXT,id INTEGER,alt INTEGER,flag INTEGER,PRIMARY KEY(tenant,id))").unwrap();
    c.execute("BEGIN").unwrap();
    for (tenant, flag) in [("A", 0), ("B", 1)] {
        for start in (0..1500).step_by(100) {
            let rows: Vec<_> = (start..start + 100).map(|i| format!("('{tenant}',{i},7,{flag})")).collect();
            c.execute(&format!("INSERT INTO r VALUES {}", rows.join(","))).unwrap();
        }
    }
    c.execute("COMMIT").unwrap();
    c.execute("CREATE INDEX by_alt ON r(tenant,alt)").unwrap();
    // 1,500 hits exceed even the maximum index lookup window. Once
    // execution falls back to tenant A, the binding narrows nothing.
    let sql = "SELECT l.id FROM l JOIN r ON r.tenant='A' AND r.alt=l.alt AND r.flag=1";
    lies.reads.store(0, Ordering::SeqCst);
    offers.0.store(0, Ordering::SeqCst);
    assert!(c.query(sql, &[]).unwrap().rows.is_empty());
    let reads = lies.reads.load(Ordering::SeqCst);
    let attempts = offers.0.load(Ordering::SeqCst);
    assert!(reads <= 16 && attempts <= 4, "{reads} page reads, {attempts} index offers");
}

#[test]
fn filtered_join_build_survives_leaf_boundaries() {
    let lies = Arc::new(Lies::default());
    let vfs = LyingVfs { inner: SimVfs::new(), lies: lies.clone() };
    let db = Database::open_with(Arc::new(vfs), Options { pool_pages: 0, ..Options::default() }).unwrap();
    let mut c = db.connect();
    c.execute(
        "CREATE TABLE l(id INTEGER PRIMARY KEY); CREATE TABLE r(tenant INTEGER, id INTEGER, PRIMARY KEY(tenant,id))",
    )
    .unwrap();
    let left: Vec<_> = (0..32).map(|id| format!("({id})")).collect();
    c.execute(&format!("INSERT INTO l VALUES {}", left.join(","))).unwrap();
    c.execute("BEGIN").unwrap();
    for tenant in 0..50 {
        let items: Vec<_> = (0..100).map(|id| format!("({tenant},{id})")).collect();
        c.execute(&format!("INSERT INTO r VALUES {}", items.join(","))).unwrap();
    }
    c.execute("COMMIT").unwrap();

    // Find equal-size ranges within and across leaves without assuming a split point.
    let mut seen = [false; 2];
    for tenant in 0..50 {
        lies.reads.store(0, Ordering::SeqCst);
        let rows = c.query("SELECT id FROM r WHERE tenant=?", &[Value::Int(tenant)]).unwrap().rows;
        assert_eq!(rows.len(), 100);
        let pages = lies.reads.load(Ordering::SeqCst);
        if !(1..=2).contains(&pages) || seen[pages as usize - 1] {
            continue;
        }
        seen[pages as usize - 1] = true;
        for n in [16, 32] {
            lies.reads.store(0, Ordering::SeqCst);
            let sql = "SELECT l.id FROM l JOIN r ON l.id=r.id WHERE r.tenant=? AND l.id<?";
            let rows = c.query(sql, &[Value::Int(tenant), Value::Int(n)]).unwrap().rows;
            let reads = lies.reads.load(Ordering::SeqCst);
            assert_eq!(rows, (0..n).map(|i| vec![Value::Int(i)]).collect::<Vec<_>>());
            // One left leaf, one range estimate, and one pass over the tenant.
            assert!(reads <= pages + 2, "{pages} tenant pages, {n} bindings, {reads} reads");
        }
        if seen == [true, true] {
            break;
        }
    }
    assert_eq!(seen, [true, true]);
}

#[test]
fn selective_join_orders_fit_a_small_budget() {
    let lies = Arc::new(Lies::default());
    let db = Database::open_with(
        Arc::new(LyingVfs { inner: SimVfs::new(), lies: lies.clone() }),
        Options {
            memory: clank::MemLimits { query: 65536, ..Default::default() },
            pool_pages: 0,
            ..Options::default()
        },
    )
    .unwrap();
    let mut c = db.connect();
    c.execute("CREATE TABLE t(id INTEGER PRIMARY KEY,target INTEGER)").unwrap();
    for start in (0..8192).step_by(512) {
        let vs = (start..start + 512).map(|i| format!("({i},{})", i * 7919 % 8192)).collect::<Vec<_>>().join(",");
        c.execute(&format!("INSERT INTO t VALUES {vs}")).unwrap();
    }
    c.execute("CREATE UNIQUE INDEX it ON t(target)").unwrap();
    for n in [2, 8, 0, 1] {
        for from in [
            "t c JOIN t b ON b.target=c.id JOIN t a ON a.target=b.id",
            "t a JOIN t b ON a.target=b.id JOIN t c ON b.target=c.id",
        ] {
            let sql = format!("SELECT count(*) FROM {from} WHERE a.id < ?");
            lies.reads.store(0, Ordering::SeqCst);
            let actual = c.query(&sql, &[Value::Int(n)]).unwrap();
            assert_eq!(actual.rows, vec![vec![Value::Int(n)]]);
            // One range page plus at most two primary lookups per row.
            let reads = lies.reads.load(Ordering::SeqCst);
            assert!(reads <= 2 * n as u64 + 1, "{sql} n={n}: {reads} page reads");
        }
    }

    let chain = "t c JOIN t b ON b.target=c.id JOIN t a ON a.target=b.id";
    for suffix in [" LIMIT 1", ""] {
        lies.reads.store(0, Ordering::SeqCst);
        let sql = format!("SELECT count(*) FROM {chain} WHERE c.target=?{suffix}");
        assert_eq!(c.query(&sql, &[1.into()]).unwrap().rows, vec![vec![Value::Int(1)]]);
        let reads = lies.reads.load(Ordering::SeqCst);
        assert!(reads <= 6, "{sql}: {reads} page reads");
    }

    // Reading the seed by a unique secondary value must not record a
    // speculative full scan. An unrelated change can commit, whereas
    // changing a row actually reached by the probes must conflict.
    let sql = format!("SELECT count(*) FROM {chain} WHERE c.target=?");
    for (victim, conflict) in [(0, false), (1, true)] {
        c.execute("BEGIN").unwrap();
        assert_eq!(c.query(&sql, &[1.into()]).unwrap().rows, vec![vec![Value::Int(1)]]);
        db.connect().execute(&format!("DELETE FROM t WHERE target={victim}")).unwrap();
        c.execute(&format!("INSERT INTO t VALUES({},{})", 9000 + victim, 9000 + victim)).unwrap();
        let result = c.execute("COMMIT");
        if conflict {
            assert_eq!(result.unwrap_err(), Error::Conflict);
        } else {
            result.unwrap();
        }
    }
}

/// An aggregate argument fails on the first row. Every later page must
/// still be read, and a storage error must win over the pending fault.
#[test]
fn aggregate_join_keeps_reading_after_argument_fault() {
    let lies = Arc::new(Lies::default());
    let db = Database::open_with(
        Arc::new(LyingVfs { inner: SimVfs::new(), lies: lies.clone() }),
        Options {
            memory: clank::MemLimits { query: 65536, database: 1 << 30, ..Default::default() },
            pool_pages: 0,
            ..Options::default()
        },
    )
    .unwrap();
    let mut c = db.connect();
    c.execute(
        "CREATE TABLE a(id INTEGER PRIMARY KEY, k INTEGER);
        CREATE TABLE b(id INTEGER PRIMARY KEY, k INTEGER);
        INSERT INTO b VALUES(1,1)",
    )
    .unwrap();
    for start in (0..4096).step_by(256) {
        let vs = (start..start + 256).map(|id| format!("({id},1)")).collect::<Vec<_>>().join(",");
        c.execute(&format!("INSERT INTO a VALUES {vs}")).unwrap();
    }
    let sql = "SELECT sum(1 / (a.id + ?)) FROM a JOIN b ON a.k=b.k";
    lies.reads.store(0, Ordering::SeqCst);
    assert_eq!(c.query(sql, &[1.into()]).unwrap().rows, vec![vec![Value::Int(1)]]);
    let reads = lies.reads.load(Ordering::SeqCst);
    assert!(reads > 3);
    for failure in 2..reads {
        lies.reads.store(0, Ordering::SeqCst);
        lies.claimed.store(failure, Ordering::SeqCst);
        lies.mode.store(FAIL_READ_NUMBER, Ordering::SeqCst);
        assert!(matches!(c.query(sql, &[0.into()]), Err(Error::Io(_))));
        assert_eq!(db.memory_used(), 0);
    }
    lies.mode.store(HONEST, Ordering::SeqCst);
    assert_eq!(c.query(sql, &[0.into()]).unwrap_err(), Error::Eval(clank_exec::EvalError::DivByZero));
}
