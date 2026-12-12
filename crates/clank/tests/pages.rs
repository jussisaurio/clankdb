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

/// How the page file lies, and what it saw.
#[derive(Default)]
struct Lies {
    mode: AtomicU8,
    reads: AtomicU64,
    /// The length of the last write at each offset of the page file.
    writes: Mutex<BTreeMap<u64, usize>>,
    /// Reads answered with another page's bytes.
    misdirected: AtomicU64,
}

#[derive(Clone)]
struct LyingVfs {
    inner: SimVfs,
    lies: Arc<Lies>,
}

struct LyingFile {
    inner: Arc<dyn VFile>,
    lies: Arc<Lies>,
}

impl LyingVfs {
    fn wrap(&self, name: &str, f: Arc<dyn VFile>) -> Arc<dyn VFile> {
        if name == clank::pages::PAGE_FILE {
            Arc::new(LyingFile { inner: f, lies: self.lies.clone() })
        } else {
            f
        }
    }
}

impl Vfs for LyingVfs {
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
        self.lies.reads.fetch_add(1, Ordering::SeqCst);
        match self.lies.mode.load(Ordering::SeqCst) {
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
        self.lies.writes.lock().unwrap().insert(off, data.len());
        self.inner.write_at(off, data)?;
        let _ = self.lies.mode.compare_exchange(FLIP_AFTER_WRITE, FLIP, Ordering::SeqCst, Ordering::SeqCst);
        Ok(())
    }
    fn sync(&self) -> io::Result<()> {
        self.inner.sync()
    }
    fn len(&self) -> io::Result<u64> {
        self.inner.len()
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
