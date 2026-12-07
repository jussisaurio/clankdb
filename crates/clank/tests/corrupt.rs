//! What recovery does with a corrupt file (DESIGN.md, "Corrupt reads").
//!
//! The simulator corrupts reads at random; these tests pin the cases one
//! by one. Two of them show bugs and are left out of the default run
//! (`cargo test -- --ignored` runs them):
//!   * a corrupt record in the synced part of the last log with records is
//!     taken for the torn tail of a crash: recovery cuts the log there, and
//!     the acknowledged commits after it are lost without an error;
//!   * a corrupt read of the newer manifest slot rolls recovery back to the
//!     older superblock, and then recovery deletes the newer checkpoint, so
//!     no later open succeeds.
#![expect(clippy::disallowed_methods, reason = "test driver")]
use clank::durability::{ckpt_name, log_name, MANIFEST};
use clank::vfs::{SimVfs, VFile, Vfs};
use clank::{Database, Error, Options, Value};
use clank_durable::recovery::pick;
use std::io;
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

/// A corrupt record in a log that a later log with records follows: the
/// later log's first epoch does not follow the cut, and recovery reports
/// the gap.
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
    // Block 3 of the first log holds a synced record.
    flip(&vfs, &logs[0], 3 * BLOCK + 100);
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
/// open must report the corruption or give every row. Today recovery takes
/// the bad block for the torn tail of a crash and cuts the log there: it
/// opens with keys 1 to 4 and no error.
#[test]
#[ignore = "bug: recovery cuts the synced log at a corrupt record and loses acknowledged commits \
            (BACKLOG.md, \"Detect a corrupt record in the synced log\")"]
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
        Err(Error::Corrupt(_)) => {},
        Ok(db) => assert_eq!(keys(&db), (1..=10).collect::<Vec<_>>(), "acknowledged rows lost"),
        Err(e) => panic!("{e}"),
    }
}

/// A corrupt read of the newer manifest slot, after a crash between a
/// checkpoint's manifest sync and the removal of the files it replaced.
/// The open falls back to the older superblock, whose checkpoint and logs
/// still give the full state. But that recovery deletes the newer
/// checkpoint as garbage, so when the slot reads well again, every open
/// fails with "checkpoint missing".
#[test]
#[ignore = "bug: a manifest rollback deletes the newer checkpoint \
            (BACKLOG.md, \"Keep a manifest rollback from deleting the newer checkpoint\")"]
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
    let good = read(&vfs, MANIFEST);
    let newer = pick(&good).unwrap();
    assert!(vfs.exists(&ckpt_name(newer.ckpt_id)));
    let mut bad = good.clone();
    bad[(newer.seq % 2) as usize * BLOCK + 8] ^= 1;
    write(&vfs, MANIFEST, &bad);
    let all: Vec<i64> = (1..=9).collect();
    let db = open(&vfs).unwrap();
    assert_eq!(keys(&db), all, "the older superblock gives the full state");
    drop(db);
    // The slot reads well again.
    write(&vfs, MANIFEST, &good);
    let db = open(&vfs).unwrap_or_else(|e| panic!("after the rollback: {e}"));
    assert_eq!(keys(&db), all);
}
