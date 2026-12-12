//! Concurrency: invariants that hold only under serializable isolation.
#![expect(clippy::disallowed_methods, reason = "test driver")]
use clank::vfs::{SimVfs, StdVfs, SyncMode, VFile, Vfs};
use clank::{Database, Error, Options, Value};
use std::io;
use std::sync::atomic::{AtomicU64, AtomicU8, Ordering};
use std::sync::{Arc, Barrier};
use std::time::Duration;

fn sim_db() -> Database {
    Database::open_with(Arc::new(SimVfs::new()) as Arc<dyn Vfs>, Options::default()).unwrap()
}

fn int(v: &Value) -> i64 {
    match v {
        Value::Int(i) => *i,
        other => panic!("expected integer, got {other:?}"),
    }
}

fn one(c: &mut clank::Connection, sql: &str, p: &[Value]) -> i64 {
    int(&c.query(sql, p).unwrap().rows[0][0])
}

/// Transfers between random accounts from many threads, plus readers that
/// check the total in every snapshot. Runs on real files (fsync included).
#[test]
fn bank_transfers_preserve_total() {
    bank_transfers(SyncMode::Full);
}

/// The same with ordering-only syncs (F_BARRIERFSYNC on macOS).
#[test]
fn bank_transfers_preserve_total_barrier() {
    bank_transfers(SyncMode::Barrier);
}

fn bank_transfers(mode: SyncMode) {
    const ACCOUNTS: i64 = 32;
    const THREADS: usize = 8;
    const TRANSFERS: usize = 150;
    let dir = tempfile::tempdir().unwrap();
    let open = || {
        Database::open_with(
            Arc::new(StdVfs::with_sync(dir.path(), mode).unwrap()) as Arc<dyn Vfs>,
            Options { checkpoint_bytes: 64 << 10, ..Options::default() },
        )
        .unwrap()
    };
    let db = open();
    let mut c = db.connect();
    c.execute("CREATE TABLE acct (id INTEGER PRIMARY KEY, bal INTEGER NOT NULL)").unwrap();
    for i in 0..ACCOUNTS {
        c.execute_with("INSERT INTO acct VALUES (?, 1000)", &[i.into()]).unwrap();
    }
    let total = 1000 * ACCOUNTS;
    let conflicts = Arc::new(AtomicU64::new(0));
    let done = Arc::new(AtomicU64::new(0));
    let mut hs = Vec::new();
    for t in 0..THREADS {
        let db = db.clone();
        let conflicts = conflicts.clone();
        let done = done.clone();
        hs.push(std::thread::spawn(move || {
            let mut c = db.connect();
            let mut x = 0x9E37_79B9_7F4A_7C15u64.wrapping_mul(t as u64 + 1);
            let mut rnd = |n: u64| {
                x ^= x << 13;
                x ^= x >> 7;
                x ^= x << 17;
                x % n
            };
            for _ in 0..TRANSFERS {
                let a = rnd(ACCOUNTS as u64) as i64;
                let b = (a + 1 + rnd(ACCOUNTS as u64 - 1) as i64) % ACCOUNTS;
                let amt = rnd(50) as i64;
                loop {
                    c.execute("BEGIN").unwrap();
                    // Read-then-write: only serializable validation keeps
                    // this from losing updates.
                    let ba = one(&mut c, "SELECT bal FROM acct WHERE id = ?", &[a.into()]);
                    let bb = one(&mut c, "SELECT bal FROM acct WHERE id = ?", &[b.into()]);
                    c.execute_with("UPDATE acct SET bal = ? WHERE id = ?", &[(ba - amt).into(), a.into()]).unwrap();
                    c.execute_with("UPDATE acct SET bal = ? WHERE id = ?", &[(bb + amt).into(), b.into()]).unwrap();
                    match c.execute("COMMIT") {
                        Ok(_) => break,
                        Err(Error::Conflict) => {
                            conflicts.fetch_add(1, Ordering::Relaxed);
                        },
                        Err(e) => panic!("{e}"),
                    }
                }
            }
            done.fetch_add(1, Ordering::Relaxed);
        }));
    }
    // Reader: every snapshot must show the same total.
    let mut reads = 0;
    while done.load(Ordering::Relaxed) < THREADS as u64 {
        assert_eq!(one(&mut c, "SELECT sum(bal) FROM acct", &[]), total);
        reads += 1;
    }
    for h in hs {
        h.join().unwrap();
    }
    assert_eq!(one(&mut c, "SELECT sum(bal) FROM acct", &[]), total);
    eprintln!(
        "bank ({mode:?}): {} transfers, {} conflicts retried, {reads} consistent snapshot reads",
        THREADS * TRANSFERS,
        conflicts.load(Ordering::Relaxed)
    );
    drop(c);
    drop(db);
    // And after reopening from disk.
    let db = open();
    assert_eq!(one(&mut db.connect(), "SELECT sum(bal) FROM acct", &[]), total);
}

/// Write skew: two doctors on call; each goes off call if the other is still
/// on call. Snapshot isolation lets both leave; serializability must not.
#[test]
fn no_write_skew() {
    let db = sim_db();
    let mut c = db.connect();
    c.execute("CREATE TABLE doc (id INTEGER PRIMARY KEY, on_call INTEGER NOT NULL)").unwrap();
    let mut both_aborted = 0;
    for round in 0..200 {
        c.execute("DELETE FROM doc; INSERT INTO doc VALUES (1, 1), (2, 1)").unwrap();
        let barrier = Arc::new(Barrier::new(2));
        let hs: Vec<_> = [1i64, 2]
            .into_iter()
            .map(|me| {
                let db = db.clone();
                let barrier = barrier.clone();
                std::thread::spawn(move || {
                    let mut c = db.connect();
                    c.execute("BEGIN").unwrap();
                    let n = one(&mut c, "SELECT count(*) FROM doc WHERE on_call = 1", &[]);
                    barrier.wait(); // both have read before either writes
                    if n >= 2 {
                        c.execute_with("UPDATE doc SET on_call = 0 WHERE id = ?", &[me.into()]).unwrap();
                    }
                    match c.execute("COMMIT") {
                        Ok(_) => true,
                        Err(Error::Conflict) => false,
                        Err(e) => panic!("{e}"),
                    }
                })
            })
            .collect();
        let committed: Vec<bool> = hs.into_iter().map(|h| h.join().unwrap()).collect();
        let on = one(&mut c, "SELECT count(*) FROM doc WHERE on_call = 1", &[]);
        assert!(on >= 1, "round {round}: write skew, nobody on call (commits: {committed:?})");
        if !committed.iter().any(|&b| b) {
            both_aborted += 1;
        }
    }
    // Deterministic OCC aborts only the later transaction of a conflicting pair.
    assert_eq!(both_aborted, 0);
}

/// Concurrent inserts with automatic keys never collide; concurrent inserts
/// of one explicit key admit exactly one winner.
#[test]
fn concurrent_inserts() {
    let db = sim_db();
    let mut c = db.connect();
    c.execute("CREATE TABLE t (id INTEGER PRIMARY KEY, who INTEGER)").unwrap();
    c.execute("CREATE TABLE u (id INTEGER PRIMARY KEY, who INTEGER)").unwrap();
    const THREADS: i64 = 8;
    const N: i64 = 200;
    let barrier = Arc::new(Barrier::new(THREADS as usize));
    let hs: Vec<_> = (0..THREADS)
        .map(|w| {
            let db = db.clone();
            let barrier = barrier.clone();
            std::thread::spawn(move || {
                let mut c = db.connect();
                let mut wins = 0;
                for i in 0..N {
                    c.execute_with("INSERT INTO t (who) VALUES (?)", &[w.into()]).unwrap();
                    if i % 20 == 0 {
                        barrier.wait();
                    }
                    match c.execute_with("INSERT INTO u VALUES (?, ?)", &[i.into(), w.into()]) {
                        Ok(_) => wins += 1,
                        Err(Error::Constraint(_)) => {},
                        Err(e) => panic!("{e}"),
                    }
                }
                wins
            })
        })
        .collect();
    let wins: i64 = hs.into_iter().map(|h| h.join().unwrap()).sum();
    assert_eq!(one(&mut c, "SELECT count(*) FROM t", &[]), THREADS * N);
    for w in 0..THREADS {
        assert_eq!(one(&mut c, "SELECT count(*) FROM t WHERE who = ?", &[w.into()]), N);
    }
    assert_eq!(wins, N, "each explicit key must be inserted exactly once");
    assert_eq!(one(&mut c, "SELECT count(*) FROM u", &[]), N);
}

/// A long-running reader's snapshot is stable while writers proceed, and a
/// read-only transaction never conflicts.
#[test]
fn snapshot_stability() {
    let db = sim_db();
    let mut c = db.connect();
    c.execute("CREATE TABLE t (id INTEGER PRIMARY KEY, v INTEGER)").unwrap();
    c.execute("INSERT INTO t VALUES (1, 10), (2, 20)").unwrap();
    let mut r = db.connect();
    r.execute("BEGIN").unwrap();
    assert_eq!(one(&mut r, "SELECT sum(v) FROM t", &[]), 30);
    for i in 3..100 {
        c.execute_with("INSERT INTO t VALUES (?, 1)", &[i.into()]).unwrap();
    }
    c.execute("UPDATE t SET v = 0").unwrap();
    assert_eq!(one(&mut r, "SELECT sum(v) FROM t", &[]), 30);
    assert_eq!(one(&mut r, "SELECT count(*) FROM t", &[]), 2);
    r.execute("COMMIT").unwrap();
    assert_eq!(one(&mut r, "SELECT sum(v) FROM t", &[]), 0);
}

/// Reads are tracked at key-range granularity: disjoint point reads/writes
/// of concurrent transactions do not conflict; overlapping ones do.
#[test]
fn point_reads_do_not_conflict() {
    let db = sim_db();
    let mut c = db.connect();
    c.execute("CREATE TABLE acct (id INTEGER PRIMARY KEY, bal INTEGER NOT NULL)").unwrap();
    c.execute("INSERT INTO acct VALUES (1, 10), (2, 20), (3, 30)").unwrap();
    for (q, other_key, expect_conflict) in [
        ("SELECT bal FROM acct WHERE id = 1", 2, false),
        ("SELECT bal FROM acct WHERE id = ?1", 2, false),
        ("SELECT bal FROM acct WHERE id BETWEEN 1 AND 2", 3, false),
        ("SELECT bal FROM acct WHERE id BETWEEN 1 AND 2", 2, true),
        ("SELECT bal FROM acct WHERE bal = 10", 2, true),
    ] {
        let mut t = db.connect();
        t.execute("BEGIN").unwrap();
        t.query(q, &[1.into()]).unwrap();
        t.execute("UPDATE acct SET bal = bal + 1 WHERE id = 1").unwrap();
        c.execute_with("UPDATE acct SET bal = bal + 1 WHERE id = ?", &[other_key.into()]).unwrap();
        let r = t.execute("COMMIT");
        assert_eq!(matches!(r, Err(Error::Conflict)), expect_conflict, "{q} vs write of {other_key}: {r:?}");
    }
}

// ------------------------------------------------------------ liveness

/// Which files panic on write: 0 none, 1 logs, 2 checkpoints.
const LOGS: u8 = 1;
const CKPTS: u8 = 2;

/// A `Vfs` whose writes panic once armed for that kind of file.
struct PanicVfs {
    inner: SimVfs,
    arm: Arc<AtomicU8>,
}

struct PanicFile {
    inner: Arc<dyn VFile>,
    arm: Arc<AtomicU8>,
    kind: u8,
}

impl PanicVfs {
    fn wrap(&self, name: &str, f: Arc<dyn VFile>) -> Arc<dyn VFile> {
        let kind = match name {
            n if n.starts_with("log.") => LOGS,
            n if n.starts_with("ckpt.") => CKPTS,
            _ => 0,
        };
        Arc::new(PanicFile { inner: f, arm: self.arm.clone(), kind })
    }
}

impl Vfs for PanicVfs {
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

impl VFile for PanicFile {
    fn read_at(&self, off: u64, buf: &mut [u8]) -> io::Result<usize> {
        self.inner.read_at(off, buf)
    }
    fn write_at(&self, off: u64, data: &[u8]) -> io::Result<()> {
        assert!(self.kind == 0 || self.arm.load(Ordering::SeqCst) != self.kind, "injected panic");
        self.inner.write_at(off, data)
    }
    fn sync(&self) -> io::Result<()> {
        self.inner.sync()
    }
    fn len(&self) -> io::Result<u64> {
        self.inner.len()
    }
}

/// Run `f` on its own thread; fail if it does not finish in time.
fn within(f: impl FnOnce() + Send + 'static) {
    let (tx, rx) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        f();
        let _ = tx.send(());
    });
    rx.recv_timeout(Duration::from_secs(60)).expect("the database hung");
}

/// A lane thread that panics fails the database: commits, checkpoints and
/// shutdown return instead of waiting for it.
fn lane_panic(kind: u8) {
    within(move || {
        let arm = Arc::new(AtomicU8::new(0));
        let vfs = PanicVfs { inner: SimVfs::new(), arm: arm.clone() };
        let db = Database::open_with(Arc::new(vfs) as Arc<dyn Vfs>, Options::default()).unwrap();
        let mut c = db.connect();
        c.execute("CREATE TABLE t (id INTEGER PRIMARY KEY)").unwrap();
        c.execute("INSERT INTO t VALUES (1)").unwrap();
        arm.store(kind, Ordering::SeqCst);
        if kind == LOGS {
            assert!(c.execute("INSERT INTO t VALUES (2)").is_err());
        }
        assert!(db.checkpoint().is_err());
        assert!(c.execute("INSERT INTO t VALUES (3)").is_err());
        drop(c);
        drop(db);
    });
}

#[test]
fn log_lane_panic_fails_the_database() {
    lane_panic(LOGS);
}

#[test]
fn checkpoint_lane_panic_fails_the_database() {
    lane_panic(CKPTS);
}

#[test]
fn exclusive_open_before_truncation() {
    const CHILD: &str = "CLANK_LOCK_PROBE_DIR";
    let locked = |r: clank::Result<Database>| {
        assert!(matches!(r, Err(Error::Io(ref msg)) if msg.contains("already open")));
    };
    if let Some(dir) = std::env::var_os(CHILD) {
        locked(Database::open(dir));
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path();
    let db = Database::open_with(Arc::new(StdVfs::new(path).unwrap()), Options { pool_pages: 0, ..Options::default() })
        .unwrap();
    let mut c = db.connect();
    c.execute("CREATE TABLE t (tenant TEXT, id INTEGER, v TEXT, PRIMARY KEY (tenant,id))").unwrap();
    c.execute("CREATE UNIQUE INDEX by_v ON t(v)").unwrap();
    c.execute("INSERT INTO t VALUES ('a',1,'x')").unwrap();
    db.checkpoint().unwrap();
    c.execute("INSERT INTO t VALUES ('a',2,'y')").unwrap();
    drop(db);
    let files = || {
        std::fs::read_dir(path)
            .unwrap()
            .map(|e| {
                let e = e.unwrap();
                (e.file_name(), std::fs::read(e.path()).unwrap())
            })
            .collect::<std::collections::BTreeMap<_, _>>()
    };
    let before = files();
    locked(Database::open(path));
    let child = std::process::Command::new(std::env::current_exe().unwrap())
        .args(["--exact", "exclusive_open_before_truncation"])
        .env(CHILD, path)
        .status()
        .unwrap();
    assert!(child.success());
    assert_eq!(files(), before);
    assert_eq!(one(&mut c, "SELECT sum(id) FROM t", &[]), 3);
    c.execute("BEGIN").unwrap();
    c.execute("INSERT INTO t VALUES ('a',3,'z')").unwrap();
    let pending = c.commit_pending().unwrap();
    drop(c);
    // The pending handle alone keeps the database locked, even if the lane
    // has finished by the time the second open runs.
    locked(Database::open(path));
    pending.outcome().unwrap();
    let db = Database::open(path).unwrap();
    assert_eq!(one(&mut db.connect(), "SELECT id FROM t WHERE v='z'", &[]), 3);
    assert_eq!(one(&mut db.connect(), "SELECT id FROM t WHERE v='y'", &[]), 2);
    assert!(matches!(db.connect().execute("INSERT INTO t VALUES ('b',3,'x')"), Err(Error::Constraint(_))));
}

#[test]
fn simulated_exclusive_open_and_crash_release() {
    let vfs = Arc::new(SimVfs::new());
    let open = || Database::open_with(vfs.clone(), Options::default());
    let db = open().unwrap();
    assert!(matches!(open(), Err(Error::Io(_))));
    let recovered = Database::open_with(Arc::new(vfs.crash_image(7)), Options::default()).unwrap();
    drop((db, recovered));
    open().unwrap();
}

#[test]
fn relative_database_path_survives_chdir() {
    // Isolate the process-wide cwd change from the other tests.
    const CHILD: &str = "CLANK_CHDIR_PROBE";
    if std::env::var_os(CHILD).is_none() {
        let status = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", "relative_database_path_survives_chdir"])
            .env(CHILD, "1")
            .status()
            .unwrap();
        assert!(status.success());
        return;
    }
    let root = tempfile::tempdir().unwrap();
    let original = std::env::current_dir().unwrap();
    let second = root.path().join("second");
    std::fs::create_dir(&second).unwrap();
    let create = |id: i64| {
        let db = Database::open("db").unwrap();
        let mut c = db.connect();
        c.execute("CREATE TABLE t (id INTEGER PRIMARY KEY)").unwrap();
        c.execute_with("INSERT INTO t VALUES (?)", &[id.into()]).unwrap();
        db
    };
    std::env::set_current_dir(root.path()).unwrap();
    let a = create(11);
    std::env::set_current_dir(&second).unwrap();
    let b = create(22);
    b.checkpoint().unwrap();
    a.checkpoint().unwrap();
    drop((a, b));
    std::env::set_current_dir(original).unwrap();
    for (dir, id) in [(second.as_path(), 22), (root.path(), 11)] {
        let db = Database::open(dir.join("db")).unwrap();
        assert_eq!(one(&mut db.connect(), "SELECT id FROM t", &[]), id);
    }
}

#[test]
fn checkpoint_follows_locked_directory_across_rename() {
    let root = tempfile::tempdir().unwrap();
    let path = root.path().join("db");
    let moved = root.path().join("moved");
    let create = |id: i64| {
        let db = Database::open(&path).unwrap();
        let mut c = db.connect();
        c.execute("CREATE TABLE t (id INTEGER PRIMARY KEY)").unwrap();
        c.execute_with("INSERT INTO t VALUES (?)", &[id.into()]).unwrap();
        db
    };
    let a = create(11);
    std::fs::rename(&path, &moved).unwrap();
    let b = create(22);
    b.checkpoint().unwrap();
    a.checkpoint().unwrap();
    drop((a, b));
    for (dir, id) in [(path, 22), (moved, 11)] {
        let db = Database::open(dir).unwrap();
        assert_eq!(one(&mut db.connect(), "SELECT id FROM t", &[]), id);
    }
}

/// Process death leaves the OS page cache intact. Complement the simulated
/// power cuts with a real lock holder that never runs shutdown or Drop.
#[test]
fn kill_writer_after_commit_and_recover_indexed_rows() {
    use std::io::{BufRead, BufReader, Write};
    use std::process::{Command, Stdio};

    within(|| {
        let dir = tempfile::tempdir().unwrap();
        {
            let db = Database::open(dir.path()).unwrap();
            let mut c = db.connect();
            c.execute("CREATE TABLE t (tenant TEXT, id INTEGER, v TEXT, PRIMARY KEY (tenant,id))").unwrap();
            c.execute("CREATE UNIQUE INDEX by_v ON t(v)").unwrap();
        }
        // Exercise all combinations of a recent checkpoint and a live transaction.
        for i in 1..=8i64 {
            let mut writer = Command::new(env!("CARGO_BIN_EXE_clank"))
                .arg(dir.path())
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .spawn()
                .unwrap();
            let input = writer.stdin.as_mut().unwrap();
            writeln!(input, "BEGIN;\nINSERT INTO t VALUES ('A',{i},'a{i}'),('B',{i},'b{i}');\nCOMMIT;").unwrap();
            if i & 2 != 0 {
                writeln!(input, ".checkpoint").unwrap();
            }
            if i & 1 != 0 {
                writeln!(input, "BEGIN;\nDELETE FROM t WHERE id={i};\nINSERT INTO t VALUES ('C',0,'pending');")
                    .unwrap();
            }
            // The shell processes commands serially. Wait for a response after
            // COMMIT while keeping stdin open so the child cannot shut down.
            writeln!(input, ".timer").unwrap();
            let mut lines = BufReader::new(writer.stdout.take().unwrap()).lines();
            let ready = lines.any(|line| line.unwrap() == "timer on");
            if ready {
                writer.kill().unwrap();
            }
            let out = writer.wait_with_output().unwrap();
            assert!(ready && !out.status.success() && out.stderr.is_empty(), "{out:?}");

            let db = Database::open(dir.path()).unwrap();
            let mut c = db.connect();
            assert_eq!(one(&mut c, "SELECT COUNT(*) FROM t", &[]), 2 * i);
            assert_eq!(one(&mut c, "SELECT SUM(id) FROM t", &[]), i * (i + 1));
            for j in 1..=i {
                for tenant in ["a", "b"] {
                    assert_eq!(one(&mut c, "SELECT id FROM t WHERE v=?", &[format!("{tenant}{j}").into()]), j);
                }
            }
        }
    });
}

#[test]
fn epoch_merge_matches_serial_commits_after_crash() {
    // All clients start from one snapshot. Vary only the epoch partition.
    // The final client repeats a key and must lose all its writes.
    let run = |max_batch| {
        let vfs = Arc::new(SimVfs::new());
        let opts = Options { max_batch, sim: Some(31), ..Options::default() };
        let db = Database::open_with(vfs.clone(), opts.clone()).unwrap();
        let mut c = db.connect();
        c.execute("CREATE TABLE a(id INTEGER PRIMARY KEY, n INTEGER)").unwrap();
        c.execute("CREATE TABLE b(k TEXT, id INTEGER, n INTEGER, PRIMARY KEY(k,id))").unwrap();
        c.execute("CREATE INDEX ix ON b(n)").unwrap();
        let start = db.epoch();
        let mut pending = Vec::new();
        for i in 0..=128i64 {
            c.execute("BEGIN").unwrap();
            let id = (i * 73) % 128;
            c.execute_with("INSERT INTO a VALUES (?,?)", &[i.into(), id.into()]).unwrap();
            c.execute_with(
                "INSERT INTO b VALUES ('prefix',?,?),('prefix',?,?)",
                &[id.into(), i.into(), (id + 128).into(), i.into()],
            )
            .unwrap();
            pending.push(c.commit_pending().unwrap());
        }
        let loser = pending.pop().unwrap();
        for p in pending {
            p.outcome().unwrap();
        }
        assert_eq!(loser.outcome(), Err(Error::Conflict));
        if max_batch == 4096 {
            assert_eq!(db.epoch(), start + 1);
        }
        let image = vfs.crash_image(7);
        let recovered = Database::open_with(Arc::new(image), opts).unwrap();
        let mut reopened = recovered.connect();
        let mut results = Vec::new();
        for q in
            ["SELECT * FROM a ORDER BY id", "SELECT * FROM b ORDER BY k,id", "SELECT id FROM b WHERE n=42 ORDER BY id"]
        {
            let result = c.query(q, &[]).unwrap();
            assert_eq!(reopened.query(q, &[]).unwrap(), result);
            results.push(result.rows);
        }
        assert_eq!(results[0].len(), 128);
        assert_eq!(results[1].len(), 256);
        assert_eq!(results[2].len(), 2);
        results
    };
    let serial = run(1);
    for size in [2, 17, 4096] {
        assert_eq!(run(size), serial);
    }
}

#[test]
fn startup_rejects_shared_files_before_truncation() {
    let source = tempfile::tempdir().unwrap();
    drop(Database::open(source.path()).unwrap());
    std::fs::write(source.path().join("pages"), b"cache contents").unwrap();
    for name in ["pages", "MANIFEST", "LOCK"] {
        let copy = tempfile::tempdir().unwrap();
        let original = source.path().join(name);
        let before = std::fs::read(&original).unwrap();
        std::fs::hard_link(&original, copy.path().join(name)).unwrap();
        let result = Database::open(copy.path());
        assert_eq!(std::fs::read(&original).unwrap(), before, "{name}");
        assert!(matches!(result, Err(Error::Io(_))), "{name}");
    }
    Database::open(source.path()).unwrap();
}

#[test]
fn startup_rejects_nonregular_files() {
    for name in ["pages", "MANIFEST", "LOCK"] {
        let dir = tempfile::tempdir().unwrap();
        assert!(std::process::Command::new("mkfifo").arg(dir.path().join(name)).status().unwrap().success());
        assert!(matches!(Database::open(dir.path()), Err(Error::Io(_))), "{name}");
    }
}
