//! `clank-bench [--rows N] [--threads T] [--commits C] [--lookups L] [--ranges R] [--sync full|barrier] [--no-sqlite]`
//!
//! Runs the same workloads on ClankDB and on SQLite. By default both are
//! configured for full durability: ClankDB syncs every group commit with
//! F_FULLFSYNC on macOS (fdatasync elsewhere); SQLite runs in WAL mode with
//! `synchronous=FULL` and `fullfsync=ON`.
//!
//! `--sync barrier` is the fast setting on macOS: ClankDB syncs with
//! F_BARRIERFSYNC (`SyncMode::Barrier`), and SQLite with plain fsync
//! (`fullfsync=OFF`), which SQLite offers instead and which is weaker: it
//! does not keep writes in order across a power loss.
//!
//! Both hold all data in memory: ClankDB always does, and SQLite gets a 1 GB
//! page cache. ClankDB writes table data only in checkpoints, which run in
//! the background; SQLite copies WAL pages into the database file inside its
//! commits. So the "+ checkpoint" row times an explicit checkpoint after the
//! load on both sides. Memory use is not measured.
//!
//! In the `ratio` column, more than 1 means ClankDB is better.
#![forbid(unsafe_code)]
#![expect(clippy::disallowed_methods, reason = "benchmark driver")]
use clank::vfs::{StdVfs, SyncMode};
use clank::{Database, Options, Value};
use std::path::{Path, PathBuf};
use std::sync::{Arc, Barrier};
use std::time::{Duration, Instant};

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

struct Args {
    rows: i64,
    threads: usize,
    commits: usize,
    lookups: usize,
    ranges: usize,
    sync: SyncMode,
    sqlite: bool,
}

fn args() -> Args {
    let mut a = Args {
        rows: 1_000_000,
        threads: 8,
        commits: 2000,
        lookups: 200_000,
        ranges: 20_000,
        sync: SyncMode::Full,
        sqlite: cfg!(feature = "sqlite-bench"),
    };
    let v: Vec<String> = std::env::args().skip(1).collect();
    let mut i = 0;
    while i < v.len() {
        let num = |i: usize| v.get(i + 1).and_then(|s| s.replace('_', "").parse::<u64>().ok()).expect("number");
        match v[i].as_str() {
            "--rows" => a.rows = num(i) as i64,
            "--threads" => a.threads = num(i) as usize,
            "--commits" => a.commits = num(i) as usize,
            "--lookups" => a.lookups = num(i) as usize,
            "--ranges" => a.ranges = num(i) as usize,
            "--sync" => {
                a.sync = match v.get(i + 1).map(String::as_str) {
                    Some("full") => SyncMode::Full,
                    Some("barrier") => SyncMode::Barrier,
                    other => panic!("--sync takes full or barrier, not {other:?}"),
                }
            },
            "--no-sqlite" => {
                a.sqlite = false;
                i -= 1;
            },
            other => panic!("unknown argument {other}"),
        }
        i += 2;
    }
    a
}

impl Args {
    /// Commits per thread in the threaded run, and in total in the
    /// one-thread run.
    fn commits_per_thread(&self) -> usize {
        self.commits / self.threads
    }
}

fn fresh_dir(tag: &str) -> PathBuf {
    let d = std::env::temp_dir().join(format!("clank-bench-{}-{tag}", std::process::id()));
    let _ = std::fs::remove_dir_all(&d);
    std::fs::create_dir_all(&d).unwrap();
    d
}

fn fmt(x: f64) -> String {
    if x >= 1e6 {
        format!("{:.2}M", x / 1e6)
    } else if x >= 1e3 {
        format!("{:.1}k", x / 1e3)
    } else {
        format!("{x:.1}")
    }
}

/// A throughput row: higher is better.
fn rate(name: &str, unit: &str, n: usize, clank: Duration, sqlite: Option<Duration>) {
    let per_sec = |d: Duration| n as f64 / d.as_secs_f64();
    let (c, s) = (per_sec(clank), sqlite.map(per_sec));
    let ratio = s.map(|s| format!("{:.2}x", c / s)).unwrap_or_default();
    println!("{name:<44} {:>10} {:>10} {ratio:>8}   {unit}", fmt(c), s.map_or_else(|| "-".into(), fmt));
}

/// A latency row in milliseconds: lower is better.
fn latency(name: &str, clank: Duration, sqlite: Option<Duration>) {
    let ms = |d: Duration| d.as_secs_f64() * 1e3;
    let (c, s) = (ms(clank), sqlite.map(ms));
    let ratio = s.map(|s| format!("{:.2}x", s / c)).unwrap_or_default();
    println!("{name:<44} {:>10} {:>10} {ratio:>8}   ms", fmt(c), s.map_or_else(|| "-".into(), fmt));
}

const BATCH: i64 = 1000;

fn row_vals(i: i64) -> (i64, i64, String) {
    let mut r = Rng(i as u64 * 0x9E37_79B9 + 1);
    (r.below(1000) as i64, r.below(1_000_000) as i64, format!("name-{}", r.below(100_000)))
}

/// Timings of one engine; both engines run the same steps.
struct Res {
    load: Duration,
    checkpoint: Duration,
    lookups: Duration,
    lookups_par: Duration,
    scan: Duration,
    agg: Duration,
    range: Duration,
    commits_one: Duration,
    commits: Duration,
    reopen: Duration,
}

fn insert_sql(n: i64) -> String {
    let mut s = String::from("INSERT INTO t VALUES ");
    for i in 0..n {
        if i > 0 {
            s.push_str(", ");
        }
        s.push_str("(?, ?, ?, ?)");
    }
    s
}

// ------------------------------------------------------------------ ClankDB

fn open_clank(a: &Args, dir: &Path) -> Database {
    Database::open_with(Arc::new(StdVfs::with_sync(dir, a.sync).unwrap()), Options::default()).unwrap()
}

fn bench_clank(a: &Args, dir: &Path) -> Res {
    let db = open_clank(a, dir);
    let mut c = db.connect();
    c.execute("CREATE TABLE t (id INTEGER PRIMARY KEY, grp INTEGER NOT NULL, val INTEGER NOT NULL, name TEXT)")
        .unwrap();

    // 1. Bulk load: one transaction, multi-row INSERTs.
    let ins = insert_sql(BATCH);
    let t0 = Instant::now();
    c.execute("BEGIN").unwrap();
    let mut params = Vec::with_capacity(BATCH as usize * 4);
    let mut i = 0;
    while i < a.rows {
        let n = BATCH.min(a.rows - i);
        params.clear();
        for k in i..i + n {
            let (g, v, s) = row_vals(k);
            params.extend([Value::Int(k), Value::Int(g), Value::Int(v), Value::from(s)]);
        }
        if n == BATCH {
            c.execute_with(&ins, &params).unwrap();
        } else {
            c.execute_with(&insert_sql(n), &params).unwrap();
        }
        i += n;
    }
    c.execute("COMMIT").unwrap();
    let load = t0.elapsed();

    // 2. Checkpoint the load (waits for a background one already running).
    let t0 = Instant::now();
    db.checkpoint().unwrap();
    let checkpoint = t0.elapsed();

    // 3. Point lookups, one thread.
    let mut rng = Rng(42);
    let t0 = Instant::now();
    let mut sum = 0i64;
    for _ in 0..a.lookups {
        let k = rng.below(a.rows as u64) as i64;
        let r = c.query("SELECT val FROM t WHERE id = ?", &[k.into()]).unwrap();
        if let Value::Int(v) = r.rows[0][0] {
            sum = sum.wrapping_add(v);
        }
    }
    let lookups = t0.elapsed();
    std::hint::black_box(sum);

    // 4. Point lookups, many threads.
    let t0 = Instant::now();
    std::thread::scope(|s| {
        for t in 0..a.threads {
            let db = db.clone();
            s.spawn(move || {
                let mut c = db.connect();
                let mut rng = Rng(1000 + t as u64);
                for _ in 0..a.lookups / a.threads {
                    let k = rng.below(a.rows as u64) as i64;
                    std::hint::black_box(c.query("SELECT val FROM t WHERE id = ?", &[k.into()]).unwrap());
                }
            });
        }
    });
    let lookups_par = t0.elapsed();

    // 5. Full scan with a filter.
    let t0 = Instant::now();
    let r = c.query("SELECT count(*), sum(val) FROM t WHERE val % 7 = 3 AND grp < 500", &[]).unwrap();
    let scan = t0.elapsed();
    std::hint::black_box(r);

    // 6. Group-by aggregate.
    let t0 = Instant::now();
    let r = c.query("SELECT grp, count(*), sum(val), max(name) FROM t GROUP BY grp", &[]).unwrap();
    let agg = t0.elapsed();
    assert_eq!(r.rows.len(), 1000);

    // 7. Short range scans (pk pushdown).
    let mut rng = Rng(7);
    let t0 = Instant::now();
    for _ in 0..a.ranges {
        let lo = rng.below(a.rows as u64 - 100) as i64;
        std::hint::black_box(
            c.query("SELECT sum(val) FROM t WHERE id BETWEEN ? AND ?", &[lo.into(), (lo + 99).into()]).unwrap(),
        );
    }
    let range = t0.elapsed();

    // 8. Durable single-row commits from one thread (no group commit).
    let mut rng = Rng(76);
    let t0 = Instant::now();
    for _ in 0..a.commits_per_thread() {
        let k = rng.below(a.rows as u64) as i64;
        c.execute_with("UPDATE t SET val = val + 1 WHERE id = ?", &[k.into()]).unwrap();
    }
    let commits_one = t0.elapsed();

    // 9. Durable single-row commits from many threads (group commit).
    let barrier = Arc::new(Barrier::new(a.threads));
    let t0 = Instant::now();
    std::thread::scope(|s| {
        for t in 0..a.threads {
            let db = db.clone();
            let barrier = barrier.clone();
            s.spawn(move || {
                let mut c = db.connect();
                let mut rng = Rng(77 + t as u64);
                barrier.wait();
                for _ in 0..a.commits_per_thread() {
                    let k = rng.below(a.rows as u64) as i64;
                    c.execute_with("UPDATE t SET val = val + 1 WHERE id = ?", &[k.into()]).unwrap();
                }
            });
        }
    });
    let commits = t0.elapsed();

    // 10. Close, reopen (load the checkpoint, replay the log since), and
    // answer one query.
    let t0 = Instant::now();
    drop(c);
    drop(db);
    let db = open_clank(a, dir);
    let r = db.connect().query("SELECT val FROM t WHERE id = ?", &[Value::Int(a.rows / 2)]).unwrap();
    let reopen = t0.elapsed();
    assert_eq!(r.rows.len(), 1);
    Res { load, checkpoint, lookups, lookups_par, scan, agg, range, commits_one, commits, reopen }
}

// ------------------------------------------------------------------- SQLite

#[cfg(feature = "sqlite-bench")]
fn bench_sqlite(a: &Args, dir: &Path) -> Res {
    use rusqlite::{params, Connection};
    let path = dir.join("bench.sqlite");
    let open = || {
        let c = Connection::open(&path).unwrap();
        let fullfsync = if a.sync == SyncMode::Full { "ON" } else { "OFF" };
        c.execute_batch(&format!(
            "PRAGMA journal_mode=WAL; PRAGMA synchronous=FULL; PRAGMA fullfsync={fullfsync}; \
             PRAGMA cache_size=-1000000;"
        ))
        .unwrap();
        c.busy_timeout(Duration::from_secs(60)).unwrap();
        c
    };
    let c = open();
    c.execute_batch("CREATE TABLE t (id INTEGER PRIMARY KEY, grp INTEGER NOT NULL, val INTEGER NOT NULL, name TEXT)")
        .unwrap();
    let t0 = Instant::now();
    c.execute_batch("BEGIN").unwrap();
    {
        let mut ins = c.prepare(&insert_sql(BATCH)).unwrap();
        let mut i = 0;
        while i < a.rows {
            let n = BATCH.min(a.rows - i);
            let mut ps: Vec<rusqlite::types::Value> = Vec::with_capacity(n as usize * 4);
            for k in i..i + n {
                let (g, v, s) = row_vals(k);
                ps.extend([k.into(), g.into(), v.into(), s.into()]);
            }
            if n == BATCH {
                ins.execute(rusqlite::params_from_iter(ps)).unwrap();
            } else {
                c.prepare(&insert_sql(n)).unwrap().execute(rusqlite::params_from_iter(ps)).unwrap();
            }
            i += n;
        }
    }
    c.execute_batch("COMMIT").unwrap();
    let load = t0.elapsed();

    let t0 = Instant::now();
    c.query_row("PRAGMA wal_checkpoint(TRUNCATE)", [], |_| Ok(())).unwrap();
    let checkpoint = t0.elapsed();

    let mut rng = Rng(42);
    let t0 = Instant::now();
    {
        let mut q = c.prepare_cached("SELECT val FROM t WHERE id = ?").unwrap();
        for _ in 0..a.lookups {
            let k = rng.below(a.rows as u64) as i64;
            std::hint::black_box(q.query_row(params![k], |r| r.get::<_, i64>(0)).unwrap());
        }
    }
    let lookups = t0.elapsed();

    let t0 = Instant::now();
    std::thread::scope(|s| {
        for t in 0..a.threads {
            let open = &open;
            s.spawn(move || {
                let c = open();
                let mut q = c.prepare_cached("SELECT val FROM t WHERE id = ?").unwrap();
                let mut rng = Rng(1000 + t as u64);
                for _ in 0..a.lookups / a.threads {
                    let k = rng.below(a.rows as u64) as i64;
                    std::hint::black_box(q.query_row(params![k], |r| r.get::<_, i64>(0)).unwrap());
                }
            });
        }
    });
    let lookups_par = t0.elapsed();

    let t0 = Instant::now();
    std::hint::black_box(
        c.query_row("SELECT count(*), sum(val) FROM t WHERE val % 7 = 3 AND grp < 500", [], |r| {
            Ok((r.get::<_, i64>(0)?, r.get::<_, Option<i64>>(1)?))
        })
        .unwrap(),
    );
    let scan = t0.elapsed();

    let t0 = Instant::now();
    {
        let mut q = c.prepare("SELECT grp, count(*), sum(val), max(name) FROM t GROUP BY grp").unwrap();
        let n = q.query_map([], |_| Ok(())).unwrap().count();
        assert_eq!(n, 1000);
    }
    let agg = t0.elapsed();

    let mut rng = Rng(7);
    let t0 = Instant::now();
    {
        let mut q = c.prepare_cached("SELECT sum(val) FROM t WHERE id BETWEEN ? AND ?").unwrap();
        for _ in 0..a.ranges {
            let lo = rng.below(a.rows as u64 - 100) as i64;
            std::hint::black_box(q.query_row(params![lo, lo + 99], |r| r.get::<_, i64>(0)).unwrap());
        }
    }
    let range = t0.elapsed();

    let mut rng = Rng(76);
    let t0 = Instant::now();
    {
        let mut q = c.prepare_cached("UPDATE t SET val = val + 1 WHERE id = ?").unwrap();
        for _ in 0..a.commits_per_thread() {
            let k = rng.below(a.rows as u64) as i64;
            q.execute(params![k]).unwrap();
        }
    }
    let commits_one = t0.elapsed();

    let barrier = Arc::new(Barrier::new(a.threads));
    let t0 = Instant::now();
    std::thread::scope(|s| {
        for t in 0..a.threads {
            let open = &open;
            let barrier = barrier.clone();
            s.spawn(move || {
                let c = open();
                let mut q = c.prepare_cached("UPDATE t SET val = val + 1 WHERE id = ?").unwrap();
                let mut rng = Rng(77 + t as u64);
                barrier.wait();
                for _ in 0..a.commits_per_thread() {
                    let k = rng.below(a.rows as u64) as i64;
                    q.execute(params![k]).unwrap();
                }
            });
        }
    });
    let commits = t0.elapsed();

    // Closing the last connection checkpoints the WAL, so it is timed too.
    let t0 = Instant::now();
    drop(c);
    let v: i64 = open().query_row("SELECT val FROM t WHERE id = ?", params![a.rows / 2], |r| r.get(0)).unwrap();
    let reopen = t0.elapsed();
    std::hint::black_box(v);
    Res { load, checkpoint, lookups, lookups_par, scan, agg, range, commits_one, commits, reopen }
}

fn main() {
    let a = args();
    println!(
        "rows={} threads={} commits={} lookups={} sync={:?} (cores: {})",
        a.rows,
        a.threads,
        a.commits,
        a.lookups,
        a.sync,
        std::thread::available_parallelism().map_or(0, |n| n.get())
    );
    let cd = fresh_dir("clank");
    let cr = bench_clank(&a, &cd);
    let _ = std::fs::remove_dir_all(&cd);
    #[cfg(feature = "sqlite-bench")]
    let sr = a.sqlite.then(|| {
        let sd = fresh_dir("sqlite");
        let r = bench_sqlite(&a, &sd);
        let _ = std::fs::remove_dir_all(&sd);
        r
    });
    #[cfg(not(feature = "sqlite-bench"))]
    let sr: Option<Res> = None;

    println!("\n{:<44} {:>10} {:>10} {:>8}", "workload", "clank", "sqlite", "ratio");
    let s = |f: fn(&Res) -> Duration| sr.as_ref().map(f);
    let n = a.rows as usize;
    let t = a.threads;
    rate("bulk load (1 txn, 1000-row INSERTs)", "rows/s", n, cr.load, s(|r| r.load));
    rate("bulk load + checkpoint", "rows/s", n, cr.load + cr.checkpoint, s(|r| r.load + r.checkpoint));
    rate("point lookup, 1 thread", "queries/s", a.lookups, cr.lookups, s(|r| r.lookups));
    let pl = a.lookups / t * t;
    rate(&format!("point lookup, {t} threads"), "queries/s", pl, cr.lookups_par, s(|r| r.lookups_par));
    rate("range sum, 100 rows by pk", "queries/s", a.ranges, cr.range, s(|r| r.range));
    rate("scan + filter + agg (full table)", "rows/s", n, cr.scan, s(|r| r.scan));
    rate("GROUP BY 1000 groups (full table)", "rows/s", n, cr.agg, s(|r| r.agg));
    let c1 = a.commits_per_thread();
    rate("durable 1-row commits, 1 thread", "commits/s", c1, cr.commits_one, s(|r| r.commits_one));
    rate(&format!("durable 1-row commits, {t} threads"), "commits/s", c1 * t, cr.commits, s(|r| r.commits));
    latency("close, reopen, first query", cr.reopen, s(|r| r.reopen));
}
