//! `clank-bench [--rows N] [--threads T] [--commits C] [--lookups L] [--ranges R] [--no-sqlite]`
//!
//! Runs the same workloads on ClankDB and on SQLite. Both are configured for
//! full durability: ClankDB syncs every group commit with F_FULLFSYNC on
//! macOS (fdatasync elsewhere); SQLite runs in WAL mode with
//! `synchronous=FULL` and `fullfsync=ON`.
#![forbid(unsafe_code)]
#![expect(clippy::disallowed_methods, reason = "benchmark driver")]
use clank::{Database, Value};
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
    sqlite: bool,
}

fn args() -> Args {
    let mut a = Args {
        rows: 1_000_000,
        threads: 8,
        commits: 2000,
        lookups: 200_000,
        ranges: 20_000,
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

fn fresh_dir(tag: &str) -> PathBuf {
    let d = std::env::temp_dir().join(format!("clank-bench-{}-{tag}", std::process::id()));
    let _ = std::fs::remove_dir_all(&d);
    std::fs::create_dir_all(&d).unwrap();
    d
}

struct Report {
    rows: Vec<(String, String, f64, Option<f64>)>,
}

impl Report {
    fn add(&mut self, name: &str, unit: &str, clank: f64, sqlite: Option<f64>) {
        let fmt = |x: f64| {
            if x >= 1e6 {
                format!("{:.2}M", x / 1e6)
            } else if x >= 1e3 {
                format!("{:.1}k", x / 1e3)
            } else {
                format!("{x:.1}")
            }
        };
        let ratio = sqlite.map(|s| format!("{:.2}x", clank / s)).unwrap_or_default();
        println!(
            "{name:<44} {:>10} {:>10} {:>8}   {unit}",
            fmt(clank),
            sqlite.map(fmt).unwrap_or_else(|| "-".into()),
            ratio
        );
        self.rows.push((name.into(), unit.into(), clank, sqlite));
    }
}

fn per_sec(n: usize, d: Duration) -> f64 {
    n as f64 / d.as_secs_f64()
}

const BATCH: i64 = 1000;

fn row_vals(i: i64) -> (i64, i64, String) {
    let mut r = Rng(i as u64 * 0x9E37_79B9 + 1);
    (r.below(1000) as i64, r.below(1_000_000) as i64, format!("name-{}", r.below(100_000)))
}

// ------------------------------------------------------------------ ClankDB

struct ClankRes {
    load: Duration,
    lookups: Duration,
    lookups_par: Duration,
    scan: Duration,
    agg: Duration,
    range: Duration,
    commits: Duration,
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

fn bench_clank(a: &Args, dir: &Path) -> ClankRes {
    let db = Database::open(dir).unwrap();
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

    // 2. Point lookups, one thread.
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

    // 3. Point lookups, many threads.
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

    // 4. Full scan with a filter.
    let t0 = Instant::now();
    let r = c.query("SELECT count(*), sum(val) FROM t WHERE val % 7 = 3 AND grp < 500", &[]).unwrap();
    let scan = t0.elapsed();
    std::hint::black_box(r);

    // 5. Group-by aggregate.
    let t0 = Instant::now();
    let r = c.query("SELECT grp, count(*), sum(val), max(name) FROM t GROUP BY grp", &[]).unwrap();
    let agg = t0.elapsed();
    assert_eq!(r.rows.len(), 1000);

    // 6. Short range scans (pk pushdown).
    let mut rng = Rng(7);
    let t0 = Instant::now();
    for _ in 0..a.ranges {
        let lo = rng.below(a.rows as u64 - 100) as i64;
        std::hint::black_box(
            c.query("SELECT sum(val) FROM t WHERE id BETWEEN ? AND ?", &[lo.into(), (lo + 99).into()]).unwrap(),
        );
    }
    let range = t0.elapsed();

    // 7. Durable single-row commits from many threads (group commit).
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
                for _ in 0..a.commits / a.threads {
                    let k = rng.below(a.rows as u64) as i64;
                    c.execute_with("UPDATE t SET val = val + 1 WHERE id = ?", &[k.into()]).unwrap();
                }
            });
        }
    });
    let commits = t0.elapsed();
    ClankRes { load, lookups, lookups_par, scan, agg, range, commits }
}

// ------------------------------------------------------------------- SQLite

#[cfg(feature = "sqlite-bench")]
fn bench_sqlite(a: &Args, dir: &Path) -> ClankRes {
    use rusqlite::{params, Connection};
    let path = dir.join("bench.sqlite");
    let open = || {
        let c = Connection::open(&path).unwrap();
        c.execute_batch(
            "PRAGMA journal_mode=WAL; PRAGMA synchronous=FULL; PRAGMA fullfsync=ON; PRAGMA cache_size=-1000000;",
        )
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
                for _ in 0..a.commits / a.threads {
                    let k = rng.below(a.rows as u64) as i64;
                    q.execute(params![k]).unwrap();
                }
            });
        }
    });
    let commits = t0.elapsed();
    ClankRes { load, lookups, lookups_par, scan, agg, range, commits }
}

fn main() {
    let a = args();
    println!(
        "rows={} threads={} commits={} lookups={} (cores: {})",
        a.rows,
        a.threads,
        a.commits,
        a.lookups,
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
    let sr: Option<ClankRes> = None;

    println!("\n{:<44} {:>10} {:>10} {:>8}", "workload", "clank", "sqlite", "ratio");
    let mut rep = Report { rows: Vec::new() };
    let s = |f: fn(&ClankRes) -> Duration| sr.as_ref().map(f);
    let n = a.rows as usize;
    rep.add("bulk load (1 txn, 1000-row INSERTs)", "rows/s", per_sec(n, cr.load), s(|r| r.load).map(|d| per_sec(n, d)));
    rep.add(
        "point lookup, 1 thread",
        "queries/s",
        per_sec(a.lookups, cr.lookups),
        s(|r| r.lookups).map(|d| per_sec(a.lookups, d)),
    );
    let pl = a.lookups / a.threads * a.threads;
    rep.add(
        &format!("point lookup, {} threads", a.threads),
        "queries/s",
        per_sec(pl, cr.lookups_par),
        s(|r| r.lookups_par).map(|d| per_sec(pl, d)),
    );
    rep.add(
        "range sum, 100 rows by pk",
        "queries/s",
        per_sec(a.ranges, cr.range),
        s(|r| r.range).map(|d| per_sec(a.ranges, d)),
    );
    rep.add("scan + filter + agg (full table)", "rows/s", per_sec(n, cr.scan), s(|r| r.scan).map(|d| per_sec(n, d)));
    rep.add("GROUP BY 1000 groups (full table)", "rows/s", per_sec(n, cr.agg), s(|r| r.agg).map(|d| per_sec(n, d)));
    let nc = a.commits / a.threads * a.threads;
    rep.add(
        &format!("durable 1-row commits, {} threads", a.threads),
        "commits/s",
        per_sec(nc, cr.commits),
        s(|r| r.commits).map(|d| per_sec(nc, d)),
    );
    let _ = rep.rows.len();
}
