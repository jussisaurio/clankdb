//! `clank-bench`: ClankDB against SQLite and DuckDB.
//!
//! * `clank-bench report [options]`: run the workloads at full size on
//!   each engine and print a table; `--out FILE` also writes the results
//!   as JSON. `cargo xtask bench` runs this and commits the results file
//!   (`crates/bench/results.json`) and the DESIGN.md table made from it.
//! * `clank-bench perf <workload>`: one workload of the instruction-count
//!   gate, at its small fixed size (see `perf`). `perf --list` prints the
//!   workloads.
//!
//! Report options: `--quick` (small sizes, for a smoke test), `--rows N`,
//! `--threads T`, `--orders N`, `--records N`, `--seconds S` (how long
//! each throughput phase runs), `--sync full|barrier`, `--engines
//! clank,sqlite,duckdb`, `--groups micro,tpch,ycsb,tpcc,clickbench`,
//! `--hits CSV` and `--hits-rows N` (ClickBench data), `--dir DIR`
//! (scratch space), `--commit REV` (recorded as ClankDB's version).
//!
//! Durability: ClankDB syncs each group commit (F_FULLFSYNC on macOS with
//! `--sync full`, F_BARRIERFSYNC with `--sync barrier`, fdatasync
//! elsewhere); SQLite runs WAL with `synchronous=FULL` and `fullfsync`
//! following `--sync`; DuckDB syncs its log at each commit, with
//! `fsync_mode = 'FULL'` (F_FULLFSYNC on macOS) under `--sync full` and its
//! default fsync under `--sync barrier`. Each engine holds the data in
//! memory: ClankDB
//! always, SQLite with a 1 GB page cache, DuckDB by default.
//!
//! Each workload's results are checked across the engines (TPC-H-style
//! queries, scans and aggregates must give equal rows; TPC-C-style
//! counters must agree with the orders written), and ClickBench compares
//! every ClankDB result with SQLite's.
#![deny(unsafe_code)]
#![expect(clippy::disallowed_methods, clippy::disallowed_types, reason = "benchmark driver: files, threads and clocks")]

mod clickbench;
mod engine;
mod measure;
mod perf;
mod workloads;

use clank::vfs::SyncMode;
use engine::{Conn, Kind, V};
use serde_json::json;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;
use std::time::{Duration, Instant};
use workloads as w;

struct Args {
    rows: i64,
    threads: usize,
    orders: i64,
    records: i64,
    /// The length of each YCSB client's list of operations, which it
    /// cycles through.
    ycsb_ops: usize,
    /// How long each throughput phase runs.
    seconds: f64,
    sync: SyncMode,
    engines: Vec<Kind>,
    groups: Vec<String>,
    hits: Option<PathBuf>,
    hits_rows: usize,
    dir: PathBuf,
    out: Option<PathBuf>,
    commit: String,
}

fn args(v: &[String]) -> Args {
    let mut a = Args {
        rows: 1_000_000,
        threads: 8,
        orders: 1_500_000,
        records: 250_000,
        ycsb_ops: 100_000,
        seconds: 5.0,
        sync: SyncMode::Full,
        engines: vec![Kind::Clank, Kind::Sqlite, Kind::Duckdb],
        groups: ["micro", "tpch", "ycsb", "tpcc", "clickbench"].map(String::from).to_vec(),
        hits: None,
        hits_rows: 1_000_000,
        dir: std::env::temp_dir().join(format!("clank-bench-{}", std::process::id())),
        out: None,
        commit: String::new(),
    };
    let mut i = 0;
    while i < v.len() {
        let val = || v.get(i + 1).map(String::as_str).unwrap_or_else(|| panic!("{} needs a value", v[i]));
        let num = || val().replace('_', "").parse::<u64>().unwrap_or_else(|_| panic!("{} takes a number", v[i]));
        match v[i].as_str() {
            "--quick" => {
                (a.rows, a.orders, a.records, a.ycsb_ops) = (50_000, 20_000, 20_000, 10_000);
                (a.seconds, a.hits_rows) = (1.0, 50_000);
                i += 1;
                continue;
            },
            "--rows" => a.rows = num() as i64,
            "--threads" => a.threads = num() as usize,
            "--orders" => a.orders = num() as i64,
            "--records" => a.records = num() as i64,
            "--seconds" => a.seconds = val().parse().expect("--seconds takes a number"),
            "--hits-rows" => a.hits_rows = num() as usize,
            "--sync" => {
                a.sync = match val() {
                    "full" => SyncMode::Full,
                    "barrier" => SyncMode::Barrier,
                    other => panic!("--sync takes full or barrier, not {other}"),
                }
            },
            "--engines" => {
                a.engines = val()
                    .split(',')
                    .map(|e| match e {
                        "clank" => Kind::Clank,
                        "sqlite" => Kind::Sqlite,
                        "duckdb" => Kind::Duckdb,
                        other => panic!("unknown engine {other}"),
                    })
                    .collect()
            },
            "--groups" => a.groups = val().split(',').map(String::from).collect(),
            "--hits" => a.hits = Some(PathBuf::from(val())),
            "--dir" => a.dir = PathBuf::from(val()),
            "--out" => a.out = Some(PathBuf::from(val())),
            "--commit" => a.commit = val().to_string(),
            other => panic!("unknown argument {other}"),
        }
        i += 2;
    }
    a
}

#[global_allocator]
static ALLOC: measure::Counting = measure::Counting;

fn main() {
    let v: Vec<String> = std::env::args().skip(1).collect();
    match v.first().map(String::as_str) {
        Some("perf") => match v.get(1).map(String::as_str) {
            Some("--list") => {
                for name in perf::WORKLOADS {
                    println!("{name}");
                }
            },
            Some(name) if perf::run(name) => {},
            _ => {
                eprintln!("usage: clank-bench perf <workload> | perf --list");
                std::process::exit(2);
            },
        },
        Some("report") => report(&args(&v[1..])),
        _ => {
            eprintln!("usage: clank-bench report [options] | perf <workload> | perf --list");
            std::process::exit(2);
        },
    }
}

// ------------------------------------------------------------------ report

/// What a workload measures.
struct Measure {
    name: &'static str,
    label: &'static str,
    unit: &'static str,
    higher_is_better: bool,
}

const fn m(name: &'static str, label: &'static str, unit: &'static str, higher_is_better: bool) -> Measure {
    Measure { name, label, unit, higher_is_better }
}

const MEASURES: [Measure; 20] = [
    m("load", "bulk load, one transaction", "rows/s", true),
    m("checkpoint", "checkpoint after the load", "ms", false),
    m("lookup", "point lookup, 1 thread", "q/s", true),
    m("lookup_par", "point lookup, T threads", "q/s", true),
    m("lookup_txn", "point lookup, 1000 per transaction, 1 thread", "q/s", true),
    m("lookup_txn_par", "point lookup, 1000 per transaction, T threads", "q/s", true),
    m("range", "range sum (100 rows)", "q/s", true),
    m("scan", "scan + filter + aggregate", "ms", false),
    m("group", "GROUP BY (1000 groups)", "ms", false),
    m("commit", "durable 1-row commits, 1 thread", "commits/s", true),
    m("commit_par", "durable 1-row commits, T threads", "commits/s", true),
    m("reopen", "close, reopen, first query", "ms", false),
    m("tpch_q1", "TPC-H-style Q1", "ms", false),
    m("tpch_q6", "TPC-H-style Q6", "ms", false),
    m("tpch_q3", "TPC-H-style Q3", "ms", false),
    m("ycsb_a", "YCSB-style A (50% updates), T threads", "ops/s", true),
    m("ycsb_b", "YCSB-style B (5% updates), T threads", "ops/s", true),
    m("ycsb_c", "YCSB-style C (reads), T threads", "ops/s", true),
    m("ycsb_e", "YCSB-style E (short scans), T threads", "ops/s", true),
    m("tpcc", "TPC-C-style New-Order + Payment, T threads", "txn/s", true),
];

/// Results of one engine: measure name -> value in the measure's unit.
type Vals = BTreeMap<&'static str, f64>;
/// Result rows to check across engines: check name -> rows.
type Checks = BTreeMap<String, Vec<Vec<V>>>;

fn secs(d: Duration) -> f64 {
    d.as_secs_f64()
}

fn timed<T>(f: impl FnOnce() -> T) -> (f64, T) {
    let t0 = Instant::now();
    let r = f();
    (secs(t0.elapsed()), r)
}

/// The best of `n` runs of a query, in milliseconds.
fn best_ms(c: &mut dyn Conn, sql: &str, n: usize) -> f64 {
    (0..n)
        .map(|_| timed(|| c.scan(sql, &[]).unwrap_or_else(|e| panic!("{sql}: {e}"))).0 * 1e3)
        .fold(f64::INFINITY, f64::min)
}

fn fresh_dir(a: &Args, tag: &str, kind: Kind) -> PathBuf {
    let d = a.dir.join(format!("{tag}-{}", kind.name()));
    let _ = std::fs::remove_dir_all(&d);
    std::fs::create_dir_all(&d).expect("create the scratch directory");
    d
}

/// No bound on a phase's count: the clock (`Args::seconds`) ends it.
const ALL: usize = usize::MAX;

fn until(a: &Args) -> w::Until {
    Some(Instant::now() + Duration::from_secs_f64(a.seconds))
}

/// Table `t`: load, lookups, ranges, scans, commits, reopen.
fn micro(a: &Args, kind: Kind, vals: &mut Vals, checks: &mut Checks) {
    let dir = fresh_dir(a, "micro", kind);
    let mut e = engine::open(kind, &dir, a.sync);
    let mut c = e.connect();
    w::create(c.as_mut(), kind, w::T_DDL);
    let (s, ()) = timed(|| w::t_load(c.as_mut(), a.rows));
    vals.insert("load", a.rows as f64 / s);
    vals.insert("checkpoint", timed(|| e.checkpoint()).0 * 1e3);
    // Each throughput phase runs for `a.seconds`; `ALL` only bounds the count.
    let (s, n) = timed(|| w::t_lookups(c.as_mut(), a.rows, ALL, 42, until(a)));
    vals.insert("lookup", n as f64 / s);
    let (s, n) = w::par(e.as_ref(), a.threads, a.seconds, |t, c, u| w::t_lookups(c, a.rows, ALL, 1000 + t as u64, u));
    vals.insert("lookup_par", n as f64 / s);
    let (s, n) = timed(|| w::t_lookups_txn(c.as_mut(), a.rows, ALL, 43, until(a)));
    vals.insert("lookup_txn", n as f64 / s);
    let (s, n) =
        w::par(e.as_ref(), a.threads, a.seconds, |t, c, u| w::t_lookups_txn(c, a.rows, ALL, 2000 + t as u64, u));
    vals.insert("lookup_txn_par", n as f64 / s);
    let (s, n) = timed(|| w::t_ranges(c.as_mut(), a.rows, ALL, until(a)));
    vals.insert("range", n as f64 / s);
    for (name, sql) in [("scan", w::T_SCAN), ("group", w::T_GROUP)] {
        let rows = c.rows(sql, &[]).unwrap_or_else(|e| panic!("{sql}: {e}"));
        checks.insert(format!("micro {name}"), sorted(rows));
        vals.insert(name, best_ms(c.as_mut(), sql, 5));
    }
    // Give each engine the same log suffix. A timed commit loop would
    // give faster writers more work at reopen. Include the last connection
    // closing (SQLite can checkpoint there) and keep the new one alive.
    let key = [clank::Value::Int(a.rows / 2)];
    c.exec(w::T_UPDATE, &key).expect("commit before reopen");
    let expected = c.rows(w::T_LOOKUP, &key).expect("read before reopen");
    assert_eq!(expected.len(), 1);
    let (s, (mut c, recovered)) = timed(|| {
        drop(c);
        e.reopen();
        let mut next = e.connect();
        let row = next.rows(w::T_LOOKUP, &key).expect("read after reopen");
        (next, row)
    });
    vals.insert("reopen", s * 1e3);
    assert_eq!(recovered, expected, "reopen lost a committed update");
    checks.insert("micro reopen".into(), recovered);
    let (s, n) = timed(|| w::t_commits(c.as_mut(), a.rows, ALL, 76, until(a)));
    vals.insert("commit", n as f64 / s);
    let (s, n) = w::par(e.as_ref(), a.threads, a.seconds, |t, c, u| w::t_commits(c, a.rows, ALL, 77 + t as u64, u));
    vals.insert("commit_par", n as f64 / s);
    drop(c);
    drop(e);
    let _ = std::fs::remove_dir_all(&dir);
}

/// GROUP BY results come in any order; sort them to compare.
fn sorted(mut rows: Vec<Vec<V>>) -> Vec<Vec<V>> {
    rows.sort_by(|x, y| x.partial_cmp(y).unwrap_or(std::cmp::Ordering::Equal));
    rows
}

fn tpch(a: &Args, kind: Kind, vals: &mut Vals, checks: &mut Checks) {
    let dir = fresh_dir(a, "tpch", kind);
    let e = engine::open(kind, &dir, a.sync);
    let mut c = e.connect();
    let (s, ()) = timed(|| w::tpch_load(c.as_mut(), kind, a.orders));
    eprintln!("  {}: TPC-H-style load {s:.1} s", kind.name());
    e.checkpoint();
    for (name, sql) in [("tpch_q1", w::TPCH_Q1), ("tpch_q6", w::TPCH_Q6), ("tpch_q3", w::TPCH_Q3)] {
        checks.insert(name.to_string(), c.rows(sql, &[]).unwrap_or_else(|e| panic!("{name}: {e}")));
        vals.insert(name, best_ms(c.as_mut(), sql, 3));
    }
    drop((c, e));
    let _ = std::fs::remove_dir_all(&dir);
}

fn ycsb(a: &Args, kind: Kind, vals: &mut Vals) {
    let dir = fresh_dir(a, "ycsb", kind);
    let e = engine::open(kind, &dir, a.sync);
    let mut c = e.connect();
    let (s, ()) = timed(|| w::ycsb_load(c.as_mut(), kind, a.records));
    eprintln!("  {}: YCSB-style load {s:.1} s", kind.name());
    e.checkpoint();
    // Each client inserts its own range of keys, above the loaded ones.
    let mut next_key = a.records;
    for (name, y) in [("ycsb_a", w::Ycsb::A), ("ycsb_b", w::Ycsb::B), ("ycsb_c", w::Ycsb::C), ("ycsb_e", w::Ycsb::E)] {
        let ops: Vec<Mutex<Vec<w::Op>>> =
            (0..a.threads).map(|t| Mutex::new(w::ycsb_ops(y, a.records, a.ycsb_ops, t as u64))).collect();
        let (s, n) = w::par(e.as_ref(), a.threads, a.seconds, |t, c, u| {
            let mut ops = ops[t].lock().expect("YCSB operations");
            w::ycsb_run::<true>(c, &mut ops, ALL, next_key + ((t as i64) << 32), u)
        });
        next_key += (a.threads as i64) << 32;
        vals.insert(name, n as f64 / s);
    }
    drop((c, e));
    let _ = std::fs::remove_dir_all(&dir);
}

fn tpcc(a: &Args, kind: Kind, vals: &mut Vals) {
    let dir = fresh_dir(a, "tpcc", kind);
    let e = engine::open(kind, &dir, a.sync);
    let mut c = e.connect();
    w::tpcc_load(c.as_mut(), kind, a.threads as i64);
    e.checkpoint();
    let retries = AtomicUsize::new(0);
    let (s, n) =
        w::par(e.as_ref(), a.threads, a.seconds, |t, c, u| w::tpcc_terminal(c, kind, t as i64, ALL, u, &retries));
    vals.insert("tpcc", n as f64 / s);
    w::tpcc_check(c.as_mut(), a.threads as i64);
    eprintln!("  {}: TPC-C-style {n} transactions, {} retries", kind.name(), retries.load(Ordering::Relaxed));
    drop((c, e));
    let _ = std::fs::remove_dir_all(&dir);
}

/// One engine's ClickBench run.
#[derive(Default)]
struct Click {
    load_s: f64,
    /// The rows loaded.
    loaded: usize,
    /// Per query: best-of-3 time in ms, or the error.
    ms: Vec<Result<f64, String>>,
    rows: Vec<Vec<Vec<V>>>,
    /// SQLite only: the whole results `compare` needs (`full_query`).
    full: BTreeMap<usize, Vec<Vec<V>>>,
}

fn clickbench_run(a: &Args, kind: Kind, hits: &Path) -> Click {
    let dir = fresh_dir(a, "clickbench", kind);
    let e = engine::open(kind, &dir, a.sync);
    let mut c = e.connect();
    let file = std::fs::File::open(hits).unwrap_or_else(|e| panic!("{}: {e}", hits.display()));
    let cols = clickbench::columns();
    let mut rows = clickbench::rows(std::io::BufReader::with_capacity(1 << 20, file), &cols, a.hits_rows);
    let (load_s, loaded) = timed(|| clickbench::load(c.as_mut(), kind, &mut rows));
    eprintln!("  {}: ClickBench load of {loaded} rows {load_s:.1} s", kind.name());
    e.checkpoint();
    let mut out = Click { load_s, loaded, ..Click::default() };
    for (i, sql) in clickbench::queries(kind).into_iter().enumerate() {
        let q = i + 1;
        match c.rows(sql, &[]) {
            Ok(r) => {
                out.rows.push(r);
                out.ms.push(Ok(best_ms(c.as_mut(), sql, 3)));
            },
            Err(err) => {
                out.rows.push(Vec::new());
                out.ms.push(Err(err.to_string()));
            },
        }
        if let Some(full) = clickbench::full_query(q, sql).filter(|_| kind == Kind::Sqlite) {
            out.full.insert(q, c.rows(&full, &[]).unwrap_or_else(|e| panic!("{full}: {e}")));
        }
    }
    drop((c, e));
    let _ = std::fs::remove_dir_all(&dir);
    out
}

/// ClickBench on every engine; the JSON section of the results and
/// whether every ClankDB result was correct.
fn clickbench(a: &Args, hits: &Path) -> (serde_json::Value, bool) {
    let mut runs: BTreeMap<&str, Click> = BTreeMap::new();
    for &kind in &a.engines {
        runs.insert(kind.name(), clickbench_run(a, kind, hits));
    }
    let mut ok = true;
    let mut supported = 0;
    let mut per_query = Vec::new();
    for q in 1..=43 {
        let ms = |e: &str| runs.get(e).and_then(|r| r.ms[q - 1].as_ref().ok().copied());
        let unsupported = clickbench::UNSUPPORTED.iter().find(|(n, _)| *n == q).map(|(_, why)| *why);
        let status = match (runs.get("clank"), runs.get("sqlite")) {
            (Some(cl), Some(sq)) => match (&cl.ms[q - 1], &sq.ms[q - 1]) {
                (Err(e), _) => match unsupported {
                    Some(why) => format!("unsupported: {why}"),
                    None => {
                        ok = false;
                        format!("error: {e}")
                    },
                },
                (Ok(_), Err(e)) => {
                    ok = false;
                    format!("SQLite failed: {e}")
                },
                (Ok(_), Ok(_)) => {
                    let sql = clickbench::queries(Kind::Sqlite)[q - 1];
                    let full = sq.full.get(&q).map(Vec::as_slice);
                    match clickbench::compare(q, sql, &cl.rows[q - 1], &sq.rows[q - 1], full) {
                        clickbench::Verdict::Exact => "exact".to_string(),
                        clickbench::Verdict::Ties => "equal up to ties".to_string(),
                        clickbench::Verdict::Mismatch => {
                            ok = false;
                            "MISMATCH".to_string()
                        },
                    }
                },
            },
            _ => "not compared".to_string(),
        };
        if status == "exact" || status == "equal up to ties" {
            supported += 1;
        }
        if unsupported.is_some() && !status.starts_with("unsupported") {
            eprintln!("ClickBench Q{q} now runs on ClankDB: remove it from clickbench::UNSUPPORTED");
        }
        per_query.push(json!({
            "q": q,
            "clank_ms": ms("clank"),
            "sqlite_ms": ms("sqlite"),
            "duckdb_ms": ms("duckdb"),
            "clank_result": status,
        }));
    }
    let load: BTreeMap<&str, f64> = runs.iter().map(|(k, r)| (*k, round(r.load_s, 3))).collect();
    let loaded: Vec<usize> = runs.values().map(|r| r.loaded).collect();
    if loaded.windows(2).any(|w| w[0] != w[1]) {
        eprintln!("ClickBench: the engines loaded different row counts: {loaded:?}");
        ok = false;
    }
    let section = json!({
        "rows": loaded.first().copied().unwrap_or(0),
        "queries": 43,
        "supported": supported,
        "load_s": load,
        "per_query": per_query,
    });
    (section, ok)
}

fn round(x: f64, digits: i32) -> f64 {
    let p = 10f64.powi(digits);
    (x * p).round() / p
}

/// Three significant digits.
fn sig(x: f64) -> f64 {
    if x == 0.0 || !x.is_finite() {
        return x;
    }
    round(x, 2 - x.abs().log10().floor() as i32)
}

/// How many times better ClankDB is than `other` (more than 1: better).
fn ratio(m: &Measure, clank: f64, other: f64) -> f64 {
    sig(if m.higher_is_better { clank / other } else { other / clank })
}

/// Days since 1970-01-01 as a civil date (Howard Hinnant's algorithm).
fn civil(days: i64) -> (i64, i64, i64) {
    let z = days + 719_468;
    let era = z.div_euclid(146_097);
    let doe = z.rem_euclid(146_097);
    let yoe = (doe - doe / 1460 + doe / 36_524 - doe / 146_096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let d = doy - (153 * mp + 2) / 5 + 1;
    let m = if mp < 10 { mp + 3 } else { mp - 9 };
    (yoe + era * 400 + i64::from(m <= 2), m, d)
}

fn today() -> String {
    let secs = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map_or(0, |d| d.as_secs());
    let (y, m, d) = civil((secs / 86_400) as i64);
    format!("{y:04}-{m:02}-{d:02}")
}

/// The CPU, core count and memory, as the OS reports them.
fn machine() -> String {
    let run = |cmd: &str, args: &[&str]| {
        std::process::Command::new(cmd)
            .args(args)
            .output()
            .ok()
            .filter(|o| o.status.success())
            .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string())
            .filter(|s| !s.is_empty())
    };
    let cores = std::thread::available_parallelism().map_or(0, |n| n.get());
    let (cpu, mem) = if cfg!(target_os = "macos") {
        let mem = run("sysctl", &["-n", "hw.memsize"]).and_then(|m| m.parse::<u64>().ok());
        (run("sysctl", &["-n", "machdep.cpu.brand_string"]), mem)
    } else {
        let info = std::fs::read_to_string("/proc/cpuinfo").unwrap_or_default();
        let cpu = info.lines().find(|l| l.starts_with("model name")).and_then(|l| l.split(':').nth(1));
        let mem = std::fs::read_to_string("/proc/meminfo").ok().and_then(|m| {
            m.lines().find(|l| l.starts_with("MemTotal")).and_then(|l| l.split_whitespace().nth(1)?.parse::<u64>().ok())
        });
        (cpu.map(|c| c.trim().to_string()), mem.map(|k| k * 1024))
    };
    format!(
        "{}, {cores} cores, {} GB, {} {}",
        cpu.unwrap_or_else(|| std::env::consts::ARCH.to_string()),
        mem.map_or(0, |b| b >> 30),
        std::env::consts::OS,
        std::env::consts::ARCH
    )
}

fn fmt(x: f64) -> String {
    if x >= 1e6 {
        format!("{:.2}M", x / 1e6)
    } else if x >= 1e3 {
        format!("{:.1}K", x / 1e3)
    } else if x >= 10.0 {
        format!("{x:.1}")
    } else {
        format!("{x:.2}")
    }
}

fn report(a: &Args) {
    let has = |g: &str| a.groups.iter().any(|x| x == g);
    let mut vals: BTreeMap<&str, Vals> = BTreeMap::new();
    let mut checks: BTreeMap<&str, Checks> = BTreeMap::new();
    for &kind in &a.engines {
        let (v, ch) = (vals.entry(kind.name()).or_default(), checks.entry(kind.name()).or_default());
        eprintln!("{}:", kind.name());
        if has("micro") {
            micro(a, kind, v, ch);
        }
        if has("tpch") {
            tpch(a, kind, v, ch);
        }
        if has("ycsb") {
            ycsb(a, kind, v);
        }
        if has("tpcc") {
            tpcc(a, kind, v);
        }
    }
    // Every engine must give the same answers.
    let mut ok = true;
    if let Some(base) = checks.get("sqlite") {
        for (engine, ch) in &checks {
            for (name, rows) in ch {
                if base.get(name).is_some_and(|b| b != rows) {
                    eprintln!("{engine}: {name} differs from SQLite's result");
                    ok = false;
                }
            }
        }
    }
    let engines: Vec<&str> = a.engines.iter().map(|k| k.name()).collect();
    let mut rows = Vec::new();
    println!(
        "{:<44} {:>10} {:>10} {:>10} {:>9} {:>9}",
        "workload", "clank", "sqlite", "duckdb", "vs sqlite", "vs duckdb"
    );
    for m in &MEASURES {
        let get = |e: &str| vals.get(e).and_then(|v| v.get(m.name)).copied();
        if get("clank").or(get("sqlite")).or(get("duckdb")).is_none() {
            continue;
        }
        let clank = get("clank").map(sig);
        let (sqlite, duckdb) = (get("sqlite").map(sig), get("duckdb").map(sig));
        let vs = |o: Option<f64>| clank.zip(o).map(|(c, o)| ratio(m, c, o));
        let show = |x: Option<f64>| x.map_or_else(|| "-".into(), fmt);
        let showr = |x: Option<f64>| x.map_or_else(|| "-".into(), |r| format!("{r:.2}x"));
        println!(
            "{:<44} {:>10} {:>10} {:>10} {:>9} {:>9}   {}",
            m.label,
            show(clank),
            show(sqlite),
            show(duckdb),
            showr(vs(sqlite)),
            showr(vs(duckdb)),
            m.unit
        );
        rows.push(json!({
            "name": m.name,
            "label": m.label,
            "unit": m.unit,
            "higher_is_better": m.higher_is_better,
            "clank": clank,
            "sqlite": sqlite,
            "duckdb": duckdb,
            "vs_sqlite": vs(sqlite),
            "vs_duckdb": vs(duckdb),
        }));
    }
    let click = match (&a.hits, has("clickbench")) {
        (Some(hits), true) => {
            let (section, good) = clickbench(a, hits);
            ok &= good;
            println!("\nClickBench ({} rows): ClankDB runs {} of 43 queries", section["rows"], section["supported"]);
            println!("{:>4} {:>10} {:>10} {:>10}  ClankDB result", "q", "clank ms", "sqlite ms", "duckdb ms");
            for q in section["per_query"].as_array().into_iter().flatten() {
                let ms = |k: &str| q[k].as_f64().map_or_else(|| "-".into(), |x| format!("{x:.1}"));
                println!(
                    "{:>4} {:>10} {:>10} {:>10}  {}",
                    q["q"],
                    ms("clank_ms"),
                    ms("sqlite_ms"),
                    ms("duckdb_ms"),
                    q["clank_result"].as_str().unwrap_or("")
                );
            }
            section
        },
        (None, true) => {
            eprintln!("ClickBench skipped: no --hits file");
            serde_json::Value::Null
        },
        _ => serde_json::Value::Null,
    };
    if let Some(out) = &a.out {
        let versions = json!({
            "clank": format!("{}{}", env!("CARGO_PKG_VERSION"), if a.commit.is_empty() { String::new() } else { format!(" ({})", a.commit) }),
            "sqlite": engine::sqlite_version(),
            "duckdb": engine::duck::version(),
        });
        let doc = json!({
            "schema": 1,
            "note": "One run. Ratios are ClankDB against each engine; more than 1 means ClankDB is better.",
            "runs": 1,
            "date": today(),
            "machine": machine(),
            "engines": engines,
            "versions": versions,
            "settings": {
                "sync": if a.sync == SyncMode::Full { "full" } else { "barrier" },
                "threads": a.threads,
                "seconds_per_phase": a.seconds,
                "rows": a.rows,
                "tpch_orders": a.orders,
                "ycsb_records": a.records,
                "ycsb_ops": a.ycsb_ops,
                "tpcc_warehouses": a.threads,
                "sqlite_memstatus": !engine::sqlite_memstatus_off(),
            },
            "workloads": rows,
            "clickbench": click,
        });
        let text = serde_json::to_string_pretty(&doc).expect("results json") + "\n";
        std::fs::write(out, text).unwrap_or_else(|e| panic!("{}: {e}", out.display()));
    }
    let _ = std::fs::remove_dir_all(&a.dir);
    if !ok {
        eprintln!("clank-bench: some results were wrong (see above)");
        std::process::exit(1);
    }
}
