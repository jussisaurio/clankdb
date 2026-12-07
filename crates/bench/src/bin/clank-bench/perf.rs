//! The workloads of the instruction-count gate (`cargo xtask perf`).
//!
//! Each runs ClankDB at a small fixed size with fixed seeds, on one
//! thread: the database is in simulation mode (no background threads)
//! over the in-memory `SimVfs`, and rayon's pool is the main thread alone.
//! The xtask runs `clank-bench perf <name>` under Callgrind with
//! `--toggle-collect` on the workload's region function, so the setup is
//! not counted. A region function is `#[inline(never)]` and defines no
//! closure, so Callgrind sees exactly one function by that name.
use crate::engine::{Clank, Conn, Engine, Kind};
use crate::workloads as w;
use clank::vfs::SimVfs;
use clank::Options;
use std::sync::atomic::{AtomicI64, AtomicUsize};
use std::sync::Arc;

/// Rows of table `t`.
const ROWS: i64 = 20_000;
/// TPC-H-style orders (about 4 line items each).
const ORDERS: i64 = 2_000;
/// YCSB-style records and operations.
const RECORDS: i64 = 5_000;
const OPS: usize = 1_000;

/// The workloads, and the function Callgrind counts for each.
pub const WORKLOADS: [(&str, &str); 15] = [
    ("load", "clank_bench::perf::region_load"),
    ("lookup", "clank_bench::perf::region_lookup"),
    ("scan", "clank_bench::perf::region_scan"),
    ("group", "clank_bench::perf::region_group"),
    ("range", "clank_bench::perf::region_range"),
    ("commit", "clank_bench::perf::region_commit"),
    ("reopen", "clank_bench::perf::region_reopen"),
    ("tpch_q1", "clank_bench::perf::region_tpch_q1"),
    ("tpch_q6", "clank_bench::perf::region_tpch_q6"),
    ("tpch_q3", "clank_bench::perf::region_tpch_q3"),
    ("ycsb_a", "clank_bench::perf::region_ycsb"),
    ("ycsb_b", "clank_bench::perf::region_ycsb"),
    ("ycsb_c", "clank_bench::perf::region_ycsb"),
    ("ycsb_e", "clank_bench::perf::region_ycsb"),
    ("tpcc", "clank_bench::perf::region_tpcc"),
];

#[inline(never)]
fn region_load(c: &mut dyn Conn) {
    w::t_load(c, ROWS);
}

#[inline(never)]
fn region_lookup(c: &mut dyn Conn) {
    w::t_lookups(c, ROWS, 2_000, 42, None);
}

#[inline(never)]
fn region_scan(c: &mut dyn Conn) {
    w::t_scan(c);
}

#[inline(never)]
fn region_group(c: &mut dyn Conn) {
    w::t_group(c);
}

#[inline(never)]
fn region_range(c: &mut dyn Conn) {
    w::t_ranges(c, ROWS, 500, None);
}

#[inline(never)]
fn region_commit(c: &mut dyn Conn) {
    w::t_commits(c, ROWS, 200, 76, None);
}

#[inline(never)]
fn region_reopen(e: &mut Clank) {
    e.reopen();
    let mut c = e.connect();
    w::t_lookups(c.as_mut(), ROWS, 1, 9, None);
}

#[inline(never)]
fn region_tpch_q1(c: &mut dyn Conn) {
    c.scan(w::TPCH_Q1, &[]).expect("Q1");
}

#[inline(never)]
fn region_tpch_q6(c: &mut dyn Conn) {
    c.scan(w::TPCH_Q6, &[]).expect("Q6");
}

#[inline(never)]
fn region_tpch_q3(c: &mut dyn Conn) {
    c.scan(w::TPCH_Q3, &[]).expect("Q3");
}

/// The four YCSB-style workloads share one region function: their
/// bodies would be identical, and the linker folds identical functions
/// into one symbol.
#[inline(never)]
fn region_ycsb(c: &mut dyn Conn, ops: &[w::Op]) {
    w::ycsb_run(c, ops, None);
}

#[inline(never)]
fn region_tpcc(c: &mut dyn Conn) {
    w::tpcc_terminal(c, Kind::Clank, 0, 100, None, &AtomicUsize::new(0));
}

/// Run workload `name` once. False if there is no such workload.
pub fn run(name: &str) -> bool {
    if !WORKLOADS.iter().any(|(n, _)| *n == name) {
        return false;
    }
    rayon::ThreadPoolBuilder::new().num_threads(1).use_current_thread().build_global().expect("rayon pool");
    let opts = Options { sim: Some(1), ..Options::default() };
    let mut e = Clank::new(Arc::new(SimVfs::new()), opts);
    let mut conn = e.connect();
    let c = conn.as_mut();
    let k = Kind::Clank;
    match name {
        "load" => {
            w::create(c, k, w::T_DDL);
            region_load(c);
        },
        "tpch_q1" | "tpch_q6" | "tpch_q3" => {
            w::tpch_load(c, k, ORDERS);
            match name {
                "tpch_q1" => region_tpch_q1(c),
                "tpch_q6" => region_tpch_q6(c),
                _ => region_tpch_q3(c),
            }
        },
        "ycsb_a" | "ycsb_b" | "ycsb_c" | "ycsb_e" => {
            let y = match name {
                "ycsb_a" => w::Ycsb::A,
                "ycsb_b" => w::Ycsb::B,
                "ycsb_c" => w::Ycsb::C,
                _ => w::Ycsb::E,
            };
            w::ycsb_load(c, k, RECORDS);
            let ops = w::ycsb_ops(y, RECORDS, OPS, 0, &AtomicI64::new(RECORDS));
            region_ycsb(c, &ops);
        },
        "tpcc" => {
            w::tpcc_load(c, k, 1);
            region_tpcc(c);
        },
        _ => {
            w::create(c, k, w::T_DDL);
            w::t_load(c, ROWS);
            match name {
                "lookup" => region_lookup(c),
                "scan" => region_scan(c),
                "group" => region_group(c),
                "range" => region_range(c),
                "commit" => region_commit(c),
                _ => {
                    e.checkpoint();
                    drop(conn);
                    region_reopen(&mut e);
                },
            }
        },
    }
    true
}
