//! The workloads of the instruction-count gate (`cargo xtask perf`).
//!
//! Each runs ClankDB at a small fixed size with fixed seeds, on one
//! thread: the database is in simulation mode (no background threads)
//! over the in-memory `SimVfs`, and rayon's pool is the main thread alone.
//! The xtask runs `clank-bench perf <name>` under Callgrind with
//! collection off; the workload sets up, then measures its region
//! (`measured`): Callgrind collects only between the region's two client
//! requests, and the workload prints the region's allocations (`measure`).
use crate::engine::{Clank, Engine, Kind};
use crate::measure;
use crate::workloads as w;
use clank::vfs::SimVfs;
use clank::Options;
use std::sync::atomic::AtomicUsize;
use std::sync::Arc;

/// Rows of table `t`.
const ROWS: i64 = 20_000;
/// TPC-H-style orders (about 4 line items each).
const ORDERS: i64 = 2_000;
/// YCSB-style records and operations.
const RECORDS: i64 = 5_000;
const OPS: usize = 1_000;

/// The workloads.
pub const WORKLOADS: [&str; 16] = [
    "load",
    "lookup",
    "join_probe",
    "scan",
    "group",
    "range",
    "commit",
    "reopen",
    "tpch_q1",
    "tpch_q6",
    "tpch_q3",
    "ycsb_a",
    "ycsb_b",
    "ycsb_c",
    "ycsb_e",
    "tpcc",
];

/// Run `region` with Callgrind collecting, and print its allocations,
/// `allocations <n>`, for the xtask (`measure`). The region's result is a
/// count of rows or operations, dropped after the measurement.
fn measured<T>(region: impl FnOnce() -> T) {
    let before = measure::allocations();
    measure::collect();
    let result = region();
    measure::collect();
    drop(result);
    println!("allocations {}", measure::allocations().wrapping_sub(before));
}

/// Run workload `name` once. False if there is no such workload.
pub fn run(name: &str) -> bool {
    if !WORKLOADS.contains(&name) {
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
            measured(|| w::t_load(c, ROWS));
        },
        "tpch_q1" | "tpch_q6" | "tpch_q3" => {
            w::tpch_load(c, k, ORDERS);
            match name {
                "tpch_q1" => measured(|| c.scan(w::TPCH_Q1, &[]).expect("Q1")),
                "tpch_q6" => measured(|| c.scan(w::TPCH_Q6, &[]).expect("Q6")),
                _ => measured(|| c.scan(w::TPCH_Q3, &[]).expect("Q3")),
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
            let mut ops = w::ycsb_ops(y, RECORDS, OPS, 0);
            measured(|| w::ycsb_run(c, &mut ops, OPS, RECORDS, None));
        },
        "tpcc" => {
            w::tpcc_load(c, k, 1);
            measured(|| w::tpcc_terminal(c, Kind::Clank, 0, 100, None, &AtomicUsize::new(0)));
        },
        _ => {
            w::create(c, k, w::T_DDL);
            w::t_load(c, ROWS);
            match name {
                "lookup" => measured(|| w::t_lookups(c, ROWS, 2_000, 42, None)),
                "join_probe" => measured(|| {
                    // One left row supplies a different primary-key lookup on
                    // each execution. Rebuilding the full right input is costly.
                    let sql = "SELECT b.val FROM t a JOIN t b ON b.id = a.grp WHERE a.id = ?";
                    for i in 0..100 {
                        assert_eq!(c.scan(sql, &[clank::Value::Int(i * 193)]).expect("join probe"), 1);
                    }
                }),
                "scan" => measured(|| w::t_scan(c)),
                "group" => measured(|| w::t_group(c)),
                "range" => measured(|| w::t_ranges(c, ROWS, 500, None)),
                "commit" => measured(|| w::t_commits(c, ROWS, 200, 76, None)),
                _ => {
                    e.checkpoint();
                    drop(conn);
                    measured(|| {
                        e.reopen();
                        let mut c = e.connect();
                        w::t_lookups(c.as_mut(), ROWS, 1, 9, None);
                    });
                },
            }
        },
    }
    true
}
