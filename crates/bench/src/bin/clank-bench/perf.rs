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
pub const WORKLOADS: [&str; 28] = [
    "load",
    "update_bulk",
    "lookup",
    "join_probe",
    "scan",
    "group",
    "group_serial",
    "group_limit",
    "group_distinct",
    "distinct_text",
    "distinct_int",
    "shifted_sums",
    "range",
    "commit",
    "epoch_merge_64",
    "epoch_merge_256",
    "epoch_merge_1024",
    "reopen",
    "tpch_q1",
    "tpch_q6",
    "tpch_q3",
    "ycsb_a",
    "ycsb_b",
    "ycsb_c",
    "ycsb_e",
    "ycsb_c_refs",
    "ycsb_e_refs",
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
        "epoch_merge_64" | "epoch_merge_256" | "epoch_merge_1024" => {
            let jobs: i64 = name.strip_prefix("epoch_merge_").unwrap().parse().unwrap();
            // Simulated commits stay queued until the first outcome.
            // Interleaving multi-row batches keep the append path from
            // hiding repeated scans or copies of the accumulated writes.
            let db = e.db();
            let mut writer = db.connect();
            writer.execute("CREATE TABLE edits(k TEXT, id INTEGER, v TEXT, PRIMARY KEY(k,id))").unwrap();
            let start = db.epoch();
            let mut pending = Vec::new();
            for i in 0..jobs {
                writer.execute("BEGIN").unwrap();
                for j in [3, 0, 2, 1] {
                    writer
                        .execute_with(
                            "INSERT INTO edits VALUES ('common prefix', ?, 'payload')",
                            &[(j * jobs + i).into()],
                        )
                        .unwrap();
                }
                pending.push(writer.commit_pending().unwrap());
            }
            measured(|| {
                for handle in pending {
                    handle.outcome().unwrap();
                }
            });
            assert_eq!(db.epoch(), start + 1);
            assert_eq!(
                writer.query("SELECT sum(id) FROM edits", &[]).unwrap().rows,
                vec![vec![(2 * jobs * (4 * jobs - 1)).into()]]
            );
        },
        "group_serial" => {
            // Cross the parallel scan threshold on one worker. Splitting
            // either representation duplicates group tables and merge work.
            w::create(c, k, w::T_DDL);
            w::t_load(c, 32_768);
            measured(|| {
                for sql in [
                    "SELECT grp, count(*) FROM t GROUP BY grp",
                    "SELECT a.grp, count(*) FROM t a JOIN t b ON a.id = b.id GROUP BY a.grp",
                ] {
                    assert_eq!(c.scan(sql, &[]).expect("serial group"), 1000);
                }
            });
        },
        "distinct_text" => {
            // Fixed cardinality, many repeated nonempty byte strings. A
            // per-input clone is visible in the allocation count.
            c.exec("CREATE TABLE phrases(id INTEGER PRIMARY KEY, s TEXT)", &[]).unwrap();
            let mut rows =
                (0..ROWS).map(|id| vec![id.into(), format!("some repeated search phrase {}", id % 64).into()]);
            w::insert_all(c, "phrases", 2, 1000, usize::MAX, &mut rows);
            measured(|| {
                let result = c.rows("SELECT count(DISTINCT s) FROM phrases", &[]).unwrap();
                assert_eq!(result, vec![vec![crate::engine::V::Int(64)]]);
            });
        },
        "tpch_q1" | "tpch_q6" | "tpch_q3" => {
            w::tpch_load(c, k, ORDERS);
            match name {
                "tpch_q1" => measured(|| c.scan(w::TPCH_Q1, &[]).expect("Q1")),
                "tpch_q6" => measured(|| c.scan(w::TPCH_Q6, &[]).expect("Q6")),
                _ => measured(|| c.scan(w::TPCH_Q3, &[]).expect("Q3")),
            }
        },
        "ycsb_a" | "ycsb_b" | "ycsb_c" | "ycsb_e" | "ycsb_c_refs" | "ycsb_e_refs" => {
            let y = match name {
                "ycsb_a" => w::Ycsb::A,
                "ycsb_b" => w::Ycsb::B,
                "ycsb_c" | "ycsb_c_refs" => w::Ycsb::C,
                _ => w::Ycsb::E,
            };
            w::ycsb_load(c, k, RECORDS);
            let mut ops = w::ycsb_ops(y, RECORDS, OPS, 0);
            // Preserve the original owned-result controls. Exercise the
            // same SQL and seeds through the borrowed scan interface.
            if name.ends_with("_refs") {
                measured(|| w::ycsb_run::<true>(c, &mut ops, OPS, RECORDS, None));
            } else {
                measured(|| w::ycsb_run::<false>(c, &mut ops, OPS, RECORDS, None));
            }
        },
        "tpcc" => {
            w::tpcc_load(c, k, 1);
            measured(|| w::tpcc_terminal(c, Kind::Clank, 0, 100, None, &AtomicUsize::new(0)));
        },
        _ => {
            w::create(c, k, w::T_DDL);
            w::t_load(c, ROWS);
            match name {
                "update_bulk" => {
                    let before = c.rows("SELECT sum(val) FROM t", &[]).unwrap();
                    c.exec("BEGIN", &[]).unwrap();
                    measured(|| c.exec("UPDATE t SET val=val+1", &[]).unwrap());
                    let crate::engine::V::Int(sum) = before[0][0] else { panic!("sum") };
                    let after = vec![vec![crate::engine::V::Int(sum + ROWS)]];
                    assert_eq!(c.rows("SELECT sum(val) FROM t", &[]).unwrap(), after);
                    c.exec("COMMIT", &[]).unwrap();
                    assert_eq!(c.rows("SELECT sum(val) FROM t", &[]).unwrap(), after);
                },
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
                "distinct_int" => measured(|| {
                    // Each of 10,000 integers occurs twice. No text payload
                    // can hide a separate allocation per distinct value.
                    let sql = "SELECT count(DISTINCT id % 10000) FROM t";
                    assert_eq!(c.rows(sql, &[]).unwrap(), vec![vec![crate::engine::V::Int(10_000)]]);
                }),
                "group_distinct" => {
                    // The fixed load has 18,201 names. 16,500 see only one
                    // distinct grp, the rest exercise growth beyond one.
                    let sql =
                        "SELECT name, count(DISTINCT grp) AS n FROM t GROUP BY name ORDER BY n DESC, name LIMIT 10";
                    let expected = [51647, 56232, 99954, 10611, 12162, 14159, 14473, 1511, 15309, 18135]
                        .into_iter()
                        .enumerate()
                        .map(|(i, k)| {
                            vec![
                                crate::engine::V::Text(format!("name-{k}").into_bytes()),
                                crate::engine::V::Int(if i < 3 { 4 } else { 3 }),
                            ]
                        })
                        .collect::<Vec<_>>();
                    measured(|| assert_eq!(c.rows(sql, &[]).expect("grouped distinct"), expected));
                },
                "group_limit" => measured(|| {
                    // High cardinality, repeated text and ties at both boundaries.
                    let sql = "SELECT name, count(*) AS n FROM t GROUP BY name ORDER BY n DESC LIMIT 10 OFFSET 7";
                    assert_eq!(c.scan(sql, &[]).expect("group limit"), 10);
                }),
                "shifted_sums" => {
                    let cols = (0..90).map(|k| format!("sum(id+{k})")).collect::<Vec<_>>().join(",");
                    let sql = format!("SELECT {cols} FROM t");
                    let expected: Vec<_> =
                        (0..90).map(|k| crate::engine::V::Int(ROWS * (ROWS - 1) / 2 + k * ROWS)).collect();
                    measured(|| {
                        let result = c.rows(&sql, &[]).expect("shifted sums");
                        assert_eq!(result, vec![expected]);
                    });
                },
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
