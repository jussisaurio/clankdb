//! Replacing an unfiltered aggregate's input by an always-true residual
//! forces the ordinary scalar/vector fold over the same rows.
use clank::{vfs::SimVfs, Database, Error, Options, Value};
use clank_exec::EvalError;
use std::sync::Arc;

#[test]
fn shared_sums_match_independent_folds() {
    let db = Database::open_with(Arc::new(SimVfs::new()), Options { pool_pages: 0, ..Options::default() }).unwrap();
    let mut c = db.connect();
    c.execute("CREATE TABLE t(id INTEGER PRIMARY KEY, x INTEGER, y TEXT)").unwrap();
    let queries = [
        "sum(x)",
        "sum(x + ?)",
        "sum(? + x)",
        "sum(DISTINCT x)",
        "sum(y)",
        "sum(x), sum(x + 1), sum(9 + x)",
        "sum(x + ?), sum(x + ?), sum(x)",
        "sum(x + 1), sum(2 + x), sum(3 + x)",
        "sum(x), sum(DISTINCT x + 1)",
        "sum(x + 1), sum(id + 2)",
        "sum(x + 1), sum(y + 2)",
    ];
    let wide = (0..90).map(|k| format!("sum(x + {k})")).collect::<Vec<_>>().join(", ");
    for count in [0_i64, 1, 20000, 20001, 20002] {
        match count {
            1 => {
                c.execute("INSERT INTO t VALUES (0,NULL,NULL)").unwrap();
            },
            20000 => {
                for start in (1..20000).step_by(500) {
                    let rows = (start..(start + 500).min(20000))
                        .map(|i| format!("({i},{},'x')", i % 333 - 166))
                        .collect::<Vec<_>>()
                        .join(",");
                    c.execute(&format!("INSERT INTO t VALUES {rows}")).unwrap();
                }
            },
            20001 => {
                c.execute("INSERT INTO t VALUES (20000,9223372036854775807,NULL)").unwrap();
            },
            20002 => {
                c.execute("INSERT INTO t VALUES (20001,-9223372036854775807,NULL)").unwrap();
            },
            _ => {},
        }
        if count == 20002 {
            c.execute("INSERT INTO t VALUES (-1,9223372036854775807,NULL)").unwrap();
            let sql = "SELECT sum(x), sum(x+1) FROM t WHERE id BETWEEN ? AND ?";
            let total: i64 = (1..20000).map(|i| i % 333 - 166).sum();
            assert_eq!(
                c.query(sql, &[0.into(), 19999.into()]).unwrap().rows,
                vec![vec![Value::Int(total), Value::Int(total + 19999)]]
            );
            let single = "SELECT sum(x) FROM t WHERE id BETWEEN ? AND ?";
            let slow = format!("{single} AND (x IS NULL OR x IS NOT NULL)");
            for (lo, hi) in [(-1, 20000), (0, 0), (0, 19999), (19999, 20001), (33, 132), (123, 122)] {
                let args = [Value::Int(lo), Value::Int(hi)];
                assert_eq!(c.query(single, &args), c.query(&slow, &args), "{lo}..={hi}");
            }
            for (lo, hi) in [(-1, 19999), (0, 20000)] {
                assert_eq!(c.query(sql, &[lo.into(), hi.into()]), Err(Error::Eval(EvalError::Overflow)));
            }
        }
        for cols in queries.into_iter().chain([wide.as_str()]) {
            let sql = format!("SELECT {cols} FROM t");
            let slow = format!("{sql} WHERE x IS NULL OR x IS NOT NULL");
            for offsets in [[1_i64, -1], [i64::MAX, i64::MIN], [0, 42]] {
                let args: Vec<Value> = offsets.map(Value::Int)[..cols.matches('?').count()].to_vec();
                let got = c.query(&sql, &args);
                let want = c.query(&slow, &args);
                assert!(matches!(want, Ok(_) | Err(Error::Eval(_))), "{want:?}");
                assert_eq!(got, want, "{count} rows, {sql}, {args:?}");
                if args.is_empty() {
                    break;
                }
            }
        }
    }
}

#[test]
fn shared_sums_check_input_and_output_overflow_separately() {
    let db = Database::open_with(Arc::new(SimVfs::new()), Options::default()).unwrap();
    let mut c = db.connect();
    c.execute("CREATE TABLE t(x INTEGER)").unwrap();
    c.execute("INSERT INTO t VALUES (9223372036854775807), (1)").unwrap();
    let sql = "SELECT sum(x+?), sum(x+?) FROM t";
    assert_eq!(
        c.query(sql, &[(-1).into(), (-2).into()]).unwrap().rows,
        vec![vec![Value::Int(i64::MAX - 1), Value::Int(i64::MAX - 3)]]
    );
    assert_eq!(c.query(sql, &[0.into(), (-1).into()]), Err(Error::Eval(EvalError::Overflow)));
    c.execute("INSERT INTO t VALUES (-9223372036854775807)").unwrap();
    assert_eq!(c.query(sql, &[1.into(), 0.into()]), Err(Error::Eval(EvalError::Overflow)));
}

#[test]
fn shared_sums_parallel_partials_preserve_cancellation_and_row_errors() {
    let db = Database::open_with(Arc::new(SimVfs::new()), Options::default()).unwrap();
    let mut c = db.connect();
    c.execute("CREATE TABLE t(id INTEGER PRIMARY KEY, x INTEGER)").unwrap();
    for start in (0..65536).step_by(512) {
        let rows = (start..start + 512)
            .map(|id| {
                let v = match id {
                    0 => "9223372036854775807",
                    1 => "1",
                    65535 => "-9223372036854775807",
                    _ => "NULL",
                };
                format!("({id},{v})")
            })
            .collect::<Vec<_>>()
            .join(",");
        c.execute(&format!("INSERT INTO t VALUES {rows}")).unwrap();
    }
    for workers in [1, 4] {
        rayon::ThreadPoolBuilder::new().num_threads(workers).build().unwrap().install(|| {
            let mut c = db.connect();
            for cols in ["sum(x)", "sum(x), sum(x - 0)", "sum(x), sum(-1 + x)", "sum(x), sum(x + 1)", "sum(x + -2)"] {
                let sql = format!("SELECT {cols} FROM t");
                let reference = format!("{sql} WHERE x IS NULL OR x IS NOT NULL");
                let expected = c.query(&reference, &[]);
                assert!(matches!(expected, Ok(_) | Err(Error::Eval(EvalError::Overflow))), "{expected:?}");
                assert_eq!(c.query(&sql, &[]), expected, "{workers} workers, {cols}");
            }
            assert_eq!(c.query("SELECT sum(x) FROM t", &[]).unwrap().rows, vec![vec![Value::Int(1)]]);
        });
    }
}
