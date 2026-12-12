//! Compare bounded group ranks with the full stable sort, including ties
//! crossing both ends of a requested range.
use clank::vfs::SimVfs;
use clank::{Database, Error, MemLimits, Options, Value};
use clank_exec::EvalError;
use std::sync::Arc;

fn database(memory: MemLimits) -> Database {
    Database::open_with(Arc::new(SimVfs::new()), Options { memory, ..Options::default() }).unwrap()
}

#[test]
fn ranked_groups_match_full_sort() {
    let db = database(MemLimits::default());
    let mut c = db.connect();
    c.execute("CREATE TABLE t(id INTEGER PRIMARY KEY, g TEXT, a INTEGER)").unwrap();
    c.execute("BEGIN").unwrap();
    for i in 0..311_i64 {
        let j = (i * 43) % 97;
        let g = if j % 13 == 0 { Value::Null } else { format!("group-{j}").into() };
        c.execute_with("INSERT INTO t VALUES (?, ?, ?)", &[i.into(), g, (j % 7).into()]).unwrap();
    }
    c.execute("COMMIT").unwrap();
    for sql in [
        "SELECT g, count(*) AS c FROM t GROUP BY g ORDER BY c DESC",
        "SELECT 1, g, count(*) AS c FROM t GROUP BY 1, g ORDER BY c DESC",
        "SELECT g FROM t GROUP BY g ORDER BY count(*) DESC, g ASC NULLS LAST",
        "SELECT g, g, a FROM t GROUP BY a, g ORDER BY 3, 2 DESC NULLS FIRST",
        "SELECT a, sum(id) FROM t GROUP BY g, a ORDER BY count(*) DESC, a DESC",
        "SELECT count(DISTINCT id), g FROM t GROUP BY g ORDER BY 1",
        "SELECT g FROM t WHERE id < 0 GROUP BY g ORDER BY count(*)",
    ] {
        let full = c.query(sql, &[]).unwrap();
        let bounded = format!("{sql} LIMIT ? OFFSET ?");
        for limit in [0_i64, 1, 10, 64, i64::MAX] {
            for offset in [0_i64, 1, 17, 81, 92, i64::MAX] {
                let got = c.query(&bounded, &[limit.into(), offset.into()]).unwrap();
                let expected: Vec<_> = full.rows.iter().skip(offset as usize).take(limit as usize).cloned().collect();
                assert_eq!(got.columns, full.columns);
                assert_eq!(got.rows, expected, "{sql} LIMIT {limit} OFFSET {offset}");
            }
        }
    }
}

#[test]
fn discarded_groups_still_report_faults() {
    let db = database(MemLimits::default());
    let mut c = db.connect();
    c.execute("CREATE TABLE t(id INTEGER PRIMARY KEY, g INTEGER, x INTEGER)").unwrap();
    c.execute("INSERT INTO t VALUES (1, 1, 1), (2, 2, 9223372036854775807), (3, 2, 1)").unwrap();
    for limit in [0, 1] {
        for (columns, fault) in [("g, sum(x)", EvalError::Overflow), ("g, 1 / (g - 2)", EvalError::DivByZero)] {
            let sql = format!("SELECT {columns} FROM t GROUP BY g ORDER BY g LIMIT {limit}");
            assert_eq!(c.query(&sql, &[]), Err(Error::Eval(fault)), "{sql}");
        }
    }
}

#[test]
fn rank_selection_charges_groups_but_only_projects_winners() {
    // One handle per group fits. A second full handle array for the
    // projection or stable sort would exceed the enclosing limit.
    // Include spare handles in the retained key vector. At 513 groups
    // the live rows fit in 16 KiB, but the 1024-slot array does not.
    for (count, bytes, fits) in [(1024_i64, 4096, false), (513, 16384, false), (1024, 32768, true)] {
        let db = database(MemLimits { database: bytes, ..MemLimits::default() });
        let mut c = db.connect();
        c.execute("CREATE TABLE t(id INTEGER PRIMARY KEY)").unwrap();
        c.execute("BEGIN").unwrap();
        for i in 0..count {
            c.execute_with("INSERT INTO t VALUES (?)", &[i.into()]).unwrap();
        }
        c.execute("COMMIT").unwrap();
        let result = c.query("SELECT id FROM t GROUP BY id ORDER BY count(*) DESC LIMIT 3 OFFSET 500", &[]);
        if fits {
            assert_eq!(result.unwrap().rows, (500..503_i64).map(|i| vec![Value::Int(i)]).collect::<Vec<_>>());
        } else {
            assert_eq!(result, Err(Error::OutOfMemory));
        }
        assert_eq!(db.memory_used(), 0);
    }
}

#[test]
fn optional_key_scratch_can_fall_back_to_full_sort() {
    let db = database(MemLimits { database: 4096, ..MemLimits::default() });
    let mut c = db.connect();
    c.execute("CREATE TABLE t(id INTEGER PRIMARY KEY)").unwrap();
    c.execute("INSERT INTO t VALUES (1), (2)").unwrap();
    let keys = vec!["1 DESC"; 1024].join(",");
    let query = format!("SELECT id FROM t GROUP BY id ORDER BY {keys}");
    let full = c.query(&query, &[]).unwrap();
    assert_eq!(c.query(&format!("{query} LIMIT 1"), &[]).unwrap().rows, full.rows[..1]);
    assert_eq!(db.memory_used(), 0);
}
