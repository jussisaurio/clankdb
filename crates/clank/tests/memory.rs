//! Memory limits: a statement over its budget fails with `OutOfMemory`,
//! returns every byte it charged, changes nothing, and leaves the database
//! usable.
use clank::vfs::{SimVfs, Vfs};
use clank::{Connection, Database, Error, MemLimits, Options, Value};
use std::sync::Arc;

const ROWS: i64 = 5000;
/// Room for a few hundred result rows, not for 5000.
const LIMIT: usize = 64 << 10;
/// A database limit no statement reaches. Without one the database budget
/// is not counted, and `memory_used` would be 0 whatever the statements do.
const HIGH: usize = 1 << 40;

fn db(memory: MemLimits) -> Database {
    Database::open_with(Arc::new(SimVfs::new()) as Arc<dyn Vfs>, Options { memory, ..Options::default() }).unwrap()
}

fn fill(c: &mut Connection) {
    c.execute("CREATE TABLE t (id INTEGER PRIMARY KEY, g INTEGER NOT NULL, v TEXT)").unwrap();
    c.execute("BEGIN").unwrap();
    for i in 0..ROWS {
        c.execute_with("INSERT INTO t VALUES (?, ?, ?)", &[i.into(), (i % 7).into(), format!("v{i}").into()]).unwrap();
    }
    c.execute("COMMIT").unwrap();
}

fn int(c: &mut Connection, sql: &str) -> i64 {
    match c.query(sql, &[]).unwrap().rows[0][0] {
        Value::Int(i) => i,
        ref other => panic!("expected integer, got {other:?}"),
    }
}

/// Statements over the limit fail; small ones, writes and reads after them
/// work, and the budget is back to zero after each statement.
fn over_and_after(db: &Database) {
    let mut c = db.connect();
    let big = [
        "SELECT * FROM t",
        "SELECT v FROM t ORDER BY v DESC",
        "SELECT DISTINCT g, v FROM t",
        "SELECT a.id, b.id FROM t a JOIN t b ON a.id = b.id",
        "SELECT a.id FROM t a JOIN t b ON a.g = b.g WHERE a.id < 10",
    ];
    for sql in big {
        assert_eq!(c.query(sql, &[]).unwrap_err(), Error::OutOfMemory, "{sql}");
        assert_eq!(db.memory_used(), 0, "{sql}");
    }
    // Small statements still run, in autocommit and in a transaction.
    assert_eq!(c.query("SELECT v FROM t WHERE id = 42", &[]).unwrap().rows, vec![vec![Value::from("v42")]]);
    assert_eq!(int(&mut c, "SELECT count(*) FROM t"), ROWS);
    assert_eq!(c.query("SELECT id FROM t ORDER BY id LIMIT 3", &[]).unwrap().rows.len(), 3);
    assert_eq!(c.query("SELECT DISTINCT g FROM t WHERE id < 100", &[]).unwrap().rows.len(), 7);
    let groups = "SELECT g, count(*) FROM t GROUP BY g HAVING count(*) > 0 ORDER BY g";
    assert_eq!(c.query(groups, &[]).unwrap().rows.len(), 7);
    c.execute("BEGIN").unwrap();
    assert_eq!(c.query("SELECT * FROM t", &[]).unwrap_err(), Error::OutOfMemory);
    c.execute("INSERT INTO t VALUES (-1, 0, 'new')").unwrap();
    c.execute("UPDATE t SET v = 'upd' WHERE id = 0").unwrap();
    c.execute("COMMIT").unwrap();
    assert_eq!(int(&mut c, "SELECT count(*) FROM t WHERE v IN ('new', 'upd')"), 2);
    assert_eq!(int(&mut c, "SELECT count(*) FROM t"), ROWS + 1);
    assert_eq!(db.memory_used(), 0);
}

#[test]
fn query_limit() {
    let db = db(MemLimits { query: LIMIT, database: HIGH, ..MemLimits::default() });
    fill(&mut db.connect());
    over_and_after(&db);
}

#[test]
fn transaction_limit() {
    let db = db(MemLimits { transaction: LIMIT, database: HIGH, ..MemLimits::default() });
    fill(&mut db.connect());
    over_and_after(&db);
}

#[test]
fn database_limit() {
    let db = db(MemLimits { database: LIMIT, ..MemLimits::default() });
    fill(&mut db.connect());
    over_and_after(&db);
}

/// A write statement whose scan is refused changes nothing (checked after
/// reopening without the limit, which every scan here exceeds).
#[test]
fn failed_write_changes_nothing() {
    let vfs = SimVfs::new();
    let open = |memory| {
        Database::open_with(Arc::new(vfs.clone()) as Arc<dyn Vfs>, Options { memory, ..Options::default() }).unwrap()
    };
    {
        let db = open(MemLimits { query: 16, database: HIGH, ..MemLimits::default() });
        fill(&mut db.connect());
        let mut c = db.connect();
        assert_eq!(c.execute("UPDATE t SET v = 'x'").unwrap_err(), Error::OutOfMemory);
        assert_eq!(c.execute("DELETE FROM t WHERE g = 1").unwrap_err(), Error::OutOfMemory);
        assert_eq!(c.query("SELECT v FROM t WHERE id = 1", &[]).unwrap_err(), Error::OutOfMemory);
        assert_eq!(db.memory_used(), 0);
    }
    let db = open(MemLimits::default());
    let mut c = db.connect();
    assert_eq!(int(&mut c, "SELECT count(*) FROM t WHERE v = 'x'"), 0);
    assert_eq!(int(&mut c, "SELECT count(*) FROM t"), ROWS);
}

/// Without limits (the default), nothing is refused and nothing stays
/// charged.
#[test]
fn unlimited_by_default() {
    let db = db(MemLimits::default());
    fill(&mut db.connect());
    let mut c = db.connect();
    assert_eq!(c.query("SELECT * FROM t", &[]).unwrap().rows.len(), ROWS as usize);
    assert_eq!(db.memory_used(), 0);
}

#[test]
fn stream_over_budget_and_stop_on_callback_error() {
    let db = db(MemLimits { query: LIMIT, database: HIGH, ..MemLimits::default() });
    let mut c = db.connect();
    fill(&mut c);
    let sql = "SELECT id, v FROM t WHERE id >= ? ORDER BY id LIMIT 4500 OFFSET 127";
    assert_eq!(c.query(sql, &[10.into()]).unwrap_err(), Error::OutOfMemory);
    let mut seen = 0i64;
    c.query_each(sql, &[10.into()], |row| {
        let id = seen + 137;
        assert_eq!(row, &[Value::Int(id), format!("v{id}").into()]);
        seen += 1;
        Ok(())
    })
    .unwrap();
    assert_eq!(seen, 4500);
    assert_eq!(db.memory_used(), 0);
    let mut calls = 0;
    let err = c
        .query_each("SELECT * FROM t", &[], |_| {
            calls += 1;
            Err(Error::Txn("stop".into()))
        })
        .unwrap_err();
    assert_eq!(err, Error::Txn("stop".into()));
    assert_eq!(calls, 1);
    assert_eq!(db.memory_used(), 0);
    for sql in
        ["SELECT v FROM t ORDER BY v", "SELECT DISTINCT g FROM t", "DELETE FROM t", "SELECT * FROM t; DELETE FROM t"]
    {
        assert!(matches!(c.query_each(sql, &[], |_| panic!("unexpected callback")), Err(Error::Unsupported(_))));
    }
    assert_eq!(int(&mut c, "SELECT count(*) FROM t"), ROWS);
}

/// Only the scan is bounded here. Opening the checkpoint still builds a
/// full image, so this is deliberately not a bound on process memory.
#[test]
fn disk_scan_streams_ten_times_the_statement_budget_after_recovery() {
    let dir = tempfile::tempdir().unwrap();
    let n = 1i64 << 15;
    {
        let db = Database::open(dir.path()).unwrap();
        let mut c = db.connect();
        c.execute("CREATE TABLE t (tenant TEXT, id INTEGER, PRIMARY KEY (tenant,id))").unwrap();
        c.execute("BEGIN").unwrap();
        c.execute("INSERT INTO t VALUES ('west', 0)").unwrap();
        for bit in 0..15 {
            c.execute_with("INSERT INTO t SELECT tenant, id + ? FROM t", &[(1i64 << bit).into()]).unwrap();
        }
        c.execute("COMMIT").unwrap();
        db.checkpoint().unwrap();
        c.execute_with("INSERT INTO t VALUES ('west', ?)", &[n.into()]).unwrap();
    }
    let opts = Options {
        memory: MemLimits { query: LIMIT, database: HIGH, ..MemLimits::default() },
        pool_pages: 1,
        ..Options::default()
    };
    let vfs = Arc::new(clank::vfs::StdVfs::new(dir.path()).unwrap());
    let db = Database::open_with(vfs, opts).unwrap();
    let mut c = db.connect();
    let sql = "SELECT id FROM t WHERE tenant='west'";
    assert_eq!(c.query(sql, &[]).unwrap_err(), Error::OutOfMemory);
    let mut seen = 0i64;
    c.query_each(sql, &[], |row| {
        assert_eq!(row, &[Value::Int(seen)]);
        seen += 1;
        Ok(())
    })
    .unwrap();
    assert_eq!(seen, n + 1);
    assert!(seen as usize * size_of::<Vec<Value>>() > 10 * LIMIT);
    assert_eq!(int(&mut c, "SELECT sum(id) FROM t"), n * (n + 1) / 2);
    // Both sides use a composite byte key. Probe a checkpoint row and
    // the replayed row with one cache page and a fresh snapshot per run.
    let join = "SELECT b.id FROM t a JOIN t b ON a.id = b.id AND a.tenant = b.tenant
                WHERE a.tenant = 'west' AND a.id = ?";
    for k in [n / 2, n] {
        assert_eq!(c.query(join, &[k.into()]).unwrap().rows, vec![vec![Value::Int(k)]]);
    }
    assert_eq!(db.memory_used(), 0);
}

#[test]
fn singleton_join_probes_a_large_right_table_within_budget() {
    let db = db(MemLimits { query: LIMIT, database: HIGH, ..MemLimits::default() });
    let mut c = db.connect();
    fill(&mut c);
    // Materializing the right side exceeds this query budget. The single
    // left row selects one of its keys, including on repeated executions.
    assert_eq!(c.query("SELECT * FROM t", &[]).unwrap_err(), Error::OutOfMemory);
    let sql = "SELECT b.v FROM t a JOIN t b ON b.id = a.g WHERE a.id = ?";
    for k in [42, 19, 4999] {
        assert_eq!(c.query(sql, &[Value::Int(k)]).unwrap().rows, vec![vec![Value::from(format!("v{}", k % 7))]]);
        assert_eq!(db.memory_used(), 0);
    }
}

#[test]
fn split_join_fits_with_only_one_right_lookup_live() {
    for pool_pages in [0, Options::default().pool_pages] {
        let opts = Options {
            pool_pages,
            memory: MemLimits { query: LIMIT, database: HIGH, ..MemLimits::default() },
            ..Options::default()
        };
        let db = Database::open_with(Arc::new(SimVfs::new()), opts).unwrap();
        let mut c = db.connect();
        fill(&mut c);
        c.execute("CREATE INDEX iv ON t(v)").unwrap();
        for key in ["b.id=a.g", "b.v=a.v"] {
            let sql = format!("SELECT a.id,b.id FROM t a LEFT JOIN t b ON {key} WHERE a.id<?");
            // The pushed right filter alone keeps six sevenths of t, too
            // many to materialize. A rejected match pads only a LEFT JOIN.
            let outer = format!("SELECT a.id,b.id FROM t a LEFT JOIN t b ON {key} AND b.g<>? WHERE a.id<?");
            let inner = format!("SELECT a.id,b.id FROM t a JOIN t b ON {key} WHERE b.g<>? AND a.id<?");
            for n in [1, 2, 64, 13] {
                let want: Vec<_> = (0..n)
                    .map(|i| vec![Value::Int(i), Value::Int(if key == "b.id=a.g" { i % 7 } else { i })])
                    .collect();
                assert_eq!(c.query(&sql, &[Value::Int(n)]).unwrap().rows, want);
                assert_eq!(db.memory_used(), 0);
                for reject in [0, 1] {
                    let params = [Value::Int(reject), Value::Int(n)];
                    let mut padded = want.clone();
                    for row in &mut padded {
                        if matches!(row[1], Value::Int(id) if id % 7 == reject) {
                            row[1] = Value::Null;
                        }
                    }
                    assert_eq!(c.query(&outer, &params).unwrap().rows, padded);
                    padded.retain(|row| row[1] != Value::Null);
                    assert_eq!(c.query(&inner, &params).unwrap().rows, padded);
                    assert_eq!(db.memory_used(), 0);
                }
            }
        }
    }
}

#[test]
fn nullable_join_keys_never_force_a_large_build() {
    let db = db(MemLimits { query: LIMIT, database: HIGH, ..MemLimits::default() });
    let mut c = db.connect();
    fill(&mut c);
    c.execute("CREATE INDEX iv ON t(v)").unwrap();
    c.execute("CREATE TABLE l(id INTEGER PRIMARY KEY, k INTEGER, v TEXT)").unwrap();
    let vals: Vec<_> = (0..240).map(|id| format!("({id},NULL,NULL)")).collect();
    c.execute(&format!("INSERT INTO l VALUES {}", vals.join(","))).unwrap();
    for on in ["l.k=t.id", "l.v=t.v", "l.k=t.g", "l.k=t.g AND t.id>10"] {
        let q = format!("SELECT l.id,t.id FROM l LEFT JOIN t ON {on} WHERE l.id<?");
        for n in [1, 240] {
            let want: Vec<_> = (0..n).map(|i| vec![Value::Int(i), Value::Null]).collect();
            assert_eq!(c.query(&q, &[Value::Int(n)]).unwrap().rows, want);
        }
    }
    c.execute("UPDATE l SET k=42, v='v42' WHERE id=0 OR id=239").unwrap();
    for on in ["l.k=t.id", "l.v=t.v"] {
        let q = format!("SELECT l.id,t.id FROM l JOIN t ON {on}");
        let want: Vec<_> = [0, 239].into_iter().map(|i| vec![Value::Int(i), Value::Int(42)]).collect();
        assert_eq!(c.query(&q, &[]).unwrap().rows, want);
        assert_eq!(db.memory_used(), 0);
    }
}

/// A second, redundant key forces a sort. Both plans must observe
/// evaluation faults anywhere in the ordered input, even with LIMIT 0.
/// Reuse each plan with different parameter types and error positions.
#[test]
fn ordered_limit_observes_suffix_faults() {
    for memory in [MemLimits::default(), MemLimits { query: LIMIT, ..MemLimits::default() }] {
        let db = db(memory);
        let mut c = db.connect();
        fill(&mut c);
        for (columns, filter) in [("id, 1 / (id - ?)", ""), ("v", "WHERE 1 / (id - ?) <= 0"), ("v", "WHERE id < ?")] {
            let sql = format!("SELECT {columns} FROM t {filter} ORDER BY id LIMIT ? OFFSET ?");
            let sorted = sql.replace("ORDER BY id", "ORDER BY id, g");
            for arg in [Value::Int(ROWS - 1), Value::Int(0), Value::Null, Value::Text(vec![42]), Value::Int(ROWS)] {
                for (limit, offset) in [(0, 0), (1, 0), (3, 1031), (2, ROWS - 1)] {
                    let params = [arg.clone(), Value::Int(limit), Value::Int(offset)];
                    let result = c.query(&sql, &params).map(|r| r.rows);
                    let mut seen = Vec::new();
                    let stream = c.query_each(&sql, &params, |row| {
                        seen.push(row.to_vec());
                        Ok(())
                    });
                    assert!(seen.len() <= limit as usize);
                    assert_eq!(stream.map(|()| seen), result, "{sql} {params:?}");
                    let mut refs = Vec::new();
                    let stream = c.query_each_ref(&sql, &params, |row| {
                        refs.push(row.iter().map(clank_exec::ref_value).collect::<Vec<_>>());
                        Ok(())
                    });
                    assert!(refs.len() <= limit as usize);
                    assert_eq!(stream.map(|()| refs), result, "{sql} {params:?}");
                    if memory.query == usize::MAX {
                        let reference = c.query(&sorted, &params).map(|r| r.rows);
                        assert_eq!(result, reference, "{sql} {params:?}");
                    }
                    if matches!(arg, Value::Int(i) if i == ROWS - 1) && sql.contains("1 /") {
                        assert_eq!(result, Err(Error::Eval(clank_exec::EvalError::DivByZero)));
                    }
                    if arg == Value::Int(ROWS) {
                        assert_eq!(result.unwrap().len(), limit.min(ROWS - offset) as usize);
                    }
                }
            }
        }
        assert_eq!(db.memory_used(), 0);
    }
}

#[test]
fn local_tenant_completes_composite_join_probes() {
    let db = db(MemLimits { query: LIMIT, database: HIGH, ..MemLimits::default() });
    let mut c = db.connect();
    c.execute("CREATE TABLE l(id INTEGER PRIMARY KEY)").unwrap();
    c.execute("INSERT INTO l VALUES (1),(2),(3),(4)").unwrap();
    c.execute("CREATE TABLE r(tenant TEXT,id INTEGER,alt INTEGER,PRIMARY KEY(tenant,id))").unwrap();
    c.execute("BEGIN").unwrap();
    for tenant in ["a", "ab"] {
        for start in (0..3000).step_by(100) {
            let rows: Vec<_> = (start..start + 100).map(|i| format!("('{tenant}',{i},{})", i + 1)).collect();
            c.execute(&format!("INSERT INTO r VALUES {}", rows.join(","))).unwrap();
        }
    }
    c.execute("COMMIT").unwrap();
    c.execute("CREATE INDEX by_alt ON r(tenant,alt)").unwrap();
    // Materializing even one tenant exceeds the budget. Only the local
    // ON clause fixes the leading column of either access path.
    assert_eq!(c.query("SELECT * FROM r WHERE tenant='a' AND id<>1", &[]).unwrap_err(), Error::OutOfMemory);
    for (key, offset) in [("id", 0), ("alt", 1)] {
        let sql = format!(
            "SELECT l.id,r.tenant,r.id FROM l LEFT JOIN r ON r.{key}=l.id AND r.tenant=? AND r.id<>? WHERE l.id<=?"
        );
        for (tenant, n, reject) in [("a", 1, 1), ("ab", 4, 2), ("a", 4, 0), ("ab", 1, 0)] {
            let params = [Value::from(tenant), Value::Int(reject), Value::Int(n)];
            let want: Vec<_> = (1..=n)
                .map(|i| {
                    let id = i - offset;
                    if id == reject {
                        vec![Value::Int(i), Value::Null, Value::Null]
                    } else {
                        vec![Value::Int(i), Value::from(tenant), Value::Int(id)]
                    }
                })
                .collect();
            assert_eq!(c.query(&sql, &params).unwrap().rows, want, "{key} {params:?}");
            assert_eq!(db.memory_used(), 0);
        }
    }
}

#[test]
fn filtered_build_must_fit_budget() {
    let db = db(MemLimits { query: LIMIT, database: HIGH, ..MemLimits::default() });
    let mut c = db.connect();
    fill(&mut c);
    // Outer row handles fit the budget, but materializing the inner range does not.
    // Probes of the disjoint primary keys can finish without a hash build.
    let sql = "SELECT a.id FROM t a JOIN t b ON b.id=a.id WHERE a.id>=4000 AND a.id<4160 AND b.id<1100";
    assert!(c.query(sql, &[]).unwrap().rows.is_empty());
    assert_eq!(db.memory_used(), 0);
}

#[test]
fn narrow_build_must_fit_alongside_hash_and_left_rows() {
    for (kib, bound) in [(24, 320), (80, 1500)] {
        let db = db(MemLimits { query: kib << 10, database: HIGH, ..MemLimits::default() });
        let mut c = db.connect();
        c.execute("CREATE TABLE t(id INTEGER PRIMARY KEY); BEGIN").unwrap();
        for start in (0..ROWS).step_by(100) {
            let v: Vec<_> = (start..start + 100).map(|id| format!("({id})")).collect();
            c.execute(&format!("INSERT INTO t VALUES {}", v.join(","))).unwrap();
        }
        c.execute("COMMIT").unwrap();
        // On narrow rows the hash arrays and retained left rows can
        // change the decision even when all right row cells fit.
        let sql = "SELECT a.id FROM t a JOIN t b ON b.id=a.id WHERE a.id>=4000 AND a.id<4160 AND b.id<?";
        assert!(c.query(sql, &[Value::Int(bound)]).unwrap().rows.is_empty());
        assert_eq!(db.memory_used(), 0);
    }
}

#[test]
fn retry_narrow_probes_when_the_initial_build_runs_out_of_memory() {
    let db = db(MemLimits { query: LIMIT, database: HIGH, ..MemLimits::default() });
    let mut c = db.connect();
    c.execute("CREATE TABLE l(id INTEGER PRIMARY KEY); CREATE TABLE r(id INTEGER PRIMARY KEY)").unwrap();
    let left: Vec<_> = (0..384).map(|id| format!("({id})")).collect();
    c.execute(&format!("INSERT INTO l VALUES {}", left.join(","))).unwrap();
    let sql = "SELECT l.id,r.id FROM l LEFT JOIN r ON l.id=r.id AND r.id<>13";
    let want: Vec<_> =
        (0..384).map(|id| vec![Value::Int(id), if id == 13 { Value::Null } else { Value::Int(id) }]).collect();
    // The estimated hash state can fit while the output grows past
    // the remaining budget. A discarded attempt must expose no rows.
    for start in (0..800).step_by(100) {
        let rows: Vec<_> = (start..start + 100).map(|id| format!("({id})")).collect();
        c.execute(&format!("INSERT INTO r VALUES {}", rows.join(","))).unwrap();
        if start >= 400 {
            assert_eq!(c.query(sql, &[]).unwrap().rows, want);
            let fault = "SELECT l.id FROM l JOIN r ON l.id=r.id AND 1/(r.id-383)<=0";
            assert_eq!(c.query(fault, &[]).unwrap_err(), Error::Eval(clank_exec::EvalError::DivByZero));
            assert_eq!(db.memory_used(), 0);
        }
    }
    // The failed build observed id=799 even though no probe needs it.
    for id in [20, 799] {
        c.execute("BEGIN").unwrap();
        assert_eq!(c.query(sql, &[]).unwrap().rows, want);
        db.connect().execute(&format!("DELETE FROM r WHERE id={id}")).unwrap();
        c.execute("INSERT INTO l VALUES (10000)").unwrap();
        assert_eq!(c.execute("COMMIT").unwrap_err(), Error::Conflict);
        db.connect().execute(&format!("INSERT INTO r VALUES ({id})")).unwrap();
    }
}

#[test]
fn retry_does_not_repeat_a_hot_secondary_lookup() {
    use std::sync::atomic::{AtomicUsize, Ordering};
    #[derive(Debug, Default)]
    struct Offers(AtomicUsize);
    impl clank::ScanPolicy for Offers {
        fn use_index(&self, _: u32, _: u32, _: &[usize]) -> bool {
            self.0.fetch_add(1, Ordering::SeqCst);
            true
        }
    }
    let offers = Arc::new(Offers::default());
    let opts = Options {
        memory: MemLimits { query: LIMIT, database: HIGH, ..MemLimits::default() },
        scan_policy: Some(offers.clone()),
        ..Options::default()
    };
    let db = Database::open_with(Arc::new(SimVfs::new()), opts).unwrap();
    let mut c = db.connect();
    c.execute("CREATE TABLE l(id INTEGER PRIMARY KEY,g INTEGER); CREATE TABLE r(id INTEGER PRIMARY KEY,g INTEGER)")
        .unwrap();
    let left: Vec<_> = (0..384).map(|id| format!("({id},0)")).collect();
    c.execute(&format!("INSERT INTO l VALUES {}", left.join(","))).unwrap();
    for start in (0..450).step_by(50) {
        let rows: Vec<_> = (start..start + 50).map(|id| format!("({id},{})", id / 2)).collect();
        c.execute(&format!("INSERT INTO r VALUES {}", rows.join(","))).unwrap();
    }
    c.execute("CREATE INDEX by_g ON r(g); BEGIN").unwrap();
    let sql = "SELECT l.id,r.id FROM l JOIN r ON l.g=r.g";
    let result = c.query(sql, &[]);
    let count = offers.0.load(Ordering::SeqCst);
    assert_eq!(result.unwrap_err(), Error::OutOfMemory);
    // Enumeration and one multi-hit probe, with no probe for the next left row.
    assert_eq!(count, 2);
    c.execute("ROLLBACK").unwrap();
    // A non-unique secondary index can still return a single candidate
    // for every binding. Repeating that lookup is safe for the retry.
    c.execute("UPDATE r SET g=id").unwrap();
    for start in (450..580).step_by(65) {
        let rows: Vec<_> = (start..start + 65).map(|id| format!("({id},{id})")).collect();
        c.execute(&format!("INSERT INTO r VALUES {}", rows.join(","))).unwrap();
    }
    offers.0.store(0, Ordering::SeqCst);
    let want: Vec<_> = (0..384).map(|id| vec![Value::Int(id), Value::Int(0)]).collect();
    assert_eq!(c.query(sql, &[]).unwrap().rows, want);
    assert_eq!(offers.0.load(Ordering::SeqCst), 385);
    assert_eq!(db.memory_used(), 0);
}

#[test]
fn borrowed_stream_releases_pins_and_preserves_every_value() {
    use clank::ValueRef as V;
    for pool_pages in [0, 1, 128] {
        let opts = Options {
            pool_pages,
            memory: MemLimits { query: LIMIT, database: HIGH, ..MemLimits::default() },
            ..Options::default()
        };
        let db = Database::open_with(Arc::new(SimVfs::new()), opts).unwrap();
        let mut c = db.connect();
        fill(&mut c);
        c.execute("CREATE INDEX ig ON t(g); UPDATE t SET v=NULL WHERE id=381").unwrap();
        let mut n = 0;
        c.query_each_ref("SELECT id,v,v FROM t WHERE id >= 10 ORDER BY id LIMIT 4500 OFFSET 127", &[], |row| {
            let id = n + 137;
            match row {
                [V::Int(k), V::Bytes(x), V::Bytes(y)] => {
                    assert_eq!(*k, id);
                    assert_eq!(*x, format!("v{id}").as_bytes());
                    assert!(std::ptr::eq(*x, *y));
                },
                [V::Int(381), V::Null, V::Null] => assert_eq!(id, 381),
                _ => panic!("invalid projection"),
            }
            n += 1;
            Ok(())
        })
        .unwrap();
        assert_eq!(n, 4500);
        assert_eq!(db.memory_used(), 0);
        let mut calls = 0;
        let err = c
            .query_each_ref("SELECT v FROM t", &[], |_| {
                calls += 1;
                Err(Error::Txn("stop".into()))
            })
            .unwrap_err();
        assert_eq!(err, Error::Txn("stop".into()));
        assert_eq!(calls, 1);
        assert_eq!(db.memory_used(), 0);
        for sql in [
            "SELECT v, v || v, id+1 FROM t WHERE g=3 LIMIT 19 OFFSET 10",
            "SELECT v, id, v FROM t WHERE id>1234 AND g<>2 ORDER BY id LIMIT 20 OFFSET 519",
        ] {
            let expected = c.query(sql, &[]).unwrap().rows;
            let mut rows = Vec::new();
            c.query_each_ref(sql, &[], |row| {
                rows.push(row.iter().map(clank_exec::ref_value).collect::<Vec<_>>());
                Ok(())
            })
            .unwrap();
            assert_eq!(rows, expected);
        }
        assert_eq!(db.memory_used(), 0);
    }
}

#[test]
fn borrowed_scan_holds_snapshot_beyond_the_pinned_page() {
    use clank::ValueRef as V;
    for pool_pages in [0, 1] {
        let db = Database::open_with(Arc::new(SimVfs::new()), Options { pool_pages, ..Options::default() }).unwrap();
        let mut c = db.connect();
        fill(&mut c);
        c.execute("CREATE UNIQUE INDEX iv ON t(v)").unwrap();
        let mut n = 0;
        c.query_each_ref("SELECT id,v FROM t ORDER BY id", &[], |row| {
            let [V::Int(id), V::Bytes(text)] = row else { panic!("expected a borrowed text column") };
            if n == 0 {
                db.connect().execute("UPDATE t SET v='new' WHERE id=4999")?;
            }
            assert_eq!(*id, n);
            assert_eq!(*text, format!("v{n}").as_bytes());
            n += 1;
            Ok(())
        })
        .unwrap();
        assert_eq!(n, ROWS);
        let mut ids = Vec::new();
        c.query_each_ref("SELECT id,v FROM t WHERE v='new'", &[], |row| {
            let [V::Int(id), V::Bytes(b"new")] = row else { panic!("expected the new value") };
            ids.push(*id);
            Ok(())
        })
        .unwrap();
        assert_eq!(ids, [ROWS - 1]);
        // A callback can cancel before a later row of the same leaf faults.
        let error =
            c.query_each_ref("SELECT 1/(id-1) FROM t", &[], |_| Err(Error::Txn("cancelled".into()))).unwrap_err();
        assert_eq!(error, Error::Txn("cancelled".into()));
    }
}

/// Callback failure and a later projection failure in one leaf. The owned
/// API evaluates the leaf first. The borrowed API acknowledges each row
/// before evaluating another, including a fallible ordered suffix.
#[test]
fn streaming_acknowledgment_precedes_only_later_windows() {
    let db = db(MemLimits { query: LIMIT, database: HIGH, ..Default::default() });
    let mut c = db.connect();
    c.execute("CREATE TABLE t(id INTEGER PRIMARY KEY); INSERT INTO t VALUES (0),(1),(2),(3),(4)").unwrap();
    let sql = "SELECT id, 1/(id-?) FROM t WHERE id<>1 ORDER BY id LIMIT ? OFFSET 1";
    let cancel = Error::Txn("cancelled".into());
    let fault = Error::Eval(clank_exec::EvalError::DivByZero);
    let params = [Value::Int(3), Value::Int(1)];
    assert_eq!(c.query_each(sql, &params, |_| Err(cancel.clone())), Err(fault.clone()));
    let mut seen = Vec::new();
    let cancelled = c.query_each_ref(sql, &params, |row| {
        seen.push(clank_exec::ref_value(&row[0]));
        Err(cancel.clone())
    });
    assert_eq!(cancelled, Err(cancel));
    assert_eq!(seen, [Value::Int(2)]);

    for (divisor, limit, calls, error) in [
        (0, 1, 0, true),  // OFFSET still evaluates the skipped row.
        (1, 1, 1, false), // Filtered rows are not projected.
        (2, 1, 0, true),  // Failed projection gets no callback.
        (3, 1, 1, true),  // The same fault after a successful callback.
        (3, 0, 0, true),  // No output does not imply no evaluation.
    ] {
        seen.clear();
        let result = c.query_each_ref(sql, &[Value::Int(divisor), Value::Int(limit)], |row| {
            seen.push(clank_exec::ref_value(&row[0]));
            Ok(())
        });
        assert_eq!(result, if error { Err(fault.clone()) } else { Ok(()) });
        assert_eq!(seen, vec![Value::Int(2); calls]);
        assert_eq!(db.memory_used(), 0);
    }
    // Without ORDER BY the evaluation limit also ends after the visible row.
    let mut calls = 0;
    c.query_each_ref(&sql.replace(" ORDER BY id", ""), &params, |_| {
        calls += 1;
        Ok(())
    })
    .unwrap();
    assert_eq!(calls, 1);
}

#[test]
fn borrowed_projection_reserves_only_after_a_match() {
    // Refuse the output buffer, while leaving room for a one-page scan.
    // The width is computed from the actual cell representation.
    let db = db(MemLimits { query: LIMIT, database: HIGH, ..Default::default() });
    let mut c = db.connect();
    c.execute("CREATE TABLE t(id INTEGER PRIMARY KEY, v TEXT); INSERT INTO t VALUES (1,'x')").unwrap();
    let width = LIMIT / size_of::<clank::ValueRef<'_>>() + 1;
    let sql = format!("SELECT {} FROM t WHERE v=?", vec!["v"; width].join(","));
    for key in ["no", "x", "no"] {
        let result = c.query_each_ref(&sql, &[key.into()], |_| panic!("unexpected callback"));
        assert_eq!(result, if key == "x" { Err(Error::OutOfMemory) } else { Ok(()) });
        assert_eq!(db.memory_used(), 0);
    }
    assert_eq!(int(&mut c, "SELECT id FROM t"), 1);
}

/// The left input alone exceeds the query budget. The unindexed right
/// key has duplicate matches, an unmatched NULL, and a NULL payload.
/// Compare each windowed fold against the unlimited materialized query.
#[test]
fn aggregate_join_streams_left_windows() {
    use clank_exec::EvalError;
    let vfs = Arc::new(SimVfs::new());
    let queries = [
        "SELECT count(*), count(r.x), sum(r.x), sum(DISTINCT r.x) FROM l JOIN r ON l.g=r.g",
        "SELECT l.g, count(*), sum(l.id), count(DISTINCT r.x) FROM l JOIN r ON l.g=r.g
         AND l.id>r.id GROUP BY l.g ORDER BY l.g",
        "SELECT l.g, count(*), count(r.id), sum(r.x), count(DISTINCT r.id)
         FROM l LEFT JOIN r ON l.g=r.g GROUP BY l.g ORDER BY l.g",
        // Padded rows pass this filter. A hit rejected by WHERE must not be padded.
        "SELECT l.g, count(*), sum(l.id), sum(DISTINCT r.x) FROM l LEFT JOIN r ON l.g=r.g
         WHERE r.id IS NULL OR r.x>0 GROUP BY l.g ORDER BY l.g",
        "SELECT count(*), sum(l.id) FROM l JOIN r ON l.g=r.g AND r.x>100",
    ];
    // Both arguments eventually fail. The running second SUM already
    // exceeds i64, but its final narrowing must wait until all rows pass.
    let faults = [(4700, EvalError::DivByZero), (4900, EvalError::Overflow)];
    let fault = "SELECT sum(1/(l.id-?)), sum(l.id+9223372036854771007) FROM l JOIN r ON l.g=r.g";
    let expected = {
        let db = Database::open_with(vfs.clone(), Options::default()).unwrap();
        let mut c = db.connect();
        c.execute(
            "CREATE TABLE l(id INTEGER PRIMARY KEY, g INTEGER);
                   CREATE TABLE r(id INTEGER PRIMARY KEY, g INTEGER, x INTEGER);
                   INSERT INTO r VALUES (1,0,10),(2,0,10),(3,1,NULL),(4,2,-4),(5,NULL,77)",
        )
        .unwrap();
        for start in (0..ROWS).step_by(100) {
            let rows: Vec<_> = (start..start + 100)
                .map(|id| if id % 5 == 4 { format!("({id},NULL)") } else { format!("({id},{})", id % 5) })
                .collect();
            c.execute(&format!("INSERT INTO l VALUES {}", rows.join(","))).unwrap();
        }
        for (at, err) in faults {
            assert_eq!(c.query(fault, &[Value::Int(at)]).unwrap_err(), Error::Eval(err));
        }
        queries.map(|sql| c.query(sql, &[]).unwrap().rows)
    };
    assert_eq!(expected[0], vec![vec![4000.into(), 3000.into(), 16000.into(), 6.into()]]);
    let memory = MemLimits { query: LIMIT, database: HIGH, ..MemLimits::default() };
    let db = Database::open_with(vfs, Options { memory, pool_pages: 1, ..Options::default() }).unwrap();
    let mut c = db.connect();
    assert_eq!(c.query("SELECT id FROM l", &[]).unwrap_err(), Error::OutOfMemory);
    assert_eq!(db.memory_used(), 0);
    for (sql, want) in queries.into_iter().zip(expected) {
        let got = c.query(sql, &[]);
        assert_eq!(db.memory_used(), 0, "{sql}");
        assert_eq!(got.map(|q| q.rows), Ok(want), "{sql}");
    }
    for (at, err) in faults {
        assert_eq!(c.query(fault, &[Value::Int(at)]).unwrap_err(), Error::Eval(err));
        assert_eq!(db.memory_used(), 0);
    }
    assert_eq!(int(&mut c, "SELECT count(*) FROM l"), ROWS);
}

/// Each left page produces substantially more than 64 KiB of joined
/// rows. A failed probe must not count any of its prefix twice.
#[test]
fn aggregate_join_splits_hot_batches_without_replaying_rows() {
    let db = db(MemLimits { query: LIMIT, database: HIGH, ..MemLimits::default() });
    let mut c = db.connect();
    c.execute(
        "CREATE TABLE a(id INTEGER PRIMARY KEY, k INTEGER);
        CREATE TABLE b(id INTEGER PRIMARY KEY, k INTEGER)",
    )
    .unwrap();
    let vals: Vec<_> = (0..32).map(|id| format!("({id},1)")).collect();
    c.execute(&format!("INSERT INTO b VALUES {}", vals.join(","))).unwrap();
    for start in (0..3000).step_by(100) {
        let vals: Vec<_> =
            (start..start + 100).map(|i| if i < 1500 { format!("({i},NULL)") } else { format!("({i},1)") }).collect();
        c.execute(&format!("INSERT INTO a VALUES {}", vals.join(","))).unwrap();
    }
    for (kind, padded) in [("LEFT JOIN", 1500), ("JOIN", 0)] {
        let q = format!("SELECT count(*), count(b.id), sum(b.id), sum(a.id) FROM a {kind} b ON a.k=b.k");
        let sum = padded * (padded - 1) / 2 + 32 * (1500..3000).sum::<i64>();
        assert_eq!(
            c.query(&q, &[]).unwrap().rows,
            vec![vec![(padded + 48000).into(), 48000.into(), (1500 * 496).into(), sum.into()]]
        );
        assert_eq!(db.memory_used(), 0);
    }
}

/// The primary scan batch size must not disable multi-hit equality
/// lookups. A table scan would conflict with the disjoint deletion.
#[test]
fn aggregate_join_keeps_secondary_probe_range() {
    let db = Database::open_with(
        Arc::new(SimVfs::new()),
        Options {
            memory: MemLimits { query: LIMIT, database: HIGH, ..MemLimits::default() },
            pool_pages: 64,
            ..Options::default()
        },
    )
    .unwrap();
    let mut c = db.connect();
    c.execute(
        "CREATE TABLE a(id INTEGER PRIMARY KEY, tag INTEGER, k INTEGER);
        CREATE TABLE b(id INTEGER PRIMARY KEY, k INTEGER);
        INSERT INTO b VALUES(1,1)",
    )
    .unwrap();
    for start in (0..4096).step_by(128) {
        let vals: Vec<_> = (start..start + 128).map(|i| format!("({i},{},1)", i % 2048)).collect();
        c.execute(&format!("INSERT INTO a VALUES {}", vals.join(","))).unwrap();
    }
    c.execute("CREATE INDEX tags ON a(tag)").unwrap();
    for (victim, conflict) in [(0, false), (2055, true)] {
        c.execute("BEGIN").unwrap();
        assert_eq!(int(&mut c, "SELECT count(*) FROM a JOIN b ON a.k=b.k WHERE a.tag=7"), 2);
        db.connect().execute(&format!("DELETE FROM a WHERE id={victim}")).unwrap();
        c.execute(&format!("INSERT INTO a VALUES ({},8,1)", 5000 + victim)).unwrap();
        let result = c.execute("COMMIT");
        if conflict {
            assert_eq!(result.unwrap_err(), Error::Conflict);
        } else {
            result.unwrap();
        }
        assert_eq!(db.memory_used(), 0);
    }
}
