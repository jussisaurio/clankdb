//! Cached SELECT plans and UPDATE bindings.
//! A repeated query with new parameters must not bind or plan again, and it
//! must give the rows and errors that binding afresh gives. A plan must not
//! run after a table it read changed its definition.
use clank::vfs::{SimVfs, Vfs};
use clank::{Connection, Database, Error, Options, QueryResult, Result, Value};
use std::sync::Arc;

fn db() -> Database {
    Database::open_with(Arc::new(SimVfs::new()) as Arc<dyn Vfs>, Options::default()).unwrap()
}

/// `t` holds ids 0..100 with `a = (id * 37) % 101` (all different) and
/// `s = 's<id % 10>'`; `u` holds two rows per even id of `t`.
fn fill(db: &Database) {
    let mut c = db.connect();
    c.execute("CREATE TABLE t (id INTEGER PRIMARY KEY, a INTEGER, s TEXT)").unwrap();
    c.execute("CREATE TABLE u (id INTEGER PRIMARY KEY, tid INTEGER, c INTEGER)").unwrap();
    c.execute("BEGIN").unwrap();
    for i in 0..100i64 {
        let s = format!("s{}", i % 10);
        c.execute_with("INSERT INTO t VALUES (?, ?, ?)", &[i.into(), ((i * 37) % 101).into(), s.into()]).unwrap();
        if i % 2 == 0 {
            c.execute_with("INSERT INTO u VALUES (?, ?, ?)", &[(2 * i).into(), i.into(), (i % 7).into()]).unwrap();
            c.execute_with("INSERT INTO u VALUES (?, ?, ?)", &[(2 * i + 1).into(), i.into(), (i % 5).into()]).unwrap();
        }
    }
    c.execute("COMMIT").unwrap();
}

/// Run `sql` on `c` and on a new connection, which binds it afresh: both
/// must give the same result or the same error.
fn same_as_fresh(db: &Database, c: &mut Connection, sql: &str, params: &[Value]) -> Result<QueryResult> {
    let ours = c.query(sql, params);
    let mut f = db.connect();
    let fresh = f.query(sql, params);
    assert_eq!(ours, fresh, "{sql} {params:?}");
    ours
}

fn ints(r: &QueryResult) -> Vec<i64> {
    r.rows
        .iter()
        .map(|row| match row[..] {
            [Value::Int(i)] => i,
            ref other => panic!("expected one integer, got {other:?}"),
        })
        .collect()
}

fn a_of(id: i64) -> i64 {
    (id * 37) % 101
}

/// The done-when test: a repeated parameterized query plans once, and each
/// run gives what a fresh connection gives.
#[test]
fn repeated_query_plans_once() {
    let db = db();
    fill(&db);
    let mut c = db.connect();
    let range = "SELECT sum(a) FROM t WHERE id BETWEEN ? AND ?";
    let point = "SELECT a, s FROM t WHERE id = ?";
    let join = "SELECT t.id, u.id FROM t JOIN u ON t.id = u.tid AND u.c > ? WHERE t.a < ? ORDER BY t.id, u.id";
    let constant = "SELECT ? + 1";
    for i in 0..40i64 {
        let (lo, hi) = (i * 2, i * 2 + 15);
        let r = same_as_fresh(&db, &mut c, range, &[lo.into(), hi.into()]).unwrap();
        let want: i64 = (lo..=hi.min(99)).map(a_of).sum();
        assert_eq!(r.rows, vec![vec![Value::Int(want)]]);
        let r = same_as_fresh(&db, &mut c, point, &[(i * 3).into()]).unwrap();
        let want = if i * 3 < 100 { vec![vec![a_of(i * 3).into(), format!("s{}", i * 3 % 10).into()]] } else { vec![] };
        assert_eq!(r.rows, want);
        same_as_fresh(&db, &mut c, join, &[(i % 7).into(), (i * 3).into()]).unwrap();
        let r = same_as_fresh(&db, &mut c, constant, &[i.into()]).unwrap();
        assert_eq!(ints(&r), vec![i + 1]);
    }
    assert_eq!(c.plans_built(), 4);
    // In a transaction too.
    c.execute("BEGIN").unwrap();
    same_as_fresh(&db, &mut c, range, &[5.into(), 9.into()]).unwrap();
    c.execute("COMMIT").unwrap();
    assert_eq!(c.plans_built(), 4);
}

/// Parameters compare equal only to themselves, whatever their values. A
/// plan made when two parameters had equal values must still be right when
/// they differ, and the other way round.
#[test]
fn equal_then_different_parameters() {
    let db = db();
    fill(&db);
    let mut c = db.connect();
    let ids = |r: &QueryResult| -> Vec<i64> {
        r.rows
            .iter()
            .map(|row| match row[..] {
                [Value::Int(_), Value::Int(id)] => id,
                ref other => panic!("{other:?}"),
            })
            .collect()
    };
    let mut by_a: Vec<i64> = (0..100).collect();
    by_a.sort_by_key(|&id| a_of(id));

    // ORDER BY a parameterized expression that is not the projected one.
    let sql = "SELECT a * ?1, id FROM t ORDER BY a * ?2";
    let up = same_as_fresh(&db, &mut c, sql, &[1.into(), 1.into()]).unwrap();
    assert_eq!(ids(&up), by_a);
    let down = same_as_fresh(&db, &mut c, sql, &[1.into(), (-1).into()]).unwrap();
    assert_eq!(ids(&down), by_a.iter().rev().copied().collect::<Vec<_>>());
    let up = same_as_fresh(&db, &mut c, sql, &[(-1).into(), 1.into()]).unwrap();
    assert_eq!(ids(&up), by_a);
    let sql = "SELECT a + ?1, id FROM t ORDER BY a + ?2 DESC";
    same_as_fresh(&db, &mut c, sql, &[3.into(), 3.into()]).unwrap();
    let r = same_as_fresh(&db, &mut c, sql, &[3.into(), 4.into()]).unwrap();
    assert_eq!(ids(&r), by_a.iter().rev().copied().collect::<Vec<_>>());
    assert_eq!(r.rows[0][0], Value::Int(100 + 3));

    // Aggregates over equal-valued arguments are not merged.
    let sql = "SELECT sum(a * ?1), sum(a * ?2) FROM t";
    let total: i64 = (0..100).map(a_of).sum();
    let r = same_as_fresh(&db, &mut c, sql, &[1.into(), 1.into()]).unwrap();
    assert_eq!(r.rows, vec![vec![Value::Int(total), Value::Int(total)]]);
    let r = same_as_fresh(&db, &mut c, sql, &[1.into(), 2.into()]).unwrap();
    assert_eq!(r.rows, vec![vec![Value::Int(total), Value::Int(2 * total)]]);

    // GROUP BY the same parameter: the groups follow its value.
    let sql = "SELECT a % ?1, count(*) FROM t GROUP BY a % ?1 ORDER BY 1";
    let r = same_as_fresh(&db, &mut c, sql, &[3.into()]).unwrap();
    assert_eq!(r.rows.len(), 3);
    let r = same_as_fresh(&db, &mut c, sql, &[7.into()]).unwrap();
    assert_eq!(r.rows.len(), 7);
    // GROUP BY by ordinal over a parameterized expression.
    let sql = "SELECT a % ?, count(*) FROM t GROUP BY 1 ORDER BY 1";
    let r = same_as_fresh(&db, &mut c, sql, &[4.into()]).unwrap();
    assert_eq!(r.rows.len(), 4);
    // A different parameter is a different expression, even with an equal
    // value: `a % ?1` is not grouped by `a % ?2`.
    let sql = "SELECT a % ?1, count(*) FROM t GROUP BY a % ?2";
    for p in [[3, 3], [3, 5], [3, 3]] {
        let e = same_as_fresh(&db, &mut c, sql, &[p[0].into(), p[1].into()]).unwrap_err();
        assert!(matches!(e, Error::Bind(_)), "{e:?}");
    }
    // HAVING with a parameter, over the grouped parameter.
    let sql = "SELECT a % ?1, count(*) FROM t GROUP BY a % ?1 HAVING count(*) > ?2 ORDER BY 1";
    same_as_fresh(&db, &mut c, sql, &[3.into(), 30.into()]).unwrap();
    let r = same_as_fresh(&db, &mut c, sql, &[3.into(), 34.into()]).unwrap();
    assert!(r.rows.len() < 3);
    // DISTINCT with ORDER BY the projected parameterized expression.
    let sql = "SELECT DISTINCT a % ?1 FROM t ORDER BY a % ?1 DESC";
    let r = same_as_fresh(&db, &mut c, sql, &[5.into()]).unwrap();
    assert_eq!(ints(&r), vec![4, 3, 2, 1, 0]);
    let sql = "SELECT DISTINCT a % ?1 FROM t ORDER BY a % ?2";
    for p in [[5, 5], [5, 6]] {
        let e = same_as_fresh(&db, &mut c, sql, &[p[0].into(), p[1].into()]).unwrap_err();
        assert!(matches!(e, Error::Bind(_)), "{e:?}");
    }
    // ORDER BY a parameter sorts by a constant, never by an ordinal.
    let sql = "SELECT id FROM t WHERE id < 5 ORDER BY ?, id DESC";
    for p in [1, 2] {
        let r = same_as_fresh(&db, &mut c, sql, &[p.into()]).unwrap();
        assert_eq!(ints(&r), vec![4, 3, 2, 1, 0]);
    }
}

/// The key range and the residual predicate come from each run's values.
#[test]
fn key_range_follows_parameters() {
    let db = db();
    fill(&db);
    let mut c = db.connect();
    let sql = "SELECT id FROM t WHERE id >= ? AND id < ? AND a > ? ORDER BY id";
    for (lo, hi, min) in [(0, 10, -1), (90, 200, 50), (50, 40, 0), (-5, 3, 30), (10, 20, 1000)] {
        let r = same_as_fresh(&db, &mut c, sql, &[lo.into(), hi.into(), min.into()]).unwrap();
        let want: Vec<i64> = (lo.max(0)..hi.min(100)).filter(|&id| a_of(id) > min).collect();
        assert_eq!(ints(&r), want);
    }
    // A parameter of another type makes the key range empty or an error,
    // as binding afresh does.
    let sql = "SELECT id FROM t WHERE id = ?";
    same_as_fresh(&db, &mut c, sql, &[1.into()]).unwrap();
    let _ = same_as_fresh(&db, &mut c, sql, &["x".into()]);
    let _ = same_as_fresh(&db, &mut c, sql, &[Value::Null]);
    let r = same_as_fresh(&db, &mut c, sql, &[2.into()]).unwrap();
    assert_eq!(ints(&r), vec![2]);
    assert_eq!(c.plans_built(), 2);
}

#[test]
fn limit_and_offset_parameters() {
    let db = db();
    fill(&db);
    let mut c = db.connect();
    let ordered = "SELECT id FROM t ORDER BY id LIMIT ? OFFSET ?";
    let sorted = "SELECT id FROM t ORDER BY a DESC LIMIT ? OFFSET ?";
    let unordered = "SELECT id FROM t WHERE id >= 10 LIMIT ?";
    let mut by_a: Vec<i64> = (0..100).collect();
    by_a.sort_by_key(|&id| -a_of(id));
    for (limit, offset) in [(3, 0), (5, 2), (-1, 95), (2, -3), (0, 0), (1000, 99), (4, 1000)] {
        let p = [limit.into(), offset.into()];
        let start = usize::try_from(offset).unwrap_or(0).min(100);
        let end = usize::try_from(limit).map_or(100, |l| (start + l).min(100));
        let r = same_as_fresh(&db, &mut c, ordered, &p).unwrap();
        assert_eq!(ints(&r), (start as i64..end as i64).collect::<Vec<_>>(), "{p:?}");
        let r = same_as_fresh(&db, &mut c, sorted, &p).unwrap();
        assert_eq!(ints(&r), by_a[start..end], "{p:?}");
        let r = same_as_fresh(&db, &mut c, unordered, &[limit.into()]).unwrap();
        assert_eq!(r.rows.len(), usize::try_from(limit).map_or(90, |l| l.min(90)));
    }
    // A limit that is not an integer is an error on each run, and a good
    // one after it works.
    for bad in [Value::from("x"), Value::Null] {
        let e = same_as_fresh(&db, &mut c, ordered, &[bad.clone(), 0.into()]).unwrap_err();
        assert_eq!(e, Error::Bind("LIMIT must be an integer".into()));
        let e = same_as_fresh(&db, &mut c, ordered, &[1.into(), bad]).unwrap_err();
        assert_eq!(e, Error::Bind("OFFSET must be an integer".into()));
    }
    let r = same_as_fresh(&db, &mut c, ordered, &[2.into(), 7.into()]).unwrap();
    assert_eq!(ints(&r), vec![7, 8]);
    assert_eq!(c.plans_built(), 3);
}

#[test]
fn missing_parameter_errors_on_each_run() {
    let db = db();
    fill(&db);
    let mut c = db.connect();
    let sql = "SELECT a FROM t WHERE id = ?";
    assert_eq!(ints(&same_as_fresh(&db, &mut c, sql, &[1.into()]).unwrap()), vec![a_of(1)]);
    let e = same_as_fresh(&db, &mut c, sql, &[]).unwrap_err();
    assert_eq!(e, Error::Bind("missing value for parameter ?1".into()));
    assert_eq!(ints(&same_as_fresh(&db, &mut c, sql, &[2.into()]).unwrap()), vec![a_of(2)]);
    // A parameter only in the projection, in LIMIT, or in ON.
    let more = [
        ("SELECT id, ?2 FROM t WHERE id = ?1", "?2"),
        ("SELECT id FROM t WHERE id = ?1 LIMIT ?2", "?2"),
        ("SELECT t.id FROM t JOIN u ON t.id = u.tid AND u.c = ?2 WHERE t.id = ?1", "?2"),
    ];
    for (sql, p) in more {
        same_as_fresh(&db, &mut c, sql, &[4.into(), 1.into()]).unwrap();
        let e = same_as_fresh(&db, &mut c, sql, &[4.into()]).unwrap_err();
        assert_eq!(e, Error::Bind(format!("missing value for parameter {p}")));
        same_as_fresh(&db, &mut c, sql, &[4.into(), 1.into()]).unwrap();
    }
    assert_eq!(c.plans_built(), 4);
}

/// A query that fails to bind keeps no plan, and binds again on each run.
#[test]
fn failed_binding_is_not_cached() {
    let db = db();
    fill(&db);
    let mut c = db.connect();
    for _ in 0..3 {
        let e = c.query("SELECT x FROM t WHERE id = ?", &[1.into()]).unwrap_err();
        assert_eq!(e, Error::Bind("no such column: x".into()));
    }
    assert_eq!(c.plans_built(), 0);
    c.execute("DROP TABLE t").unwrap();
    c.execute("CREATE TABLE t (id INTEGER PRIMARY KEY, x TEXT)").unwrap();
    c.execute("INSERT INTO t VALUES (1, 'one')").unwrap();
    let r = c.query("SELECT x FROM t WHERE id = ?", &[1.into()]).unwrap();
    assert_eq!(r.rows, vec![vec![Value::from("one")]]);
    assert_eq!(c.plans_built(), 1);
}

/// Replace `t` by a table of other columns.
fn recreate(c: &mut Connection) {
    c.execute("DROP TABLE t").unwrap();
    c.execute("CREATE TABLE t (id INTEGER PRIMARY KEY, x TEXT, a TEXT, z INTEGER)").unwrap();
    c.execute("INSERT INTO t VALUES (1, 'one', 'A', 10), (2, 'two', 'B', 20)").unwrap();
}

const STAR: &str = "SELECT * FROM t WHERE id = ?";
const COL: &str = "SELECT a FROM t WHERE id = ?";

/// The queries before the change: 3 columns, `a` an integer.
fn before(db: &Database, c: &mut Connection) {
    let r = same_as_fresh(db, c, STAR, &[1.into()]).unwrap();
    assert_eq!(r.columns, ["id", "a", "s"]);
    assert_eq!(r.rows, vec![vec![1.into(), a_of(1).into(), "s1".into()]]);
    assert_eq!(ints(&same_as_fresh(db, c, COL, &[1.into()]).unwrap()), vec![a_of(1)]);
}

/// The queries after `recreate`: 4 columns, `a` text.
fn after(db: &Database, c: &mut Connection) {
    let r = same_as_fresh(db, c, STAR, &[2.into()]).unwrap();
    assert_eq!(r.columns, ["id", "x", "a", "z"]);
    assert_eq!(r.rows, vec![vec![2.into(), "two".into(), "B".into(), 20.into()]]);
    let r = same_as_fresh(db, c, COL, &[1.into()]).unwrap();
    assert_eq!(r.rows, vec![vec![Value::from("A")]]);
}

#[test]
fn ddl_on_the_same_connection_replans() {
    let db = db();
    fill(&db);
    let mut c = db.connect();
    before(&db, &mut c);
    before(&db, &mut c);
    assert_eq!(c.plans_built(), 2);
    recreate(&mut c);
    after(&db, &mut c);
    after(&db, &mut c);
    assert_eq!(c.plans_built(), 4);
    // A dropped table: the plan must not run.
    c.execute("DROP TABLE t").unwrap();
    for sql in [STAR, COL] {
        let e = same_as_fresh(&db, &mut c, sql, &[1.into()]).unwrap_err();
        assert_eq!(e, Error::Bind("no such table: t".into()));
    }
    // Re-created with the same columns: the same results as binding afresh.
    c.execute("CREATE TABLE t (id INTEGER PRIMARY KEY, x TEXT, a TEXT, z INTEGER)").unwrap();
    c.execute("INSERT INTO t VALUES (2, 'deux', 'b', 2)").unwrap();
    let r = same_as_fresh(&db, &mut c, STAR, &[2.into()]).unwrap();
    assert_eq!(r.rows, vec![vec![2.into(), "deux".into(), "b".into(), 2.into()]]);
    // A column the new table lacks.
    c.execute("DROP TABLE t").unwrap();
    c.execute("CREATE TABLE t (id INTEGER PRIMARY KEY)").unwrap();
    let e = same_as_fresh(&db, &mut c, COL, &[1.into()]).unwrap_err();
    assert_eq!(e, Error::Bind("no such column: a".into()));
}

#[test]
fn ddl_on_another_connection_replans() {
    let db = db();
    fill(&db);
    let mut c = db.connect();
    let mut other = db.connect();
    before(&db, &mut c);
    recreate(&mut other);
    after(&db, &mut c);
    assert_eq!(c.plans_built(), 4);

    // In an open transaction `c` reads its snapshot: the old plan is right
    // for it, until the transaction ends.
    c.execute("BEGIN").unwrap();
    let r = c.query(STAR, &[1.into()]).unwrap();
    assert_eq!(r.columns, ["id", "x", "a", "z"]);
    other.execute("DROP TABLE t").unwrap();
    other.execute("CREATE TABLE t (id INTEGER PRIMARY KEY, a INTEGER, s TEXT)").unwrap();
    other.execute("INSERT INTO t VALUES (1, 37, 's1')").unwrap();
    let r = c.query(STAR, &[1.into()]).unwrap();
    assert_eq!(r.columns, ["id", "x", "a", "z"]);
    assert_eq!(c.plans_built(), 4);
    c.execute("COMMIT").unwrap();
    before(&db, &mut c);
    assert_eq!(c.plans_built(), 6);
}

#[test]
fn ddl_in_a_transaction_replans() {
    let db = db();
    fill(&db);
    let mut c = db.connect();
    before(&db, &mut c);
    c.execute("BEGIN").unwrap();
    before(&db, &mut c);
    recreate(&mut c);
    // Only `c` sees the new table: compare with expected rows, not a fresh
    // connection.
    let r = c.query(STAR, &[2.into()]).unwrap();
    assert_eq!(r.columns, ["id", "x", "a", "z"]);
    assert_eq!(r.rows, vec![vec![2.into(), "two".into(), "B".into(), 20.into()]]);
    assert_eq!(c.query(COL, &[1.into()]).unwrap().rows, vec![vec![Value::from("A")]]);
    c.execute("ROLLBACK").unwrap();
    // Back to the old table.
    before(&db, &mut c);
    assert_eq!(c.plans_built(), 6);
    // And committed.
    c.execute("BEGIN").unwrap();
    recreate(&mut c);
    c.execute("COMMIT").unwrap();
    after(&db, &mut c);
}

/// One SQL text that changes a table and then reads it.
#[test]
fn ddl_and_query_in_one_text() {
    let db = db();
    let mut c = db.connect();
    let sql = "DROP TABLE IF EXISTS v; CREATE TABLE v (id INTEGER PRIMARY KEY, n INTEGER); \
               INSERT INTO v VALUES (1, 10), (2, 20); SELECT n FROM v WHERE id = ?";
    for i in [1, 2, 1] {
        match c.execute_with(sql, &[i.into()]).unwrap() {
            clank::Output::Rows(r) => assert_eq!(ints(&r), vec![i * 10]),
            other => panic!("{other:?}"),
        }
    }
    // Each run made a new table, so each run planned again.
    assert_eq!(c.plans_built(), 3);
}

#[test]
fn streaming_shares_plans_but_never_cursors_or_snapshots() {
    let db = db();
    fill(&db);
    let mut c = db.connect();
    let sql = "SELECT a FROM T WHERE id >= ? ORDER BY id LIMIT ?";
    let args = [1.into(), 2.into()];
    let stopped = Error::Txn("stop".into());
    assert_eq!(c.query_each(sql, &args, |_| Err(stopped.clone())), Err(stopped));
    assert_eq!(c.plans_built(), 1);
    assert_eq!(ints(&c.query(sql, &args).unwrap()), vec![a_of(1), a_of(2)]);
    let stream = |c: &mut Connection, args: &[Value]| {
        let mut rows = Vec::new();
        c.query_each(sql, args, |r| {
            rows.push(r.to_vec());
            Ok(())
        })
        .unwrap();
        rows
    };
    assert!(matches!(c.query_each(sql, &[], |_| panic!()), Err(Error::Bind(_))));
    assert_eq!(stream(&mut c, &[2.into(), 1.into()]), vec![vec![Value::Int(a_of(2))]]);
    assert_eq!(c.plans_built(), 1);
    c.execute("BEGIN").unwrap();
    recreate(&mut c);
    assert_eq!(stream(&mut c, &args), vec![vec![Value::from("A")], vec![Value::from("B")]]);
    c.execute("ROLLBACK").unwrap();
    assert_eq!(stream(&mut c, &args), vec![vec![Value::Int(a_of(1))], vec![Value::Int(a_of(2))]]);
    assert_eq!(c.plans_built(), 3);
}

#[test]
fn placeholder_numbering_cannot_wrap() {
    let mut c = db().connect();
    for sql in [format!("SELECT ?{}, ?", usize::MAX), format!("SELECT ?{}, ?, ?", usize::MAX - 1)] {
        assert!(matches!(c.query(&sql, &[]), Err(Error::Bind(_))));
    }
    assert_eq!(
        c.query("SELECT ?, ?2, ?", &[1.into(), 2.into(), 3.into()]).unwrap().rows,
        vec![vec![Value::Int(1), Value::Int(2), Value::Int(3)]]
    );
}

#[test]
fn cached_update_tracks_catalog_and_new_rows() {
    let db = db();
    let mut c = db.connect();
    let mut other = db.connect();
    other.execute("CREATE TABLE t(id INTEGER PRIMARY KEY, a INTEGER); INSERT INTO t VALUES (1,10),(2,20)").unwrap();
    let sql = "UPDATE t AS x SET a=x.a+? WHERE x.id=?";
    c.execute_with(sql, &[1.into(), 1.into()]).unwrap();
    other.execute("UPDATE t SET a=25 WHERE id=2").unwrap();
    c.execute_with(sql, &[2.into(), 2.into()]).unwrap();
    let rows = "SELECT a FROM t ORDER BY id";
    assert_eq!(ints(&other.query(rows, &[]).unwrap()), [11, 27]);

    // Adding an index leaves the base definition unchanged. A cached
    // assignment still has to observe the new constraint and update the
    // index, even when the transaction that warmed it saw no index.
    other.execute("CREATE UNIQUE INDEX ix ON t(a)").unwrap();
    assert!(matches!(c.execute_with(sql, &[16.into(), 1.into()]), Err(Error::Constraint(_))));
    assert_eq!(ints(&other.query(rows, &[]).unwrap()), [11, 27]);
    c.execute_with(sql, &[3.into(), 1.into()]).unwrap();
    other.execute("INSERT INTO t VALUES (3,11)").unwrap();
    assert!(matches!(other.execute("INSERT INTO t VALUES (4,14)"), Err(Error::Constraint(_))));

    // Bind against an uncommitted replacement, roll back and let the
    // other connection reuse that table id with a different layout.
    c.execute("BEGIN; DROP TABLE t; CREATE TABLE t(id INTEGER PRIMARY KEY,a INTEGER); INSERT INTO t VALUES(4,40)")
        .unwrap();
    c.execute_with(sql, &[4.into(), 4.into()]).unwrap();
    assert_eq!(ints(&c.query(rows, &[]).unwrap()), [44]);
    c.execute("ROLLBACK").unwrap();
    other.execute("DROP TABLE t").unwrap();
    assert!(matches!(c.execute_with(sql, &[5.into(), 5.into()]), Err(Error::Bind(_))));
    other.execute("CREATE TABLE t(a INTEGER PRIMARY KEY,id INTEGER); INSERT INTO t VALUES(50,5)").unwrap();
    c.execute_with(sql, &[5.into(), 5.into()]).unwrap();
    assert_eq!(ints(&other.query("SELECT id FROM t WHERE a=55", &[]).unwrap()), [5]);
    assert!(other.query("SELECT id FROM t WHERE a=50", &[]).unwrap().rows.is_empty());
}

#[test]
fn cached_update_preserves_error_order() {
    let db = db();
    let mut c = db.connect();
    c.execute("CREATE TABLE t(id INTEGER PRIMARY KEY,a INTEGER,b INTEGER); INSERT INTO t VALUES(1,10,20)").unwrap();
    let sql = "UPDATE t SET a=?, b=? WHERE id=?";
    c.execute_with(sql, &[11.into(), 21.into(), 1.into()]).unwrap();
    for n in 0..3 {
        let params = &[12.into(), 22.into()][..n];
        let error = c.execute_with(sql, params).unwrap_err();
        assert_eq!(error, db.connect().execute_with(sql, params).unwrap_err());
        assert_eq!(error, Error::Bind(format!("missing value for parameter ?{}", n + 1)));
    }
    for broken in [
        "UPDATE t SET a=?, missing=1",
        "UPDATE t SET a=?, a=1",
        "UPDATE t SET a=?, b=count(*)",
        "UPDATE t SET a=? WHERE count(*)>0",
    ] {
        assert_eq!(c.execute(broken).unwrap_err(), Error::Bind("missing value for parameter ?1".into()));
        assert!(matches!(c.execute_with(broken, &[9.into()]), Err(Error::Bind(m)) if !m.contains("missing value")));
    }
    assert_eq!(c.query("SELECT a,b FROM t", &[]).unwrap().rows, vec![vec![Value::Int(11), Value::Int(21)]]);
}

#[test]
fn cached_update_moves_composite_keys() {
    let db = db();
    let mut c = db.connect();
    c.execute(
        "CREATE TABLE t(k TEXT, id INTEGER, v INTEGER, PRIMARY KEY(k,id)); INSERT INTO t VALUES ('A',1,5),('B',1,6)",
    )
    .unwrap();
    let sql = "UPDATE t SET k=?, v=v+? WHERE id=? AND k=?";
    for (old, new) in [("A", "X"), ("X", "Y"), ("Y", "Z")] {
        c.execute_with(sql, &[new.into(), 3.into(), 1.into(), old.into()]).unwrap();
    }
    assert!(matches!(c.execute_with(sql, &["B".into(), 2.into(), 1.into(), "Z".into()]), Err(Error::Constraint(_))));
    assert_eq!(ints(&c.query("SELECT v FROM t ORDER BY k", &[]).unwrap()), [6, 14]);
}
