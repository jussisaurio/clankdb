//! Statements that the differential test does not generate: NOT NULL
//! columns and INSERT from a SELECT.
use clank::vfs::{SimVfs, Vfs};
use clank::{Connection, Database, Error, Options, Output, Value};
use std::sync::Arc;

fn connect() -> Connection {
    let db = Database::open_with(Arc::new(SimVfs::new()) as Arc<dyn Vfs>, Options::default()).unwrap();
    db.connect()
}

fn rows(c: &mut Connection, table: &str) -> Vec<Vec<Value>> {
    c.query(&format!("SELECT id, v, n FROM {table} ORDER BY id"), &[]).unwrap().rows
}

fn fails(c: &mut Connection, sql: &str, want: &str) {
    match c.execute(sql) {
        Err(Error::Constraint(m)) => assert!(m.contains(want), "{sql}: {m}"),
        other => panic!("{sql}: expected a constraint error, got {other:?}"),
    }
}

/// A statement that puts a NULL in a NOT NULL column fails with
/// `Error::Constraint` and changes nothing.
#[test]
fn a_null_in_a_not_null_column_fails() {
    let mut c = connect();
    c.execute("CREATE TABLE t (id INTEGER PRIMARY KEY, v TEXT NOT NULL, n INTEGER)").unwrap();
    c.execute("INSERT INTO t VALUES (1, 'a', NULL), (2, 'b', 7)").unwrap();
    let before = rows(&mut c, "t");
    // A NULL given, a NULL in a later row of the statement, a column left
    // out, and a NULL from SELECT.
    fails(&mut c, "INSERT INTO t VALUES (3, NULL, 1)", "NOT NULL");
    fails(&mut c, "INSERT INTO t VALUES (3, 'c', 1), (4, NULL, 1)", "NOT NULL");
    fails(&mut c, "INSERT INTO t (id, n) VALUES (3, 1)", "NOT NULL");
    fails(&mut c, "INSERT INTO t SELECT id + 10, NULL, n FROM t", "NOT NULL");
    fails(&mut c, "UPDATE t SET v = NULL WHERE id = 2", "NOT NULL");
    assert_eq!(rows(&mut c, "t"), before);
    // In a transaction, the failed statement changes nothing and the
    // transaction goes on.
    c.execute("BEGIN").unwrap();
    assert_eq!(c.execute("INSERT INTO t VALUES (5, 'e', NULL)").unwrap(), Output::Affected(1));
    fails(&mut c, "UPDATE t SET v = NULL", "NOT NULL");
    c.execute("COMMIT").unwrap();
    let mut want = before;
    want.push(vec![5.into(), "e".into(), Value::Null]);
    assert_eq!(rows(&mut c, "t"), want);
    // A nullable column takes a NULL.
    assert_eq!(c.execute("UPDATE t SET n = NULL WHERE id = 2").unwrap(), Output::Affected(1));
}

/// INSERT from a SELECT: into another table, with a column list, ORDER BY
/// and LIMIT, from the table itself (which reads the rows as they were
/// before the statement), and with a duplicate key, which fails and
/// changes nothing.
#[test]
fn insert_from_a_select() {
    let mut c = connect();
    c.execute("CREATE TABLE t (id INTEGER PRIMARY KEY, v TEXT, n INTEGER)").unwrap();
    c.execute("CREATE TABLE u (id INTEGER PRIMARY KEY, v TEXT, n INTEGER)").unwrap();
    c.execute("INSERT INTO t VALUES (1, 'a', 10), (2, 'b', NULL), (3, 'c', 30), (4, 'd', 40)").unwrap();
    let t = rows(&mut c, "t");

    // Another table, with a filter.
    assert_eq!(c.execute("INSERT INTO u SELECT id, v, n FROM t WHERE id <> 2").unwrap(), Output::Affected(3));
    let want: Vec<Vec<Value>> = t.iter().filter(|r| r[0] != Value::from(2)).cloned().collect();
    assert_eq!(rows(&mut c, "u"), want);

    // A column list, a computed column, ORDER BY and LIMIT. The column left
    // out is NULL.
    assert_eq!(
        c.execute("INSERT INTO u (n, id) SELECT n * 2, id + 100 FROM t ORDER BY id DESC LIMIT 2").unwrap(),
        Output::Affected(2)
    );
    let got = c.query("SELECT id, v, n FROM u WHERE id > 100 ORDER BY id", &[]).unwrap().rows;
    assert_eq!(got, vec![vec![103.into(), Value::Null, 60.into()], vec![104.into(), Value::Null, 80.into()]]);

    // From the table itself: the SELECT reads the rows as they were before
    // the statement, so the rows double exactly once.
    assert_eq!(c.execute("INSERT INTO t SELECT id + 1000, v, n FROM t").unwrap(), Output::Affected(4));
    let mut want = t.clone();
    for r in &t {
        let Value::Int(id) = r[0] else { panic!("{r:?}") };
        want.push(vec![(id + 1000).into(), r[1].clone(), r[2].clone()]);
    }
    assert_eq!(rows(&mut c, "t"), want);

    // A key that is already there fails the statement, which changes
    // nothing: not even the new keys 6 and 5 that come before the
    // duplicate 4.
    let before = rows(&mut c, "u");
    match c.execute("INSERT INTO u SELECT id + 2, v, n FROM t WHERE id < 1000 ORDER BY id DESC") {
        Err(Error::Constraint(_)) => {},
        other => panic!("expected a constraint error, got {other:?}"),
    }
    assert_eq!(rows(&mut c, "u"), before);
}
