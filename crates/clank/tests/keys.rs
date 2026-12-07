//! Primary keys of any type (DESIGN.md, S1). The key of a row is the
//! order-preserving encoding of its PRIMARY KEY columns (`keyenc::enc_key`),
//! so a scan gives the rows in the order of their key tuples. A composite
//! or TEXT key is unique and NOT NULL; a table without a PRIMARY KEY is
//! keyed by a hidden INTEGER rowid. The keys survive a checkpoint and a
//! replay of the log.
use clank::vfs::{SimVfs, Vfs};
use clank::{Database, Error, Options, Value};
use std::sync::Arc;

fn open(vfs: &SimVfs) -> Database {
    Database::open_with(Arc::new(vfs.clone()) as Arc<dyn Vfs>, Options::default()).unwrap()
}

fn rows(db: &Database, sql: &str) -> Vec<Vec<Value>> {
    db.connect().query(sql, &[]).unwrap().rows
}

fn int(i: i64) -> Value {
    Value::Int(i)
}

fn text(s: &str) -> Value {
    Value::Text(s.as_bytes().to_vec())
}

fn unique(r: clank::Result<clank::Output>) -> String {
    match r {
        Err(Error::Constraint(m)) => m,
        other => panic!("expected a constraint error, got {other:?}"),
    }
}

/// `t (a INTEGER, b TEXT, c INTEGER, PRIMARY KEY (a, b))`, rows inserted
/// out of key order.
fn composite(db: &Database) {
    let mut c = db.connect();
    c.execute("CREATE TABLE t (a INTEGER, b TEXT, c INTEGER, PRIMARY KEY (a, b))").unwrap();
    for (a, b, v) in [(2, "x", 1), (-1, "z", 2), (2, "", 3), (1, "ab", 4), (1, "a", 5), (2, "xa", 6), (-7, "b", 7)] {
        c.execute_with("INSERT INTO t VALUES (?, ?, ?)", &[a.into(), b.into(), v.into()]).unwrap();
    }
}

fn composite_rows() -> Vec<Vec<Value>> {
    [(-7, "b", 7), (-1, "z", 2), (1, "a", 5), (1, "ab", 4), (2, "", 3), (2, "x", 1), (2, "xa", 6)]
        .into_iter()
        .map(|(a, b, v)| vec![int(a), text(b), int(v)])
        .collect()
}

#[test]
fn composite_key_orders_unique_and_not_null() {
    let db = open(&SimVfs::new());
    composite(&db);
    assert_eq!(rows(&db, "SELECT a, b, c FROM t"), composite_rows());
    let mut c = db.connect();
    let m = unique(c.execute("INSERT INTO t VALUES (1, 'ab', 9)"));
    assert_eq!(m, "UNIQUE constraint failed: t.a, t.b");
    assert!(matches!(c.execute("INSERT INTO t VALUES (NULL, 'q', 9)"), Err(Error::Constraint(_))));
    assert!(matches!(c.execute("INSERT INTO t VALUES (3, NULL, 9)"), Err(Error::Constraint(_))));
    // The same first column with another second one is a new key.
    c.execute("INSERT INTO t VALUES (1, 'b', 8)").unwrap();
    assert_eq!(
        rows(&db, "SELECT b, c FROM t WHERE a = 1"),
        vec![vec![text("a"), int(5)], vec![text("ab"), int(4)], vec![text("b"), int(8)]]
    );
    assert_eq!(rows(&db, "SELECT c FROM t WHERE a = 2 AND b = 'x'"), vec![vec![int(1)]]);
    assert_eq!(rows(&db, "SELECT c FROM t WHERE b = 'x' AND a = 2"), vec![vec![int(1)]]);
    assert_eq!(rows(&db, "SELECT a FROM t WHERE a > 1 AND b >= 'x'"), vec![vec![int(2)], vec![int(2)]]);
}

#[test]
fn composite_key_update_moves_the_row() {
    let db = open(&SimVfs::new());
    composite(&db);
    let mut c = db.connect();
    // A key change to a free key moves the row; to a taken one fails.
    c.execute("UPDATE t SET b = 'zz' WHERE a = 1 AND b = 'a'").unwrap();
    assert_eq!(rows(&db, "SELECT b, c FROM t WHERE a = 1"), vec![vec![text("ab"), int(4)], vec![text("zz"), int(5)]]);
    let m = unique(c.execute("UPDATE t SET b = 'x' WHERE a = 2 AND b = 'xa'"));
    assert_eq!(m, "UNIQUE constraint failed: t.a, t.b");
    // Shifting every key of a = 2 by one: the final keys are unique.
    c.execute("UPDATE t SET a = a + 1 WHERE a >= 1").unwrap();
    assert_eq!(rows(&db, "SELECT count(*) FROM t WHERE a = 3"), vec![vec![int(3)]]);
    c.execute("DELETE FROM t WHERE a = 3 AND b = ''").unwrap();
    assert_eq!(rows(&db, "SELECT b FROM t WHERE a = 3"), vec![vec![text("x")], vec![text("xa")]]);
}

#[test]
fn text_key_orders_by_bytes() {
    let db = open(&SimVfs::new());
    let mut c = db.connect();
    c.execute("CREATE TABLE n (name TEXT PRIMARY KEY, v INTEGER)").unwrap();
    for (i, s) in ["b", "ab", "", "a", "abc", "B", "aa"].iter().enumerate() {
        c.execute_with("INSERT INTO n VALUES (?, ?)", &[(*s).into(), (i as i64).into()]).unwrap();
    }
    let names: Vec<Vec<Value>> = ["", "B", "a", "aa", "ab", "abc", "b"].iter().map(|s| vec![text(s)]).collect();
    assert_eq!(rows(&db, "SELECT name FROM n"), names);
    assert_eq!(unique(c.execute("INSERT INTO n VALUES ('ab', 9)")), "UNIQUE constraint failed: n.name");
    assert!(matches!(c.execute("INSERT INTO n VALUES (NULL, 9)"), Err(Error::Constraint(_))));
    assert_eq!(rows(&db, "SELECT v FROM n WHERE name = 'abc'"), vec![vec![int(4)]]);
    c.execute("UPDATE n SET name = 'zz' WHERE name = 'a'").unwrap();
    assert_eq!(rows(&db, "SELECT name FROM n WHERE v = 3"), vec![vec![text("zz")]]);
    assert_eq!(c.execute("DELETE FROM n WHERE name >= 'b'").unwrap(), clank::Output::Affected(2));
}

#[test]
fn table_without_a_key_has_a_hidden_rowid() {
    let db = open(&SimVfs::new());
    let mut c = db.connect();
    c.execute("CREATE TABLE h (a INTEGER, s TEXT)").unwrap();
    for (a, s) in [(3, "x"), (1, "y"), (3, "x"), (2, "z")] {
        c.execute_with("INSERT INTO h VALUES (?, ?)", &[a.into(), s.into()]).unwrap();
    }
    // Equal rows are two rows, kept in insertion order.
    assert_eq!(
        rows(&db, "SELECT a, s FROM h"),
        vec![vec![int(3), text("x")], vec![int(1), text("y")], vec![int(3), text("x")], vec![int(2), text("z")]]
    );
    c.execute("UPDATE h SET a = 4 WHERE s = 'x'").unwrap();
    assert_eq!(rows(&db, "SELECT count(*) FROM h WHERE a = 4"), vec![vec![int(2)]]);
    c.execute("DELETE FROM h WHERE a = 4").unwrap();
    c.execute("INSERT INTO h VALUES (5, 'w')").unwrap();
    assert_eq!(rows(&db, "SELECT a FROM h"), vec![vec![int(1)], vec![int(2)], vec![int(5)]]);
}

#[test]
fn keys_survive_checkpoint_and_replay() {
    let vfs = SimVfs::new();
    let db = open(&vfs);
    composite(&db);
    db.checkpoint().unwrap();
    let mut c = db.connect();
    c.execute("CREATE TABLE n (name TEXT PRIMARY KEY, v INTEGER)").unwrap();
    c.execute("INSERT INTO n VALUES ('b', 1), ('a', 2)").unwrap();
    c.execute("CREATE TABLE h (a INTEGER)").unwrap();
    c.execute("INSERT INTO h VALUES (7), (7)").unwrap();
    c.execute("DELETE FROM t WHERE a = -7").unwrap();
    drop(c);
    drop(db);
    let db = open(&vfs);
    assert_eq!(rows(&db, "SELECT a, b, c FROM t"), composite_rows()[1..].to_vec());
    assert_eq!(rows(&db, "SELECT name FROM n"), vec![vec![text("a")], vec![text("b")]]);
    assert_eq!(rows(&db, "SELECT a FROM h"), vec![vec![int(7)], vec![int(7)]]);
    // The tables are as they were: keys stay unique, new rowids are fresh.
    let mut c = db.connect();
    assert!(matches!(c.execute("INSERT INTO n VALUES ('a', 3)"), Err(Error::Constraint(_))));
    c.execute("INSERT INTO h VALUES (8)").unwrap();
    assert_eq!(rows(&db, "SELECT count(*) FROM h"), vec![vec![int(3)]]);
}

#[test]
fn table_sql_names_the_key() {
    let db = open(&SimVfs::new());
    composite(&db);
    let def = db.tables().into_iter().find(|d| d.name == b"t").unwrap();
    assert_eq!(
        clank::table_sql(&def),
        "CREATE TABLE t (a INTEGER NOT NULL, b TEXT NOT NULL, c INTEGER, PRIMARY KEY (a, b))"
    );
}
