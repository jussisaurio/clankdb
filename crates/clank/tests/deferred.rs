//! Explicit SQL transactions on unindexed tables can coalesce private
//! puts before building any pages. Exercise snapshot and overlay together.
use clank::{vfs::SimVfs, Connection, Database, Error, MemLimits, Options, Value};
use std::sync::Arc;

fn db(pool_pages: usize) -> Database {
    let memory = MemLimits { query: 64 << 10, database: 1 << 40, ..MemLimits::default() };
    let opts = Options { sim: Some(42), pool_pages, memory, ..Options::default() };
    Database::open_with(Arc::new(SimVfs::new()), opts).unwrap()
}

fn scalar(c: &mut Connection, sql: &str) -> i64 {
    match c.query(sql, &[]).unwrap().rows[0][0] {
        Value::Int(i) => i,
        ref v => panic!("expected integer, got {v:?}"),
    }
}

#[test]
fn pending_runs_preserve_membership_gaps_and_statement_rollback() {
    for frames in [0, 64] {
        let db = db(frames);
        let mut c = db.connect();
        c.execute(
            "CREATE TABLE t(id INTEGER PRIMARY KEY, v INTEGER);
                   INSERT INTO t VALUES (1,10),(9,90);
                   BEGIN;
                   INSERT INTO t VALUES (7,70),(10,100);
                   INSERT INTO t VALUES (2,20),(4,40);
                   UPDATE t SET v=11 WHERE id=1;
                   INSERT INTO t(v) VALUES (110)",
        )
        .unwrap();
        for duplicate in [1, 2, 4, 7, 9, 10, 11] {
            assert!(matches!(
                c.execute_with("INSERT INTO t VALUES (3,30),(?,99)", &[duplicate.into()]),
                Err(Error::Constraint(_))
            ));
        }
        // Both half-open boundaries are next to pending writes. The
        // failed multi-row statements must not have installed key 3.
        assert_eq!(scalar(&mut c, "SELECT count(*) FROM t WHERE id >= 3 AND id < 4"), 0);
        assert_eq!(scalar(&mut c, "SELECT sum(v) FROM t WHERE id >= 4 AND id < 10"), 200);
        assert_eq!(scalar(&mut c, "SELECT count(*) FROM t"), 7);
        c.execute("UPDATE t SET v=v+1 WHERE id=1; DELETE FROM t WHERE id=2").unwrap();
        assert_eq!(scalar(&mut c, "SELECT sum(v) FROM t"), 422);
        c.execute("ROLLBACK").unwrap();
        assert_eq!(scalar(&mut c, "SELECT sum(v) FROM t"), 100);
        assert_eq!(db.memory_used(), 0);
    }
}

#[test]
fn private_ddl_and_conflicting_public_ddl_see_deferred_puts() {
    let db = db(0);
    let mut c = db.connect();
    let mut other = db.connect();
    c.execute(
        "CREATE TABLE t(k TEXT PRIMARY KEY, v INTEGER);
               BEGIN; INSERT INTO t VALUES ('z',3); INSERT INTO t VALUES ('x',3)",
    )
    .unwrap();
    assert!(matches!(c.execute("CREATE UNIQUE INDEX u ON t(v)"), Err(Error::Constraint(_))));
    c.execute("CREATE INDEX i ON t(v)").unwrap();
    assert_eq!(scalar(&mut c, "SELECT count(*) FROM t WHERE v=3"), 2);
    c.execute("ROLLBACK; BEGIN; INSERT INTO t VALUES ('y', 2)").unwrap();
    other.execute("CREATE INDEX i ON t(v)").unwrap();
    assert!(matches!(c.execute("COMMIT"), Err(Error::Conflict)));
    assert_eq!(scalar(&mut other, "SELECT count(*) FROM t"), 0);
}

#[test]
fn pending_right_side_is_visible_to_bounded_join_pricing() {
    let db = db(1);
    let mut c = db.connect();
    c.execute(
        "CREATE TABLE l(id INTEGER PRIMARY KEY);
               INSERT INTO l VALUES (-1),(-2);
               CREATE TABLE r(id INTEGER PRIMARY KEY, v TEXT); BEGIN",
    )
    .unwrap();
    for i in 0..5000 {
        c.execute_with("INSERT INTO r VALUES (?, 'wide')", &[Value::Int(i)]).unwrap();
    }
    let sql = "SELECT l.id FROM l JOIN r ON l.id=r.id";
    assert!(c.query(sql, &[]).unwrap().rows.is_empty());
    assert_eq!(c.query("SELECT * FROM r", &[]).unwrap_err(), Error::OutOfMemory);
    assert_eq!(db.memory_used(), 0);
    assert_eq!(scalar(&mut c, "SELECT count(*) FROM r"), 5000);
    c.execute("COMMIT").unwrap();
    assert_eq!(scalar(&mut c, "SELECT count(*) FROM r"), 5000);
}

#[test]
fn pending_disjoint_scan_tracks_empty_gaps() {
    for frames in [0, 64] {
        for key in [2, 3, 5, 6] {
            let db = db(frames);
            let mut reader = db.connect();
            let mut peer = db.connect();
            reader.execute("CREATE TABLE t(id INTEGER PRIMARY KEY); BEGIN; INSERT INTO t VALUES (1),(7)").unwrap();
            assert_eq!(scalar(&mut reader, "SELECT count(*) FROM t WHERE id >= 3 AND id < 6"), 0);
            peer.execute_with("INSERT INTO t VALUES (?)", &[Value::Int(key)]).unwrap();
            let result = reader.execute("COMMIT");
            if (3..6).contains(&key) {
                assert!(matches!(result, Err(Error::Conflict)), "{result:?}");
                assert_eq!(scalar(&mut peer, "SELECT count(*) FROM t"), 1);
            } else {
                result.unwrap();
                assert_eq!(scalar(&mut peer, "SELECT count(*) FROM t"), 3);
            }
        }
    }
}
