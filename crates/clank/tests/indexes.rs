//! Secondary indexes (DESIGN.md, S6). CREATE [UNIQUE] INDEX on a list of
//! columns builds a tree keyed by the index columns and the primary key.
//! Each write keeps it equal to the index keys of the table's rows (the
//! verified `Indexed::apply`). A query that fixes every column of an index
//! reads only the index range of that key and the rows it finds, so two
//! writers of different rows found through one index do not conflict. The
//! indexes survive a checkpoint and a replay of the log.
use clank::vfs::{SimVfs, Vfs};
use clank::{Connection, Database, Error, Options, Output, Value};
use std::sync::Arc;

fn open(vfs: &SimVfs) -> Database {
    Database::open_with(Arc::new(vfs.clone()) as Arc<dyn Vfs>, Options::default()).unwrap()
}

fn rows(c: &mut Connection, sql: &str) -> Vec<Vec<Value>> {
    c.query(sql, &[]).unwrap().rows
}

fn int(i: i64) -> Value {
    Value::Int(i)
}

fn text(s: &str) -> Value {
    Value::Text(s.as_bytes().to_vec())
}

fn ints(v: &[i64]) -> Vec<Vec<Value>> {
    v.iter().map(|&i| vec![int(i)]).collect()
}

fn constraint(r: clank::Result<Output>) -> String {
    match r {
        Err(Error::Constraint(m)) => m,
        other => panic!("expected a constraint error, got {other:?}"),
    }
}

const LASTS: [&str; 5] = ["smith", "jones", "", "brown", "smithson"];

/// `people`, 60 rows, with the indexes `ixs` (`CREATE INDEX` statements).
fn people(db: &Database, ixs: &[&str]) {
    let mut c = db.connect();
    c.execute("CREATE TABLE people (id INTEGER PRIMARY KEY, last TEXT, first TEXT, city INTEGER, bal INTEGER)")
        .unwrap();
    for ix in ixs {
        c.execute(ix).unwrap();
    }
    for i in 0..60i64 {
        let last: Value = if i % 11 == 10 { Value::Null } else { LASTS[(i % 5) as usize].into() };
        let first: Value = format!("f{}", i % 3).into();
        // Keys out of order, negative ones too.
        let id = (i * 37) % 61 - 20;
        c.execute_with(
            "INSERT INTO people VALUES (?, ?, ?, ?, ?)",
            &[id.into(), last, first, (i % 4).into(), (i * 10).into()],
        )
        .unwrap();
    }
}

const QUERIES: [&str; 13] = [
    "SELECT id, bal FROM people WHERE last = 'smith'",
    "SELECT id FROM people WHERE last = 'smith' AND first = 'f1'",
    "SELECT id FROM people WHERE first = 'f1' AND last = 'smith' AND bal > 100",
    "SELECT id FROM people WHERE 'jones' = last",
    "SELECT id FROM people WHERE last = ''",
    "SELECT count(*), sum(bal) FROM people WHERE city = 2",
    "SELECT id FROM people WHERE last = 'nobody'",
    "SELECT id FROM people WHERE last = 'smith' ORDER BY id",
    "SELECT id FROM people WHERE last = 'smith' ORDER BY id DESC",
    "SELECT id FROM people WHERE last = 'smith' OR last = 'jones'",
    "SELECT id FROM people WHERE last = NULL",
    "SELECT id FROM people WHERE id = 3 AND last = 'brown'",
    "SELECT last, count(*) FROM people WHERE city = 1 AND last = 'brown' GROUP BY last",
];

const WRITES: [&str; 6] = [
    "UPDATE people SET last = 'brown' WHERE id % 7 = 0",
    "DELETE FROM people WHERE city = 3",
    "INSERT INTO people VALUES (100, 'smith', 'f1', 2, 5), (-100, 'smith', 'f1', 2, 6)",
    // A key change moves the row: its index keys end in the new key.
    "UPDATE people SET id = id + 1000 WHERE last = 'smith' AND first = 'f0'",
    "UPDATE people SET last = NULL WHERE last = 'jones' AND city = 1",
    "UPDATE people SET bal = bal + 1 WHERE last = 'smith'",
];

/// Each query gives the same rows, in the same order, with the indexes as
/// without, before and after writes through them.
#[test]
fn index_lookups_match_a_scan() {
    let plain = open(&SimVfs::new());
    people(&plain, &[]);
    let indexed = open(&SimVfs::new());
    people(
        &indexed,
        &[
            "CREATE INDEX by_last ON people (last)",
            "CREATE INDEX by_name ON people (last, first)",
            "CREATE INDEX by_city ON people (city)",
        ],
    );
    let (mut p, mut x) = (plain.connect(), indexed.connect());
    let check = |p: &mut Connection, x: &mut Connection| {
        for q in QUERIES {
            assert_eq!(rows(x, q), rows(p, q), "{q}");
        }
    };
    check(&mut p, &mut x);
    for w in WRITES {
        assert_eq!(x.execute(w).unwrap(), p.execute(w).unwrap(), "{w}");
        check(&mut p, &mut x);
    }
    // An index created on rows already there.
    x.execute("CREATE INDEX by_first ON people (first, city)").unwrap();
    for q in ["SELECT id FROM people WHERE city = 2 AND first = 'f2'", "SELECT id FROM people WHERE first = 'f2'"] {
        assert_eq!(rows(&mut x, q), rows(&mut p, q), "{q}");
    }
}

/// Indexes of tables with a composite key, a TEXT key, a hidden rowid, and
/// on an INTEGER NOT NULL column.
#[test]
fn indexes_of_any_key() {
    let db = open(&SimVfs::new());
    let mut c = db.connect();
    c.execute("CREATE TABLE t (a INTEGER, b TEXT, c INTEGER, PRIMARY KEY (a, b))").unwrap();
    c.execute("CREATE INDEX t_c ON t (c)").unwrap();
    c.execute("CREATE INDEX t_cb ON t (c, b)").unwrap();
    for (a, b, v) in [(2, "x", 1), (-1, "z", 2), (2, "", 1), (1, "ab", 2), (1, "a", 1), (2, "xa", 1)] {
        c.execute_with("INSERT INTO t VALUES (?, ?, ?)", &[a.into(), b.into(), v.into()]).unwrap();
    }
    let ab = |c: &mut Connection, q: &str| -> Vec<(i64, String)> {
        rows(c, q)
            .into_iter()
            .map(|r| match (&r[0], &r[1]) {
                (Value::Int(a), Value::Text(b)) => (*a, String::from_utf8(b.clone()).unwrap()),
                other => panic!("{other:?}"),
            })
            .collect()
    };
    // In key order: the index range of c = 1 holds the keys in order.
    let want = |v: &[(i64, &str)]| v.iter().map(|&(a, b)| (a, b.to_string())).collect::<Vec<_>>();
    assert_eq!(ab(&mut c, "SELECT a, b FROM t WHERE c = 1"), want(&[(1, "a"), (2, ""), (2, "x"), (2, "xa")]));
    assert_eq!(ab(&mut c, "SELECT a, b FROM t WHERE b = 'x' AND c = 1"), want(&[(2, "x")]));
    // With the leading key column fixed, the key range.
    assert_eq!(ab(&mut c, "SELECT a, b FROM t WHERE a = 1 AND c = 2"), want(&[(1, "ab")]));
    c.execute("UPDATE t SET b = 'q' WHERE c = 1 AND b = 'x'").unwrap();
    c.execute("DELETE FROM t WHERE c = 1 AND b = ''").unwrap();
    assert_eq!(ab(&mut c, "SELECT a, b FROM t WHERE c = 1"), want(&[(1, "a"), (2, "q"), (2, "xa")]));
    assert_eq!(ab(&mut c, "SELECT a, b FROM t WHERE c = 1 AND b = 'q'"), want(&[(2, "q")]));

    c.execute("CREATE TABLE n (name TEXT PRIMARY KEY, v INTEGER NOT NULL)").unwrap();
    c.execute("INSERT INTO n VALUES ('b', 1), ('a', 2), ('abc', 1), ('', 1)").unwrap();
    c.execute("CREATE INDEX n_v ON n (v)").unwrap();
    assert_eq!(
        rows(&mut c, "SELECT name FROM n WHERE v = 1"),
        vec![vec![text("")], vec![text("abc")], vec![text("b")]]
    );
    c.execute("DELETE FROM n WHERE v = 1 AND name > 'a'").unwrap();
    assert_eq!(rows(&mut c, "SELECT name FROM n WHERE v = 1"), vec![vec![text("")]]);

    c.execute("CREATE TABLE h (a INTEGER, s TEXT)").unwrap();
    c.execute("CREATE INDEX h_s ON h (s)").unwrap();
    c.execute("INSERT INTO h VALUES (3, 'x'), (1, 'y'), (3, 'x'), (2, 'x')").unwrap();
    assert_eq!(rows(&mut c, "SELECT a FROM h WHERE s = 'x'"), ints(&[3, 3, 2]));
    c.execute("UPDATE h SET s = 'y' WHERE a = 3 AND s = 'x'").unwrap();
    assert_eq!(rows(&mut c, "SELECT a FROM h WHERE s = 'y'"), ints(&[3, 1, 3]));
    assert_eq!(rows(&mut c, "SELECT a FROM h WHERE s = 'x'"), ints(&[2]));

    c.execute("CREATE TABLE w (id INTEGER PRIMARY KEY, k INTEGER NOT NULL)").unwrap();
    c.execute("CREATE INDEX w_k ON w (k)").unwrap();
    c.execute("INSERT INTO w VALUES (5, -1), (-3, 7), (9, -1), (0, 7), (1, 2)").unwrap();
    assert_eq!(rows(&mut c, "SELECT id FROM w WHERE k = -1"), ints(&[5, 9]));
    assert_eq!(rows(&mut c, "SELECT id FROM w WHERE k = 7"), ints(&[-3, 0]));
    assert_eq!(rows(&mut c, "SELECT id FROM w WHERE k = 8"), ints(&[]));
}

/// A transaction finds its own writes through an index, and a rollback
/// drops them.
#[test]
fn own_writes_through_an_index() {
    let db = open(&SimVfs::new());
    people(&db, &["CREATE INDEX by_last ON people (last)"]);
    let mut c = db.connect();
    c.execute("BEGIN").unwrap();
    c.execute("INSERT INTO people VALUES (500, 'new', 'a', 1, 1)").unwrap();
    assert_eq!(rows(&mut c, "SELECT id FROM people WHERE last = 'new'"), ints(&[500]));
    c.execute("UPDATE people SET last = 'newer' WHERE last = 'new'").unwrap();
    assert_eq!(rows(&mut c, "SELECT id FROM people WHERE last = 'new'"), ints(&[]));
    assert_eq!(rows(&mut c, "SELECT id FROM people WHERE last = 'newer'"), ints(&[500]));
    // An index created in the transaction holds its writes.
    c.execute("CREATE INDEX by_bal ON people (bal)").unwrap();
    assert_eq!(rows(&mut c, "SELECT id FROM people WHERE bal = 1"), ints(&[500]));
    let mut other = db.connect();
    assert_eq!(rows(&mut other, "SELECT id FROM people WHERE last = 'newer'"), ints(&[]));
    c.execute("ROLLBACK").unwrap();
    assert_eq!(rows(&mut c, "SELECT id FROM people WHERE last = 'newer'"), ints(&[]));
    assert!(c.execute("DROP INDEX by_bal").is_err());
    c.execute("CREATE INDEX by_bal ON people (bal)").unwrap();
}

/// A UNIQUE index refuses a second row with its key, but not two rows
/// with a NULL in it. A refused statement or index changes nothing.
#[test]
fn unique_index() {
    let db = open(&SimVfs::new());
    let mut c = db.connect();
    c.execute("CREATE TABLE u (id INTEGER PRIMARY KEY, email TEXT, code INTEGER)").unwrap();
    c.execute("INSERT INTO u VALUES (1, 'a', 1), (2, 'b', 2), (3, 'a', 3)").unwrap();
    let m = constraint(c.execute("CREATE UNIQUE INDEX ue ON u (email)"));
    assert_eq!(m, "UNIQUE constraint failed: index ue");
    c.execute("BEGIN").unwrap();
    constraint(c.execute("CREATE UNIQUE INDEX ue ON u (email)"));
    c.execute("CREATE UNIQUE INDEX ue ON u (email, code)").unwrap();
    c.execute("COMMIT").unwrap();
    c.execute("DELETE FROM u WHERE id = 3").unwrap();
    c.execute("CREATE UNIQUE INDEX ue2 ON u (email)").unwrap();
    c.execute("CREATE UNIQUE INDEX uc ON u (code)").unwrap();

    assert_eq!(constraint(c.execute("INSERT INTO u VALUES (4, 'a', 9)")), "UNIQUE constraint failed: index ue2");
    assert_eq!(constraint(c.execute("UPDATE u SET code = 1 WHERE id = 2")), "UNIQUE constraint failed: index uc");
    // NULLs are distinct.
    c.execute("INSERT INTO u VALUES (5, NULL, 5), (6, NULL, 6)").unwrap();
    // A statement may move keys through each other.
    c.execute("UPDATE u SET code = code + 1").unwrap();
    assert_eq!(rows(&mut c, "SELECT code FROM u"), ints(&[2, 3, 6, 7]));
    // Rewriting a row with its own key, and a key freed in the statement.
    c.execute("UPDATE u SET email = email").unwrap();
    c.execute("BEGIN").unwrap();
    c.execute("DELETE FROM u WHERE id = 1").unwrap();
    c.execute("INSERT INTO u VALUES (7, 'a', 2)").unwrap();
    assert_eq!(constraint(c.execute("INSERT INTO u VALUES (8, 'b', 8)")), "UNIQUE constraint failed: index ue2");
    c.execute("COMMIT").unwrap();
    assert_eq!(rows(&mut c, "SELECT id FROM u WHERE email = 'a'"), ints(&[7]));
    assert_eq!(rows(&mut c, "SELECT id FROM u WHERE code = 2"), ints(&[7]));
}

/// The names of tables and indexes, and the forms of CREATE INDEX.
#[test]
fn index_names_and_forms() {
    let db = open(&SimVfs::new());
    let mut c = db.connect();
    c.execute("CREATE TABLE t (a INTEGER PRIMARY KEY, b TEXT)").unwrap();
    c.execute("CREATE INDEX tb ON t (b)").unwrap();
    assert!(matches!(c.execute("CREATE INDEX tb ON t (a)"), Err(Error::Bind(_))));
    c.execute("CREATE INDEX IF NOT EXISTS tb ON t (a)").unwrap();
    assert!(c.execute("CREATE INDEX t ON t (b)").is_err());
    assert!(c.execute("CREATE TABLE tb (x INTEGER)").is_err());
    assert!(c.execute("CREATE INDEX tx ON t (nope)").is_err());
    assert!(c.execute("CREATE INDEX tx ON nope (b)").is_err());
    assert!(c.execute("CREATE INDEX tx ON t (b, b)").is_err());
    assert!(c.execute("CREATE INDEX tx ON t (b) WHERE a > 1").is_err());
    assert!(c.execute("CREATE INDEX ON t (b)").is_err());
    assert!(c.execute("CREATE INDEX tx ON t (b DESC)").is_err());
    // Dropping the table drops its indexes and frees their names.
    c.execute("INSERT INTO t VALUES (1, 'x')").unwrap();
    c.execute("DROP TABLE t").unwrap();
    c.execute("CREATE TABLE tb (a INTEGER PRIMARY KEY, b TEXT)").unwrap();
    c.execute("CREATE INDEX t ON tb (b)").unwrap();
    c.execute("INSERT INTO tb VALUES (1, 'x')").unwrap();
    assert_eq!(rows(&mut c, "SELECT a FROM tb WHERE b = 'x'"), ints(&[1]));
}

/// Indexes made before a checkpoint (in its image) and after it (in the
/// log) are rebuilt on open, with the writes of both.
#[test]
fn indexes_survive_checkpoint_and_replay() {
    let vfs = SimVfs::new();
    let db = open(&vfs);
    people(&db, &["CREATE INDEX by_last ON people (last)"]);
    let mut c = db.connect();
    c.execute("CREATE UNIQUE INDEX by_bal ON people (bal)").unwrap();
    db.checkpoint().unwrap();
    c.execute("CREATE INDEX by_name ON people (last, first)").unwrap();
    for w in WRITES {
        c.execute(w).unwrap();
    }
    let want: Vec<_> = QUERIES.iter().map(|q| rows(&mut c, q)).collect();
    drop(c);
    drop(db);
    let db = open(&vfs);
    let mut c = db.connect();
    for (q, w) in QUERIES.iter().zip(&want) {
        assert_eq!(&rows(&mut c, q), w, "{q}");
    }
    assert_eq!(
        constraint(c.execute("INSERT INTO people VALUES (999, 'z', 'z', 0, 6)")),
        "UNIQUE constraint failed: index by_bal"
    );
    assert!(matches!(c.execute("CREATE INDEX by_last ON people (city)"), Err(Error::Bind(_))));
    // And again through a second checkpoint.
    db.checkpoint().unwrap();
    drop(c);
    drop(db);
    let db = open(&vfs);
    let mut c = db.connect();
    for (q, w) in QUERIES.iter().zip(&want) {
        assert_eq!(&rows(&mut c, q), w, "{q}");
    }
}

/// `customer`, with an index by last name: rows 1..=4 are 'a', 'b', 'a', 'c'.
fn customers(db: &Database) {
    let mut c = db.connect();
    c.execute("CREATE TABLE customer (id INTEGER PRIMARY KEY, last TEXT, bal INTEGER NOT NULL)").unwrap();
    c.execute("CREATE INDEX customer_last ON customer (last)").unwrap();
    c.execute("INSERT INTO customer VALUES (1, 'a', 10), (2, 'b', 20), (3, 'a', 30), (4, 'c', 40)").unwrap();
}

/// Two writers of different rows that they find through one index do not
/// conflict: each reads the index range of its key and the rows there.
/// A write in that range, or to a row found, does conflict.
#[test]
fn writers_through_one_index_do_not_conflict() {
    let db = open(&SimVfs::new());
    customers(&db);
    let mut a = db.connect();
    let mut b = db.connect();
    a.execute("BEGIN").unwrap();
    b.execute("BEGIN").unwrap();
    assert_eq!(rows(&mut a, "SELECT id FROM customer WHERE last = 'a'"), ints(&[1, 3]));
    assert_eq!(rows(&mut b, "SELECT id FROM customer WHERE last = 'b'"), ints(&[2]));
    a.execute("UPDATE customer SET bal = bal + 1 WHERE last = 'a'").unwrap();
    b.execute("UPDATE customer SET bal = bal + 1 WHERE last = 'b'").unwrap();
    a.execute("COMMIT").unwrap();
    b.execute("COMMIT").unwrap();
    let mut c = db.connect();
    assert_eq!(rows(&mut c, "SELECT bal FROM customer"), ints(&[11, 21, 31, 40]));

    // (other writer's statement, whether it conflicts with a reader and
    // writer of the 'a' rows)
    for (w, conflict) in [
        ("UPDATE customer SET bal = 0 WHERE id = 4", false),
        ("UPDATE customer SET last = 'd' WHERE id = 4", false),
        ("INSERT INTO customer VALUES (5, 'b', 0)", false),
        ("INSERT INTO customer VALUES (6, 'aa', 0)", false),
        // A phantom: a new row in the range of 'a'.
        ("INSERT INTO customer VALUES (7, 'a', 0)", true),
        // A row moved into the range of 'a'.
        ("UPDATE customer SET last = 'a' WHERE id = 2", true),
        // A row found through the index, changed.
        ("UPDATE customer SET bal = 0 WHERE id = 3", true),
    ] {
        let db = open(&SimVfs::new());
        customers(&db);
        let mut t = db.connect();
        t.execute("BEGIN").unwrap();
        t.query("SELECT sum(bal) FROM customer WHERE last = 'a'", &[]).unwrap();
        t.execute("UPDATE customer SET bal = bal + 1 WHERE id = 1").unwrap();
        db.connect().execute(w).unwrap();
        let r = t.execute("COMMIT");
        assert_eq!(matches!(r, Err(Error::Conflict)), conflict, "{w}: {r:?}");
    }
}

/// A writer's index changes are derived again at commit from the rows it
/// writes; a concurrent change to such a row conflicts, so the index
/// stays exact. Two inserts of one UNIQUE key: the second conflicts.
#[test]
fn concurrent_index_writes() {
    let db = open(&SimVfs::new());
    customers(&db);
    let mut t = db.connect();
    t.execute("BEGIN").unwrap();
    t.execute("UPDATE customer SET bal = 0 WHERE id = 4").unwrap();
    db.connect().execute("UPDATE customer SET last = 'z' WHERE id = 4").unwrap();
    assert!(matches!(t.execute("COMMIT"), Err(Error::Conflict)));
    let mut c = db.connect();
    assert_eq!(rows(&mut c, "SELECT id FROM customer WHERE last = 'z'"), ints(&[4]));
    assert_eq!(rows(&mut c, "SELECT id FROM customer WHERE last = 'c'"), ints(&[]));

    c.execute("CREATE UNIQUE INDEX customer_bal ON customer (bal)").unwrap();
    t.execute("BEGIN").unwrap();
    t.execute("INSERT INTO customer VALUES (8, 'q', 77)").unwrap();
    c.execute("INSERT INTO customer VALUES (9, 'r', 77)").unwrap();
    assert!(matches!(t.execute("COMMIT"), Err(Error::Conflict)));
    // Autocommit retries on a fresh snapshot, which refuses the key.
    assert_eq!(
        constraint(t.execute("INSERT INTO customer VALUES (8, 'q', 77)")),
        "UNIQUE constraint failed: index customer_bal"
    );

    // An index created while another transaction writes the table.
    t.execute("BEGIN").unwrap();
    t.execute("INSERT INTO customer VALUES (10, 'a', 100)").unwrap();
    c.execute("CREATE INDEX customer_lb ON customer (last, bal)").unwrap();
    assert!(matches!(t.execute("COMMIT"), Err(Error::Conflict)));
    c.execute("INSERT INTO customer VALUES (10, 'a', 100)").unwrap();
    assert_eq!(rows(&mut c, "SELECT id FROM customer WHERE last = 'a' AND bal = 100"), ints(&[10]));
}

#[test]
fn byte_windows_keep_one_snapshot_through_reopen_and_concurrent_writes() {
    let vfs = SimVfs::new();
    let open_small = || {
        Database::open_with(
            Arc::new(vfs.clone()),
            Options { pool_pages: 1, checkpoint_bytes: u64::MAX, ..Options::default() },
        )
        .unwrap()
    };
    let db = open_small();
    let mut c = db.connect();
    c.execute("CREATE TABLE t (tenant TEXT, id INTEGER, g INTEGER, PRIMARY KEY (tenant,id))").unwrap();
    c.execute("BEGIN").unwrap();
    for i in 0..5500i64 {
        c.execute_with(
            "INSERT INTO t VALUES (?, ?, ?)",
            &[text(if i < 5000 { "a" } else { "aa" }), int(i), int(i % 5)],
        )
        .unwrap();
    }
    c.execute("COMMIT").unwrap();
    c.execute("CREATE INDEX by_g ON t(g)").unwrap();
    db.checkpoint().unwrap();
    let mut writer = db.connect();
    let mut n = 0i64;
    c.query_each("SELECT id FROM t WHERE tenant = ?", &[text("a")], |row| {
        if n == 0 {
            writer.execute("UPDATE t SET g=9 WHERE tenant='a' AND id=4999")?;
            writer.execute("DELETE FROM t WHERE tenant='a' AND id=4998")?;
        }
        assert_eq!(row, &[int(n)]);
        n += 1;
        Ok(())
    })
    .unwrap();
    assert_eq!(n, 5000);
    drop((writer, c, db));
    let db = open_small();
    let mut c = db.connect();
    assert_eq!(rows(&mut c, "SELECT id FROM t WHERE g=9"), ints(&[4999]));
    assert_eq!(rows(&mut c, "SELECT count(*) FROM t WHERE g=3"), ints(&[1099]));
    assert_eq!(rows(&mut c, "SELECT count(*) FROM t WHERE tenant='a'"), ints(&[4999]));
    c.execute("BEGIN").unwrap();
    c.execute("UPDATE t SET g=8 WHERE g=0").unwrap();
    let mut count = 0;
    c.query_each("SELECT id FROM t WHERE g=8", &[], |_| {
        count += 1;
        Ok(())
    })
    .unwrap();
    assert_eq!(count, 1100);
    c.execute("ROLLBACK").unwrap();
    assert_eq!(rows(&mut c, "SELECT count(*) FROM t WHERE g=8"), ints(&[0]));
}

#[test]
fn scan_policy_can_decline_indexes_without_changing_results() {
    use std::sync::atomic::{AtomicUsize, Ordering};
    #[derive(Debug, Default)]
    struct PrimaryOnly(AtomicUsize);
    impl clank::ScanPolicy for PrimaryOnly {
        fn window_pages(&self, _: u32, _: usize) -> usize {
            0 // adversarial choice must still make progress
        }
        fn use_index(&self, _: u32, _: u32, _: &[usize]) -> bool {
            self.0.fetch_add(1, Ordering::Relaxed);
            false
        }
    }
    let policy = Arc::new(PrimaryOnly::default());
    let opts = Options { scan_policy: Some(policy.clone()), ..Options::default() };
    let a = Database::open_with(Arc::new(SimVfs::new()), opts).unwrap();
    let b = open(&SimVfs::new());
    for db in [&a, &b] {
        people(db, &["CREATE INDEX by_last ON people (last)"]);
    }
    let (mut x, mut y) = (a.connect(), b.connect());
    for sql in WRITES {
        x.execute(sql).unwrap();
        y.execute(sql).unwrap();
        for q in QUERIES {
            assert_eq!(rows(&mut x, q), rows(&mut y, q), "{q}");
        }
    }
    assert!(policy.0.load(Ordering::Relaxed) > 0);
}

fn join_fixture(db: &Database) {
    let mut c = db.connect();
    c.execute("CREATE TABLE probe (id INTEGER PRIMARY KEY, region TEXT, code INTEGER)").unwrap();
    c.execute("CREATE TABLE item (id INTEGER PRIMARY KEY, region TEXT, code INTEGER, divisor INTEGER)").unwrap();
    c.execute("CREATE INDEX item_key ON item (region, code)").unwrap();
    c.execute("INSERT INTO probe VALUES (1,'a',1), (2,'ab',1), (3,NULL,1), (4,'a',2), (5,'absent',4)").unwrap();
    c.execute("INSERT INTO item VALUES (4,'a',1,1), (1,'a',1,2), (2,'ab',1,2), (3,NULL,1,1), (5,'a',2,0)").unwrap();
}

const PROBE_JOIN: &str =
    "SELECT i.id FROM probe p LEFT JOIN item i ON i.region = p.region AND p.code = i.code WHERE p.id = ?";

#[test]
fn singleton_join_rebinds_composite_keys_and_preserves_left_padding() {
    let db = open(&SimVfs::new());
    join_fixture(&db);
    let mut c = db.connect();
    let padded = vec![vec![Value::Null]];
    for (id, want) in [
        (1, ints(&[1, 4])),
        (2, ints(&[2])),
        (3, padded.clone()),
        (4, ints(&[5])),
        (5, padded),
        (6, vec![]),
        (1, ints(&[1, 4])),
    ] {
        assert_eq!(c.query(PROBE_JOIN, &[int(id)]).unwrap().rows, want);
    }
    assert_eq!(c.plans_built(), 1);
    // A cached plan must bind keys from the row as it now exists.
    c.execute("UPDATE probe SET region = 'ab' WHERE id = 1").unwrap();
    assert_eq!(c.query(PROBE_JOIN, &[int(1)]).unwrap().rows, ints(&[2]));

    let residual = "SELECT i.id FROM probe p JOIN item i ON i.region = p.region AND p.code = i.code
                    AND 10 / i.divisor > 0 WHERE p.id = ?";
    assert_eq!(c.query(residual, &[int(2)]).unwrap().rows, ints(&[2]));
    assert_eq!(c.query(residual, &[int(4)]).unwrap_err(), Error::Eval(clank_exec::EvalError::DivByZero));
    let mismatched = "SELECT i.id FROM probe p JOIN item i ON i.region = p.code WHERE p.id = 1";
    assert_eq!(c.query(mismatched, &[]).unwrap_err(), Error::Eval(clank_exec::EvalError::TypeMismatch));
}

#[test]
fn singleton_join_tracks_only_the_probed_index_range_and_rows() {
    for (id, write, conflict) in [
        (1, "INSERT INTO item VALUES (6, 'ab', 1, 1)", false),
        (1, "INSERT INTO item VALUES (6, 'a', 2, 1)", false),
        (1, "INSERT INTO item VALUES (6, 'a', 1, 1)", true),
        (1, "UPDATE item SET divisor = 7 WHERE id = 4", true),
        (5, "INSERT INTO item VALUES (6, 'absent', 4, 1)", true),
    ] {
        let db = open(&SimVfs::new());
        join_fixture(&db);
        let mut a = db.connect();
        a.execute("BEGIN").unwrap();
        let before = a.query(PROBE_JOIN, &[int(id)]).unwrap();
        db.connect().execute(write).unwrap();
        assert_eq!(a.query(PROBE_JOIN, &[int(id)]).unwrap(), before);
        a.execute("UPDATE probe SET code = 8 WHERE id = 2").unwrap();
        let expected = if conflict { Err(Error::Conflict) } else { Ok(()) };
        assert_eq!(a.execute("COMMIT").map(|_| ()), expected, "{write}");
    }
}

#[test]
fn filtered_join_tracks_excluded_rows_and_missing_keys() {
    for kind in ["JOIN", "LEFT JOIN"] {
        let sql = format!(
            "SELECT i.id FROM probe p {kind} item i ON i.region = p.region AND p.code = i.code
             AND i.divisor = 7 WHERE p.id = ?"
        );
        let before = if kind == "JOIN" { vec![] } else { vec![vec![Value::Null]] };
        for (id, write, hit) in [
            (4, "UPDATE item SET divisor = 7 WHERE id = 5", Some(5)),
            (5, "INSERT INTO item VALUES (6, 'absent', 4, 7)", Some(6)),
            (4, "UPDATE item SET divisor = 7 WHERE id = 1", None),
        ] {
            let db = open(&SimVfs::new());
            join_fixture(&db);
            let (mut a, mut b) = (db.connect(), db.connect());
            a.execute("BEGIN").unwrap();
            assert_eq!(a.query(&sql, &[int(id)]).unwrap().rows, before);
            b.execute(write).unwrap();
            let after = hit.map_or_else(|| before.clone(), |i| ints(&[i]));
            assert_eq!(b.query(&sql, &[int(id)]).unwrap().rows, after);
            assert_eq!(a.query(&sql, &[int(id)]).unwrap().rows, before);
            a.execute("UPDATE probe SET code = 8 WHERE id = 2").unwrap();
            let expected = if hit.is_some() { Err(Error::Conflict) } else { Ok(()) };
            assert_eq!(a.execute("COMMIT").map(|_| ()), expected, "{kind}: {write}");
        }
    }
}

#[test]
fn filtered_join_build_tracks_an_empty_range() {
    for (write, conflict) in
        [("INSERT INTO item VALUES(6,'a',1,7)", true), ("UPDATE item SET divisor=7 WHERE id=4", false)]
    {
        let db = open(&SimVfs::new());
        join_fixture(&db);
        let mut a = db.connect();
        let sql = "SELECT i.id FROM probe p LEFT JOIN item i ON i.region=p.region
                   AND i.code=p.code AND i.id>=6 WHERE p.id<=2";
        a.execute("BEGIN").unwrap();
        let before = a.query(sql, &[]).unwrap();
        assert_eq!(before.rows, vec![vec![Value::Null]; 2]);
        db.connect().execute(write).unwrap();
        assert_eq!(a.query(sql, &[]).unwrap(), before);
        a.execute("UPDATE probe SET code=8 WHERE id=2").unwrap();
        let expected = if conflict { Err(Error::Conflict) } else { Ok(()) };
        assert_eq!(a.execute("COMMIT").map(|_| ()), expected, "{write}");
    }
}

/// Changing only the bound values switches the cheapest path. In both
/// directions the write changes the broad index range, and is disjoint
/// from the narrow one. A first-match planner spuriously aborts a writer.
#[test]
fn competing_indexes_follow_snapshot_fanout() {
    for reversed in [false, true] {
        let db = open(&SimVfs::new());
        let mut a = db.connect();
        a.execute("CREATE TABLE t(id INTEGER PRIMARY KEY, x INTEGER, y INTEGER, payload INTEGER)").unwrap();
        let mut ddl = ["CREATE INDEX ix ON t(x)", "CREATE INDEX iy ON t(y)"];
        if reversed {
            ddl.reverse();
        }
        for q in ddl {
            a.execute(q).unwrap();
        }
        a.execute("INSERT INTO t VALUES (1,1,1,10),(2,1,2,20),(3,1,3,30),(4,2,2,40),(5,3,2,50),(6,9,9,60)").unwrap();
        let sql = "SELECT id FROM t WHERE x=? AND y=?";
        for (x, y, want, other) in [(1, 1, 1, 3), (2, 2, 4, 5)] {
            a.execute("BEGIN").unwrap();
            let args = [int(x), int(y)];
            assert_eq!(a.query(sql, &args).unwrap().rows, ints(&[want]));
            db.connect().execute_with("UPDATE t SET payload=payload+1 WHERE id=?", &[int(other)]).unwrap();
            a.execute("UPDATE t SET payload=payload+1 WHERE id=6").unwrap();
            a.execute("COMMIT").unwrap();
        }
        // A phantom in the chosen range still invalidates the snapshot.
        a.execute("BEGIN").unwrap();
        assert_eq!(a.query(sql, &[int(1), int(1)]).unwrap().rows, ints(&[1]));
        db.connect().execute("INSERT INTO t VALUES (7,1,1,70)").unwrap();
        a.execute("UPDATE t SET payload=99 WHERE id=6").unwrap();
        assert_eq!(a.execute("COMMIT").unwrap_err(), Error::Conflict);
    }
}

#[test]
fn cost_estimates_only_choose_legal_paths() {
    use clank::optimizer::CostModel;
    use std::sync::atomic::{AtomicUsize, Ordering};
    #[derive(Debug)]
    struct Prices {
        costs: CostModel,
        inspected: AtomicUsize,
    }
    impl clank::ScanPolicy for Prices {
        fn cost_model(&self) -> CostModel {
            self.costs
        }
        fn use_index(&self, _: u32, _: u32, _: &[usize]) -> bool {
            self.inspected.fetch_add(1, Ordering::SeqCst);
            true
        }
    }
    for (index_seek, table_seek, expected) in [(0, u64::MAX, 2), (u64::MAX, 1, 0), (0, 0, 0)] {
        let p = Arc::new(Prices { costs: CostModel { index_seek, table_seek }, inspected: AtomicUsize::new(0) });
        let db = Database::open_with(
            Arc::new(SimVfs::new()),
            Options { scan_policy: Some(p.clone()), ..Options::default() },
        )
        .unwrap();
        customers(&db);
        let mut c = db.connect();
        c.execute("CREATE INDEX customer_bal ON customer(bal)").unwrap();
        let q = "SELECT id FROM customer WHERE last='a' AND bal=?";
        p.inspected.store(0, Ordering::SeqCst);
        assert_eq!(c.query(q, &[int(30)]).unwrap().rows, ints(&[3]));
        assert_eq!(p.inspected.load(Ordering::SeqCst), expected);
        // The entire predicate still runs even with a deliberately poor price.
        assert!(c.query(q, &[int(20)]).unwrap().rows.is_empty());
        assert!(c.query(q, &[Value::Null]).unwrap().rows.is_empty());
        c.execute("BEGIN").unwrap();
        c.execute("UPDATE customer SET bal=10 WHERE id=3").unwrap();
        assert_eq!(c.query(q, &[int(10)]).unwrap().rows, ints(&[1, 3]));
        c.execute("ROLLBACK").unwrap();
        assert_eq!(c.query(q, &[int(10)]).unwrap().rows, ints(&[1]));
    }
}

/// The same statement can prefer a primary interval or a secondary
/// equality range as its endpoints change. Check which dependencies
/// survive planning using writes in the losing range only.
#[test]
fn primary_range_competes_with_wider_secondary_keys() {
    let db = open(&SimVfs::new());
    let mut a = db.connect();
    a.execute("CREATE TABLE t(id INTEGER PRIMARY KEY, x INTEGER, y INTEGER, v INTEGER)").unwrap();
    a.execute("CREATE INDEX xy ON t(x,y)").unwrap();
    a.execute("INSERT INTO t VALUES (1,1,1,10),(2,1,1,20),(3,1,1,30),(4,2,2,40),(5,9,9,50)").unwrap();
    let sql = "SELECT id FROM t WHERE id>=? AND id<=? AND x=1 AND y=1";
    for (lo, hi, want, other) in [(1, 1, vec![1], 3), (1, 2, vec![1, 2], 3), (1, 5, vec![1, 2, 3], 4)] {
        a.execute("BEGIN").unwrap();
        assert_eq!(a.query(sql, &[int(lo), int(hi)]).unwrap().rows, ints(&want));
        db.connect().execute_with("UPDATE t SET v=v+1 WHERE id=?", &[int(other)]).unwrap();
        a.execute("UPDATE t SET v=v+1 WHERE id=5").unwrap();
        a.execute("COMMIT").unwrap();
    }
    // A missing primary key still carries the dependency on its gap.
    a.execute("BEGIN").unwrap();
    assert!(a.query(sql, &[int(6), int(6)]).unwrap().rows.is_empty());
    db.connect().execute("INSERT INTO t VALUES (6,1,1,60)").unwrap();
    a.execute("UPDATE t SET v=v+1 WHERE id=5").unwrap();
    assert_eq!(a.execute("COMMIT").unwrap_err(), Error::Conflict);
}

#[test]
fn selective_secondary_can_beat_a_composite_primary_prefix() {
    let db = open(&SimVfs::new());
    let mut a = db.connect();
    a.execute("CREATE TABLE t(k TEXT, id INTEGER, x INTEGER, v INTEGER, PRIMARY KEY(k,id))").unwrap();
    a.execute("CREATE INDEX ix ON t(x)").unwrap();
    a.execute("INSERT INTO t VALUES ('a',1,1,1),('a',2,2,2),('a',3,2,3),('b',4,4,4)").unwrap();
    a.execute("BEGIN").unwrap();
    assert_eq!(rows(&mut a, "SELECT id FROM t WHERE k='a' AND x=1"), ints(&[1]));
    db.connect().execute("UPDATE t SET v=5 WHERE k='a' AND id=2").unwrap();
    a.execute("UPDATE t SET v=6 WHERE k='b' AND id=4").unwrap();
    a.execute("COMMIT").unwrap();
}

#[test]
fn narrow_composite_prefix_beats_a_broad_secondary_range() {
    let db = open(&SimVfs::new());
    let mut a = db.connect();
    a.execute("CREATE TABLE t(k TEXT, id INTEGER, x INTEGER, v INTEGER, PRIMARY KEY(k,id))").unwrap();
    a.execute("CREATE INDEX ix ON t(x)").unwrap();
    a.execute("INSERT INTO t VALUES ('a',1,1,1),('aa',2,1,2),('ab',3,1,3),('b',4,4,4)").unwrap();
    let sql = "SELECT id FROM t WHERE k=? AND x=1";
    a.execute("BEGIN").unwrap();
    assert_eq!(a.query(sql, &[text("a")]).unwrap().rows, ints(&[1]));
    db.connect().execute("UPDATE t SET v=5 WHERE k='aa' AND id=2").unwrap();
    a.execute("UPDATE t SET v=6 WHERE k='b' AND id=4").unwrap();
    a.execute("COMMIT").unwrap();
    a.execute("BEGIN").unwrap();
    assert!(a.query(sql, &[text("z")]).unwrap().rows.is_empty());
    db.connect().execute("INSERT INTO t VALUES ('z',5,1,1)").unwrap();
    a.execute("UPDATE t SET v=7 WHERE k='b' AND id=4").unwrap();
    assert_eq!(a.execute("COMMIT").unwrap_err(), Error::Conflict);
}

#[test]
fn split_join_tracks_each_probe_and_the_hash_suffix() {
    for (last, write, conflict) in [
        (2, "UPDATE item SET divisor=7 WHERE id=5", false),
        (2, "UPDATE item SET divisor=7 WHERE id=2", true),
        (2, "INSERT INTO item VALUES(6,'a',1,1)", true),
        // The NULL binding reads nothing. Later probes still see phantoms.
        (5, "UPDATE item SET divisor=7 WHERE id=3", false),
        (5, "INSERT INTO item VALUES(6,'absent',4,1)", true),
        (5, "UPDATE item SET divisor=7 WHERE id=4", true),
        // The sixth binding is broad enough to switch to a hash build.
        (6, "UPDATE item SET divisor=7 WHERE id=3", true),
        (6, "INSERT INTO item VALUES(6,'other',1,1)", true),
    ] {
        let db = open(&SimVfs::new());
        join_fixture(&db);
        let mut a = db.connect();
        let extra: Vec<_> = (10..210).map(|id| format!("({id},'other',1,1)")).collect();
        a.execute(&format!("INSERT INTO item VALUES {}", extra.join(","))).unwrap();
        a.execute("INSERT INTO probe VALUES(6,'other',1)").unwrap();
        let sql = PROBE_JOIN.replace("p.id = ?", "p.id <= ?");
        a.execute("BEGIN").unwrap();
        let mut want = ints(&[1, 4, 2]);
        if last >= 5 {
            want.extend([vec![Value::Null], vec![int(5)], vec![Value::Null]]);
        }
        if last == 6 {
            want.extend((10..210).map(|id| vec![int(id)]));
        }
        assert_eq!(a.query(&sql, &[int(last)]).unwrap().rows, want);
        db.connect().execute(write).unwrap();
        assert_eq!(a.query(&sql, &[int(last)]).unwrap().rows, want);
        a.execute("UPDATE probe SET code=8 WHERE id=2").unwrap();
        let expected = if conflict { Err(Error::Conflict) } else { Ok(()) };
        assert_eq!(a.execute("COMMIT").map(|_| ()), expected, "{write}");
    }
}

#[test]
fn empty_join_depends_on_left_keys_only() {
    for (write, conflict) in [
        ("INSERT INTO item VALUES(6,NULL,1,1)", false),
        ("UPDATE item SET divisor=1 WHERE id=5", false),
        ("UPDATE probe SET region='a' WHERE id=3", true),
    ] {
        let db = open(&SimVfs::new());
        join_fixture(&db);
        let mut a = db.connect();
        a.execute("BEGIN").unwrap();
        assert_eq!(a.query(PROBE_JOIN, &[int(3)]).unwrap().rows, vec![vec![Value::Null]]);
        db.connect().execute(write).unwrap();
        a.execute("UPDATE probe SET code=8 WHERE id=2").unwrap();
        let expected = if conflict { Err(Error::Conflict) } else { Ok(()) };
        assert_eq!(a.execute("COMMIT").map(|_| ()), expected, "{write}");
    }
}

/// Only the first statement sees the contested range. A later write on
/// a different key makes this a validating transaction. Alternate sparse
/// probes so merging only the last range cannot prevent repeated growth.
#[test]
fn compacted_sql_reads_keep_early_dependencies_and_gaps() {
    let point = "SELECT bal FROM customer WHERE id=2";
    let gap = "UPDATE customer SET bal=0 WHERE id BETWEEN 6 AND 8";
    let by_name = "SELECT bal FROM customer WHERE last='b'";
    let empty = "UPDATE customer SET bal=0 WHERE last='m'";
    let change = "UPDATE customer SET bal=bal+1 WHERE last='b'";
    for (first, competing, conflict) in [
        (point, "UPDATE customer SET bal=99 WHERE id=2", true),
        (point, "UPDATE customer SET bal=99 WHERE id=3", false),
        (gap, "INSERT INTO customer VALUES (6,'q',99)", true),
        (gap, "INSERT INTO customer VALUES (8,'q',99)", true),
        (gap, "INSERT INTO customer VALUES (9,'q',99)", false),
        (by_name, "UPDATE customer SET bal=99 WHERE id=2", true),
        (by_name, "INSERT INTO customer VALUES (8,'b',99)", true),
        (by_name, "INSERT INTO customer VALUES (8,'ba',99)", false),
        (empty, "INSERT INTO customer VALUES (8,'m',99)", true),
        (empty, "INSERT INTO customer VALUES (8,'ma',99)", false),
        (change, "UPDATE customer SET last='b' WHERE id=3", true),
        (change, "UPDATE customer SET last='ba' WHERE id=3", false),
    ] {
        let db = open(&SimVfs::new());
        customers(&db);
        let mut a = db.connect();
        let mut b = db.connect();
        a.execute("BEGIN").unwrap();
        b.execute("BEGIN").unwrap();
        match a.execute(first).unwrap() {
            Output::Rows(r) => assert_eq!(r.rows, ints(&[20])),
            Output::Affected(n) => assert_eq!(n, u64::from(first == change)),
            Output::Ok => panic!("missing result for {first}"),
        }
        for i in 0..128 {
            if i == 64 {
                b.execute(competing).unwrap();
                b.execute("COMMIT").unwrap();
            }
            assert_eq!(rows(&mut a, "SELECT id FROM customer WHERE last='c'"), ints(&[4]));
            assert!(rows(&mut a, "SELECT id FROM customer WHERE id BETWEEN 10 AND 12").is_empty());
            assert!(rows(&mut a, "SELECT id FROM customer WHERE last='z'").is_empty());
            assert_eq!(rows(&mut a, "SELECT bal FROM customer WHERE id=1"), ints(&[10]));
        }
        a.execute("UPDATE customer SET bal=11 WHERE id=1").unwrap();
        let expected = if conflict { Err(Error::Conflict) } else { Ok(Output::Ok) };
        assert_eq!(a.execute("COMMIT"), expected, "{first} vs {competing}");
        assert_eq!(rows(&mut b, "SELECT bal FROM customer WHERE id=1"), ints(&[if conflict { 10 } else { 11 }]));
        if first == change {
            assert_eq!(rows(&mut b, "SELECT bal FROM customer WHERE id=2"), ints(&[if conflict { 20 } else { 21 }]));
        }
    }
}

/// Three aliases but only two catalog ids. An order change must move the
/// entire column range of each alias, including columns used only in ON.
#[test]
fn scalar_count_join_orders_match_sqlite() {
    use std::sync::atomic::{AtomicU32, Ordering::SeqCst};

    // Observe the first execution scan so a permanent fallback to FROM
    // order cannot accidentally pass all the result comparisons.
    #[derive(Debug, Default)]
    struct First(AtomicU32);
    impl clank::ScanPolicy for First {
        fn window_pages(&self, table: u32, cap: usize) -> usize {
            let _ = self.0.compare_exchange(0, table, SeqCst, SeqCst);
            cap
        }
    }

    let first = Arc::new(First::default());
    let db = Database::open_with(
        Arc::new(SimVfs::new()),
        Options { scan_policy: Some(first.clone()), ..Options::default() },
    )
    .unwrap();
    let mut c = db.connect();
    let sqlite = rusqlite::Connection::open_in_memory().unwrap();
    let mut people = Vec::new();
    let mut links = Vec::new();
    for i in 0..256 {
        let code = match i % 13 {
            1 => "NULL".to_owned(),
            5 => (2000 + i).to_string(),
            _ => ((17 * i + 1) % 256).to_string(),
        };
        let target = match i % 11 {
            7 => "NULL".to_owned(),
            8 => (1000 + i).to_string(),
            _ => i.to_string(),
        };
        let score = if i % 7 == 3 { "NULL".to_owned() } else { (i % 19).to_string() };
        people.push(format!("({i},{code},'g{}',{score},{})", i % 3, i % 7));
        links.push(format!("({i},{target},{})", i % 5));
    }
    let setup = format!(
        "CREATE TABLE person(id INTEGER PRIMARY KEY, code INTEGER, label TEXT, score INTEGER, region INTEGER);
         CREATE TABLE link(id INTEGER PRIMARY KEY, target INTEGER, flag INTEGER);
         INSERT INTO person VALUES {};
         INSERT INTO link VALUES {};
         CREATE UNIQUE INDEX uc ON person(code);
         CREATE UNIQUE INDEX ut ON link(target)",
        people.join(","),
        links.join(",")
    );
    c.execute(&setup).unwrap();
    sqlite.execute_batch(&setup).unwrap();
    let mut seed = |table: &str| {
        first.0.store(0, SeqCst);
        assert_eq!(rows(&mut c, &format!("SELECT id FROM {table} WHERE id=0")), ints(&[0]));
        first.0.load(SeqCst)
    };
    let person = seed("person");
    let link = seed("link");
    assert_ne!(person, link);
    let mut compare = |sql: &str, n: i64| {
        let expected: i64 = sqlite.query_row(sql, [n], |r| r.get(0)).unwrap();
        first.0.store(0, SeqCst);
        let got = c.query(sql, &[int(n)]).unwrap().rows;
        assert_eq!(got, ints(&[expected]), "{sql} n={n}");
        (expected, first.0.load(SeqCst))
    };
    // Move the same predicates between ON and WHERE. The last two
    // spellings also have disconnected prefixes in textual order.
    let mut baseline = None;
    for from in [
        "person a JOIN person b ON b.code=a.id AND b.label<>a.label JOIN link c ON c.target=b.id WHERE",
        "person b JOIN person a ON a.id=b.code JOIN link c ON b.id=c.target AND a.label<>b.label WHERE",
        "person b JOIN link c ON c.target=b.id JOIN person a ON a.id=b.code WHERE a.label<>b.label AND",
        "link c JOIN person b ON b.id=c.target JOIN person a ON b.code=a.id WHERE a.label<>b.label AND",
        "person a, link c, person b WHERE a.id=b.code AND b.id=c.target AND a.label<>b.label AND",
        "link c CROSS JOIN person a JOIN person b ON b.id=c.target AND a.id=b.code WHERE b.label<>a.label AND",
    ] {
        let sql = format!(
            "SELECT count(*) FROM {from} c.id<? AND (a.score>b.score OR b.score IS NULL)
            AND c.flag<=a.score AND (a.region<>b.region OR c.flag=1)"
        );
        let mut counts = vec![];
        for n in [8, 0, 256, 1, 77, 8] {
            let (count, scan) = compare(&sql, n);
            if n == 8 {
                assert_eq!(scan, link, "{sql}");
            }
            counts.push(count);
        }
        assert!(counts[0] > 0 && counts[2] > counts[0]);
        assert_eq!(baseline.get_or_insert_with(|| counts.clone()), &counts);
    }
    // Changing the consumer, join kind or predicate totality keeps the
    // original first input. Arithmetic is safe for these particular rows.
    for sql in [
        "SELECT count(a.score) FROM person a JOIN person b ON b.code=a.id JOIN link c ON c.target=b.id WHERE c.id<?",
        "SELECT count(*) FROM person a JOIN person b ON b.code=a.id LEFT JOIN link c ON c.target=b.id AND c.id<?",
        "SELECT count(*) FROM person a JOIN person b ON b.code=a.id JOIN link c ON c.target=b.id WHERE c.id<? AND b.score+1>0",
        "SELECT count(*) FROM person a JOIN person b ON b.code=a.id JOIN link c ON c.target=b.id WHERE c.id<? LIMIT 1",
    ] {
        assert_eq!(compare(sql,8).1,person,"{sql}");
    }
}
