//! Compare bulk UNIQUE builds with SQLite, including keys spanning two leaves.
use clank::vfs::SimVfs;
use clank::{Database, Error, Options, Value};
use clank_store::{LEAF_MAX, LEAF_TARGET};
use std::sync::Arc;

const BUILD: &str = "CREATE UNIQUE INDEX ux ON t(a,b)";

#[test]
fn unique_build_matches_sqlite_at_leaf_boundaries() {
    let db = Database::open_with(Arc::new(SimVfs::new()), Options::default()).unwrap();
    let mut c = db.connect();
    let sqlite = rusqlite::Connection::open_in_memory().unwrap();
    for sql in ["CREATE TABLE t(p TEXT, id INTEGER, a INTEGER, b TEXT, PRIMARY KEY(p,id))", "BEGIN"] {
        c.execute(sql).unwrap();
        sqlite.execute(sql, []).unwrap();
    }

    // id is the zero-based rank in (a,b) order outside the initial NULL
    // groups. Vary the primary suffix independently of that order.
    let n = 2 * LEAF_MAX;
    for rank in 0..n {
        let id = rank as i64;
        let p = [vec![0, 0xff], vec![b'x'; rank * 17 % 31]].concat();
        let (a, b) = match rank {
            0..=1 => (None, None),
            2..=3 => (None, Some(vec![0, 0xff])),
            4..=5 => (Some(-1), None),
            _ => (Some(id / 4), Some(vec![0, 0xff, 0, (rank % 4) as u8])),
        };
        // SQLite's CAST preserves arbitrary bytes as TEXT, bypassing Rust UTF-8 conversion.
        sqlite
            .execute("INSERT INTO t VALUES (CAST(? AS TEXT), ?, ?, CAST(? AS TEXT))", rusqlite::params![p, id, a, b])
            .unwrap();
        c.execute_with(
            "INSERT INTO t VALUES (?,?,?,?)",
            &[Value::Text(p), id.into(), a.into(), b.map(Value::Text).into()],
        )
        .unwrap();
    }
    c.execute("COMMIT").unwrap();
    sqlite.execute("COMMIT", []).unwrap();

    // The extra primary key sorts last. Its index entry immediately follows
    // the original, straddling a split when rank + 1 is a leaf boundary.
    for rank in [6, LEAF_TARGET - 1, LEAF_MAX - 1, n - 1] {
        let duplicate = format!("INSERT INTO t SELECT 'z', -1, a, b FROM t WHERE id = {rank}");
        assert_eq!(sqlite.execute(&duplicate, []).unwrap(), 1);
        c.execute(&duplicate).unwrap();
        assert_eq!(
            sqlite.execute(BUILD, []).unwrap_err().sqlite_error_code(),
            Some(rusqlite::ErrorCode::ConstraintViolation)
        );
        assert!(matches!(c.execute(BUILD), Err(Error::Constraint(_))), "rank {rank}");

        // A fresh connection can still insert a third copy. A leaked index
        // would also prevent the next build from reusing its name.
        let third = format!("INSERT INTO t SELECT 'z', -2, a, b FROM t WHERE id = {rank}");
        assert_eq!(sqlite.execute(&third, []).unwrap(), 1);
        db.connect().execute(&third).unwrap();
        let query = format!("SELECT id FROM t WHERE a = {} ORDER BY id", rank / 4);
        let expected = sqlite
            .prepare(&query)
            .unwrap()
            .query_map([], |row| row.get::<_, i64>(0))
            .unwrap()
            .map(|id| vec![Value::Int(id.unwrap())])
            .collect::<Vec<_>>();
        assert_eq!(db.connect().query(&query, &[]).unwrap().rows, expected);
        let delete = "DELETE FROM t WHERE id < 0";
        c.execute(delete).unwrap();
        sqlite.execute(delete, []).unwrap();
    }

    sqlite.execute(BUILD, []).unwrap();
    c.execute(BUILD).unwrap();
    for rank in [0, 2, 4, 6, LEAF_TARGET - 1, LEAF_MAX - 1, n - 1] {
        let sql = format!("INSERT INTO t SELECT 'new', {rank}, a, b FROM t WHERE id = {rank}");
        let accepted = match c.execute(&sql) {
            Ok(_) => true,
            Err(Error::Constraint(_)) => false,
            Err(e) => panic!("{sql}: {e:?}"),
        };
        let expected = match sqlite.execute(&sql, []) {
            Ok(1) => true,
            Err(e) if e.sqlite_error_code() == Some(rusqlite::ErrorCode::ConstraintViolation) => false,
            other => panic!("{sql}: {other:?}"),
        };
        assert_eq!(accepted, expected, "{sql}");
    }
}
