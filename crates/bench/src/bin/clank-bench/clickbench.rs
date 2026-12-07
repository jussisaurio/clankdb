//! ClickBench on the first rows of `hits.csv`, as Turso runs it in its CI.
//!
//! SQLite runs ClickBench's SQLite schema and queries unchanged. ClankDB
//! runs the same queries on that schema with Date, TIMESTAMP, CHAR and
//! VARCHAR columns as TEXT (they hold the same text SQLite stores) and
//! without the composite primary key, which ClankDB does not support.
//! DuckDB runs ClickBench's DuckDB schema and queries, which differ from
//! SQLite's in Q19, Q28, Q29 and Q43 (date functions and string length).
//!
//! All three engines load the same values: the CSV's text fields as UTF-8
//! (invalid bytes replaced with U+FFFD), its integer fields as integers.
//! ClankDB and SQLite load with prepared multi-row INSERTs inside
//! transactions; DuckDB with its Appender.
//!
//! Each ClankDB result must equal SQLite's, row for row and in order,
//! except in the queries listed in `TIES`; see `compare`.
use crate::engine::{Conn, Kind, V};
use crate::workloads::insert_all;
use clank::Value;
use std::collections::BTreeMap;
use std::io::BufRead;

pub const SQLITE_CREATE: &str = include_str!("../../../clickbench/sqlite-create.sql");
pub const SQLITE_QUERIES: &str = include_str!("../../../clickbench/sqlite-queries.sql");
pub const DUCKDB_CREATE: &str = include_str!("../../../clickbench/duckdb-create.sql");
pub const DUCKDB_QUERIES: &str = include_str!("../../../clickbench/duckdb-queries.sql");

/// The queries ClankDB does not run yet (1-based), with what each needs.
pub const UNSUPPORTED: [(usize, &str); 15] = [
    (3, "AVG"),
    (4, "AVG"),
    (10, "AVG"),
    (19, "strftime"),
    (21, "LIKE"),
    (22, "LIKE"),
    (23, "LIKE"),
    (24, "LIKE"),
    (28, "AVG, length"),
    (29, "IIF, SUBSTR, INSTR, length"),
    (31, "AVG"),
    (32, "AVG"),
    (33, "AVG"),
    (40, "CASE"),
    (43, "strftime"),
];

/// A query whose answer is not unique on the first million rows: the
/// ORDER BY keys tie inside the LIMIT window or across its edges, or (Q18)
/// a LIMIT has no ORDER BY. Found by running each ORDER BY query of the
/// supported set without its LIMIT on SQLite; a tie whose rows are equal
/// (Q26, Q27) does not change the answer and is not listed. `compare`
/// says what a correct answer is.
pub struct Tie {
    pub q: usize,
    /// The 0-based columns of the ORDER BY keys in `keyed`'s result (or in
    /// the query's own result); empty when the query has no ORDER BY.
    pub keys: &'static [usize],
    /// For a query that orders by a column it does not return: the query
    /// with the key columns appended to its result.
    pub keyed: Option<&'static str>,
}

const fn tie(q: usize, keys: &'static [usize]) -> Tie {
    Tie { q, keys, keyed: None }
}

pub const TIES: [Tie; 7] = [
    tie(11, &[1]),
    tie(12, &[2]),
    tie(18, &[]),
    Tie {
        q: 25,
        keys: &[1],
        keyed: Some("SELECT SearchPhrase, EventTime FROM hits WHERE SearchPhrase <> '' ORDER BY EventTime LIMIT 10;"),
    },
    tie(36, &[4]),
    tie(39, &[1]),
    tie(41, &[2]),
];

pub fn tie_of(q: usize) -> Option<&'static Tie> {
    TIES.iter().find(|t| t.q == q)
}

/// The SQLite query whose whole result `compare` needs for query `q`
/// (its keyed form, without LIMIT and OFFSET), if `q` is in `TIES`.
pub fn full_query(q: usize, sql: &str) -> Option<String> {
    tie_of(q).map(|t| unlimited(t.keyed.unwrap_or(sql)))
}

pub fn queries(kind: Kind) -> Vec<&'static str> {
    let text = if kind == Kind::Duckdb { DUCKDB_QUERIES } else { SQLITE_QUERIES };
    text.lines().filter(|l| !l.trim().is_empty()).collect()
}

/// One column of the `hits` table.
pub struct Col {
    pub name: String,
    pub ty: String,
}

impl Col {
    pub fn int(&self) -> bool {
        matches!(self.ty.as_str(), "BIGINT" | "INTEGER" | "SMALLINT")
    }
}

/// The columns of SQLite's `hits` schema, in order.
pub fn columns() -> Vec<Col> {
    SQLITE_CREATE
        .lines()
        .filter_map(|l| {
            let mut w = l.split_whitespace();
            let (name, ty) = (w.next()?, w.next()?);
            (w.next() == Some("NOT")).then(|| Col { name: name.to_string(), ty: ty.trim_end_matches(',').to_string() })
        })
        .collect()
}

/// The ClankDB schema: SQLite's, with Date, TIMESTAMP, CHAR and VARCHAR
/// as TEXT and no primary key.
pub fn clank_create() -> String {
    let cols: Vec<String> = columns()
        .iter()
        .map(|c| format!("{} {} NOT NULL", c.name, if c.int() { c.ty.as_str() } else { "TEXT" }))
        .collect();
    format!("CREATE TABLE hits ({})", cols.join(", "))
}

/// Reads CSV records: fields separated by commas, quoted with `"` when
/// they hold a comma, quote or line break, a quote inside written `""`.
/// A record cut short by the end of the input is dropped.
pub struct Csv<R> {
    input: R,
    line: Vec<u8>,
}

impl<R: BufRead> Csv<R> {
    pub fn new(input: R) -> Csv<R> {
        Csv { input, line: Vec::new() }
    }

    /// The next record's fields, or `None` at the end.
    pub fn record(&mut self) -> Option<Vec<Vec<u8>>> {
        let mut fields = Vec::new();
        let mut field = Vec::new();
        let mut quoted = false;
        loop {
            self.line.clear();
            if self.input.read_until(b'\n', &mut self.line).expect("read the CSV") == 0 {
                return None;
            }
            let mut i = 0;
            let bytes = &self.line;
            while i < bytes.len() {
                let b = bytes[i];
                if quoted {
                    if b == b'"' {
                        if bytes.get(i + 1) == Some(&b'"') {
                            field.push(b'"');
                            i += 1;
                        } else {
                            quoted = false;
                        }
                    } else {
                        field.push(b);
                    }
                } else if b == b'"' {
                    quoted = true;
                } else if b == b',' {
                    fields.push(std::mem::take(&mut field));
                } else if b == b'\n' || (b == b'\r' && bytes.get(i + 1) == Some(&b'\n')) {
                    break;
                } else {
                    field.push(b);
                }
                i += 1;
            }
            if !quoted {
                fields.push(field);
                return Some(fields);
            }
        }
    }
}

/// The rows of the CSV as values of `cols`.
pub fn rows<'a, R: BufRead + 'a>(input: R, cols: &'a [Col], limit: usize) -> impl Iterator<Item = Vec<Value>> + 'a {
    let mut csv = Csv::new(input);
    let mut n = 0;
    std::iter::from_fn(move || {
        if n == limit {
            return None;
        }
        let rec = csv.record()?;
        n += 1;
        assert_eq!(rec.len(), cols.len(), "CSV record {n} has {} fields, the schema {}", rec.len(), cols.len());
        Some(
            rec.into_iter()
                .zip(cols)
                .map(|(f, c)| {
                    if c.int() {
                        let s = std::str::from_utf8(&f).ok();
                        Value::Int(s.and_then(|s| s.parse().ok()).unwrap_or_else(|| {
                            panic!("CSV record {n}: {} is not an integer: {:?}", c.name, String::from_utf8_lossy(&f))
                        }))
                    } else {
                        Value::Text(String::from_utf8_lossy(&f).into_owned().into_bytes())
                    }
                })
                .collect(),
        )
    })
}

/// Create `hits` in this engine's dialect and load the rows into it;
/// the number of rows.
pub fn load(c: &mut dyn Conn, kind: Kind, rows: &mut dyn Iterator<Item = Vec<Value>>) -> usize {
    let ddl = match kind {
        Kind::Clank => clank_create(),
        Kind::Sqlite => SQLITE_CREATE.to_string(),
        Kind::Duckdb => DUCKDB_CREATE.to_string(),
    };
    c.exec(&ddl, &[]).unwrap_or_else(|e| panic!("create hits: {e}"));
    // 100 rows of 105 parameters per INSERT; a commit every 10 000 rows.
    let mut n = 0;
    insert_all(c, "hits", 105, 100, 10_000, &mut rows.inspect(|_| n += 1));
    n
}

/// The query without its LIMIT and OFFSET.
pub fn unlimited(sql: &str) -> String {
    let sql = sql.trim_end().trim_end_matches(';');
    match sql.rfind(" LIMIT ") {
        Some(i) => sql[..i].to_string(),
        None => sql.to_string(),
    }
}

/// The OFFSET of the query (0 without one).
fn offset(sql: &str) -> usize {
    let sql = sql.trim_end().trim_end_matches(';');
    sql.rfind(" OFFSET ").and_then(|i| sql[i + 8..].trim().parse().ok()).unwrap_or(0)
}

fn multiset(rows: &[Vec<V>]) -> BTreeMap<String, usize> {
    let mut m = BTreeMap::new();
    for r in rows {
        *m.entry(format!("{r:?}")).or_default() += 1;
    }
    m
}

fn sub_multiset(a: &BTreeMap<String, usize>, b: &BTreeMap<String, usize>) -> bool {
    a.iter().all(|(k, n)| b.get(k).is_some_and(|m| n <= m))
}

/// How a ClankDB result matched SQLite's.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Verdict {
    /// Equal row for row, in order.
    Exact,
    /// Equal under the tie rule of `compare`.
    Ties,
    Mismatch,
}

/// Compare ClankDB's result `got` of query `q` (1-based) with SQLite's
/// `want`. Exact equality, in order, unless `q` is in `TIES`. For those,
/// `full` is SQLite's whole result of `full_query` (all rows, in its
/// order), and with K the tie's key columns:
///
/// * With ORDER BY: let W be the rows of `full` that `sql`'s LIMIT and
///   OFFSET select. `got` has as many rows as `want` and as W. Split W into
///   maximal runs of rows with equal K. A run that touches an edge of W
///   where rows were cut (the first row when there is an OFFSET; the last
///   row when `full` has more rows after W) may be answered by any rows of
///   `full` with that K: `got`'s rows at the run's positions must be a
///   sub-multiset of them. Every other run must be answered by the same
///   multiset of rows. Rows of a keyed query count without their key
///   columns.
/// * Without ORDER BY (Q18): `got` has as many rows as `want`, and they
///   are a sub-multiset of `full`.
pub fn compare(q: usize, sql: &str, got: &[Vec<V>], want: &[Vec<V>], full: Option<&[Vec<V>]>) -> Verdict {
    if got == want {
        return Verdict::Exact;
    }
    let (Some(t), Some(full)) = (tie_of(q), full) else { return Verdict::Mismatch };
    if got.len() != want.len() {
        return Verdict::Mismatch;
    }
    if t.keys.is_empty() {
        return if sub_multiset(&multiset(got), &multiset(full)) { Verdict::Ties } else { Verdict::Mismatch };
    }
    // The result's own columns: a keyed query's rows without the keys.
    let width = got.first().map_or(0, Vec::len);
    let row = |r: &Vec<V>| r.iter().take(width).cloned().collect::<Vec<V>>();
    let key = |r: &Vec<V>| t.keys.iter().map(|&k| r.get(k).cloned()).collect::<Vec<Option<V>>>();
    let skip = offset(sql).min(full.len());
    let w = &full[skip..(skip + got.len()).min(full.len())];
    if w.len() != got.len() {
        return Verdict::Mismatch;
    }
    let more_after = full.len() > skip + w.len();
    let mut a = 0;
    while a < w.len() {
        let k = key(&w[a]);
        let mut b = a + 1;
        while b < w.len() && key(&w[b]) == k {
            b += 1;
        }
        let answer = multiset(&got[a..b]);
        let ok = if (a == 0 && skip > 0) || (b == w.len() && more_after) {
            let pool: Vec<Vec<V>> = full.iter().filter(|r| key(r) == k).map(row).collect();
            sub_multiset(&answer, &multiset(&pool))
        } else {
            answer == multiset(&w[a..b].iter().map(row).collect::<Vec<_>>())
        };
        if !ok {
            return Verdict::Mismatch;
        }
        a = b;
    }
    Verdict::Ties
}
