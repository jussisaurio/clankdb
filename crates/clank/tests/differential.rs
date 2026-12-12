//! Differential testing against SQLite.
//!
//! Random data, random DML and random queries over the supported subset are
//! run on ClankDB and on SQLite; results must agree. The generator avoids
//! the documented semantic differences:
//! * SQLite's type affinity (ClankDB is strictly typed): no mixed-type
//!   comparisons, arithmetic or stores;
//! * division/modulo by zero (SQLite yields NULL, ClankDB errors);
//! * booleans (SQLite has none): ClankDB booleans are compared as 0/1;
//! * ambiguous names: join queries qualify every column;
//! * row order: unordered results are compared as multisets, and every
//!   ORDER BY ends in columns that identify an output row;
//! * key changes in UPDATE (SQLite checks uniqueness row by row, ClankDB on
//!   the final state) and auto row ids after deletes.
//!
//! Some queries take their constants as `?N` parameters. Each runs a few
//! times with new values: the later runs use the cached plan.
//!
//! `writes_depend_only_on_recorded_reads` runs the same statements, grouped
//! into transactions, to test the read-set hypothesis of the
//! serializability theorem on the running code.
#![expect(clippy::disallowed_methods, reason = "test driver")]
use clank::commit::{CommitJob, Ddl};
use clank::pages::PageCache;
use clank::state::{apply_parts, Backend, DbState};
use clank::txn::{key_cmp, merge_ranges, KeySource, RowIds, Txn};
use clank::vfs::{SimRng, SimVfs, Vfs};
use clank::{ColType, Database, MemLimits, Options, Output, TableDef, Value};
use clank_spec::{Key, KeyOp, KeyRange};
use clank_state::Indexed;
use clank_wal::{LogOp, RecordPart};
use rusqlite::types::ValueRef;
use std::cell::RefCell;
use std::cmp::Ordering;
use std::collections::{BTreeSet, VecDeque};
use std::sync::Arc;

/// The columns a generated expression may use, and the FROM clause they
/// come from.
#[derive(Clone)]
struct Cols {
    from: &'static str,
    ints: &'static [&'static str],
    texts: &'static [&'static str],
    /// Integer primary-key columns (for key-range predicates).
    keys: &'static [&'static str],
    /// Columns that together identify an output row: a sort tail that
    /// makes ORDER BY a total order.
    unique: &'static [&'static str],
    stars: &'static [&'static str],
}

const T: Cols =
    Cols { from: "t", ints: &["id", "a", "b", "a", "b"], texts: &["s"], keys: &["id"], unique: &["id"], stars: &["*"] };

const U: Cols =
    Cols { from: "u", ints: &["id", "tid", "c", "c"], texts: &["s"], keys: &["id"], unique: &["id"], stars: &["*"] };

/// Indexes of `t` and `u`, for the odd seeds: a query that fixes the
/// columns of one reads through it.
const INDEXES: [&str; 4] = [
    "CREATE INDEX t_a ON t (a)",
    "CREATE INDEX t_sb ON t (s, b)",
    "CREATE INDEX u_tid ON u (tid)",
    "CREATE INDEX u_cs ON u (c, s)",
];

const TU_INTS: &[&str] = &["t.id", "t.a", "t.b", "u.tid", "u.c", "t.a", "u.c"];
const TU_TEXTS: &[&str] = &["t.s", "u.s"];
const TU_KEYS: &[&str] = &["t.id", "u.id"];
const TU_STARS: &[&str] = &["*", "t.*", "u.*"];

/// Two-table FROM forms over `t` and `u`: inner, LEFT and comma joins, with
/// equi keys, non-unique keys, ON conjuncts on one side only (pushdown into
/// the right input of a LEFT JOIN, or a residual that must not filter the
/// left input) and non-equi residuals.
const TU_FROMS: &[&str] = &[
    "t JOIN u ON t.id = u.tid",
    "t LEFT JOIN u ON t.id = u.tid",
    "t INNER JOIN u ON u.tid = t.id",
    "t JOIN u ON t.a = u.c",
    "t LEFT JOIN u ON t.a = u.c",
    "t LEFT JOIN u ON t.a = u.c AND u.c > 0",
    "t LEFT JOIN u ON t.id = u.tid AND t.a > 0",
    "t LEFT JOIN u ON u.tid = t.id AND u.s IS NOT NULL AND t.b < u.c",
    "t JOIN u ON t.id < u.tid + 3 AND t.b = u.c",
    "t LEFT JOIN u ON t.b - u.c > 10",
    "t JOIN u ON t.a = u.c AND t.b = u.tid",
    "t, u",
    "t CROSS JOIN u",
];

fn tu(from: &'static str) -> Cols {
    Cols { from, ints: TU_INTS, texts: TU_TEXTS, keys: TU_KEYS, unique: &["t.id", "u.id"], stars: TU_STARS }
}

const OTHER_JOINS: &[Cols] = &[
    Cols {
        from: "u LEFT JOIN t ON u.tid = t.id",
        ints: TU_INTS,
        texts: TU_TEXTS,
        keys: TU_KEYS,
        unique: &["u.id", "t.id"],
        stars: TU_STARS,
    },
    Cols {
        from: "t AS x JOIN t AS y ON x.a = y.b",
        ints: &["x.id", "x.a", "x.b", "y.id", "y.a", "y.b"],
        texts: &["x.s", "y.s"],
        keys: &["x.id", "y.id"],
        unique: &["x.id", "y.id"],
        stars: &["*", "x.*", "y.*"],
    },
    Cols {
        from: "t AS x LEFT JOIN t AS y ON y.id = x.a",
        ints: &["x.id", "x.a", "x.b", "y.id", "y.a", "y.b"],
        texts: &["x.s", "y.s"],
        keys: &["x.id", "y.id"],
        unique: &["x.id", "y.id"],
        stars: &["*", "x.*", "y.*"],
    },
    Cols {
        from: "t JOIN u ON t.id = u.tid LEFT JOIN t AS t2 ON t2.id = u.c",
        ints: &["t.id", "t.a", "u.tid", "u.c", "t2.id", "t2.b"],
        texts: &["t.s", "u.s", "t2.s"],
        keys: &["t.id", "u.id", "t2.id"],
        unique: &["t.id", "u.id", "t2.id"],
        stars: &["*", "t2.*", "u.*"],
    },
    Cols {
        from: "t LEFT JOIN u ON t.id = u.tid JOIN t AS t2 ON t2.a = u.c OR t2.a IS NULL",
        ints: &["t.id", "t.a", "u.tid", "u.c", "t2.id", "t2.b"],
        texts: &["t.s", "u.s", "t2.s"],
        keys: &["t.id", "u.id", "t2.id"],
        unique: &["t.id", "u.id", "t2.id"],
        stars: &["*", "t.*", "u.*"],
    },
];

/// The kind of value a `?` parameter takes.
#[derive(Clone, Copy)]
enum P {
    /// An integer in -50..=50 (as `int_lit`).
    Small,
    /// A text (as `text_lit`).
    Text,
    /// An integer in 0..k.
    Below(u64),
}

struct G {
    rng: SimRng,
    cols: Cols,
    /// When set, constants become `?` parameters, and their kinds go here.
    params: Option<Vec<P>>,
    /// Whether `t` and `u` have the `INDEXES`: then some predicates fix
    /// the columns of one.
    ix: bool,
}

impl G {
    fn n(&mut self, k: u64) -> u64 {
        self.rng.below(k)
    }
    fn col(&mut self, v: &'static [&'static str]) -> &'static str {
        v[self.n(v.len() as u64) as usize]
    }
    fn int_col(&mut self) -> &'static str {
        self.col(self.cols.ints)
    }
    fn text_col(&mut self) -> &'static str {
        self.col(self.cols.texts)
    }
    fn pick<'a>(&mut self, v: &[&'a str]) -> &'a str {
        v[self.n(v.len() as u64) as usize]
    }
    fn small(&mut self) -> i64 {
        self.n(101) as i64 - 50
    }
    fn text(&mut self) -> &'static str {
        self.pick(&["", "a", "ab", "abc", "b", "ba", "zz", "Q", "a b"])
    }
    /// A parameter of kind `p`, if constants are parameters. It is numbered
    /// (`?N`): the clauses are not made in the order of the text.
    fn param(&mut self, p: P) -> Option<String> {
        self.params.as_mut().map(|ps| {
            ps.push(p);
            format!("?{}", ps.len())
        })
    }
    fn int_lit(&mut self) -> String {
        if let Some(q) = self.param(P::Small) {
            return q;
        }
        let v = self.small();
        if v < 0 {
            format!("({v})")
        } else {
            v.to_string()
        }
    }
    fn text_lit(&mut self) -> String {
        if let Some(q) = self.param(P::Text) {
            return q;
        }
        format!("'{}'", self.text())
    }
    /// An integer in 0..k.
    fn below_lit(&mut self, k: u64) -> String {
        match self.param(P::Below(k)) {
            Some(q) => q,
            None => self.n(k).to_string(),
        }
    }
    /// A value for a parameter of kind `p`.
    fn value(&mut self, p: P) -> Value {
        match p {
            P::Small => self.small().into(),
            P::Text => self.text().into(),
            P::Below(k) => (self.n(k) as i64).into(),
        }
    }

    /// Integer-valued expression (may be NULL).
    fn int_expr(&mut self, depth: u32) -> String {
        if depth == 0 {
            return match self.n(10) {
                0..=5 => self.int_col().to_string(),
                6 => "NULL".into(),
                _ => self.int_lit(),
            };
        }
        match self.n(9) {
            0 => format!("({} + {})", self.int_expr(depth - 1), self.int_expr(depth - 1)),
            1 => format!("({} - {})", self.int_expr(depth - 1), self.int_expr(depth - 1)),
            2 => format!("({} * {})", self.int_expr(depth - 1), self.int_expr(depth - 1)),
            3 => {
                let d = 1 + self.n(9) as i64;
                let d = if self.n(2) == 0 { d } else { -d };
                let op = self.pick(&["/", "%"]);
                format!("({} {op} ({d}))", self.int_expr(depth - 1))
            },
            4 => format!("(-{})", self.int_expr(depth - 1)),
            _ => self.int_expr(0),
        }
    }

    fn text_expr(&mut self) -> String {
        match self.n(5) {
            0 | 1 => self.text_col().into(),
            2 => self.text_lit(),
            3 => format!("({} || {})", self.text_col(), self.text_lit()),
            _ => "NULL".into(),
        }
    }

    fn cmp(&mut self) -> &'static str {
        self.pick(&["=", "<>", "<", "<=", ">", ">="])
    }

    fn pred(&mut self, depth: u32) -> String {
        let leaf = |g: &mut G| -> String {
            match g.n(9) {
                0..=2 => {
                    let op = g.cmp();
                    format!("{} {op} {}", g.int_expr(1), g.int_expr(1))
                },
                3 => {
                    let op = g.cmp();
                    format!("{} {op} {}", g.text_expr(), g.text_lit())
                },
                4 => {
                    let c = if g.n(3) == 0 { g.text_col() } else { g.int_col() };
                    format!("{c} IS {}NULL", g.pick(&["", "NOT "]))
                },
                5 if g.params.is_some() => {
                    let k = g.col(g.cols.keys);
                    format!("{k} BETWEEN {} AND {}", g.below_lit(80), g.below_lit(110))
                },
                5 => {
                    let lo = g.n(80) as i64;
                    format!("{} BETWEEN {lo} AND {}", g.col(g.cols.keys), lo + g.n(30) as i64)
                },
                6 => format!("{} {} {}", g.col(g.cols.keys), g.cmp(), g.below_lit(80)),
                7 => format!("{} IN ({}, {}, {})", g.int_col(), g.int_lit(), g.int_lit(), g.int_lit()),
                _ if g.ix && g.cols.from == "t" => match g.n(2) {
                    0 => format!("a = {}", g.int_lit()),
                    _ => format!("(s = {} AND b = {})", g.text_lit(), g.int_lit()),
                },
                _ if g.ix && g.cols.from == "u" => match g.n(2) {
                    0 => format!("tid = {}", g.below_lit(100)),
                    _ => format!("(c = {} AND s = {})", g.int_lit(), g.text_lit()),
                },
                _ => format!("{} = {}", g.col(g.cols.keys), g.below_lit(80)),
            }
        };
        if depth == 0 {
            return leaf(self);
        }
        match self.n(6) {
            0 => format!("({} AND {})", self.pred(depth - 1), self.pred(depth - 1)),
            1 => format!("({} OR {})", self.pred(depth - 1), self.pred(depth - 1)),
            2 => format!("(NOT {})", self.pred(depth - 1)),
            _ => leaf(self),
        }
    }

    /// A random query: (SQL, whether the row order is determined).
    fn query(&mut self) -> (String, bool) {
        self.cols = match self.n(8) {
            0..=3 => T,
            4 => U,
            5 | 6 => tu(TU_FROMS[self.n(TU_FROMS.len() as u64) as usize]),
            _ => OTHER_JOINS[self.n(OTHER_JOINS.len() as u64) as usize].clone(),
        };
        let from = self.cols.from;
        let wh = if self.n(5) == 0 { String::new() } else { format!(" WHERE {}", self.pred(2)) };
        match self.n(10) {
            // Projection, possibly ordered by a unique key and limited.
            0..=3 => {
                let k = 1 + self.n(3);
                let items: Vec<String> = (0..k)
                    .map(|_| match self.n(5) {
                        0 => self.int_expr(2),
                        1 => self.text_expr(),
                        2 => self.pred(1),
                        3 => self.col(self.cols.stars).to_string(),
                        _ => self.int_col().to_string(),
                    })
                    .collect();
                let mut q = format!("SELECT {} FROM {from}{wh}", items.join(", "));
                let ordered = self.n(2) == 0;
                if ordered {
                    let first = match self.n(3) {
                        0 => self.text_col().to_string(),
                        1 => format!("{} + {}", self.int_col(), self.int_col()),
                        _ => self.int_col().to_string(),
                    };
                    let dir = self.pick(&["", " DESC", " ASC"]);
                    q += &format!(" ORDER BY {first}{dir}");
                    for u in self.cols.unique {
                        q += &format!(", {u}{}", self.pick(&["", " DESC"]));
                    }
                    q += &self.limit();
                }
                (q, ordered)
            },
            // DISTINCT over low-cardinality outputs, possibly ordered by
            // every output column (a total order on distinct rows).
            4 | 5 => {
                let k = 1 + self.n(3);
                let items: Vec<String> = (0..k)
                    .map(|_| match self.n(6) {
                        0 => format!("{} % 3", self.int_col()),
                        1 => self.text_col().to_string(),
                        2 => format!("{} IS NULL", self.int_col()),
                        3 => format!("{} > 0", self.int_col()),
                        4 => self.int_col().to_string(),
                        _ => self.col(self.cols.stars).to_string(),
                    })
                    .collect();
                let mut q = format!("SELECT DISTINCT {} FROM {from}{wh}", items.join(", "));
                let ordered = !items.iter().any(|i| i.ends_with('*')) && self.n(2) == 0;
                if ordered {
                    let ob: Vec<String> =
                        (1..=k).map(|i| format!("{i}{}", self.pick(&["", " DESC", " ASC"]))).collect();
                    q += &format!(" ORDER BY {}", ob.join(", "));
                    q += &self.limit();
                }
                (q, ordered)
            },
            // Global aggregate, possibly with HAVING.
            6 => {
                let aggs = self.aggs();
                let hv = if self.n(3) == 0 { format!(" HAVING {}", self.having(None)) } else { String::new() };
                (format!("SELECT {aggs} FROM {from}{wh}{hv}"), true)
            },
            // Grouped aggregate, possibly with HAVING.
            _ => {
                let g = match self.n(5) {
                    0 => self.int_col().to_string(),
                    1 => self.text_col().to_string(),
                    2 => format!("{} % 5", self.int_col()),
                    3 => format!("{} > 0", self.int_col()),
                    _ => format!("{} IS NULL", self.int_col()),
                };
                let aggs = self.aggs();
                let hv = if self.n(2) == 0 { format!(" HAVING {}", self.having(Some(&g))) } else { String::new() };
                let ordered = self.n(2) == 0;
                let ob = if ordered { " ORDER BY 1" } else { "" };
                (format!("SELECT {g}, {aggs} FROM {from}{wh} GROUP BY {g}{hv}{ob}"), ordered)
            },
        }
    }

    fn limit(&mut self) -> String {
        let mut q = String::new();
        if self.n(2) == 0 {
            q += &format!(" LIMIT {}", self.below_lit(20));
            if self.n(2) == 0 {
                q += &format!(" OFFSET {}", self.below_lit(10));
            }
        }
        q
    }

    /// A HAVING predicate: aggregates, and the group key `g` if any.
    fn having(&mut self, g: Option<&str>) -> String {
        let leaf = |s: &mut G| -> String {
            match s.n(if g.is_some() { 6 } else { 5 }) {
                0 => format!("count(*) > {}", s.below_lit(4)),
                1 => format!("sum({}) {} {}", s.int_col(), s.cmp(), s.int_lit()),
                2 => format!("max({}) {} {}", s.int_col(), s.cmp(), s.int_lit()),
                3 => format!("min({}) {} {}", s.text_col(), s.cmp(), s.text_lit()),
                4 => format!("count(DISTINCT {}) >= {}", s.int_col(), s.below_lit(3)),
                _ => format!("({}) IS NOT NULL", g.unwrap()),
            }
        };
        match self.n(4) {
            0 => format!("({} AND {})", leaf(self), leaf(self)),
            1 => format!("({} OR {})", leaf(self), leaf(self)),
            _ => leaf(self),
        }
    }

    fn aggs(&mut self) -> String {
        let k = 1 + self.n(3);
        (0..k)
            .map(|_| {
                let f = self.pick(&["count", "sum", "min", "max"]);
                match self.n(6) {
                    0 => "count(*)".to_string(),
                    1 => format!("{f}(DISTINCT {})", self.int_col()),
                    2 if f != "sum" => format!("{f}({})", self.text_col()),
                    _ => format!("{f}({})", self.int_expr(1)),
                }
            })
            .collect::<Vec<_>>()
            .join(", ")
    }

    /// A random DML statement and the table it changes.
    fn dml(&mut self) -> (String, &'static str) {
        let on_u = self.n(3) == 0;
        self.cols = if on_u { U } else { T };
        let tbl = self.cols.from;
        let sql = match self.n(6) {
            0..=2 => {
                let rows: Vec<String> = (0..1 + self.n(4))
                    .map(|_| {
                        let x = if self.n(6) == 0 { "NULL".into() } else { self.int_lit() };
                        let y = if self.n(6) == 0 {
                            "NULL".into()
                        } else if on_u {
                            // Mostly existing t ids, so joins match.
                            self.n(100).to_string()
                        } else {
                            self.int_lit()
                        };
                        let s = if self.n(6) == 0 { "NULL".into() } else { self.text_lit() };
                        if on_u {
                            format!("({}, {y}, {x}, {s})", self.n(100))
                        } else {
                            format!("({}, {x}, {y}, {s})", self.n(100))
                        }
                    })
                    .collect();
                format!("INSERT INTO {tbl} VALUES {}", rows.join(", "))
            },
            3 | 4 => {
                let set = match (on_u, self.n(4)) {
                    (false, 0) => format!("a = a + {}", self.int_lit()),
                    (false, 1) => "b = a - b".to_string(),
                    (false, 2) => format!("s = {}", self.text_lit()),
                    (false, _) => format!("a = b, b = {}", self.int_lit()),
                    (true, 0) => format!("c = c + {}", self.int_lit()),
                    (true, 1) => format!("tid = {}", self.n(100)),
                    (true, 2) => format!("s = {}", self.text_lit()),
                    (true, _) => "c = tid, tid = c".to_string(),
                };
                format!("UPDATE {tbl} SET {set} WHERE {}", self.pred(1))
            },
            _ => format!("DELETE FROM {tbl} WHERE {}", self.pred(1)),
        };
        (sql, tbl)
    }

    /// An INSERT that leaves keys to allocate: rows with a NULL key among
    /// rows with one, or no key column at all.
    fn keyless_insert(&mut self) -> String {
        let on_u = self.n(3) == 0;
        self.cols = if on_u { U } else { T };
        let tbl = self.cols.from;
        let named = self.n(2) == 0;
        let rows: Vec<String> = (0..1 + self.n(3))
            .map(|_| {
                let x = self.int_lit();
                let y = if on_u { self.n(100).to_string() } else { self.int_lit() };
                let s = self.text_lit();
                let id = if self.n(3) == 0 { self.n(100).to_string() } else { "NULL".into() };
                match (named, on_u) {
                    (true, _) => format!("({x}, {y}, {s})"),
                    (false, false) => format!("({id}, {x}, {y}, {s})"),
                    (false, true) => format!("({id}, {y}, {x}, {s})"),
                }
            })
            .collect();
        let cols = match (named, on_u) {
            (false, _) => "",
            (true, false) => " (a, b, s)",
            (true, true) => " (c, tid, s)",
        };
        format!("INSERT INTO {tbl}{cols} VALUES {}", rows.join(", "))
    }
}

fn norm_clank(v: &Value) -> Value {
    match v {
        Value::Bool(b) => Value::Int(*b as i64),
        other => other.clone(),
    }
}

fn sqlite_rows(c: &rusqlite::Connection, sql: &str) -> rusqlite::Result<Vec<Vec<Value>>> {
    sqlite_rows_with(c, sql, &[])
}

fn sqlite_rows_with(c: &rusqlite::Connection, sql: &str, params: &[Value]) -> rusqlite::Result<Vec<Vec<Value>>> {
    use rusqlite::types::Value as V;
    let params = params.iter().map(|v| match v {
        Value::Null => V::Null,
        Value::Int(i) => V::Integer(*i),
        Value::Text(t) => V::Text(String::from_utf8(t.clone()).unwrap()),
        other => panic!("unexpected parameter {other:?}"),
    });
    let mut st = c.prepare(sql)?;
    let n = st.column_count();
    let mut rows = st.query(rusqlite::params_from_iter(params))?;
    let mut out = Vec::new();
    while let Some(r) = rows.next()? {
        let mut row = Vec::with_capacity(n);
        for i in 0..n {
            row.push(match r.get_ref(i)? {
                ValueRef::Null => Value::Null,
                ValueRef::Integer(x) => Value::Int(x),
                ValueRef::Text(t) => Value::Text(t.to_vec()),
                other => panic!("unexpected SQLite value {other:?} for {sql}"),
            });
        }
        out.push(row);
    }
    Ok(out)
}

fn sort(mut v: Vec<Vec<Value>>) -> Vec<Vec<Value>> {
    v.sort_by(|a, b| clank_exec::row_order(a, b));
    v
}

#[test]
fn agrees_with_sqlite() {
    let seeds: u64 = std::env::var("CLANK_DIFF_SEEDS").ok().and_then(|s| s.parse().ok()).unwrap_or(40);
    let (mut queries, mut errors_both, mut dmls, mut rows_seen) = (0u64, 0u64, 0u64, 0u64);
    let (mut join_queries, mut join_rows) = (0u64, 0u64);
    let (mut param_runs, mut cached_runs) = (0u64, 0u64);
    for seed in 0..seeds {
        let mut g = G { rng: SimRng::new(seed * 7919 + 17), cols: T, params: None, ix: seed % 2 == 1 };
        // Parameterized queries come from their own generator, so `g` makes
        // the same statements as without them.
        let mut pg = G { rng: SimRng::new(seed * 7919 + 23), cols: T, params: None, ix: seed % 2 == 1 };
        // A buffer pool smaller than the data: leaves go through the page file.
        let opts = Options { pool_pages: (seed % 3) as usize, ..Options::default() };
        let db = Database::open_with(Arc::new(SimVfs::new()) as Arc<dyn Vfs>, opts).unwrap();
        let mut c = db.connect();
        let lite = rusqlite::Connection::open_in_memory().unwrap();
        for ddl in [
            "CREATE TABLE t (id INTEGER PRIMARY KEY, a INTEGER, b INTEGER, s TEXT)",
            "CREATE TABLE u (id INTEGER PRIMARY KEY, tid INTEGER, c INTEGER, s TEXT)",
        ] {
            c.execute(ddl).unwrap();
            lite.execute_batch(ddl).unwrap();
        }
        for step in 0..160 {
            // The odd seeds build indexes on the rows the first steps wrote.
            if seed % 2 == 1 && step == (seed % 4) * 30 {
                for ddl in INDEXES {
                    c.execute(ddl).unwrap();
                    lite.execute_batch(ddl).unwrap();
                }
            }
            let (sql, ordered, changed) = if step < 25 || g.n(3) == 0 {
                let (d, tbl) = g.dml();
                (d, true, Some(tbl))
            } else {
                let (q, o) = g.query();
                (q, o, None)
            };
            let ours = c.execute(&sql);
            if let Some(tbl) = changed {
                dmls += 1;
                let theirs = lite.execute_batch(&sql);
                assert_eq!(ours.is_ok(), theirs.is_ok(), "seed {seed} step {step}: {sql}\n{ours:?}\n{theirs:?}");
                let all = format!("SELECT * FROM {tbl} ORDER BY id");
                let mine = c.query(&all, &[]).unwrap().rows;
                assert_eq!(mine, sqlite_rows(&lite, &all).unwrap(), "seed {seed} step {step} after: {sql}");
            } else {
                let theirs = sqlite_rows(&lite, &sql);
                queries += 1;
                match (ours, theirs) {
                    (Ok(clank::Output::Rows(r)), Ok(t)) => {
                        let mine: Vec<Vec<Value>> =
                            r.rows.iter().map(|row| row.iter().map(norm_clank).collect()).collect();
                        rows_seen += t.len() as u64;
                        if sql.contains(" JOIN ") || sql.contains(", u") {
                            join_queries += 1;
                            join_rows += t.len() as u64;
                        }
                        let (mine, t) = if ordered { (mine, t) } else { (sort(mine), sort(t)) };
                        assert_eq!(mine, t, "seed {seed} step {step}: {sql}");
                    },
                    (Err(e), Err(t)) => {
                        errors_both += 1;
                        if std::env::var("CLANK_DIFF_SHOW_ERRORS").is_ok() {
                            eprintln!("both error: {sql}\n  clank:  {e:?}\n  sqlite: {t:?}");
                        }
                    },
                    (o, t) => panic!("seed {seed} step {step}: {sql}\nclank:  {o:?}\nsqlite: {t:?}"),
                }
            }
            // A parameterized query, run three times with new values. Binding
            // reads no value, so only the first run may plan.
            if step >= 25 && pg.n(4) == 0 {
                pg.params = Some(Vec::new());
                let (sql, ordered) = pg.query();
                let kinds = pg.params.take().unwrap();
                for run in 0..3 {
                    let params: Vec<Value> = kinds.iter().map(|&p| pg.value(p)).collect();
                    let built = c.plans_built();
                    let ours = c.query(&sql, &params);
                    if run > 0 {
                        assert_eq!(c.plans_built(), built, "seed {seed} step {step} planned again: {sql}");
                        cached_runs += u64::from(ours.is_ok());
                    }
                    param_runs += 1;
                    match (ours, sqlite_rows_with(&lite, &sql, &params)) {
                        (Ok(r), Ok(t)) => {
                            let mine: Vec<Vec<Value>> =
                                r.rows.iter().map(|row| row.iter().map(norm_clank).collect()).collect();
                            let (mine, t) = if ordered { (mine, t) } else { (sort(mine), sort(t)) };
                            assert_eq!(mine, t, "seed {seed} step {step} run {run}: {sql} {params:?}");
                        },
                        (Err(_), Err(_)) => errors_both += 1,
                        (o, t) => {
                            panic!("seed {seed} step {step} run {run}: {sql} {params:?}\nclank:  {o:?}\nsqlite: {t:?}")
                        },
                    }
                }
            }
        }
    }
    eprintln!(
        "differential: {queries} queries returning {rows_seen} rows ({errors_both} erroring in both), \
         {join_queries} join queries returning {join_rows} rows, {dmls} DML statements, \
         {param_runs} parameterized runs ({cached_runs} on a cached plan)"
    );
    assert!(queries > 0);
    assert!(cached_runs > 0);
}

/// Gives keys as the database's `RowIds` does, and keeps them.
struct Recording<'a> {
    ids: &'a RowIds,
    given: RefCell<Vec<i64>>,
}

impl KeySource for Recording<'_> {
    fn alloc(&self, table: u32, floor: i128, n: usize) -> clank::Result<i64> {
        let first = self.ids.alloc(table, floor, n)?;
        self.given.borrow_mut().push(first);
        Ok(first)
    }

    fn observe(&self, table: u32, key: i64) {
        self.ids.observe(table, key);
    }
}

/// Gives the keys of an earlier run again, in order.
struct Replay(RefCell<VecDeque<i64>>);

impl KeySource for Replay {
    fn alloc(&self, _: u32, _: i128, _: usize) -> clank::Result<i64> {
        self.0.borrow_mut().pop_front().ok_or_else(|| clank::Error::Constraint("no allocated key to give again".into()))
    }

    fn observe(&self, _: u32, _: i64) {}
}

/// One run of a transaction: each statement's result, the key ranges it
/// recorded as read (merged), and its commit job (none if it wrote nothing).
struct Run {
    outs: Vec<clank::Result<Output>>,
    reads: Vec<KeyRange>,
    job: Option<CommitJob>,
}

type Writes = Vec<(u32, Vec<(Key, Option<Vec<Value>>)>)>;

impl Run {
    fn writes(&self) -> Option<Writes> {
        let job = self.job.as_ref()?;
        Some(
            job.ops.iter().map(|(t, ops)| (*t, ops.iter().map(|o| (o.key.clone(), o.row.clone())).collect())).collect(),
        )
    }
}

/// Run `stmts` as one transaction on `snap`, with keys from `keys`. The
/// rows of an unordered query are sorted.
fn run_txn(snap: &Arc<DbState>, stmts: &[(String, bool)], keys: &dyn KeySource) -> Run {
    let mut txn = Txn::begin(snap.clone(), None, MemLimits::default());
    let mut built = 0;
    let outs = stmts
        .iter()
        .map(|(sql, ordered)| {
            let mut p = clank::sql::prepare(sql)?;
            assert_eq!(p.len(), 1, "{sql}");
            Ok(match clank::sql::exec_stmt(&mut txn, keys, &mut p[0], &[], &mut built)? {
                Output::Rows(mut r) if !ordered => {
                    r.rows = sort(r.rows);
                    Output::Rows(r)
                },
                out => out,
            })
        })
        .collect();
    let reads = merge_ranges(txn.reads().to_vec());
    let (reply, _) = std::sync::mpsc::sync_channel(1);
    Run { outs, reads, job: txn.into_job(reply) }
}

/// Apply a commit job to `s`, as the committer does.
fn apply_job(s: &mut DbState, job: CommitJob) {
    let mut parts = Vec::new();
    for d in job.ddl {
        parts.push(RecordPart::Op(match d {
            Ddl::Create(def) => LogOp::CreateTable(def),
            Ddl::Drop(table) => LogOp::DropTable { table },
        }));
    }
    for (table, ops) in job.ops {
        parts.push(RecordPart::Writes { table, ops });
    }
    apply_parts(s, &parts).unwrap();
    s.epoch += 1;
}

/// A row of `def` with key `key` and random other columns.
fn random_row(def: &TableDef, key: i64, rng: &mut SimRng) -> Vec<Value> {
    (0..def.cols.len())
        .map(|c| {
            if def.pk.as_slice() == [c as u32] {
                Value::Int(key)
            } else if rng.below(5) == 0 {
                Value::Null
            } else if def.cols[c].ty == ColType::Int {
                Value::Int(rng.below(101) as i64 - 50)
            } else {
                Value::Text(["a", "b", "ab", "zz"][rng.below(4) as usize].as_bytes().to_vec())
            }
        })
        .collect()
}

/// The integer keys `lo..=hi` that the range `r` of a table keyed by an
/// INTEGER PRIMARY KEY holds.
fn int_bounds(r: &KeyRange) -> (i64, i64) {
    let lo = r.lo.as_int().unwrap_or(i64::MIN);
    let hi = r.hi.as_ref().map_or(i64::MAX, |h| h.as_int().map_or(i64::MAX, |h| h.saturating_sub(1)));
    (lo, hi)
}

/// Whether the write `op` to the table `t` changes a key of one of its
/// indexes inside a range of `reads`.
fn in_index_reads(t: &Indexed<Backend>, op: &KeyOp, reads: &[KeyRange]) -> bool {
    let Some(Ok((_, ixo))) = t.apply(std::slice::from_ref(op)) else { return false };
    let read = |id: u32, k: &Key| {
        reads.iter().any(|r| {
            r.table == id
                && key_cmp(&r.lo, k) != Ordering::Greater
                && r.hi.as_ref().is_none_or(|h| key_cmp(k, h) == Ordering::Less)
        })
    };
    ixo.iter().any(|(id, ops)| ops.iter().any(|o| read(*id, &o.key)))
}

/// A copy of `s` that differs from it only outside `reads`: rows deleted,
/// changed or added next to each range, at the largest key, at random keys
/// and above every key, but none that changes a key of an index range in
/// `reads`. Returns the copy and the number of rows changed.
fn perturb(s: &DbState, reads: &[KeyRange], rng: &mut SimRng) -> (DbState, u64) {
    let mut out = s.clone();
    let mut changed = 0;
    for def in s.catalog.tables() {
        let tree = s.tree(def.id).unwrap();
        let indexed = s.tables.indexed(def.id).unwrap();
        let ranges: Vec<&KeyRange> = reads.iter().filter(|r| r.table == def.id).collect();
        let mut keys = BTreeSet::new();
        for r in &ranges {
            let (lo, hi) = int_bounds(r);
            keys.insert(lo.saturating_sub(1));
            keys.insert(hi.saturating_add(1));
        }
        keys.extend(tree.max_key().unwrap().and_then(|k| k.as_int()));
        for _ in 0..8 {
            keys.insert(rng.below(120) as i64 - 10);
        }
        keys.insert(200 + rng.below(1000) as i64);
        let mut ops = Vec::new();
        for k in keys {
            if ranges.iter().any(|r| {
                let (lo, hi) = int_bounds(r);
                lo <= k && k <= hi
            }) || rng.below(4) == 0
            {
                continue;
            }
            let row = if tree.get(&Key::int(k)).unwrap().is_some() && rng.below(2) == 0 {
                None
            } else {
                Some(random_row(def, k, rng))
            };
            let op = KeyOp { key: Key::int(k), row };
            if !in_index_reads(indexed, &op, reads) {
                ops.push(op);
            }
        }
        changed += ops.len() as u64;
        apply_parts(&mut out, &[RecordPart::Writes { table: def.id, ops }]).unwrap();
    }
    (out, changed)
}

/// The hypothesis of `theorem_serializable`, tested on the running code:
/// what a transaction writes, and what its statements return, depend only
/// on the key ranges it recorded as read and on the keys it was allocated.
/// Each transaction runs on a snapshot, then on two copies that differ
/// from it only outside the recorded ranges, with the same allocated keys.
/// The results and the writes must be equal. The statements are those of
/// `agrees_with_sqlite`, one to three per transaction, with INSERTs that
/// leave keys to allocate; each transaction's writes then apply.
#[test]
fn writes_depend_only_on_recorded_reads() {
    let seeds: u64 = std::env::var("CLANK_DIFF_SEEDS").ok().and_then(|s| s.parse().ok()).unwrap_or(40);
    let (mut txns, mut writing, mut allocating, mut changed) = (0u64, 0u64, 0u64, 0u64);
    for seed in 0..seeds {
        let mut g = G { rng: SimRng::new(seed * 7919 + 17), cols: T, params: None, ix: seed % 2 == 1 };
        let mut rng = SimRng::new(seed * 7919 + 29);
        let vfs = Arc::new(SimVfs::new()) as Arc<dyn Vfs>;
        let mut state = Arc::new(DbState::new(Arc::new(PageCache::open(&vfs, (seed % 3) as usize, false).unwrap())));
        let ids = RowIds::default();
        let tables = [
            "CREATE TABLE t (id INTEGER PRIMARY KEY, a INTEGER, b INTEGER, s TEXT)",
            "CREATE TABLE u (id INTEGER PRIMARY KEY, tid INTEGER, c INTEGER, s TEXT)",
        ];
        // The odd seeds index some columns.
        let ixs = if seed % 2 == 1 { INDEXES.as_slice() } else { &[] };
        let create: Vec<(String, bool)> = tables.iter().chain(ixs).map(|s| (s.to_string(), true)).collect();
        let job = run_txn(&state, &create, &ids).job.unwrap();
        apply_job(Arc::make_mut(&mut state), job);
        let mut step = 0;
        while step < 160 {
            let mut stmts = Vec::new();
            for _ in 0..1 + rng.below(3) {
                stmts.push(if step < 25 || g.n(3) == 0 { (g.dml().0, true) } else { g.query() });
                step += 1;
            }
            if rng.below(3) == 0 {
                let at = rng.below(stmts.len() as u64 + 1) as usize;
                stmts.insert(at, (g.keyless_insert(), true));
            }
            let rec = Recording { ids: &ids, given: RefCell::default() };
            let a = run_txn(&state, &stmts, &rec);
            let given = rec.given.into_inner();
            for _ in 0..2 {
                let (other, n) = perturb(&state, &a.reads, &mut rng);
                changed += n;
                let b = run_txn(&Arc::new(other), &stmts, &Replay(RefCell::new(given.iter().copied().collect())));
                let ctx = format!("seed {seed} step {step}: {stmts:?}\nreads {:?}", a.reads);
                assert_eq!(a.outs, b.outs, "results differ off the read set: {ctx}");
                assert_eq!(a.writes(), b.writes(), "writes differ off the read set: {ctx}");
            }
            txns += 1;
            allocating += u64::from(!given.is_empty());
            if let Some(job) = a.job {
                writing += 1;
                apply_job(Arc::make_mut(&mut state), job);
            }
        }
    }
    eprintln!(
        "read sets: {txns} transactions ({writing} writing, {allocating} allocating keys), \
         each run again on two snapshots that differ off its read set ({changed} rows changed in all)"
    );
    assert!(writing > 0 && allocating > 0 && changed > 0);
}

/// Joins, filters and DISTINCT over inputs large enough to take the
/// morsel-parallel paths (parallel probe, filter and aggregation).
#[test]
fn large_joins_agree_with_sqlite() {
    const N: u64 = 60_000;
    let mut rng = SimRng::new(4242);
    // A buffer pool of a few leaves of the hundreds in the tables.
    let opts = Options { pool_pages: 16, ..Options::default() };
    let db = Database::open_with(Arc::new(SimVfs::new()) as Arc<dyn Vfs>, opts).unwrap();
    let mut c = db.connect();
    let lite = rusqlite::Connection::open_in_memory().unwrap();
    for ddl in [
        "CREATE TABLE t (id INTEGER PRIMARY KEY, a INTEGER, b INTEGER, s TEXT)",
        "CREATE TABLE u (id INTEGER PRIMARY KEY, tid INTEGER, c INTEGER, s TEXT)",
    ] {
        c.execute(ddl).unwrap();
        lite.execute_batch(ddl).unwrap();
    }
    let texts = ["'a'", "'b'", "'ab'", "'zz'", "NULL"];
    let small = |rng: &mut SimRng| {
        if rng.below(10) == 0 {
            "NULL".to_string()
        } else {
            format!("{}", rng.below(101) as i64 - 50)
        }
    };
    for tbl in ["t", "u"] {
        for chunk in 0..N / 500 {
            let rows: Vec<String> = (chunk * 500..(chunk + 1) * 500)
                .map(|id| {
                    let s = texts[rng.below(5) as usize];
                    if tbl == "t" {
                        format!("({id}, {}, {}, {s})", small(&mut rng), small(&mut rng))
                    } else {
                        let tid = if rng.below(8) == 0 { "NULL".into() } else { rng.below(N + 5000).to_string() };
                        format!("({id}, {tid}, {}, {s})", small(&mut rng))
                    }
                })
                .collect();
            let sql = format!("INSERT INTO {tbl} VALUES {}", rows.join(", "));
            c.execute(&sql).unwrap();
            lite.execute_batch(&sql).unwrap();
        }
    }
    let queries: &[(&str, bool)] = &[
        ("SELECT t.id, u.id, t.a, u.c FROM t JOIN u ON t.id = u.tid", false),
        ("SELECT t.id, u.id, u.s FROM t LEFT JOIN u ON t.id = u.tid AND u.c > 0", false),
        ("SELECT t.id, u.id FROM t JOIN u ON t.id = u.tid AND t.a < u.c", false),
        ("SELECT t.id, u.id FROM t JOIN u ON t.a = u.c WHERE t.id < 40000 AND u.id < 100", false),
        ("SELECT t.id, u.id FROM t JOIN u ON t.id = u.tid WHERE t.b + u.c > 10 ORDER BY t.id DESC, u.id LIMIT 50 OFFSET 7", true),
        ("SELECT t.id, t.s FROM t LEFT JOIN u ON t.id = u.tid WHERE u.id IS NULL", false),
        ("SELECT t.a, count(*), sum(u.c), min(u.s) FROM t LEFT JOIN u ON t.id = u.tid GROUP BY t.a HAVING count(*) > 500 ORDER BY 1", true),
        ("SELECT count(*), sum(t.b), max(u.s) FROM t, u WHERE u.tid = t.id AND t.s = u.s", true),
        ("SELECT DISTINCT t.a % 7, u.s FROM t JOIN u ON t.id = u.tid ORDER BY 1, 2", true),
        ("SELECT DISTINCT u.s, t.b > 0 FROM u LEFT JOIN t ON u.tid = t.id", false),
        ("SELECT x.id, y.id, y.s FROM t AS x JOIN t AS y ON y.id = x.b WHERE x.id >= 1000 AND x.b >= 0", false),
        ("SELECT count(*), sum(t2.a), count(t2.id) FROM t JOIN u ON t.id = u.tid LEFT JOIN t AS t2 ON t2.id = u.c", true),
        ("SELECT DISTINCT a, s FROM t WHERE b IS NOT NULL", false),
        ("SELECT a % 4, count(*) FROM t GROUP BY a % 4 HAVING sum(b) > 0 OR count(*) < 15000 ORDER BY 1", true),
        // The vector path (`clank_exec::vector`): guards that keep a division
        // off the lanes where it would fail, NULLs, text, LIMIT, and GROUP BY
        // over small (direct-indexed), negative, NULL and 1000 keys.
        ("SELECT id, b / a FROM t WHERE a <> 0 AND b / a > 1", false),
        ("SELECT count(*), sum(b), min(s), max(a) FROM t WHERE a = 0 OR b % a = 0 OR s = 'ab'", true),
        ("SELECT id, a, s FROM t WHERE s >= 'b' AND (a IS NULL OR -a > 10) LIMIT 37", true),
        ("SELECT id, b FROM t WHERE b > 40 AND NOT a < 0 LIMIT 300", true),
        ("SELECT a, count(*), count(b), sum(b), min(s), max(s) FROM t WHERE a > -20 OR b IS NULL GROUP BY a ORDER BY 1", true),
        ("SELECT id % 1000, count(*), sum(a), max(b) FROM t WHERE s <> 'zz' GROUP BY id % 1000 ORDER BY 1", true),
        ("SELECT b, s, count(*), sum(a + b) FROM t WHERE a IS NOT NULL AND a <> 0 AND 100 / a < 50 GROUP BY b, s ORDER BY 1, 2", true),
    ];
    let mut rows_seen = 0;
    for &(sql, ordered) in queries {
        let t0 = std::time::Instant::now();
        let mine: Vec<Vec<Value>> = c
            .query(sql, &[])
            .unwrap_or_else(|e| panic!("{sql}: {e:?}"))
            .rows
            .iter()
            .map(|r| r.iter().map(norm_clank).collect())
            .collect();
        let t1 = std::time::Instant::now();
        let theirs = sqlite_rows(&lite, sql).unwrap();
        if std::env::var("CLANK_DIFF_TIMES").is_ok() {
            eprintln!("{:>8.1?} {:>8.1?}  {sql}", t1 - t0, t1.elapsed());
        }
        rows_seen += theirs.len();
        let (mine, theirs) = if ordered { (mine, theirs) } else { (sort(mine), sort(theirs)) };
        assert!(mine == theirs, "{sql}: clank {} rows, sqlite {} rows", mine.len(), theirs.len());
    }
    eprintln!("large joins: {} queries returning {rows_seen} rows", queries.len());
}

/// Resolve a singleton's join keys anew on every execution. Run the same
/// statements before and after creating the secondary index. With a tiny
/// pool, singleton index hits and wide fallback scans must agree with SQLite.
#[test]
fn singleton_join_probes_agree_with_sqlite() {
    let opts = Options { pool_pages: 2, ..Options::default() };
    let db = Database::open_with(Arc::new(SimVfs::new()), opts).unwrap();
    let mut c = db.connect();
    let lite = rusqlite::Connection::open_in_memory().unwrap();
    let mut rng = SimRng::new(0xface);
    let mut rows = vec!["(0, 'only', 8)".to_owned()];
    for id in 1..129 {
        let tag = ["''", "'a'", "'aa'", "'a'", "NULL"][rng.below(5) as usize];
        let k = rng.below(3) as i64 - 1;
        rows.push(format!("({id},{tag},{k})"));
    }
    let insert = format!("INSERT INTO r VALUES {}", rows.join(","));
    for sql in [
        "CREATE TABLE l (id INTEGER PRIMARY KEY, tag TEXT, k INTEGER)",
        "CREATE TABLE r (id INTEGER PRIMARY KEY, tag TEXT, k INTEGER)",
        "INSERT INTO l VALUES (1,'only',8),(2,'a',1),(3,'aa',-1),(4,'',0),(5,NULL,0),(6,'a',NULL),(7,'x',9)",
        &insert,
    ] {
        c.execute(sql).unwrap();
        lite.execute_batch(sql).unwrap();
    }
    for indexed in [false, true] {
        if indexed {
            let ddl = "CREATE INDEX tag_k ON r (tag,k)";
            c.execute(ddl).unwrap();
            lite.execute_batch(ddl).unwrap();
        }
        for sql in [
            "SELECT r.id FROM l JOIN r ON l.k=r.k AND r.tag=l.tag WHERE l.id=? ORDER BY r.id",
            "SELECT r.id FROM l LEFT JOIN r ON l.tag=r.tag AND l.k=r.k AND r.id>l.id WHERE l.id=? ORDER BY r.id",
            "SELECT r.id FROM l LEFT JOIN r ON l.tag=r.tag AND l.k=r.k WHERE l.id=? AND r.id IS NULL",
            "SELECT min(r.id),count(r.id) FROM l,r WHERE l.id=? AND r.k=l.k AND l.tag=r.tag",
            "SELECT r.id,s.id FROM l LEFT JOIN r ON l.tag=r.tag AND l.k=r.k
             LEFT JOIN r s ON r.id=s.id WHERE l.id=? ORDER BY r.id,s.id LIMIT 3 OFFSET 1",
        ] {
            for id in [1, 2, 3, 4, 5, 6, 7, 8, 1] {
                let params = [Value::Int(id)];
                let expected = sqlite_rows_with(&lite, sql, &params).unwrap();
                let actual = c.query(sql, &params).unwrap().rows;
                assert_eq!(actual, expected, "index={indexed}, id={id}: {sql}");
            }
        }
    }
}

#[test]
fn split_join_and_hash_suffix_agree_with_sqlite() {
    let lite = rusqlite::Connection::open_in_memory().unwrap();
    let db = Database::open_with(Arc::new(SimVfs::new()), Options { pool_pages: 2, ..Options::default() }).unwrap();
    let mut c = db.connect();
    let mut rng = SimRng::new(0xbada);
    let mut right = vec!["(0, 'rare', 1)".to_owned(), "(1, 'rare', 1)".to_owned()];
    for id in 2..2048 {
        let k = rng.below(3);
        right.push(format!("({id},'hot',{k})"));
    }
    for sql in [
        "CREATE TABLE l(id INTEGER PRIMARY KEY, tag TEXT, k INTEGER)",
        "CREATE TABLE r(id INTEGER PRIMARY KEY, tag TEXT, k INTEGER)",
        "INSERT INTO l VALUES(0,'rare',1),(1,'missing',9),(2,'rare',1),(3,'hot',2),(4,NULL,1),(5,'rare',NULL)",
        &format!("INSERT INTO r VALUES {}", right.join(",")),
        "CREATE INDEX ix ON r(tag,k)",
    ] {
        c.execute(sql).unwrap();
        lite.execute_batch(sql).unwrap();
    }
    for on in [
        "l.tag=r.tag AND l.k=r.k",
        "l.k=r.id",
        "l.tag=r.tag AND l.k=r.k AND r.id>l.id",
        "l.tag=r.tag AND l.k=r.k AND r.id>0 AND r.id<1000",
        "l.tag=r.tag AND l.k=r.k AND r.tag='rare'",
        "l.k=r.id AND r.id=1",
        "l.k=r.id AND r.id>1",
    ] {
        for kind in ["JOIN", "LEFT JOIN"] {
            let sql = format!("SELECT l.id,r.id FROM l {kind} r ON {on} WHERE l.id<? ORDER BY l.id,r.id");
            for n in [2, 3, 4, 6, 1, 0, 3] {
                let args = [Value::Int(n)];
                assert_eq!(
                    c.query(&sql, &args).unwrap().rows,
                    sqlite_rows_with(&lite, &sql, &args).unwrap(),
                    "{sql}, {n}"
                );
            }
        }
    }
}

/// Compare terminal DML to a transaction that must expose its private
/// state and to SQLite. Check both recovery and the published snapshot
/// after every prefix, including no-ops and rejected statements.
#[test]
fn autocommit_matches_explicit_dml_and_recovery() {
    use clank::Error;

    let opts = Options { sim: Some(31), pool_pages: 0, ..Options::default() };
    let open = |vfs| Database::open_with(Arc::new(vfs), opts.clone()).unwrap();
    let disks = [SimVfs::new(), SimVfs::new()];
    let dbs = disks.each_ref().map(|d| open(d.clone()));
    let [mut auto, mut txn] = dbs.each_ref().map(Database::connect);
    let lite = rusqlite::Connection::open_in_memory().unwrap();
    let schema = "CREATE TABLE t(id INTEGER PRIMARY KEY, v INTEGER NOT NULL);
        CREATE TABLE p(k TEXT NOT NULL, n INTEGER NOT NULL, v INTEGER, PRIMARY KEY(k,n));
        CREATE TABLE h(v INTEGER NOT NULL, tag TEXT)";
    lite.execute_batch(schema).unwrap();
    auto.execute(schema).unwrap();
    txn.execute(schema).unwrap();
    let project = [
        "SELECT id,v FROM t ORDER BY id",
        "SELECT k,n,v FROM p ORDER BY k,n",
        "SELECT v,tag FROM h ORDER BY v,tag",
        "SELECT id FROM t WHERE v=13 ORDER BY id",
        "SELECT k,n FROM p WHERE v=7 ORDER BY k,n",
        "SELECT v FROM h WHERE tag='x' ORDER BY v",
    ];
    let check = |c: &mut clank::Connection, step: &str| {
        for q in project {
            assert_eq!(c.query(q, &[]).unwrap().rows, sqlite_rows(&lite, q).unwrap(), "{step}\n{q}");
        }
    };
    for (i, sql) in [
        "INSERT INTO t VALUES (3,30),(1,10),(2,20)",
        "INSERT INTO p VALUES ('ab',1,7),('a',1,7),('',-1,NULL)",
        "INSERT INTO h VALUES (1,'x'),(1,'x'),(2,'y'),(3,NULL)",
        "UPDATE t SET id=id+10, v=v+3 WHERE id<=2",
        "UPDATE p SET k='m',n=n+1 WHERE k='a'",
        "UPDATE h SET v=v+1 WHERE tag='x'",
        "INSERT INTO t VALUES (4,40),(11,50)",
        "UPDATE t SET id=11 WHERE id=12",
        "UPDATE p SET k='ab',n=1 WHERE k='m'",
        "INSERT INTO h VALUES (9,'new'),(NULL,'bad')",
        "UPDATE t SET v=v WHERE id=11",
        "UPDATE p SET v=99 WHERE k='absent'",
        "DELETE FROM h WHERE v<0",
        "DELETE FROM t WHERE id=3",
        "INSERT INTO t(v) VALUES (41),(42)",
        "INSERT INTO p SELECT 'copy',id,v FROM t",
        "CREATE UNIQUE INDEX t_v ON t(v)",
        "CREATE INDEX p_v ON p(v)",
        "CREATE INDEX h_tag ON h(tag)",
        "UPDATE t SET v=13 WHERE id=12",
        "INSERT INTO t VALUES (101,77),(102,13)",
        "UPDATE t SET id=-11 WHERE v=13",
        "UPDATE p SET v=8 WHERE v=7",
        "DELETE FROM p WHERE k='copy'",
        "DELETE FROM h WHERE tag='x'",
        "INSERT INTO h VALUES (5,'x')",
    ]
    .iter()
    .enumerate()
    {
        let before = dbs[0].epoch();
        let a = auto.execute(sql);
        txn.execute("BEGIN").unwrap();
        assert_eq!(a, txn.execute(sql), "{sql}");
        let changed = match (lite.execute(sql, []), a) {
            (Ok(_), Ok(Output::Ok)) if sql.starts_with("CREATE") => true,
            (Ok(n), Ok(Output::Affected(m))) if n as u64 == m => n != 0,
            (Err(e), Err(Error::Constraint(_)))
                if e.sqlite_error_code() == Some(rusqlite::ErrorCode::ConstraintViolation) =>
            {
                false
            },
            mismatch => panic!("{sql}: {mismatch:?}"),
        };
        check(&mut txn, sql);
        // Commit even after a failure so a partial write cannot hide in rollback.
        txn.execute("COMMIT").unwrap();
        for (disk, db) in disks.iter().zip(&dbs) {
            if sql.starts_with("CREATE") {
                db.checkpoint().unwrap();
            }
            let recovered = open(disk.crash_image(i as u64));
            for snapshot in [db, &recovered] {
                assert_eq!(snapshot.epoch(), before + u64::from(changed), "{sql}");
                check(&mut snapshot.connect(), sql);
            }
        }
    }
}

/// A queued writer wins after both statements read the same old row.
/// The autocommit retry must re-evaluate the expression on the new snapshot.
#[test]
fn autocommit_conflict_replays_the_statement() {
    for (max_batch, autocommit_retries) in [(1, 0), (1, 1), (2, 0), (2, 1)] {
        let disk = SimVfs::new();
        let opts = Options { sim: Some(41), max_batch, autocommit_retries, pool_pages: 0, ..Options::default() };
        let db = Database::open_with(Arc::new(disk.clone()), opts.clone()).unwrap();
        let mut a = db.connect();
        let mut b = db.connect();
        a.execute("CREATE TABLE t(id INTEGER PRIMARY KEY,v INTEGER); INSERT INTO t VALUES(1,2)").unwrap();
        let before = db.epoch();
        b.execute("BEGIN; UPDATE t SET v=v+1 WHERE id=1").unwrap();
        let queued = b.commit_pending().unwrap();
        assert_eq!(db.epoch(), before);
        let result = a.execute("UPDATE t SET v=v*10 WHERE id=1");
        let (epochs, value) = if autocommit_retries == 0 {
            assert_eq!(result, Err(clank::Error::Conflict));
            (1, 3)
        } else {
            assert_eq!(result, Ok(Output::Affected(1)));
            (2, 30)
        };
        queued.outcome().unwrap();
        let recovered = Database::open_with(Arc::new(disk.crash_image(7)), opts).unwrap();
        for snapshot in [&db, &recovered] {
            assert_eq!(snapshot.epoch(), before + epochs);
            assert_eq!(snapshot.connect().query("SELECT v FROM t", &[]).unwrap().rows, vec![vec![Value::Int(value)]]);
        }
    }
}

#[test]
fn cached_update_retry_observes_new_unique_index() {
    for max_batch in [1, 2] {
        let disk = SimVfs::new();
        let opts = Options { sim: Some(41), max_batch, autocommit_retries: 1, pool_pages: 0, ..Options::default() };
        let db = Database::open_with(Arc::new(disk.clone()), opts.clone()).unwrap();
        let mut a = db.connect();
        let mut b = db.connect();
        a.execute("CREATE TABLE t(id INTEGER PRIMARY KEY,v INTEGER); INSERT INTO t VALUES(1,2),(2,3)").unwrap();
        let update = "UPDATE t SET v=? WHERE id=1";
        a.execute_with(update, &[4.into()]).unwrap();
        let before = db.epoch();
        b.execute("BEGIN; CREATE UNIQUE INDEX ix ON t(v)").unwrap();
        let queued = b.commit_pending().unwrap();
        assert_eq!(db.epoch(), before);
        assert!(matches!(a.execute_with(update, &[3.into()]), Err(clank::Error::Constraint(_))));
        queued.outcome().unwrap();
        let recovered = Database::open_with(Arc::new(disk.crash_image(7)), opts).unwrap();
        for snapshot in [&db, &recovered] {
            assert_eq!(snapshot.epoch(), before + 1);
            let mut c = snapshot.connect();
            assert_eq!(c.query("SELECT id FROM t WHERE v=3", &[]).unwrap().rows, vec![vec![Value::Int(2)]]);
            assert_eq!(c.query("SELECT id FROM t WHERE v=4", &[]).unwrap().rows, vec![vec![Value::Int(1)]]);
        }
    }
}

/// Column liveness is computed over the complete join input. Every
/// consumer can be the sole reader of a field in a late table. Exercise
/// both inline and budgeted masks, hidden keys, and LEFT null padding.
#[test]
fn join_projection_retains_every_consumer() {
    for width in [1, usize::BITS as usize + 1] {
        let memory = MemLimits { query: 1 << 20, database: 1 << 22, ..MemLimits::default() };
        let opts = Options { pool_pages: 1, memory, ..Options::default() };
        let db = Database::open_with(Arc::new(SimVfs::new()), opts).unwrap();
        let mut c = db.connect();
        let lite = rusqlite::Connection::open_in_memory().unwrap();
        let fields = (0..width).map(|i| format!("f{i} TEXT")).collect::<Vec<_>>().join(",");
        let ddl = format!(
            "CREATE TABLE w(id INTEGER PRIMARY KEY,{fields},d INTEGER,tag TEXT);
            INSERT INTO w(id,f0,d,tag) VALUES (1,'r',2,'z'),(2,'s',0,'a'),(3,NULL,1,NULL)"
        );
        c.execute(&ddl).unwrap();
        lite.execute_batch(&ddl).unwrap();
        for sql in [
            "SELECT a.id FROM w a JOIN w b ON a.id=b.id ORDER BY b.tag,a.id",
            "SELECT b.tag,max(a.f0) FROM w a LEFT JOIN w b ON a.d=b.id GROUP BY b.tag HAVING count(a.tag)>0 ORDER BY 1",
            "SELECT count(*) FROM w a JOIN w b ON a.id=b.id AND b.f0<>a.tag WHERE NOT (b.tag='a')",
            "SELECT a.id FROM w a JOIN w b ON a.id=b.id LEFT JOIN w c ON b.d=c.id ORDER BY c.tag,a.id",
            "SELECT DISTINCT a.f0 || b.tag FROM w a, w b ORDER BY 1",
            "SELECT count(*) FROM w a CROSS JOIN w b",
        ] {
            let mine: Vec<Vec<Value>> =
                c.query(sql, &[]).unwrap().rows.iter().map(|r| r.iter().map(norm_clank).collect()).collect();
            assert_eq!(mine, sqlite_rows(&lite, sql).unwrap(), "{sql}");
            assert_eq!(db.memory_used(), 0);
        }
        let err = c.query("SELECT count(*) FROM w a JOIN w b ON a.id=b.id WHERE 1/b.d>0", &[]).unwrap_err();
        assert_eq!(err, clank::Error::Eval(clank_exec::EvalError::DivByZero));
        assert_eq!(db.memory_used(), 0);
    }
}
