//! The workloads, written once against `engine::Conn`. Each function runs
//! only the measured work; callers create and load the tables first.
//!
//! The SQL stays inside what ClankDB implements: INTEGER-family and TEXT
//! columns, count/sum/min/max. Each TPC-style workload says how it differs
//! from the real benchmark.
use crate::engine::{Conn, Engine, Fail, Kind, Res, V};
use clank::Value;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::OnceLock;
use std::time::{Duration, Instant};

/// The end of a timed run: a loop stops early when it passes this. The
/// perf gate passes `None`, so its runs never read the clock.
pub type Until = Option<Instant>;

/// Whether operation `i` of a run should not start: checked every 16
/// operations.
fn over(i: usize, until: Until) -> bool {
    i.is_multiple_of(16) && until.is_some_and(|u| Instant::now() >= u)
}

pub struct Rng(pub u64);

impl Rng {
    pub fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    pub fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
    pub fn range(&mut self, lo: i64, hi: i64) -> i64 {
        lo + self.below((hi - lo + 1) as u64) as i64
    }
    /// Uniform in [0, 1).
    pub fn unit(&mut self) -> f64 {
        (self.next() >> 11) as f64 / (1u64 << 53) as f64
    }
}

/// `CREATE TABLE` for this engine. DuckDB's INTEGER is 32 bits, so its
/// tables use BIGINT, the width SQLite and ClankDB give every integer.
pub fn create(c: &mut dyn Conn, kind: Kind, ddl: &str) {
    let ddl = if kind == Kind::Duckdb { ddl.replace("INTEGER", "BIGINT") } else { ddl.to_string() };
    c.exec(&ddl, &[]).unwrap_or_else(|e| panic!("{ddl}: {e}"));
}

fn insert_sql(table: &str, cols: usize, rows: usize) -> String {
    let one = format!("({})", vec!["?"; cols].join(", "));
    format!("INSERT INTO {table} VALUES {}", vec![one.as_str(); rows].join(", "))
}

/// Insert rows with prepared multi-row INSERTs of `batch` rows each, in
/// transactions of at most `per_txn` rows; or with the engine's bulk API,
/// if it has one (DuckDB's Appender).
pub fn insert_all(
    c: &mut dyn Conn,
    table: &str,
    cols: usize,
    batch: usize,
    per_txn: usize,
    rows: &mut dyn Iterator<Item = Vec<Value>>,
) {
    if let Some(r) = c.append(table, rows) {
        return r.unwrap_or_else(|e| panic!("append to {table}: {e}"));
    }
    let full = insert_sql(table, cols, batch);
    let mut params: Vec<Value> = Vec::with_capacity(batch * cols);
    let mut in_txn = 0;
    let mut n = 0;
    let flush = |c: &mut dyn Conn, params: &mut Vec<Value>, n: usize| {
        let sql = if n == batch { full.clone() } else { insert_sql(table, cols, n) };
        c.exec(&sql, params).unwrap_or_else(|e| panic!("insert into {table}: {e}"));
        params.clear();
    };
    for row in rows {
        if in_txn == 0 {
            c.exec("BEGIN", &[]).expect("BEGIN");
        }
        params.extend(row);
        n += 1;
        in_txn += 1;
        if n == batch {
            flush(c, &mut params, n);
            n = 0;
        }
        if in_txn == per_txn {
            if n > 0 {
                flush(c, &mut params, n);
                n = 0;
            }
            c.exec("COMMIT", &[]).expect("COMMIT");
            in_txn = 0;
        }
    }
    if n > 0 {
        flush(c, &mut params, n);
    }
    if in_txn > 0 {
        c.exec("COMMIT", &[]).expect("COMMIT");
    }
}

/// Run `body` in a write transaction; retry it after a conflict. Returns
/// the number of retries.
pub fn txn(c: &mut dyn Conn, kind: Kind, mut body: impl FnMut(&mut dyn Conn) -> Res<()>) -> usize {
    // SQLite takes the write lock up front; otherwise a reader that later
    // writes can fail with SQLITE_BUSY instead of waiting.
    let begin = if kind == Kind::Sqlite { "BEGIN IMMEDIATE" } else { "BEGIN" };
    let mut retries = 0;
    loop {
        let r = c.exec(begin, &[]).and_then(|()| body(c)).and_then(|()| c.exec("COMMIT", &[]));
        match r {
            Ok(()) => return retries,
            Err(Fail::Conflict) => {
                let _ = c.exec("ROLLBACK", &[]);
                retries += 1;
            },
            Err(Fail::Other(m)) => panic!("transaction failed: {m}"),
        }
    }
}

/// An autocommit statement, retried after a conflict (DuckDB reports
/// write-write conflicts to the caller; ClankDB retries them itself).
pub fn exec_retry(c: &mut dyn Conn, sql: &str, params: &[Value]) {
    loop {
        match c.exec(sql, params) {
            Ok(()) => return,
            Err(Fail::Conflict) => {},
            Err(Fail::Other(m)) => panic!("{sql}: {m}"),
        }
    }
}

fn int(v: &V) -> i64 {
    match v {
        V::Int(i) => *i,
        other => panic!("expected an integer, got {other}"),
    }
}

// --------------------------------------------------------------- micro: t

pub const T_DDL: &str =
    "CREATE TABLE t (id INTEGER PRIMARY KEY, grp INTEGER NOT NULL, val INTEGER NOT NULL, name TEXT)";
pub const T_LOOKUP: &str = "SELECT val FROM t WHERE id = ?";
pub const T_SCAN: &str = "SELECT count(*), sum(val) FROM t WHERE val % 7 = 3 AND grp < 500";
pub const T_GROUP: &str = "SELECT grp, count(*), sum(val), max(name) FROM t GROUP BY grp";
pub const T_RANGE: &str = "SELECT sum(val) FROM t WHERE id BETWEEN ? AND ?";
pub const T_UPDATE: &str = "UPDATE t SET val = val + 1 WHERE id = ?";

fn t_row(i: i64) -> Vec<Value> {
    let mut r = Rng(i as u64 * 0x9E37_79B9 + 1);
    let (g, v, s) = (r.below(1000) as i64, r.below(1_000_000) as i64, format!("name-{}", r.below(100_000)));
    vec![Value::Int(i), Value::Int(g), Value::Int(v), Value::from(s)]
}

/// Bulk load: one transaction of 1000-row INSERTs.
pub fn t_load(c: &mut dyn Conn, rows: i64) {
    insert_all(c, "t", 4, 1000, usize::MAX, &mut (0..rows).map(t_row));
}

/// Point lookups; returns how many ran.
pub fn t_lookups(c: &mut dyn Conn, rows: i64, n: usize, seed: u64, until: Until) -> usize {
    let mut rng = Rng(seed);
    for i in 0..n {
        if over(i, until) {
            return i;
        }
        let k = rng.below(rows as u64) as i64;
        let got = c.scan(T_LOOKUP, &[Value::Int(k)]).expect("lookup");
        assert_eq!(got, 1);
    }
    n
}

/// How many point lookups `t_lookups_txn` runs in one read transaction.
pub const LOOKUPS_PER_TXN: usize = 1000;

/// Point lookups, `LOOKUPS_PER_TXN` to a read transaction; returns how
/// many ran. Against `t_lookups`, this leaves out the cost of starting and
/// ending a transaction per query (in SQLite, the WAL read lock), which is
/// what a reader that wants throughput would do.
pub fn t_lookups_txn(c: &mut dyn Conn, rows: i64, n: usize, seed: u64, until: Until) -> usize {
    let mut rng = Rng(seed);
    let mut done = 0;
    while done < n && !until.is_some_and(|u| Instant::now() >= u) {
        c.exec("BEGIN", &[]).expect("BEGIN");
        let batch = LOOKUPS_PER_TXN.min(n - done);
        for _ in 0..batch {
            let k = rng.below(rows as u64) as i64;
            assert_eq!(c.scan(T_LOOKUP, &[Value::Int(k)]).expect("lookup"), 1);
        }
        c.exec("COMMIT", &[]).expect("COMMIT");
        done += batch;
    }
    done
}

/// Run `body(thread, connection)` on `threads` threads at once (each
/// starts when all are connected); returns the sum of what they return.
/// Runs `body` on `threads` connections at once until `seconds` pass;
/// returns the elapsed seconds and the sum of the counts. The clock starts
/// once every thread has connected and stops when the last body returns,
/// so it leaves out starting threads, connecting and disconnecting.
pub fn par(
    e: &dyn Engine,
    threads: usize,
    seconds: f64,
    body: impl Fn(usize, &mut dyn Conn, Until) -> usize + Sync,
) -> (f64, usize) {
    let ready = AtomicUsize::new(0);
    let start = OnceLock::new();
    std::thread::scope(|s| {
        let hs: Vec<_> = (0..threads)
            .map(|t| {
                let (ready, start, body) = (&ready, &start, &body);
                s.spawn(move || {
                    let mut c = e.connect();
                    ready.fetch_add(1, Ordering::SeqCst);
                    let t0: Instant = loop {
                        if let Some(t0) = start.get() {
                            break *t0;
                        }
                        std::thread::yield_now();
                    };
                    let n = body(t, c.as_mut(), Some(t0 + Duration::from_secs_f64(seconds)));
                    (n, Instant::now())
                })
            })
            .collect();
        while ready.load(Ordering::SeqCst) < threads {
            std::thread::yield_now();
        }
        let t0 = *start.get_or_init(Instant::now);
        let (mut n, mut end) = (0, t0);
        for h in hs {
            let (k, t) = h.join().expect("bench thread");
            n += k;
            end = end.max(t);
        }
        ((end - t0).as_secs_f64(), n)
    })
}

pub fn t_scan(c: &mut dyn Conn) {
    c.scan(T_SCAN, &[]).expect("scan");
}

pub fn t_group(c: &mut dyn Conn) {
    let n = c.scan(T_GROUP, &[]).expect("group by");
    assert_eq!(n, 1000);
}

/// Sums over 100-row key ranges; returns how many ran.
pub fn t_ranges(c: &mut dyn Conn, rows: i64, n: usize, until: Until) -> usize {
    let mut rng = Rng(7);
    for i in 0..n {
        if over(i, until) {
            return i;
        }
        let lo = rng.below(rows as u64 - 100) as i64;
        c.scan(T_RANGE, &[Value::Int(lo), Value::Int(lo + 99)]).expect("range");
    }
    n
}

/// Single-row autocommit updates; returns how many ran.
pub fn t_commits(c: &mut dyn Conn, rows: i64, n: usize, seed: u64, until: Until) -> usize {
    let mut rng = Rng(seed);
    for i in 0..n {
        if over(i, until) {
            return i;
        }
        let k = rng.below(rows as u64) as i64;
        exec_retry(c, T_UPDATE, &[Value::Int(k)]);
    }
    n
}

// ------------------------------------------------------------ TPC-H-style

/// TPC-H-style tables. Differences from TPC-H: money is integer cents;
/// discount and tax are integer percents; dates are integer days since
/// 1992-01-01; `lineitem` has a surrogate key `l_id` (TPC-H's key is
/// `(l_orderkey, l_linenumber)`); only the columns the three queries read;
/// uniform random data, not dbgen's.
pub const TPCH_DDL: [&str; 3] = [
    "CREATE TABLE customer (c_custkey INTEGER PRIMARY KEY, c_mktsegment TEXT NOT NULL)",
    "CREATE TABLE orders (o_orderkey INTEGER PRIMARY KEY, o_custkey INTEGER NOT NULL, \
     o_orderdate INTEGER NOT NULL, o_shippriority INTEGER NOT NULL)",
    "CREATE TABLE lineitem (l_id INTEGER PRIMARY KEY, l_orderkey INTEGER NOT NULL, l_quantity INTEGER NOT NULL, \
     l_extendedprice INTEGER NOT NULL, l_discount INTEGER NOT NULL, l_tax INTEGER NOT NULL, \
     l_returnflag TEXT NOT NULL, l_linestatus TEXT NOT NULL, l_shipdate INTEGER NOT NULL)",
];

const SEGMENTS: [&str; 5] = ["AUTOMOBILE", "BUILDING", "FURNITURE", "HOUSEHOLD", "MACHINERY"];

/// Q1-like: pricing summary. TPC-H Q1 also returns avg_qty, avg_price and
/// avg_disc, which are the sums divided by count_order; the cutoff is
/// 1998-12-01 minus 90 days (day 2436).
pub const TPCH_Q1: &str = "SELECT l_returnflag, l_linestatus, sum(l_quantity) AS sum_qty, \
     sum(l_extendedprice) AS sum_base_price, sum(l_extendedprice * (100 - l_discount)) AS sum_disc_price, \
     sum(l_extendedprice * (100 - l_discount) * (100 + l_tax)) AS sum_charge, count(*) AS count_order \
     FROM lineitem WHERE l_shipdate <= 2436 \
     GROUP BY l_returnflag, l_linestatus ORDER BY l_returnflag, l_linestatus";

/// Q6-like: forecasting revenue change for 1994 (days 731..1096), discount
/// 0.06 +- 0.01 as 5..7 percent, quantity under 24.
pub const TPCH_Q6: &str = "SELECT sum(l_extendedprice * l_discount) AS revenue FROM lineitem \
     WHERE l_shipdate >= 731 AND l_shipdate < 1096 AND l_discount BETWEEN 5 AND 7 AND l_quantity < 24";

/// Q3-like: shipping priority, BUILDING segment, 1995-03-15 (day 1169).
/// The ORDER BY adds l_orderkey so that ties have one answer.
pub const TPCH_Q3: &str = "SELECT l_orderkey, sum(l_extendedprice * (100 - l_discount)) AS revenue, \
     o_orderdate, o_shippriority FROM customer, orders, lineitem \
     WHERE c_mktsegment = 'BUILDING' AND c_custkey = o_custkey AND l_orderkey = o_orderkey \
     AND o_orderdate < 1169 AND l_shipdate > 1169 \
     GROUP BY l_orderkey, o_orderdate, o_shippriority ORDER BY revenue DESC, o_orderdate, l_orderkey LIMIT 10";

/// Create and load the TPC-H-style tables: `orders` orders, about 4 line
/// items each, a customer per 10 orders.
pub fn tpch_load(c: &mut dyn Conn, kind: Kind, orders: i64) {
    for ddl in TPCH_DDL {
        create(c, kind, ddl);
    }
    let customers = (orders / 10).max(1);
    let mut rng = Rng(0x7C_0001);
    let segs: Vec<Vec<Value>> =
        (0..customers).map(|k| vec![Value::Int(k), Value::from(SEGMENTS[rng.below(5) as usize])]).collect();
    insert_all(c, "customer", 2, 500, usize::MAX, &mut segs.into_iter());
    let mut ords = Vec::with_capacity(orders as usize);
    let mut lines = Vec::new();
    for o in 0..orders {
        let date = rng.range(0, 2404);
        ords.push(vec![Value::Int(o), Value::Int(rng.below(customers as u64) as i64), Value::Int(date), Value::Int(0)]);
        for _ in 0..rng.range(1, 7) {
            let ship = date + rng.range(1, 121);
            // 1995-06-17 is day 1263: lines shipped by then are returned
            // ('R') or accepted ('A') and finished ('F').
            let (flag, status) =
                if ship <= 1263 { (if rng.below(2) == 0 { "R" } else { "A" }, "F") } else { ("N", "O") };
            let qty = rng.range(1, 50);
            lines.push(vec![
                Value::Int(lines.len() as i64),
                Value::Int(o),
                Value::Int(qty),
                Value::Int(qty * rng.range(90_000, 210_000)),
                Value::Int(rng.range(0, 10)),
                Value::Int(rng.range(0, 8)),
                Value::from(flag),
                Value::from(status),
                Value::Int(ship),
            ]);
        }
    }
    insert_all(c, "orders", 4, 500, usize::MAX, &mut ords.into_iter());
    insert_all(c, "lineitem", 9, 500, usize::MAX, &mut lines.into_iter());
}

// ---------------------------------------------------------------- YCSB-style

/// YCSB-style: `usertable` with an integer key and ten 100-byte text
/// fields (YCSB's keys are strings `user<hash>`; here the hash is applied
/// to the zipfian rank and the key is an integer). Reads read all fields,
/// updates write one field, as YCSB's defaults do.
pub fn ycsb_ddl() -> String {
    let fields: Vec<String> = (0..10).map(|i| format!("field{i} TEXT")).collect();
    format!("CREATE TABLE usertable (ycsb_key INTEGER PRIMARY KEY, {})", fields.join(", "))
}

const YCSB_READ: &str = "SELECT * FROM usertable WHERE ycsb_key = ?";
/// YCSB's scan: `len` records from a start key, in key order.
const YCSB_SCAN: &str = "SELECT * FROM usertable WHERE ycsb_key >= ? ORDER BY ycsb_key LIMIT ?";
const YCSB_INSERT: &str = "INSERT INTO usertable VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)";
const YCSB_UPDATE: [&str; 10] = [
    "UPDATE usertable SET field0 = ? WHERE ycsb_key = ?",
    "UPDATE usertable SET field1 = ? WHERE ycsb_key = ?",
    "UPDATE usertable SET field2 = ? WHERE ycsb_key = ?",
    "UPDATE usertable SET field3 = ? WHERE ycsb_key = ?",
    "UPDATE usertable SET field4 = ? WHERE ycsb_key = ?",
    "UPDATE usertable SET field5 = ? WHERE ycsb_key = ?",
    "UPDATE usertable SET field6 = ? WHERE ycsb_key = ?",
    "UPDATE usertable SET field7 = ? WHERE ycsb_key = ?",
    "UPDATE usertable SET field8 = ? WHERE ycsb_key = ?",
    "UPDATE usertable SET field9 = ? WHERE ycsb_key = ?",
];

fn field(rng: &mut Rng) -> Value {
    let s: String = (0..100).map(|_| char::from(b' ' + rng.below(95) as u8)).collect();
    Value::from(s)
}

fn ycsb_row(k: i64, rng: &mut Rng) -> Vec<Value> {
    let mut row = vec![Value::Int(k)];
    row.extend((0..10).map(|_| field(rng)));
    row
}

pub fn ycsb_load(c: &mut dyn Conn, kind: Kind, records: i64) {
    create(c, kind, &ycsb_ddl());
    let mut rng = Rng(0x5C5B);
    insert_all(c, "usertable", 11, 100, 100_000, &mut (0..records).map(|k| ycsb_row(k, &mut rng)));
}

/// YCSB's zipfian generator (Gray et al.), constant 0.99, with the rank
/// scrambled by FNV-1a so that the hot keys spread over the key space
/// (YCSB's ScrambledZipfianGenerator).
pub struct Zipf {
    n: u64,
    theta: f64,
    alpha: f64,
    zetan: f64,
    eta: f64,
}

impl Zipf {
    pub fn new(n: u64) -> Zipf {
        let theta = 0.99;
        let zeta = |n: u64| (1..=n).map(|i| 1.0 / (i as f64).powf(theta)).sum::<f64>();
        let (zetan, zeta2) = (zeta(n), zeta(2));
        let eta = (1.0 - (2.0 / n as f64).powf(1.0 - theta)) / (1.0 - zeta2 / zetan);
        Zipf { n, theta, alpha: 1.0 / (1.0 - theta), zetan, eta }
    }

    pub fn next(&self, rng: &mut Rng) -> i64 {
        let u = rng.unit();
        let uz = u * self.zetan;
        let rank = if uz < 1.0 {
            0
        } else if uz < 1.0 + 0.5f64.powf(self.theta) {
            1
        } else {
            ((self.n as f64) * (self.eta * u - self.eta + 1.0).powf(self.alpha)) as u64
        };
        let mut h: u64 = 0xCBF2_9CE4_8422_2325;
        for b in rank.to_le_bytes() {
            h ^= u64::from(b);
            h = h.wrapping_mul(0x100_0000_01B3);
        }
        (h % self.n) as i64
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ycsb {
    /// 50% reads, 50% updates.
    A,
    /// 95% reads, 5% updates.
    B,
    /// Reads only.
    C,
    /// 95% short scans (1 to 100 records), 5% inserts.
    E,
}

pub enum Op {
    Read(i64),
    Update(usize, Value, i64),
    Scan(i64, i64),
    Insert(Vec<Value>),
}

/// The operations of one client, drawn before the clock starts. An
/// insert's key is set when it runs (see `ycsb_run`).
pub fn ycsb_ops(w: Ycsb, records: i64, n: usize, client: u64) -> Vec<Op> {
    let z = Zipf::new(records as u64);
    let mut rng = Rng(0xD1CE + client * 7919);
    (0..n)
        .map(|_| {
            let p = rng.below(100);
            match w {
                Ycsb::A | Ycsb::B => {
                    let writes = if w == Ycsb::A { 50 } else { 5 };
                    let k = z.next(&mut rng);
                    if p < writes {
                        Op::Update(rng.below(10) as usize, field(&mut rng), k)
                    } else {
                        Op::Read(k)
                    }
                },
                Ycsb::C => Op::Read(z.next(&mut rng)),
                Ycsb::E => {
                    if p < 5 {
                        Op::Insert(ycsb_row(0, &mut rng))
                    } else {
                        Op::Scan(z.next(&mut rng), rng.range(1, 100))
                    }
                },
            }
        })
        .collect()
}

/// Runs `n` operations, cycling through `ops`; returns how many ran.
/// Inserts take the keys `first_key`, `first_key + 1`, and so on, so a run
/// that cycles never inserts a key twice.
pub fn ycsb_run<const BORROW: bool>(c: &mut dyn Conn, ops: &mut [Op], n: usize, first_key: i64, until: Until) -> usize {
    let scan = |c: &mut dyn Conn, sql: &str, params: &[Value]| {
        if BORROW {
            c.scan_ordered(sql, params)
        } else {
            c.scan(sql, params)
        }
    };
    let mut key = first_key;
    for i in 0..n {
        if over(i, until) {
            return i;
        }
        match &mut ops[i % ops.len()] {
            Op::Read(k) => {
                scan(c, YCSB_READ, &[Value::Int(*k)]).expect("read");
            },
            Op::Update(f, v, k) => exec_retry(c, YCSB_UPDATE[*f], &[v.clone(), Value::Int(*k)]),
            Op::Scan(k, n) => {
                scan(c, YCSB_SCAN, &[Value::Int(*k), Value::Int(*n)]).expect("scan");
            },
            Op::Insert(row) => {
                row[0] = Value::Int(key);
                key += 1;
                exec_retry(c, YCSB_INSERT, row);
            },
        }
    }
    n
}

// ------------------------------------------------------------ TPC-C-style

/// TPC-C-style: New-Order and Payment, half each, every terminal in its
/// own home warehouse. Payment chooses its customer by last name 60% of
/// the time, through the index `customer_last`, as TPC-C does. Differences
/// from TPC-C: no Order-Status, Delivery or Stock-Level; no remote
/// warehouses or customers; no rollback of 1% of New-Orders; 10 000 items
/// and 300 customers per district (TPC-C: 100 000 and 3 000), each
/// district with 100 last names, 3 customers each (TPC-C: names drawn
/// with NURand), and of the customers with a name, Payment takes the
/// middle one by id (TPC-C: by first name); no think or keying time.
pub const TPCC_DDL: [&str; 9] = [
    "CREATE TABLE warehouse (w_id INTEGER PRIMARY KEY, w_tax INTEGER NOT NULL, w_ytd INTEGER NOT NULL)",
    "CREATE TABLE district (d_w_id INTEGER NOT NULL, d_id INTEGER NOT NULL, d_tax INTEGER NOT NULL, \
     d_ytd INTEGER NOT NULL, d_next_o_id INTEGER NOT NULL, PRIMARY KEY (d_w_id, d_id))",
    "CREATE TABLE customer (c_w_id INTEGER NOT NULL, c_d_id INTEGER NOT NULL, c_id INTEGER NOT NULL, \
     c_discount INTEGER NOT NULL, c_credit TEXT NOT NULL, c_last TEXT NOT NULL, c_balance INTEGER NOT NULL, \
     c_ytd_payment INTEGER NOT NULL, c_payment_cnt INTEGER NOT NULL, PRIMARY KEY (c_w_id, c_d_id, c_id))",
    "CREATE TABLE item (i_id INTEGER PRIMARY KEY, i_price INTEGER NOT NULL, i_name TEXT NOT NULL)",
    "CREATE TABLE stock (s_w_id INTEGER NOT NULL, s_i_id INTEGER NOT NULL, s_quantity INTEGER NOT NULL, \
     s_ytd INTEGER NOT NULL, s_order_cnt INTEGER NOT NULL, PRIMARY KEY (s_w_id, s_i_id))",
    "CREATE TABLE orders (o_w_id INTEGER NOT NULL, o_d_id INTEGER NOT NULL, o_id INTEGER NOT NULL, \
     o_c_id INTEGER NOT NULL, o_entry_d INTEGER NOT NULL, o_ol_cnt INTEGER NOT NULL, \
     PRIMARY KEY (o_w_id, o_d_id, o_id))",
    "CREATE TABLE new_order (no_w_id INTEGER NOT NULL, no_d_id INTEGER NOT NULL, no_o_id INTEGER NOT NULL, \
     PRIMARY KEY (no_w_id, no_d_id, no_o_id))",
    "CREATE TABLE order_line (ol_w_id INTEGER NOT NULL, ol_d_id INTEGER NOT NULL, ol_o_id INTEGER NOT NULL, \
     ol_number INTEGER NOT NULL, ol_i_id INTEGER NOT NULL, ol_quantity INTEGER NOT NULL, \
     ol_amount INTEGER NOT NULL, PRIMARY KEY (ol_w_id, ol_d_id, ol_o_id, ol_number))",
    "CREATE TABLE history (h_key INTEGER PRIMARY KEY, h_c_w_id INTEGER NOT NULL, h_c_d_id INTEGER NOT NULL, \
     h_c_id INTEGER NOT NULL, h_amount INTEGER NOT NULL)",
];

/// The index of the customers by last name, built after the load.
pub const TPCC_INDEX: &str = "CREATE INDEX customer_last ON customer (c_w_id, c_d_id, c_last)";

pub const TPCC_ITEMS: i64 = 10_000;
pub const TPCC_CUSTOMERS: i64 = 300;
/// Last names per district.
pub const TPCC_NAMES: i64 = 100;

fn last_name(n: i64) -> Value {
    Value::from(format!("last-{n}"))
}

pub fn tpcc_load(c: &mut dyn Conn, kind: Kind, warehouses: i64) {
    for ddl in TPCC_DDL {
        create(c, kind, ddl);
    }
    let mut rng = Rng(0x79CC);
    let items: Vec<Vec<Value>> = (0..TPCC_ITEMS)
        .map(|i| vec![Value::Int(i), Value::Int(rng.range(100, 10_000)), Value::from(format!("item-{i}"))])
        .collect();
    insert_all(c, "item", 3, 500, usize::MAX, &mut items.into_iter());
    let mut ws = Vec::new();
    let mut ds = Vec::new();
    let mut cs = Vec::new();
    let mut ss = Vec::new();
    for w in 0..warehouses {
        ws.push(vec![Value::Int(w), Value::Int(rng.range(0, 20)), Value::Int(30_000_000)]);
        for d in 0..10 {
            ds.push(vec![
                Value::Int(w),
                Value::Int(d),
                Value::Int(rng.range(0, 20)),
                Value::Int(3_000_000),
                Value::Int(1),
            ]);
            for k in 0..TPCC_CUSTOMERS {
                let credit = if rng.below(10) == 0 { "BC" } else { "GC" };
                cs.push(vec![
                    Value::Int(w),
                    Value::Int(d),
                    Value::Int(k),
                    Value::Int(rng.range(0, 50)),
                    Value::from(credit),
                    last_name(k % TPCC_NAMES),
                    Value::Int(-1000),
                    Value::Int(1000),
                    Value::Int(1),
                ]);
            }
        }
        for i in 0..TPCC_ITEMS {
            ss.push(vec![Value::Int(w), Value::Int(i), Value::Int(rng.range(10, 100)), Value::Int(0), Value::Int(0)]);
        }
    }
    insert_all(c, "warehouse", 3, 500, usize::MAX, &mut ws.into_iter());
    insert_all(c, "district", 5, 500, usize::MAX, &mut ds.into_iter());
    insert_all(c, "customer", 9, 500, usize::MAX, &mut cs.into_iter());
    insert_all(c, "stock", 5, 500, usize::MAX, &mut ss.into_iter());
    create(c, kind, TPCC_INDEX);
}

fn one_row(c: &mut dyn Conn, sql: &str, params: &[Value]) -> Res<Vec<V>> {
    let mut rows = c.rows(sql, params)?;
    rows.pop().ok_or_else(|| Fail::Other(format!("no row: {sql}")))
}

fn new_order(c: &mut dyn Conn, w: i64, rng: &mut Rng, now: i64) -> Res<()> {
    let (wv, dv) = (Value::Int(w), Value::Int(rng.range(0, 9)));
    let cv = Value::Int(rng.range(0, TPCC_CUSTOMERS - 1));
    let lines: Vec<(i64, i64)> =
        (0..rng.range(5, 15)).map(|_| (rng.range(0, TPCC_ITEMS - 1), rng.range(1, 10))).collect();
    one_row(c, "SELECT w_tax FROM warehouse WHERE w_id = ?", std::slice::from_ref(&wv))?;
    let d =
        one_row(c, "SELECT d_tax, d_next_o_id FROM district WHERE d_w_id = ? AND d_id = ?", &[wv.clone(), dv.clone()])?;
    let ov = Value::Int(int(&d[1]));
    c.exec(
        "UPDATE district SET d_next_o_id = d_next_o_id + 1 WHERE d_w_id = ? AND d_id = ?",
        &[wv.clone(), dv.clone()],
    )?;
    one_row(
        c,
        "SELECT c_discount, c_last, c_credit FROM customer WHERE c_w_id = ? AND c_d_id = ? AND c_id = ?",
        &[wv.clone(), dv.clone(), cv.clone()],
    )?;
    c.exec(
        "INSERT INTO orders VALUES (?, ?, ?, ?, ?, ?)",
        &[wv.clone(), dv.clone(), ov.clone(), cv, Value::Int(now), Value::Int(lines.len() as i64)],
    )?;
    c.exec("INSERT INTO new_order VALUES (?, ?, ?)", &[wv.clone(), dv.clone(), ov.clone()])?;
    for (n, (item, qty)) in lines.into_iter().enumerate() {
        let iv = Value::Int(item);
        let price = int(&one_row(c, "SELECT i_price, i_name FROM item WHERE i_id = ?", std::slice::from_ref(&iv))?[0]);
        let q = int(&one_row(
            c,
            "SELECT s_quantity FROM stock WHERE s_w_id = ? AND s_i_id = ?",
            &[wv.clone(), iv.clone()],
        )?[0]);
        let left = if q - qty >= 10 { q - qty } else { q - qty + 91 };
        c.exec(
            "UPDATE stock SET s_quantity = ?, s_ytd = s_ytd + ?, s_order_cnt = s_order_cnt + 1 \
             WHERE s_w_id = ? AND s_i_id = ?",
            &[Value::Int(left), Value::Int(qty), wv.clone(), iv.clone()],
        )?;
        c.exec(
            "INSERT INTO order_line VALUES (?, ?, ?, ?, ?, ?, ?)",
            &[wv.clone(), dv.clone(), ov.clone(), Value::Int(n as i64), iv, Value::Int(qty), Value::Int(qty * price)],
        )?;
    }
    Ok(())
}

fn payment(c: &mut dyn Conn, w: i64, rng: &mut Rng, h_key: i64) -> Res<()> {
    let (wv, dv) = (Value::Int(w), Value::Int(rng.range(0, 9)));
    let amount = Value::Int(rng.range(100, 500_000));
    c.exec("UPDATE warehouse SET w_ytd = w_ytd + ? WHERE w_id = ?", &[amount.clone(), wv.clone()])?;
    c.exec(
        "UPDATE district SET d_ytd = d_ytd + ? WHERE d_w_id = ? AND d_id = ?",
        &[amount.clone(), wv.clone(), dv.clone()],
    )?;
    let cv = if rng.below(100) < 60 {
        let name = last_name(rng.range(0, TPCC_NAMES - 1));
        let ids = c.rows(
            "SELECT c_id FROM customer WHERE c_w_id = ? AND c_d_id = ? AND c_last = ? ORDER BY c_id",
            &[wv.clone(), dv.clone(), name],
        )?;
        let mid =
            ids.get(ids.len().saturating_sub(1) / 2).ok_or_else(|| Fail::Other("no customer of that name".into()))?;
        Value::Int(int(&mid[0]))
    } else {
        Value::Int(rng.range(0, TPCC_CUSTOMERS - 1))
    };
    c.exec(
        "UPDATE customer SET c_balance = c_balance - ?, c_ytd_payment = c_ytd_payment + ?, \
         c_payment_cnt = c_payment_cnt + 1 WHERE c_w_id = ? AND c_d_id = ? AND c_id = ?",
        &[amount.clone(), amount.clone(), wv.clone(), dv.clone(), cv.clone()],
    )?;
    c.exec("INSERT INTO history VALUES (?, ?, ?, ?, ?)", &[Value::Int(h_key), wv, dv, cv, amount])?;
    Ok(())
}

/// One terminal: up to `n` transactions, New-Order and Payment in turn,
/// against home warehouse `w`. Returns how many committed; adds the
/// retries after conflicts to `retries`.
pub fn tpcc_terminal(c: &mut dyn Conn, kind: Kind, w: i64, n: usize, until: Until, retries: &AtomicUsize) -> usize {
    let mut rng = Rng(0x7E_0000 + w as u64);
    for i in 0..n {
        if over(i, until) {
            return i;
        }
        let seed = rng.next();
        let r = if i % 2 == 0 {
            txn(c, kind, |c| new_order(c, w, &mut Rng(seed), i as i64))
        } else {
            txn(c, kind, |c| payment(c, w, &mut Rng(seed), (w + 1) * 100_000_000 + i as i64))
        };
        retries.fetch_add(r, Ordering::Relaxed);
    }
    n
}

/// Every New-Order advanced its district's counter once and wrote one order.
pub fn tpcc_check(c: &mut dyn Conn, warehouses: i64) {
    let d = c.rows("SELECT sum(d_next_o_id) FROM district", &[]).expect("check");
    let o = c.rows("SELECT count(*) FROM orders", &[]).expect("check");
    assert_eq!(int(&d[0][0]) - warehouses * 10, int(&o[0][0]), "TPC-C-style: districts and orders disagree");
}
