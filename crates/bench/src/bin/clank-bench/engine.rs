//! One interface over the three engines, so each workload is written once.
//!
//! Every engine runs a statement the cheapest way its API offers: ClankDB
//! through `Connection::execute_with`/`query` (which cache plans), SQLite
//! and DuckDB through cached prepared statements. `scan` reads every value
//! of every row without copying it out; `rows` copies the result for the
//! correctness checks.
use clank::vfs::{StdVfs, SyncMode, Vfs};
use clank::{Database, Options, Value};
use std::path::{Path, PathBuf};
use std::sync::{Arc, OnceLock};
use std::time::Duration;

/// A result value, normalized across engines for comparison.
#[derive(Clone, Debug, PartialEq, PartialOrd)]
pub enum V {
    Null,
    Int(i64),
    Real(f64),
    Text(Vec<u8>),
}

impl std::fmt::Display for V {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            V::Null => write!(f, "NULL"),
            V::Int(i) => write!(f, "{i}"),
            V::Real(x) => write!(f, "{x}"),
            V::Text(t) => write!(f, "{:?}", String::from_utf8_lossy(t)),
        }
    }
}

#[derive(Debug)]
pub enum Fail {
    /// A serialization conflict: the transaction was rolled back; retry it.
    Conflict,
    Other(String),
}

impl std::fmt::Display for Fail {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Fail::Conflict => write!(f, "conflict"),
            Fail::Other(m) => write!(f, "{m}"),
        }
    }
}

pub type Res<T> = Result<T, Fail>;

/// One connection.
pub trait Conn: Send {
    /// Run a statement that returns no rows.
    fn exec(&mut self, sql: &str, params: &[Value]) -> Res<()>;
    /// Run a query, read every value, and return the number of rows.
    fn scan(&mut self, sql: &str, params: &[Value]) -> Res<usize>;
    /// A single-table projection in scan order can visit borrowed
    /// results. SQLite and DuckDB already borrow through scan().
    fn scan_ordered(&mut self, sql: &str, params: &[Value]) -> Res<usize> {
        self.scan(sql, params)
    }
    /// Run a query and return its rows.
    fn rows(&mut self, sql: &str, params: &[Value]) -> Res<Vec<Vec<V>>>;
    /// Bulk-load rows through the engine's own bulk API, if it has one
    /// (DuckDB's Appender). `None`: load with prepared INSERTs instead.
    fn append(&mut self, _table: &str, _rows: &mut dyn Iterator<Item = Vec<Value>>) -> Option<Res<()>> {
        None
    }
}

/// One open database.
pub trait Engine: Sync {
    fn connect(&self) -> Box<dyn Conn>;
    /// Copy committed data into the database file (or, for ClankDB, write
    /// a checkpoint).
    fn checkpoint(&self);
    /// Close the database (every connection must be gone) and open it again.
    fn reopen(&mut self);
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Clank,
    Sqlite,
    Duckdb,
}

impl Kind {
    pub fn name(self) -> &'static str {
        match self {
            Kind::Clank => "clank",
            Kind::Sqlite => "sqlite",
            Kind::Duckdb => "duckdb",
        }
    }
}

/// Open a fresh database of this kind in `dir`.
pub fn open(kind: Kind, dir: &Path, sync: SyncMode) -> Box<dyn Engine> {
    match kind {
        Kind::Clank => {
            let vfs: Arc<dyn Vfs> = Arc::new(StdVfs::with_sync(dir, sync).expect("open the bench directory"));
            Box::new(Clank::new(vfs, Options::default()))
        },
        Kind::Sqlite => Box::new(Sqlite::new(dir.join("bench.sqlite"), sync)),
        Kind::Duckdb => duck::open(dir, sync),
    }
}

// ------------------------------------------------------------------ ClankDB

pub struct Clank {
    vfs: Arc<dyn Vfs>,
    opts: Options,
    db: Option<Database>,
}

impl Clank {
    pub fn new(vfs: Arc<dyn Vfs>, opts: Options) -> Clank {
        let db = Database::open_with(vfs.clone(), opts.clone()).expect("open ClankDB");
        Clank { vfs, opts, db: Some(db) }
    }

    pub fn db(&self) -> &Database {
        self.db.as_ref().expect("open")
    }
}

impl Engine for Clank {
    fn connect(&self) -> Box<dyn Conn> {
        Box::new(ClankConn(self.db().connect()))
    }
    fn checkpoint(&self) {
        self.db().checkpoint().expect("ClankDB checkpoint");
    }
    fn reopen(&mut self) {
        self.db = None;
        self.db = Some(Database::open_with(self.vfs.clone(), self.opts.clone()).expect("reopen ClankDB"));
    }
}

pub struct ClankConn(pub clank::Connection);

fn clank_err(e: clank::Error) -> Fail {
    match e {
        clank::Error::Conflict => Fail::Conflict,
        e => Fail::Other(e.to_string()),
    }
}

fn from_clank(v: &Value) -> V {
    match v {
        Value::Null => V::Null,
        Value::Int(i) => V::Int(*i),
        Value::Text(t) => V::Text(t.clone()),
        Value::Bool(b) => V::Int(i64::from(*b)),
    }
}

impl Conn for ClankConn {
    fn exec(&mut self, sql: &str, params: &[Value]) -> Res<()> {
        self.0.execute_with(sql, params).map(drop).map_err(clank_err)
    }
    fn scan(&mut self, sql: &str, params: &[Value]) -> Res<usize> {
        let r = self.0.query(sql, params).map_err(clank_err)?;
        let n = r.rows.len();
        std::hint::black_box(r);
        Ok(n)
    }
    fn scan_ordered(&mut self, sql: &str, params: &[Value]) -> Res<usize> {
        let mut n = 0;
        self.0
            .query_each_ref(sql, params, |row| {
                for value in row {
                    std::hint::black_box(value);
                }
                n += 1;
                Ok(())
            })
            .map_err(clank_err)?;
        Ok(n)
    }
    fn rows(&mut self, sql: &str, params: &[Value]) -> Res<Vec<Vec<V>>> {
        let r = self.0.query(sql, params).map_err(clank_err)?;
        Ok(r.rows.iter().map(|row| row.iter().map(from_clank).collect()).collect())
    }
}

// ------------------------------------------------------------------- SQLite

pub struct Sqlite {
    path: PathBuf,
    sync: SyncMode,
}

impl Sqlite {
    /// Exits if the linked SQLite keeps memory statistics (see
    /// [`sqlite_memstatus_off`]): the numbers would measure a mutex.
    pub fn new(path: PathBuf, sync: SyncMode) -> Sqlite {
        static OFF: OnceLock<bool> = OnceLock::new();
        if !*OFF.get_or_init(sqlite_memstatus_off) {
            eprintln!(
                "clank-bench: this SQLite keeps memory statistics, so every allocation takes one \
                 global mutex. Build it with LIBSQLITE3_FLAGS=-DSQLITE_DEFAULT_MEMSTATUS=0 \
                 (.cargo/config.toml sets it for cargo in this repository)."
            );
            std::process::exit(1);
        }
        Sqlite { path, sync }
    }
}

pub fn sqlite_version() -> String {
    rusqlite::version().to_string()
}

/// Whether the linked SQLite was compiled with `SQLITE_DEFAULT_MEMSTATUS=0`.
/// The bundled build keeps memory statistics by default, and then every
/// SQLite allocation takes one global mutex, which serializes the threads
/// of a multi-threaded read.
pub fn sqlite_memstatus_off() -> bool {
    let c = rusqlite::Connection::open_in_memory().expect("open SQLite");
    let mut st = c.prepare("PRAGMA compile_options").expect("SQLite compile_options");
    let opts: Vec<String> = st
        .query_map([], |r| r.get(0))
        .expect("SQLite compile_options")
        .collect::<Result<_, _>>()
        .expect("SQLite compile_options");
    opts.iter().any(|o| o == "DEFAULT_MEMSTATUS=0")
}

impl Engine for Sqlite {
    /// WAL mode with `synchronous=FULL`; `fullfsync` follows the sync mode;
    /// a 1 GB page cache, so both engines hold the data in memory.
    fn connect(&self) -> Box<dyn Conn> {
        let c = rusqlite::Connection::open(&self.path).expect("open SQLite");
        let fullfsync = if self.sync == SyncMode::Full { "ON" } else { "OFF" };
        c.execute_batch(&format!(
            "PRAGMA journal_mode=WAL; PRAGMA synchronous=FULL; PRAGMA fullfsync={fullfsync}; \
             PRAGMA cache_size=-1000000;"
        ))
        .expect("SQLite pragmas");
        c.busy_timeout(Duration::from_secs(600)).expect("SQLite busy timeout");
        c.set_prepared_statement_cache_capacity(64);
        Box::new(SqliteConn(c))
    }
    fn checkpoint(&self) {
        let c = rusqlite::Connection::open(&self.path).expect("open SQLite");
        let mode: String = c.query_row("PRAGMA journal_mode", [], |row| row.get(0)).expect("SQLite journal");
        assert_eq!(mode, "wal");
        let status: (i64, i64, i64) = c
            .query_row("PRAGMA wal_checkpoint(TRUNCATE)", [], |row| Ok((row.get(0)?, row.get(1)?, row.get(2)?)))
            .expect("SQLite checkpoint");
        assert_eq!(status, (0, 0, 0), "SQLite did not truncate its WAL");
    }
    fn reopen(&mut self) {}
}

pub struct SqliteConn(rusqlite::Connection);

struct SqlP<'a>(&'a Value);

impl rusqlite::ToSql for SqlP<'_> {
    fn to_sql(&self) -> rusqlite::Result<rusqlite::types::ToSqlOutput<'_>> {
        use rusqlite::types::{ToSqlOutput, ValueRef};
        Ok(ToSqlOutput::Borrowed(match self.0 {
            Value::Null => ValueRef::Null,
            Value::Int(i) => ValueRef::Integer(*i),
            Value::Text(t) => ValueRef::Text(t),
            Value::Bool(b) => ValueRef::Integer(i64::from(*b)),
        }))
    }
}

fn sqlite_err(e: rusqlite::Error) -> Fail {
    Fail::Other(e.to_string())
}

fn from_sqlite(v: rusqlite::types::ValueRef<'_>) -> V {
    use rusqlite::types::ValueRef;
    match v {
        ValueRef::Null => V::Null,
        ValueRef::Integer(i) => V::Int(i),
        ValueRef::Real(x) => V::Real(x),
        ValueRef::Text(t) | ValueRef::Blob(t) => V::Text(t.to_vec()),
    }
}

impl SqliteConn {
    fn each(&mut self, sql: &str, params: &[Value], mut f: impl FnMut(&rusqlite::Row<'_>, usize)) -> Res<usize> {
        let mut st = self.0.prepare_cached(sql).map_err(sqlite_err)?;
        let cols = st.column_count();
        let mut rows = st.query(rusqlite::params_from_iter(params.iter().map(SqlP))).map_err(sqlite_err)?;
        let mut n = 0;
        while let Some(row) = rows.next().map_err(sqlite_err)? {
            f(row, cols);
            n += 1;
        }
        Ok(n)
    }
}

impl Conn for SqliteConn {
    fn exec(&mut self, sql: &str, params: &[Value]) -> Res<()> {
        if params.is_empty() && !sql.contains('?') {
            return self.0.execute_batch(sql).map_err(sqlite_err);
        }
        let mut st = self.0.prepare_cached(sql).map_err(sqlite_err)?;
        st.execute(rusqlite::params_from_iter(params.iter().map(SqlP))).map(drop).map_err(sqlite_err)
    }
    fn scan(&mut self, sql: &str, params: &[Value]) -> Res<usize> {
        self.each(sql, params, |row, cols| {
            for i in 0..cols {
                std::hint::black_box(row.get_ref(i).ok());
            }
        })
    }
    fn rows(&mut self, sql: &str, params: &[Value]) -> Res<Vec<Vec<V>>> {
        let mut out = Vec::new();
        self.each(sql, params, |row, cols| {
            out.push((0..cols).map(|i| row.get_ref(i).map_or(V::Null, from_sqlite)).collect());
        })?;
        Ok(out)
    }
}

// ------------------------------------------------------------------- DuckDB

#[cfg(feature = "duckdb")]
pub mod duck {
    use super::{Conn, Engine, Fail, Res, V};
    use clank::vfs::SyncMode;
    use clank::Value;
    use duckdb::types::{ToSqlOutput, ValueRef};
    use std::path::{Path, PathBuf};
    use std::sync::Mutex;

    /// An on-disk DuckDB database with its default settings (every core),
    /// except that with `SyncMode::Full` a commit syncs its log with
    /// F_FULLFSYNC on macOS (`fsync_mode = 'FULL'`), as ClankDB and SQLite
    /// do; otherwise with fsync (DuckDB's default).
    pub struct Duck {
        path: PathBuf,
        sync: SyncMode,
        root: Mutex<Option<duckdb::Connection>>,
    }

    fn connect(path: &Path, sync: SyncMode) -> duckdb::Result<duckdb::Connection> {
        let mode = if sync == SyncMode::Full { "FULL" } else { "STANDARD" };
        duckdb::Connection::open_with_flags(path, duckdb::Config::default().with("fsync_mode", mode)?)
    }

    pub fn open(dir: &Path, sync: SyncMode) -> Box<dyn Engine> {
        let path = dir.join("bench.duckdb");
        let c = connect(&path, sync).expect("open DuckDB");
        Box::new(Duck { path, sync, root: Mutex::new(Some(c)) })
    }

    pub fn version() -> String {
        let c = duckdb::Connection::open_in_memory().expect("open DuckDB");
        c.version().unwrap_or_default()
    }

    impl Engine for Duck {
        fn connect(&self) -> Box<dyn Conn> {
            let root = self.root.lock().expect("lock");
            let c = root.as_ref().expect("open").try_clone().expect("DuckDB connection");
            c.set_prepared_statement_cache_capacity(64);
            Box::new(DuckConn(c))
        }
        fn checkpoint(&self) {
            let root = self.root.lock().expect("lock");
            root.as_ref().expect("open").execute_batch("CHECKPOINT").expect("DuckDB checkpoint");
        }
        fn reopen(&mut self) {
            let mut root = self.root.lock().expect("lock");
            *root = None;
            *root = Some(connect(&self.path, self.sync).expect("reopen DuckDB"));
        }
    }

    pub struct DuckConn(pub duckdb::Connection);

    struct DuckP<'a>(&'a Value);

    impl duckdb::ToSql for DuckP<'_> {
        fn to_sql(&self) -> duckdb::Result<ToSqlOutput<'_>> {
            Ok(ToSqlOutput::Borrowed(match self.0 {
                Value::Null => ValueRef::Null,
                Value::Int(i) => ValueRef::BigInt(*i),
                Value::Text(t) => ValueRef::Text(t),
                Value::Bool(b) => ValueRef::Boolean(*b),
            }))
        }
    }

    fn duck_err(e: duckdb::Error) -> Fail {
        let m = e.to_string();
        if m.contains("onflict") {
            Fail::Conflict
        } else {
            Fail::Other(m)
        }
    }

    /// Days since 1970-01-01 as a civil date (Howard Hinnant's algorithm).
    fn civil(days: i64) -> (i64, i64, i64) {
        let z = days + 719_468;
        let era = z.div_euclid(146_097);
        let doe = z.rem_euclid(146_097);
        let yoe = (doe - doe / 1460 + doe / 36_524 - doe / 146_096) / 365;
        let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
        let mp = (5 * doy + 2) / 153;
        let d = doy - (153 * mp + 2) / 5 + 1;
        let m = if mp < 10 { mp + 3 } else { mp - 9 };
        (yoe + era * 400 + i64::from(m <= 2), m, d)
    }

    /// DuckDB's typed values, in the text form SQLite and ClankDB store.
    pub fn from_duck(v: ValueRef<'_>) -> V {
        match v {
            ValueRef::Null => V::Null,
            ValueRef::Boolean(b) => V::Int(i64::from(b)),
            ValueRef::TinyInt(i) => V::Int(i64::from(i)),
            ValueRef::SmallInt(i) => V::Int(i64::from(i)),
            ValueRef::Int(i) => V::Int(i64::from(i)),
            ValueRef::BigInt(i) => V::Int(i),
            ValueRef::HugeInt(i) => i64::try_from(i).map_or(V::Real(i as f64), V::Int),
            ValueRef::UTinyInt(i) => V::Int(i64::from(i)),
            ValueRef::USmallInt(i) => V::Int(i64::from(i)),
            ValueRef::UInt(i) => V::Int(i64::from(i)),
            ValueRef::UBigInt(i) => i64::try_from(i).map_or(V::Real(i as f64), V::Int),
            ValueRef::Float(x) => V::Real(f64::from(x)),
            ValueRef::Double(x) => V::Real(x),
            ValueRef::Text(t) | ValueRef::Blob(t) => V::Text(t.to_vec()),
            ValueRef::Date32(d) => {
                let (y, m, d) = civil(i64::from(d));
                V::Text(format!("{y:04}-{m:02}-{d:02}").into_bytes())
            },
            ValueRef::Timestamp(unit, t) => {
                let us = unit.to_micros(t);
                let secs = us.div_euclid(1_000_000);
                let (y, m, d) = civil(secs.div_euclid(86_400));
                let s = secs.rem_euclid(86_400);
                V::Text(format!("{y:04}-{m:02}-{d:02} {:02}:{:02}:{:02}", s / 3600, s / 60 % 60, s % 60).into_bytes())
            },
            other => V::Text(format!("{other:?}").into_bytes()),
        }
    }

    impl DuckConn {
        fn each(&mut self, sql: &str, params: &[Value], mut f: impl FnMut(&duckdb::Row<'_>, usize)) -> Res<usize> {
            let mut st = self.0.prepare_cached(sql).map_err(duck_err)?;
            let mut rows = st.query(duckdb::params_from_iter(params.iter().map(DuckP))).map_err(duck_err)?;
            let cols = rows.as_ref().map_or(0, |s| s.column_count());
            let mut n = 0;
            while let Some(row) = rows.next().map_err(duck_err)? {
                f(row, cols);
                n += 1;
            }
            Ok(n)
        }
    }

    impl Conn for DuckConn {
        fn exec(&mut self, sql: &str, params: &[Value]) -> Res<()> {
            if params.is_empty() && !sql.contains('?') {
                return self.0.execute_batch(sql).map_err(duck_err);
            }
            let mut st = self.0.prepare_cached(sql).map_err(duck_err)?;
            st.execute(duckdb::params_from_iter(params.iter().map(DuckP))).map(drop).map_err(duck_err)
        }
        fn scan(&mut self, sql: &str, params: &[Value]) -> Res<usize> {
            self.each(sql, params, |row, cols| {
                for i in 0..cols {
                    std::hint::black_box(row.get_ref(i).ok());
                }
            })
        }
        fn rows(&mut self, sql: &str, params: &[Value]) -> Res<Vec<Vec<V>>> {
            let mut out = Vec::new();
            self.each(sql, params, |row, cols| {
                out.push((0..cols).map(|i| row.get_ref(i).map_or(V::Null, from_duck)).collect());
            })?;
            Ok(out)
        }
        fn append(&mut self, table: &str, rows: &mut dyn Iterator<Item = Vec<Value>>) -> Option<Res<()>> {
            let r = (|| {
                let mut app = self.0.appender(table).map_err(duck_err)?;
                for row in rows {
                    app.append_row(duckdb::appender_params_from_iter(row.iter().map(DuckP))).map_err(duck_err)?;
                }
                app.flush().map_err(duck_err)
            })();
            Some(r)
        }
    }
}

#[cfg(not(feature = "duckdb"))]
pub mod duck {
    use super::Engine;
    use clank::vfs::SyncMode;
    use std::path::Path;

    pub fn open(_: &Path, _: SyncMode) -> Box<dyn Engine> {
        panic!("this build has no DuckDB: build with `--features duckdb`")
    }

    pub fn version() -> String {
        String::new()
    }
}

#[cfg(test)]
mod tests {
    /// `.cargo/config.toml` reaches the bundled SQLite's build, so the bench
    /// compares against SQLite without the memory-statistics mutex.
    #[test]
    fn sqlite_keeps_no_memory_statistics() {
        assert!(super::sqlite_memstatus_off());
    }
}
