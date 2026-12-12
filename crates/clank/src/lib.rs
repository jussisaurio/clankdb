//! ClankDB: a proof-first, in-process SQL database.
//!
//! ```no_run
//! let db = clank::Database::open("data.clank").unwrap();
//! let mut c = db.connect();
//! c.execute("CREATE TABLE t (id INTEGER PRIMARY KEY, v TEXT)").unwrap();
//! c.execute_with("INSERT INTO t VALUES (?, ?)", &[1.into(), "one".into()]).unwrap();
//! let r = c.query("SELECT v FROM t WHERE id = 1", &[]).unwrap();
//! assert_eq!(r.rows[0][0], "one".into());
//! ```
//!
//! Architecture (see DESIGN.md): verified kernels (`clank-spec`,
//! `clank-store`, `clank-txn`, `clank-wal`, `clank-exec`) wired together by
//! this crate. Writers run optimistic transactions against immutable
//! snapshots; a commit lane validates them in deterministic epoch batches
//! (proved serializable), and the verified engine machine
//! (`clank-durable`) makes each epoch durable with one fsync, publishes the
//! new snapshot only then, and decides when to checkpoint.
// One `unsafe` call, listed in checks/allows.txt: `vfs::barrier_fsync`.
#![deny(unsafe_code)]
pub mod catalog;
pub mod commit;
pub mod durability;
pub mod epoch;
pub mod error;
pub mod mem;
pub mod optimizer;
pub mod pages;
pub mod sim;
pub mod sql;
pub mod state;
pub mod txn;
pub mod vfs;

pub use clank_exec::ValRef as ValueRef;
pub use clank_spec::{ColType, TableDef, Value};
pub use error::{Error, Result};
pub use mem::MemLimits;
pub use sql::{Output, QueryResult};
pub use txn::ScanPolicy;

use commit::{CMsg, Pipeline, Started, Tunables};
use mem::Budget;
use state::DbState;
use std::collections::HashMap;
use std::path::Path;
use std::sync::mpsc::Sender;
use std::sync::{Arc, Mutex, PoisonError};
use std::thread::JoinHandle;
use txn::{RowIds, Txn};
use vfs::{StdVfs, Vfs};

/// Engine tunables.
#[derive(Clone, Debug)]
pub struct Options {
    /// Start a checkpoint once the log has grown by this many bytes since
    /// the last rotation. A checkpoint starts a new log generation and,
    /// once it is durable, removes the generations it covers. `u64::MAX`
    /// disables automatic checkpoints.
    pub checkpoint_bytes: u64,
    /// Maximum transactions validated per epoch.
    pub max_batch: usize,
    /// Commit history kept for validation: the write sets of at most this
    /// many epochs... A transaction whose snapshot is older than the
    /// history fails with a conflict.
    pub history_epochs: usize,
    /// ...and at most this many keys in total.
    pub history_keys: usize,
    /// Retries of an autocommit statement after a serialization conflict.
    pub autocommit_retries: u32,
    /// Memory limits per statement, transaction and database (see `mem`).
    /// A statement whose query collections would exceed one fails with
    /// `Error::OutOfMemory`. The limits count the vectors the query
    /// kernels grow; row contents, the buffer pool and the transaction's
    /// write buffer are not counted yet.
    pub memory: MemLimits,
    /// Deterministic simulation: no background threads; a connection that
    /// would wait steps the engine itself, in an order drawn from this
    /// seed. Use one thread per database.
    pub sim: Option<u64>,
    /// Leaves the buffer pool keeps in memory between statements. The pool
    /// writes the leaves it evicts to the page file (a cache for this
    /// process only). Primary scans pin up to pool_pages.clamp(1, 1024)
    /// leaves per window. This does not bound result or checkpoint bytes.
    pub pool_pages: usize,
    /// Optional per-database scan policy. Applies to reads and DML.
    pub scan_policy: Option<Arc<dyn ScanPolicy>>,
}

impl Default for Options {
    fn default() -> Self {
        Options {
            checkpoint_bytes: 64 << 20,
            max_batch: 4096,
            history_epochs: 4096,
            history_keys: 1 << 22,
            autocommit_retries: 64,
            memory: MemLimits::default(),
            sim: None,
            pool_pages: 65_536,
            scan_policy: None,
        }
    }
}

struct Inner {
    pipe: Arc<Pipeline>,
    tx: Sender<CMsg>,
    rowids: RowIds,
    /// The database memory budget: the parent of every transaction's (none
    /// without a database limit).
    mem: Option<Arc<Budget>>,
    opts: Options,
    threads: Mutex<Vec<JoinHandle<()>>>,
    // Last to drop, after shutdown and the pipeline handles.
    _lock: vfs::DatabaseLock,
}

impl Drop for Inner {
    fn drop(&mut self) {
        let threads = std::mem::take(&mut *self.threads.lock().unwrap_or_else(PoisonError::into_inner));
        self.pipe.shutdown(&self.tx, threads);
    }
}

/// An open database. Cheap to clone; closes when the last handle (including
/// connections) is dropped.
#[derive(Clone)]
pub struct Database {
    inner: Arc<Inner>,
}

/// Statistics about the open process.
#[derive(Clone, Debug)]
pub struct OpenInfo {
    pub replayed_records: u64,
    pub epoch: u64,
}

impl Database {
    /// Open (or create) a database stored in directory `path`. Opening
    /// reads the latest checkpoint and replays the log after it, so it
    /// takes time and memory in proportion to the data.
    /// First creation needs readable, syncable parent directories. See
    /// [`StdVfs`] for the path durability assumptions.
    pub fn open(path: impl AsRef<Path>) -> Result<Database> {
        Self::open_with(Arc::new(StdVfs::new(path.as_ref())?), Options::default())
    }

    pub fn open_with(vfs: Arc<dyn Vfs>, opts: Options) -> Result<Database> {
        Self::open_info(vfs, opts).map(|(db, _)| db)
    }

    pub fn open_info(vfs: Arc<dyn Vfs>, opts: Options) -> Result<(Database, OpenInfo)> {
        let guard = vfs.lock_database()?; // trust-site:open.lock
        let sim = opts.sim.is_some();
        let pages = pages::PageCache::open_locked(&vfs, opts.pool_pages, sim, guard.clone())?;
        let mut rec = durability::open_and_recover(&vfs, Arc::new(pages), sim)?;
        rec.state.scan_policy = opts.scan_policy.clone();
        let info = OpenInfo { replayed_records: rec.replayed_records, epoch: rec.state.epoch };
        let tun = Tunables {
            max_batch: opts.max_batch,
            history_epochs: opts.history_epochs,
            history_keys: opts.history_keys,
            checkpoint_bytes: opts.checkpoint_bytes,
        };
        let Started { pipe, tx, threads } = commit::start(rec, tun, opts.sim)?;
        let inner = Inner {
            pipe,
            tx,
            rowids: RowIds::default(),
            mem: Budget::nest(None, opts.memory.database),
            opts,
            threads: Mutex::new(threads),
            _lock: guard,
        };
        Ok((Database { inner: Arc::new(inner) }, info))
    }

    pub fn connect(&self) -> Connection {
        Connection {
            sess: Session {
                inner: self.inner.clone(),
                txn: None,
                min_epoch: 0,
                snap: Default::default(),
                plans_built: 0,
            },
            cache: HashMap::new(),
        }
    }

    /// Write a checkpoint now and garbage-collect old log generations.
    /// Cleanup can return an I/O error after the new checkpoint is
    /// durable. Retrying requests a fresh checkpoint. Never assume that
    /// older logs are still available after an error.
    pub fn checkpoint(&self) -> Result<()> {
        self.inner.pipe.checkpoint()
    }

    /// Append the latest published database snapshot to an exclusively
    /// owned image file. Persist the returned token and sync the directory
    /// before relying on it. This does not change automatic checkpoints.
    pub fn write_snapshot(&self, images: &mut pages::image::TreeFile) -> Result<Vec<u8>> {
        self.inner.pipe.check()?;
        images.append_snapshot(&self.inner.pipe.state().load_full())
    }

    /// The epoch of the latest durable, published snapshot.
    pub fn epoch(&self) -> u64 {
        self.inner.pipe.state().load().epoch
    }

    /// Table definitions in the latest snapshot.
    pub fn tables(&self) -> Vec<Arc<TableDef>> {
        self.inner.pipe.state().load().catalog.tables().cloned().collect()
    }

    /// Bytes appended to the current log generation.
    pub fn log_bytes(&self) -> u64 {
        self.inner.pipe.log_bytes()
    }

    /// Bytes charged to the database memory budget now (by running
    /// statements). Always 0 without a database limit: a level without a
    /// limit is not counted (see `mem::Budget::nest`).
    pub fn memory_used(&self) -> usize {
        self.inner.mem.as_ref().map_or(0, |m| m.used())
    }
}

/// `CREATE TABLE` text for a definition.
pub fn table_sql(def: &TableDef) -> String {
    let one = match def.pk.as_slice() {
        [p] => usize::try_from(*p).ok(),
        _ => None,
    };
    let mut cols: Vec<String> = def
        .cols
        .iter()
        .enumerate()
        .map(|(i, c)| {
            let mut s = format!(
                "{} {}",
                String::from_utf8_lossy(&c.name),
                if c.ty == ColType::Int { "INTEGER" } else { "TEXT" }
            );
            if one == Some(i) {
                s.push_str(" PRIMARY KEY");
            } else if c.not_null {
                s.push_str(" NOT NULL");
            }
            s
        })
        .collect();
    if def.pk.len() > 1 {
        let names: Vec<String> = def
            .pk
            .iter()
            .filter_map(|&p| def.cols.get(usize::try_from(p).ok()?))
            .map(|c| String::from_utf8_lossy(&c.name).into_owned())
            .collect();
        cols.push(format!("PRIMARY KEY ({})", names.join(", ")));
    }
    format!("CREATE TABLE {} ({})", def.name_str(), cols.join(", "))
}

/// A session. Not shared between threads; open one per thread.
pub struct Connection {
    sess: Session,
    /// The statements of each SQL text run lately, with their plans.
    cache: HashMap<String, Vec<sql::Prepared>>,
}

/// A commit sent by [`Connection::commit_pending`].
pub struct PendingCommit {
    inner: Arc<Inner>,
    p: commit::Pending,
}

impl PendingCommit {
    /// Wait for the commit's outcome: `Ok` once it is durable.
    pub fn outcome(self) -> Result<()> {
        self.inner.pipe.outcome(self.p).map(|_| ())
    }
}

/// A connection's state apart from its statement cache.
struct Session {
    inner: Arc<Inner>,
    txn: Option<Txn>,
    /// After a conflict: do not start from a snapshot older than this.
    min_epoch: u64,
    /// The last published state seen, and this connection's private copy of
    /// it. Statements reference-count the private copy, so connections on
    /// different cores never write to a shared cache line to read.
    snap: state::SessionSnapshot,
    /// SELECT plans built (see `Connection::plans_built`).
    plans_built: u64,
}

const CACHE_MAX: usize = 256;

impl Connection {
    /// Execute one or more statements; returns the last one's output.
    pub fn execute(&mut self, sql: &str) -> Result<Output> {
        self.execute_with(sql, &[])
    }

    /// Execute with parameters. The parsed statements of `sql` are cached,
    /// along with SELECT plans and UPDATE bindings. Each execution checks
    /// definitions against its transaction and supplies fresh parameters.
    pub fn execute_with(&mut self, sql: &str, params: &[Value]) -> Result<Output> {
        self.with_prepared(sql, |session, stmts| session.run_all(stmts, params))
    }

    #[inline]
    fn with_prepared<T>(
        &mut self,
        sql: &str,
        run: impl FnOnce(&mut Session, &mut [sql::Prepared]) -> Result<T>,
    ) -> Result<T> {
        if let Some(stmts) = self.cache.get_mut(sql) {
            return run(&mut self.sess, stmts);
        }
        let stmts = sql::prepare(sql)?;
        if self.cache.len() >= CACHE_MAX {
            self.cache.clear();
        }
        let stmts = self.cache.entry(sql.to_string()).or_insert(stmts);
        run(&mut self.sess, stmts)
    }

    /// Run a query and return its rows.
    pub fn query(&mut self, sql: &str, params: &[Value]) -> Result<QueryResult> {
        match self.execute_with(sql, params)? {
            Output::Rows(r) => Ok(r),
            _ => Err(Error::Txn("statement returned no rows".into())),
        }
    }

    /// Visit rows from one snapshot, one leaf of results at a time. Supports
    /// a single-table SELECT in scan order with WHERE, LIMIT and OFFSET.
    /// Blocking operators, joins and multiple statements are rejected.
    /// An error stops delivery. Earlier callbacks may already have run.
    pub fn query_each(
        &mut self,
        sql: &str,
        params: &[Value],
        mut visit: impl FnMut(&[Value]) -> Result<()>,
    ) -> Result<()> {
        self.visit_rows(sql, params, sql::query::Visitor::Rows(&mut visit))
    }

    /// Like query_each, with text columns borrowed for the duration of a
    /// callback. Rows are delivered individually. Earlier callbacks may
    /// have run before an error, even within the same leaf. A callback
    /// error stops evaluation before any later SQL error. Computed text
    /// may be owned and its payload is outside the statement budget.
    pub fn query_each_ref(
        &mut self,
        sql: &str,
        params: &[Value],
        mut visit: impl FnMut(&[ValueRef<'_>]) -> Result<()>,
    ) -> Result<()> {
        self.visit_rows(sql, params, sql::query::Visitor::Refs(&mut visit))
    }

    fn visit_rows(&mut self, sql: &str, params: &[Value], visit: sql::query::Visitor<'_>) -> Result<()> {
        self.with_prepared(sql, |session, stmts| {
            if let Some(txn) = &mut session.txn {
                return sql::query::stream(txn, stmts, params, &mut session.plans_built, visit);
            }
            session.inner.pipe.check()?;
            let snap = session.snapshot();
            let mut txn = Txn::begin_query(snap, session.inner.mem.as_ref(), session.inner.opts.memory);
            sql::query::stream(&mut txn, stmts, params, &mut session.plans_built, visit)
        })
    }

    pub fn in_transaction(&self) -> bool {
        self.sess.txn.is_some()
    }

    /// Commit the open transaction without waiting for it: the transaction
    /// is sent to the commit lane, and the connection can begin the next
    /// one. The handle waits for the outcome, which is what `COMMIT` would
    /// return. Commits sent this way can be decided in one batch. A
    /// conflict reported through the handle does not make this connection
    /// wait for newer snapshots, as one reported by `COMMIT` does.
    pub fn commit_pending(&mut self) -> Result<PendingCommit> {
        let t = self.sess.txn.take().ok_or_else(|| Error::Txn("no transaction is active".into()))?;
        let inner = self.sess.inner.clone();
        let p = inner.pipe.send(t, &inner.tx);
        Ok(PendingCommit { inner, p })
    }

    /// The number of SELECT plans this connection has built. A run that
    /// reuses a cached plan does not build one.
    pub fn plans_built(&self) -> u64 {
        self.sess.plans_built
    }
}

impl Session {
    fn run_all(&mut self, stmts: &mut [sql::Prepared], params: &[Value]) -> Result<Output> {
        let mut out = Output::Ok;
        for p in stmts {
            out = self.run(p, params)?;
        }
        Ok(out)
    }

    fn snapshot(&mut self) -> Arc<DbState> {
        let pipe = &self.inner.pipe;
        {
            // `load` borrows without touching the shared reference count.
            let cur = pipe.state().load();
            if cur.epoch < self.min_epoch {
                drop(cur);
                pipe.wait_published(self.min_epoch);
                self.min_epoch = 0;
            } else if let Some(private) = self.snap.lookup(&cur) {
                return private;
            }
        }
        self.snap.refresh(pipe.state().load_full())
    }

    fn commit(&mut self, t: txn::Finished) -> Result<u64> {
        let pipe = &self.inner.pipe;
        let r = pipe.outcome(pipe.send_finished(t, &self.inner.tx));
        if let Err(Error::Conflict) = &r {
            self.min_epoch = self.inner.pipe.validated();
        }
        r
    }

    fn run(&mut self, p: &mut sql::Prepared, params: &[Value]) -> Result<Output> {
        if let Some(c) = sql::control(p.ast())? {
            return match c {
                sql::Control::Begin => {
                    if self.txn.is_some() {
                        return Err(Error::Txn("cannot start a transaction within a transaction".into()));
                    }
                    self.inner.pipe.check()?;
                    self.txn = Some(Txn::begin_sql(self.snapshot(), self.inner.mem.as_ref(), self.inner.opts.memory));
                    Ok(Output::Ok)
                },
                sql::Control::Commit => {
                    let t = self.txn.take().ok_or_else(|| Error::Txn("no transaction is active".into()))?;
                    self.commit(t.finish()).map(|_| Output::Ok)
                },
                sql::Control::Rollback => {
                    self.txn.take().ok_or_else(|| Error::Txn("no transaction is active".into()))?;
                    Ok(Output::Ok)
                },
            };
        }
        if let Some(t) = &mut self.txn {
            return sql::exec_stmt(t, &self.inner.rowids, p, params, &mut self.plans_built);
        }
        // Autocommit: a statement is its own transaction, retried on conflict
        // against a fresh snapshot.
        let mut attempt = 0;
        loop {
            self.inner.pipe.check()?;
            let snap = self.snapshot();
            let (mem, limits) = (self.inner.mem.as_ref(), self.inner.opts.memory);
            // Queries commit at their snapshot. No read set, commit
            // job, or retry is needed. Never let a query publish writes.
            if p.is_query() {
                let mut t = Txn::begin_query(snap, mem, limits);
                let out = sql::exec_stmt(&mut t, &self.inner.rowids, p, params, &mut self.plans_built)?;
                if !t.is_read_only() {
                    return Err(Error::Txn("a query cannot write".into()));
                }
                return Ok(out);
            }
            let t = Txn::begin(snap, mem, limits);
            let (out, t) = sql::exec_final(t, &self.inner.rowids, p, params, &mut self.plans_built)?;
            match self.commit(t) {
                Ok(_) => return Ok(out),
                Err(Error::Conflict) if attempt < self.inner.opts.autocommit_retries => {
                    attempt += 1;
                    std::thread::yield_now();
                },
                Err(e) => return Err(e),
            }
        }
    }
}
