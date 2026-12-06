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
//! snapshots; one committer thread validates them in deterministic epoch
//! batches (proved serializable), a log thread makes each epoch durable with
//! one fsync, and only then is the new snapshot published.
#![forbid(unsafe_code)]
pub mod catalog;
pub mod commit;
pub mod durability;
pub mod error;
pub mod mem;
pub mod sql;
pub mod state;
pub mod txn;
pub mod vfs;

pub use clank_spec::{ColType, TableDef, Value};
pub use error::{Error, Result};
pub use mem::MemLimits;
pub use sql::{Output, QueryResult};

use arc_swap::ArcSwap;
use clank_durable::ckpt::Checkpointer;
use commit::{CMsg, EpochSignal, Poison, Tunables};
use mem::Budget;
use sqlparser::ast::Statement;
use state::DbState;
use std::collections::HashMap;
use std::path::Path;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::mpsc::{sync_channel, Sender, SyncSender, TrySendError};
use std::sync::{Arc, Mutex};
use std::thread::JoinHandle;
use txn::{RowIds, Txn};
use vfs::{StdVfs, Vfs};

/// Engine tunables.
#[derive(Clone, Debug)]
pub struct Options {
    /// Write a checkpoint (and truncate the log) once this many log bytes
    /// have accumulated. `u64::MAX` disables automatic checkpoints.
    pub checkpoint_bytes: u64,
    /// Maximum transactions validated per epoch.
    pub max_batch: usize,
    /// Commit history kept for validation (older snapshots abort).
    pub history_epochs: usize,
    pub history_keys: usize,
    /// Retries of an autocommit statement after a serialization conflict.
    pub autocommit_retries: u32,
    /// Memory limits for statements (see `mem`). A statement that would
    /// exceed one fails with `Error::OutOfMemory`.
    pub memory: MemLimits,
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
        }
    }
}

/// The verified checkpointer (`clank_durable::ckpt`) and its files.
struct CkptState {
    m: Checkpointer,
    files: durability::Files,
}

/// State shared by connections and the background checkpointer.
struct Core {
    state: Arc<ArcSwap<DbState>>,
    tx: Sender<CMsg>,
    poison: Arc<Poison>,
    log_bytes: Arc<AtomicU64>,
    signal: Arc<EpochSignal>,
    ckpt: Mutex<CkptState>,
    rowids: RowIds,
}

impl Core {
    #[expect(clippy::disallowed_methods, reason = "driver: listed in checks/effects.txt")]
    fn checkpoint(&self) -> Result<()> {
        let mut ck = self.ckpt.lock().unwrap();
        self.poison.check()?;
        let (rtx, rrx) = sync_channel(1);
        self.tx.send(CMsg::Rotate(rtx)).map_err(|_| Error::Closed)?;
        let (state, gen) = rrx.recv().map_err(|_| Error::Closed)??;
        // Checkpoint `gen` holds the state at the rotation boundary; log
        // generations >= `gen` hold everything after it.
        let (image, blocks) = durability::checkpoint_image(&state, gen)?;
        let CkptState { m, files } = &mut *ck;
        durability::run_checkpoint(m, files, gen, state.epoch, gen, image, blocks)?;
        Ok(())
    }
}

struct Inner {
    core: Arc<Core>,
    /// The database memory budget: the parent of every transaction's (none
    /// without a database limit).
    mem: Option<Arc<Budget>>,
    opts: Options,
    threads: Mutex<Vec<JoinHandle<()>>>,
    nudge: Mutex<Option<SyncSender<()>>>,
    ckpt_thread: Mutex<Option<JoinHandle<()>>>,
}

impl Inner {
    fn nudge(&self) {
        if self.core.log_bytes.load(Ordering::Relaxed) >= self.opts.checkpoint_bytes {
            if let Some(n) = &*self.nudge.lock().unwrap() {
                match n.try_send(()) {
                    Ok(()) | Err(TrySendError::Full(())) | Err(TrySendError::Disconnected(())) => {},
                }
            }
        }
    }
}

impl Drop for Inner {
    fn drop(&mut self) {
        drop(self.nudge.lock().unwrap().take());
        if let Some(h) = self.ckpt_thread.lock().unwrap().take() {
            let _ = h.join();
        }
        let _ = self.core.tx.send(CMsg::Shutdown);
        for h in self.threads.lock().unwrap().drain(..) {
            let _ = h.join();
        }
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
    /// Open (or create) a database stored in directory `path`.
    pub fn open(path: impl AsRef<Path>) -> Result<Database> {
        Self::open_with(Arc::new(StdVfs::new(path.as_ref())?), Options::default())
    }

    pub fn open_with(vfs: Arc<dyn Vfs>, opts: Options) -> Result<Database> {
        Self::open_info(vfs, opts).map(|(db, _)| db)
    }

    #[expect(clippy::disallowed_methods, reason = "driver: listed in checks/effects.txt")]
    pub fn open_info(vfs: Arc<dyn Vfs>, opts: Options) -> Result<(Database, OpenInfo)> {
        let rec = durability::open_and_recover(&vfs)?;
        let info = OpenInfo { replayed_records: rec.replayed_records, epoch: rec.state.epoch };
        let published = Arc::new(ArcSwap::from_pointee(rec.state.clone()));
        let poison = Arc::new(Poison::default());
        let log_bytes = Arc::new(AtomicU64::new(0));
        let signal = Arc::new(EpochSignal::default());
        let (tx, rx) = std::sync::mpsc::channel();
        let tun = Tunables {
            max_batch: opts.max_batch,
            history_epochs: opts.history_epochs,
            history_keys: opts.history_keys,
        };
        let threads = commit::spawn(
            rx,
            rec.state,
            rec.writer,
            rec.log,
            published.clone(),
            poison.clone(),
            log_bytes.clone(),
            signal.clone(),
            tun,
        );
        let core = Arc::new(Core {
            state: published,
            tx,
            poison,
            log_bytes,
            signal,
            ckpt: Mutex::new(CkptState { m: rec.ckpt, files: rec.ckpt_files }),
            rowids: RowIds::default(),
        });
        let (ntx, nrx) = sync_channel::<()>(1);
        let c2 = core.clone();
        let ckpt_thread = std::thread::Builder::new()
            .name("clank-ckpt".into())
            .spawn(move || {
                while nrx.recv().is_ok() {
                    if let Err(e) = c2.checkpoint() {
                        // A failed checkpoint loses nothing: the manifest
                        // still names the previous checkpoint and logs.
                        eprintln!("clank: checkpoint failed: {e}");
                    }
                }
            })
            .map_err(Error::from)?;
        let inner = Inner {
            core,
            mem: Budget::nest(None, opts.memory.database),
            opts,
            threads: Mutex::new(threads),
            nudge: Mutex::new(Some(ntx)),
            ckpt_thread: Mutex::new(Some(ckpt_thread)),
        };
        Ok((Database { inner: Arc::new(inner) }, info))
    }

    pub fn connect(&self) -> Connection {
        Connection { inner: self.inner.clone(), txn: None, cache: HashMap::new(), min_epoch: 0, snap: None }
    }

    /// Write a checkpoint now and garbage-collect old log generations.
    pub fn checkpoint(&self) -> Result<()> {
        self.inner.core.checkpoint()
    }

    /// The epoch of the latest durable, published snapshot.
    pub fn epoch(&self) -> u64 {
        self.inner.core.state.load().epoch
    }

    /// Table definitions in the latest snapshot.
    pub fn tables(&self) -> Vec<Arc<TableDef>> {
        self.inner.core.state.load().catalog.tables().cloned().collect()
    }

    /// Bytes appended to the current log generation.
    pub fn log_bytes(&self) -> u64 {
        self.inner.core.log_bytes.load(Ordering::Relaxed)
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
    let cols: Vec<String> = def
        .cols
        .iter()
        .enumerate()
        .map(|(i, c)| {
            let mut s = format!(
                "{} {}",
                String::from_utf8_lossy(&c.name),
                if c.ty == ColType::Int { "INTEGER" } else { "TEXT" }
            );
            if def.pk == Some(i as u32) {
                s.push_str(" PRIMARY KEY");
            } else if c.not_null {
                s.push_str(" NOT NULL");
            }
            s
        })
        .collect();
    format!("CREATE TABLE {} ({})", def.name_str(), cols.join(", "))
}

/// A session. Not shared between threads; open one per thread.
pub struct Connection {
    inner: Arc<Inner>,
    txn: Option<Txn>,
    cache: HashMap<String, Arc<Vec<Statement>>>,
    /// After a conflict: do not start from a snapshot older than this.
    min_epoch: u64,
    /// The last published state seen, and this connection's private copy of
    /// it. Statements reference-count the private copy, so connections on
    /// different cores never write to a shared cache line to read.
    snap: Option<(Arc<DbState>, Arc<DbState>)>,
}

const CACHE_MAX: usize = 256;

impl Connection {
    /// Execute one or more statements; returns the last one's output.
    pub fn execute(&mut self, sql: &str) -> Result<Output> {
        self.execute_with(sql, &[])
    }

    pub fn execute_with(&mut self, sql: &str, params: &[Value]) -> Result<Output> {
        let stmts = match self.cache.get(sql) {
            Some(s) => s.clone(),
            None => {
                let s = Arc::new(sql::parse(sql)?);
                if self.cache.len() >= CACHE_MAX {
                    self.cache.clear();
                }
                self.cache.insert(sql.to_string(), s.clone());
                s
            },
        };
        let mut out = Output::Ok;
        for s in stmts.iter() {
            out = self.run(s, params)?;
        }
        Ok(out)
    }

    /// Run a query and return its rows.
    pub fn query(&mut self, sql: &str, params: &[Value]) -> Result<QueryResult> {
        match self.execute_with(sql, params)? {
            Output::Rows(r) => Ok(r),
            _ => Err(Error::Txn("statement returned no rows".into())),
        }
    }

    pub fn in_transaction(&self) -> bool {
        self.txn.is_some()
    }

    fn snapshot(&mut self) -> Arc<DbState> {
        let core = &self.inner.core;
        {
            // `load` borrows without touching the shared reference count.
            let cur = core.state.load();
            if cur.epoch < self.min_epoch {
                drop(cur);
                core.signal.wait_published(self.min_epoch, std::time::Duration::from_secs(1));
                self.min_epoch = 0;
            } else if let Some((shared, private)) = &self.snap {
                if Arc::ptr_eq(shared, &cur) {
                    return private.clone();
                }
            }
        }
        let shared = core.state.load_full();
        let private = Arc::new(shared.private_copy());
        self.snap = Some((shared, private.clone()));
        private
    }

    fn commit(&mut self, t: Txn) -> Result<u64> {
        let r = txn::commit(t, &self.inner.core.tx);
        match &r {
            Ok(_) => self.inner.nudge(),
            Err(Error::Conflict) => self.min_epoch = self.inner.core.signal.validated(),
            Err(_) => {},
        }
        r
    }

    fn run(&mut self, s: &Statement, params: &[Value]) -> Result<Output> {
        if let Some(c) = sql::control(s)? {
            return match c {
                sql::Control::Begin => {
                    if self.txn.is_some() {
                        return Err(Error::Txn("cannot start a transaction within a transaction".into()));
                    }
                    self.inner.core.poison.check()?;
                    self.txn = Some(Txn::begin(self.snapshot(), self.inner.mem.as_ref(), self.inner.opts.memory));
                    Ok(Output::Ok)
                },
                sql::Control::Commit => {
                    let t = self.txn.take().ok_or_else(|| Error::Txn("no transaction is active".into()))?;
                    self.commit(t).map(|_| Output::Ok)
                },
                sql::Control::Rollback => {
                    self.txn.take().ok_or_else(|| Error::Txn("no transaction is active".into()))?;
                    Ok(Output::Ok)
                },
            };
        }
        if let Some(t) = &mut self.txn {
            return sql::exec_stmt(t, &self.inner.core.rowids, s, params);
        }
        // Autocommit: a statement is its own transaction, retried on conflict
        // against a fresh snapshot.
        let mut attempt = 0;
        loop {
            self.inner.core.poison.check()?;
            let mut t = Txn::begin(self.snapshot(), self.inner.mem.as_ref(), self.inner.opts.memory);
            let out = sql::exec_stmt(&mut t, &self.inner.core.rowids, s, params)?;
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
