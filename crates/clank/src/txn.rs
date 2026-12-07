//! Transactions: snapshot reads, buffered writes, read-set tracking.
//!
//! A transaction reads one published snapshot (plus its own writes) and
//! records every key range it reads. At commit it submits
//! `(snapshot epoch, read ranges, written keys)`; the verified
//! `validate_batch` commits it iff no transaction committed after its
//! snapshot wrote into a range it read. That rule is exactly what the
//! serializability theorem in `clank-txn` is proved for.
use crate::catalog::Catalog;
use crate::commit::{CMsg, CommitJob, Ddl};
use crate::error::{Error, Result};
use crate::mem::{Budget, MemLimits};
use crate::state::{DbState, Table};
use clank_spec::{GKey, KeyOp, KeyRange, TableDef, Value, CATALOG_KEY, CATALOG_TABLE};
use clank_store::{apply_checked, LeafSlice, Storage};
use clank_txn::{CommitRequest, OpRuns};
use std::alloc::Allocator;
use std::collections::{BTreeMap, HashMap};
use std::sync::mpsc::Sender;
use std::sync::{Arc, Mutex};

pub type Ops = BTreeMap<i64, Option<Vec<Value>>>;

pub struct TxnTable {
    /// Snapshot table with this transaction's writes applied.
    pub cur: Arc<Table>,
    /// The statements' batches, folded into one at commit (verified).
    pub ops: OpRuns,
}

pub struct Txn {
    pub snap: Arc<DbState>,
    pub catalog: Arc<Catalog>,
    pub ddl: Vec<Ddl>,
    pub tables: BTreeMap<u32, TxnTable>,
    pub reads: Vec<KeyRange>,
    /// The budget this transaction's statements are counted in: its own,
    /// or the database's if it has no limit (none: no limit at all).
    pub mem: Option<Arc<Budget>>,
    /// The limit of each statement's budget (inside `mem`).
    pub query_mem: usize,
}

/// Statement-level write buffer (statements are atomic).
#[derive(Default)]
pub struct StmtWrites {
    pub tables: BTreeMap<u32, Ops>,
}

impl StmtWrites {
    pub fn put(&mut self, table: u32, key: i64, row: Option<Vec<Value>>) {
        self.tables.entry(table).or_default().insert(key, row);
    }

    pub fn get(&self, table: u32, key: i64) -> Option<&Option<Vec<Value>>> {
        self.tables.get(&table)?.get(&key)
    }

    pub fn count(&self) -> u64 {
        self.tables.values().map(|m| m.len() as u64).sum()
    }
}

impl Txn {
    /// Start a transaction on `snap`, with a budget inside `db_mem`.
    pub fn begin(snap: Arc<DbState>, db_mem: Option<&Arc<Budget>>, limits: MemLimits) -> Txn {
        let catalog = snap.catalog.clone();
        let mem = Budget::nest(db_mem, limits.transaction);
        Txn { snap, catalog, ddl: Vec::new(), tables: BTreeMap::new(), reads: Vec::new(), mem, query_mem: limits.query }
    }

    /// A fresh budget for one statement, inside this transaction's.
    pub fn query_budget(&self) -> Budget {
        Budget::new(self.query_mem, self.mem.clone())
    }

    pub fn table(&self, name: &str) -> Result<Arc<TableDef>> {
        self.catalog.lookup(name).cloned().ok_or_else(|| Error::Bind(format!("no such table: {name}")))
    }

    fn tree_ref(&self, id: u32) -> &Table {
        match self.tables.get(&id) {
            Some(t) => &t.cur,
            None => self.snap.trees.get(&id).expect("catalog and trees agree"),
        }
    }

    pub fn tree(&self, id: u32) -> Arc<Table> {
        match self.tables.get(&id) {
            Some(t) => t.cur.clone(),
            None => self.snap.trees.get(&id).cloned().expect("catalog and trees agree"),
        }
    }

    pub fn note_read(&mut self, table: u32, lo: i64, hi: i64) {
        if lo > hi {
            return;
        }
        // A range that overlaps or adjoins the previous one of the same
        // table extends it: the union is the same set of keys.
        if let Some(last) = self.reads.last_mut() {
            if last.table == table && last.lo <= lo && lo <= last.hi.saturating_add(1) {
                last.hi = last.hi.max(hi);
                return;
            }
        }
        self.reads.push(KeyRange { table, lo, hi });
    }

    /// Scan `[lo, hi]` of a table and record the read. The slice vector is
    /// allocated with `alloc`.
    pub fn scan<A: Allocator>(&mut self, table: u32, lo: i64, hi: i64, alloc: A) -> Result<Vec<LeafSlice, A>> {
        self.note_read(table, lo, hi);
        if lo > hi {
            return Ok(Vec::new_in(alloc));
        }
        Ok(self.tree_ref(table).scan(lo, hi, alloc)?)
    }

    /// Point read (recorded).
    pub fn get(&mut self, table: u32, key: i64) -> Result<Option<Vec<Value>>> {
        self.note_read(table, key, key);
        Ok(self.tree_ref(table).get(key)?)
    }

    pub fn create_table(&mut self, mut def: TableDef) -> Result<()> {
        def.id = self.catalog.next_id;
        let empty = Table::new(&self.snap.pages, def.schema())?;
        Arc::make_mut(&mut self.catalog).create(def.clone())?;
        self.tables.insert(def.id, TxnTable { cur: Arc::new(empty), ops: OpRuns::empty() });
        self.ddl.push(Ddl::Create(def));
        Ok(())
    }

    pub fn drop_table(&mut self, id: u32) {
        Arc::make_mut(&mut self.catalog).drop_table(id);
        self.tables.remove(&id);
        self.ddl.push(Ddl::Drop(id));
    }

    /// Install a finished statement's writes.
    pub fn apply_stmt(&mut self, w: StmtWrites) -> Result<()> {
        self.apply_batches(
            w.tables
                .into_iter()
                .map(|(table, ops)| (table, ops.into_iter().map(|(key, row)| KeyOp { key, row }).collect()))
                .collect(),
        )
    }

    /// Install a finished statement's writes, as one batch per table (each
    /// must be strictly sorted, which `apply_checked` checks).
    pub fn apply_batches(&mut self, batches: Vec<(u32, Vec<KeyOp>)>) -> Result<()> {
        // Validate everything first so a failing statement changes nothing.
        let mut staged = Vec::new();
        for (table, batch) in batches {
            let base = self.tree(table);
            let Some(next) = apply_checked(&*base, &batch) else {
                return Err(Error::Constraint("row does not match the table schema".into()));
            };
            staged.push((table, next?, batch));
        }
        for (table, tree, batch) in staged {
            let snap = &self.snap;
            let t = self.tables.entry(table).or_insert_with(|| TxnTable {
                cur: snap.trees.get(&table).cloned().expect("table exists"),
                ops: OpRuns::empty(),
            });
            // `apply_checked` checked that the batch is sorted, so `push`
            // accepts it.
            if !t.ops.push(batch) {
                return Err(Error::Constraint("write batch is not sorted".into()));
            }
            t.cur = Arc::new(tree);
        }
        Ok(())
    }

    pub fn is_read_only(&self) -> bool {
        self.ddl.is_empty() && self.tables.values().all(|t| t.ops.is_empty())
    }

    /// Build the commit job. `None` for read-only transactions, which commit
    /// trivially at their snapshot.
    pub fn into_job(self, reply: crate::commit::Ack) -> Option<CommitJob> {
        if self.is_read_only() {
            return None;
        }
        let mut reads = self.reads;
        // Every writing transaction depends on the schema it saw.
        reads.push(KeyRange { table: CATALOG_TABLE, lo: CATALOG_KEY, hi: CATALOG_KEY });
        let reads = merge_ranges(reads);
        let mut writes = Vec::new();
        if !self.ddl.is_empty() {
            writes.push(GKey { table: CATALOG_TABLE, key: CATALOG_KEY });
        }
        let mut ops = Vec::new();
        for (table, t) in self.tables {
            if t.ops.is_empty() {
                continue;
            }
            let batch = t.ops.into_ops();
            writes.extend(batch.iter().map(|op| GKey { table, key: op.key }));
            ops.push((table, batch));
        }
        Some(CommitJob { req: CommitRequest { snapshot: self.snap.epoch, reads, writes }, ddl: self.ddl, ops, reply })
    }
}

/// Sort and coalesce overlapping/adjacent ranges per table.
pub fn merge_ranges(mut v: Vec<KeyRange>) -> Vec<KeyRange> {
    v.sort_by_key(|r| (r.table, r.lo, r.hi));
    let mut out: Vec<KeyRange> = Vec::with_capacity(v.len());
    for r in v {
        if let Some(last) = out.last_mut() {
            if last.table == r.table && (r.lo <= last.hi || r.lo as i128 == last.hi as i128 + 1) {
                last.hi = last.hi.max(r.hi);
                continue;
            }
        }
        out.push(r);
    }
    out
}

/// Commit a transaction through the pipeline; blocks until durable.
#[expect(clippy::disallowed_methods, reason = "driver: listed in checks/effects.txt")]
pub fn commit(txn: Txn, tx: &Sender<CMsg>) -> Result<u64> {
    let epoch = txn.snap.epoch;
    if txn.is_read_only() {
        // Read-only transactions commit trivially at their snapshot.
        return Ok(epoch);
    }
    let (rtx, rrx) = std::sync::mpsc::sync_channel(1);
    match txn.into_job(rtx) {
        None => Ok(epoch),
        Some(job) => {
            tx.send(CMsg::Commit(job)).map_err(|_| Error::Closed)?;
            rrx.recv().map_err(|_| Error::Closed)?
        },
    }
}

/// Row-id allocation for rows without an explicit key. Counters are shared
/// across transactions so concurrent inserters do not collide; aborted
/// transactions leave gaps.
#[derive(Default)]
pub struct RowIds(Mutex<HashMap<u32, i128>>);

impl RowIds {
    /// Reserve `n` consecutive keys; `floor` is the smallest admissible key.
    pub fn alloc(&self, table: u32, floor: i128, n: usize) -> Result<i64> {
        let mut m = self.0.lock().unwrap();
        let next = m.entry(table).or_insert(floor);
        *next = (*next).max(floor);
        let start = *next;
        let end = start + n as i128;
        if end - 1 > i64::MAX as i128 {
            return Err(Error::Constraint("row id space exhausted".into()));
        }
        *next = end;
        Ok(start as i64)
    }

    /// An explicit key was used: never hand it out.
    pub fn observe(&self, table: u32, key: i64) {
        let mut m = self.0.lock().unwrap();
        if let Some(next) = m.get_mut(&table) {
            *next = (*next).max(key as i128 + 1);
        }
    }
}
