//! Transactions: snapshot reads, buffered writes, read-set tracking.
//!
//! A transaction reads one published snapshot (plus its own writes) and
//! records every key range it reads. At commit it submits
//! `(snapshot epoch, read ranges, written keys)`; the verified
//! `validate_batch` commits it iff no transaction committed after its
//! snapshot wrote into a range it read. That rule is what the
//! serializability theorem in `clank-txn` is proved for; its hypothesis,
//! that writes depend only on the recorded reads, holds with each key an
//! INSERT allocates taken as an input (DESIGN.md, trust ledger).
//!
//! The snapshot and the transaction's tables are private. A statement
//! reaches a table only through a method that records what it reads:
//! `Txn::get` (one key), `Txn::scan_where` (a key range) and
//! `Txn::new_keys` (the keys an INSERT creates). The differential fuzzer
//! tests the hypothesis on the running code.
use crate::catalog::Catalog;
use crate::commit::{CommitJob, Ddl};
use crate::error::{Error, Result};
use crate::mem::{Budget, MemLimits};
use crate::state::{DbState, Table};
use clank_exec::{scan_where, Expr};
use clank_spec::{GKey, KeyOp, KeyRange, TableDef, Value, CATALOG_KEY, CATALOG_TABLE};
use clank_store::LeafSlice;
use clank_txn::{CommitRequest, OpRuns};
use std::alloc::Allocator;
use std::collections::{BTreeMap, HashMap};
use std::sync::{Arc, Mutex};

pub type Ops = BTreeMap<i64, Option<Vec<Value>>>;

struct TxnTable {
    /// Snapshot table with this transaction's writes applied.
    cur: Arc<Table>,
    /// The statements' batches, folded into one at commit (verified).
    ops: OpRuns,
}

/// One transaction. The fields are private, so a statement can read a
/// table only through a method that records the read.
pub struct Txn {
    snap: Arc<DbState>,
    catalog: Arc<Catalog>,
    ddl: Vec<Ddl>,
    tables: BTreeMap<u32, TxnTable>,
    reads: Vec<KeyRange>,
    /// The budget this transaction's statements are counted in: its own,
    /// or the database's if it has no limit (none: no limit at all).
    mem: Option<Arc<Budget>>,
    /// The limit of each statement's budget (inside `mem`).
    query_mem: usize,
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

/// The current version of table `id`: the transaction's own, else the
/// snapshot's. Inlined, so that `Txn::tree_ref` costs one call, not two.
#[inline]
fn tree_of<'a>(snap: &'a DbState, tables: &'a BTreeMap<u32, TxnTable>, id: u32) -> &'a Table {
    match tables.get(&id) {
        Some(t) => &t.cur,
        None => snap.tables.get(id).expect("catalog and tables agree"),
    }
}

/// Record that keys `lo..=hi` of `table` were read. A range that overlaps
/// or adjoins the previous one of the same table extends it: the union is
/// the same set of keys.
fn note_read(reads: &mut Vec<KeyRange>, table: u32, lo: i64, hi: i64) {
    if lo > hi {
        return;
    }
    if let Some(last) = reads.last_mut() {
        if last.table == table && last.lo <= lo && lo <= last.hi.saturating_add(1) {
            last.hi = last.hi.max(hi);
            return;
        }
    }
    reads.push(KeyRange { table, lo, hi });
}

impl Txn {
    /// Start a transaction on `snap`, with a budget inside `db_mem`.
    pub fn begin(snap: Arc<DbState>, db_mem: Option<&Arc<Budget>>, limits: MemLimits) -> Txn {
        let catalog = snap.catalog.clone();
        let mem = Budget::nest(db_mem, limits.transaction);
        Txn { snap, catalog, ddl: Vec::new(), tables: BTreeMap::new(), reads: Vec::new(), mem, query_mem: limits.query }
    }

    /// The epoch of the snapshot this transaction reads.
    pub fn epoch(&self) -> u64 {
        self.snap.epoch
    }

    /// The schema this transaction sees: the snapshot's, with its own DDL.
    /// A writing transaction reads all of it (the catalog key, `into_job`).
    pub fn catalog(&self) -> &Catalog {
        &self.catalog
    }

    /// The key ranges read so far, in the order recorded. The commit job
    /// carries them merged, with the catalog key.
    pub fn reads(&self) -> &[KeyRange] {
        &self.reads
    }

    /// A fresh budget for one statement, inside this transaction's.
    pub fn query_budget(&self) -> Budget {
        Budget::new(self.query_mem, self.mem.clone())
    }

    pub fn table(&self, name: &str) -> Result<Arc<TableDef>> {
        self.catalog.lookup(name).cloned().ok_or_else(|| Error::Bind(format!("no such table: {name}")))
    }

    fn tree_ref(&self, id: u32) -> &Table {
        tree_of(&self.snap, &self.tables, id)
    }

    /// Scan the rows of a table that `pred` may keep, with the verified
    /// `scan_where`: the key range of `pred` on the primary key, and the
    /// residual predicate still to apply to the slices. Records the range
    /// as the read. The slice vector is allocated with `alloc`.
    pub fn scan_where<A: Allocator>(
        &mut self,
        table: u32,
        pred: Option<Expr>,
        alloc: A,
    ) -> Result<(Vec<LeafSlice, A>, Option<Expr>)> {
        let (slices, rest, lo, hi) = scan_where(self.tree_ref(table), pred, alloc)?;
        note_read(&mut self.reads, table, lo, hi);
        Ok((slices, rest))
    }

    /// Point read. Records the key.
    pub fn get(&mut self, table: u32, key: i64) -> Result<Option<Vec<Value>>> {
        note_read(&mut self.reads, table, key, key);
        Ok(self.tree_ref(table).get(key)?)
    }

    /// The keys one statement creates in `table` (see `NewKeys`). Reads
    /// the table's largest key, once.
    pub fn new_keys(&mut self, table: u32) -> Result<NewKeys<'_>> {
        let tree = tree_of(&self.snap, &self.tables, table);
        let max = tree.max_key()?;
        Ok(NewKeys { table, tree, max, reads: &mut self.reads })
    }

    pub fn create_table(&mut self, mut def: TableDef) -> Result<()> {
        def.id = self.catalog.next_id;
        let empty = Table::new(&self.snap.pages, def.schema(), def.pk)?;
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
    /// must be strictly sorted, fit the schema and hold each row's key in
    /// its key column, which `Keyed::apply_checked` checks).
    pub fn apply_batches(&mut self, batches: Vec<(u32, Vec<KeyOp>)>) -> Result<()> {
        // Validate everything first so a failing statement changes nothing.
        let mut staged = Vec::new();
        for (table, batch) in batches {
            let Some(next) = self.tree_ref(table).apply_checked(&batch) else {
                return Err(Error::Constraint("row does not match the table schema or its key".into()));
            };
            staged.push((table, next?, batch));
        }
        for (table, tree, batch) in staged {
            let snap = &self.snap;
            let t = self.tables.entry(table).or_insert_with(|| TxnTable {
                cur: snap.tables.get(table).cloned().expect("table exists"),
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

/// The keys one INSERT statement creates in one table, checked against the
/// table as it was before the statement. Each key it allocates or checks
/// is recorded as read. The table's largest key, read once when this is
/// made, is not recorded: it only picks the floor of the allocated keys,
/// which are inputs of the transaction, and skips lookups that would find
/// nothing.
pub struct NewKeys<'t> {
    table: u32,
    tree: &'t Table,
    max: Option<i64>,
    reads: &'t mut Vec<KeyRange>,
}

impl NewKeys<'_> {
    /// Allocate `n` consecutive keys from `ids` for rows without a key,
    /// above every key in the table and above `above` (the statement's
    /// largest explicit key). Returns the first, and records all `n` as
    /// read.
    pub fn alloc(&mut self, ids: &dyn KeySource, above: Option<i64>, n: usize) -> Result<i64> {
        let floor = self.max.into_iter().chain(above).max().map_or(1, |m| i128::from(m).saturating_add(1));
        let first = ids.alloc(self.table, floor, n)?;
        let span = i64::try_from(n).unwrap_or(i64::MAX).saturating_sub(1);
        note_read(self.reads, self.table, first, first.saturating_add(span));
        Ok(first)
    }

    /// Whether the table holds `key`. Records the key as read. It runs once
    /// per inserted row; without the inlining, the call costs about 12
    /// instructions a row (`cargo xtask perf`, load).
    #[inline(always)]
    pub fn taken(&mut self, key: i64) -> Result<bool> {
        note_read(self.reads, self.table, key, key);
        // No key is above the largest: skip the lookup.
        Ok(self.max.is_some_and(|m| key <= m) && self.tree.get(key)?.is_some())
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

/// Where an INSERT gets the keys of rows without one. The database uses
/// `RowIds`. A test can give the keys of an earlier run again: they are
/// inputs of the transaction, and `NewKeys::taken` checks each one.
pub trait KeySource {
    /// Reserve `n` consecutive keys, none below `floor`. Returns the first.
    fn alloc(&self, table: u32, floor: i128, n: usize) -> Result<i64>;
    /// An explicit key was used: never hand it out.
    fn observe(&self, table: u32, key: i64);
}

/// Row-id allocation for rows without an explicit key. Counters are shared
/// across transactions so concurrent inserters do not collide; aborted
/// transactions leave gaps.
#[derive(Default)]
pub struct RowIds(Mutex<HashMap<u32, i128>>);

impl KeySource for RowIds {
    fn alloc(&self, table: u32, floor: i128, n: usize) -> Result<i64> {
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

    fn observe(&self, table: u32, key: i64) {
        let mut m = self.0.lock().unwrap();
        if let Some(next) = m.get_mut(&table) {
            *next = (*next).max(key as i128 + 1);
        }
    }
}
