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
//!
//! A table's indexes are trees in the id space of tables (DESIGN.md, S6).
//! A statement's index changes, which the verified `Indexed::apply`
//! derives from the old rows, are written keys of the index, and a lookup
//! through an index reads the range of its key and each row it finds. The
//! commit lane derives the index changes again from the rows it commits
//! on, so a transaction that writes a row of an indexed table also reads
//! it: if another transaction changed the row first, the index changes
//! differ, and the read conflicts.
use crate::catalog::Catalog;
use crate::commit::{CommitJob, Ddl};
use crate::error::{Error, Result};
use crate::mem::{Budget, MemLimits};
use crate::optimizer::{
    integer_span, CostModel, JoinCosts, JoinEstimate, JoinInputs, JoinWork, ProbePaths, Search, DEFAULT_PAGE_READ,
};
use crate::state::{Backend, DbState, Table};
use clank_exec::{scan_bounds, BinOp, Expr};
use clank_spec::{key_less, GKey, Key, KeyOp, KeyRange, TableDef, Value, CATALOG_KEY, CATALOG_TABLE};
use clank_state::{IndexTree, Indexed};
use clank_store::{KeyHandle, Keyed, LeafSlice, Storage};
use clank_txn::{CommitRequest, OpRuns};
use std::alloc::{Allocator, Global};
use std::cmp::Ordering;
use std::collections::{btree_map, BTreeMap, HashMap};
use std::sync::{Arc, Mutex};

/// One statement's writes to one table. A table's keys have one shape
/// (`Key`), so the derived order is the byte order of the keys.
pub type Ops = BTreeMap<Key, Option<Vec<Value>>>;

struct TxnTable {
    /// Only explicit SQL transactions on an existing unindexed table can
    /// defer. While deferred, cur is the base and ops contains only puts.
    /// Once materialized, all further mutations stay eager for this table.
    deferred: bool,
    /// Snapshot table with all eager writes applied.
    cur: Indexed<Backend>,
    /// The statements' batches, folded into one at commit (verified).
    ops: OpRuns,
    /// The index keys the statements changed: a superset of the keys the
    /// folded batch changes.
    ix_writes: Vec<GKey>,
}

/// One transaction. The fields are private, so a statement can read a
/// table only through a method that records the read.
pub struct Txn {
    snap: Arc<DbState>,
    catalog: Arc<Catalog>,
    ddl: Vec<Ddl>,
    tables: BTreeMap<u32, TxnTable>,
    reads: ReadLog,
    /// Whether reads are recorded: false for one autocommit query
    /// (`Txn::begin_query`).
    track: bool,
    /// Low-level Txn callers retain synchronous application errors and
    /// may supply mixed representations of a byte-equivalent key. Only
    /// the SQL binder constructs keys canonically for this optimization.
    defer_puts: bool,
    /// The budget this transaction's statements are counted in: its own,
    /// or the database's if it has no limit (none: no limit at all).
    mem: Option<Arc<Budget>>,
    /// The limit of each statement's budget (inside `mem`).
    query_mem: usize,
}

/// Physical choices for a scan. The transaction supplies only eligible
/// indexes, caps the window, computes bounds and records all reads. A policy
/// cannot manufacture keys, skip a predicate or replace the snapshot.
/// Use deterministic choices for repeatable simulations.
pub trait ScanPolicy: std::fmt::Debug + Send + Sync {
    /// Reduce the number of leaf slots read together. Clamped to 1..=cap.
    fn window_pages(&self, _table: u32, cap: usize) -> usize {
        cap
    }

    /// Prices used when comparing legal physical alternatives.
    fn cost_model(&self) -> CostModel {
        CostModel::default()
    }

    /// Prices for choosing between repeated scans and one hash build.
    fn join_costs(&self) -> JoinCosts {
        JoinCosts::default()
    }

    /// Override the whole join comparison, including the page estimator.
    /// Prices can rank eligible alternatives but cannot change their inputs.
    fn join_cost(&self, input: JoinInputs, work: JoinWork) -> u128 {
        self.join_costs().price(input, work, DEFAULT_PAGE_READ)
    }

    /// May this equality lookup use the given index? Decline all
    /// candidates to force a primary scan.
    fn use_index(&self, _table: u32, _index: u32, _columns: &[usize]) -> bool {
        true
    }
}

/// A scan owns at most one window. Only a multi-window scan needs a
/// continuation, and it always reads the same immutable table version.
pub struct Scan<A: Allocator, S: Storage = Backend> {
    pub slices: Vec<LeafSlice, A>,
    pub(crate) index: Option<u32>,
    next: Option<Box<Continuation<S>>>,
}

struct Continuation<S: Storage> {
    table: Arc<Keyed<S>>,
    lo: Key,
    hi: Option<Key>,
    pages: usize,
}

impl<A: Allocator + Copy, S: Storage> Scan<A, S> {
    #[inline]
    pub fn start(table: &Arc<Keyed<S>>, lo: &Key, hi: &Option<Key>, pages: usize, alloc: A) -> Result<Self> {
        let (slices, split) = table.scan_window(lo, hi, pages, alloc)?;
        let next = split.map(|lo| Box::new(Continuation { table: table.clone(), lo, hi: hi.clone(), pages }));
        Ok(Self { slices, next, index: None })
    }

    pub fn more(&self) -> bool {
        self.next.is_some()
    }

    /// Release both the leaf pins and their vector after projection.
    /// The continuation owns the next key independently.
    pub(crate) fn release_window(&mut self) {
        self.slices = Vec::new_in(*self.slices.allocator());
    }

    pub fn advance(&mut self) -> Result<bool> {
        let Some(mut c) = self.next.take() else { return Ok(false) };
        let alloc = *self.slices.allocator();
        self.release_window();
        let (slices, split) = c.table.scan_window(&c.lo, &c.hi, c.pages, alloc)?;
        self.slices = slices;
        if let Some(lo) = split {
            c.lo = lo;
            self.next = Some(c);
        }
        Ok(true)
    }
}

/// Statement-level write buffer (statements are atomic).
#[derive(Default)]
pub struct StmtWrites {
    pub tables: BTreeMap<u32, Ops>,
}

pub(crate) type Batches = Vec<(u32, Vec<KeyOp>)>;

/// No row access after the final statement. Only the commit path can
/// consume this pair, and only finish_dml may attach deferred operations.
pub(crate) struct Finished {
    txn: Txn,
    deferred: Batches,
}

impl Finished {
    pub(crate) fn epoch(&self) -> u64 {
        self.txn.epoch()
    }
    pub(crate) fn tracks_reads(&self) -> bool {
        self.txn.tracks_reads()
    }
    pub(crate) fn is_read_only(&self) -> bool {
        self.deferred.is_empty() && self.txn.is_read_only()
    }
    pub(crate) fn into_job(self, reply: crate::commit::Ack) -> Option<CommitJob> {
        self.txn.make_job(reply, self.deferred)
    }
}

impl StmtWrites {
    pub(crate) fn batches(self) -> Batches {
        self.tables
            .into_iter()
            .map(|(table, ops)| (table, ops.into_iter().map(|(key, row)| KeyOp { key, row }).collect()))
            .collect()
    }

    pub fn put(&mut self, table: u32, key: Key, row: Option<Vec<Value>>) {
        self.tables.entry(table).or_default().insert(key, row);
    }

    pub fn get(&self, table: u32, key: &Key) -> Option<&Option<Vec<Value>>> {
        self.tables.get(&table)?.get(key)
    }

    pub fn count(&self) -> u64 {
        self.tables.values().map(|m| m.len() as u64).sum()
    }
}

/// The current version of table `id`, with its indexes: the
/// transaction's own, else the snapshot's.
#[inline]
fn indexed_of<'a>(snap: &'a DbState, tables: &'a BTreeMap<u32, TxnTable>, id: u32) -> &'a Indexed<Backend> {
    match tables.get(&id) {
        Some(t) => &t.cur,
        None => snap.tables.indexed(id).expect("catalog and tables agree"),
    }
}

/// The rows of the current version of table `id`. Inlined, so that
/// `Txn::tree_ref` costs one call, not two.
#[inline]
fn tree_of<'a>(snap: &'a DbState, tables: &'a BTreeMap<u32, TxnTable>, id: u32) -> &'a Table {
    indexed_of(snap, tables, id).rows()
}

/// The byte order of keys (the verified `key_less`), for keys of any
/// shapes: a range of a tree of words may start at the empty key.
pub fn key_cmp(a: &Key, b: &Key) -> Ordering {
    if key_less(a, b) {
        Ordering::Less
    } else if key_less(b, a) {
        Ordering::Greater
    } else {
        Ordering::Equal
    }
}

/// SQL sessions consume only coverage, whereas the public low-level
/// Txn::reads API also promises insertion order.
#[derive(Default)]
struct ReadLog {
    ranges: Vec<KeyRange>,
    compact: bool,
}

impl ReadLog {
    #[cold]
    fn grow(&mut self) -> Result<()> {
        let v = &mut self.ranges;
        if self.compact && !v.is_empty() {
            v.sort_unstable_by(compare_ranges);
            // After reserving, at least half the next full vector will be
            // fresh inserts. Sorting costs amortized O(log peak capacity).
            merge_sorted(v); // trust-site:reads.compact
            v.try_reserve(v.len()).map_err(|_| Error::OutOfMemory)
        } else {
            v.try_reserve(1).map_err(|_| Error::OutOfMemory) // trust-site:reads.reserve
        }
    }
}

#[inline(always)]
fn note_read(reads: &mut ReadLog, table: u32, lo: Key, hi: Option<Key>) -> Result<()> {
    if !hi.as_ref().is_none_or(|h| key_less(&lo, h)) {
        return Ok(());
    }
    let mut next = KeyRange { table, lo, hi };
    if let Some(last) = reads.ranges.last_mut() {
        if clank_txn::try_extend_range(last, &mut next) {
            return Ok(());
        }
    }
    if reads.ranges.len() == reads.ranges.capacity() {
        reads.grow()?;
    }
    reads.ranges.push(next);
    Ok(())
}

#[inline(always)]
fn note_key(reads: &mut ReadLog, table: u32, k: &Key) -> Result<()> {
    note_read(reads, table, k.clone_key(), k.point_hi())
}

impl Txn {
    /// Start a transaction on `snap`, with a budget inside `db_mem`.
    pub fn begin(snap: Arc<DbState>, db_mem: Option<&Arc<Budget>>, limits: MemLimits) -> Txn {
        let catalog = snap.catalog.clone();
        let mem = Budget::nest(db_mem, limits.transaction);
        Txn {
            snap,
            catalog,
            ddl: Vec::new(),
            tables: BTreeMap::new(),
            reads: ReadLog::default(),
            track: true,
            defer_puts: false,
            mem,
            query_mem: limits.query,
        }
    }

    pub(crate) fn begin_sql(snap: Arc<DbState>, db_mem: Option<&Arc<Budget>>, limits: MemLimits) -> Txn {
        let mut txn = Self::begin(snap, db_mem, limits);
        txn.reads.compact = true;
        txn.defer_puts = true;
        txn
    }

    /// Start the transaction of one autocommit query. A query writes
    /// nothing, so it commits at its snapshot without validation, and
    /// what it reads is not recorded. `Pipeline::send` refuses it if it
    /// wrote.
    pub fn begin_query(snap: Arc<DbState>, db_mem: Option<&Arc<Budget>>, limits: MemLimits) -> Txn {
        Txn { track: false, ..Txn::begin(snap, db_mem, limits) }
    }

    /// Whether this transaction records its reads (not `begin_query`).
    pub fn tracks_reads(&self) -> bool {
        self.track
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
        &self.reads.ranges
    }

    /// A fresh budget for one statement, inside this transaction's.
    pub fn query_budget(&self) -> Budget {
        Budget::new(self.query_mem, self.mem.clone())
    }

    pub fn table(&self, name: &str) -> Result<Arc<TableDef>> {
        self.catalog.lookup(name).cloned().ok_or_else(|| Error::Bind(format!("no such table: {name}")))
    }

    /// Coalescing preserves the write map even if application fails.
    /// On failure no root changes and the complete pending map survives.
    fn materialize(&mut self, table: u32) -> Result<()> {
        if let Some(t) = self.tables.get_mut(&table) {
            if t.deferred {
                let ops = t.ops.folded(); // trust-site:private.fold
                let (next, _) = t.cur.apply(ops).ok_or_else(|| Error::Corrupt("invalid deferred puts".into()))??;
                t.cur = next;
                t.deferred = false;
            }
        }
        Ok(())
    }

    fn pending(&self, table: u32) -> Option<&OpRuns> {
        if self.defer_puts {
            self.tables.get(&table).filter(|t| t.deferred).map(|t| &t.ops)
        } else {
            None
        }
    }

    fn tree_ref(&self, id: u32) -> &Table {
        tree_of(&self.snap, &self.tables, id)
    }

    /// Borrow the schema of the exact tree that scan_where will read.
    pub(crate) fn scan_schema(&self, table: u32) -> &[clank_spec::ColType] {
        self.tree_ref(table).schema_exec()
    }

    pub(crate) fn probe_path(&self, table: u32, local: Option<&Expr>, bindings: &[usize]) -> Option<ProbePaths> {
        let t = indexed_of(&self.snap, &self.tables, table);
        let mut fixed = Vec::new();
        if let Some(pred) = local {
            fixed_cols(pred, &mut fixed);
        }
        let primary = t.rows().key_def().map_or(&[][..], |d| d.idx.as_slice());
        let secondary = t.indexes().iter().map(|ix| (ix.id, ix.def.idx.as_slice()));
        ProbePaths::enumerate(
            primary,
            secondary,
            |c| fixed_value(&fixed, c).is_some(),
            bindings,
            |id, cols| self.snap.scan_policy.as_ref().is_none_or(|p| p.use_index(table, id, cols)),
        )
    }

    /// Metadata only. Never fetch a page or force pending writes for
    /// speculation. Boundary leaves contribute their full occupancy.
    pub(crate) fn order_inputs(&self, table: u32, pred: Option<Expr>) -> Option<(JoinInputs, JoinInputs)> {
        if self.pending(table).is_some() {
            return None;
        }
        let tree = self.tree_ref(table);
        let full =
            JoinInputs { table, rows: tree.row_count(), leaves: tree.page_count(), frames: self.snap.pages.frames() };
        let Some(p) = pred else {
            return Some((full, full));
        };
        // A complete, non-NULL unique equality needs at most one
        // base lookup. Use only catalog metadata, never open an index
        // range just to explore an order.
        let mut fixed = Vec::new();
        fixed_cols(&p, &mut fixed);
        let bound = |keys: &[usize]| !keys.is_empty() && keys.iter().all(|&c| fixed_value(&fixed, c).is_some());
        if tree.key_def().is_some_and(|d| bound(&d.idx)) {
            return Some((full, JoinInputs { rows: full.rows.min(1), leaves: full.leaves.min(1), ..full }));
        }
        if !fixed.is_empty()
            && indexed_of(&self.snap, &self.tables, table).indexes().iter().any(|ix| {
                bound(&ix.def.idx)
                    && self.catalog.index(ix.id).is_some_and(|d| d.unique)
                    && self.snap.scan_policy.as_ref().is_none_or(|p| p.use_index(table, ix.id, &ix.def.idx))
            })
        {
            return Some((
                full,
                JoinInputs { rows: full.rows.min(1), leaves: full.leaves.min(1).saturating_add(1), ..full },
            ));
        }
        let span = tree.key_def().and_then(|d| d.word_col()).map(|col| {
            let (lo, hi) = clank_exec::extract_key_range(&p, col);
            let min = tree.first_word().unwrap_or(i64::MIN);
            let max = tree.max_key_handle().ok().flatten().and_then(|k| k.key().as_int()).unwrap_or(i64::MAX);
            integer_span((lo.max(min), hi.min(max)))
        });
        let (lo, hi, _) = scan_bounds(tree, Some(p));
        let (n, leaves) = tree.range_cost(&lo, hi.as_ref());
        let rows = span.and_then(|n| usize::try_from(n).ok()).unwrap_or(usize::MAX).min(n);
        Some((full, JoinInputs { rows, leaves, ..full }))
    }

    /// Does binding this column give at most one matching row by an
    /// available equality lookup? NULL never matches ordinary equality.
    pub(crate) fn unique_probe(&self, table: u32, col: usize) -> Option<bool> {
        let t = indexed_of(&self.snap, &self.tables, table);
        if t.rows().key_def().is_some_and(|d| d.idx == [col]) {
            return Some(true);
        }
        t.indexes()
            .iter()
            .any(|ix| {
                ix.def.idx == [col]
                    && self.catalog.index(ix.id).is_some_and(|d| d.unique)
                    && self.snap.scan_policy.as_ref().is_none_or(|p| p.use_index(table, ix.id, &ix.def.idx))
            })
            .then_some(false)
    }

    pub(crate) fn join_policy(&self) -> Option<&dyn ScanPolicy> {
        self.snap.scan_policy.as_deref()
    }

    /// The price of probing depends on the physical tree. The competing
    /// build scans the right input under its local predicate alone.
    pub(crate) fn join_inputs(
        &mut self,
        table: u32,
        primary: bool,
        local: Option<&Expr>,
        left_bytes: usize,
    ) -> Result<JoinEstimate> {
        // Join fallback compares hits to the exact visible cardinality.
        self.materialize(table)?;
        let t = indexed_of(&self.snap, &self.tables, table);
        let tree = t.rows();
        let base =
            JoinInputs { table, rows: tree.row_count(), leaves: tree.page_count(), frames: self.snap.pages.frames() };
        let build = if let Some(pred) = local {
            // Inspect the same snapshot and access alternatives as scan_where.
            // No read dependencies or pinned ranges escape inspection. Even
            // an empty range must still be executed to observe its gaps.
            let pages = self.window_pages(table, usize::MAX);
            pick_access(table, t, pred, self.snap.scan_policy.as_deref(), pages)?.estimate(base, tree, pred)?
        } else {
            base
        };
        let budget = self.mem.as_ref().map_or(self.query_mem, |b| self.query_mem.min(b.ceiling()));
        Ok(JoinEstimate::new(
            base,
            build,
            primary,
            tree.schema_exec().len(),
            budget.saturating_sub(left_bytes),
            self.snap.scan_policy.clone(),
        ))
    }

    fn window_pages(&self, table: u32, requested: usize) -> usize {
        let cap = requested.clamp(1, self.snap.pages.window());
        self.snap.scan_policy.as_deref().map_or(cap, |p| p.window_pages(table, cap).clamp(1, cap))
    }

    /// An exact count observes every key and every gap, even for an
    /// empty table. Use the same version as a scan, including local writes.
    pub(crate) fn table_count(&mut self, table: u32) -> Result<Option<i64>> {
        self.materialize(table)?;
        let n = clank_exec::table_count(self.tree_ref(table));
        if self.track {
            note_read(&mut self.reads, table, Key::empty(), None)?; // trust-site:count.range
        }
        Ok(n)
    }

    /// Record the full predicate range once, even if a LIMIT stops early.
    pub fn scan_where<A: Allocator + Copy>(
        &mut self,
        table: u32,
        pred: Option<Expr>,
        pages: usize,
        alloc: A,
    ) -> Result<(Scan<A>, Option<Expr>)> {
        self.scan_batched(table, pred, pages, pages, alloc)
    }

    /// Keep index alternatives independent of how many primary leaves
    /// the downstream operator can process at once. Secondary lookups
    /// still have to complete inside the configured access window.
    pub(crate) fn scan_batched<A: Allocator + Copy>(
        &mut self,
        table: u32,
        pred: Option<Expr>,
        pages: usize,
        primary_batch: usize,
        alloc: A,
    ) -> Result<(Scan<A>, Option<Expr>)> {
        let t = indexed_of(&self.snap, &self.tables, table);
        let pages = self.window_pages(table, pages);
        let policy = self.snap.scan_policy.as_deref();
        if let (false, Some(e)) = (t.indexes().is_empty(), pred.as_ref()) {
            if let Access::Secondary(range) = pick_access(table, t, e, policy, pages)? {
                let reads = if self.track { Some(&mut self.reads) } else { None };
                let index = Some(range.id);
                let slices = index_lookup(reads, table, t, range, alloc)?;
                return Ok((Scan { slices, next: None, index }, pred));
            }
        }
        let (lo, hi, rest) = scan_bounds(&**t.rows(), pred);
        // Unindexed primary bounds depend on the key definition, which
        // applying puts preserves. A disjoint range sees the base verbatim.
        let overlaps = self.pending(table).is_some_and(|ops| ops.overlaps(&lo, &hi)); // trust-site:private.range
        let rows = if overlaps {
            self.materialize(table)?;
            indexed_of(&self.snap, &self.tables, table).rows()
        } else {
            t.rows()
        };
        let scan = Scan::start(rows, &lo, &hi, primary_batch.clamp(1, pages), alloc)?;
        if self.track {
            note_read(&mut self.reads, table, lo, hi)?;
        }
        Ok((scan, rest))
    }

    /// Point read. Records the key.
    pub fn get(&mut self, table: u32, key: &Key) -> Result<Option<Vec<Value>>> {
        if self.track {
            note_key(&mut self.reads, table, key)?;
        }
        self.materialize(table)?;
        Ok(self.tree_ref(table).get(key)?)
    }

    /// The keys one statement creates in `table` (see `NewKeys`). Reads
    /// the table's largest key, once.
    pub fn new_keys(&mut self, table: u32) -> Result<NewKeys<'_>> {
        let tree = tree_of(&self.snap, &self.tables, table);
        let pending = self.tables.get(&table).filter(|t| t.deferred).map(|t| &t.ops);
        let mut max = tree.max_key_handle()?;
        if let Some(k) = pending.and_then(OpRuns::largest_key) {
            if max.as_ref().is_none_or(|m| key_less(m.key(), k)) {
                max = Some(KeyHandle::Borrowed(k));
            }
        }
        Ok(NewKeys { pending, table, tree, max, reads: &mut self.reads })
    }

    pub fn create_table(&mut self, mut def: TableDef) -> Result<()> {
        def.id = self.catalog.next_id;
        let empty = Indexed::empty(&self.snap.pages, def.schema(), def.key_def())?;
        Arc::make_mut(&mut self.catalog).create(def.clone())?;
        self.tables
            .insert(def.id, TxnTable { deferred: false, cur: empty, ops: OpRuns::empty(), ix_writes: Vec::new() });
        self.ddl.push(Ddl::Create(def));
        Ok(())
    }

    /// Create the index `def` of the table `def.on`, built from the rows
    /// this transaction sees, which it reads. A UNIQUE index refuses rows
    /// that share its key. A refused index changes nothing.
    pub fn create_index(&mut self, mut def: TableDef) -> Result<()> {
        def.id = self.catalog.next_id;
        let table = def.on;
        self.materialize(table)?;
        let next =
            indexed_of(&self.snap, &self.tables, table).add_index(&self.snap.pages, def.id, def.index_def(), Global)?;
        if def.unique {
            let ix = next
                .indexes()
                .last()
                .filter(|ix| ix.id == def.id)
                .ok_or_else(|| Error::Corrupt("missing new unique index".into()))?;
            check_unique_all(ix, &def)?;
        }
        if self.track {
            note_read(&mut self.reads, table, Key::empty(), None)?;
        }
        Arc::make_mut(&mut self.catalog).create(def.clone())?;
        match self.tables.entry(table) {
            btree_map::Entry::Occupied(o) => o.into_mut().cur = next,
            btree_map::Entry::Vacant(v) => {
                v.insert(TxnTable { deferred: false, cur: next, ops: OpRuns::empty(), ix_writes: Vec::new() });
            },
        }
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
        self.apply_batches(w.batches())
    }

    pub(crate) fn finish(self) -> Finished {
        Finished { txn: self, deferred: Vec::new() }
    }

    pub(crate) fn finish_dml(mut self, batches: Batches) -> Result<Finished> {
        if let [(id, ops)] = batches.as_slice() {
            if self.tables.is_empty() && self.ddl.is_empty() {
                let t = indexed_of(&self.snap, &self.tables, *id);
                // No index writes or uniqueness reads to derive. Validation
                // still observes the catalog, including concurrent CREATE INDEX.
                if t.indexes().is_empty() {
                    let valid = t.rows().accepts_batch(ops); // trust-site:terminal.validate
                    if !valid {
                        return Err(Error::Constraint("row does not match the table schema or its key".into()));
                    }
                    if ops.is_empty() {
                        return Ok(self.finish());
                    }
                    return Ok(Finished { txn: self, deferred: batches });
                }
            }
        }
        self.apply_batches(batches)?;
        Ok(self.finish())
    }

    /// Install a finished statement's writes, as one batch per table (each
    /// must be strictly sorted, fit the schema and hold each row's key in
    /// its key column, which `Keyed::apply_checked` checks), with their
    /// changes to the tables' indexes (`Indexed::apply`).
    pub fn apply_batches(&mut self, batches: Vec<(u32, Vec<KeyOp>)>) -> Result<()> {
        // Two batches for one table would both start from its old root,
        // exposing only the last batch privately but logging both at commit.
        if batches.len() > 1 {
            let mut ids = std::collections::BTreeSet::new();
            if batches.iter().any(|(id, _)| !ids.insert(*id)) {
                return Err(Error::Constraint("multiple statement batches for one table".into()));
            }
        }
        if self.defer_puts {
            if let [(id, ops)] = batches.as_slice() {
                let table = *id;
                if self.tables.get(id).is_none_or(|t| t.deferred) && !ops.is_empty() && clank_txn::put_batch(ops) {
                    let idx = indexed_of(&self.snap, &self.tables, table);
                    if idx.indexes().is_empty() {
                        if !idx.rows().accepts_batch(ops) {
                            return Err(Error::Constraint("row does not match the table schema or its key".into()));
                        }
                        let Some((_, batch)) = batches.into_iter().next() else { return Ok(()) };
                        let t = match self.tables.entry(table) {
                            btree_map::Entry::Occupied(e) => e.into_mut(),
                            btree_map::Entry::Vacant(e) => {
                                let base = self
                                    .snap
                                    .tables
                                    .indexed(table)
                                    .ok_or_else(|| Error::Corrupt("missing deferred base".into()))?;
                                e.insert(TxnTable {
                                    deferred: true,
                                    cur: base.clone(),
                                    ops: OpRuns::empty(),
                                    ix_writes: Vec::new(),
                                })
                            },
                        };
                        let staged = t.ops.push(batch); // trust-site:private.stage
                        if !staged {
                            return Err(Error::Constraint("write batch is not sorted".into()));
                        }
                        return Ok(());
                    }
                }
            }
            // Deletes, indexed writes, multi-table statements and DDL
            // use the ordinary eager path on the complete private state.
            for (table, _) in &batches {
                self.materialize(*table)?;
            }
        }
        // Validate everything first so a failing statement changes nothing.
        let mut staged = Vec::new();
        for (table, batch) in batches {
            let Some(next) = indexed_of(&self.snap, &self.tables, table).apply(&batch) else {
                return Err(Error::Constraint("row does not match the table schema or its key".into()));
            };
            let (next, ixo) = next?;
            if !ixo.is_empty() {
                self.check_unique(&next, &batch)?;
            }
            staged.push((table, next, batch, ixo));
        }
        for (table, next, batch, ixo) in staged {
            let t = match self.tables.entry(table) {
                btree_map::Entry::Occupied(o) => {
                    let t = o.into_mut();
                    t.cur = next;
                    t
                },
                btree_map::Entry::Vacant(v) => {
                    v.insert(TxnTable { deferred: false, cur: next, ops: OpRuns::empty(), ix_writes: Vec::new() })
                },
            };
            // `apply_checked` checked that the batch is sorted, so `push`
            // accepts it.
            if !t.ops.push(batch) {
                return Err(Error::Constraint("write batch is not sorted".into()));
            }
            for (id, ops) in ixo {
                t.ix_writes.extend(ops.into_iter().map(|op| GKey { table: id, key: op.key }));
            }
        }
        Ok(())
    }

    /// Refuse the batch `batch` if, in `next`, a row it writes shares the
    /// key of a UNIQUE index with another row. A key with a NULL is
    /// unique. Records each key's range of the index as read, so that a
    /// transaction that commits a row with the same key first conflicts.
    fn check_unique(&mut self, next: &Indexed<Backend>, batch: &[KeyOp]) -> Result<()> {
        for ix in next.indexes() {
            let Some(def) = self.catalog.index(ix.id).filter(|d| d.unique) else { continue };
            for op in batch {
                let Some(row) = &op.row else { continue };
                let Some((lo, hi)) = unique_range(ix, row) else { continue };
                let repeated = duplicate(ix, &lo, &hi)?;
                if self.track {
                    note_read(&mut self.reads, ix.id, lo, hi)?;
                }
                if repeated {
                    return Err(unique_failed(def));
                }
            }
        }
        Ok(())
    }

    pub fn is_read_only(&self) -> bool {
        self.ddl.is_empty() && self.tables.values().all(|t| t.ops.is_empty())
    }

    /// Build the commit job. `None` for read-only transactions, which commit
    /// trivially at their snapshot.
    pub fn into_job(self, reply: crate::commit::Ack) -> Option<CommitJob> {
        self.make_job(reply, Vec::new())
    }

    fn make_job(self, reply: crate::commit::Ack, mut ops: Batches) -> Option<CommitJob> {
        if ops.is_empty() && self.is_read_only() {
            return None;
        }
        let mut reads = self.reads.ranges;
        // Every writing transaction depends on the schema it saw.
        reads.push(KeyRange::point(CATALOG_TABLE, &Key::int(CATALOG_KEY)));
        let mut writes = Vec::new();
        if !self.ddl.is_empty() {
            writes.push(GKey { table: CATALOG_TABLE, key: Key::int(CATALOG_KEY) });
        }
        for (table, batch) in &ops {
            writes.extend(batch.iter().map(|op| GKey { table: *table, key: op.key.clone_key() }));
        }
        let mut indexed = false;
        for (table, t) in self.tables {
            if t.ops.is_empty() {
                continue;
            }
            let batch = t.ops.into_ops();
            writes.extend(batch.iter().map(|op| GKey { table, key: op.key.clone_key() }));
            if !t.cur.indexes().is_empty() {
                // The commit lane derives the index changes from the rows it
                // commits on: they are this transaction's only if the rows
                // it writes are unchanged since its snapshot.
                indexed = true;
                reads.extend(batch.iter().map(|op| KeyRange { table, lo: op.key.clone_key(), hi: op.key.point_hi() }));
                writes.extend(t.ix_writes);
            }
            ops.push((table, batch));
        }
        let reads = merge_ranges(reads);
        if indexed {
            writes.sort_by(|a, b| a.table.cmp(&b.table).then_with(|| key_cmp(&a.key, &b.key)));
            writes.dedup_by(|a, b| a.table == b.table && key_cmp(&a.key, &b.key) == Ordering::Equal);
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
    pending: Option<&'t OpRuns>,
    table: u32,
    tree: &'t Table,
    max: Option<KeyHandle<'t>>,
    reads: &'t mut ReadLog,
}

impl NewKeys<'_> {
    /// Allocate `n` consecutive keys from `ids` for rows without a key,
    /// above every key in the table and above `above` (the statement's
    /// largest explicit key). Returns the first, and records all `n` as
    /// read.
    pub fn alloc(&mut self, ids: &dyn KeySource, above: Option<i64>, n: usize) -> Result<i64> {
        let max = self.max.as_ref().and_then(|m| m.key().as_int());
        let floor = max.into_iter().chain(above).max().map_or(1, |m| i128::from(m).saturating_add(1));
        let first = ids.alloc(self.table, floor, n)?;
        let span = i64::try_from(n).unwrap_or(i64::MAX).saturating_sub(1);
        note_read(self.reads, self.table, Key::int(first), Key::int(first.saturating_add(span)).point_hi())?;
        Ok(first)
    }

    /// Whether the table holds `key`. Records the key as read. It runs once
    /// per inserted row; without the inlining, the call costs about 12
    /// instructions a row (`cargo xtask perf`, load).
    #[inline(always)]
    pub fn taken(&mut self, key: &Key) -> Result<bool> {
        note_key(self.reads, self.table, key)?;
        // No key is above the largest: skip the lookup.
        Ok(self.max.as_ref().is_some_and(|m| !key_less(m.key(), key))
            && (self.pending.is_some_and(|ops| ops.contains_key(key)) || self.tree.get(key)?.is_some()))
    }
}

/// The column-equals-literal conjuncts of `e`, an AND tree, as
/// `(column, value)` pairs.
fn fixed_cols<'e>(e: &'e Expr, out: &mut Vec<(usize, &'e Value)>) {
    if let Expr::Binary(op, a, b) = e {
        match (op, &**a, &**b) {
            (BinOp::And, a, b) => {
                fixed_cols(a, out);
                fixed_cols(b, out);
            },
            (BinOp::Eq, Expr::Col(c), Expr::Lit(v)) | (BinOp::Eq, Expr::Lit(v), Expr::Col(c)) => out.push((*c, v)),
            _ => {},
        }
    }
}

fn fixed_value<'a>(fixed: &[(usize, &'a Value)], col: usize) -> Option<&'a Value> {
    fixed.iter().find(|(c, v)| *c == col && !matches!(v, Value::Null)).map(|(_, v)| *v)
}

/// A complete range, retained so the winner never repeats its index IO.
struct IndexRange {
    id: u32,
    lo: Key,
    hi: Option<Key>,
    prefix_len: usize,
    found: Vec<LeafSlice>,
    hits: usize,
}

enum Access {
    Primary { rows: usize },
    Secondary(IndexRange),
}

impl Access {
    fn estimate(self, base: JoinInputs, tree: &Arc<Table>, pred: &Expr) -> Result<JoinInputs> {
        let (rows, index_pages) = match self {
            Self::Primary { rows } => {
                // A key span bounds the candidates, but can include gaps.
                // Inspect one leaf for a bounded range. A complete window
                // gives the exact candidate count before residual filters.
                if rows > 1 {
                    let (lo, hi, _) = scan_bounds(&**tree, Some(pred.clone()));
                    if hi.is_some() || (lo != Key::empty() && lo != Key::int(i64::MIN)) {
                        let scan = Scan::start(tree, &lo, &hi, 1, Global)?;
                        let first: usize = scan.slices.iter().map(|s| s.end.saturating_sub(s.start)).sum();
                        let (rest, pages) =
                            scan.next.as_ref().map_or((0, 0), |c| c.table.range_cost(&c.lo, c.hi.as_ref()));
                        return Ok(JoinInputs {
                            rows: rows.min(first.saturating_add(rest)),
                            leaves: base.leaves.min(pages.saturating_add(1)),
                            ..base
                        });
                    }
                }
                (rows, 0)
            },
            Self::Secondary(range) => (range.hits, range.found.len()),
        };
        // At most one base leaf per candidate, plus the index leaves
        // visited again at execution. A miss can still require a seek.
        let leaves = base.leaves.min(rows.max(1)).saturating_add(index_pages);
        Ok(JoinInputs { rows, leaves, ..base })
    }
}

/// Compare eligible paths delivering the same order and filtered rows.
/// Inspection uses the current transaction's immutable trees. Only the
/// winner supplies rows and read dependencies. A wide range cannot pin
/// arbitrarily many base pages, so keep looking for another index.
fn pick_access(
    table: u32,
    t: &Indexed<Backend>,
    pred: &Expr,
    policy: Option<&dyn ScanPolicy>,
    pages: usize,
) -> Result<Access> {
    let mut fixed = Vec::new();
    fixed_cols(pred, &mut fixed);
    let value = |c| fixed_value(&fixed, c);
    // A longer list of equality columns says nothing about relative
    // fanout. An exact primary key spans at most one row, for every
    // encoding. Integer ranges also give a bound for inequalities.
    let (span, prefix): (_, &[usize]) = match t.rows().key_def() {
        Some(d) if d.idx.iter().all(|&c| value(c).is_some()) => (Some(1), &[]),
        Some(d) => match d.word_col() {
            Some(col) => (Some(integer_span(clank_exec::extract_key_range(pred, col))), &[]),
            None => {
                let n = d.idx.iter().take_while(|&&c| value(c).is_some()).count();
                (None, d.idx.get(..n).unwrap_or_default())
            },
        },
        None => (None, &[]),
    };
    let mut rows = span.and_then(|n| usize::try_from(n).ok()).unwrap_or(usize::MAX).min(t.rows().row_count());
    if fixed.is_empty() || t.indexes().is_empty() {
        return Ok(Access::Primary { rows });
    }
    let width = t.rows().schema_exec().len();
    let costs = policy.map_or_else(CostModel::default, ScanPolicy::cost_model);
    // None selects the ordinary verified scan_bounds path.
    let mut search = Search::new(costs.primary_range(t.rows().row_count(), span), None);
    for ix in t.indexes() {
        if !search.worth_exploring(u128::from(costs.index_seek)) {
            break;
        }
        if !ix.def.idx.iter().all(|&c| value(c).is_some()) {
            continue;
        }
        if policy.is_some_and(|p| !p.use_index(table, ix.id, &ix.def.idx)) {
            continue;
        }
        let mut row = vec![Value::Null; width];
        for &c in &ix.def.idx {
            if let (Some(slot), Some(v)) = (row.get_mut(c), value(c)) {
                *slot = v.clone();
            }
        }
        let Some(p) = ix.def.key_of(&row) else { continue };
        let pre = p.to_bytes();
        let prefix_len = pre.len();
        let lo = Key::B(pre);
        let hi = lo.prefix_end();
        let (found, next) = ix.tree.scan_window(&lo, &hi, pages, Global)?;
        if next.is_some() {
            continue;
        }
        let hits = found.iter().map(|s| s.end.saturating_sub(s.start)).sum::<usize>();
        if hits <= pages {
            let path = IndexRange { id: ix.id, lo, hi, prefix_len, found, hits };
            search.offer(costs.table_lookups(hits), Some((&ix.def.idx, path))); // trust-site:planner.access
        }
    }
    // A partial byte-key prefix has no numeric span. The table count
    // can overprice it by the entire size of the table. Refine only
    // if a primary seek can still pay for itself. Probe a leaf at a
    // time until the observed cost rules out switching. These slices
    // supply estimates only. Execution records its own dependencies.
    // When the winning equality range fixes the entire primary
    // prefix, every one of its hits also belongs to that prefix. Its
    // hit count already bounds the primary cost from below.
    let can_improve = search.incumbent().as_ref().is_some_and(|(cols, _)| prefix.iter().any(|c| !cols.contains(c)));
    if can_improve && search.worth_exploring(u128::from(costs.table_seek)) {
        let (lo, hi, _) = scan_bounds(&**t.rows(), Some(pred.clone()));
        let mut scan = Scan::start(t.rows(), &lo, &hi, 1, Global)?;
        let mut seen = 0usize;
        loop {
            for s in &scan.slices {
                seen = seen.saturating_add(s.end.saturating_sub(s.start));
            }
            let bound = costs.primary_range(seen, None);
            if !search.worth_exploring(bound) {
                break;
            }
            if !scan.advance()? {
                rows = seen;
                search.offer(bound, None); // trust-site:planner.prefix
                break;
            }
        }
    }
    Ok(search.finish().map_or(Access::Primary { rows }, |(_, path)| Access::Secondary(path)))
}

/// The range of the index `ix` that holds the keys of rows with the index
/// key of `row`, unless that key has a NULL.
fn unique_range(ix: &IndexTree<Backend>, row: &[Value]) -> Option<(Key, Option<Key>)> {
    if ix.def.idx.iter().any(|&c| matches!(row.get(c), Some(Value::Null) | None)) {
        return None;
    }
    let lo = Key::B(ix.def.key_of(row)?.to_bytes());
    let hi = lo.prefix_end();
    Some((lo, hi))
}

/// Whether two index entries share a unique prefix.
fn duplicate(ix: &IndexTree<Backend>, lo: &Key, hi: &Option<Key>) -> Result<bool> {
    let mut scan = Scan::start(&ix.tree, lo, hi, 1, Global)?;
    let mut n = 0usize;
    loop {
        for s in &scan.slices {
            n = n.saturating_add(s.end.saturating_sub(s.start));
        }
        if n > 1 || !scan.advance()? {
            return Ok(n > 1);
        }
    }
}

fn unique_failed(def: &TableDef) -> Error {
    Error::Constraint(format!("UNIQUE constraint failed: index {}", def.name_str()))
}

/// The new secondary tree already contains every projected key, in
/// order. DML still needs predicate reads for conflict detection.
pub(crate) fn check_unique_all(ix: &IndexTree<Backend>, def: &TableDef) -> Result<()> {
    if ix.unique(Global)? {
        Ok(())
    } else {
        Err(unique_failed(def))
    }
}

/// Resolve the winning index range in primary-key order. The suffix
/// of each index entry is a complete base key (`lemma_enc_key_order`).
fn index_lookup<A: Allocator>(
    mut reads: Option<&mut ReadLog>,
    table: u32,
    t: &Indexed<Backend>,
    range: IndexRange,
    alloc: A,
) -> Result<Vec<LeafSlice, A>> {
    let IndexRange { id, lo, hi, prefix_len, found, hits } = range;
    let rows = t.rows();
    let words = rows.key_def().is_none_or(|d| d.word());
    if let Some(r) = reads.as_deref_mut() {
        note_read(r, id, lo, hi)?;
    }
    let mut out = Vec::new_in(alloc);
    crate::mem::reserve(&mut out, hits)?;
    for s in &found {
        for i in s.start..s.end {
            let k = s
                .leaf
                .primary_suffix(i, prefix_len, words)
                .ok_or_else(|| Error::Corrupt("invalid secondary key suffix".into()))?;
            let hit = rows.scan(&k, &k.point_hi(), Global)?;
            if hit.iter().map(|s| s.end.saturating_sub(s.start)).sum::<usize>() != 1 {
                return Err(Error::Corrupt("an index key without its row".into()));
            }
            if let Some(r) = reads.as_deref_mut() {
                note_key(r, table, &k)?;
            }
            out.extend(hit);
        }
    }
    Ok(out)
}

/// Sort and coalesce overlapping/adjacent ranges per table.
pub fn merge_ranges(mut v: Vec<KeyRange>) -> Vec<KeyRange> {
    v.sort_by(compare_ranges);
    merge_sorted(&mut v);
    v
}

fn compare_ranges(a: &KeyRange, b: &KeyRange) -> Ordering {
    a.table.cmp(&b.table).then_with(|| key_cmp(&a.lo, &b.lo))
}

fn merge_sorted(v: &mut Vec<KeyRange>) {
    v.dedup_by(|next, prev| clank_txn::try_extend_range(prev, next));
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

#[test]
fn compact_reads_match_byte_union_after_every_prefix() {
    use crate::vfs::SimRng;

    let bytes = |k: &Key| match k {
        Key::W(w) => w.to_be_bytes().to_vec(),
        Key::B(b) => b.clone(),
    };
    for seed in 0..64 {
        let mut rng = SimRng::new(seed);
        let mut keys = vec![vec![], vec![0], vec![255], vec![0; 8], vec![255; 8]];
        for _ in 0..12 {
            let b = rng.next().to_be_bytes();
            keys.extend([b[..rng.below(8) as usize].to_vec(), b.to_vec(), [b.as_slice(), &[0]].concat()]);
        }
        keys.sort();
        keys.dedup();
        let n = keys.len();
        let key = |i: usize, word: bool| match keys[i].as_slice().try_into() {
            Ok(b) if word => Key::W(u64::from_be_bytes(b)),
            _ => Key::B(keys[i].clone()),
        };
        // Coverage can change only at an endpoint. Check each resulting
        // byte interval, including the tail above the largest endpoint.
        let mut expected = [0u64; 4];
        let mut reads = ReadLog { ranges: Vec::with_capacity(rng.below(16) as usize), compact: true };
        for step in 0..96 {
            let table = rng.below(4) as usize;
            let lo = rng.below(n as u64) as usize;
            let hi = match rng.below(8) {
                0 => lo,                                  // equal endpoints, possibly different representations
                1 if step >= 64 => n,                     // unbounded
                2 => rng.below((lo + 1) as u64) as usize, // reversed or empty
                _ => (lo + 1 + rng.below(3) as usize).min(n - 1),
            };
            for i in lo..hi {
                expected[table] |= 1 << i;
            }
            let start = key(lo, rng.below(2) == 0);
            let end = (hi < n).then(|| key(hi, rng.below(2) == 0));
            note_read(&mut reads, table as u32, start, end).unwrap();
            let merged = merge_ranges(reads.ranges.clone());
            for ranges in [&reads.ranges, &merged] {
                let mut actual = [0u64; 4];
                for r in ranges {
                    let a = keys.binary_search(&bytes(&r.lo)).unwrap();
                    let b = r.hi.as_ref().map_or(n, |k| keys.binary_search(&bytes(k)).unwrap());
                    assert!(a < b);
                    actual[r.table as usize] |= (1u64 << b) - (1u64 << a);
                }
                assert_eq!(actual, expected, "seed {seed}, step {step}");
            }
        }
    }
}

#[test]
fn repeated_sparse_reads_bound_the_live_buffer() {
    // All keys are disjoint, so merging just the last recorded interval
    // would retain every visit. Check peak capacity before commit.
    for distinct in [1, 3, 32, 127, 128, 129] {
        let mut reads = ReadLog { ranges: Vec::new(), compact: true };
        for i in 0..(distinct * 64) {
            note_key(&mut reads, 1, &Key::W(2 * ((i * 131) % distinct) as u64)).unwrap();
            assert!(reads.ranges.capacity() <= (4 * distinct).max(4));
        }
        assert_eq!(merge_ranges(reads.ranges).len(), distinct);
    }
}

#[test]
fn deferred_statements_match_eager_execution_and_reopen() {
    use crate::vfs::{SimRng, SimVfs};
    use crate::{Database, Options, Output};

    fn run(seed: u64, eager: bool) -> Vec<(String, Result<Output>)> {
        let disk = Arc::new(SimVfs::new());
        let open = || {
            Database::open_with(
                disk.clone(),
                Options { sim: Some(seed), pool_pages: (seed % 3) as usize, ..Options::default() },
            )
            .unwrap()
        };
        let db = open();
        let mut c = db.connect();
        c.execute(
            "CREATE TABLE a(id INTEGER PRIMARY KEY, v INTEGER);
                   INSERT INTO a VALUES (0,0),(90,90);
                   CREATE TABLE p(k TEXT,n INTEGER,v INTEGER, PRIMARY KEY(k,n));
                   CREATE TABLE h(v INTEGER);
                   CREATE TABLE i(id INTEGER PRIMARY KEY,v INTEGER);
                   CREATE UNIQUE INDEX ix ON i(v)",
        )
        .unwrap();
        if seed.is_multiple_of(2) {
            db.checkpoint().unwrap();
        }
        c.execute("BEGIN").unwrap();
        // Keep the SQL planner, read tracking and commit path identical.
        // Only the private table update strategy differs.
        if eager {
            c.sess.txn.as_mut().unwrap().defer_puts = false;
        }
        c.execute(
            "INSERT INTO a VALUES(10,1),(70,1);
                   INSERT INTO p VALUES('x',10,1),('z',70,1);
                   INSERT INTO h VALUES(1),(2)",
        )
        .unwrap();
        let pending = c.sess.txn.as_ref().unwrap().tables.values().filter(|t| t.deferred).count();
        assert_eq!(pending, if eager { 0 } else { 3 });
        let mut rng = SimRng::new(seed);
        let mut transcript = Vec::new();
        let mut step = |sql: String| {
            let r = c.execute(&sql);
            assert!(matches!(r, Ok(_) | Err(Error::Constraint(_) | Error::Eval(_))), "seed {seed}: {sql}: {r:?}");
            transcript.push((sql, r));
        };
        step("INSERT INTO a VALUES(11,2),(70,3)".into());
        step("SELECT * FROM a WHERE id>=11 AND id<70 ORDER BY id".into());
        for j in 0..24 {
            let k = rng.below(8) * 10;
            let v = rng.below(4);
            let hi = k + rng.below(12);
            step(match rng.below(14) {
                0 | 1 => format!("INSERT INTO a VALUES({k},{v})"),
                2 => format!("INSERT INTO p VALUES('x',{k},{v})"),
                3 => format!("INSERT INTO h VALUES({j})"),
                4 => format!("INSERT INTO i VALUES({j},{v})"),
                5 => format!("UPDATE a SET id=id+1 WHERE id={k}"),
                6 => format!("DELETE FROM p WHERE k='x' AND n={k}"),
                7 => format!("UPDATE a SET v=99 WHERE id={k}"),
                8 => format!("INSERT INTO a(v) VALUES({v})"),
                9 => format!("UPDATE a SET v=1/(id-{k}) WHERE id<80"),
                10 => format!("SELECT * FROM p WHERE k='x' AND n>={k} AND n<{hi} ORDER BY n"),
                11 => format!("SELECT a.id,p.v FROM a JOIN p ON a.id=p.n WHERE a.id={k} ORDER BY p.k"),
                _ => format!("SELECT * FROM a WHERE id>={k} AND id<{hi} ORDER BY id"),
            });
        }
        match seed % 4 {
            0 => step("CREATE UNIQUE INDEX u ON a(v)".into()),
            1 => step("CREATE INDEX pkv ON p(v)".into()),
            2 => step("DROP TABLE h; CREATE TABLE h(v INTEGER); INSERT INTO h VALUES (42)".into()),
            _ => step("SELECT * FROM a WHERE id=10".into()),
        }
        let end = match seed % 5 {
            0 => "ROLLBACK",
            1 => {
                db.connect().execute("INSERT INTO a VALUES(10,5)").unwrap();
                "COMMIT"
            },
            _ => "COMMIT",
        };
        let outcome = c.execute(end);
        assert_eq!(outcome, if seed % 5 == 1 { Err(Error::Conflict) } else { Ok(Output::Ok) });
        transcript.push((end.into(), outcome));
        let snapshot = |db: &Database| {
            let mut reader = db.connect();
            [
                "a ORDER BY id",
                "p ORDER BY k,n",
                "h ORDER BY v",
                "i ORDER BY id",
                "i WHERE v=2",
                "p WHERE v=1 ORDER BY k,n",
            ]
            .map(|from| reader.execute(&format!("SELECT * FROM {from}")).unwrap())
        };
        let committed = snapshot(&db);
        drop(c);
        drop(db);
        assert_eq!(snapshot(&open()), committed, "reopen seed {seed}");
        transcript.extend(committed.map(|r| ("reopen".into(), Ok(r))));
        transcript
    }
    for seed in 0..64 {
        let (actual, expected) = (run(seed, false), run(seed, true));
        assert_eq!(actual.len(), expected.len());
        for (got, want) in actual.into_iter().zip(expected) {
            assert_eq!(got, want, "seed {seed}");
        }
    }
}
