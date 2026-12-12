//! A table version with its indexes (DESIGN.md, S6).
//!
//! [`Indexed`] holds a table's rows and, for each index of the table, its
//! id, its key columns and its tree. Its type invariant is that each index
//! tree holds exactly the index of the rows (`ix_ok`, `index_holds`): the
//! index key of each row, with an empty row, and nothing else.
//!
//! Every way to make an `Indexed` keeps it. A new table has no indexes.
//! [`Indexed::add_index`] builds the new index from the rows in one pass
//! (`build_index`). [`Indexed::apply`] applies a batch to the rows and, in
//! the same version, its index changes to each index: for each write, the
//! delete of the old row's index key and the put of the new one
//! (`index_ops_of`, from the old version's row). `lemma_index_ops` shows
//! that the changed index is the index of the changed rows.
use clank_spec::*;
use clank_store::*;
#[cfg(verus_keep_ghost)]
use clank_txn::lemma_apply_ops_map;
use clank_txn::OpRuns;
#[cfg(verus_keep_ghost)]
use clank_wal::{has_index, TableV};
use std::alloc::Allocator;
use std::sync::Arc;
use vstd::prelude::*;

verus! {

broadcast use group_bytes_lt;

/// The changes of a batch to the indexes of a table: for each index, its
/// id and its batch.
pub type IndexOps = Vec<(u32, Vec<KeyOp>)>;

/// One index of a table.
pub struct IndexTree<S: Storage> {
    /// The index's id, in the id space of tables.
    pub id: u32,
    /// The index's key columns, as positions in the table's rows.
    pub def: Arc<KeyDef>,
    /// The index: a key for each row, with an empty row.
    pub tree: Arc<Keyed<S>>,
}

/// The tree of `x` is the index of the rows `rows` by its key columns.
pub open spec fn ix_ok<S: Storage>(x: IndexTree<S>, rows: Seq<Entry>) -> bool {
    &&& (*x.tree).schema() == Seq::<ColType>::empty()
    &&& (*x.tree).key_view() is None
    &&& (*x.tree).inv()
    &&& index_holds((*x.tree).entries(), rows, x.def@)
}

/// A table version and its indexes. See the module documentation.
pub struct Indexed<S: Storage> {
    rows: Arc<Keyed<S>>,
    /// `None` when the table has no index, the common case, which then
    /// costs nothing more than the rows.
    ixs: Option<Arc<Vec<IndexTree<S>>>>,
}

impl<S: Storage> Indexed<S> {
    /// The indexes.
    pub closed spec fn ix_list(&self) -> Seq<IndexTree<S>> {
        match self.ixs {
            Some(v) => v@,
            None => Seq::empty(),
        }
    }

    /// The table: its column types, its key definition, its rows, and the
    /// id and key columns of each index.
    pub closed spec fn table(&self) -> TableV {
        (
            (*self.rows).schema(),
            (*self.rows).key_view(),
            (*self.rows).entries(),
            self.ix_list().map_values(|x: IndexTree<S>| (x.id, x.def@)),
        )
    }

    /// The rows keep their invariant, and each index tree holds the index
    /// of the rows.
    pub closed spec fn ok(&self) -> bool {
        &&& (*self.rows).inv()
        &&& forall|j: int| 0 <= j < self.ix_list().len() ==> ix_ok(#[trigger] self.ix_list()[j], (*self.rows).entries())
    }

    #[verifier::type_invariant]
    spec fn type_inv(&self) -> bool {
        self.ok()
    }

    /// A table without indexes.
    pub(crate) fn new(rows: Keyed<S>) -> (r: Indexed<S>)
        requires
            rows.inv(),
        ensures
            r.table() == (rows.schema(), rows.key_view(), rows.entries(), Seq::<(u32, KeyDefV)>::empty()),
    {
        let r = Indexed { rows: Arc::new(rows), ixs: None };
        assert(r.table().3 =~= Seq::<(u32, KeyDefV)>::empty());
        r
    }

    /// An empty table with the column types `schema`, keyed by `key`,
    /// without indexes.
    pub fn empty(ctx: &S::Ctx, schema: Vec<ColType>, key: Option<KeyDef>) -> (r: Result<Indexed<S>, StorageError>)
        ensures
            r matches Ok(t) ==> t.table() == (
                schema@,
                opt_def_view(key),
                Seq::<Entry>::empty(),
                Seq::<(u32, KeyDefV)>::empty(),
            ) && t.ok(),
    {
        let rows = Keyed::<S>::new(ctx, schema, key)?;
        let t = Indexed::new(rows);
        proof {
            use_type_invariant(&t);
        }
        Ok(t)
    }

    /// The invariant holds of each table: a table is made only by the
    /// functions of this module, which keep it.
    #[inline(always)]
    pub fn prove_ok(&self)
        ensures
            self.ok(),
    {
        proof {
            use_type_invariant(self);
        }
    }

    /// The rows.
    pub fn rows(&self) -> (r: &Arc<Keyed<S>>)
        ensures
            (**r).schema() == self.table().0,
            (**r).key_view() == self.table().1,
            (**r).entries() == self.table().2,
            (**r).inv(),
    {
        proof {
            use_type_invariant(self);
        }
        &self.rows
    }

    /// The indexes; each holds the index of the rows by its key columns.
    pub fn indexes(&self) -> (r: &[IndexTree<S>])
        ensures
            r@.map_values(|x: IndexTree<S>| (x.id, x.def@)) == self.table().3,
            forall|j: int| 0 <= j < r@.len() ==> ix_ok(#[trigger] r@[j], self.table().2),
    {
        proof {
            use_type_invariant(self);
        }
        match &self.ixs {
            None => {
                let r: &[IndexTree<S>] = &[];
                assert(r@ =~= self.ix_list());
                r
            },
            Some(v) => v.as_slice(),
        }
    }

    /// The table has an index with the id `id`.
    pub fn has_index(&self, id: u32) -> (r: bool)
        ensures
            r == has_index(self.table(), id),
    {
        let ixs = self.indexes();
        let ghost t = self.table();
        let mut i: usize = 0;
        while i < ixs.len()
            invariant
                i <= ixs@.len(),
                ixs@.map_values(|x: IndexTree<S>| (x.id, x.def@)) == t.3,
                t == self.table(),
                forall|j: int| 0 <= j < i ==> (#[trigger] t.3[j]).0 != id,
            decreases ixs@.len() - i,
        {
            if ixs[i].id == id {
                assert(t.3[i as int].0 == id);
                return true;
            }
            i += 1;
        }
        false
    }

    /// Apply the batch `run` to the rows, and its index changes to each
    /// index. `None` exactly when `Keyed::apply_checked` refuses the batch.
    /// Also the index changes: for each index, its id and its batch.
    pub fn apply(&self, run: &[KeyOp]) -> (r: Option<Result<(Indexed<S>, IndexOps), StorageError>>)
        ensures
            r is None <==> !(ops_sorted(ops_view(run@)) && ops_fit(ops_view(run@), self.table().0) && (
            self.table().1 matches Some(d) ==> ops_pk_consistent(ops_view(run@), d))),
            r matches Some(Ok((n, ixo))) ==> {
                &&& n.ok()
                &&& n.table() == (
                    self.table().0,
                    self.table().1,
                    apply_ops(self.table().2, ops_view(run@)),
                    self.table().3,
                )
                &&& ixo@.len() == self.table().3.len()
                &&& forall|j: int|
                    0 <= j < ixo@.len() ==> (#[trigger] ixo@[j]).0 == self.table().3[j].0 && ops_map(
                        ops_view(ixo@[j].1@),
                    ) == index_ops(entries_map(self.table().2), self.table().3[j].1, ops_view(run@))
            },
    {
        proof {
            use_type_invariant(self);
        }
        let rows = match self.rows.apply_checked(run) {
            None => return None,
            Some(Err(e)) => return Some(Err(e)),
            Some(Ok(n)) => n,
        };
        let (ixs, ixo) = match &self.ixs {
            None => (None, Vec::new()),
            Some(v) => match update_indexes(&self.rows, v.as_slice(), run) {
                Ok((w, o)) => (Some(Arc::new(w)), o),
                Err(e) => return Some(Err(e)),
            },
        };
        let r = Indexed { rows: Arc::new(rows), ixs };
        proof {
            use_type_invariant(&r);
        }
        assert(r.table().3 =~= self.table().3);
        Some(Ok((r, ixo)))
    }

    /// This table with the index `id` keyed by `d` added, built from the
    /// rows (`alloc` holds one window of the scan).
    pub fn add_index<A: Allocator>(&self, ctx: &S::Ctx, id: u32, d: KeyDef, alloc: A) -> (r: Result<
        Indexed<S>,
        StorageError,
    >)
        ensures
            r matches Ok(n) ==> n.table() == (
                self.table().0,
                self.table().1,
                self.table().2,
                self.table().3.push((id, d@)),
            ) && n.ok(),
    {
        proof {
            use_type_invariant(self);
        }
        let tree = build_index(ctx, &self.rows, &d, alloc)?;
        let x = IndexTree { id, def: Arc::new(d), tree: Arc::new(tree) };
        let mut v = match &self.ixs {
            None => Vec::new(),
            Some(w) => clone_ixs(w.as_slice()),
        };
        let ghost old_list = v@;
        assert(old_list == self.ix_list());
        v.push(x);
        assert(forall|j: int| 0 <= j < v@.len() ==> ix_ok(#[trigger] v@[j], (*self.rows).entries())) by {
            assert forall|j: int| 0 <= j < v@.len() implies ix_ok(#[trigger] v@[j], (*self.rows).entries()) by {
                if j < old_list.len() {
                    assert(v@[j] == old_list[j]);
                }
            }
        }
        let r = Indexed { rows: Arc::clone(&self.rows), ixs: Some(Arc::new(v)) };
        proof {
            use_type_invariant(&r);
        }
        assert(r.ix_list() =~= self.ix_list().push(x));
        assert(r.table().3 =~= self.table().3.push((id, d@)));
        Ok(r)
    }
}

impl<S: Storage> Clone for Indexed<S> {
    /// The same version: the rows and indexes are shared.
    fn clone(&self) -> (r: Self)
        ensures
            r == *self,
            r.ok(),
    {
        proof {
            use_type_invariant(self);
        }
        let ixs = match &self.ixs {
            None => None,
            Some(v) => Some(Arc::clone(v)),
        };
        Indexed { rows: Arc::clone(&self.rows), ixs }
    }
}

/// Another list of the same index trees.
fn clone_ixs<S: Storage>(w: &[IndexTree<S>]) -> (r: Vec<IndexTree<S>>)
    ensures
        r@ == w@,
{
    let mut r: Vec<IndexTree<S>> = Vec::with_capacity(w.len());
    let mut i: usize = 0;
    while i < w.len()
        invariant
            i <= w@.len(),
            r@ == w@.take(i as int),
        decreases w@.len() - i,
    {
        let x = &w[i];
        r.push(IndexTree { id: x.id, def: Arc::clone(&x.def), tree: Arc::clone(&x.tree) });
        assert(w@.take(i + 1) =~= w@.take(i as int).push(w@[i as int]));
        i += 1;
    }
    assert(w@.take(w@.len() as int) =~= w@);
    r
}

/// The map of one op.
proof fn lemma_ops_map_one(x: OpV)
    ensures
        ops_map(seq![x]) == Map::<Seq<u8>, Option<Seq<Val>>>::empty().insert(x.0, x.1),
{
    assert(seq![x].drop_last() =~= Seq::<OpV>::empty());
    assert(ops_map(Seq::<OpV>::empty()) == Map::<Seq<u8>, Option<Seq<Val>>>::empty());
    assert(seq![x].last() == x);
}

/// The map of two ops.
proof fn lemma_ops_map_two(x: OpV, y: OpV)
    ensures
        ops_map(seq![x, y]) == Map::<Seq<u8>, Option<Seq<Val>>>::empty().insert(x.0, x.1).insert(y.0, y.1),
{
    assert(seq![x, y].drop_last() =~= seq![x]);
    assert(seq![x, y].last() == y);
    lemma_ops_map_one(x);
}

/// Push the index changes of a row whose index key goes from `o` to `n`
/// (`step_ops`).
fn push_step(runs: &mut OpRuns, o: Option<Key>, n: Option<Key>)
    ensures
        final(runs).map() == old(runs).map().union_prefer_right(step_ops(opt_key_view(o), opt_key_view(n))),
{
    let ghost ov = opt_key_view(o);
    let ghost nv = opt_key_view(n);
    let ghost s = step_ops(ov, nv);
    let e: Vec<Value> = Vec::new();
    assert(e.deep_view() =~= Seq::<Val>::empty());
    let mut batch: Vec<KeyOp> = Vec::new();
    match (o, n) {
        (None, None) => {
            assert(s =~= Map::<Seq<u8>, Option<Seq<Val>>>::empty());
            assert(runs.map().union_prefer_right(s) =~= runs.map());
            return ;
        },
        (Some(a), None) => {
            batch.push(KeyOp { key: a, row: None });
            proof {
                lemma_ops_map_one(ops_view(batch@)[0]);
                assert(ops_view(batch@) =~= seq![ops_view(batch@)[0]]);
                assert(ops_map(ops_view(batch@)) =~= s);
            }
        },
        (None, Some(b)) => {
            batch.push(KeyOp { key: b, row: Some(e) });
            proof {
                lemma_ops_map_one(ops_view(batch@)[0]);
                assert(ops_view(batch@) =~= seq![ops_view(batch@)[0]]);
                assert(ops_map(ops_view(batch@)) =~= s);
            }
        },
        (Some(a), Some(b)) => {
            if key_same(&a, &b) {
                assert(s =~= Map::<Seq<u8>, Option<Seq<Val>>>::empty());
                assert(runs.map().union_prefer_right(s) =~= runs.map());
                return ;
            }
            if key_less(&a, &b) {
                batch.push(KeyOp { key: a, row: None });
                batch.push(KeyOp { key: b, row: Some(e) });
            } else {
                batch.push(KeyOp { key: b, row: Some(e) });
                batch.push(KeyOp { key: a, row: None });
            }
            proof {
                let bv = ops_view(batch@);
                lemma_ops_map_two(bv[0], bv[1]);
                assert(bv =~= seq![bv[0], bv[1]]);
                assert(ops_map(bv) =~= s);
            }
        },
    }
    runs.push(batch);
}

/// The index changes of the batch `run` to the rows of `base`, for the
/// index keyed by `d` (`index_ops`), as one sorted batch. The old row of
/// each write is a point lookup in `base`.
pub fn index_ops_of<S: Storage>(base: &Keyed<S>, d: &KeyDef, run: &[KeyOp]) -> (r: Result<
    Vec<KeyOp>,
    StorageError,
>)
    ensures
        r matches Ok(ops) ==> {
            &&& ops_sorted(ops_view(ops@))
            &&& ops_map(ops_view(ops@)) == index_ops(entries_map(base.entries()), d@, ops_view(run@))
        },
{
    let ghost m = entries_map(base.entries());
    let ghost s = ops_view(run@);
    proof {
        base.lemma_wf();
    }
    let mut runs = OpRuns::empty();
    let mut i: usize = 0;
    while i < run.len()
        invariant
            i <= run@.len(),
            s == ops_view(run@),
            m == entries_map(base.entries()),
            keys_sorted(base.entries()),
            runs.map() == index_ops(m, d@, s.take(i as int)),
        decreases run@.len() - i,
    {
        let op = &run[i];
        let old = base.get(&op.key)?;
        let o = match &old {
            Some(r) => index_key_of(d, &op.key, r.as_slice()),
            None => None,
        };
        let n = match &op.row {
            Some(r) => index_key_of(d, &op.key, r.as_slice()),
            None => None,
        };
        proof {
            lemma_lookup_map(base.entries(), op.key@);
            if let Some(r) = &old {
                assert(r.deep_view() =~= r@.map_values(|v: Value| v@));
            }
            if let Some(r) = &op.row {
                assert(r.deep_view() =~= r@.map_values(|v: Value| v@));
            }
            assert(s[i as int] == op@);
            assert(opt_key_view(o) == old_index_key(m, d@, op.key@));
            assert(opt_key_view(n) == new_index_key(d@, op.key@, s[i as int].1));
            assert(s.take(i + 1).drop_last() =~= s.take(i as int));
            assert(s.take(i + 1).last() == s[i as int]);
        }
        push_step(&mut runs, o, n);
        i += 1;
    }
    assert(s.take(run@.len() as int) =~= s);
    Ok(runs.into_ops())
}

/// The index `x` of the rows `old` after the sorted batch `run`, and its
/// changes.
fn update_index<S: Storage>(old: &Keyed<S>, x: &IndexTree<S>, run: &[KeyOp]) -> (r: Result<
    (IndexTree<S>, Vec<KeyOp>),
    StorageError,
>)
    requires
        ops_sorted(ops_view(run@)),
        ix_ok(*x, old.entries()),
    ensures
        r matches Ok((y, o)) ==> {
            &&& y.id == x.id
            &&& y.def@ == x.def@
            &&& ix_ok(y, apply_ops(old.entries(), ops_view(run@)))
            &&& ops_map(ops_view(o@)) == index_ops(entries_map(old.entries()), x.def@, ops_view(run@))
        },
{
    let ops = index_ops_of(old, &x.def, run)?;
    let ghost m = entries_map(old.entries());
    let ghost s = ops_view(run@);
    let ghost d = x.def@;
    let ghost ix = (*x.tree).entries();
    let ghost iv = ops_view(ops@);
    proof {
        old.lemma_wf();
        x.tree.lemma_wf();
        lemma_index_ops_empty(m, d, s);
        lemma_empty_puts_fit(iv);
        lemma_apply_ops_map(ix, iv);
        lemma_index_ops(m, d, s);
        lemma_apply_ops_map(old.entries(), s);
        assert(entries_map(apply_ops(ix, iv)) == index_map(entries_map(apply_ops(old.entries(), s)), d));
    }
    if ops.is_empty() {
        assert(apply_ops(ix, iv) == ix);
        return Ok((IndexTree { id: x.id, def: Arc::clone(&x.def), tree: Arc::clone(&x.tree) }, ops));
    }
    let tree = match x.tree.apply_checked(ops.as_slice()) {
        Some(Ok(t)) => t,
        Some(Err(e)) => return Err(e),
        None => {
            assert(false);
            return Err(StorageError::Corrupt);
        },
    };
    Ok((IndexTree { id: x.id, def: Arc::clone(&x.def), tree: Arc::new(tree) }, ops))
}

/// The indexes `ixs` of the rows `old` after the batch `run`, and the
/// changes of each, with its id.
fn update_indexes<S: Storage>(old: &Keyed<S>, ixs: &[IndexTree<S>], run: &[KeyOp]) -> (r: Result<
    (Vec<IndexTree<S>>, IndexOps),
    StorageError,
>)
    requires
        ops_sorted(ops_view(run@)),
        forall|j: int| 0 <= j < ixs@.len() ==> ix_ok(#[trigger] ixs@[j], old.entries()),
    ensures
        r matches Ok((w, o)) ==> {
            &&& w@.map_values(|x: IndexTree<S>| (x.id, x.def@)) == ixs@.map_values(
                |x: IndexTree<S>| (x.id, x.def@),
            )
            &&& forall|j: int| 0 <= j < w@.len() ==> ix_ok(#[trigger] w@[j], apply_ops(old.entries(), ops_view(run@)))
            &&& o@.len() == ixs@.len()
            &&& forall|j: int|
                0 <= j < o@.len() ==> (#[trigger] o@[j]).0 == ixs@[j].id && ops_map(ops_view(o@[j].1@)) == index_ops(
                    entries_map(old.entries()),
                    ixs@[j].def@,
                    ops_view(run@),
                )
        },
{
    let ghost rows = apply_ops(old.entries(), ops_view(run@));
    let mut w: Vec<IndexTree<S>> = Vec::with_capacity(ixs.len());
    let mut o: IndexOps = Vec::with_capacity(ixs.len());
    let mut i: usize = 0;
    while i < ixs.len()
        invariant
            i <= ixs@.len(),
            ops_sorted(ops_view(run@)),
            rows == apply_ops(old.entries(), ops_view(run@)),
            forall|j: int| 0 <= j < ixs@.len() ==> ix_ok(#[trigger] ixs@[j], old.entries()),
            w@.len() == i,
            o@.len() == i,
            forall|j: int| 0 <= j < i ==> (#[trigger] w@[j]).id == ixs@[j].id && w@[j].def@ == ixs@[j].def@,
            forall|j: int| 0 <= j < i ==> ix_ok(#[trigger] w@[j], rows),
            forall|j: int|
                0 <= j < i ==> (#[trigger] o@[j]).0 == ixs@[j].id && ops_map(ops_view(o@[j].1@)) == index_ops(
                    entries_map(old.entries()),
                    ixs@[j].def@,
                    ops_view(run@),
                ),
        decreases ixs@.len() - i,
    {
        let (y, ops) = update_index(old, &ixs[i], run)?;
        o.push((y.id, ops));
        w.push(y);
        i += 1;
    }
    assert(w@.map_values(|x: IndexTree<S>| (x.id, x.def@)) =~= ixs@.map_values(|x: IndexTree<S>| (x.id, x.def@)));
    Ok((w, o))
}

/// The changes for consecutive windows compose in primary key order,
/// even when their secondary keys interleave.
proof fn lemma_index_concat(d: KeyDefV, a: Seq<Entry>, b: Seq<Entry>)
    ensures ({
        let e = Map::<Seq<u8>, Seq<Val>>::empty();
        index_ops(e, d, puts(a + b)) == index_ops(e, d, puts(a)).union_prefer_right(index_ops(e, d, puts(b)))
    }),
    decreases b.len(),
{
    let e = Map::<Seq<u8>, Seq<Val>>::empty();
    if b.len() > 0 {
        lemma_index_concat(d, a, b.drop_last());
        assert(puts(a + b).drop_last() =~= puts(a + b.drop_last()));
        assert(puts(b).drop_last() =~= puts(b.drop_last()));
        assert(puts(a + b).last() == puts(b).last());
    } else {
        assert(a + b =~= a);
    }
    assert(index_ops(e, d, puts(a + b)) =~= index_ops(e, d, puts(a)).union_prefer_right(index_ops(e, d, puts(b))));
}

/// Extend the pending sorted runs with one source leaf. The caller drops
/// the leaf before scanning further or applying the batch.
fn feed_leaf(runs: &mut OpRuns, sl: &LeafSlice, d: &KeyDef, mut room: usize, Ghost(pre): Ghost<Seq<Entry>>)
    -> (r: Result<usize, StorageError>)
    requires
        sl.wf(),
        old(runs).map() == index_ops(Map::empty(), d@, puts(pre)),
    ensures
        r is Ok ==> final(runs).map() == index_ops(Map::empty(), d@,
            puts(pre + sl.leaf.entries().subrange(sl.start as int, sl.end as int))),
{
    let ghost e = Map::<Seq<u8>, Seq<Val>>::empty();
    let ghost le = sl.leaf.entries();
    assert(sl.wf());
    let mut j: usize = sl.start;
    assert(le.subrange(sl.start as int, j as int) =~= Seq::<Entry>::empty());
    assert(pre + le.subrange(sl.start as int, j as int) =~= pre);
    while j < sl.end
        invariant
            sl.start <= j <= sl.end <= le.len(),
            le == sl.leaf.entries(),
            e == Map::<Seq<u8>, Seq<Val>>::empty(),
            runs.map() == index_ops(e, d@, puts(pre + le.subrange(sl.start as int, j as int))),
        decreases sl.end - j,
    {
        let k = sl.leaf.key(j);
        let row = match sl.leaf.row(j) {
            Ok(r) => r,
            Err(_) => return Err(StorageError::OutOfMemory),
        };
        let n = index_key_of(d, &k, row.as_slice());
        proof {
            let done = pre + le.subrange(sl.start as int, j as int);
            let x = le[j as int];
            assert(row.deep_view() =~= row@.map_values(|v: Value| v@));
            assert(pre + le.subrange(sl.start as int, j + 1) =~= done.push(x));
            assert(puts(done.push(x)) =~= puts(done).push((x.0, Some(x.1))));
            assert(puts(done.push(x)).drop_last() =~= puts(done));
            assert(index_step(e, d@, x.0, Some(x.1)) == step_ops(None, opt_key_view(n)));
        }
        if let Some(Key::B(bytes)) = &n {
            room = room.saturating_sub(bytes.len());
        }
        push_step(runs, None, n);
        j += 1;
    }
    Ok(room)
}

/// The private tree contains exactly the changes of the consumed prefix.
#[verifier::opaque]
spec fn built(d: KeyDefV, rows: Seq<Entry>) -> Map<Seq<u8>, Seq<Val>> {
    let e = Map::<Seq<u8>, Seq<Val>>::empty();
    apply_ops_map(e, index_ops(e, d, puts(rows)))
}

proof fn lemma_built(d: KeyDefV, rows: Seq<Entry>)
    requires keys_sorted(rows),
    ensures built(d, rows) == index_map(entries_map(rows), d),
{
    reveal(built);
    lemma_puts(rows);
    lemma_index_ops(Map::empty(), d, puts(rows));
    lemma_index_empty(d);
}

proof fn lemma_extend(d: KeyDefV, a: Seq<Entry>, b: Seq<Entry>)
    ensures built(d, a + b) == apply_ops_map(built(d, a), index_ops(Map::empty(), d, puts(b))),
{
    reveal(built);
    let e = Map::<Seq<u8>, Seq<Val>>::empty();
    lemma_index_concat(d, a, b);
    lemma_apply_ops_map_compose(e, index_ops(e, d, puts(a)), index_ops(e, d, puts(b)));
}

fn extend_index<S: Storage>(
    t: &Keyed<S>, runs: OpRuns, Ghost(d): Ghost<KeyDefV>, Ghost(done): Ghost<Seq<Entry>>, Ghost(rows): Ghost<Seq<Entry>>,
) -> (r: Result<Keyed<S>, StorageError>)
    requires
        t.inv(),
        t.schema() == Seq::<ColType>::empty(),
        t.key_view() is None,
        entries_map(t.entries()) == built(d, done),
        runs.map() == index_ops(Map::empty(), d, puts(rows)),
    ensures
        r matches Ok(n) ==> {
            &&& n.inv()
            &&& n.schema() == Seq::<ColType>::empty()
            &&& n.key_view() is None
            &&& entries_map(n.entries()) == built(d, done + rows)
        },
{
    let ops = runs.into_ops();
    proof {
        lemma_index_ops_empty(Map::empty(), d, puts(rows));
        lemma_empty_puts_fit(ops_view(ops@));
    }
    let ghost iv = ops_view(ops@);
    proof {
        t.lemma_wf();
        lemma_apply_ops_map(t.entries(), iv);
        lemma_extend(d, done, rows);
        assert(entries_map(apply_ops(t.entries(), iv)) == built(d, done + rows));
    }
    let next = match t.apply_checked(ops.as_slice()) {
        Some(Ok(r)) => r,
        Some(Err(err)) => return Err(err),
        None => {
            assert(false);
            return Err(StorageError::Corrupt);
        },
    };
    Ok(next)
}

proof fn lemma_suffix(done: Seq<Entry>, rows: Seq<Entry>, rest: Seq<Entry>)
    ensures (done + rows) + rest == done + (rows + rest),
{
    assert((done + rows) + rest =~= done + (rows + rest));
}

// End a run after the leaf that reaches either target. Count encoded
// bytes including the primary suffix, and limit metadata for short keys.
const RUN_BYTES: usize = 6 * 1024 * 1024;
const RUN_ROWS: usize = 16 * 1024;

/// The index keyed by `d` of the rows of `base`, built in one pass.
fn build_index<S: Storage, A: Allocator>(ctx: &S::Ctx, base: &Keyed<S>, d: &KeyDef, alloc: A) -> (r: Result<
    Keyed<S>,
    StorageError,
>)
    ensures
        r matches Ok(t) ==> {
            &&& t.schema() == Seq::<ColType>::empty()
            &&& t.key_view() is None
            &&& t.inv()
            &&& index_holds(t.entries(), base.entries(), d@)
        },
{
    hide(entries_in_range);

    let ghost all = base.entries();
    proof {
        base.lemma_wf();
        lemma_range_everything(all);
    }
    let mut lo = Key::empty();
    let mut t = Keyed::<S>::new(ctx, Vec::new(), None)?;
    let ghost mut done = Seq::<Entry>::empty();
    proof {
        lemma_built(d@, done);
        lemma_index_empty(d@);
    }
    assert(done + all =~= all);
    // A generic backend can split even an empty range. Bound the number
    // of requests independently of the size of the byte key space.
    let mut left = usize::MAX;
    let mut runs = OpRuns::empty();
    let mut room = RUN_BYTES;
    let mut slots = RUN_ROWS;
    let ghost mut pending = Seq::<Entry>::empty();
    assert(done + pending =~= done);
    loop
        invariant
            all == base.entries(),
            keys_sorted(all),
            t.inv(),
            t.schema() == Seq::<ColType>::empty(),
            t.key_view() is None,
            (done + pending) + entries_in_range(all, lo@, None) == all,
            runs.map() == index_ops(Map::empty(), d@, puts(pending)),
            entries_map(t.entries()) == built(d@, done),
        decreases left,
    {
        if left == 0 {
            return Err(StorageError::Corrupt);
        }
        left -= 1;
        let ghost prior = done + pending;
        let (next, Ghost(rows)) = {
            let (slices, next) = base.scan_window(&lo, &None, 1, &alloc)?;
            let ghost rows = slices_entries(slices@);
            if slices.len() == 1 {
                let sl = &slices[0];
                assert(sl.wf());
                assert(slices@.drop_last() =~= Seq::<LeafSlice>::empty());
                assert(slices@.last() == *sl);
                assert(slices_entries(slices@.drop_last()) =~= Seq::<Entry>::empty());
                assert(rows =~= sl.leaf.entries().subrange(sl.start as int, sl.end as int));
                room = feed_leaf(&mut runs, sl, d, room, Ghost(pending))?;
                slots = slots.saturating_sub(sl.end - sl.start);
            } else {
                assert(slices@ =~= Seq::<LeafSlice>::empty());
                assert(pending + rows =~= pending);
            }
            (next, Ghost(rows))
        };
        proof {
            pending = pending + rows;
            assert(done + pending =~= prior + rows);
        }
        if room == 0 || slots == 0 || next.is_none() {
            t = extend_index(&t, runs, Ghost(d@), Ghost(done), Ghost(pending))?;
            runs = OpRuns::empty();
            room = RUN_BYTES;
            slots = RUN_ROWS;
            proof {
                done = done + pending;
                pending = Seq::<Entry>::empty();
                assert(done + pending =~= done);
            }
        }
        match next {
            Some(k) => {
                proof {
                    lemma_suffix(prior, rows, entries_in_range(all, k@, None));
                }
                assert((done + pending) + entries_in_range(all, k@, None) == all);
                lo = k;
            },
            None => {
                proof {
                    assert(done == all);
                    lemma_built(d@, all);
                }
                return Ok(t);
            },
        }
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use std::alloc::Global;
    use std::sync::{Mutex, Weak};

    #[derive(Default)]
    struct ObservedPages {
        previous: Mutex<Weak<Leaf>>,
        source_rows: Mutex<usize>,
        first_write: Mutex<Option<usize>>,
    }

    impl Pages for ObservedPages {
        type Page = Leaf;

        fn store(&self, leaf: Arc<Leaf>) -> Result<Arc<Leaf>, StorageError> {
            if leaf.ncols() == 0 {
                self.first_write.lock().unwrap().get_or_insert(*self.source_rows.lock().unwrap());
            }
            Ok(leaf)
        }

        fn load(&self, r: &LeafRef<Leaf>) -> Result<Arc<Leaf>, StorageError> {
            if r.page().ncols() != 0 {
                let mut previous = self.previous.lock().unwrap();
                // Only the tree's handle may still own the previous source
                // page. This catches pins retained by a pending sort.
                assert!(previous.strong_count() <= 1);
                *previous = Arc::downgrade(r.page());
                *self.source_rows.lock().unwrap() += r.page().len();
            }
            Ok(r.page().clone())
        }
    }

    #[test]
    fn index_build_releases_input_and_batches_by_encoded_suffix() {
        for (n, width) in [(20000, 8), (6000, 2048)] {
            let pages = Arc::new(ObservedPages::default());
            let empty = Indexed::<Tree<ObservedPages>>::empty(&pages, vec![ColType::Int], None).unwrap();
            let ops: Vec<_> = (0..n)
                .map(|i: usize| {
                    let mut key = vec![1; width];
                    key[width - 8..].copy_from_slice(&(i as u64).to_be_bytes());
                    KeyOp { key: Key::B(key), row: Some(vec![Value::Int((i % 31) as i64)]) }
                })
                .collect();
            let (base, _) = empty.apply(&ops).unwrap().unwrap();
            let d = KeyDef { cols: vec![KeyCol { ty: ColType::Int, desc: false, nullable: false }], idx: vec![0] };
            let indexed = base.add_index(&pages, 1, d, Global).unwrap();
            assert_eq!(indexed.indexes()[0].tree.row_count(), n);
            assert_eq!(*pages.source_rows.lock().unwrap(), n);
            let first = pages.first_write.lock().unwrap().unwrap();
            let expected = RUN_ROWS.min(RUN_BYTES.div_ceil(width + 8));
            assert!((expected..expected + LEAF_MAX).contains(&first), "{width}: {first}");
            assert!(first < n);
        }
    }
}
