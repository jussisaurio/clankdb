//! A table version that knows its key.
//!
//! [`Keyed`] wraps a [`Storage`] version with the table's key definition
//! (if any): which columns make a row's key and how they encode. Its type
//! invariant is `pk_consistent`: every row's key is the key of the row's
//! values. The key-range restriction of a scan (`clank_exec::scan_where`)
//! relies on it.
//!
//! Only verified code makes a `Keyed`, and every way to make one keeps the
//! invariant: an empty table has no rows, `snapshot` shares the rows, and
//! `apply_checked` applies a batch only if every upsert row's key is the
//! op's key (`ops_pk_ok`, one compare per written row for a word key), so
//! the new rows keep it (`lemma_apply_pk`). Reads cost nothing extra.
use crate::leaf::*;
use crate::pages::*;
use crate::storage::*;
use crate::tree::*;
use clank_spec::*;
use std::alloc::Allocator;
use std::sync::Arc;
use vstd::prelude::*;

verus! {

/// One version of a table and its key. See the module documentation.
pub struct Keyed<S: Storage> {
    tree: S,
    /// How a row's key is made, if the table has a key. Shared by the
    /// table's versions.
    key: Option<Arc<KeyDef>>,
}

impl<P: Pages> Keyed<Tree<P>> {
    /// Install only a fully validated, ordered run of leaves.
    pub fn from_pages(loader: TreeLoader<P>) -> (r: Self)
        ensures
            r.entries() == loader.entries(),
            r.schema() == loader.schema(),
            r.key_view() == loader.key_view(),
            r.inv(),
    {
        let (tree, key) = loader.finish();
        Keyed { tree, key }
    }

    /// Optional resident lower endpoint for pricing signed integer
    /// spans. Byte keys need no conversion or allocation.
    pub fn first_word(&self) -> (r: Option<i64>)
        ensures r matches Some(x) ==> self.entries().len() > 0 && self.entries()[0].0 == enc_int(x),
    {
        self.tree.first_word()
    }

    pub closed spec fn leaf_pages(&self) -> usize { self.tree.leaf_pages() }

    pub fn page_count(&self) -> (r: usize)
        ensures r == self.leaf_pages(),
    { self.tree.page_count() }

    /// Physical cost estimate only. No leaf payloads are read.
    pub fn range_cost(&self, lo: &Key, hi: Option<&Key>) -> (r: (usize, usize))
        ensures capped_rows(entries_in_range(self.entries(), lo@, hi_view(hi)).len()) <= r.0,
    {
        proof { use_type_invariant(self); }
        self.tree.range_cost(lo, hi)
    }

    /// Snapshot cardinality without page reads, saturated at `usize::MAX`.
    pub fn row_count(&self) -> (rows: usize)
        ensures
            rows == capped_rows(self.entries().len()),
    {
        self.tree.row_count()
    }

    /// Keep the key invariant private while streaming immutable leaf handles.
    pub fn fold_pages<A, E, F: Fn(A, &LeafRef<P::Page>) -> Result<A, E>>(
        &self, start: A, f: &F,
    ) -> (r: Result<A, E>)
        requires
            forall|a: A, l: &LeafRef<P::Page>| l.schema() == self.schema() ==> #[trigger] f.requires((a, l)),
        ensures
            page_fold(*f, start, r, self.schema(), self.entries()),
    {
        self.tree.fold_pages(start, f)
    }
}

impl<S: Storage> Keyed<S> {
    /// The rows (strictly key-sorted, `lemma_wf`).
    pub closed spec fn entries(&self) -> Seq<Entry> {
        self.tree.entries()
    }

    /// The column types every row fits.
    pub closed spec fn schema(&self) -> Seq<ColType> {
        self.tree.schema()
    }

    /// The key definition.
    pub closed spec fn key_view(&self) -> Option<KeyDefV> {
        match self.key {
            Some(d) => Some(d@),
            None => None,
        }
    }

    /// With a key definition, every row's key is the key of its values.
    pub closed spec fn inv(&self) -> bool {
        self.key_view() matches Some(d) ==> pk_consistent(self.tree.entries(), d)
    }

    #[verifier::type_invariant]
    spec fn type_inv(&self) -> bool {
        self.inv()
    }

    pub proof fn lemma_wf(&self)
        ensures
            keys_sorted(self.entries()),
            entries_fit(self.entries(), self.schema()),
    {
        self.tree.lemma_wf();
    }

    /// An empty table keyed by `key`.
    pub fn new(ctx: &S::Ctx, schema: Vec<ColType>, key: Option<KeyDef>) -> (r: Result<
        Keyed<S>,
        StorageError,
    >)
        ensures
            r matches Ok(t) ==> t.inv(),
            r matches Ok(t) ==> {
                &&& t.entries() == Seq::<Entry>::empty()
                &&& t.schema() == schema@
                &&& t.key_view() == (match key {
                    Some(d) => Some(d@),
                    None => None::<KeyDefV>,
                })
            },
    {
        let tree = S::new(ctx, schema)?;
        let key = match key {
            Some(d) => Some(Arc::new(d)),
            None => None,
        };
        Ok(Keyed { tree, key })
    }

    /// Another handle on this version, in O(1).
    pub fn snapshot(&self) -> (t: Keyed<S>)
        ensures
            t.entries() == self.entries(),
            t.schema() == self.schema(),
            t.key_view() == self.key_view(),
            t.inv(),
    {
        proof {
            use_type_invariant(self);
        }
        let key = match &self.key {
            Some(d) => Some(Arc::clone(d)),
            None => None,
        };
        Keyed { tree: self.tree.snapshot(), key }
    }

    /// The key definition; with one, every row's key is the key of its
    /// values.
    pub fn key_def(&self) -> (r: Option<&KeyDef>)
        ensures
            match r {
                Some(d) => self.key_view() == Some(d@),
                None => self.key_view() is None,
            },
            r matches Some(d) ==> pk_consistent(self.entries(), d@),
    {
        proof {
            use_type_invariant(self);
        }
        match &self.key {
            Some(d) => Some(&**d),
            None => None,
        }
    }

    pub fn schema_exec(&self) -> (r: &[ColType])
        ensures
            r@ == self.schema(),
    {
        self.tree.schema_exec()
    }

    /// Point lookup.
    pub fn get(&self, key: &Key) -> (r: Result<Option<Vec<Value>>, StorageError>)
        ensures
            r matches Ok(v) ==> opt_row_view(v) == lookup(self.entries(), key@),
    {
        self.tree.get(key)
    }

    /// The largest key, if any.
    pub fn max_key(&self) -> (r: Result<Option<Key>, StorageError>)
        ensures
            r matches Ok(k) ==> opt_key_view(k) == (if self.entries().len() == 0 {
                None::<Seq<u8>>
            } else {
                Some(self.entries().last().0)
            }),
    {
        self.tree.max_key()
    }

    pub fn max_key_handle(&self) -> (r: Result<Option<KeyHandle<'_>>, StorageError>)
        ensures
            r matches Ok(Some(k)) ==> self.entries().len() > 0 && k.value()@ == self.entries().last().0,
            r matches Ok(None) ==> self.entries().len() == 0,
    {
        self.tree.max_key_handle()
    }

    /// The rows with keys in the half-open range `[lo, hi)` (`hi` `None`:
    /// no upper bound), as morsels.
    pub fn scan<A: Allocator>(&self, lo: &Key, hi: &Option<Key>, alloc: A) -> (r: Result<
        Vec<LeafSlice, A>,
        StorageError,
    >)
        ensures
            r matches Ok(s) ==> {
                &&& forall|i: int| 0 <= i < s@.len() ==> (#[trigger] s@[i]).wf()
                &&& forall|i: int|
                    0 <= i < s@.len() ==> (#[trigger] s@[i]).leaf.schema() == self.schema()
                &&& slices_entries(s@) == entries_in_range(self.entries(), lo@, opt_key_view(*hi))
            },
    {
        self.tree.scan(lo, hi, alloc)
    }

    /// Read one window, retaining the exact suffix as a key range.
    /// A backend returning too many slices violates the scan protocol.
    #[inline]
    pub fn scan_window<A: Allocator>(&self, lo: &Key, hi: &Option<Key>, pages: usize, alloc: A)
        -> (r: Result<(Vec<LeafSlice, A>, Option<Key>), StorageError>)
        ensures
            r matches Ok((s, next)) ==> {
                &&& s@.len() <= if pages == 0 { 1int } else { pages as int }
                &&& forall|i: int| 0 <= i < s@.len() ==> (#[trigger] s@[i]).wf()
                &&& forall|i: int| 0 <= i < s@.len() ==> (#[trigger] s@[i]).leaf.schema() == self.schema()
                &&& match next {
                    Some(k) => {
                        &&& bytes_lt(lo@, k@)
                        &&& below(k@, opt_key_view(*hi))
                        &&& entries_in_range(self.entries(), lo@, opt_key_view(*hi))
                            == slices_entries(s@) + entries_in_range(self.entries(), k@, opt_key_view(*hi))
                    },
                    None => slices_entries(s@) == entries_in_range(self.entries(), lo@, opt_key_view(*hi)),
                }
            },
    {
        let cap = if pages == 0 { 1 } else { pages };
        let next = self.tree.split_scan(lo, hi, cap);
        let end = if next.is_some() { &next } else { hi };
        let slices = self.tree.scan(lo, end, alloc)?;
        if slices.len() > cap {
            return Err(StorageError::Corrupt);
        }
        Ok((slices, next))
    }

    /// Check the exact input contract of apply_checked without constructing
    /// any pages. A terminal statement can leave application to the commit lane.
    pub fn accepts_batch(&self, ops: &[KeyOp]) -> (ok: bool)
        ensures
            ok == (ops_sorted(ops_view(ops@)) && ops_fit(ops_view(ops@), self.schema())
                && (self.key_view() matches Some(d) ==> ops_pk_consistent(ops_view(ops@), d))),
    {
        if let Some(d) = self.key_def() {
            if !ops_pk_ok(ops, d) {
                return false;
            }
        }
        ops_valid(ops, self.schema_exec())
    }

    /// Apply a batch behind the certifying checks: `None` exactly when
    /// `ops` is not strictly sorted, does not fit the schema (`ops_valid`),
    /// or has an upsert row whose key is not the op's key (`ops_pk_ok`).
    pub fn apply_checked(&self, ops: &[KeyOp]) -> (r: Option<Result<Keyed<S>, StorageError>>)
        ensures
            r is None <==> !(ops_sorted(ops_view(ops@)) && ops_fit(ops_view(ops@), self.schema())
                && (self.key_view() matches Some(d) ==> ops_pk_consistent(ops_view(ops@), d))),
            r matches Some(Ok(n)) ==> n.inv(),
            r matches Some(Ok(n)) ==> {
                &&& n.entries() == apply_ops(self.entries(), ops_view(ops@))
                &&& n.schema() == self.schema()
                &&& n.key_view() == self.key_view()
            },
    {
        proof {
            use_type_invariant(self);
        }
        if let Some(d) = &self.key {
            if !ops_pk_ok(ops, d) {
                return None;
            }
        }
        match apply_checked(&self.tree, ops) {
            None => None,
            Some(Err(e)) => Some(Err(e)),
            Some(Ok(tree)) => {
                let key = match &self.key {
                    Some(d) => Some(Arc::clone(d)),
                    None => None,
                };
                proof {
                    if let Some(d) = self.key_view() {
                        lemma_apply_pk(self.tree.entries(), ops_view(ops@), d);
                    }
                }
                Some(Ok(Keyed { tree, key }))
            },
        }
    }
}

} // verus!
