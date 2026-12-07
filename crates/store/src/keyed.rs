//! A table version that knows its primary-key column.
//!
//! [`Keyed`] wraps a [`Storage`] version with the table's primary-key
//! column (if any). Its type invariant is `pk_consistent`: the key column
//! of every row holds the row's key. The key-range restriction of a scan
//! (`clank_exec::scan_where`) relies on it.
//!
//! Only verified code makes a `Keyed`, and every way to make one keeps the
//! invariant: an empty table has no rows, `snapshot` shares the rows, and
//! `apply_checked` applies a batch only if every upsert row's key column
//! holds the op's key (`ops_pk_ok`, one compare per written row), so the
//! new rows keep it (`lemma_apply_pk`). Reads cost nothing extra.
use crate::leaf::*;
use crate::storage::*;
use clank_spec::*;
use std::alloc::Allocator;
use vstd::prelude::*;

verus! {

/// One version of a table and its primary-key column. See the module
/// documentation.
pub struct Keyed<S: Storage> {
    tree: S,
    /// The primary-key column, if the table has one.
    pk: Option<usize>,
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

    /// The primary-key column.
    pub closed spec fn pk_view(&self) -> Option<usize> {
        self.pk
    }

    /// With a primary key, its column holds every row's key.
    pub closed spec fn inv(&self) -> bool {
        self.pk matches Some(k) ==> pk_consistent(self.tree.entries(), k as nat)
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

    /// An empty table with primary-key column `pk`.
    pub fn new(ctx: &S::Ctx, schema: Vec<ColType>, pk: Option<u32>) -> (r: Result<Keyed<S>, StorageError>)
        ensures
            r matches Ok(t) ==> t.inv(),
            r matches Ok(t) ==> {
                &&& t.entries() == Seq::<Entry>::empty()
                &&& t.schema() == schema@
                &&& t.pk_view() == (match pk {
                    Some(k) => Some(k as usize),
                    None => None::<usize>,
                })
            },
    {
        let tree = S::new(ctx, schema)?;
        let pk = match pk {
            Some(k) => Some(k as usize),
            None => None,
        };
        Ok(Keyed { tree, pk })
    }

    /// Another handle on this version, in O(1).
    pub fn snapshot(&self) -> (t: Keyed<S>)
        ensures
            t.entries() == self.entries(),
            t.schema() == self.schema(),
            t.pk_view() == self.pk_view(),
            t.inv(),
    {
        proof {
            use_type_invariant(self);
        }
        Keyed { tree: self.tree.snapshot(), pk: self.pk }
    }

    /// The primary-key column; with one, it holds every row's key.
    pub fn pk(&self) -> (r: Option<usize>)
        ensures
            r == self.pk_view(),
            r matches Some(k) ==> pk_consistent(self.entries(), k as nat),
    {
        proof {
            use_type_invariant(self);
        }
        self.pk
    }

    pub fn schema_exec(&self) -> (r: &[ColType])
        ensures
            r@ == self.schema(),
    {
        self.tree.schema_exec()
    }

    /// Point lookup.
    pub fn get(&self, key: i64) -> (r: Result<Option<Vec<Value>>, StorageError>)
        ensures
            r matches Ok(v) ==> opt_row_view(v) == lookup(self.entries(), key),
    {
        self.tree.get(key)
    }

    /// The largest key, if any.
    pub fn max_key(&self) -> (r: Result<Option<i64>, StorageError>)
        ensures
            r matches Ok(k) ==> k == (if self.entries().len() == 0 {
                None::<i64>
            } else {
                Some(self.entries().last().0)
            }),
    {
        self.tree.max_key()
    }

    /// The rows with keys in the inclusive range `[lo, hi]`, as morsels.
    pub fn scan<A: Allocator>(&self, lo: i64, hi: i64, alloc: A) -> (r: Result<Vec<LeafSlice, A>, StorageError>)
        ensures
            r matches Ok(s) ==> {
                &&& forall|i: int| 0 <= i < s@.len() ==> (#[trigger] s@[i]).wf()
                &&& forall|i: int| 0 <= i < s@.len() ==> (#[trigger] s@[i]).leaf.schema() == self.schema()
                &&& slices_entries(s@) == entries_in_range(self.entries(), lo, hi)
            },
    {
        self.tree.scan(lo, hi, alloc)
    }

    /// Apply a batch behind the certifying checks: `None` exactly when
    /// `ops` is not strictly sorted, does not fit the schema (`ops_valid`),
    /// or has an upsert row whose key column does not hold its key
    /// (`ops_pk_ok`).
    pub fn apply_checked(&self, ops: &[KeyOp]) -> (r: Option<Result<Keyed<S>, StorageError>>)
        ensures
            r is None <==> !(ops_sorted(ops_view(ops@)) && ops_fit(ops_view(ops@), self.schema())
                && (self.pk_view() matches Some(k) ==> ops_pk_consistent(ops_view(ops@), k as nat))),
            r matches Some(Ok(n)) ==> n.inv(),
            r matches Some(Ok(n)) ==> {
                &&& n.entries() == apply_ops(self.entries(), ops_view(ops@))
                &&& n.schema() == self.schema()
                &&& n.pk_view() == self.pk_view()
            },
    {
        proof {
            use_type_invariant(self);
        }
        if let Some(k) = self.pk {
            if !ops_pk_ok(ops, k) {
                return None;
            }
        }
        match apply_checked(&self.tree, ops) {
            None => None,
            Some(Err(e)) => Some(Err(e)),
            Some(Ok(tree)) => {
                proof {
                    if let Some(k) = self.pk {
                        lemma_apply_pk(self.tree.entries(), ops_view(ops@), k as nat);
                    }
                }
                Some(Ok(Keyed { tree, pk: self.pk }))
            },
        }
    }
}

} // verus!
