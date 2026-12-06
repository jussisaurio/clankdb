//! Leaf pages: the interface between the tree and the store that keeps its
//! leaves.
//!
//! A tree holds its inner nodes in memory and each leaf as a [`LeafRef`]: a
//! handle that the page store returned for the leaf, plus the leaf's first
//! key, last key and row count, and ghost copies of its rows and schema. The
//! tree reaches leaf contents only through [`Pages::load`].
//!
//! [`Pages`] is implemented by a driver outside verified code (the engine's
//! page cache). Its `load` contract is trusted: `load` returns the leaf that
//! `store` returned the handle for. Pages are immutable, so that is the only
//! promise a page store makes.
use crate::leaf::*;
use crate::storage::*;
use clank_spec::*;
use std::sync::Arc;
use vstd::prelude::*;

verus! {

/// Where a tree keeps its leaves.
pub trait Pages {
    /// What the store hands out for one stored leaf. A tree holds it in an
    /// `Arc` and drops it when no version of the tree uses the leaf.
    type Page;

    /// Keep `leaf` and return a handle on it.
    fn store(&self, leaf: Arc<Leaf>) -> Result<Arc<Self::Page>, StorageError>;

    /// The leaf that `store` returned `r.page()` for.
    fn load(&self, r: &LeafRef<Self::Page>) -> (l: Result<Arc<Leaf>, StorageError>)
        ensures
            l matches Ok(l) ==> l.entries() == r.entries() && l.schema() == r.schema(),
    ;
}

/// A tree's reference to one stored leaf.
// The ghost fields are erased (never read) in plain rustc builds.
#[allow(dead_code)]
pub struct LeafRef<R> {
    page: Arc<R>,
    first: i64,
    last: i64,
    len: usize,
    ents: Ghost<Seq<Entry>>,
    sch: Ghost<Seq<ColType>>,
}

impl<R> LeafRef<R> {
    /// The rows of the leaf.
    pub closed spec fn entries(&self) -> Seq<Entry> {
        self.ents@
    }

    /// The column types of the leaf.
    pub closed spec fn schema(&self) -> Seq<ColType> {
        self.sch@
    }

    /// The store's handle on the page.
    pub closed spec fn handle(&self) -> Arc<R> {
        self.page
    }

    #[verifier::type_invariant]
    spec fn inv(&self) -> bool {
        &&& self.len == self.ents@.len()
        &&& self.len > 0
        &&& self.first == self.ents@[0].0
        &&& self.last == self.ents@.last().0
    }

    /// A reference to `page`, which holds a leaf with rows `ents`.
    pub(crate) fn new(
        page: Arc<R>,
        first: i64,
        last: i64,
        len: usize,
        Ghost(ents): Ghost<Seq<Entry>>,
        Ghost(sch): Ghost<Seq<ColType>>,
    ) -> (r: Self)
        requires
            len == ents.len(),
            len > 0,
            first == ents[0].0,
            last == ents.last().0,
        ensures
            r.entries() == ents,
            r.schema() == sch,
    {
        LeafRef { page, first, last, len, ents: Ghost(ents), sch: Ghost(sch) }
    }

    /// The store's handle.
    pub fn page(&self) -> (r: &Arc<R>)
        ensures
            *r == self.handle(),
    {
        &self.page
    }

    /// The smallest key.
    pub fn first(&self) -> (k: i64)
        ensures
            self.entries().len() > 0,
            k == self.entries()[0].0,
    {
        proof {
            use_type_invariant(self);
        }
        self.first
    }

    /// The largest key.
    pub fn last(&self) -> (k: i64)
        ensures
            self.entries().len() > 0,
            k == self.entries().last().0,
    {
        proof {
            use_type_invariant(self);
        }
        self.last
    }

    /// The number of rows.
    pub fn len(&self) -> (n: usize)
        ensures
            n == self.entries().len(),
            n > 0,
    {
        proof {
            use_type_invariant(self);
        }
        self.len
    }

    /// Another reference to the same page.
    pub fn share(&self) -> (r: Self)
        ensures
            r == *self,
    {
        proof {
            use_type_invariant(self);
        }
        LeafRef {
            page: self.page.clone(),
            first: self.first,
            last: self.last,
            len: self.len,
            ents: self.ents,
            sch: self.sch,
        }
    }
}

} // verus!
