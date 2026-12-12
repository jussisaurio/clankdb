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

/// The first and last keys of a leaf: two words in place when both are
/// words (every leaf of an integer-keyed tree), shared otherwise, so that
/// [`LeafRef::share`] copies them without allocating and dropping a word
/// leaf's reference frees nothing.
pub(crate) enum Ends {
    W(u64, u64),
    B(Arc<(Key, Key)>),
}

impl Ends {
    pub(crate) open spec fn first(&self) -> Seq<u8> {
        match self {
            Ends::W(a, _) => Key::W(*a)@,
            Ends::B(p) => p.0@,
        }
    }

    spec fn last(&self) -> Seq<u8> {
        match self {
            Ends::W(_, b) => Key::W(*b)@,
            Ends::B(p) => p.1@,
        }
    }
}

/// A tree's reference to one stored leaf.
// The ghost fields are erased (never read) in plain rustc builds.
#[allow(dead_code)]
pub struct LeafRef<R> {
    page: Arc<R>,
    ends: Ends,
    len: usize,
    bytes: usize,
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
        &&& self.ends.first() == self.ents@[0].0
        &&& self.ends.last() == self.ents@.last().0
        &&& self.ends is W ==> forall|i: int| 0 <= i < self.ents@.len() ==> (#[trigger] self.ents@[i]).0.len() == 8
    }

    /// A reference to `page`, which holds a leaf with rows `ents`.
    pub(crate) fn new(
        page: Arc<R>,
        first: Key,
        last: Key,
        len: usize,
        bytes: usize,
        Ghost(ents): Ghost<Seq<Entry>>,
        Ghost(sch): Ghost<Seq<ColType>>,
    ) -> (r: Self)
        requires
            len == ents.len(),
            len > 0,
            first@ == ents[0].0,
            last@ == ents.last().0,
            first is W ==> forall|i: int| 0 <= i < ents.len() ==> (#[trigger] ents[i]).0.len() == 8,
        ensures
            r.entries() == ents,
            r.stored_payload() == bytes,
            r.schema() == sch,
    {
        let ends = match (&first, &last) {
            (Key::W(a), Key::W(b)) => Ends::W(*a, *b),
            _ => Ends::B(Arc::new((first, last))),
        };
        LeafRef { page, ends, len, bytes, ents: Ghost(ents), sch: Ghost(sch) }
    }

    /// The store's handle.
    pub fn page(&self) -> (r: &Arc<R>)
        ensures
            *r == self.handle(),
    {
        &self.page
    }

    /// Inline endpoints certify the width of every key, including interior keys.
    pub(crate) fn word_keys(&self) -> (yes: bool)
        ensures yes ==> forall|i: int| 0 <= i < self.entries().len() ==> (#[trigger] self.entries()[i]).0.len() == 8,
    {
        proof { use_type_invariant(self); }
        matches!(&self.ends, Ends::W(_, _))
    }

    /// The smallest key.
    pub fn first(&self) -> (k: Key)
        ensures
            self.entries().len() > 0,
            k@ == self.entries()[0].0,
    {
        proof {
            use_type_invariant(self);
        }
        match &self.ends {
            Ends::W(a, _) => Key::W(*a),
            Ends::B(p) => p.0.clone_key(),
        }
    }

    /// The smallest key, borrowed.
    #[inline]
    pub fn first_ref(&self) -> (k: KeyRef<'_>)
        ensures
            self.entries().len() > 0,
            k@ == self.entries()[0].0,
    {
        proof {
            use_type_invariant(self);
        }
        match &self.ends {
            Ends::W(a, _) => KeyRef::W(*a),
            Ends::B(p) => KeyRef::of(&p.0),
        }
    }

    /// The largest key.
    pub fn last(&self) -> (k: Key)
        ensures
            self.entries().len() > 0,
            k@ == self.entries().last().0,
    {
        proof {
            use_type_invariant(self);
        }
        match &self.ends {
            Ends::W(_, b) => Key::W(*b),
            Ends::B(p) => p.1.clone_key(),
        }
    }

    /// Words are inline. Byte keys already live in the immutable endpoints.
    pub(crate) fn last_handle(&self) -> (k: KeyHandle<'_>)
        ensures
            self.entries().len() > 0,
            k.value()@ == self.entries().last().0,
    {
        proof { use_type_invariant(self); }
        match &self.ends {
            Ends::W(_, b) => KeyHandle::Owned(Key::W(*b)),
            Ends::B(p) => KeyHandle::Borrowed(&p.1),
        }
    }

    /// The smallest key is before `k`.
    #[inline]
    pub fn first_less(&self, k: &Key) -> (r: bool)
        ensures
            self.entries().len() > 0,
            r == bytes_lt(self.entries()[0].0, k@),
    {
        proof {
            use_type_invariant(self);
        }
        match &self.ends {
            Ends::W(a, _) => key_less(&Key::W(*a), k),
            Ends::B(p) => key_less(&p.0, k),
        }
    }

    /// The largest key is below `hi` (`None`: no bound).
    #[inline]
    pub fn last_below(&self, hi: Option<&Key>) -> (r: bool)
        ensures
            self.entries().len() > 0,
            r == below(
                self.entries().last().0,
                match hi {
                    Some(h) => Some(h@),
                    None => None,
                },
            ),
    {
        proof {
            use_type_invariant(self);
        }
        match &self.ends {
            Ends::W(_, b) => key_below(&Key::W(*b), hi),
            Ends::B(p) => key_below(&p.1, hi),
        }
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

    /// Payload estimate for balancing without fetching the page.
    pub closed spec fn stored_payload(&self) -> usize { self.bytes }

    pub(crate) fn payload(&self) -> (r: usize)
        ensures r == self.stored_payload(),
    { self.bytes }

    pub(crate) fn shared_ends(&self) -> (r: Ends)
        ensures self.entries().len() > 0, r.first() == self.entries()[0].0,
    {
        proof { use_type_invariant(self); }
        match &self.ends {
            Ends::W(a, b) => Ends::W(*a, *b),
            Ends::B(p) => Ends::B(p.clone()),
        }
    }

    /// Another reference to the same page.
    pub fn share(&self) -> (r: Self)
        ensures
            r == *self,
    {
        proof {
            use_type_invariant(self);
        }
        let ends = match &self.ends {
            Ends::W(a, b) => Ends::W(*a, *b),
            Ends::B(p) => Ends::B(p.clone()),
        };
        LeafRef {
            page: self.page.clone(),
            ends,
            len: self.len,
            bytes: self.bytes,
            ents: self.ents,
            sch: self.sch,
        }
    }
}

} // verus!
