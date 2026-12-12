//! The storage interface: the table contract that every backend refines.
//!
//! A backend value is one immutable *version* of a table. Its meaning is the
//! spec function `entries()` (strictly key-sorted `(key, row)` pairs whose
//! rows fit `schema()`). The exec methods are proven against that meaning:
//!
//! * `get(k)` is `lookup(entries, k)`; `max_key()` is the last key;
//! * `apply(ops)` returns a new version whose entries are
//!   `apply_ops(entries, ops)`;
//! * `scan(lo, hi, alloc)` returns leaf slices (morsels) whose concatenation
//!   is `entries_in_range(entries, lo, hi)`, the rows with keys in the
//!   half-open byte range `[lo, hi)` (`hi` `None`: no upper bound), in a
//!   vector drawn from `alloc` (the caller's memory budget).
//!
//! Versions are persistent: every method takes `&self`, so `apply` leaves
//! the old version's `entries()` unchanged, and `snapshot` returns another
//! handle on the same version (O(1) for every backend).
//!
//! `new` takes the backend's context (`Ctx`), such as the page store that
//! keeps its leaves. `new`, `get`, `max_key`, `apply` and `scan` can fail
//! with a [`StorageError`] on a backend that allocates under a memory budget
//! or reads pages from a file. Their contracts hold when they return `Ok`. A
//! backend proves in its impl which errors it can return (`Tree` never fails
//! in `new` or `max_key`).
//!
//! The scan morsel is [`LeafSlice`], a range of rows of a shared
//! `Arc<Leaf>`. The verified exec kernels consume it directly. A paged
//! backend keeps decoded leaves in its buffer pool; a held `Arc` pins one.
use crate::leaf::*;
use clank_spec::*;
use std::alloc::Allocator;
use vstd::prelude::*;

verus! {

/// Spec view of an optional exec row.
pub open spec fn opt_row_view(o: Option<Vec<Value>>) -> Option<Seq<Val>> {
    match o {
        Some(r) => Some(r.deep_view()),
        None => None,
    }
}

/// Why a storage operation did not complete.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StorageError {
    /// An allocation would exceed the memory budget.
    OutOfMemory,
    /// A page could not be read or written.
    Io,
    /// A page failed validation (checksum or format).
    Corrupt,
}

/// A key that may live in immutable storage or need to be read out.
/// Preserve the physical key kind even for eight-byte byte strings.
pub enum KeyHandle<'a> {
    Borrowed(&'a Key),
    Owned(Key),
}

impl<'a> KeyHandle<'a> {
    pub open spec fn value(&self) -> Key {
        match self {
            Self::Borrowed(k) => **k,
            Self::Owned(k) => *k,
        }
    }

    #[inline]
    pub fn key(&self) -> (k: &Key)
        ensures *k == self.value(),
    {
        match self {
            Self::Borrowed(k) => *k,
            Self::Owned(k) => k,
        }
    }
}

/// One version of a table. See the module documentation.
pub trait Storage: Sized {
    /// What `new` needs besides the schema.
    type Ctx;

    /// The rows, strictly key-sorted (`lemma_wf`).
    spec fn entries(&self) -> Seq<Entry>;

    /// The column types every row fits.
    spec fn schema(&self) -> Seq<ColType>;

    proof fn lemma_wf(&self)
        ensures
            keys_sorted(self.entries()),
            entries_fit(self.entries(), self.schema()),
    ;

    /// An empty table.
    fn new(ctx: &Self::Ctx, schema: Vec<ColType>) -> (r: Result<Self, StorageError>)
        ensures
            r matches Ok(t) ==> {
                &&& t.entries() == Seq::<Entry>::empty()
                &&& t.schema() == schema@
            },
    ;

    /// Another handle on this version, in O(1).
    fn snapshot(&self) -> (t: Self)
        ensures
            t.entries() == self.entries(),
            t.schema() == self.schema(),
    ;

    fn schema_exec(&self) -> (r: &[ColType])
        ensures
            r@ == self.schema(),
    ;

    /// Point lookup.
    fn get(&self, key: &Key) -> (r: Result<Option<Vec<Value>>, StorageError>)
        ensures
            r matches Ok(v) ==> opt_row_view(v) == lookup(self.entries(), key@),
    ;

    /// The largest key, if any.
    fn max_key(&self) -> (r: Result<Option<Key>, StorageError>)
        ensures
            r matches Ok(k) ==> opt_key_view(k) == (if self.entries().len() == 0 {
                None::<Seq<u8>>
            } else {
                Some(self.entries().last().0)
            }),
    ;

    /// Borrow the largest key when resident. Backends without an
    /// immutable endpoint keep their existing lookup and error behavior.
    fn max_key_handle(&self) -> (r: Result<Option<KeyHandle<'_>>, StorageError>)
        ensures
            r matches Ok(Some(k)) ==> self.entries().len() > 0 && k.value()@ == self.entries().last().0,
            r matches Ok(None) ==> self.entries().len() == 0,
    {
        match self.max_key()? {
            Some(k) => Ok(Some(KeyHandle::Owned(k))),
            None => Ok(None),
        }
    }

    /// Apply a sorted batch of upserts and deletes, producing a new version.
    fn apply(&self, ops: &[KeyOp]) -> (r: Result<Self, StorageError>)
        requires
            ops_sorted(ops_view(ops@)),
            ops_fit(ops_view(ops@), self.schema()),
        ensures
            r matches Ok(t) ==> {
                &&& t.entries() == apply_ops(self.entries(), ops_view(ops@))
                &&& t.schema() == self.schema()
            },
    ;

    /// Cut before loading pages. The backend chooses an interior key
    /// after at most pages.max(1) leaf slots, or None for the last window.
    /// The partition is verified. Resource behavior is tested per backend.
    fn split_scan(&self, lo: &Key, hi: &Option<Key>, pages: usize) -> (r: Option<Key>)
        ensures
            r matches Some(k) ==> {
                &&& bytes_lt(lo@, k@)
                &&& below(k@, opt_key_view(*hi))
                &&& entries_in_range(self.entries(), lo@, opt_key_view(*hi))
                    == entries_in_range(self.entries(), lo@, Some(k@))
                    + entries_in_range(self.entries(), k@, opt_key_view(*hi))
            },
    ;

    /// The rows with keys in the half-open range `[lo, hi)` (`hi` `None`:
    /// no upper bound), as morsels.
    fn scan<A: Allocator>(&self, lo: &Key, hi: &Option<Key>, alloc: A) -> (r: Result<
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
    ;
}

/// `apply` behind the certifying check `ops_valid`, which establishes its
/// precondition: `None` exactly when `ops` is not strictly sorted or does
/// not fit the schema. The glue calls this, so it has no precondition to
/// meet.
pub fn apply_checked<S: Storage>(t: &S, ops: &[KeyOp]) -> (r: Option<Result<S, StorageError>>)
    ensures
        r is None <==> !(ops_sorted(ops_view(ops@)) && ops_fit(ops_view(ops@), t.schema())),
        r matches Some(Ok(n)) ==> {
            &&& n.entries() == apply_ops(t.entries(), ops_view(ops@))
            &&& n.schema() == t.schema()
        },
{
    if !ops_valid(ops, t.schema_exec()) {
        return None;
    }
    Some(t.apply(ops))
}

} // verus!
