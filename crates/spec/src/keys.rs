//! Global keys and key ranges: the vocabulary of the isolation protocol.
//!
//! A global key is a tree and a key in it; a key range is a half-open byte
//! range `[lo, hi)` of one tree. A tree is a table or an index, so a read
//! set can hold a range of any tree.
use crate::key::*;
#[cfg(verus_keep_ghost)]
use crate::keyenc::*;
use vstd::prelude::*;

verus! {

broadcast use group_bytes_lt;

/// A key in the global key space: (tree, key).
#[derive(Debug, PartialEq, Eq, Hash)]
pub struct GKey {
    pub table: u32,
    pub key: Key,
}

pub struct GKeyV {
    pub table: u32,
    pub key: Seq<u8>,
}

impl View for GKey {
    type V = GKeyV;

    open spec fn view(&self) -> GKeyV {
        GKeyV { table: self.table, key: self.key@ }
    }
}

impl DeepView for GKey {
    type V = GKeyV;

    open spec fn deep_view(&self) -> GKeyV {
        self@
    }
}

impl GKey {
    pub fn clone_gkey(&self) -> (r: GKey)
        ensures
            r@ == self@,
    {
        GKey { table: self.table, key: self.key.clone_key() }
    }
}

impl Clone for GKey {
    fn clone(&self) -> Self {
        self.clone_gkey()
    }
}

pub open spec fn gkeys_view(s: Seq<GKey>) -> Seq<GKeyV> {
    s.map_values(|g: GKey| g@)
}

/// Lexicographic order on global keys.
pub open spec fn gkey_lt(a: GKeyV, b: GKeyV) -> bool {
    a.table < b.table || (a.table == b.table && bytes_lt(a.key, b.key))
}

pub fn gkey_lt_exec(a: &GKey, b: &GKey) -> (r: bool)
    ensures
        r == gkey_lt(a@, b@),
{
    a.table < b.table || (a.table == b.table && key_less(&a.key, &b.key))
}

/// Strictly increasing (hence duplicate-free) sequence of global keys.
pub open spec fn gkeys_sorted(s: Seq<GKeyV>) -> bool {
    forall|i: int, j: int| 0 <= i < j < s.len() ==> gkey_lt(#[trigger] s[i], #[trigger] s[j])
}

/// A half-open key range `[lo, hi)` of one tree (`hi` `None`: no upper
/// bound). `lo >= hi` denotes the empty range.
#[derive(Debug, PartialEq, Eq, Hash)]
pub struct KeyRange {
    pub table: u32,
    pub lo: Key,
    pub hi: Option<Key>,
}

pub struct KeyRangeV {
    pub table: u32,
    pub lo: Seq<u8>,
    pub hi: Option<Seq<u8>>,
}

impl View for KeyRange {
    type V = KeyRangeV;

    open spec fn view(&self) -> KeyRangeV {
        KeyRangeV { table: self.table, lo: self.lo@, hi: opt_key_view(self.hi) }
    }
}

impl DeepView for KeyRange {
    type V = KeyRangeV;

    open spec fn deep_view(&self) -> KeyRangeV {
        self@
    }
}

impl KeyRange {
    pub fn clone_range(&self) -> (r: KeyRange)
        ensures
            r@ == self@,
    {
        let hi = match &self.hi {
            Some(h) => Some(h.clone_key()),
            None => None,
        };
        KeyRange { table: self.table, lo: self.lo.clone_key(), hi }
    }

    /// A range that holds the key `k` of tree `table` (and, in a tree of
    /// words, no other key).
    pub fn point(table: u32, k: &Key) -> (r: KeyRange)
        ensures
            r@.table == table,
            r@.lo == k@,
            key_in(k@, r@.lo, r@.hi),
    {
        KeyRange { table, lo: k.clone_key(), hi: k.point_hi() }
    }
}

impl Clone for KeyRange {
    fn clone(&self) -> Self {
        self.clone_range()
    }
}

pub open spec fn ranges_view(s: Seq<KeyRange>) -> Seq<KeyRangeV> {
    s.map_values(|r: KeyRange| r@)
}

pub open spec fn range_contains(r: KeyRangeV, k: GKeyV) -> bool {
    r.table == k.table && key_in(k.key, r.lo, r.hi)
}

/// Some range of `reads` contains some key of `writes`.
pub open spec fn ranges_hit(reads: Seq<KeyRangeV>, writes: Seq<GKeyV>) -> bool {
    exists|i: int, j: int|
        0 <= i < reads.len() && 0 <= j < writes.len() && range_contains(
            #[trigger] reads[i],
            #[trigger] writes[j],
        )
}

/// `range_contains` at run time.
pub fn range_contains_exec(r: &KeyRange, k: &GKey) -> (b: bool)
    ensures
        b == range_contains(r@, k@),
{
    r.table == k.table && !key_less(&k.key, &r.lo) && key_below(
        &k.key,
        match &r.hi {
            Some(h) => Some(h),
            None => None,
        },
    )
}

pub fn gkeys_sorted_exec(s: &[GKey]) -> (b: bool)
    ensures
        b == gkeys_sorted(gkeys_view(s@)),
{
    let mut i: usize = 1;
    if s.len() == 0 {
        return true;
    }
    while i < s.len()
        invariant
            1 <= i <= s.len(),
            forall|a: int, b: int|
                0 <= a < b < i ==> gkey_lt(
                    #[trigger] gkeys_view(s@)[a],
                    #[trigger] gkeys_view(s@)[b],
                ),
        decreases s.len() - i,
    {
        assert(gkeys_view(s@)[i - 1] == s@[i - 1]@);
        assert(gkeys_view(s@)[i as int] == s@[i as int]@);
        if !gkey_lt_exec(&s[i - 1], &s[i]) {
            return false;
        }
        assert forall|a: int, b: int| 0 <= a < b < i + 1 implies gkey_lt(
            #[trigger] gkeys_view(s@)[a],
            #[trigger] gkeys_view(s@)[b],
        ) by {
            if b == i && a < i - 1 {
                assert(gkey_lt(gkeys_view(s@)[a], gkeys_view(s@)[i - 1]));
            }
        }
        i += 1;
    }
    true
}

} // verus!
