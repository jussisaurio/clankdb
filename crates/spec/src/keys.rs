//! Global keys and key ranges: the vocabulary of the isolation protocol.
use vstd::prelude::*;

verus! {

/// A key in the global key space: (table, row key).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct GKey {
    pub table: u32,
    pub key: i64,
}

/// Lexicographic order on global keys.
pub open spec fn gkey_lt(a: GKey, b: GKey) -> bool {
    a.table < b.table || (a.table == b.table && a.key < b.key)
}

pub fn gkey_lt_exec(a: GKey, b: GKey) -> (r: bool)
    ensures
        r == gkey_lt(a, b),
{
    a.table < b.table || (a.table == b.table && a.key < b.key)
}

/// Strictly increasing (hence duplicate-free) sequence of global keys.
pub open spec fn gkeys_sorted(s: Seq<GKey>) -> bool {
    forall|i: int, j: int| 0 <= i < j < s.len() ==> gkey_lt(#[trigger] s[i], #[trigger] s[j])
}

/// Inclusive key range within one table. `lo > hi` denotes the empty range.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct KeyRange {
    pub table: u32,
    pub lo: i64,
    pub hi: i64,
}

pub open spec fn range_contains(r: KeyRange, k: GKey) -> bool {
    r.table == k.table && r.lo <= k.key && k.key <= r.hi
}

/// Some range of `reads` contains some key of `writes`.
pub open spec fn ranges_hit(reads: Seq<KeyRange>, writes: Seq<GKey>) -> bool {
    exists|i: int, j: int|
        0 <= i < reads.len() && 0 <= j < writes.len() && range_contains(
            #[trigger] reads[i],
            #[trigger] writes[j],
        )
}

pub fn gkeys_sorted_exec(s: &[GKey]) -> (b: bool)
    ensures
        b == gkeys_sorted(s@),
{
    let mut i: usize = 1;
    if s.len() == 0 {
        return true;
    }
    while i < s.len()
        invariant
            1 <= i <= s.len(),
            forall|a: int, b: int| 0 <= a < b < i ==> gkey_lt(#[trigger] s@[a], #[trigger] s@[b]),
        decreases s.len() - i,
    {
        if !gkey_lt_exec(s[i - 1], s[i]) {
            assert(!gkey_lt(s@[i - 1], s@[i as int]));
            return false;
        }
        assert forall|a: int, b: int| 0 <= a < b < i + 1 implies gkey_lt(
            #[trigger] s@[a],
            #[trigger] s@[b],
        ) by {
            if b == i && a < i - 1 {
                assert(gkey_lt(s@[a], s@[i - 1]));
            }
        }
        i += 1;
    }
    true
}

} // verus!
