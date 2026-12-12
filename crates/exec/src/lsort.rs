//! The sort of ORDER BY (DESIGN.md, Q2).
//!
//! `sort_rows` sorts rows by ORDER BY keys with a merge sort that compares
//! with `sort_order`. It is proven to give a permutation of its rows,
//! sorted in `sort_lt`, and `lemma_sorted_spec` carries that to the spec's
//! `sorted` for the keys as the spec states them (`sp_keys`). The merge
//! moves rows into a scratch vector of empty rows and back: no row is
//! copied, and the scratch vector is the one allocation.
//!
//! `par_sort_rows` sorts in morsels on all cores. `par_map` hands each
//! morsel the shared rows, so it sorts the morsel's row indices
//! (`sort_index`: `imsort` and `imerge`, the index forms of `msort` and
//! `merge`); `itree` merges the index runs, and each row then moves once to
//! its place. Both sorts are stable.
use crate::expr::*;
#[cfg(verus_keep_ghost)]
use crate::join::lemma_vv_deep;
use crate::order::*;
use crate::par::*;
use crate::scalar::*;
// The spec has a `key_lt` too (`clank_spec::keyenc`, the order of key
// tuples); here it is the sort key's.
#[cfg(verus_keep_ghost)]
use crate::order::{key_lt, lemma_key_lt_irrefl};
#[cfg(verus_keep_ghost)]
use clank_spec::bag::*;
#[cfg(verus_keep_ghost)]
use clank_spec::plan as sp;
use clank_spec::*;
use core::cmp::Ordering;
use vstd::prelude::*;

verus! {

/// Every key's column is in the row.
pub open spec fn fits(keys: Seq<SortKey>, r: Seq<Val>) -> bool {
    forall|i: int| 0 <= i < keys.len() ==> #[trigger] keys[i].col < r.len()
}

/// `s[lo..hi)` is sorted by `keys`: no row comes before an earlier one.
pub open spec fn sorted_in(keys: Seq<SortKey>, s: Seq<Seq<Val>>, lo: int, hi: int) -> bool {
    forall|p: int, q: int| lo <= p < q < hi ==> !sort_lt(keys, #[trigger] s[q], #[trigger] s[p])
}

/// An ORDER BY key as the spec states it.
pub open spec fn spk(k: SortKey) -> sp::SortKey {
    sp::SortKey { col: k.col as nat, desc: k.desc, nulls_first: k.nulls_first }
}

pub open spec fn sp_keys(keys: Seq<SortKey>) -> Seq<sp::SortKey> {
    keys.map_values(|k: SortKey| spk(k))
}

// ---------------------------------------------------------------- the order

/// Not coming before is transitive: `sort_lt` is a strict weak order.
proof fn lemma_nlt_trans(keys: Seq<SortKey>, x: Seq<Val>, y: Seq<Val>, z: Seq<Val>)
    requires
        !sort_lt(keys, x, y),
        !sort_lt(keys, y, z),
    ensures
        !sort_lt(keys, x, z),
{
    if sort_lt(keys, x, z) {
        lemma_sort_lt_total(keys, x, y);
        if sort_lt(keys, y, x) {
            lemma_sort_lt_trans(keys, y, x, z);
        } else {
            lemma_sort_eq_congr(keys, z, x, y);
        }
    }
}

proof fn lemma_lt_asym(keys: Seq<SortKey>, x: Seq<Val>, y: Seq<Val>)
    requires
        sort_lt(keys, x, y),
    ensures
        !sort_lt(keys, y, x),
{
    if sort_lt(keys, y, x) {
        lemma_sort_lt_trans(keys, x, y, x);
        lemma_sort_lt_irrefl(keys, x);
    }
}

proof fn lemma_bytes_cmp_lt(a: Seq<u8>, b: Seq<u8>)
    ensures
        (bytes_cmp(a, b) < 0) == clank_spec::keyenc::bytes_lt(a, b),
    decreases a.len(),
{
    if a.len() > 0 && b.len() > 0 && a[0] == b[0] {
        lemma_bytes_cmp_lt(a.drop_first(), b.drop_first());
    }
}

/// The value order of `order` is the spec's ascending order.
pub(crate) proof fn lemma_val_lt_asc(a: Val, b: Val)
    ensures
        val_lt(a, b) == clank_spec::keyenc::val_asc_lt(a, b),
{
    if let (Val::Text(x), Val::Text(y)) = (a, b) {
        lemma_bytes_cmp_lt(x, y);
    }
}

/// The order of one ORDER BY key is the spec's.
proof fn lemma_key_lt_spec(k: SortKey, a: Val, b: Val)
    ensures
        key_lt(k, a, b) == sp::sort_lt1(spk(k), a, b),
{
    lemma_val_lt_asc(a, b);
    lemma_val_lt_asc(b, a);
}

/// On rows that hold every key's column, `sort_lt` is the spec's.
pub proof fn lemma_sort_lt_spec(keys: Seq<SortKey>, a: Seq<Val>, b: Seq<Val>)
    requires
        fits(keys, a),
        fits(keys, b),
    ensures
        sort_lt(keys, a, b) == sp::sort_lt(sp_keys(keys), a, b),
    decreases keys.len(),
{
    if keys.len() > 0 {
        let k = keys[0];
        let rest = keys.drop_first();
        assert(sp_keys(keys).drop_first() =~= sp_keys(rest));
        assert(sp_keys(keys)[0] == spk(k));
        assert(fits(rest, a) && fits(rest, b)) by {
            assert forall|i: int| 0 <= i < rest.len() implies #[trigger] rest[i].col < a.len()
                && rest[i].col < b.len() by {
                assert(rest[i] == keys[i + 1]);
            }
        }
        lemma_sort_lt_spec(rest, a, b);
        assert(k.col < a.len() && k.col < b.len());
        let (x, y) = (a[k.col as int], b[k.col as int]);
        assert(sp::col_of(a, k.col as nat) == x);
        assert(sp::col_of(b, k.col as nat) == y);
        lemma_key_lt_spec(k, x, y);
        lemma_key_lt_spec(k, y, x);
        lemma_key_lt_total(k, x, y);
        lemma_key_lt_irrefl(k, x);
    }
}

/// Rows sorted in `sort_lt` are sorted as the spec says.
pub proof fn lemma_sorted_spec(keys: Seq<SortKey>, s: Seq<Seq<Val>>)
    requires
        sorted_in(keys, s, 0, s.len() as int),
        forall|p: int| 0 <= p < s.len() ==> fits(keys, #[trigger] s[p]),
    ensures
        sp::sorted(sp_keys(keys), s),
{
    assert forall|i: int, j: int| 0 <= i < j < s.len() implies !sp::sort_lt(
        sp_keys(keys),
        #[trigger] s[j],
        #[trigger] s[i],
    ) by {
        lemma_sort_lt_spec(keys, s[j], s[i]);
    }
}

// ---------------------------------------------------------------- the sort

/// Merge the sorted runs `a[lo..mid)` and `a[mid..hi)` into `a[lo..hi)`,
/// through `buf[lo..hi)`, whose rows are empty before and after.
fn merge(
    keys: &[SortKey],
    a: &mut Vec<Vec<Value>>,
    buf: &mut Vec<Vec<Value>>,
    lo: usize,
    mid: usize,
    hi: usize,
)
    requires
        lo <= mid <= hi <= old(a)@.len(),
        old(buf)@.len() == old(a)@.len(),
        forall|p: int| lo <= p < hi ==> fits(keys@, #[trigger] old(a).deep_view()[p]),
        forall|p: int| lo <= p < hi ==> #[trigger] old(buf).deep_view()[p] == Seq::<Val>::empty(),
        sorted_in(keys@, old(a).deep_view(), lo as int, mid as int),
        sorted_in(keys@, old(a).deep_view(), mid as int, hi as int),
    ensures
        final(a)@.len() == old(a)@.len(),
        final(buf)@.len() == old(buf)@.len(),
        final(buf).deep_view() == old(buf).deep_view(),
        forall|p: int|
            0 <= p < old(a)@.len() && !(lo <= p < hi) ==> #[trigger] final(a).deep_view()[p]
                == old(a).deep_view()[p],
        forall|p: int| lo <= p < hi ==> fits(keys@, #[trigger] final(a).deep_view()[p]),
        final(a).deep_view().subrange(lo as int, hi as int).to_multiset() == old(
            a,
        ).deep_view().subrange(lo as int, hi as int).to_multiset(),
        sorted_in(keys@, final(a).deep_view(), lo as int, hi as int),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;

    let ghost s = a.deep_view();
    let ghost t = buf.deep_view();
    let ghost ks = keys@;
    let ghost mut m: Seq<Seq<Val>> = Seq::empty();
    let mut i = lo;
    let mut j = mid;
    let mut k = lo;
    proof {
        assert(s.subrange(lo as int, lo as int) =~= Seq::<Seq<Val>>::empty());
        assert(s.subrange(mid as int, mid as int) =~= Seq::<Seq<Val>>::empty());
    }
    while k < hi
        invariant
            a@.len() == s.len(),
            buf@.len() == t.len() == s.len(),
            ks == keys@,
            lo <= i <= mid <= j <= hi <= s.len(),
            k == i + j - mid,
            m.len() == k - lo,
            forall|p: int|
                0 <= p < s.len() && !(lo <= p < i) && !(mid <= p < j) ==> #[trigger] a.deep_view()[p]
                    == s[p],
            forall|p: int|
                (lo <= p < i || mid <= p < j) ==> #[trigger] a.deep_view()[p] == Seq::<Val>::empty(),
            forall|p: int| 0 <= p < t.len() && !(lo <= p < k) ==> #[trigger] buf.deep_view()[p] == t[p],
            forall|p: int| lo <= p < k ==> #[trigger] buf.deep_view()[p] == m[p - lo],
            m.to_multiset() == s.subrange(lo as int, i as int).to_multiset().add(
                s.subrange(mid as int, j as int).to_multiset(),
            ),
            sorted_in(ks, m, 0, m.len() as int),
            forall|p: int| 0 <= p < m.len() ==> fits(ks, #[trigger] m[p]),
            forall|p: int, q: int|
                0 <= p < m.len() && i <= q < mid ==> !sort_lt(ks, #[trigger] s[q], #[trigger] m[p]),
            forall|p: int, q: int|
                0 <= p < m.len() && j <= q < hi ==> !sort_lt(ks, #[trigger] s[q], #[trigger] m[p]),
            forall|p: int| lo <= p < hi ==> fits(ks, #[trigger] s[p]),
            forall|p: int| lo <= p < hi ==> #[trigger] t[p] == Seq::<Val>::empty(),
            sorted_in(ks, s, lo as int, mid as int),
            sorted_in(ks, s, mid as int, hi as int),
        decreases hi - k,
    {
        let left = if i < mid {
            if j < hi {
                proof {
                    assert(a.deep_view()[i as int] == s[i as int]);
                    assert(a.deep_view()[j as int] == s[j as int]);
                    lemma_vv_deep(a@[i as int]);
                    lemma_vv_deep(a@[j as int]);
                    assert(fits(ks, s[i as int]) && fits(ks, s[j as int]));
                }
                match sort_order(keys, &a[j], &a[i]) {
                    Ordering::Less => false,
                    _ => true,
                }
            } else {
                true
            }
        } else {
            false
        };
        let ghost m0 = m;
        let ghost (i0, j0) = (i as int, j as int);
        if left {
            let ghost x = s[i as int];
            let ghost (da, db) = (a.deep_view(), buf.deep_view());
            proof {
                assert(a.deep_view()[i as int] == s[i as int]);
            }
            std::mem::swap(&mut a[i], &mut buf[k]);
            proof {
                assert(a.deep_view() =~= da.update(i as int, db[k as int]));
                assert(buf.deep_view() =~= db.update(k as int, x));
                m = m.push(x);
                let (sa, sb) = (s.subrange(lo as int, i0), s.subrange(mid as int, j0));
                assert(s.subrange(lo as int, i0 + 1) =~= sa.push(x));
                vstd::seq_lib::to_multiset_build(sa, x);
                vstd::seq_lib::to_multiset_build(m0, x);
                assert(sa.to_multiset().insert(x).add(sb.to_multiset()) =~= sa.to_multiset().add(
                    sb.to_multiset(),
                ).insert(x));
                assert forall|p: int, q: int| 0 <= p < q < m.len() implies !sort_lt(
                    ks,
                    #[trigger] m[q],
                    #[trigger] m[p],
                ) by {
                    if q < m0.len() {
                        assert(m[q] == m0[q] && m[p] == m0[p]);
                    } else {
                        assert(m[p] == m0[p]);
                        assert(!sort_lt(ks, s[i0], m0[p]));
                    }
                }
                assert forall|p: int, q: int|
                    0 <= p < m.len() && i0 + 1 <= q < mid implies !sort_lt(
                    ks,
                    #[trigger] s[q],
                    #[trigger] m[p],
                ) by {
                    if p < m0.len() {
                        assert(m[p] == m0[p]);
                    } else {
                        assert(!sort_lt(ks, s[q], s[i0]));
                    }
                }
                assert forall|p: int, q: int| 0 <= p < m.len() && j0 <= q < hi implies !sort_lt(
                    ks,
                    #[trigger] s[q],
                    #[trigger] m[p],
                ) by {
                    if p < m0.len() {
                        assert(m[p] == m0[p]);
                    } else {
                        assert(!sort_lt(ks, s[j0], s[i0]));
                        if q > j0 {
                            assert(!sort_lt(ks, s[q], s[j0]));
                            lemma_nlt_trans(ks, s[q], s[j0], s[i0]);
                        }
                    }
                }
                assert forall|p: int| 0 <= p < m.len() implies fits(ks, #[trigger] m[p]) by {
                    if p < m0.len() {
                        assert(m[p] == m0[p]);
                    }
                }
            }
            i += 1;
        } else {
            let ghost x = s[j as int];
            let ghost (da, db) = (a.deep_view(), buf.deep_view());
            proof {
                assert(a.deep_view()[j as int] == s[j as int]);
            }
            std::mem::swap(&mut a[j], &mut buf[k]);
            proof {
                assert(a.deep_view() =~= da.update(j as int, db[k as int]));
                assert(buf.deep_view() =~= db.update(k as int, x));
                m = m.push(x);
                let (sa, sb) = (s.subrange(lo as int, i0), s.subrange(mid as int, j0));
                assert(s.subrange(mid as int, j0 + 1) =~= sb.push(x));
                vstd::seq_lib::to_multiset_build(sb, x);
                vstd::seq_lib::to_multiset_build(m0, x);
                assert(sa.to_multiset().add(sb.to_multiset().insert(x)) =~= sa.to_multiset().add(
                    sb.to_multiset(),
                ).insert(x));
                assert forall|p: int, q: int| 0 <= p < q < m.len() implies !sort_lt(
                    ks,
                    #[trigger] m[q],
                    #[trigger] m[p],
                ) by {
                    if q < m0.len() {
                        assert(m[q] == m0[q] && m[p] == m0[p]);
                    } else {
                        assert(m[p] == m0[p]);
                        assert(!sort_lt(ks, s[j0], m0[p]));
                    }
                }
                assert forall|p: int, q: int|
                    0 <= p < m.len() && j0 + 1 <= q < hi implies !sort_lt(
                    ks,
                    #[trigger] s[q],
                    #[trigger] m[p],
                ) by {
                    if p < m0.len() {
                        assert(m[p] == m0[p]);
                    } else {
                        assert(!sort_lt(ks, s[q], s[j0]));
                    }
                }
                assert forall|p: int, q: int| 0 <= p < m.len() && i0 <= q < mid implies !sort_lt(
                    ks,
                    #[trigger] s[q],
                    #[trigger] m[p],
                ) by {
                    if p < m0.len() {
                        assert(m[p] == m0[p]);
                    } else {
                        assert(sort_lt(ks, s[j0], s[i0]));
                        lemma_lt_asym(ks, s[j0], s[i0]);
                        if q > i0 {
                            assert(!sort_lt(ks, s[q], s[i0]));
                            lemma_nlt_trans(ks, s[q], s[i0], s[j0]);
                        }
                    }
                }
                assert forall|p: int| 0 <= p < m.len() implies fits(ks, #[trigger] m[p]) by {
                    if p < m0.len() {
                        assert(m[p] == m0[p]);
                    }
                }
            }
            j += 1;
        }
        k += 1;
    }
    proof {
        assert(s.subrange(lo as int, mid as int) + s.subrange(mid as int, hi as int) =~= s.subrange(
            lo as int,
            hi as int,
        ));
        lemma_bag_add(s.subrange(lo as int, mid as int), s.subrange(mid as int, hi as int));
    }
    let mut k = lo;
    while k < hi
        invariant
            a@.len() == s.len(),
            buf@.len() == t.len() == s.len(),
            lo <= k <= hi <= s.len(),
            m.len() == hi - lo,
            forall|p: int|
                0 <= p < s.len() && !(lo <= p < hi) ==> #[trigger] a.deep_view()[p] == s[p],
            forall|p: int| lo <= p < k ==> #[trigger] a.deep_view()[p] == m[p - lo],
            forall|p: int| k <= p < hi ==> #[trigger] a.deep_view()[p] == Seq::<Val>::empty(),
            forall|p: int| 0 <= p < t.len() && !(k <= p < hi) ==> #[trigger] buf.deep_view()[p] == t[p],
            forall|p: int| k <= p < hi ==> #[trigger] buf.deep_view()[p] == m[p - lo],
            forall|p: int| lo <= p < hi ==> #[trigger] t[p] == Seq::<Val>::empty(),
        decreases hi - k,
    {
        let ghost (da, db) = (a.deep_view(), buf.deep_view());
        proof {
            assert(a.deep_view()[k as int] == Seq::<Val>::empty());
            assert(buf.deep_view()[k as int] == m[k - lo]);
        }
        std::mem::swap(&mut a[k], &mut buf[k]);
        proof {
            assert(a.deep_view() =~= da.update(k as int, db[k as int]));
            assert(buf.deep_view() =~= db.update(k as int, da[k as int]));
        }
        k += 1;
    }
    proof {
        assert(buf.deep_view() =~= t);
        assert(a.deep_view().subrange(lo as int, hi as int) =~= m);
        assert forall|p: int, q: int| lo <= p < q < hi implies !sort_lt(
            ks,
            #[trigger] a.deep_view()[q],
            #[trigger] a.deep_view()[p],
        ) by {
            assert(a.deep_view()[q] == m[q - lo] && a.deep_view()[p] == m[p - lo]);
        }
        assert forall|p: int| lo <= p < hi implies fits(ks, #[trigger] a.deep_view()[p]) by {
            assert(a.deep_view()[p] == m[p - lo]);
        }
    }
}

/// Sort `a[lo..hi)` through `buf[lo..hi)`, whose rows are empty before and
/// after.
fn msort(keys: &[SortKey], a: &mut Vec<Vec<Value>>, buf: &mut Vec<Vec<Value>>, lo: usize, hi: usize)
    requires
        lo <= hi <= old(a)@.len(),
        old(buf)@.len() == old(a)@.len(),
        forall|p: int| lo <= p < hi ==> fits(keys@, #[trigger] old(a).deep_view()[p]),
        forall|p: int| lo <= p < hi ==> #[trigger] old(buf).deep_view()[p] == Seq::<Val>::empty(),
    ensures
        final(a)@.len() == old(a)@.len(),
        final(buf)@.len() == old(buf)@.len(),
        final(buf).deep_view() == old(buf).deep_view(),
        forall|p: int|
            0 <= p < old(a)@.len() && !(lo <= p < hi) ==> #[trigger] final(a).deep_view()[p]
                == old(a).deep_view()[p],
        forall|p: int| lo <= p < hi ==> fits(keys@, #[trigger] final(a).deep_view()[p]),
        final(a).deep_view().subrange(lo as int, hi as int).to_multiset() == old(
            a,
        ).deep_view().subrange(lo as int, hi as int).to_multiset(),
        sorted_in(keys@, final(a).deep_view(), lo as int, hi as int),
    decreases hi - lo,
{
    if hi - lo <= 1 {
        return;
    }
    let mid = lo + (hi - lo) / 2;
    let ghost s0 = a.deep_view();
    msort(keys, a, buf, lo, mid);
    let ghost s1 = a.deep_view();
    proof {
        assert forall|p: int| mid <= p < hi implies fits(keys@, #[trigger] s1[p]) by {
            assert(s1[p] == s0[p]);
        }
    }
    msort(keys, a, buf, mid, hi);
    let ghost s2 = a.deep_view();
    proof {
        assert(s1.subrange(mid as int, hi as int) =~= s0.subrange(mid as int, hi as int));
        assert(s2.subrange(lo as int, mid as int) =~= s1.subrange(lo as int, mid as int));
        assert forall|p: int| lo <= p < hi implies fits(keys@, #[trigger] s2[p]) by {
            if p < mid {
                assert(s2[p] == s1[p]);
            }
        }
        assert forall|p: int, q: int| lo <= p < q < mid implies !sort_lt(
            keys@,
            #[trigger] s2[q],
            #[trigger] s2[p],
        ) by {
            assert(s2[q] == s1[q] && s2[p] == s1[p]);
        }
    }
    merge(keys, a, buf, lo, mid, hi);
    proof {
        assert(s2.subrange(lo as int, mid as int) + s2.subrange(mid as int, hi as int)
            =~= s2.subrange(lo as int, hi as int));
        assert(s0.subrange(lo as int, mid as int) + s0.subrange(mid as int, hi as int)
            =~= s0.subrange(lo as int, hi as int));
        lemma_bag_add(s2.subrange(lo as int, mid as int), s2.subrange(mid as int, hi as int));
        lemma_bag_add(s0.subrange(lo as int, mid as int), s0.subrange(mid as int, hi as int));
    }
}

/// Sort `rows` by `keys`: a permutation of them, sorted in `sort_lt`. Every
/// key's column is in every row (`keys_fit` checks it).
pub fn sort_rows(keys: &[SortKey], rows: &mut Vec<Vec<Value>>) -> (r: Result<(), EvalError>)
    requires
        forall|p: int| 0 <= p < old(rows)@.len() ==> fits(keys@, #[trigger] old(rows).deep_view()[p]),
    ensures
        final(rows)@.len() == old(rows)@.len(),
        final(rows).deep_view().to_multiset() == old(rows).deep_view().to_multiset(),
        r is Ok ==> sorted_in(keys@, final(rows).deep_view(), 0, final(rows)@.len() as int),
        r matches Err(e) ==> e == EvalError::OutOfMemory,
        forall|p: int|
            0 <= p < final(rows)@.len() ==> fits(keys@, #[trigger] final(rows).deep_view()[p]),
{
    let n = rows.len();
    if n <= 1 {
        return Ok(());
    }
    let mut buf: Vec<Vec<Value>> = Vec::new();
    if buf.try_reserve_exact(n).is_err() {
        return Err(EvalError::OutOfMemory);
    }
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n,
            buf@.len() == i,
            forall|p: int| 0 <= p < i ==> #[trigger] buf.deep_view()[p] == Seq::<Val>::empty(),
        decreases n - i,
    {
        let e: Vec<Value> = Vec::new();
        let ghost db = buf.deep_view();
        proof {
            assert(e.deep_view() =~= Seq::<Val>::empty());
        }
        buf.push(e);
        proof {
            assert(buf.deep_view() =~= db.push(Seq::<Val>::empty()));
        }
        i += 1;
    }
    let ghost s0 = rows.deep_view();
    msort(keys, rows, &mut buf, 0, n);
    proof {
        assert(rows.deep_view().subrange(0, n as int) =~= rows.deep_view());
        assert(s0.subrange(0, n as int) =~= s0);
    }
    Ok(())
}


// ---------------------------------------------------------------- the parallel sort

/// Every row has every key's column.
pub open spec fn all_fit(keys: Seq<SortKey>, rs: Seq<Seq<Val>>) -> bool {
    forall|p: int| 0 <= p < rs.len() ==> fits(keys, #[trigger] rs[p])
}

/// The rows that `ix[lo..hi)` points at are sorted by `keys`.
pub open spec fn isorted(keys: Seq<SortKey>, rs: Seq<Seq<Val>>, ix: Seq<usize>, lo: int, hi: int) -> bool {
    forall|p: int, q: int|
        lo <= p < q < hi ==> !sort_lt(keys, rs[#[trigger] ix[q] as int], rs[#[trigger] ix[p] as int])
}

/// The indices `lo..hi`.
pub open spec fn irange(lo: int, hi: int) -> Seq<usize> {
    Seq::new((hi - lo) as nat, |p: int| (lo + p) as usize)
}

/// Merge the index runs `ix[lo..mid)` and `ix[mid..hi)`, each sorted by the
/// rows it points at, into `ix[lo..hi)`, through `buf[lo..hi)`.
fn imerge(
    keys: &[SortKey],
    rows: &Vec<Vec<Value>>,
    ix: &mut Vec<usize>,
    buf: &mut Vec<usize>,
    lo: usize,
    mid: usize,
    hi: usize,
)
    requires
        lo <= mid <= hi <= old(ix)@.len(),
        old(buf)@.len() == old(ix)@.len(),
        all_fit(keys@, rows.deep_view()),
        forall|p: int| lo <= p < hi ==> (#[trigger] old(ix)@[p]) < rows@.len(),
        isorted(keys@, rows.deep_view(), old(ix)@, lo as int, mid as int),
        isorted(keys@, rows.deep_view(), old(ix)@, mid as int, hi as int),
    ensures
        final(ix)@.len() == old(ix)@.len(),
        final(buf)@.len() == old(buf)@.len(),
        forall|p: int|
            0 <= p < old(ix)@.len() && !(lo <= p < hi) ==> #[trigger] final(ix)@[p] == old(ix)@[p],
        forall|p: int| lo <= p < hi ==> (#[trigger] final(ix)@[p]) < rows@.len(),
        final(ix)@.subrange(lo as int, hi as int).to_multiset() == old(ix)@.subrange(
            lo as int,
            hi as int,
        ).to_multiset(),
        isorted(keys@, rows.deep_view(), final(ix)@, lo as int, hi as int),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;

    let ghost s = ix@;
    let ghost rs = rows.deep_view();
    let ghost ks = keys@;
    let ghost mut m: Seq<usize> = Seq::empty();
    let mut i = lo;
    let mut j = mid;
    let mut k = lo;
    proof {
        assert(s.subrange(lo as int, lo as int) =~= Seq::<usize>::empty());
        assert(s.subrange(mid as int, mid as int) =~= Seq::<usize>::empty());
    }
    while k < hi
        invariant
            ix@ == s,
            buf@.len() == s.len(),
            ks == keys@,
            rs == rows.deep_view(),
            lo <= i <= mid <= j <= hi <= s.len(),
            k == i + j - mid,
            m.len() == k - lo,
            forall|p: int| lo <= p < k ==> #[trigger] buf@[p] == m[p - lo],
            m.to_multiset() == s.subrange(lo as int, i as int).to_multiset().add(
                s.subrange(mid as int, j as int).to_multiset(),
            ),
            isorted(ks, rs, m, 0, m.len() as int),
            forall|p: int| 0 <= p < m.len() ==> (#[trigger] m[p]) < rs.len(),
            forall|p: int, q: int|
                0 <= p < m.len() && i <= q < mid ==> !sort_lt(
                    ks,
                    rs[#[trigger] s[q] as int],
                    rs[#[trigger] m[p] as int],
                ),
            forall|p: int, q: int|
                0 <= p < m.len() && j <= q < hi ==> !sort_lt(
                    ks,
                    rs[#[trigger] s[q] as int],
                    rs[#[trigger] m[p] as int],
                ),
            forall|p: int| lo <= p < hi ==> (#[trigger] s[p]) < rs.len(),
            all_fit(ks, rs),
            isorted(ks, rs, s, lo as int, mid as int),
            isorted(ks, rs, s, mid as int, hi as int),
        decreases hi - k,
    {
        let left = if i < mid {
            if j < hi {
                let x = ix[i];
                let y = ix[j];
                proof {
                    lemma_vv_deep(rows@[x as int]);
                    lemma_vv_deep(rows@[y as int]);
                    assert(fits(ks, rs[x as int]) && fits(ks, rs[y as int]));
                }
                match sort_order(keys, &rows[y], &rows[x]) {
                    Ordering::Less => false,
                    _ => true,
                }
            } else {
                true
            }
        } else {
            false
        };
        let ghost m0 = m;
        let ghost (i0, j0) = (i as int, j as int);
        if left {
            let x = ix[i];
            buf.set(k, x);
            proof {
                m = m.push(x);
                let (sa, sb) = (s.subrange(lo as int, i0), s.subrange(mid as int, j0));
                assert(s.subrange(lo as int, i0 + 1) =~= sa.push(x));
                vstd::seq_lib::to_multiset_build(sa, x);
                vstd::seq_lib::to_multiset_build(m0, x);
                assert(sa.to_multiset().insert(x).add(sb.to_multiset()) =~= sa.to_multiset().add(
                    sb.to_multiset(),
                ).insert(x));
                assert forall|p: int, q: int| 0 <= p < q < m.len() implies !sort_lt(
                    ks,
                    rs[#[trigger] m[q] as int],
                    rs[#[trigger] m[p] as int],
                ) by {
                    if q < m0.len() {
                        assert(m[q] == m0[q] && m[p] == m0[p]);
                    } else {
                        assert(m[p] == m0[p]);
                        assert(!sort_lt(ks, rs[s[i0] as int], rs[m0[p] as int]));
                    }
                }
                assert forall|p: int, q: int|
                    0 <= p < m.len() && i0 + 1 <= q < mid implies !sort_lt(
                    ks,
                    rs[#[trigger] s[q] as int],
                    rs[#[trigger] m[p] as int],
                ) by {
                    if p < m0.len() {
                        assert(m[p] == m0[p]);
                    } else {
                        assert(!sort_lt(ks, rs[s[q] as int], rs[s[i0] as int]));
                    }
                }
                assert forall|p: int, q: int| 0 <= p < m.len() && j0 <= q < hi implies !sort_lt(
                    ks,
                    rs[#[trigger] s[q] as int],
                    rs[#[trigger] m[p] as int],
                ) by {
                    if p < m0.len() {
                        assert(m[p] == m0[p]);
                    } else {
                        assert(!sort_lt(ks, rs[s[j0] as int], rs[s[i0] as int]));
                        if q > j0 {
                            assert(!sort_lt(ks, rs[s[q] as int], rs[s[j0] as int]));
                            lemma_nlt_trans(ks, rs[s[q] as int], rs[s[j0] as int], rs[s[i0] as int]);
                        }
                    }
                }
                assert forall|p: int| 0 <= p < m.len() implies (#[trigger] m[p]) < rs.len() by {
                    if p < m0.len() {
                        assert(m[p] == m0[p]);
                    }
                }
            }
            i += 1;
        } else {
            let y = ix[j];
            buf.set(k, y);
            proof {
                m = m.push(y);
                let (sa, sb) = (s.subrange(lo as int, i0), s.subrange(mid as int, j0));
                assert(s.subrange(mid as int, j0 + 1) =~= sb.push(y));
                vstd::seq_lib::to_multiset_build(sb, y);
                vstd::seq_lib::to_multiset_build(m0, y);
                assert(sa.to_multiset().add(sb.to_multiset().insert(y)) =~= sa.to_multiset().add(
                    sb.to_multiset(),
                ).insert(y));
                assert forall|p: int, q: int| 0 <= p < q < m.len() implies !sort_lt(
                    ks,
                    rs[#[trigger] m[q] as int],
                    rs[#[trigger] m[p] as int],
                ) by {
                    if q < m0.len() {
                        assert(m[q] == m0[q] && m[p] == m0[p]);
                    } else {
                        assert(m[p] == m0[p]);
                        assert(!sort_lt(ks, rs[s[j0] as int], rs[m0[p] as int]));
                    }
                }
                assert forall|p: int, q: int|
                    0 <= p < m.len() && j0 + 1 <= q < hi implies !sort_lt(
                    ks,
                    rs[#[trigger] s[q] as int],
                    rs[#[trigger] m[p] as int],
                ) by {
                    if p < m0.len() {
                        assert(m[p] == m0[p]);
                    } else {
                        assert(!sort_lt(ks, rs[s[q] as int], rs[s[j0] as int]));
                    }
                }
                assert forall|p: int, q: int| 0 <= p < m.len() && i0 <= q < mid implies !sort_lt(
                    ks,
                    rs[#[trigger] s[q] as int],
                    rs[#[trigger] m[p] as int],
                ) by {
                    if p < m0.len() {
                        assert(m[p] == m0[p]);
                    } else {
                        assert(sort_lt(ks, rs[s[j0] as int], rs[s[i0] as int]));
                        lemma_lt_asym(ks, rs[s[j0] as int], rs[s[i0] as int]);
                        if q > i0 {
                            assert(!sort_lt(ks, rs[s[q] as int], rs[s[i0] as int]));
                            lemma_nlt_trans(ks, rs[s[q] as int], rs[s[i0] as int], rs[s[j0] as int]);
                        }
                    }
                }
                assert forall|p: int| 0 <= p < m.len() implies (#[trigger] m[p]) < rs.len() by {
                    if p < m0.len() {
                        assert(m[p] == m0[p]);
                    }
                }
            }
            j += 1;
        }
        k += 1;
    }
    proof {
        assert(s.subrange(lo as int, mid as int) + s.subrange(mid as int, hi as int) =~= s.subrange(
            lo as int,
            hi as int,
        ));
        lemma_bag_add(s.subrange(lo as int, mid as int), s.subrange(mid as int, hi as int));
    }
    let mut k = lo;
    while k < hi
        invariant
            ix@.len() == s.len(),
            buf@.len() == s.len(),
            lo <= k <= hi <= s.len(),
            m.len() == hi - lo,
            forall|p: int| lo <= p < hi ==> #[trigger] buf@[p] == m[p - lo],
            forall|p: int| 0 <= p < s.len() && !(lo <= p < k) ==> #[trigger] ix@[p] == s[p],
            forall|p: int| lo <= p < k ==> #[trigger] ix@[p] == m[p - lo],
        decreases hi - k,
    {
        let x = buf[k];
        ix.set(k, x);
        k += 1;
    }
    proof {
        assert(ix@.subrange(lo as int, hi as int) =~= m);
        assert forall|p: int, q: int| lo <= p < q < hi implies !sort_lt(
            ks,
            rs[#[trigger] ix@[q] as int],
            rs[#[trigger] ix@[p] as int],
        ) by {
            assert(ix@[q] == m[q - lo] && ix@[p] == m[p - lo]);
        }
        assert forall|p: int| lo <= p < hi implies (#[trigger] ix@[p]) < rows@.len() by {
            assert(ix@[p] == m[p - lo]);
        }
    }
}

/// Sort the index run `ix[lo..hi)` by the rows it points at, through
/// `buf[lo..hi)`.
fn imsort(keys: &[SortKey], rows: &Vec<Vec<Value>>, ix: &mut Vec<usize>, buf: &mut Vec<usize>, lo: usize, hi: usize)
    requires
        lo <= hi <= old(ix)@.len(),
        old(buf)@.len() == old(ix)@.len(),
        all_fit(keys@, rows.deep_view()),
        forall|p: int| lo <= p < hi ==> (#[trigger] old(ix)@[p]) < rows@.len(),
    ensures
        final(ix)@.len() == old(ix)@.len(),
        final(buf)@.len() == old(buf)@.len(),
        forall|p: int|
            0 <= p < old(ix)@.len() && !(lo <= p < hi) ==> #[trigger] final(ix)@[p] == old(ix)@[p],
        forall|p: int| lo <= p < hi ==> (#[trigger] final(ix)@[p]) < rows@.len(),
        final(ix)@.subrange(lo as int, hi as int).to_multiset() == old(ix)@.subrange(
            lo as int,
            hi as int,
        ).to_multiset(),
        isorted(keys@, rows.deep_view(), final(ix)@, lo as int, hi as int),
    decreases hi - lo,
{
    if hi - lo <= 1 {
        return;
    }
    let mid = lo + (hi - lo) / 2;
    let ghost s0 = ix@;
    imsort(keys, rows, ix, buf, lo, mid);
    let ghost s1 = ix@;
    proof {
        assert forall|p: int| mid <= p < hi implies (#[trigger] s1[p]) < rows@.len() by {
            assert(s1[p] == s0[p]);
        }
    }
    imsort(keys, rows, ix, buf, mid, hi);
    let ghost s2 = ix@;
    proof {
        assert(s1.subrange(mid as int, hi as int) =~= s0.subrange(mid as int, hi as int));
        assert(s2.subrange(lo as int, mid as int) =~= s1.subrange(lo as int, mid as int));
        assert forall|p: int| lo <= p < hi implies (#[trigger] s2[p]) < rows@.len() by {
            if p < mid {
                assert(s2[p] == s1[p]);
            }
        }
        assert forall|p: int, q: int| lo <= p < q < mid implies !sort_lt(
            keys@,
            rows.deep_view()[#[trigger] s2[q] as int],
            rows.deep_view()[#[trigger] s2[p] as int],
        ) by {
            assert(s2[q] == s1[q] && s2[p] == s1[p]);
        }
    }
    imerge(keys, rows, ix, buf, lo, mid, hi);
    proof {
        assert(s2.subrange(lo as int, mid as int) + s2.subrange(mid as int, hi as int)
            =~= s2.subrange(lo as int, hi as int));
        assert(s0.subrange(lo as int, mid as int) + s0.subrange(mid as int, hi as int)
            =~= s0.subrange(lo as int, hi as int));
        lemma_bag_add(s2.subrange(lo as int, mid as int), s2.subrange(mid as int, hi as int));
        lemma_bag_add(s0.subrange(lo as int, mid as int), s0.subrange(mid as int, hi as int));
    }
}

/// The indices `lo..hi` of `rows`, sorted by the rows they point at.
fn sort_index(keys: &[SortKey], rows: &Vec<Vec<Value>>, lo: usize, hi: usize) -> (r: Result<Vec<usize>, EvalError>)
    requires
        lo <= hi <= rows@.len(),
        all_fit(keys@, rows.deep_view()),
    ensures
        r matches Ok(v) ==> {
            &&& v@.len() == hi - lo
            &&& v@.to_multiset() == irange(lo as int, hi as int).to_multiset()
            &&& isorted(keys@, rows.deep_view(), v@, 0, v@.len() as int)
            &&& forall|p: int| 0 <= p < v@.len() ==> (#[trigger] v@[p]) < rows@.len()
        },
        r matches Err(e) ==> e == EvalError::OutOfMemory,
{
    let n = hi - lo;
    let mut ix: Vec<usize> = Vec::new();
    if ix.try_reserve_exact(n).is_err() {
        return Err(EvalError::OutOfMemory);
    }
    let mut buf: Vec<usize> = Vec::new();
    if buf.try_reserve_exact(n).is_err() {
        return Err(EvalError::OutOfMemory);
    }
    let mut p = lo;
    while p < hi
        invariant
            lo <= p <= hi,
            ix@ == irange(lo as int, p as int),
            buf@.len() == p - lo,
        decreases hi - p,
    {
        ix.push(p);
        buf.push(0);
        proof {
            assert(ix@ =~= irange(lo as int, p + 1));
        }
        p += 1;
    }
    let ghost s0 = ix@;
    imsort(keys, rows, &mut ix, &mut buf, 0, n);
    proof {
        assert(ix@.subrange(0, n as int) =~= ix@);
        assert(s0.subrange(0, n as int) =~= s0);
    }
    Ok(ix)
}

/// `b[t].0` grows with `t`, and a range ends where the next starts or
/// before.
proof fn lemma_bounds_mono(b: Seq<(usize, usize)>, n: int, t: int, u: int)
    requires
        bounds_ok(b, n),
        0 <= t <= u < b.len(),
    ensures
        b[t].0 <= b[u].0,
        b[t].1 <= b[u].1,
        t < u ==> b[t].1 <= b[u].0,
    decreases u - t,
{
    if t < u {
        assert(bstart(b, u) == b[u].0);
        lemma_bounds_mono(b, n, t, u - 1);
    }
}

/// Merge the index runs `ix[b[t].0..b[t].1)` for `t` in `plo..phi`, each
/// sorted by the rows it points at, into one sorted run.
fn itree(
    keys: &[SortKey],
    rows: &Vec<Vec<Value>>,
    ix: &mut Vec<usize>,
    buf: &mut Vec<usize>,
    b: &[(usize, usize)],
    plo: usize,
    phi: usize,
)
    requires
        plo < phi <= b@.len(),
        bounds_ok(b@, old(ix)@.len() as int),
        old(buf)@.len() == old(ix)@.len(),
        all_fit(keys@, rows.deep_view()),
        forall|p: int| 0 <= p < old(ix)@.len() ==> (#[trigger] old(ix)@[p]) < rows@.len(),
        forall|t: int|
            plo <= t < phi ==> isorted(
                keys@,
                rows.deep_view(),
                old(ix)@,
                (#[trigger] b@[t]).0 as int,
                b@[t].1 as int,
            ),
    ensures
        final(ix)@.len() == old(ix)@.len(),
        final(buf)@.len() == old(buf)@.len(),
        forall|p: int|
            0 <= p < old(ix)@.len() && !(b@[plo as int].0 <= p < b@[phi - 1].1)
                ==> #[trigger] final(ix)@[p] == old(ix)@[p],
        forall|p: int| 0 <= p < old(ix)@.len() ==> (#[trigger] final(ix)@[p]) < rows@.len(),
        final(ix)@.subrange(b@[plo as int].0 as int, b@[phi - 1].1 as int).to_multiset() == old(
            ix,
        )@.subrange(b@[plo as int].0 as int, b@[phi - 1].1 as int).to_multiset(),
        isorted(keys@, rows.deep_view(), final(ix)@, b@[plo as int].0 as int, b@[phi - 1].1 as int),
    decreases phi - plo,
{
    let ghost n = ix@.len() as int;
    let ghost ks = keys@;
    let ghost rs = rows.deep_view();
    if phi - plo == 1 {
        return;
    }
    let pm = plo + (phi - plo) / 2;
    let ghost (lo, mid, hi) = (b@[plo as int].0 as int, b@[pm as int].0 as int, b@[phi - 1].1 as int);
    proof {
        lemma_bounds_mono(b@, n, plo as int, pm - 1);
        lemma_bounds_mono(b@, n, pm - 1, pm as int);
        lemma_bounds_mono(b@, n, pm as int, phi - 1);
        assert(bstart(b@, pm as int) == b@[pm as int].0);
    }
    let ghost s0 = ix@;
    itree(keys, rows, ix, buf, b, plo, pm);
    let ghost s1 = ix@;
    proof {
        assert forall|t: int| pm <= t < phi implies isorted(
            ks,
            rs,
            s1,
            (#[trigger] b@[t]).0 as int,
            b@[t].1 as int,
        ) by {
            lemma_bounds_mono(b@, n, pm as int, t);
            assert(isorted(ks, rs, s0, b@[t].0 as int, b@[t].1 as int));
            assert forall|p: int, q: int| b@[t].0 <= p < q < b@[t].1 implies !sort_lt(
                ks,
                rs[#[trigger] s1[q] as int],
                rs[#[trigger] s1[p] as int],
            ) by {
                assert(s1[q] == s0[q] && s1[p] == s0[p]);
            }
        }
    }
    itree(keys, rows, ix, buf, b, pm, phi);
    let ghost s2 = ix@;
    proof {
        assert(s1.subrange(mid, hi) =~= s0.subrange(mid, hi));
        assert(s2.subrange(lo, mid) =~= s1.subrange(lo, mid));
        assert forall|p: int, q: int| lo <= p < q < mid implies !sort_lt(
            ks,
            rs[#[trigger] s2[q] as int],
            rs[#[trigger] s2[p] as int],
        ) by {
            assert(s2[q] == s1[q] && s2[p] == s1[p]);
        }
    }
    imerge(keys, rows, ix, buf, b[plo].0, b[pm].0, b[phi - 1].1);
    proof {
        assert(s2.subrange(lo, mid) + s2.subrange(mid, hi) =~= s2.subrange(lo, hi));
        assert(s0.subrange(lo, mid) + s0.subrange(mid, hi) =~= s0.subrange(lo, hi));
        lemma_bag_add(s2.subrange(lo, mid), s2.subrange(mid, hi));
        lemma_bag_add(s0.subrange(lo, mid), s0.subrange(mid, hi));
    }
}

spec fn valid_run(ks: Seq<SortKey>, r0: Seq<Seq<Val>>, n: usize, b: (usize, usize), part: Result<Vec<usize>, EvalError>) -> bool {
    match part {
        Ok(v) => {
            &&& v@.len() == b.1 - b.0
            &&& v@.to_multiset() == irange(b.0 as int, b.1 as int).to_multiset()
            &&& isorted(ks, r0, v@, 0, v@.len() as int)
            &&& forall|p: int| 0 <= p < v@.len() ==> (#[trigger] v@[p]) < n
        },
        Err(e) => e == EvalError::OutOfMemory,
    }
}

/// Sort `rows` by `keys`, as `sort_rows` does, in morsels of `morsel` rows:
/// the indices of each morsel are sorted through `par_map`, the index runs
/// merged, and then each row moves once to its place. A permutation of
/// `rows`, sorted in `sort_lt`.
pub fn par_sort_rows(keys: &[SortKey], rows: Vec<Vec<Value>>, morsel: usize) -> (r: Result<
    Vec<Vec<Value>>,
    EvalError,
>)
    requires
        all_fit(keys@, rows.deep_view()),
    ensures
        r matches Ok(v) ==> {
            &&& v.deep_view().to_multiset() == rows.deep_view().to_multiset()
            &&& sorted_in(keys@, v.deep_view(), 0, v@.len() as int)
            &&& all_fit(keys@, v.deep_view())
        },
        r matches Err(e) ==> e == EvalError::OutOfMemory,
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;

    let n = rows.len();
    let ghost r0 = rows.deep_view();
    let ghost ks = keys@;
    if n <= 1 {
        return Ok(rows);
    }
    let bounds = morsel_bounds(n, morsel);
    let rs = &rows;
    let run = |b: (usize, usize)| -> (r: Result<Vec<usize>, EvalError>)
        requires
            b.0 <= b.1 <= rs@.len(),
            all_fit(keys@, rs.deep_view()),
        ensures
            r matches Ok(v) ==> {
                &&& v@.len() == b.1 - b.0
                &&& v@.to_multiset() == irange(b.0 as int, b.1 as int).to_multiset()
                &&& isorted(keys@, rs.deep_view(), v@, 0, v@.len() as int)
                &&& forall|p: int| 0 <= p < v@.len() ==> (#[trigger] v@[p]) < rs@.len()
            },
            r matches Err(e) ==> e == EvalError::OutOfMemory,
        { sort_index(keys, rs, b.0, b.1) };
    assert forall|i: int| 0 <= i < bounds@.len() implies #[trigger] run.requires((bounds@[i],)) by {
        assert(bounds@[i].0 <= bounds@[i].1 <= n);
    }
    let parts = par_map(bounds.as_slice(), run);
    // Instantiate the closure contract while its captures are in scope.
    // Carry the run properties themselves across the append loop.
    assert forall|i: int| 0 <= i < bounds@.len() implies valid_run(ks, r0, n, bounds@[i], #[trigger] parts@[i]) by {
        assert(run.ensures((bounds@[i],), parts@[i]));
    }
    // The sorted runs, one after another.
    let mut ix: Vec<usize> = Vec::new();
    if ix.try_reserve_exact(n).is_err() {
        return Err(EvalError::OutOfMemory);
    }
    let mut t: usize = 0;
    proof {
        assert(ix@ =~= irange(0, 0));
    }
    while t < parts.len()
        invariant
            parts@.len() == bounds@.len(),
            bounds_ok(bounds@, n as int),
            forall|i: int| 0 <= i < bounds@.len() ==> valid_run(ks, r0, n, bounds@[i], #[trigger] parts@[i]),
            t <= parts@.len(),
            ix@.len() == bstart(bounds@, t as int),
            ix@.to_multiset() == irange(0, ix@.len() as int).to_multiset(),
            forall|u: int|
                0 <= u < t ==> isorted(
                    ks,
                    r0,
                    ix@,
                    (#[trigger] bounds@[u]).0 as int,
                    bounds@[u].1 as int,
                ),
            forall|p: int| 0 <= p < ix@.len() ==> (#[trigger] ix@[p]) < n,
            ks == keys@,
            r0 == rs.deep_view(),
            n == rs@.len(),
        decreases parts@.len() - t,
    {
        let v = match &parts[t] {
            Ok(v) => v,
            Err(_) => return Err(EvalError::OutOfMemory),
        };
        proof {
            assert(valid_run(ks, r0, n, bounds@[t as int], parts@[t as int]));
            assert(bstart(bounds@, t as int) == bounds@[t as int].0);
        }
        let ghost i0 = ix@;
        let mut p: usize = 0;
        while p < v.len()
            invariant
                p <= v@.len(),
                ix@ == i0 + v@.subrange(0, p as int),
            decreases v@.len() - p,
        {
            ix.push(v[p]);
            proof {
                assert(ix@ =~= i0 + v@.subrange(0, p + 1));
            }
            p += 1;
        }
        proof {
            let (lo, hi) = (bounds@[t as int].0 as int, bounds@[t as int].1 as int);
            assert(parts@[t as int] == Ok::<Vec<usize>, EvalError>(*v));
            assert(valid_run(ks, r0, n, bounds@[t as int], parts@[t as int]));
            assert(v@.len() == hi - lo);
            assert(isorted(ks, r0, v@, 0, v@.len() as int));
            assert(v@.subrange(0, v@.len() as int) =~= v@);
            assert(i0.len() == lo);
            assert(irange(0, lo) + irange(lo, hi) =~= irange(0, hi));
            lemma_bag_add(i0, v@);
            lemma_bag_add(irange(0, lo), irange(lo, hi));
            assert(bstart(bounds@, t + 1) == hi);
            assert forall|u: int| 0 <= u < t + 1 implies isorted(
                ks,
                r0,
                ix@,
                (#[trigger] bounds@[u]).0 as int,
                bounds@[u].1 as int,
            ) by {
                if u < t {
                    lemma_bounds_mono(bounds@, n as int, u, t as int);
                    assert(isorted(ks, r0, i0, bounds@[u].0 as int, bounds@[u].1 as int));
                    assert forall|p: int, q: int|
                        bounds@[u].0 <= p < q < bounds@[u].1 implies !sort_lt(
                        ks,
                        r0[#[trigger] ix@[q] as int],
                        r0[#[trigger] ix@[p] as int],
                    ) by {
                        assert(ix@[q] == i0[q] && ix@[p] == i0[p]);
                    }
                } else {
                    assert forall|p: int, q: int| lo <= p < q < hi implies !sort_lt(
                        ks,
                        r0[#[trigger] ix@[q] as int],
                        r0[#[trigger] ix@[p] as int],
                    ) by {
                        assert(0 <= p - lo < q - lo < v@.len());
                        assert(ix@[q] == v@[q - lo] && ix@[p] == v@[p - lo]);
                        assert(!sort_lt(ks, r0[v@[q - lo] as int], r0[v@[p - lo] as int]));
                    }
                }
            }
            assert forall|p: int| 0 <= p < ix@.len() implies (#[trigger] ix@[p]) < n by {
                if p >= lo {
                    assert(ix@[p] == v@[p - lo]);
                } else {
                    assert(ix@[p] == i0[p]);
                }
            }
        }
        t += 1;
    }
    let mut buf: Vec<usize> = Vec::new();
    if buf.try_reserve_exact(n).is_err() {
        return Err(EvalError::OutOfMemory);
    }
    let mut p: usize = 0;
    while p < n
        invariant
            p <= n,
            buf@.len() == p,
        decreases n - p,
    {
        buf.push(0);
        p += 1;
    }
    let ghost ir = irange(0, n as int);
    let ghost i1 = ix@;
    proof {
        assert(bounds@.len() > 0);
        assert(bstart(bounds@, 0) == 0);
        assert(bounds@[0].0 == 0);
        assert(bounds@[bounds@.len() - 1].1 == n);
    }
    itree(keys, rs, &mut ix, &mut buf, bounds.as_slice(), 0, bounds.len());
    proof {
        assert(ix@.subrange(0, n as int) =~= ix@);
        assert(i1.subrange(0, n as int) =~= i1);
        assert(ir.no_duplicates());
        ir.lemma_multiset_has_no_duplicates();
        ix@.lemma_multiset_has_no_duplicates_conv();
    }
    // Move each row once, to its place.
    let mut rows = rows;
    let mut out: Vec<Vec<Value>> = Vec::new();
    if out.try_reserve_exact(n).is_err() {
        return Err(EvalError::OutOfMemory);
    }
    let mut k: usize = 0;
    while k < n
        invariant
            k <= n,
            ix@.len() == n,
            rows@.len() == n,
            out@.len() == k,
            ix@.no_duplicates(),
            forall|p: int| 0 <= p < n ==> (#[trigger] ix@[p]) < n,
            forall|q: int| 0 <= q < k ==> #[trigger] out.deep_view()[q] == r0[ix@[q] as int],
            forall|p: int|
                0 <= p < n && !ix@.subrange(0, k as int).contains(p as usize) ==> #[trigger] rows.deep_view()[p]
                    == r0[p],
        decreases n - k,
    {
        let x = ix[k];
        proof {
            if ix@.subrange(0, k as int).contains(x) {
                let q = choose|q: int| 0 <= q < k && ix@.subrange(0, k as int)[q] == x;
                assert(ix@[q] == ix@[k as int]);
            }
            assert(rows.deep_view()[x as int] == r0[x as int]);
        }
        let ghost (dr, dout) = (rows.deep_view(), out.deep_view());
        let mut e: Vec<Value> = Vec::new();
        let ghost ev = e.deep_view();
        std::mem::swap(&mut rows[x], &mut e);
        proof {
            assert(e.deep_view() == r0[x as int]);
        }
        out.push(e);
        proof {
            assert(rows.deep_view() =~= dr.update(x as int, ev));
            assert(out.deep_view() =~= dout.push(r0[x as int]));
            assert(ix@.subrange(0, k + 1) =~= ix@.subrange(0, k as int).push(x));
            assert(ix@.subrange(0, k + 1)[k as int] == x);
            assert forall|p: int|
                0 <= p < n && !ix@.subrange(0, k + 1).contains(p as usize) implies #[trigger] rows.deep_view()[p]
                == r0[p] by {
                assert(p != x);
                if ix@.subrange(0, k as int).contains(p as usize) {
                    let q = choose|q: int| 0 <= q < k && ix@.subrange(0, k as int)[q] == p as usize;
                    assert(ix@.subrange(0, k + 1)[q] == p as usize);
                }
            }
        }
        k += 1;
    }
    proof {
        let f = |x: usize| r0[x as int];
        assert(out.deep_view() =~= ix@.map_values(f));
        lemma_bag_map(ix@, ir, f);
        assert(ir.map_values(f) =~= r0);
        assert forall|p: int, q: int| 0 <= p < q < n implies !sort_lt(
            ks,
            #[trigger] out.deep_view()[q],
            #[trigger] out.deep_view()[p],
        ) by {
            assert(out.deep_view()[q] == r0[ix@[q] as int] && out.deep_view()[p] == r0[ix@[p] as int]);
        }
        assert forall|p: int| 0 <= p < n implies fits(ks, #[trigger] out.deep_view()[p]) by {
            assert(out.deep_view()[p] == r0[ix@[p] as int]);
        }
    }
    Ok(out)
}

} // verus!
