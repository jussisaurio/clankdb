//! The sort of ORDER BY (DESIGN.md, Q2).
//!
//! `sort_rows` sorts rows by ORDER BY keys with a merge sort that compares
//! with `sort_order`. It is proven to give a permutation of its rows,
//! sorted in `sort_lt`, and `lemma_sorted_spec` carries that to the spec's
//! `sorted` for the keys as the spec states them (`sp_keys`). The merge
//! moves rows into a scratch vector of empty rows and back: no row is
//! copied, and the scratch vector is the one allocation.
use crate::expr::*;
#[cfg(verus_keep_ghost)]
use crate::join::lemma_vv_deep;
use crate::order::*;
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

} // verus!
