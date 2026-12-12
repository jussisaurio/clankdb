//! Coalescing sorted write batches, and the algebra of `apply_ops`.
//!
//! * `coalesce`: a linear merge of two strictly sorted batches, the newer op
//!   winning on equal keys, proven against the `ops_map` view;
//!   `coalesce_checked` checks its precondition first.
//! * `lemma_apply_ops_map`: `apply_ops` on sorted sequences is
//!   `apply_ops_map` on their map views.
//! * `lemma_apply_coalesce`: applying two batches in sequence equals applying
//!   any batch whose map view is their right-biased union.
use crate::runs::ops_are_sorted;
use clank_spec::*;
use vstd::prelude::*;

verus! {

broadcast use group_bytes_lt;

// ---------------------------------------------------------------------------
// Generic key/value sequences: `entries_map` and `ops_map` are both instances
// of `kv_map`, so the bookkeeping lemmas are proven once.
// ---------------------------------------------------------------------------

/// Map view of a key/value sequence (later entries win).
pub open spec fn kv_map<V>(s: Seq<(Seq<u8>, V)>) -> Map<Seq<u8>, V>
    decreases s.len(),
{
    if s.len() == 0 {
        Map::empty()
    } else {
        kv_map(s.drop_last()).insert(s.last().0, s.last().1)
    }
}

/// `k` is the key of some element of `s`.
pub open spec fn kv_has_key<V>(s: Seq<(Seq<u8>, V)>, k: Seq<u8>) -> bool {
    exists|i: int| 0 <= i < s.len() && (#[trigger] s[i]).0 == k
}

/// Strictly increasing keys.
pub open spec fn kv_sorted<V>(s: Seq<(Seq<u8>, V)>) -> bool {
    forall|i: int, j: int| 0 <= i < j < s.len() ==> bytes_lt((#[trigger] s[i]).0, (#[trigger] s[j]).0)
}

/// Every key of `s` is strictly greater than `lo`.
pub open spec fn kv_above<V>(s: Seq<(Seq<u8>, V)>, lo: Seq<u8>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> bytes_lt(lo, (#[trigger] s[i]).0)
}

pub(crate) proof fn lemma_entries_map_is_kv(s: Seq<Entry>)
    ensures
        entries_map(s) == kv_map(s),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_entries_map_is_kv(s.drop_last());
    }
}

pub(crate) proof fn lemma_ops_map_is_kv(s: Seq<OpV>)
    ensures
        ops_map(s) == kv_map(s),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_ops_map_is_kv(s.drop_last());
    }
}

/// The domain of `kv_map(s)` is the key set of `s`.
pub proof fn lemma_kv_map_dom<V>(s: Seq<(Seq<u8>, V)>)
    ensures
        forall|k: Seq<u8>| #[trigger] kv_map(s).contains_key(k) <==> kv_has_key(s, k),
    decreases s.len(),
{
    if s.len() == 0 {
        assert(kv_map(s) == Map::<Seq<u8>, V>::empty());
    } else {
        let d = s.drop_last();
        lemma_kv_map_dom(d);
        let l = s.last();
        assert(kv_map(s) == kv_map(d).insert(l.0, l.1));
        assert forall|k: Seq<u8>| #[trigger] kv_map(s).contains_key(k) <==> kv_has_key(s, k) by {
            assert(kv_map(s).contains_key(k) <==> (kv_map(d).contains_key(k) || k == l.0));
            if kv_has_key(s, k) {
                let i = choose|i: int| 0 <= i < s.len() && (#[trigger] s[i]).0 == k;
                if i < s.len() - 1 {
                    assert(d[i] == s[i]);
                    assert(kv_has_key(d, k));
                } else {
                    assert(k == l.0);
                }
            }
            if kv_has_key(d, k) {
                let i = choose|i: int| 0 <= i < d.len() && (#[trigger] d[i]).0 == k;
                assert(s[i] == d[i]);
                assert(kv_has_key(s, k));
            }
            if k == l.0 {
                assert(s[s.len() - 1].0 == k);
                assert(kv_has_key(s, k));
            }
        }
    }
}

/// Appending updates the map view.
pub proof fn lemma_kv_map_push<V>(s: Seq<(Seq<u8>, V)>, x: (Seq<u8>, V))
    ensures
        kv_map(s.push(x)) == kv_map(s).insert(x.0, x.1),
{
    assert(s.push(x).drop_last() =~= s);
    assert(s.push(x).last() == x);
}

/// Prepending an element with a fresh key inserts it into the map view.
pub proof fn lemma_kv_map_cons<V>(x: (Seq<u8>, V), s: Seq<(Seq<u8>, V)>)
    requires
        !kv_has_key(s, x.0),
    ensures
        kv_map(seq![x] + s) == kv_map(s).insert(x.0, x.1),
    decreases s.len(),
{
    let t = seq![x] + s;
    if s.len() == 0 {
        assert(t.drop_last() =~= Seq::<(Seq<u8>, V)>::empty());
        assert(t.last() == x);
        assert(kv_map(Seq::<(Seq<u8>, V)>::empty()) == Map::<Seq<u8>, V>::empty());
        assert(kv_map(s) == Map::<Seq<u8>, V>::empty());
        assert(kv_map(t) == kv_map(t.drop_last()).insert(x.0, x.1));
    } else {
        let d = s.drop_last();
        assert(t.drop_last() =~= seq![x] + d);
        assert(t.last() == s.last());
        assert(!kv_has_key(d, x.0)) by {
            if kv_has_key(d, x.0) {
                let i = choose|i: int| 0 <= i < d.len() && (#[trigger] d[i]).0 == x.0;
                assert(s[i] == d[i]);
            }
        }
        lemma_kv_map_cons(x, d);
        assert(s.last().0 != x.0) by {
            assert(s[s.len() - 1] == s.last());
        }
        assert(kv_map(t) =~= kv_map(s).insert(x.0, x.1));
    }
}

/// For a sorted sequence, the map view is "first element inserted into the
/// view of the rest".
pub proof fn lemma_kv_map_sorted_cons<V>(s: Seq<(Seq<u8>, V)>)
    requires
        kv_sorted(s),
        s.len() > 0,
    ensures
        kv_map(s) == kv_map(s.drop_first()).insert(s[0].0, s[0].1),
        !kv_has_key(s.drop_first(), s[0].0),
        kv_above(s.drop_first(), s[0].0),
{
    let r = s.drop_first();
    assert forall|i: int| 0 <= i < r.len() implies bytes_lt(s[0].0, (#[trigger] r[i]).0) by {
        assert(r[i] == s[i + 1]);
    }
    assert(seq![s[0]] + r =~= s);
    lemma_kv_map_cons(s[0], r);
}

/// The value at a key of a sorted sequence.
pub proof fn lemma_kv_map_index<V>(s: Seq<(Seq<u8>, V)>, i: int)
    requires
        kv_sorted(s),
        0 <= i < s.len(),
    ensures
        kv_map(s).contains_key(s[i].0),
        kv_map(s)[s[i].0] == s[i].1,
    decreases s.len(),
{
    lemma_kv_map_sorted_cons(s);
    if i > 0 {
        let r = s.drop_first();
        assert(r[i - 1] == s[i]);
        lemma_kv_map_index(r, i - 1);
    }
}

/// Sorted key/value sequences are determined by their map view.
pub proof fn lemma_kv_map_injective<V>(s1: Seq<(Seq<u8>, V)>, s2: Seq<(Seq<u8>, V)>)
    requires
        kv_sorted(s1),
        kv_sorted(s2),
        kv_map(s1) == kv_map(s2),
    ensures
        s1 == s2,
    decreases s1.len(),
{
    lemma_kv_map_dom(s1);
    lemma_kv_map_dom(s2);
    if s1.len() == 0 {
        if s2.len() > 0 {
            assert(kv_has_key(s2, s2[0].0));
            assert(kv_map(s2).contains_key(s2[0].0));
            assert(kv_map(s1) == Map::<Seq<u8>, V>::empty());
            assert(kv_map(s1).contains_key(s2[0].0));
        }
        assert(s1 =~= s2);
    } else if s2.len() == 0 {
        assert(kv_has_key(s1, s1[0].0));
        assert(kv_map(s1).contains_key(s1[0].0));
        assert(kv_map(s2) == Map::<Seq<u8>, V>::empty());
        assert(kv_map(s2).contains_key(s1[0].0));
    } else {
        // Both first keys are the minimum of the common key set.
        assert(kv_has_key(s1, s2[0].0)) by {
            assert(kv_has_key(s2, s2[0].0));
            assert(kv_map(s2).contains_key(s2[0].0));
            assert(kv_map(s1).contains_key(s2[0].0));
        }
        assert(kv_has_key(s2, s1[0].0)) by {
            assert(kv_has_key(s1, s1[0].0));
            assert(kv_map(s1).contains_key(s1[0].0));
            assert(kv_map(s2).contains_key(s1[0].0));
        }
        let i1 = choose|i: int| 0 <= i < s1.len() && (#[trigger] s1[i]).0 == s2[0].0;
        let i2 = choose|i: int| 0 <= i < s2.len() && (#[trigger] s2[i]).0 == s1[0].0;
        assert(!bytes_lt(s2[0].0, s1[0].0)) by {
            if i1 > 0 {
                assert(bytes_lt(s1[0].0, s1[i1].0));
            }
        }
        assert(!bytes_lt(s1[0].0, s2[0].0)) by {
            if i2 > 0 {
                assert(bytes_lt(s2[0].0, s2[i2].0));
            }
        }
        lemma_kv_map_index(s1, 0);
        lemma_kv_map_index(s2, 0);
        assert(s1[0] == s2[0]);
        lemma_kv_map_sorted_cons(s1);
        lemma_kv_map_sorted_cons(s2);
        let r1 = s1.drop_first();
        let r2 = s2.drop_first();
        lemma_kv_map_dom(r1);
        lemma_kv_map_dom(r2);
        assert(kv_map(r1) =~= kv_map(s1).remove(s1[0].0));
        assert(kv_map(r2) =~= kv_map(s2).remove(s2[0].0));
        assert forall|i: int, j: int| 0 <= i < j < r1.len() implies bytes_lt((#[trigger] r1[i]).0, (#[trigger] r1[j]).0) by {
            assert(r1[i] == s1[i + 1] && r1[j] == s1[j + 1]);
        }
        assert forall|i: int, j: int| 0 <= i < j < r2.len() implies bytes_lt((#[trigger] r2[i]).0, (#[trigger] r2[j]).0) by {
            assert(r2[i] == s2[i + 1] && r2[j] == s2[j + 1]);
        }
        lemma_kv_map_injective(r1, r2);
        assert(s1 =~= seq![s1[0]] + r1);
        assert(s2 =~= seq![s2[0]] + r2);
    }
}

// ---------------------------------------------------------------------------
// The map algebra of `apply_ops_map`.
// ---------------------------------------------------------------------------

pub proof fn lemma_aom_empty(m: Map<Seq<u8>, Seq<Val>>)
    ensures
        apply_ops_map(m, Map::empty()) == m,
{
    assert(apply_ops_map(m, Map::empty()) =~= m);
}

pub proof fn lemma_aom_insert_op(m: Map<Seq<u8>, Seq<Val>>, o: Map<Seq<u8>, Option<Seq<Val>>>, k: Seq<u8>, v: Option<Seq<Val>>)
    ensures
        apply_ops_map(m, o.insert(k, v)) == (match v {
            Some(r) => apply_ops_map(m, o).insert(k, r),
            None => apply_ops_map(m, o).remove(k),
        }),
{
    let lhs = apply_ops_map(m, o.insert(k, v));
    let a = apply_ops_map(m, o);
    match v {
        Some(r) => {
            assert(lhs =~= a.insert(k, r));
        },
        None => {
            assert(lhs =~= a.remove(k));
        },
    }
}

pub proof fn lemma_aom_insert_base_fresh(m: Map<Seq<u8>, Seq<Val>>, o: Map<Seq<u8>, Option<Seq<Val>>>, k: Seq<u8>, r: Seq<Val>)
    requires
        !o.contains_key(k),
    ensures
        apply_ops_map(m.insert(k, r), o) == apply_ops_map(m, o).insert(k, r),
{
    assert(apply_ops_map(m.insert(k, r), o) =~= apply_ops_map(m, o).insert(k, r));
}

pub proof fn lemma_aom_insert_base_shadowed(m: Map<Seq<u8>, Seq<Val>>, o: Map<Seq<u8>, Option<Seq<Val>>>, k: Seq<u8>, r: Seq<Val>)
    requires
        o.contains_key(k),
    ensures
        apply_ops_map(m.insert(k, r), o) == apply_ops_map(m, o),
{
    assert(apply_ops_map(m.insert(k, r), o) =~= apply_ops_map(m, o));
}

pub proof fn lemma_aom_absent(m: Map<Seq<u8>, Seq<Val>>, o: Map<Seq<u8>, Option<Seq<Val>>>, k: Seq<u8>)
    requires
        !m.contains_key(k),
        !o.contains_key(k),
    ensures
        !apply_ops_map(m, o).contains_key(k),
        apply_ops_map(m, o).remove(k) == apply_ops_map(m, o),
{
    assert(apply_ops_map(m, o).remove(k) =~= apply_ops_map(m, o));
}

pub proof fn lemma_aom_compose(m: Map<Seq<u8>, Seq<Val>>, a: Map<Seq<u8>, Option<Seq<Val>>>, b: Map<Seq<u8>, Option<Seq<Val>>>)
    ensures
        apply_ops_map(apply_ops_map(m, a), b) == apply_ops_map(m, a.union_prefer_right(b)),
{
    assert(apply_ops_map(apply_ops_map(m, a), b) =~= apply_ops_map(m, a.union_prefer_right(b)));
}

// ---------------------------------------------------------------------------
// `apply_ops` on sorted inputs.
// ---------------------------------------------------------------------------

proof fn lemma_sorted_drop_first<V>(s: Seq<(Seq<u8>, V)>)
    requires
        kv_sorted(s),
        s.len() > 0,
    ensures
        kv_sorted(s.drop_first()),
        kv_above(s.drop_first(), s[0].0),
{
    let r = s.drop_first();
    assert forall|i: int, j: int| 0 <= i < j < r.len() implies bytes_lt((#[trigger] r[i]).0, (#[trigger] r[j]).0) by {
        assert(r[i] == s[i + 1] && r[j] == s[j + 1]);
    }
    assert forall|i: int| 0 <= i < r.len() implies bytes_lt(s[0].0, (#[trigger] r[i]).0) by {
        assert(r[i] == s[i + 1]);
    }
}

proof fn lemma_above_drop_first<V>(s: Seq<(Seq<u8>, V)>, lo: Seq<u8>)
    requires
        kv_above(s, lo),
        s.len() > 0,
    ensures
        kv_above(s.drop_first(), lo),
{
    assert forall|i: int| 0 <= i < s.drop_first().len() implies bytes_lt(lo, (#[trigger] s.drop_first()[i]).0) by {
        assert(s.drop_first()[i] == s[i + 1]);
    }
}

/// Every key of `apply_ops(base, ops)` comes from `base` or `ops`; in
/// particular a common strict lower bound is preserved.
pub proof fn lemma_apply_ops_above(base: Seq<Entry>, ops: Seq<OpV>, lo: Seq<u8>)
    requires
        kv_above(base, lo),
        kv_above(ops, lo),
    ensures
        kv_above(apply_ops(base, ops), lo),
    decreases base.len() + ops.len(),
{
    let res = apply_ops(base, ops);
    if ops.len() == 0 {
    } else if base.len() == 0 {
        lemma_above_drop_first(ops, lo);
        lemma_apply_ops_above(base, ops.drop_first(), lo);
        let rest = apply_ops(base, ops.drop_first());
        assert(res == op_entries(ops[0]) + rest);
        assert(kv_above(op_entries(ops[0]), lo));
        assert forall|i: int| 0 <= i < res.len() implies bytes_lt(lo, (#[trigger] res[i]).0) by {
            if i >= op_entries(ops[0]).len() {
                assert(res[i] == rest[i - op_entries(ops[0]).len()]);
            }
        }
    } else if bytes_lt(base[0].0, ops[0].0) {
        lemma_above_drop_first(base, lo);
        lemma_apply_ops_above(base.drop_first(), ops, lo);
        let rest = apply_ops(base.drop_first(), ops);
        assert(res == seq![base[0]] + rest);
        assert forall|i: int| 0 <= i < res.len() implies bytes_lt(lo, (#[trigger] res[i]).0) by {
            if i >= 1 {
                assert(res[i] == rest[i - 1]);
            }
        }
    } else if bytes_lt(ops[0].0, base[0].0) {
        lemma_above_drop_first(ops, lo);
        lemma_apply_ops_above(base, ops.drop_first(), lo);
        let rest = apply_ops(base, ops.drop_first());
        assert(res == op_entries(ops[0]) + rest);
        assert(kv_above(op_entries(ops[0]), lo));
        assert forall|i: int| 0 <= i < res.len() implies bytes_lt(lo, (#[trigger] res[i]).0) by {
            if i >= op_entries(ops[0]).len() {
                assert(res[i] == rest[i - op_entries(ops[0]).len()]);
            }
        }
    } else {
        lemma_above_drop_first(base, lo);
        lemma_above_drop_first(ops, lo);
        lemma_apply_ops_above(base.drop_first(), ops.drop_first(), lo);
        let rest = apply_ops(base.drop_first(), ops.drop_first());
        assert(res == op_entries(ops[0]) + rest);
        assert(kv_above(op_entries(ops[0]), lo));
        assert forall|i: int| 0 <= i < res.len() implies bytes_lt(lo, (#[trigger] res[i]).0) by {
            if i >= op_entries(ops[0]).len() {
                assert(res[i] == rest[i - op_entries(ops[0]).len()]);
            }
        }
    }
}

/// `op_entries(op) + rest` is sorted with the expected map view when `rest`
/// is sorted and lies strictly above the op's key.
proof fn lemma_prepend_op(op: OpV, rest: Seq<Entry>)
    requires
        kv_sorted(rest),
        kv_above(rest, op.0),
    ensures
        kv_sorted(op_entries(op) + rest),
        kv_map(op_entries(op) + rest) == (match op.1 {
            Some(r) => kv_map(rest).insert(op.0, r),
            None => kv_map(rest),
        }),
{
    let t = op_entries(op) + rest;
    match op.1 {
        Some(r) => {
            assert(!kv_has_key(rest, op.0));
            lemma_kv_map_cons((op.0, r), rest);
            assert forall|i: int, j: int| 0 <= i < j < t.len() implies bytes_lt((#[trigger] t[i]).0, (#[trigger] t[j]).0) by {
                assert(t[j] == rest[j - 1]);
                if i > 0 {
                    assert(t[i] == rest[i - 1]);
                }
            }
        },
        None => {
            assert(t =~= rest);
        },
    }
}

/// `seq![e] + rest` is sorted with map view `insert` when `rest` lies strictly
/// above `e`'s key.
proof fn lemma_prepend_entry(e: Entry, rest: Seq<Entry>)
    requires
        kv_sorted(rest),
        kv_above(rest, e.0),
    ensures
        kv_sorted(seq![e] + rest),
        kv_map(seq![e] + rest) == kv_map(rest).insert(e.0, e.1),
{
    let t = seq![e] + rest;
    lemma_kv_map_cons(e, rest);
    assert forall|i: int, j: int| 0 <= i < j < t.len() implies bytes_lt((#[trigger] t[i]).0, (#[trigger] t[j]).0) by {
        assert(t[j] == rest[j - 1]);
        if i > 0 {
            assert(t[i] == rest[i - 1]);
        }
    }
}

proof fn lemma_apply_ops_map_kv(base: Seq<Entry>, ops: Seq<OpV>)
    requires
        kv_sorted(base),
        kv_sorted(ops),
    ensures
        kv_sorted(apply_ops(base, ops)),
        kv_map(apply_ops(base, ops)) == apply_ops_map(kv_map(base), kv_map(ops)),
    decreases base.len() + ops.len(),
{
    let res = apply_ops(base, ops);
    if ops.len() == 0 {
        assert(kv_map(ops) =~= Map::<Seq<u8>, Option<Seq<Val>>>::empty());
        lemma_aom_empty(kv_map(base));
    } else if base.len() == 0 {
        let o = ops[0];
        let ops2 = ops.drop_first();
        lemma_sorted_drop_first(ops);
        lemma_kv_map_sorted_cons(ops);
        lemma_apply_ops_map_kv(base, ops2);
        lemma_apply_ops_above(base, ops2, o.0);
        let rest = apply_ops(base, ops2);
        assert(res == op_entries(o) + rest);
        lemma_prepend_op(o, rest);
        lemma_aom_insert_op(kv_map(base), kv_map(ops2), o.0, o.1);
        lemma_kv_map_dom(base);
        lemma_kv_map_dom(ops2);
        lemma_aom_absent(kv_map(base), kv_map(ops2), o.0);
    } else if bytes_lt(base[0].0, ops[0].0) {
        let b = base[0];
        let base2 = base.drop_first();
        lemma_sorted_drop_first(base);
        lemma_kv_map_sorted_cons(base);
        lemma_apply_ops_map_kv(base2, ops);
        assert(kv_above(ops, b.0)) by {
            assert forall|i: int| 0 <= i < ops.len() implies bytes_lt(b.0, (#[trigger] ops[i]).0) by {
                if i > 0 {
                    assert(bytes_lt(ops[0].0, ops[i].0));
                }
            }
        }
        lemma_apply_ops_above(base2, ops, b.0);
        let rest = apply_ops(base2, ops);
        assert(res == seq![b] + rest);
        lemma_prepend_entry(b, rest);
        lemma_kv_map_dom(ops);
        assert(!kv_map(ops).contains_key(b.0)) by {
            if kv_has_key(ops, b.0) {
                let i = choose|i: int| 0 <= i < ops.len() && (#[trigger] ops[i]).0 == b.0;
            }
        }
        lemma_aom_insert_base_fresh(kv_map(base2), kv_map(ops), b.0, b.1);
    } else if bytes_lt(ops[0].0, base[0].0) {
        let o = ops[0];
        let ops2 = ops.drop_first();
        lemma_sorted_drop_first(ops);
        lemma_kv_map_sorted_cons(ops);
        lemma_apply_ops_map_kv(base, ops2);
        assert(kv_above(base, o.0)) by {
            assert forall|i: int| 0 <= i < base.len() implies bytes_lt(o.0, (#[trigger] base[i]).0) by {
                if i > 0 {
                    assert(bytes_lt(base[0].0, base[i].0));
                }
            }
        }
        lemma_apply_ops_above(base, ops2, o.0);
        let rest = apply_ops(base, ops2);
        assert(res == op_entries(o) + rest);
        lemma_prepend_op(o, rest);
        lemma_aom_insert_op(kv_map(base), kv_map(ops2), o.0, o.1);
        lemma_kv_map_dom(base);
        lemma_kv_map_dom(ops2);
        assert(!kv_map(base).contains_key(o.0)) by {
            if kv_has_key(base, o.0) {
                let i = choose|i: int| 0 <= i < base.len() && (#[trigger] base[i]).0 == o.0;
            }
        }
        lemma_aom_absent(kv_map(base), kv_map(ops2), o.0);
    } else {
        let b = base[0];
        let o = ops[0];
        let base2 = base.drop_first();
        let ops2 = ops.drop_first();
        lemma_sorted_drop_first(base);
        lemma_sorted_drop_first(ops);
        lemma_kv_map_sorted_cons(base);
        lemma_kv_map_sorted_cons(ops);
        lemma_apply_ops_map_kv(base2, ops2);
        lemma_apply_ops_above(base2, ops2, o.0);
        let rest = apply_ops(base2, ops2);
        assert(res == op_entries(o) + rest);
        lemma_prepend_op(o, rest);
        // apply(m2 + {k: b}, o2 + {k: v}) == apply(m2, o2 + {k: v})
        lemma_aom_insert_base_shadowed(kv_map(base2), kv_map(ops2).insert(o.0, o.1), b.0, b.1);
        lemma_aom_insert_op(kv_map(base2), kv_map(ops2), o.0, o.1);
        lemma_kv_map_dom(base2);
        lemma_kv_map_dom(ops2);
        lemma_aom_absent(kv_map(base2), kv_map(ops2), o.0);
    }
}

// ---------------------------------------------------------------------------
// coalesce
// ---------------------------------------------------------------------------

/// Map-view bookkeeping for one step of the merge.
proof fn lemma_take_push<V>(s: Seq<(Seq<u8>, V)>, i: int)
    requires
        0 <= i < s.len(),
    ensures
        kv_map(s.take(i + 1)) == kv_map(s.take(i)).insert(s[i].0, s[i].1),
{
    assert(s.take(i + 1).drop_last() =~= s.take(i));
}

proof fn lemma_ops_view_push(s: Seq<KeyOp>, x: KeyOp)
    ensures
        ops_view(s.push(x)) == ops_view(s).push(x@),
{
    assert(ops_view(s.push(x)) =~= ops_view(s).push(x@));
}

/// Merge two sorted batches; on equal keys the newer op wins.
pub fn coalesce(older: Vec<KeyOp>, newer: Vec<KeyOp>) -> (r: Vec<KeyOp>)
    requires
        ops_sorted(ops_view(older@)),
        ops_sorted(ops_view(newer@)),
    ensures
        ops_sorted(ops_view(r@)),
        ops_map(ops_view(r@)) == ops_map(ops_view(older@)).union_prefer_right(
            ops_map(ops_view(newer@)),
        ),
{
    let ghost a = ops_view(older@);
    let ghost b = ops_view(newer@);
    // A consumed slot is never inspected again. Move the entire row
    // and its arbitrary-width key, leaving an allocation-free tombstone.
    let mut older = older;
    let mut newer = newer;
    let cap = if older.len() <= usize::MAX - newer.len() {
        older.len() + newer.len()
    } else {
        0
    };
    let mut out: Vec<KeyOp> = Vec::with_capacity(cap);
    let mut i: usize = 0;
    let mut j: usize = 0;
    proof {
        assert(a.take(0) =~= Seq::<OpV>::empty());
        assert(b.take(0) =~= Seq::<OpV>::empty());
        assert(ops_view(out@) =~= Seq::<OpV>::empty());
        assert(kv_map(Seq::<OpV>::empty()) =~= Map::<Seq<u8>, Option<Seq<Val>>>::empty());
        assert(Map::<Seq<u8>, Option<Seq<Val>>>::empty().union_prefer_right(Map::empty()) =~= Map::<
            Seq<u8>,
            Option<Seq<Val>>,
        >::empty());
    }
    while i < older.len() || j < newer.len()
        invariant
            a.len() == older.len(),
            b.len() == newer.len(),
            forall|k: int| i <= k < a.len() ==> a[k] == (#[trigger] older@[k])@,
            forall|k: int| j <= k < b.len() ==> b[k] == (#[trigger] newer@[k])@,
            kv_sorted(a),
            kv_sorted(b),
            0 <= i <= older.len(),
            0 <= j <= newer.len(),
            kv_sorted(ops_view(out@)),
            kv_map(ops_view(out@)) == kv_map(a.take(i as int)).union_prefer_right(
                kv_map(b.take(j as int)),
            ),
            i < a.len() ==> forall|t: int| 0 <= t < j ==> bytes_lt((#[trigger] b[t]).0, a[i as int].0),
            j < b.len() ==> forall|t: int| 0 <= t < i ==> bytes_lt((#[trigger] a[t]).0, b[j as int].0),
            i < a.len() ==> forall|t: int|
                0 <= t < out@.len() ==> bytes_lt((#[trigger] ops_view(out@)[t]).0, a[i as int].0),
            j < b.len() ==> forall|t: int|
                0 <= t < out@.len() ==> bytes_lt((#[trigger] ops_view(out@)[t]).0, b[j as int].0),
        decreases older.len() + newer.len() - i - j,
    {
        let ghost out0 = ops_view(out@);
        let ghost ma = kv_map(a.take(i as int));
        let ghost mb = kv_map(b.take(j as int));
        if j == newer.len() || (i < older.len() && key_less(&older[i].key, &newer[j].key)) {
            // take older[i]
            let mut op = KeyOp { key: Key::W(0), row: None };
            std::mem::swap(&mut older[i], &mut op);
            proof {
                assert(a[i as int] == op@);
                lemma_ops_view_push(out@, op);
                lemma_kv_map_push(out0, op@);
                lemma_take_push(a, i as int);
                lemma_kv_map_dom(b.take(j as int));
                assert(!kv_map(b.take(j as int)).contains_key(a[i as int].0)) by {
                    if kv_has_key(b.take(j as int), a[i as int].0) {
                        let t = choose|t: int|
                            0 <= t < j && (#[trigger] b.take(j as int)[t]).0 == a[i as int].0;
                        assert(b.take(j as int)[t] == b[t]);
                    }
                }
                assert(ma.insert(a[i as int].0, a[i as int].1).union_prefer_right(mb) =~= ma.union_prefer_right(
                    mb,
                ).insert(a[i as int].0, a[i as int].1));
            }
            out.push(op);
            i += 1;
            proof {
                let ov = ops_view(out@);
                assert(ov == out0.push(a[i - 1]));
                assert forall|s: int, t: int| 0 <= s < t < ov.len() implies bytes_lt((#[trigger] ov[s]).0, (#[trigger] ov[t]).0) by {
                    if t == ov.len() - 1 {
                        assert(ov[s] == out0[s]);
                    } else {
                        assert(ov[s] == out0[s] && ov[t] == out0[t]);
                    }
                }
                if i < a.len() {
                    assert(bytes_lt(a[i - 1].0, a[i as int].0));
                    assert forall|t: int| 0 <= t < out@.len() implies bytes_lt((#[trigger] ops_view(out@)[t]).0, a[i as int].0) by {
                        if t < out@.len() - 1 {
                            assert(ov[t] == out0[t]);
                        }
                    }
                    assert forall|t: int| 0 <= t < j implies bytes_lt((#[trigger] b[t]).0, a[i as int].0) by {
                        assert(bytes_lt(b[t].0, a[i - 1].0));
                    }
                }
                if j < b.len() {
                    assert forall|t: int| 0 <= t < out@.len() implies bytes_lt((#[trigger] ops_view(out@)[t]).0, b[j as int].0) by {
                        if t < out@.len() - 1 {
                            assert(ov[t] == out0[t]);
                        }
                    }
                    assert forall|t: int| 0 <= t < i implies bytes_lt((#[trigger] a[t]).0, b[j as int].0) by {
                        if t < i - 1 {
                        }
                    }
                }
            }
        } else {
            // take newer[j], dropping an equal older key
            let same = i < older.len() && key_same(&older[i].key, &newer[j].key);
            let mut op = KeyOp { key: Key::W(0), row: None };
            std::mem::swap(&mut newer[j], &mut op);
            proof {
                assert(b[j as int] == op@);
                if i < older.len() {
                    assert(a[i as int] == older@[i as int]@);
                }
                lemma_ops_view_push(out@, op);
                lemma_kv_map_push(out0, op@);
                lemma_take_push(b, j as int);
                if same {
                    lemma_take_push(a, i as int);
                    assert(ma.insert(a[i as int].0, a[i as int].1).union_prefer_right(
                        mb.insert(b[j as int].0, b[j as int].1),
                    ) =~= ma.union_prefer_right(mb).insert(b[j as int].0, b[j as int].1));
                } else {
                    assert(ma.union_prefer_right(mb.insert(b[j as int].0, b[j as int].1))
                        =~= ma.union_prefer_right(mb).insert(b[j as int].0, b[j as int].1));
                }
            }
            if same {
                i += 1;
            }
            out.push(op);
            j += 1;
            proof {
                let ov = ops_view(out@);
                assert(ov == out0.push(b[j - 1]));
                assert forall|s: int, t: int| 0 <= s < t < ov.len() implies bytes_lt((#[trigger] ov[s]).0, (#[trigger] ov[t]).0) by {
                    if t == ov.len() - 1 {
                        assert(ov[s] == out0[s]);
                    } else {
                        assert(ov[s] == out0[s] && ov[t] == out0[t]);
                    }
                }
                if j < b.len() {
                    assert(bytes_lt(b[j - 1].0, b[j as int].0));
                    assert forall|t: int| 0 <= t < out@.len() implies bytes_lt((#[trigger] ops_view(out@)[t]).0, b[j as int].0) by {
                        if t < out@.len() - 1 {
                            assert(ov[t] == out0[t]);
                        }
                    }
                    assert forall|t: int| 0 <= t < i implies bytes_lt((#[trigger] a[t]).0, b[j as int].0) by {
                        if same && t == i - 1 {
                        } else {
                            assert(bytes_lt(a[t].0, b[j - 1].0));
                        }
                    }
                }
                if i < a.len() {
                    if same {
                        assert(bytes_lt(a[i - 1].0, a[i as int].0));
                    }
                    assert forall|t: int| 0 <= t < out@.len() implies bytes_lt((#[trigger] ops_view(out@)[t]).0, a[i as int].0) by {
                        if t < out@.len() - 1 {
                            assert(ov[t] == out0[t]);
                        }
                    }
                    assert forall|t: int| 0 <= t < j implies bytes_lt((#[trigger] b[t]).0, a[i as int].0) by {
                        if t < j - 1 {
                            if same {
                                assert(bytes_lt(b[t].0, b[j - 1].0));
                            }
                        }
                    }
                }
            }
        }
    }
    proof {
        assert(a.take(a.len() as int) =~= a);
        assert(b.take(b.len() as int) =~= b);
        lemma_ops_map_is_kv(ops_view(out@));
        lemma_ops_map_is_kv(a);
        lemma_ops_map_is_kv(b);
    }
    out
}

/// Check both batches before merging, including the disjoint append
/// path. Return None if either input is not strictly sorted.
pub fn coalesce_checked(older: Vec<KeyOp>, newer: Vec<KeyOp>) -> (r: Option<Vec<KeyOp>>)
    ensures
        r is Some <==> ops_sorted(ops_view(older@)) && ops_sorted(ops_view(newer@)),
        r matches Some(v) ==> {
            &&& ops_sorted(ops_view(v@))
            &&& ops_map(ops_view(v@)) == ops_map(ops_view(older@)).union_prefer_right(
                ops_map(ops_view(newer@)),
            )
        },
{
    if !ops_are_sorted(&older) || !ops_are_sorted(&newer) {
        return None;
    }
    Some(crate::runs::merge_owned(older, newer))
}

/// Applying two batches in sequence equals applying their coalescence:
/// the epoch commit may merge all committed transactions of a batch into
/// one storage update per table.
pub proof fn lemma_apply_coalesce(base: Seq<Entry>, a: Seq<OpV>, b: Seq<OpV>, c: Seq<OpV>)
    requires
        keys_sorted(base),
        ops_sorted(a),
        ops_sorted(b),
        ops_sorted(c),
        ops_map(c) == ops_map(a).union_prefer_right(ops_map(b)),
    ensures
        apply_ops(apply_ops(base, a), b) == apply_ops(base, c),
{
    lemma_ops_map_is_kv(a);
    lemma_ops_map_is_kv(b);
    lemma_ops_map_is_kv(c);
    lemma_entries_map_is_kv(base);
    let ab = apply_ops(base, a);
    lemma_apply_ops_map_kv(base, a);
    lemma_apply_ops_map_kv(ab, b);
    lemma_apply_ops_map_kv(base, c);
    lemma_aom_compose(kv_map(base), kv_map(a), kv_map(b));
    lemma_kv_map_injective(apply_ops(ab, b), apply_ops(base, c));
}

/// Sorted tables are determined by their map view, and `apply_ops` is
/// `apply_ops_map` on map views (bridge to the isolation theory).
pub proof fn lemma_apply_ops_map(base: Seq<Entry>, ops: Seq<OpV>)
    requires
        keys_sorted(base),
        ops_sorted(ops),
    ensures
        keys_sorted(apply_ops(base, ops)),
        entries_map(apply_ops(base, ops)) == apply_ops_map(entries_map(base), ops_map(ops)),
{
    lemma_ops_map_is_kv(ops);
    lemma_entries_map_is_kv(base);
    lemma_entries_map_is_kv(apply_ops(base, ops));
    lemma_apply_ops_map_kv(base, ops);
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    fn op(key: i64, v: Option<i64>) -> KeyOp {
        KeyOp { key: Key::int(key), row: v.map(|x| vec![Value::Int(x)]) }
    }

    fn flat(ops: &[KeyOp]) -> Vec<(i64, Option<i64>)> {
        ops.iter()
            .map(|o| {
                let v = o.row.as_ref().map(|r| match r[0] {
                    Value::Int(x) => x,
                    _ => panic!("unexpected value"),
                });
                (o.key.as_int().expect("word key"), v)
            })
            .collect()
    }

    #[test]
    fn merge_moves_winning_keys_and_payloads() {
        // The proof checks values and order. Check identity separately:
        // a deep copy would allocate a new buffer for each of these.
        fn buffers(op: &KeyOp) -> (*const u8, Option<(*const Value, *const u8)>) {
            let Key::B(key) = &op.key else { panic!("expected byte key") };
            let row = op.row.as_ref().map(|r| {
                let Value::Text(t) = &r[0] else { panic!("expected text") };
                (r.as_ptr(), t.as_ptr())
            });
            (key.as_ptr(), row)
        }

        // All pairs of subsets include empty inputs, disjoint runs,
        // interleaving, repeated keys, overwrites and tombstones.
        for left in 0..32 {
            for right in 0..32 {
                let batch = |mask: i32, version: u8| {
                    (0..5u8)
                        .filter(|&i| mask & (1 << i) != 0)
                        .map(|i| KeyOp {
                            key: Key::B(vec![0, 255, i, 0]),
                            row: ((i + version) % 2 == 0).then(|| vec![Value::Text(vec![version; 256])]),
                        })
                        .collect::<Vec<_>>()
                };
                let (a, b) = (batch(left, 0), batch(right, 1));
                let expected = a
                    .iter()
                    .chain(&b)
                    .map(|op| (op.key.to_bytes(), buffers(op)))
                    .collect::<std::collections::BTreeMap<_, _>>();
                let actual = coalesce_checked(a, b).unwrap();
                assert!(actual.iter().map(|op| (op.key.to_bytes(), buffers(op))).eq(expected));
            }
        }
        assert!(coalesce_checked(vec![op(2, None), op(1, None)], vec![]).is_none());
        assert!(coalesce_checked(vec![], vec![op(1, None), op(1, None)]).is_none());
    }

    #[test]
    fn coalesce_empty() {
        assert!(coalesce(vec![], vec![]).is_empty());
        let a = || vec![op(1, Some(10))];
        assert_eq!(flat(&coalesce(a(), vec![])), vec![(1, Some(10))]);
        assert_eq!(flat(&coalesce(vec![], a())), vec![(1, Some(10))]);
    }

    #[test]
    fn coalesce_interleaves() {
        let older = vec![op(1, Some(10)), op(4, None), op(7, Some(70))];
        let newer = vec![op(2, Some(20)), op(5, Some(50)), op(9, None)];
        assert_eq!(
            flat(&coalesce(older, newer)),
            vec![(1, Some(10)), (2, Some(20)), (4, None), (5, Some(50)), (7, Some(70)), (9, None)]
        );
    }

    #[test]
    fn coalesce_newer_wins_on_equal_keys() {
        let older = vec![op(1, Some(10)), op(3, Some(30)), op(5, None), op(8, Some(80))];
        let newer = vec![op(3, None), op(5, Some(55)), op(8, Some(88)), op(10, Some(100))];
        assert_eq!(
            flat(&coalesce(older, newer)),
            vec![(1, Some(10)), (3, None), (5, Some(55)), (8, Some(88)), (10, Some(100))]
        );
    }
}
