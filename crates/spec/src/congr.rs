//! Congruence under aggregation and the LEFT, semi and anti joins (DESIGN.md,
//! The storage and query cores, Q2): a rewrite below an `Aggregate`, or on
//! either side of a `Join`, is a rewrite of the whole
//! (`lemma_equiv_congr_agg`). `rewrite::lemma_equiv_congr` covers the
//! other operators.
//!
//! The good rows of a relation are a bag, so an aggregate must give the same
//! value on every order of its group: COUNT and SUM by counting
//! (`lemma_sum_bag`), MIN and MAX because the order of values is a strict
//! total order (`lemma_val_lt_total`), so the least or greatest value of a
//! bag is one value (`lemma_extreme_bag`).
#[cfg(verus_keep_ghost)]
use crate::bag::*;
#[cfg(verus_keep_ghost)]
use crate::keyenc::*;
#[cfg(verus_keep_ghost)]
use crate::plan::*;
#[cfg(verus_keep_ghost)]
use crate::rewrite::*;
#[cfg(verus_keep_ghost)]
use crate::value::*;
use vstd::prelude::*;

verus! {

// ------------------------------------------------------- order of values
pub proof fn lemma_bytes_lt_irrefl(a: Seq<u8>)
    ensures
        !bytes_lt(a, a),
    decreases a.len(),
{
    if a.len() > 0 {
        lemma_bytes_lt_irrefl(a.drop_first());
    }
}

pub proof fn lemma_bytes_lt_trans(a: Seq<u8>, b: Seq<u8>, c: Seq<u8>)
    ensures
        bytes_lt(a, b) && bytes_lt(b, c) ==> bytes_lt(a, c),
    decreases a.len(),
{
    if a.len() > 0 && b.len() > 0 && c.len() > 0 {
        lemma_bytes_lt_trans(a.drop_first(), b.drop_first(), c.drop_first());
    }
}

pub proof fn lemma_bytes_lt_total(a: Seq<u8>, b: Seq<u8>)
    ensures
        a != b ==> bytes_lt(a, b) || bytes_lt(b, a),
    decreases a.len(),
{
    if a.len() == 0 && b.len() == 0 {
        assert(a =~= b);
    } else if a.len() > 0 && b.len() > 0 && a[0] == b[0] {
        lemma_bytes_lt_total(a.drop_first(), b.drop_first());
        if a.drop_first() == b.drop_first() {
            assert forall|i: int| 0 <= i < a.len() implies a[i] == b[i] by {
                if i > 0 {
                    assert(a[i] == a.drop_first()[i - 1]);
                    assert(b[i] == b.drop_first()[i - 1]);
                }
            }
            assert(a =~= b);
        }
    }
}

pub proof fn lemma_val_lt_irrefl(a: Val)
    ensures
        !val_asc_lt(a, a),
{
    match a {
        Val::Text(x) => lemma_bytes_lt_irrefl(x),
        _ => {},
    }
}

pub proof fn lemma_val_lt_trans(a: Val, b: Val, c: Val)
    ensures
        val_asc_lt(a, b) && val_asc_lt(b, c) ==> val_asc_lt(a, c),
{
    match (a, b, c) {
        (Val::Text(x), Val::Text(y), Val::Text(z)) => lemma_bytes_lt_trans(x, y, z),
        _ => {},
    }
}

pub proof fn lemma_val_lt_total(a: Val, b: Val)
    ensures
        a != b ==> val_asc_lt(a, b) || val_asc_lt(b, a),
{
    match (a, b) {
        (Val::Text(x), Val::Text(y)) => lemma_bytes_lt_total(x, y),
        _ => {},
    }
}

// -------------------------------------------------------------- MIN, MAX
/// `v` is a better MAX (`max`) or MIN than `m`.
pub open spec fn beats(v: Val, m: Val, max: bool) -> bool {
    (max && val_asc_lt(m, v)) || (!max && val_asc_lt(v, m))
}

/// The extreme of a non-empty sequence is one of its values, and no value
/// beats it.
pub proof fn lemma_extreme(vs: Seq<Val>, max: bool)
    requires
        vs.len() > 0,
    ensures
        vs.contains(extreme(vs, max)),
        forall|i: int| 0 <= i < vs.len() ==> !beats(#[trigger] vs[i], extreme(vs, max), max),
    decreases vs.len(),
{
    if vs.len() <= 1 {
        assert(vs[0] == extreme(vs, max));
        lemma_val_lt_irrefl(vs[0]);
    } else {
        let d = vs.drop_last();
        lemma_extreme(d, max);
        let m = extreme(d, max);
        let v = vs.last();
        lemma_val_lt_irrefl(v);
        lemma_val_lt_irrefl(m);
        assert forall|i: int| 0 <= i < vs.len() implies !beats(
            #[trigger] vs[i],
            extreme(vs, max),
            max,
        ) by {
            if i < vs.len() - 1 {
                assert(vs[i] == d[i]);
                lemma_val_lt_trans(vs[i], v, m);
                lemma_val_lt_trans(m, v, vs[i]);
            }
        }
        if beats(v, m, max) {
            assert(vs[vs.len() - 1] == v);
        } else {
            let k = choose|k: int| 0 <= k < d.len() && d[k] == m;
            assert(vs[k] == m);
        }
    }
}

/// MIN and MAX depend only on the bag of values.
pub proof fn lemma_extreme_bag(s: Seq<Val>, t: Seq<Val>, max: bool)
    requires
        bag_eq(s, t),
    ensures
        extreme(s, max) == extreme(t, max),
{
    lemma_bag_contains(s, t);
    if s.len() == 0 {
        assert(s =~= t);
    } else {
        lemma_extreme(s, max);
        lemma_extreme(t, max);
        let (x, y) = (extreme(s, max), extreme(t, max));
        assert(t.contains(x));
        assert(s.contains(y));
        let i = choose|i: int| 0 <= i < t.len() && t[i] == x;
        let j = choose|j: int| 0 <= j < s.len() && s[j] == y;
        assert(!beats(t[i], y, max));
        assert(!beats(s[j], x, max));
        lemma_val_lt_total(x, y);
    }
}

// ------------------------------------------------------------------- SUM
/// One step of `sum_ints`.
pub open spec fn add_int(o: Option<int>, v: Val) -> Option<int> {
    match (v, o) {
        (Val::Int(x), Some(s)) => Some(s + x),
        _ => None,
    }
}

pub proof fn lemma_sum_remove(s: Seq<Val>, j: int)
    requires
        0 <= j < s.len(),
    ensures
        sum_ints(s) == add_int(sum_ints(s.remove(j)), s[j]),
    decreases s.len(),
{
    if j == s.len() - 1 {
        assert(s.remove(j) =~= s.drop_last());
    } else {
        let d = s.drop_last();
        lemma_sum_remove(d, j);
        assert(d.remove(j) =~= s.remove(j).drop_last());
        assert(s.remove(j).last() == s.last());
        assert(d[j] == s[j]);
    }
}

/// SUM depends only on the bag of values.
pub proof fn lemma_sum_bag(s: Seq<Val>, t: Seq<Val>)
    requires
        bag_eq(s, t),
    ensures
        sum_ints(s) == sum_ints(t),
    decreases s.len(),
{
    lemma_bag_contains(s, t);
    if s.len() == 0 {
        assert(s =~= t);
    } else {
        let j = bag_find(s, t);
        lemma_sum_bag(s.drop_last(), t.remove(j));
        lemma_sum_remove(t, j);
    }
}

// ------------------------------------------------------------- aggregates
pub proof fn lemma_non_null_bag(s: Seq<Val>, t: Seq<Val>)
    requires
        bag_eq(s, t),
    ensures
        bag_eq(non_null(s), non_null(t)),
{
    lemma_bag_filter(s, t, |v: Val| !(v is Null));
}

/// An aggregate depends only on the bag of rows of its group.
pub proof fn lemma_agg_ev_bag(ag: Agg, s: Seq<Row>, t: Seq<Row>)
    requires
        bag_eq(s, t),
    ensures
        agg_ev(ag, s) == agg_ev(ag, t),
{
    let f = |row: Row| ev(ag.arg, row)->Val_0;
    lemma_bag_map(s, t, f);
    let (s0, t0) = (non_null(s.map_values(f)), non_null(t.map_values(f)));
    lemma_non_null_bag(s.map_values(f), t.map_values(f));
    lemma_bag_contains(s0, t0);
    lemma_dedup_bag(s0, t0);
    let sv = if ag.distinct {
        dedup(s0)
    } else {
        s0
    };
    let tv = if ag.distinct {
        dedup(t0)
    } else {
        t0
    };
    assert(bag_eq(sv, tv));
    lemma_bag_contains(sv, tv);
    lemma_bag_contains(s, t);
    lemma_sum_bag(sv, tv);
    lemma_extreme_bag(sv, tv, false);
    lemma_extreme_bag(sv, tv, true);
}

pub proof fn lemma_group_evs_bag(keys: Seq<Expr>, aggs: Seq<Agg>, s: Seq<Row>, t: Seq<Row>, k: Row)
    requires
        bag_eq(s, t),
    ensures
        group_evs(keys, aggs, s, k) == group_evs(keys, aggs, t, k),
{
    lemma_bag_filter(s, t, |row: Row| evs_vals(evs(keys, row)) == k);
    let (gs, gt) = (group_of(keys, s, k), group_of(keys, t, k));
    assert forall|j: int| 0 <= j < aggs.len() implies #[trigger] agg_ev(aggs[j], gs) == agg_ev(
        aggs[j],
        gt,
    ) by {
        lemma_agg_ev_bag(aggs[j], gs, gt);
    }
    assert(group_evs(keys, aggs, s, k) =~= group_evs(keys, aggs, t, k));
}

/// The group keys of equal bags are equal bags.
pub proof fn lemma_group_keys_bag(keys: Seq<Expr>, s: Seq<Row>, t: Seq<Row>)
    requires
        bag_eq(s, t),
    ensures
        bag_eq(group_keys(keys, s), group_keys(keys, t)),
{
    if keys.len() > 0 {
        let kf = |row: Row| evs_vals(evs(keys, row));
        lemma_bag_map(s, t, kf);
        lemma_bag_contains(s.map_values(kf), t.map_values(kf));
        lemma_dedup_bag(s.map_values(kf), t.map_values(kf));
    }
}

pub proof fn lemma_aggregate_congr(keys: Seq<Expr>, aggs: Seq<Agg>, a: Rel, b: Rel)
    requires
        same(a, b),
    ensures
        same(aggregate(keys, aggs, a), aggregate(keys, aggs, b)),
{
    lemma_errs_over_bag(
        a.good,
        b.good,
        |row: Row| evs_errs(evs(keys, row)).union(arg_errs(aggs, row)),
    );
    let (ga, gb) = (group_keys(keys, a.good), group_keys(keys, b.good));
    lemma_group_keys_bag(keys, a.good, b.good);
    let ea = |k: Row| evs_errs(group_evs(keys, aggs, a.good, k));
    let eb = |k: Row| evs_errs(group_evs(keys, aggs, b.good, k));
    let ha = |k: Row| k + evs_vals(group_evs(keys, aggs, a.good, k));
    let hb = |k: Row| k + evs_vals(group_evs(keys, aggs, b.good, k));
    assert forall|i: int| 0 <= i < ga.len() implies #[trigger] ea(ga[i]) == eb(ga[i]) by {
        lemma_group_evs_bag(keys, aggs, a.good, b.good, ga[i]);
    }
    assert forall|i: int| 0 <= i < ga.len() implies #[trigger] ha(ga[i]) == hb(ga[i]) by {
        lemma_group_evs_bag(keys, aggs, a.good, b.good, ga[i]);
    }
    lemma_errs_over_ext(ga, ea, eb);
    lemma_errs_over_bag(ga, gb, eb);
    assert(ga.map_values(ha) =~= ga.map_values(hb));
    lemma_bag_map(ga, gb, hb);
}

// ------------------------------------------------------------------ joins
/// The rows a join gives for one left row depend only on the bag of right
/// rows.
pub proof fn lemma_join_rows_bag(k: JoinKind, on: Expr, a: Row, r1: Rel, r2: Rel, width: nat)
    requires
        same(r1, r2),
    ensures
        bag_eq(join_rows(k, on, a, r1, width), join_rows(k, on, a, r2, width)),
{
    let m = |b: Row| holds(on, a + b) is Keep;
    lemma_bag_filter(r1.good, r2.good, m);
    lemma_bag_contains(r1.good.filter(m), r2.good.filter(m));
    lemma_bag_map(r1.good.filter(m), r2.good.filter(m), |b: Row| a + b);
    lemma_bag_contains(r1.good, r2.good);
    let u1 = exists|i: int| 0 <= i < r1.good.len() && #[trigger] holds(on, a + r1.good[i]) is Fail;
    let u2 = exists|i: int| 0 <= i < r2.good.len() && #[trigger] holds(on, a + r2.good[i]) is Fail;
    if u1 {
        let i = choose|i: int| 0 <= i < r1.good.len() && #[trigger] holds(on, a + r1.good[i]) is Fail;
        assert(r1.good.contains(r1.good[i]));
        let j = choose|j: int| 0 <= j < r2.good.len() && r2.good[j] == r1.good[i];
        assert(holds(on, a + r2.good[j]) is Fail);
    }
    if u2 {
        let i = choose|i: int| 0 <= i < r2.good.len() && #[trigger] holds(on, a + r2.good[i]) is Fail;
        assert(r2.good.contains(r2.good[i]));
        let j = choose|j: int| 0 <= j < r1.good.len() && r1.good[j] == r2.good[i];
        assert(holds(on, a + r1.good[j]) is Fail);
    }
    assert(u1 == u2);
}

pub proof fn lemma_join_congr(
    k: JoinKind,
    on: Expr,
    l1: Rel,
    l2: Rel,
    r1: Rel,
    r2: Rel,
    width: nat,
)
    requires
        same(l1, l2),
        same(r1, r2),
    ensures
        same(join(k, on, l1, r1, width), join(k, on, l2, r2, width)),
{
    let f1 = |a: Row| join_rows(k, on, a, r1, width);
    let f2 = |a: Row| join_rows(k, on, a, r2, width);
    assert forall|i: int| 0 <= i < l1.good.len() implies bag_eq(
        #[trigger] f1(l1.good[i]),
        f2(l1.good[i]),
    ) by {
        lemma_join_rows_bag(k, on, l1.good[i], r1, r2, width);
    }
    lemma_flat_map_pointwise(l1.good, f1, f2);
    lemma_bag_flat_map(l1.good, l2.good, f2);
    let e1 = |a: Row| errs_over(r1.good, |b: Row| out_errs(holds(on, a + b)));
    let e2 = |a: Row| errs_over(r2.good, |b: Row| out_errs(holds(on, a + b)));
    assert forall|i: int| 0 <= i < l1.good.len() implies #[trigger] e1(l1.good[i]) == e2(
        l1.good[i],
    ) by {
        let a = l1.good[i];
        lemma_errs_over_bag(r1.good, r2.good, |b: Row| out_errs(holds(on, a + b)));
    }
    lemma_errs_over_ext(l1.good, e1, e2);
    lemma_errs_over_bag(l1.good, l2.good, e2);
}

// ------------------------------------------------------------------ plans
pub open spec fn aggregate_of(keys: Seq<Expr>, aggs: Seq<Agg>, x: Plan) -> Plan {
    Plan::Aggregate(keys, aggs, Box::new(x))
}

pub open spec fn join_of(k: JoinKind, on: Expr, l: Plan, r: Plan) -> Plan {
    Plan::Join(k, on, Box::new(l), Box::new(r))
}

/// A rewrite below an aggregate or on either side of a join is a rewrite
/// of the whole. On the right of a join it must keep the width, which pads
/// a LEFT join's unmatched rows.
pub proof fn lemma_equiv_congr_agg(
    x: Plan,
    y: Plan,
    z: Plan,
    keys: Seq<Expr>,
    aggs: Seq<Agg>,
    k: JoinKind,
    on: Expr,
    w: Map<nat, nat>,
)
    ensures
        equiv(x, y, w) ==> equiv(aggregate_of(keys, aggs, x), aggregate_of(keys, aggs, y), w),
        equiv(x, y, w) ==> equiv(join_of(k, on, x, z), join_of(k, on, y, z), w),
        equiv(x, y, w) && arity(x, w) == arity(y, w) ==> equiv(
            join_of(k, on, z, x),
            join_of(k, on, z, y),
            w,
        ),
{
    if equiv(x, y, w) {
        assert forall|db: Db| db_wf(db) && db.widths == w implies #[trigger] same(
            meaning(aggregate_of(keys, aggs, x), db),
            meaning(aggregate_of(keys, aggs, y), db),
        ) by {
            lemma_aggregate_congr(keys, aggs, meaning(x, db), meaning(y, db));
        }
        assert forall|db: Db| db_wf(db) && db.widths == w implies #[trigger] same(
            meaning(join_of(k, on, x, z), db),
            meaning(join_of(k, on, y, z), db),
        ) by {
            let mz = meaning(z, db);
            lemma_join_congr(k, on, meaning(x, db), meaning(y, db), mz, mz, arity(z, w));
        }
        if arity(x, w) == arity(y, w) {
            assert forall|db: Db| db_wf(db) && db.widths == w implies #[trigger] same(
                meaning(join_of(k, on, z, x), db),
                meaning(join_of(k, on, z, y), db),
            ) by {
                let mz = meaning(z, db);
                lemma_join_congr(k, on, mz, mz, meaning(x, db), meaning(y, db), arity(x, w));
            }
        }
    }
}

} // verus!
