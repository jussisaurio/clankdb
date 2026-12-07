//! The aggregate node of a plan (DESIGN.md, Q2).
//!
//! `agg_rows` runs `LPlan::Aggregate` over its child's rows with the group
//! fold of the glue (`group_agg_rows`, in morsels), and `lemma_group_agg`
//! proves that the fold (`group_agg_spec`) refines the spec's `aggregate`:
//!
//! * a failed fold names an error of a row: of its keys or of an argument
//!   (SUM over a value that is not an integer is one), by
//!   `lemma_eval_list_refines` and `lemma_call_step_err`;
//! * a fold without an error has the keys `group_keys`, and each group's
//!   aggregate has folded the values of `group_of` (`lemma_fold`), which
//!   are, for DISTINCT, the non-NULL values each once (`lemma_seen_fold`);
//! * a fold counts, sums and takes the extreme as `agg_ev` does
//!   (`lemma_fold_stats`), so each finished aggregate refines it
//!   (`lemma_call_ev`).
//!
//! The fold counts at most one input per row, so a run of at most
//! `i64::MAX` rows never overflows a count; `agg_rows` returns
//! `OutOfMemory` for more.
use crate::agg::*;
use crate::expr::*;
use crate::group::*;
#[cfg(verus_keep_ghost)]
use crate::join::lemma_vv_deep;
use crate::lplan::*;
#[cfg(verus_keep_ghost)]
use crate::lrun::*;
#[cfg(verus_keep_ghost)]
use crate::lsort::lemma_val_lt_asc;
#[cfg(verus_keep_ghost)]
use crate::refine::*;
use crate::scalar::*;
#[cfg(verus_keep_ghost)]
use crate::select::*;
#[cfg(verus_keep_ghost)]
use clank_spec::bag::*;
#[cfg(verus_keep_ghost)]
use clank_spec::plan as sp;
use clank_spec::*;
use vstd::prelude::*;

verus! {

/// Aggregate `c` computes `ag` from argument `i`, the expression `e`: a
/// NULL literal for COUNT(*), which is never DISTINCT.
pub open spec fn call_of(c: AggCall, ag: sp::Agg, i: int, e: sp::Expr) -> bool {
    &&& fn_view(c.f) == ag.f
    &&& c.arg == Some(i as usize)
    &&& if ag.f is CountStar {
        !c.distinct && e == sp::Expr::Lit(Val::Null)
    } else {
        c.distinct == ag.distinct && e == ag.arg
    }
}

/// The fold `q` computes `aggs` grouped by its first `nkeys` arguments:
/// no WHERE, and aggregate `j` reads argument `nkeys + j`.
pub open spec fn agg_q(q: GroupQ, aggs: Seq<sp::Agg>) -> bool {
    &&& q.pred is None
    &&& 0 <= q.nkeys
    &&& q.cs.len() == aggs.len()
    &&& q.args.len() == q.nkeys + aggs.len()
    &&& q.args.len() <= usize::MAX
    &&& forall|j: int|
        0 <= j < aggs.len() ==> call_of(#[trigger] q.cs[j], aggs[j], q.nkeys + j, lower(q.args[q.nkeys + j]))
}

/// The key expressions of `q`.
pub open spec fn lk(q: GroupQ) -> Seq<sp::Expr> {
    lowers(q.args).take(q.nkeys)
}

/// The values `e` gives on `rows`.
pub open spec fn vals_of(e: sp::Expr, rows: Seq<sp::Row>) -> Seq<Val> {
    rows.map_values(|row: sp::Row| sp::ev(e, row)->Val_0)
}

/// The values aggregate `j` of `q` reads on `rows`.
pub open spec fn avals(q: GroupQ, j: int, rows: Seq<sp::Row>) -> Seq<Val> {
    vals_of(lower(q.args[q.nkeys + j]), rows)
}

/// The errors of one row: of its keys and of its arguments.
pub open spec fn row_errs(keys: Seq<sp::Expr>, aggs: Seq<sp::Agg>, row: sp::Row) -> ISet<sp::Fault> {
    sp::evs_errs(sp::evs(keys, row)).union(sp::arg_errs(aggs, row))
}

/// The fold has the spec's groups: its keys are `group_keys`, and each
/// group's aggregate `j` has folded the values of `group_of`.
pub open spec fn tbl_is(q: GroupQ, t: TblAbs, rows: Seq<sp::Row>) -> bool {
    &&& t.keys == sp::group_keys(lk(q), rows)
    &&& forall|k: sp::Row| #[trigger]
        t.keys.contains(k) ==> t.grp.dom().contains(k) && t.grp[k].len() == q.cs.len()
    &&& forall|k: sp::Row, j: int|
        t.keys.contains(k) && 0 <= j < q.cs.len() ==> seen_fold(
            q.cs[j],
            call_init(),
            avals(q, j, sp::group_of(lk(q), rows, k)),
        ) == Ok::<CallAbs, EvalError>(#[trigger] t.grp[k][j])
}

/// The values one aggregate's accumulator takes from `vs`: for DISTINCT,
/// the non-NULL ones, each once.
pub open spec fn taken(c: AggCall, vs: Seq<Val>) -> Seq<Val> {
    if c.distinct {
        sp::dedup(sp::non_null(vs))
    } else {
        vs
    }
}

// ---------------------------------------------------------------- sequences

proof fn lemma_non_null_push(s: Seq<Val>, v: Val)
    ensures
        sp::non_null(s.push(v)) == if v is Null {
            sp::non_null(s)
        } else {
            sp::non_null(s).push(v)
        },
{
    s.lemma_filter_push(v, |v: Val| !(v is Null));
}

/// `dedup` keeps exactly the elements.
proof fn lemma_dedup_contains<A>(s: Seq<A>, x: A)
    ensures
        sp::dedup(s).contains(x) <==> s.contains(x),
    decreases s.len(),
{
    if s.len() > 0 {
        let p = s.drop_last();
        let l = s.last();
        lemma_dedup_contains(p, x);
        assert(s =~= p.push(l));
        let d = sp::dedup(p);
        lemma_push_contains(p, l, x);
        lemma_push_contains(d, l, x);
        if x == l && d.contains(l) {
            lemma_dedup_contains(p, l);
        }
    }
}

/// The DISTINCT values have no NULL.
proof fn lemma_taken_non_null(c: AggCall, vs: Seq<Val>)
    requires
        c.distinct,
    ensures
        sp::non_null(taken(c, vs)) == taken(c, vs),
{
    let d = taken(c, vs);
    let nn = sp::non_null(vs);
    assert forall|i: int| 0 <= i < d.len() implies !(#[trigger] d[i] is Null) by {
        assert(d.contains(d[i]));
        lemma_dedup_contains(nn, d[i]);
        let j = choose|j: int| 0 <= j < nn.len() && nn[j] == d[i];
        broadcast use vstd::seq_lib::group_filter_ensures;

        assert(!(nn[j] is Null));
    }
    lemma_filter_all(d, |v: Val| !(v is Null));
}

// ---------------------------------------------------------------- one aggregate

/// A fold of one aggregate is its accumulator's fold over the values it
/// takes; a DISTINCT one has seen those values.
proof fn lemma_seen_fold(c: AggCall, vs: Seq<Val>)
    ensures
        seen_fold(c, call_init(), vs) == match agg_fold(c.f, taken(c, vs)) {
            Ok(s) => Ok(
                CallAbs {
                    st: s,
                    seen: if c.distinct {
                        taken(c, vs)
                    } else {
                        Seq::empty()
                    },
                },
            ),
            Err(e) => Err::<CallAbs, EvalError>(e),
        },
    decreases vs.len(),
{
    if vs.len() > 0 {
        let p = vs.drop_last();
        let v = vs.last();
        lemma_seen_fold(c, p);
        lemma_non_null_push(p, v);
        assert(vs =~= p.push(v));
        let d = taken(c, p);
        let dv = d.push(v);
        assert(dv.drop_last() =~= d);
        assert(dv.last() == v);
        assert(agg_fold(c.f, dv) == match agg_fold(c.f, d) {
            Ok(t) => agg_step(c.f, t, v),
            Err(e) => Err(e),
        });
        if c.distinct {
            if !(v is Null) {
                let n1 = sp::non_null(p).push(v);
                assert(n1.drop_last() =~= sp::non_null(p));
                assert(n1.last() == v);
                assert(sp::non_null(vs) == n1);
                assert(taken(c, vs) == if d.contains(v) {
                    d
                } else {
                    dv
                });
            } else {
                assert(taken(c, vs) == d);
            }
        } else {
            assert(taken(c, vs) == dv);
        }
    } else {
        assert(vs =~= Seq::<Val>::empty());
        assert(sp::non_null(vs) =~= Seq::<Val>::empty());
        assert(taken(c, vs) =~= Seq::<Val>::empty());
        assert(agg_fold(c.f, taken(c, vs)) == Ok::<AggAbs, EvalError>(agg_init()));
    }
}

/// What a fold that succeeds holds: the count (of every value for
/// COUNT(*), else of the non-NULL ones), and the sum and extreme of the
/// non-NULL values.
proof fn lemma_fold_stats(f: AggFn, vs: Seq<Val>)
    requires
        agg_fold(f, vs) is Ok,
    ensures
        ({
            let s = agg_fold(f, vs)->Ok_0;
            let nn = sp::non_null(vs);
            &&& f == AggFn::CountStar ==> s.n == vs.len()
            &&& f != AggFn::CountStar ==> s.n == nn.len()
            &&& f == AggFn::Sum ==> sp::sum_ints(nn) == Some(s.sum)
            &&& is_ext(f) ==> s.ext == if nn.len() == 0 {
                None::<Val>
            } else {
                Some(sp::extreme(nn, f == AggFn::Max))
            }
        }),
    decreases vs.len(),
{
    if vs.len() > 0 {
        let p = vs.drop_last();
        let v = vs.last();
        assert(vs =~= p.push(v));
        lemma_fold_stats(f, p);
        lemma_non_null_push(p, v);
        let np = sp::non_null(p);
        if !(v is Null) {
            assert(np.push(v).drop_last() =~= np);
            assert(np.push(v).last() == v);
            if np.len() > 0 {
                let m = sp::extreme(np, f == AggFn::Max);
                lemma_val_lt_asc(v, m);
                lemma_val_lt_asc(m, v);
            }
        }
    }
}

/// One finished aggregate refines the spec's value of it over its group.
proof fn lemma_call_ev(c: AggCall, ag: sp::Agg, i: int, e: sp::Expr, rows: Seq<sp::Row>)
    requires
        call_of(c, ag, i, e),
        rows.len() <= i64::MAX,
        seen_fold(c, call_init(), vals_of(e, rows)) is Ok,
    ensures
        ev_refines(agg_finish(c.f, seen_fold(c, call_init(), vals_of(e, rows))->Ok_0.st), sp::agg_ev(ag, rows)),
{
    let vs = vals_of(e, rows);
    lemma_seen_fold(c, vs);
    let d = taken(c, vs);
    let s = agg_fold(c.f, d)->Ok_0;
    lemma_fold_stats(c.f, d);
    lemma_fold_wf(c.f, d);
    if c.distinct {
        lemma_taken_non_null(c, vs);
    }
    if !(ag.f is CountStar) {
        assert(vs =~= rows.map_values(|row: sp::Row| sp::ev(ag.arg, row)->Val_0));
    }
}

/// A failed step of an aggregate within the capacity bound is SUM over a
/// value that is not NULL and not an integer.
proof fn lemma_call_step_err(c: AggCall, s: CallAbs, v: Val, m: int)
    requires
        call_inv(c, s, m),
        m < i64::MAX,
        call_step(c, s, v) is Err,
    ensures
        call_step(c, s, v) == Err::<CallAbs, EvalError>(EvalError::TypeMismatch),
        c.f == AggFn::Sum && !(v is Null) && !(v is Int),
{
}

/// A step of SUM that succeeds took a NULL or an integer.
proof fn lemma_call_step_ok(c: AggCall, s: CallAbs, v: Val, m: int)
    requires
        call_inv(c, s, m),
        call_step(c, s, v) is Ok,
        c.f == AggFn::Sum,
    ensures
        v is Null || v is Int,
{
    if c.distinct && !(v is Null) && s.seen.contains(v) {
        let i = choose|i: int| 0 <= i < s.seen.len() && s.seen[i] == v;
        assert(accepts(c.f, s.seen[i]));
    }
}

/// A failed step of a group fails at some aggregate.
proof fn lemma_grp_err(cs: Seq<AggCall>, g: Seq<CallAbs>, vs: Seq<Val>, k: int)
    requires
        grp_step(cs, g, vs, k) is Err,
    ensures
        exists|j: int|
            0 <= j < k && #[trigger] call_step(cs[j], g[j], call_arg(cs[j], vs)) == Err::<CallAbs, EvalError>(
                grp_step(cs, g, vs, k)->Err_0,
            ),
    decreases k,
{
    if grp_step(cs, g, vs, k - 1) is Err {
        lemma_grp_err(cs, g, vs, k - 1);
    } else {
        let j = k - 1;
        assert(call_step(cs[j], g[j], call_arg(cs[j], vs)) is Err);
    }
}

/// A failed finish of a group fails at some aggregate.
proof fn lemma_calls_err(cs: Seq<AggCall>, st: Seq<AggAbs>, k: int)
    requires
        calls_finish(cs, st, k) is Err,
    ensures
        exists|j: int|
            0 <= j < k && #[trigger] agg_finish(cs[j].f, st[j]) == Err::<Val, EvalError>(
                calls_finish(cs, st, k)->Err_0,
            ),
    decreases k,
{
    if calls_finish(cs, st, k - 1) is Err {
        lemma_calls_err(cs, st, k - 1);
    } else {
        let j = k - 1;
        assert(agg_finish(cs[j].f, st[j]) is Err);
    }
}

// ---------------------------------------------------------------- the fold

/// No row yet.
proof fn lemma_fold_init(q: GroupQ, aggs: Seq<sp::Agg>)
    requires
        agg_q(q, aggs),
    ensures
        tbl_is(q, tbl_init(q), Seq::empty()),
{
    let t = tbl_init(q);
    let rows = Seq::<sp::Row>::empty();
    assert(lk(q).len() == q.nkeys);
    if q.nkeys == 0 {
        assert forall|k: sp::Row| #[trigger] t.keys.contains(k) implies k == Seq::<Val>::empty() by {
            let i = choose|i: int| 0 <= i < t.keys.len() && t.keys[i] == k;
        }
    } else {
        assert(rows.map_values(|row: sp::Row| sp::evs_vals(sp::evs(lk(q), row))) =~= Seq::<sp::Row>::empty());
        assert(t.keys =~= Seq::<sp::Row>::empty());
    }
    assert forall|k: sp::Row, j: int| t.keys.contains(k) && 0 <= j < q.cs.len() implies seen_fold(
        q.cs[j],
        call_init(),
        avals(q, j, sp::group_of(lk(q), rows, k)),
    ) == Ok::<CallAbs, EvalError>(#[trigger] t.grp[k][j]) by {
        assert(sp::group_of(lk(q), rows, k) =~= rows);
        assert(avals(q, j, rows) =~= Seq::<Val>::empty());
    }
}

/// The key of a row whose arguments evaluate is the first `nkeys` of
/// them.
proof fn lemma_row_key(q: GroupQ, aggs: Seq<sp::Agg>, row: sp::Row, vs: Seq<Val>)
    requires
        agg_q(q, aggs),
        sp::proj_ok(lowers(q.args))(row),
        vs == sp::proj_row(lowers(q.args))(row),
    ensures
        vs.take(q.nkeys) == sp::evs_vals(sp::evs(lk(q), row)),
        forall|j: int| 0 <= j < q.cs.len() ==> #[trigger] call_arg(q.cs[j], vs) == sp::ev(lower(q.args[q.nkeys + j]), row)->Val_0,
        forall|f: sp::Fault| !(#[trigger] sp::evs_errs(sp::evs(lk(q), row)).contains(f)),
        forall|j: int|
            0 <= j < aggs.len() ==> #[trigger] sp::ev(lower(q.args[q.nkeys + j]), row) == sp::Ev::Val(
                call_arg(q.cs[j], vs),
            ),
{
    let les = lowers(q.args);
    let v = sp::evs(les, row);
    let kv = sp::evs(lk(q), row);
    assert(sp::evs_vals(kv) =~= vs.take(q.nkeys));
    assert forall|j: int| 0 <= j < q.cs.len() implies #[trigger] call_arg(q.cs[j], vs) == sp::ev(
        lower(q.args[q.nkeys + j]),
        row,
    )->Val_0 by {
        assert(call_of(q.cs[j], aggs[j], q.nkeys + j, lower(q.args[q.nkeys + j])));
        assert(v[q.nkeys + j] == sp::ev(les[q.nkeys + j], row));
    }
    assert forall|j: int| 0 <= j < aggs.len() implies #[trigger] sp::ev(lower(q.args[q.nkeys + j]), row)
        == sp::Ev::Val(call_arg(q.cs[j], vs)) by {
        assert(call_of(q.cs[j], aggs[j], q.nkeys + j, lower(q.args[q.nkeys + j])));
        assert(v[q.nkeys + j] is Val);
        assert(v[q.nkeys + j] == sp::ev(les[q.nkeys + j], row));
    }
    assert forall|f: sp::Fault| !(#[trigger] sp::evs_errs(kv).contains(f)) by {
        if sp::evs_errs(kv).contains(f) {
            let i = choose|i: int| 0 <= i < kv.len() && sp::errs_of(#[trigger] kv[i]).contains(f);
            assert(v[i] is Val);
        }
    }
}

/// A row whose arguments fail fails with an error of its keys or of an
/// argument.
proof fn lemma_row_eval_err(q: GroupQ, aggs: Seq<sp::Agg>, row: sp::Row, e: EvalError)
    requires
        agg_q(q, aggs),
        names(e, sp::proj_errs(lowers(q.args))(row)),
    ensures
        names(e, row_errs(lk(q), aggs, row)),
{
    let les = lowers(q.args);
    let v = sp::evs(les, row);
    let f = fault_of(e)->Some_0;
    let i = choose|i: int| 0 <= i < v.len() && #[trigger] sp::errs_of(v[i]).contains(f);
    if i < q.nkeys {
        let kv = sp::evs(lk(q), row);
        assert(kv[i] == v[i]);
        assert(sp::evs_errs(kv).contains(f));
    } else {
        let j = i - q.nkeys;
        assert(call_of(q.cs[j], aggs[j], q.nkeys + j, lower(q.args[q.nkeys + j])));
        assert(v[i] == sp::ev(les[i], row));
        assert(sp::agg_errs(aggs[j], row).contains(f));
        assert(sp::arg_errs(aggs, row).contains(f));
    }
}

/// Group `k` over `rows ++ [row]`.
proof fn lemma_group_of_push(keys: Seq<sp::Expr>, rows: Seq<sp::Row>, row: sp::Row, k: sp::Row)
    ensures
        sp::group_of(keys, rows.push(row), k) == if sp::evs_vals(sp::evs(keys, row)) == k {
            sp::group_of(keys, rows, k).push(row)
        } else {
            sp::group_of(keys, rows, k)
        },
{
    rows.lemma_filter_push(row, |row: sp::Row| sp::evs_vals(sp::evs(keys, row)) == k);
}

/// A key that no row has has no rows.
proof fn lemma_group_of_new(q: GroupQ, rows: Seq<sp::Row>, k: sp::Row)
    requires
        !sp::group_keys(lk(q), rows).contains(k),
        lk(q).len() > 0,
    ensures
        sp::group_of(lk(q), rows, k).len() == 0,
{
    let kf = |row: sp::Row| sp::evs_vals(sp::evs(lk(q), row));
    let ks = rows.map_values(kf);
    lemma_dedup_contains(ks, k);
    let pred = |row: sp::Row| sp::evs_vals(sp::evs(lk(q), row)) == k;
    assert forall|i: int| 0 <= i < rows.len() implies !pred(#[trigger] rows[i]) by {
        assert(ks[i] == kf(rows[i]));
    }
    rows.lemma_all_neg_filter_empty(pred);
}

/// `g` is group `k`'s aggregates after `rows`.
pub open spec fn grp_is(q: GroupQ, g: Seq<CallAbs>, rows: Seq<sp::Row>, k: sp::Row) -> bool {
    &&& g.len() == q.cs.len()
    &&& forall|j: int|
        0 <= j < q.cs.len() ==> seen_fold(q.cs[j], call_init(), avals(q, j, sp::group_of(lk(q), rows, k)))
            == Ok::<CallAbs, EvalError>(#[trigger] g[j])
}

/// The aggregates the fold has for a row's key, new or not.
proof fn lemma_tbl_get(q: GroupQ, aggs: Seq<sp::Agg>, u: TblAbs, p: Seq<sp::Row>, key: sp::Row)
    requires
        agg_q(q, aggs),
        tbl_is(q, u, p),
        tbl_wf(q, u, p.len() as int),
        key.len() == q.nkeys,
    ensures
        grp_is(q, tbl_get(q.cs, u, key), p, key),
        grp_inv(q.cs, tbl_get(q.cs, u, key), p.len() as int),
{
    let cs = q.cs;
    let g0 = tbl_get(cs, u, key);
    let m = p.len() as int;
    assert(lk(q).len() == q.nkeys);
    if !u.grp.dom().contains(key) {
        assert forall|i: int| 0 <= i < cs.len() implies call_inv(cs[i], #[trigger] g0[i], m) by {}
    }
    if !u.keys.contains(key) {
        if q.nkeys == 0 {
            assert(key =~= Seq::<Val>::empty());
            assert(u.keys[0] == key);
        }
        lemma_group_of_new(q, p, key);
        assert forall|j: int| 0 <= j < cs.len() implies seen_fold(
            cs[j],
            call_init(),
            avals(q, j, sp::group_of(lk(q), p, key)),
        ) == Ok::<CallAbs, EvalError>(#[trigger] g0[j]) by {
            assert(avals(q, j, sp::group_of(lk(q), p, key)) =~= Seq::<Val>::empty());
        }
    } else {
        assert forall|j: int| 0 <= j < cs.len() implies seen_fold(
            cs[j],
            call_init(),
            avals(q, j, sp::group_of(lk(q), p, key)),
        ) == Ok::<CallAbs, EvalError>(#[trigger] g0[j]) by {
            assert(u.grp[key][j] == g0[j]);
        }
    }
}

/// The keys after one more row.
proof fn lemma_fold_keys(q: GroupQ, u: TblAbs, p: Seq<sp::Row>, row: sp::Row)
    requires
        0 <= q.nkeys <= q.args.len(),
        u.keys == sp::group_keys(lk(q), p),
    ensures
        push_key(u.keys, sp::evs_vals(sp::evs(lk(q), row))) == sp::group_keys(lk(q), p.push(row)),
{
    let keys = lk(q);
    let key = sp::evs_vals(sp::evs(keys, row));
    let rows = p.push(row);
    if q.nkeys > 0 {
        let kf = |row: sp::Row| sp::evs_vals(sp::evs(keys, row));
        assert(rows.map_values(kf).drop_last() =~= p.map_values(kf));
        assert(rows.map_values(kf).last() == key);
    } else {
        assert(keys.len() == 0);
        assert(key =~= Seq::<Val>::empty());
        assert(u.keys[0] == key);
    }
}

/// The groups after one more row, whose key's aggregates `g` took it.
proof fn lemma_fold_groups(q: GroupQ, u: TblAbs, p: Seq<sp::Row>, row: sp::Row, vs: Seq<Val>, g: Seq<CallAbs>)
    requires
        0 <= q.nkeys <= q.args.len(),
        tbl_is(q, u, p),
        grp_is(q, tbl_get(q.cs, u, sp::evs_vals(sp::evs(lk(q), row))), p, sp::evs_vals(sp::evs(lk(q), row))),
        g.len() == q.cs.len(),
        forall|j: int|
            0 <= j < q.cs.len() ==> call_step(
                q.cs[j],
                tbl_get(q.cs, u, sp::evs_vals(sp::evs(lk(q), row)))[j],
                call_arg(q.cs[j], vs),
            ) == Ok::<CallAbs, EvalError>(#[trigger] g[j]),
        forall|j: int|
            0 <= j < q.cs.len() ==> #[trigger] call_arg(q.cs[j], vs) == sp::ev(lower(q.args[q.nkeys + j]), row)->Val_0,
    ensures
        ({
            let key = sp::evs_vals(sp::evs(lk(q), row));
            tbl_is(q, TblAbs { keys: push_key(u.keys, key), grp: u.grp.insert(key, g) }, p.push(row))
        }),
{
    let cs = q.cs;
    let keys = lk(q);
    let key = sp::evs_vals(sp::evs(keys, row));
    let rows = p.push(row);
    let g0 = tbl_get(cs, u, key);
    let t = TblAbs { keys: push_key(u.keys, key), grp: u.grp.insert(key, g) };
    lemma_fold_keys(q, u, p, row);
    assert forall|k: sp::Row| #[trigger] t.keys.contains(k) implies t.grp.dom().contains(k) && t.grp[k].len()
        == cs.len() by {
        lemma_push_contains(u.keys, key, k);
    }
    assert forall|k: sp::Row, j: int| t.keys.contains(k) && 0 <= j < cs.len() implies seen_fold(
        cs[j],
        call_init(),
        avals(q, j, sp::group_of(keys, rows, k)),
    ) == Ok::<CallAbs, EvalError>(#[trigger] t.grp[k][j]) by {
        lemma_push_contains(u.keys, key, k);
        lemma_group_of_push(keys, p, row, k);
        if k == key {
            let gp = sp::group_of(keys, p, key);
            let e = lower(q.args[q.nkeys + j]);
            let v0 = vals_of(e, gp);
            assert(vals_of(e, gp.push(row)) =~= v0.push(sp::ev(e, row)->Val_0));
            assert(v0.push(sp::ev(e, row)->Val_0).drop_last() =~= v0);
            assert(seen_fold(cs[j], call_init(), v0) == Ok::<CallAbs, EvalError>(g0[j]));
            assert(call_step(cs[j], g0[j], call_arg(cs[j], vs)) == Ok::<CallAbs, EvalError>(g[j]));
        } else {
            assert(t.grp[k] == u.grp[k]);
        }
    }
}

/// A row whose aggregates all took their values has no error.
proof fn lemma_row_no_errs(
    q: GroupQ,
    aggs: Seq<sp::Agg>,
    row: sp::Row,
    vs: Seq<Val>,
    g0: Seq<CallAbs>,
    g: Seq<CallAbs>,
    m: int,
)
    requires
        agg_q(q, aggs),
        grp_inv(q.cs, g0, m),
        forall|f: sp::Fault| !(#[trigger] sp::evs_errs(sp::evs(lk(q), row)).contains(f)),
        forall|j: int|
            0 <= j < aggs.len() ==> #[trigger] sp::ev(lower(q.args[q.nkeys + j]), row) == sp::Ev::Val(
                call_arg(q.cs[j], vs),
            ),
        forall|j: int|
            0 <= j < q.cs.len() ==> call_step(q.cs[j], g0[j], call_arg(q.cs[j], vs)) == Ok::<CallAbs, EvalError>(
                #[trigger] g[j],
            ),
    ensures
        forall|f: sp::Fault| !(#[trigger] row_errs(lk(q), aggs, row).contains(f)),
{
    let cs = q.cs;
    assert forall|f: sp::Fault| !(#[trigger] row_errs(lk(q), aggs, row).contains(f)) by {
        if sp::arg_errs(aggs, row).contains(f) {
            let j = choose|j: int| 0 <= j < aggs.len() && #[trigger] sp::agg_errs(aggs[j], row).contains(f);
            assert(call_of(cs[j], aggs[j], q.nkeys + j, lower(q.args[q.nkeys + j])));
            assert(sp::ev(lower(q.args[q.nkeys + j]), row) == sp::Ev::Val(call_arg(cs[j], vs)));
            assert(call_step(cs[j], g0[j], call_arg(cs[j], vs)) == Ok::<CallAbs, EvalError>(g[j]));
            if aggs[j].f is Sum {
                lemma_call_step_ok(cs[j], g0[j], call_arg(cs[j], vs), m);
            }
        }
    }
}

/// One more row: an error of the row, or a fold that still has the spec's
/// groups.
proof fn lemma_fold_row(q: GroupQ, aggs: Seq<sp::Agg>, u: TblAbs, p: Seq<sp::Row>, row: sp::Row)
    requires
        agg_q(q, aggs),
        tbl_is(q, u, p),
        tbl_wf(q, u, p.len() as int),
        p.len() < i64::MAX,
    ensures
        match tbl_row(q, u, row) {
            Err(e) => names(e, row_errs(lk(q), aggs, row)),
            Ok(t) => tbl_is(q, t, p.push(row)) && forall|f: sp::Fault|
                !(#[trigger] row_errs(lk(q), aggs, row).contains(f)),
        },
{
    let cs = q.cs;
    let m = p.len() as int;
    lemma_eval_list_refines(q.args, row);
    match eval_list(q.args, row) {
        Err(e) => {
            lemma_row_eval_err(q, aggs, row, e);
        },
        Ok(vs) => {
            lemma_row_key(q, aggs, row, vs);
            let key = vs.take(q.nkeys);
            assert(lk(q).len() == q.nkeys);
            assert(key.len() == q.nkeys);
            let g0 = tbl_get(cs, u, key);
            lemma_tbl_get(q, aggs, u, p, key);
            lemma_grp_step_shape(cs, g0, vs, cs.len() as int);
            match grp_step(cs, g0, vs, cs.len() as int) {
                Err(e) => {
                    lemma_grp_err(cs, g0, vs, cs.len() as int);
                    let j = choose|j: int|
                        0 <= j < cs.len() && #[trigger] call_step(cs[j], g0[j], call_arg(cs[j], vs)) == Err::<
                            CallAbs,
                            EvalError,
                        >(e);
                    lemma_call_step_err(cs[j], g0[j], call_arg(cs[j], vs), m);
                    assert(call_of(cs[j], aggs[j], q.nkeys + j, lower(q.args[q.nkeys + j])));
                    assert(sp::agg_errs(aggs[j], row).contains(sp::Fault::TypeMismatch));
                    assert(sp::arg_errs(aggs, row).contains(sp::Fault::TypeMismatch));
                },
                Ok(g) => {
                    lemma_row_no_errs(q, aggs, row, vs, g0, g, m);
                    lemma_fold_groups(q, u, p, row, vs, g);
                },
            }
        },
    }
}

/// The fold over `rows`: an error of a row, or the spec's groups and no
/// row with an error.
proof fn lemma_fold(q: GroupQ, aggs: Seq<sp::Agg>, rows: Seq<sp::Row>)
    requires
        agg_q(q, aggs),
        rows.len() <= i64::MAX,
    ensures
        match tbl_rows_from(q, tbl_init(q), rows) {
            Err(e) => exists|i: int| 0 <= i < rows.len() && names(e, #[trigger] row_errs(lk(q), aggs, rows[i])),
            Ok(t) => tbl_is(q, t, rows) && forall|i: int, f: sp::Fault|
                0 <= i < rows.len() ==> !(#[trigger] row_errs(lk(q), aggs, rows[i]).contains(f)),
        },
    decreases rows.len(),
{
    if rows.len() == 0 {
        lemma_fold_init(q, aggs);
        assert(rows =~= Seq::<sp::Row>::empty());
    } else {
        let p = rows.drop_last();
        let row = rows.last();
        assert(rows =~= p.push(row));
        lemma_fold(q, aggs, p);
        if let Ok(u) = tbl_rows_from(q, tbl_init(q), p) {
            lemma_tbl_init_wf(q);
            lemma_tbl_rows_wf(q, tbl_init(q), p, 0);
            lemma_fold_row(q, aggs, u, p, row);
            if tbl_row(q, u, row) is Ok {
                assert forall|i: int, f: sp::Fault| 0 <= i < rows.len() implies !(#[trigger] row_errs(
                    lk(q),
                    aggs,
                    rows[i],
                ).contains(f)) by {
                    if i < p.len() {
                        assert(rows[i] == p[i]);
                    } else {
                        assert(rows[i] == row);
                    }
                }
            } else {
                assert(rows[rows.len() - 1] == row);
                assert(names(tbl_row(q, u, row)->Err_0, row_errs(lk(q), aggs, rows[rows.len() - 1])));
            }
        } else {
            let e = tbl_rows_from(q, tbl_init(q), p)->Err_0;
            let i = choose|i: int| 0 <= i < p.len() && names(e, #[trigger] row_errs(lk(q), aggs, p[i]));
            assert(rows[i] == p[i]);
            assert(names(e, row_errs(lk(q), aggs, rows[i])));
        }
    }
}

// ---------------------------------------------------------------- finishing

/// A group's finished aggregates refine the spec's values over the group.
proof fn lemma_grp_ev(q: GroupQ, aggs: Seq<sp::Agg>, rows: Seq<sp::Row>, t: TblAbs, k: sp::Row)
    requires
        agg_q(q, aggs),
        rows.len() <= i64::MAX,
        tbl_is(q, t, rows),
        t.keys.contains(k),
    ensures
        ({
            let ge = sp::group_evs(lk(q), aggs, rows, k);
            match grp_finish(q.cs, t.grp[k]) {
                Err(e) => names(e, sp::evs_errs(ge)),
                Ok(o) => sp::evs_ok(ge) && o == sp::evs_vals(ge),
            }
        }),
{
    let cs = q.cs;
    let g = t.grp[k];
    let st = g.map_values(|c: CallAbs| c.st);
    let gr = sp::group_of(lk(q), rows, k);
    let ge = sp::group_evs(lk(q), aggs, rows, k);
    gr.lemma_filter_len(|row: sp::Row| sp::evs_vals(sp::evs(lk(q), row)) == k);
    assert forall|j: int| 0 <= j < cs.len() implies ev_refines(#[trigger] agg_finish(cs[j].f, st[j]), ge[j]) by {
        let e = lower(q.args[q.nkeys + j]);
        assert(call_of(cs[j], aggs[j], q.nkeys + j, e));
        assert(t.grp[k][j] == g[j]);
        lemma_call_ev(cs[j], aggs[j], q.nkeys + j, e, gr);
    }
    match grp_finish(cs, g) {
        Err(e) => {
            lemma_calls_err(cs, st, cs.len() as int);
            let j = choose|j: int| 0 <= j < cs.len() && #[trigger] agg_finish(cs[j].f, st[j]) == Err::<Val, EvalError>(e);
            assert(sp::errs_of(ge[j]).contains(fault_of(e)->Some_0));
        },
        Ok(o) => {
            lemma_calls_finish_shape(cs, st, cs.len() as int);
            assert(sp::evs_ok(ge)) by {
                assert forall|j: int| 0 <= j < ge.len() implies #[trigger] ge[j] is Val by {
                    assert(agg_finish(cs[j].f, st[j]) == Ok::<Val, EvalError>(o[j]));
                    assert(ev_refines(agg_finish(cs[j].f, st[j]), ge[j]));
                }
            }
            assert forall|j: int| 0 <= j < ge.len() implies #[trigger] o[j] == sp::evs_vals(ge)[j] by {
                assert(agg_finish(cs[j].f, st[j]) == Ok::<Val, EvalError>(o[j]));
                assert(ev_refines(agg_finish(cs[j].f, st[j]), ge[j]));
            }
            assert(o =~= sp::evs_vals(ge));
        },
    }
}

/// Finishing the first `k` groups.
proof fn lemma_finish(q: GroupQ, aggs: Seq<sp::Agg>, rows: Seq<sp::Row>, t: TblAbs, k: int)
    requires
        agg_q(q, aggs),
        rows.len() <= i64::MAX,
        tbl_is(q, t, rows),
        0 <= k <= t.keys.len(),
    ensures
        match tbl_finish(q.cs, t, k) {
            Err(e) => exists|i: int|
                0 <= i < k && names(e, sp::evs_errs(#[trigger] sp::group_evs(lk(q), aggs, rows, t.keys[i]))),
            Ok(out) => out.len() == k && forall|i: int|
                0 <= i < k ==> sp::evs_ok(#[trigger] sp::group_evs(lk(q), aggs, rows, t.keys[i])) && out[i]
                    == t.keys[i] + sp::evs_vals(sp::group_evs(lk(q), aggs, rows, t.keys[i])),
        },
    decreases k,
{
    if k > 0 {
        lemma_finish(q, aggs, rows, t, k - 1);
        assert(t.keys.contains(t.keys[k - 1]));
        lemma_grp_ev(q, aggs, rows, t, t.keys[k - 1]);
    }
}

/// THE AGGREGATE THEOREM: the group fold over `rows` refines the spec's
/// aggregate of them.
pub proof fn lemma_group_agg(q: GroupQ, aggs: Seq<sp::Agg>, rows: Seq<sp::Row>)
    requires
        agg_q(q, aggs),
        rows.len() <= i64::MAX,
    ensures
        rel_ok(group_agg_spec(q, rows), sp::aggregate(lk(q), aggs, whole(rows))),
{
    let keys = lk(q);
    let a = sp::aggregate(keys, aggs, whole(rows));
    let fe = |row: sp::Row| sp::evs_errs(sp::evs(keys, row)).union(sp::arg_errs(aggs, row));
    let in_errs = ISet::<sp::Fault>::empty().union(sp::errs_over(rows, fe));
    lemma_fold(q, aggs, rows);
    match tbl_rows_from(q, tbl_init(q), rows) {
        Err(e) => {
            let i = choose|i: int| 0 <= i < rows.len() && names(e, #[trigger] row_errs(keys, aggs, rows[i]));
            assert(fe(rows[i]) == row_errs(keys, aggs, rows[i]));
            assert(in_errs.contains(fault_of(e)->Some_0));
        },
        Ok(t) => {
            assert(in_errs =~= ISet::<sp::Fault>::empty()) by {
                assert forall|f: sp::Fault| !in_errs.contains(f) by {
                    if in_errs.contains(f) {
                        let i = choose|i: int| 0 <= i < rows.len() && #[trigger] fe(rows[i]).contains(f);
                        assert(fe(rows[i]) == row_errs(keys, aggs, rows[i]));
                    }
                }
            }
            let groups = sp::group_keys(keys, rows);
            let ge = |k: sp::Row| sp::evs_errs(sp::group_evs(keys, aggs, rows, k));
            let ge_all = sp::errs_over(groups, ge);
            lemma_finish(q, aggs, rows, t, t.keys.len() as int);
            match tbl_finish(q.cs, t, t.keys.len() as int) {
                Err(e) => {
                    let i = choose|i: int|
                        0 <= i < t.keys.len() && names(e, sp::evs_errs(#[trigger] sp::group_evs(keys, aggs, rows, t.keys[i])));
                    assert(ge(groups[i]).contains(fault_of(e)->Some_0));
                    assert(ge_all.contains(fault_of(e)->Some_0));
                },
                Ok(out) => {
                    assert(ge_all =~= ISet::<sp::Fault>::empty()) by {
                        assert forall|f: sp::Fault| !ge_all.contains(f) by {
                            if ge_all.contains(f) {
                                let i = choose|i: int| 0 <= i < groups.len() && #[trigger] ge(groups[i]).contains(f);
                                let gv = sp::group_evs(keys, aggs, rows, t.keys[i]);
                                assert(sp::evs_ok(gv));
                                let j = choose|j: int| 0 <= j < gv.len() && sp::errs_of(#[trigger] gv[j]).contains(f);
                                assert(gv[j] is Val);
                            }
                        }
                    }
                    let h = |k: sp::Row| k + sp::evs_vals(sp::group_evs(keys, aggs, rows, k));
                    assert(out =~= groups.map_values(h));
                    assert(a.errs =~= ISet::<sp::Fault>::empty());
                },
            }
        },
    }
}

// ---------------------------------------------------------------- exec

/// Rows per morsel of the fold.
const MORSEL: usize = 4096;

/// The fold of an aggregate node: no WHERE; the arguments are the keys,
/// then one per aggregate (a NULL literal for COUNT(*)), and aggregate `j`
/// reads argument `keys.len() + j`.
fn agg_plan(keys: &Vec<Expr>, aggs: &Vec<LAgg>) -> (r: Option<GroupAgg>)
    ensures
        r matches Some(g) ==> g.wf() && agg_q(g.q(), aggs_view(aggs@)) && lk(g.q()) == lowers(keys@),
{
    let nk = keys.len();
    if aggs.len() > usize::MAX - nk {
        return None;
    }
    let mut args: Vec<Expr> = Vec::new();
    let mut i: usize = 0;
    while i < nk
        invariant
            nk == keys@.len(),
            i <= nk,
            args@.len() == i,
            forall|x: int| 0 <= x < i ==> lower(#[trigger] args@[x]) == lower(keys@[x]),
        decreases nk - i,
    {
        args.push(copy_expr(&keys[i]));
        i += 1;
    }
    let mut calls: Vec<AggCall> = Vec::new();
    let mut j: usize = 0;
    while j < aggs.len()
        invariant
            nk == keys@.len(),
            aggs@.len() <= usize::MAX - nk,
            j <= aggs@.len(),
            args@.len() == nk + j,
            calls@.len() == j,
            forall|x: int| 0 <= x < nk ==> lower(#[trigger] args@[x]) == lower(keys@[x]),
            forall|x: int|
                0 <= x < j ==> call_of(
                    #[trigger] calls@[x],
                    agg_view(aggs@[x]),
                    nk + x,
                    lower(args@[nk + x]),
                ),
        decreases aggs@.len() - j,
    {
        let a = &aggs[j];
        let star = match a.f {
            AggFn::CountStar => true,
            _ => false,
        };
        let e = if star {
            Expr::Lit(Value::Null)
        } else {
            copy_expr(&a.arg)
        };
        args.push(e);
        calls.push(AggCall { f: a.f, arg: Some(nk + j), distinct: !star && a.distinct });
        j += 1;
    }
    let g = GroupAgg { pred: None, args, nkeys: nk, calls };
    proof {
        assert(lk(g.q()) =~= lowers(keys@));
        assert forall|x: int| 0 <= x < g.calls@.len() implies call_wf(#[trigger] g.calls@[x], g.args@.len() as int) by {
            assert(call_of(g.calls@[x], agg_view(aggs@[x]), nk + x, lower(g.args@[nk + x])));
        }
        assert forall|x: int| 0 <= x < aggs@.len() implies call_of(
            #[trigger] g.q().cs[x],
            aggs_view(aggs@)[x],
            g.q().nkeys + x,
            lower(g.q().args[g.q().nkeys + x]),
        ) by {
            assert(call_of(g.calls@[x], agg_view(aggs@[x]), nk + x, lower(g.args@[nk + x])));
        }
    }
    Some(g)
}

/// An aggregate node over the rows `xs`, with the fold of the glue.
pub fn agg_rows(keys: &Vec<Expr>, aggs: &Vec<LAgg>, xs: &Vec<Vec<Value>>) -> (r: Result<
    Vec<Vec<Value>>,
    EvalError,
>)
    ensures
        rel_ok(rows_view(r), sp::aggregate(lowers(keys@), aggs_view(aggs@), whole(xs.deep_view()))),
{
    // The fold counts at most one input per row, so no count overflows.
    if xs.len() as u64 > i64::MAX as u64 {
        return Err(EvalError::OutOfMemory);
    }
    let plan = match agg_plan(keys, aggs) {
        Some(p) => p,
        None => {
            return Err(EvalError::OutOfMemory);
        },
    };
    let r = group_agg_rows(xs.as_slice(), &plan, MORSEL);
    proof {
        assert forall|i: int| 0 <= i < xs@.len() implies #[trigger] vals_rows(xs@)[i] == xs.deep_view()[i] by {
            lemma_vv_deep(xs@[i]);
        }
        assert(vals_rows(xs@) =~= xs.deep_view());
        lemma_group_agg(plan.q(), aggs_view(aggs@), xs.deep_view());
    }
    r
}

} // verus!
