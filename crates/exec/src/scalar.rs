//! Aggregation without GROUP BY.
//!
//! * `scalar_agg_spec` IS the semantics: a left fold over the scanned rows
//!   (WHERE, then the argument list left to right, then every aggregate in
//!   order; the first error in row order wins), then every aggregate is
//!   finished left to right.
//! * `lemma_scalar_columns`: when it succeeds, output `i` is exactly
//!   `agg_spec(f_i, column_i)`, the aggregate of its argument over the rows
//!   that pass WHERE.
//! * `lemma_scalar_merge`: folding `r1 ++ r2` equals merging the folds of
//!   `r1` and `r2` (errors included), within the capacity bound.
//! * `scalar_agg_leaves` / `scalar_agg_rows`: the morsel-parallel driver,
//!   proven equal to the sequential fold. Morsels run through `par_map`.
use crate::agg::*;
use crate::expr::*;
use crate::par::*;
use crate::select::*;
use clank_spec::*;
use clank_store::*;
use vstd::prelude::*;

verus! {

/// One aggregate: its function and the position of its argument in the
/// argument list (`None` for COUNT(*)).
#[derive(Clone, Copy)]
pub struct AggCall {
    pub f: AggFn,
    pub arg: Option<usize>,
}

/// `SELECT f1(..), f2(..), .. FROM .. WHERE pred` without GROUP BY. The
/// argument expressions are evaluated once per row, left to right, into a
/// buffer that the calls index into.
pub struct ScalarAgg {
    pub pred: Option<Expr>,
    pub args: Vec<Expr>,
    pub calls: Vec<AggCall>,
}

pub ghost struct AggQ {
    pub pred: Option<Expr>,
    pub args: Seq<Expr>,
    pub cs: Seq<AggCall>,
}

pub open spec fn call_wf(c: AggCall, nargs: int) -> bool {
    match c.arg {
        Some(k) => k < nargs,
        None => true,
    }
}

impl ScalarAgg {
    pub open spec fn q(&self) -> AggQ {
        AggQ { pred: self.pred, args: self.args@, cs: self.calls@ }
    }

    pub open spec fn wf(&self) -> bool {
        forall|i: int| 0 <= i < self.calls@.len() ==> call_wf(#[trigger] self.calls@[i], self.args@.len() as int)
    }
}

// ===================================================================
// Semantics
// ===================================================================

/// The value aggregate `c` sees in a row whose arguments evaluated to `vs`.
pub open spec fn call_arg(c: AggCall, vs: Seq<Val>) -> Val {
    match c.arg {
        Some(k) => vs[k as int],
        None => Val::Null,
    }
}

/// Feed one row to aggregates `0..k`, in order; the first error wins.
pub open spec fn calls_step(cs: Seq<AggCall>, st: Seq<AggAbs>, vs: Seq<Val>, k: int) -> Result<
    Seq<AggAbs>,
    EvalError,
>
    decreases k,
{
    if k <= 0 {
        Ok(Seq::empty())
    } else {
        match calls_step(cs, st, vs, k - 1) {
            Err(e) => Err(e),
            Ok(p) => match agg_step(cs[k - 1].f, st[k - 1], call_arg(cs[k - 1], vs)) {
                Err(e) => Err(e),
                Ok(s) => Ok(p.push(s)),
            },
        }
    }
}

/// One row: WHERE (only TRUE keeps it), the arguments, then the aggregates.
pub open spec fn agg_row(q: AggQ, st: Seq<AggAbs>, row: Seq<Val>) -> Result<Seq<AggAbs>, EvalError> {
    match pred_holds(q.pred, row) {
        Err(e) => Err(e),
        Ok(false) => Ok(st),
        Ok(true) => match eval_list(q.args, row) {
            Err(e) => Err(e),
            Ok(vs) => calls_step(q.cs, st, vs, q.cs.len() as int),
        },
    }
}

/// Left fold of `agg_row` from `st`; the first error (in row order) wins.
pub open spec fn agg_rows_from(q: AggQ, st: Seq<AggAbs>, rows: Seq<Seq<Val>>) -> Result<
    Seq<AggAbs>,
    EvalError,
>
    decreases rows.len(),
{
    if rows.len() == 0 {
        Ok(st)
    } else {
        match agg_rows_from(q, st, rows.drop_last()) {
            Err(e) => Err(e),
            Ok(t) => agg_row(q, t, rows.last()),
        }
    }
}

pub open spec fn calls_init(cs: Seq<AggCall>) -> Seq<AggAbs> {
    Seq::new(cs.len(), |i: int| agg_init())
}

/// Finish aggregates `0..k`, in order; the first error wins.
pub open spec fn calls_finish(cs: Seq<AggCall>, st: Seq<AggAbs>, k: int) -> Result<Seq<Val>, EvalError>
    decreases k,
{
    if k <= 0 {
        Ok(Seq::empty())
    } else {
        match calls_finish(cs, st, k - 1) {
            Err(e) => Err(e),
            Ok(p) => match agg_finish(cs[k - 1].f, st[k - 1]) {
                Err(e) => Err(e),
                Ok(v) => Ok(p.push(v)),
            },
        }
    }
}

/// THE semantics of an aggregation without GROUP BY over `rows`.
pub open spec fn scalar_agg_spec(q: AggQ, rows: Seq<Seq<Val>>) -> Result<Seq<Val>, EvalError> {
    match agg_rows_from(q, calls_init(q.cs), rows) {
        Err(e) => Err(e),
        Ok(st) => calls_finish(q.cs, st, q.cs.len() as int),
    }
}

/// The input of aggregate `c`: its argument in every row that passes WHERE.
pub open spec fn call_vals(q: AggQ, c: AggCall, rows: Seq<Seq<Val>>) -> Seq<Val>
    decreases rows.len(),
{
    if rows.len() == 0 {
        Seq::empty()
    } else {
        let p = call_vals(q, c, rows.drop_last());
        match (pred_holds(q.pred, rows.last()), eval_list(q.args, rows.last())) {
            (Ok(true), Ok(vs)) => p.push(call_arg(c, vs)),
            _ => p,
        }
    }
}

pub open spec fn calls_merged(cs: Seq<AggCall>, a: Seq<AggAbs>, b: Seq<AggAbs>) -> Seq<AggAbs> {
    Seq::new(cs.len(), |i: int| agg_merge(cs[i].f, a[i], b[i])->Ok_0)
}

pub open spec fn st_wf(cs: Seq<AggCall>, st: Seq<AggAbs>) -> bool {
    &&& st.len() == cs.len()
    &&& forall|i: int| 0 <= i < cs.len() ==> agg_wf(cs[i].f, #[trigger] st[i])
}

// ===================================================================
// Theorems
// ===================================================================

/// A successful step of aggregates `0..k` is the pointwise step.
proof fn lemma_calls_step_shape(cs: Seq<AggCall>, st: Seq<AggAbs>, vs: Seq<Val>, k: int)
    requires
        0 <= k,
    ensures
        calls_step(cs, st, vs, k) is Ok ==> ({
            let r = calls_step(cs, st, vs, k)->Ok_0;
            &&& r.len() == k
            &&& forall|i: int|
                0 <= i < k ==> agg_step(cs[i].f, st[i], call_arg(cs[i], vs)) == Ok::<
                    AggAbs,
                    EvalError,
                >(#[trigger] r[i])
        }),
    decreases k,
{
    if k > 0 {
        lemma_calls_step_shape(cs, st, vs, k - 1);
    }
}

proof fn lemma_calls_step_err(cs: Seq<AggCall>, st: Seq<AggAbs>, vs: Seq<Val>, j: int, k: int)
    requires
        0 <= j <= k,
        calls_step(cs, st, vs, j) is Err,
    ensures
        calls_step(cs, st, vs, k) == calls_step(cs, st, vs, j),
    decreases k - j,
{
    if k > j {
        lemma_calls_step_err(cs, st, vs, j, k - 1);
    }
}

proof fn lemma_calls_finish_shape(cs: Seq<AggCall>, st: Seq<AggAbs>, k: int)
    requires
        0 <= k,
    ensures
        calls_finish(cs, st, k) is Ok ==> ({
            let r = calls_finish(cs, st, k)->Ok_0;
            &&& r.len() == k
            &&& forall|i: int|
                0 <= i < k ==> agg_finish(cs[i].f, st[i]) == Ok::<Val, EvalError>(#[trigger] r[i])
        }),
    decreases k,
{
    if k > 0 {
        lemma_calls_finish_shape(cs, st, k - 1);
    }
}

proof fn lemma_calls_finish_err(cs: Seq<AggCall>, st: Seq<AggAbs>, j: int, k: int)
    requires
        0 <= j <= k,
        calls_finish(cs, st, j) is Err,
    ensures
        calls_finish(cs, st, k) == calls_finish(cs, st, j),
    decreases k - j,
{
    if k > j {
        lemma_calls_finish_err(cs, st, j, k - 1);
    }
}

/// Stepping merged states equals merging stepped states (errors included).
proof fn lemma_calls_step_merge(
    cs: Seq<AggCall>,
    a: Seq<AggAbs>,
    s: Seq<AggAbs>,
    t: Seq<AggAbs>,
    vs: Seq<Val>,
    k: int,
)
    requires
        0 <= k <= cs.len(),
        forall|i: int|
            0 <= i < k ==> {
                &&& agg_wf(cs[i].f, #[trigger] a[i])
                &&& agg_wf(cs[i].f, s[i])
                &&& a[i].n + s[i].n + 1 <= i64::MAX
                &&& t[i] == agg_merge(cs[i].f, a[i], s[i])->Ok_0
            },
    ensures
        calls_step(cs, s, vs, k) is Ok ==> {
            &&& calls_step(cs, t, vs, k) is Ok
            &&& forall|i: int|
                0 <= i < k ==> #[trigger] calls_step(cs, t, vs, k)->Ok_0[i] == agg_merge(
                    cs[i].f,
                    a[i],
                    calls_step(cs, s, vs, k)->Ok_0[i],
                )->Ok_0
        },
        calls_step(cs, s, vs, k) is Err ==> calls_step(cs, t, vs, k) == calls_step(cs, s, vs, k),
    decreases k,
{
    lemma_calls_step_shape(cs, s, vs, k);
    lemma_calls_step_shape(cs, t, vs, k);
    if k > 0 {
        lemma_calls_step_merge(cs, a, s, t, vs, k - 1);
        lemma_calls_step_shape(cs, s, vs, k - 1);
        lemma_calls_step_shape(cs, t, vs, k - 1);
        let j = k - 1;
        assert(agg_wf(cs[j].f, a[j]));
        lemma_step_merge(cs[j].f, a[j], s[j], call_arg(cs[j], vs));
        if calls_step(cs, s, vs, k) is Ok {
            let rs = calls_step(cs, s, vs, k)->Ok_0;
            let rt = calls_step(cs, t, vs, k)->Ok_0;
            assert forall|i: int| 0 <= i < k implies #[trigger] rt[i] == agg_merge(
                cs[i].f,
                a[i],
                rs[i],
            )->Ok_0 by {
                if i < j {
                    assert(rs[i] == calls_step(cs, s, vs, j)->Ok_0[i]);
                    assert(rt[i] == calls_step(cs, t, vs, j)->Ok_0[i]);
                }
            }
        }
    }
}

/// Every state the fold reaches is well formed, and counts at most one more
/// input per row.
pub proof fn lemma_rows_wf(q: AggQ, st: Seq<AggAbs>, rows: Seq<Seq<Val>>)
    requires
        st_wf(q.cs, st),
    ensures
        agg_rows_from(q, st, rows) is Ok ==> {
            let r = agg_rows_from(q, st, rows)->Ok_0;
            &&& st_wf(q.cs, r)
            &&& forall|i: int| 0 <= i < q.cs.len() ==> #[trigger] r[i].n <= st[i].n + rows.len()
        },
    decreases rows.len(),
{
    if rows.len() > 0 {
        let p = rows.drop_last();
        lemma_rows_wf(q, st, p);
        if let Ok(t) = agg_rows_from(q, st, p) {
            if let Ok(true) = pred_holds(q.pred, rows.last()) {
                if let Ok(vs) = eval_list(q.args, rows.last()) {
                    let k = q.cs.len() as int;
                    lemma_calls_step_shape(q.cs, t, vs, k);
                    if let Ok(r) = calls_step(q.cs, t, vs, k) {
                        assert forall|i: int| 0 <= i < k implies agg_wf(q.cs[i].f, #[trigger] r[i])
                            && r[i].n <= st[i].n + rows.len() by {
                            assert(agg_wf(q.cs[i].f, t[i]));
                            lemma_step_wf(q.cs[i].f, t[i], call_arg(q.cs[i], vs));
                        }
                    }
                }
            }
        }
    }
}

proof fn lemma_init_wf(cs: Seq<AggCall>)
    ensures
        st_wf(cs, calls_init(cs)),
        forall|i: int| 0 <= i < cs.len() ==> #[trigger] calls_init(cs)[i].n == 0,
{
}

/// Folding from a reachable state `a` equals merging `a` with the fold from
/// the initial states; an error is the same error.
proof fn lemma_rows_merge(q: AggQ, a: Seq<AggAbs>, rows: Seq<Seq<Val>>)
    requires
        st_wf(q.cs, a),
        forall|i: int| 0 <= i < q.cs.len() ==> #[trigger] a[i].n + rows.len() <= i64::MAX,
    ensures
        agg_rows_from(q, calls_init(q.cs), rows) is Ok ==> agg_rows_from(q, a, rows) == Ok::<
            Seq<AggAbs>,
            EvalError,
        >(calls_merged(q.cs, a, agg_rows_from(q, calls_init(q.cs), rows)->Ok_0)),
        agg_rows_from(q, calls_init(q.cs), rows) is Err ==> agg_rows_from(q, a, rows)
            == agg_rows_from(q, calls_init(q.cs), rows),
    decreases rows.len(),
{
    let cs = q.cs;
    let init = calls_init(cs);
    lemma_init_wf(cs);
    if rows.len() == 0 {
        assert forall|i: int| 0 <= i < cs.len() implies #[trigger] calls_merged(cs, a, init)[i]
            == a[i] by {
            lemma_merge_init(cs[i].f, a[i]);
        }
        assert(calls_merged(cs, a, init) =~= a);
    } else {
        let p = rows.drop_last();
        let row = rows.last();
        lemma_rows_merge(q, a, p);
        lemma_rows_wf(q, init, p);
        if let Ok(s) = agg_rows_from(q, init, p) {
            let t = calls_merged(cs, a, s);
            assert(agg_rows_from(q, a, p) == Ok::<Seq<AggAbs>, EvalError>(t));
            if let Ok(true) = pred_holds(q.pred, row) {
                if let Ok(vs) = eval_list(q.args, row) {
                    let k = cs.len() as int;
                    assert forall|i: int| 0 <= i < k implies {
                        &&& agg_wf(cs[i].f, #[trigger] a[i])
                        &&& agg_wf(cs[i].f, s[i])
                        &&& a[i].n + s[i].n + 1 <= i64::MAX
                        &&& t[i] == agg_merge(cs[i].f, a[i], s[i])->Ok_0
                    } by {
                        assert(s[i].n <= init[i].n + p.len());
                    }
                    lemma_calls_step_merge(cs, a, s, t, vs, k);
                    lemma_calls_step_shape(cs, s, vs, k);
                    lemma_calls_step_shape(cs, t, vs, k);
                    if let Ok(s2) = calls_step(cs, s, vs, k) {
                        let t2 = calls_step(cs, t, vs, k)->Ok_0;
                        assert(t2 =~= calls_merged(cs, a, s2));
                    }
                }
            }
        }
    }
}

/// Folding `r1 ++ r2` continues the fold of `r1` with `r2`.
pub proof fn lemma_rows_concat(q: AggQ, st: Seq<AggAbs>, r1: Seq<Seq<Val>>, r2: Seq<Seq<Val>>)
    ensures
        agg_rows_from(q, st, r1 + r2) == match agg_rows_from(q, st, r1) {
            Err(e) => Err(e),
            Ok(t) => agg_rows_from(q, t, r2),
        },
    decreases r2.len(),
{
    if r2.len() == 0 {
        assert(r1 + r2 =~= r1);
    } else {
        lemma_rows_concat(q, st, r1, r2.drop_last());
        assert((r1 + r2).drop_last() =~= r1 + r2.drop_last());
        assert((r1 + r2).last() == r2.last());
    }
}

/// THE MORSEL THEOREM: within the capacity bound, the fold of `r1 ++ r2` is
/// the merge of the folds of `r1` and `r2`; if either fails, the first
/// failure (in row order) is the result.
pub proof fn lemma_scalar_merge(q: AggQ, r1: Seq<Seq<Val>>, r2: Seq<Seq<Val>>)
    requires
        r1.len() + r2.len() <= i64::MAX,
    ensures
        ({
            let init = calls_init(q.cs);
            match (agg_rows_from(q, init, r1), agg_rows_from(q, init, r2)) {
                (Err(e), _) => agg_rows_from(q, init, r1 + r2) == Err::<Seq<AggAbs>, EvalError>(e),
                (Ok(a), Err(e)) => agg_rows_from(q, init, r1 + r2) == Err::<Seq<AggAbs>, EvalError>(
                    e,
                ),
                (Ok(a), Ok(b)) => {
                    &&& agg_rows_from(q, init, r1 + r2) == Ok::<Seq<AggAbs>, EvalError>(
                        calls_merged(q.cs, a, b),
                    )
                    &&& st_wf(q.cs, a)
                    &&& st_wf(q.cs, b)
                    &&& forall|i: int|
                        0 <= i < q.cs.len() ==> #[trigger] a[i].n + b[i].n <= r1.len() + r2.len()
                },
            }
        }),
{
    let init = calls_init(q.cs);
    lemma_init_wf(q.cs);
    lemma_rows_concat(q, init, r1, r2);
    lemma_rows_wf(q, init, r1);
    lemma_rows_wf(q, init, r2);
    if let Ok(a) = agg_rows_from(q, init, r1) {
        assert forall|i: int| 0 <= i < q.cs.len() implies #[trigger] a[i].n + r2.len()
            <= i64::MAX by {
            assert(a[i].n <= init[i].n + r1.len());
        }
        lemma_rows_merge(q, a, r2);
        if let Ok(b) = agg_rows_from(q, init, r2) {
            assert forall|i: int| 0 <= i < q.cs.len() implies #[trigger] a[i].n + b[i].n
                <= r1.len() + r2.len() by {
                assert(a[i].n <= init[i].n + r1.len());
                assert(b[i].n <= init[i].n + r2.len());
            }
        }
    }
}

/// THE COLUMN THEOREM (state form): when the fold succeeds, aggregate `i`'s
/// state is the fold of `agg_step` over its own input column.
pub proof fn lemma_scalar_columns(q: AggQ, rows: Seq<Seq<Val>>)
    ensures
        agg_rows_from(q, calls_init(q.cs), rows) is Ok ==> {
            let st = agg_rows_from(q, calls_init(q.cs), rows)->Ok_0;
            &&& st.len() == q.cs.len()
            &&& forall|i: int|
                0 <= i < q.cs.len() ==> agg_fold(q.cs[i].f, call_vals(q, q.cs[i], rows)) == Ok::<
                    AggAbs,
                    EvalError,
                >(#[trigger] st[i])
        },
    decreases rows.len(),
{
    let cs = q.cs;
    let init = calls_init(cs);
    if rows.len() > 0 {
        let p = rows.drop_last();
        let row = rows.last();
        lemma_scalar_columns(q, p);
        if let Ok(t) = agg_rows_from(q, init, p) {
            if let Ok(true) = pred_holds(q.pred, row) {
                if let Ok(vs) = eval_list(q.args, row) {
                    let k = cs.len() as int;
                    lemma_calls_step_shape(cs, t, vs, k);
                    if let Ok(r) = calls_step(cs, t, vs, k) {
                        assert forall|i: int| 0 <= i < k implies agg_fold(
                            cs[i].f,
                            call_vals(q, cs[i], rows),
                        ) == Ok::<AggAbs, EvalError>(#[trigger] r[i]) by {
                            let c = call_vals(q, cs[i], rows);
                            assert(c.drop_last() =~= call_vals(q, cs[i], p));
                        }
                    }
                }
            }
        }
    }
}

/// THE COLUMN THEOREM: a successful aggregation outputs, for every
/// aggregate, `agg_spec` of its input column.
pub proof fn lemma_scalar_spec_columns(q: AggQ, rows: Seq<Seq<Val>>)
    ensures
        scalar_agg_spec(q, rows) is Ok ==> {
            let out = scalar_agg_spec(q, rows)->Ok_0;
            &&& out.len() == q.cs.len()
            &&& forall|i: int|
                0 <= i < q.cs.len() ==> agg_spec(q.cs[i].f, call_vals(q, q.cs[i], rows)) == Ok::<
                    Val,
                    EvalError,
                >(#[trigger] out[i])
        },
{
    lemma_scalar_columns(q, rows);
    if let Ok(st) = agg_rows_from(q, calls_init(q.cs), rows) {
        lemma_calls_finish_shape(q.cs, st, q.cs.len() as int);
    }
}

// ===================================================================
// Rows of the two kinds of source
// ===================================================================

pub open spec fn ents_rows(es: Seq<Entry>) -> Seq<Seq<Val>> {
    es.map_values(|e: Entry| e.1)
}

/// The rows of a scan, in order.
pub open spec fn leaf_rows(s: Seq<LeafSlice>) -> Seq<Seq<Val>> {
    ents_rows(slices_entries(s))
}

/// Materialized rows.
pub open spec fn vals_rows(rows: Seq<Vec<Value>>) -> Seq<Seq<Val>> {
    rows.map_values(|r: Vec<Value>| values_view(r@))
}

proof fn lemma_ents_rows_concat(a: Seq<Entry>, b: Seq<Entry>)
    ensures
        ents_rows(a + b) == ents_rows(a) + ents_rows(b),
{
    assert(ents_rows(a + b) =~= ents_rows(a) + ents_rows(b));
}

proof fn lemma_leaf_rows_concat(a: Seq<LeafSlice>, b: Seq<LeafSlice>)
    ensures
        leaf_rows(a + b) == leaf_rows(a) + leaf_rows(b),
{
    lemma_slices_entries_concat(a, b);
    lemma_ents_rows_concat(slices_entries(a), slices_entries(b));
}

/// The scan seen from slice `si`, row `j`: everything before, then the rest.
proof fn lemma_leaf_rows_at(s: Seq<LeafSlice>, si: int, j: int)
    requires
        0 <= si < s.len(),
        s[si].start <= j <= s[si].end <= s[si].leaf.entries().len(),
    ensures
        leaf_rows(s.take(si + 1)) == leaf_rows(s.take(si)) + ents_rows(s[si].entries()),
        leaf_rows(s) == (leaf_rows(s.take(si)) + ents_rows(
            s[si].leaf.entries().subrange(s[si].start as int, j),
        )) + (ents_rows(s[si].leaf.entries().subrange(j, s[si].end as int)) + leaf_rows(
            s.skip(si + 1),
        )),
{
    let t = s.take(si + 1);
    assert(t.drop_last() =~= s.take(si));
    assert(t.last() == s[si]);
    lemma_ents_rows_concat(slices_entries(s.take(si)), s[si].entries());
    assert(t + s.skip(si + 1) =~= s);
    lemma_leaf_rows_concat(t, s.skip(si + 1));
    let es = s[si].leaf.entries();
    let (lo, hi) = (s[si].start as int, s[si].end as int);
    assert(es.subrange(lo, hi) =~= es.subrange(lo, j) + es.subrange(j, hi));
    lemma_ents_rows_concat(es.subrange(lo, j), es.subrange(j, hi));
    let x = leaf_rows(s.take(si));
    let y = ents_rows(es.subrange(lo, j));
    let z = ents_rows(es.subrange(j, hi));
    let w = leaf_rows(s.skip(si + 1));
    assert((x + (y + z)) + w =~= (x + y) + (z + w));
}

// ===================================================================
// Executable accumulator vectors
// ===================================================================

pub open spec fn accs_abs(v: Seq<Acc>) -> Seq<AggAbs> {
    v.map_values(|a: Acc| a.abs())
}

pub open spec fn accs_ok(cs: Seq<AggCall>, v: Seq<Acc>) -> bool {
    &&& v.len() == cs.len()
    &&& forall|i: int| 0 <= i < v.len() ==> (#[trigger] v[i]).inv() && v[i].func() == cs[i].f
}

proof fn lemma_accs_wf(cs: Seq<AggCall>, v: Seq<Acc>)
    requires
        accs_ok(cs, v),
    ensures
        st_wf(cs, accs_abs(v)),
{
    assert forall|i: int| 0 <= i < cs.len() implies agg_wf(cs[i].f, #[trigger] accs_abs(v)[i]) by {
        v[i].lemma_inv();
    }
}

/// Fresh accumulators, one per call.
pub fn new_accs(plan: &ScalarAgg) -> (r: Vec<Acc>)
    ensures
        accs_ok(plan.calls@, r@),
        accs_abs(r@) == calls_init(plan.calls@),
{
    let mut r: Vec<Acc> = Vec::with_capacity(plan.calls.len());
    let mut i: usize = 0;
    while i < plan.calls.len()
        invariant
            i <= plan.calls@.len(),
            r@.len() == i,
            forall|j: int|
                0 <= j < i ==> (#[trigger] r@[j]).inv() && r@[j].func() == plan.calls@[j].f
                    && r@[j].abs() == agg_init(),
        decreases plan.calls.len() - i,
    {
        r.push(Acc::new(plan.calls[i].f));
        i += 1;
    }
    assert(accs_abs(r@) =~= calls_init(plan.calls@));
    r
}

/// Finish every accumulator, left to right.
pub fn finish_all(plan: &ScalarAgg, accs: &Vec<Acc>) -> (r: Result<Vec<Value>, EvalError>)
    requires
        accs_ok(plan.calls@, accs@),
    ensures
        row_result_view(r) == calls_finish(plan.calls@, accs_abs(accs@), plan.calls@.len() as int),
{
    let ghost cs = plan.calls@;
    let ghost st = accs_abs(accs@);
    let mut out: Vec<Value> = Vec::with_capacity(plan.calls.len());
    let mut i: usize = 0;
    assert(out.deep_view() =~= Seq::<Val>::empty());
    while i < accs.len()
        invariant
            i <= accs@.len(),
            cs == plan.calls@,
            accs_ok(cs, accs@),
            st == accs_abs(accs@),
            calls_finish(cs, st, i as int) == Ok::<Seq<Val>, EvalError>(out.deep_view()),
        decreases accs.len() - i,
    {
        match accs[i].finish() {
            Ok(v) => {
                let ghost old_out = out.deep_view();
                out.push(v);
                assert(out.deep_view() =~= old_out.push(v@));
            },
            Err(e) => {
                proof {
                    assert(st[i as int] == accs@[i as int].abs());
                    assert(accs@[i as int].func() == cs[i as int].f);
                    assert(agg_finish(cs[i as int].f, st[i as int]) == Err::<Val, EvalError>(e));
                    assert(calls_finish(cs, st, i + 1) == Err::<Seq<Val>, EvalError>(e));
                    lemma_calls_finish_err(cs, st, i + 1, cs.len() as int);
                }
                return Err(e);
            },
        }
        i += 1;
    }
    Ok(out)
}

// ===================================================================
// One row, one scan
// ===================================================================

/// Fold one row into the accumulators. `buf` is scratch space for the
/// argument values, reused across rows.
fn agg_row_exec<R: RowView>(plan: &ScalarAgg, accs: &mut Vec<Acc>, row: &R, buf: &mut Vec<Value>) -> (r:
    Result<(), EvalError>)
    requires
        plan.wf(),
        row.wf(),
        accs_ok(plan.calls@, old(accs)@),
    ensures
        match agg_row(plan.q(), accs_abs(old(accs)@), row.row()) {
            Ok(s) => r is Ok && accs_ok(plan.calls@, final(accs)@) && accs_abs(final(accs)@) == s,
            Err(e) => r == Err::<(), EvalError>(e),
        },
{
    match pred_exec(&plan.pred, row) {
        Err(e) => {
            return Err(e);
        },
        Ok(false) => {
            return Ok(());
        },
        Ok(true) => {},
    }
    buf.clear();
    let mut k: usize = 0;
    assert(plan.args@.take(0) =~= Seq::<Expr>::empty());
    assert(buf.deep_view() =~= Seq::<Val>::empty());
    while k < plan.args.len()
        invariant
            k <= plan.args@.len(),
            row.wf(),
            plan.wf(),
            accs@ == old(accs)@,
            accs_ok(plan.calls@, accs@),
            pred_holds(plan.pred, row.row()) == Ok::<bool, EvalError>(true),
            buf@.len() == k,
            eval_list(plan.args@.take(k as int), row.row()) == Ok::<Seq<Val>, EvalError>(
                buf.deep_view(),
            ),
        decreases plan.args.len() - k,
    {
        assert(plan.args@.take(k + 1).drop_last() =~= plan.args@.take(k as int));
        assert(plan.args@.take(k + 1).last() == plan.args@[k as int]);
        match eval_in(&plan.args[k], row) {
            Ok(v) => {
                let ghost old_buf = buf.deep_view();
                buf.push(to_value(v));
                assert(buf.deep_view() =~= old_buf.push(v@));
            },
            Err(x) => {
                proof {
                    assert(eval(plan.args@[k as int], row.row()) == Err::<Val, EvalError>(x));
                    assert(eval_list(plan.args@.take(k + 1), row.row()) == Err::<Seq<Val>, EvalError>(x));
                    lemma_eval_list_err_extends(plan.args@, k + 1, row.row());
                }
                return Err(x);
            },
        }
        k += 1;
    }
    assert(plan.args@.take(k as int) =~= plan.args@);
    let ghost vs = buf.deep_view();
    let ghost st0 = accs_abs(accs@);
    let ghost cs = plan.calls@;
    let mut i: usize = 0;
    assert(accs_abs(accs@).take(0) =~= Seq::<AggAbs>::empty());
    while i < plan.calls.len()
        invariant
            plan.wf(),
            i <= cs.len(),
            cs == plan.calls@,
            vs == buf.deep_view(),
            buf@.len() == plan.args@.len(),
            st0 == accs_abs(old(accs)@),
            st0.len() == cs.len(),
            pred_holds(plan.pred, row.row()) == Ok::<bool, EvalError>(true),
            eval_list(plan.args@, row.row()) == Ok::<Seq<Val>, EvalError>(vs),
            accs_ok(cs, accs@),
            forall|j: int| i <= j < cs.len() ==> #[trigger] accs_abs(accs@)[j] == st0[j],
            calls_step(cs, st0, vs, i as int) == Ok::<Seq<AggAbs>, EvalError>(
                accs_abs(accs@).take(i as int),
            ),
        decreases cs.len() - i,
    {
        let c = plan.calls[i];
        assert(call_wf(cs[i as int], plan.args@.len() as int));
        assert(c == cs[i as int]);
        let null = Value::Null;
        let v: &Value = match c.arg {
            Some(k) => {
                assert(buf.deep_view()[k as int] == buf@[k as int]@);
                &buf[k]
            },
            None => &null,
        };
        assert(v@ == call_arg(cs[i as int], vs));
        let ghost before = accs@;
        assert(accs_abs(before)[i as int] == st0[i as int]);
        assert(before[i as int].abs() == st0[i as int]);
        assert(before[i as int].func() == cs[i as int].f);
        match accs[i].update(v) {
            Ok(()) => {
                assert(accs@ == before.update(i as int, accs@[i as int]));
                assert(accs_abs(accs@).take(i + 1) =~= accs_abs(before).take(i as int).push(
                    accs_abs(accs@)[i as int],
                ));
                assert forall|j: int| i + 1 <= j < cs.len() implies #[trigger] accs_abs(accs@)[j]
                    == st0[j] by {
                    assert(accs_abs(before)[j] == st0[j]);
                }
            },
            Err(e) => {
                proof {
                    assert(agg_step(cs[i as int].f, st0[i as int], call_arg(cs[i as int], vs))
                        == Err::<AggAbs, EvalError>(e));
                    assert(calls_step(cs, st0, vs, i + 1) == Err::<Seq<AggAbs>, EvalError>(e));
                    lemma_calls_step_err(cs, st0, vs, i + 1, cs.len() as int);
                }
                return Err(e);
            },
        }
        i += 1;
    }
    assert(accs_abs(accs@).take(cs.len() as int) =~= accs_abs(accs@));
    Ok(())
}

/// Fold the rows of a scan into the accumulators.
pub fn agg_scan_leaves(slices: &[LeafSlice], plan: &ScalarAgg, accs: &mut Vec<Acc>, buf: &mut Vec<Value>) -> (r:
    Result<(), EvalError>)
    requires
        forall|i: int| 0 <= i < slices@.len() ==> (#[trigger] slices@[i]).wf(),
        plan.wf(),
        accs_ok(plan.calls@, old(accs)@),
    ensures
        match agg_rows_from(plan.q(), accs_abs(old(accs)@), leaf_rows(slices@)) {
            Ok(s) => r is Ok && accs_ok(plan.calls@, final(accs)@) && accs_abs(final(accs)@) == s,
            Err(e) => r == Err::<(), EvalError>(e),
        },
{
    let ghost q = plan.q();
    let ghost st0 = accs_abs(accs@);
    let mut si: usize = 0;
    assert(slices@.take(0) =~= Seq::<LeafSlice>::empty());
    assert(leaf_rows(slices@.take(0)) =~= Seq::<Seq<Val>>::empty());
    while si < slices.len()
        invariant
            si <= slices@.len(),
            forall|i: int| 0 <= i < slices@.len() ==> (#[trigger] slices@[i]).wf(),
            plan.wf(),
            q == plan.q(),
            st0 == accs_abs(old(accs)@),
            accs_ok(plan.calls@, accs@),
            agg_rows_from(q, st0, leaf_rows(slices@.take(si as int))) == Ok::<
                Seq<AggAbs>,
                EvalError,
            >(accs_abs(accs@)),
        decreases slices.len() - si,
    {
        let s = &slices[si];
        let leaf: &Leaf = &s.leaf;
        let end = s.end;
        let mut j = s.start;
        let ghost pre = leaf_rows(slices@.take(si as int));
        let ghost es = leaf.entries();
        assert(es.subrange(s.start as int, s.start as int) =~= Seq::<Entry>::empty());
        assert(pre + ents_rows(es.subrange(s.start as int, s.start as int)) =~= pre);
        while j < end
            invariant
                si < slices@.len(),
                forall|i: int| 0 <= i < slices@.len() ==> (#[trigger] slices@[i]).wf(),
                plan.wf(),
                q == plan.q(),
                s == slices@[si as int],
                leaf == &*s.leaf,
                es == leaf.entries(),
                end == s.end,
                s.start <= j <= end <= es.len(),
                pre == leaf_rows(slices@.take(si as int)),
                st0 == accs_abs(old(accs)@),
                accs_ok(plan.calls@, accs@),
                agg_rows_from(q, st0, pre + ents_rows(es.subrange(s.start as int, j as int)))
                    == Ok::<Seq<AggAbs>, EvalError>(accs_abs(accs@)),
            decreases end - j,
        {
            let ghost done = pre + ents_rows(es.subrange(s.start as int, j as int));
            let ghost next = pre + ents_rows(es.subrange(s.start as int, j + 1));
            assert(next =~= done.push(es[j as int].1));
            assert(next.drop_last() =~= done);
            let lr = LeafRow { leaf, i: j };
            assert(lr.row() == es[j as int].1);
            let ghost before = accs_abs(accs@);
            match agg_row_exec(plan, accs, &lr, buf) {
                Ok(()) => {},
                Err(e) => {
                    proof {
                        assert(agg_row(q, before, next.last()) == Err::<Seq<AggAbs>, EvalError>(e));
                        assert(agg_rows_from(q, st0, next) == Err::<Seq<AggAbs>, EvalError>(e));
                        lemma_leaf_rows_at(slices@, si as int, j + 1);
                        lemma_rows_concat(
                            q,
                            st0,
                            next,
                            ents_rows(es.subrange(j + 1, end as int)) + leaf_rows(
                                slices@.skip(si + 1),
                            ),
                        );
                    }
                    return Err(e);
                },
            }
            j += 1;
        }
        proof {
            lemma_leaf_rows_at(slices@, si as int, end as int);
        }
        si += 1;
    }
    assert(slices@.take(si as int) =~= slices@);
    Ok(())
}

/// Fold materialized rows into the accumulators.
pub fn agg_scan_rows(rows: &[Vec<Value>], plan: &ScalarAgg, accs: &mut Vec<Acc>, buf: &mut Vec<Value>) -> (r:
    Result<(), EvalError>)
    requires
        plan.wf(),
        accs_ok(plan.calls@, old(accs)@),
    ensures
        match agg_rows_from(plan.q(), accs_abs(old(accs)@), vals_rows(rows@)) {
            Ok(s) => r is Ok && accs_ok(plan.calls@, final(accs)@) && accs_abs(final(accs)@) == s,
            Err(e) => r == Err::<(), EvalError>(e),
        },
{
    let ghost q = plan.q();
    let ghost st0 = accs_abs(accs@);
    let mut i: usize = 0;
    assert(vals_rows(rows@.take(0)) =~= Seq::<Seq<Val>>::empty());
    while i < rows.len()
        invariant
            i <= rows@.len(),
            plan.wf(),
            q == plan.q(),
            st0 == accs_abs(old(accs)@),
            accs_ok(plan.calls@, accs@),
            agg_rows_from(q, st0, vals_rows(rows@.take(i as int))) == Ok::<Seq<AggAbs>, EvalError>(
                accs_abs(accs@),
            ),
        decreases rows.len() - i,
    {
        let vr = ValuesRow { vals: rows[i].as_slice() };
        let ghost next = vals_rows(rows@.take(i + 1));
        assert(next.drop_last() =~= vals_rows(rows@.take(i as int)));
        assert(next.last() == vr.row());
        let ghost before = accs_abs(accs@);
        match agg_row_exec(plan, accs, &vr, buf) {
            Ok(()) => {},
            Err(e) => {
                proof {
                    assert(agg_row(q, before, next.last()) == Err::<Seq<AggAbs>, EvalError>(e));
                    assert(agg_rows_from(q, st0, next) == Err::<Seq<AggAbs>, EvalError>(e));
                    assert(next + vals_rows(rows@.skip(i + 1)) =~= vals_rows(rows@));
                    lemma_rows_concat(q, st0, next, vals_rows(rows@.skip(i + 1)));
                }
                return Err(e);
            },
        }
        i += 1;
    }
    assert(rows@.take(i as int) =~= rows@);
    Ok(())
}

// ===================================================================
// Morsels
// ===================================================================

/// Start of morsel `i`: the end of the previous one.
pub open spec fn bstart(b: Seq<(usize, usize)>, i: int) -> int {
    if i == 0 {
        0
    } else {
        b[i - 1].1 as int
    }
}

/// `b` cuts `0..n` into consecutive ranges.
pub open spec fn bounds_ok(b: Seq<(usize, usize)>, n: int) -> bool {
    &&& forall|i: int| 0 <= i < b.len() ==> (#[trigger] b[i]).0 <= b[i].1 <= n
    &&& forall|i: int| 0 <= i < b.len() ==> #[trigger] bstart(b, i) == b[i].0
    &&& bstart(b, b.len() as int) == n
}

/// Cut `0..n` into ranges of at most `m`.
pub fn morsel_bounds(n: usize, m: usize) -> (b: Vec<(usize, usize)>)
    requires
        m > 0,
    ensures
        bounds_ok(b@, n as int),
{
    let mut b: Vec<(usize, usize)> = Vec::new();
    let mut lo: usize = 0;
    while lo < n
        invariant
            lo <= n,
            m > 0,
            forall|i: int| 0 <= i < b@.len() ==> (#[trigger] b@[i]).0 <= b@[i].1 <= lo,
            forall|i: int| 0 <= i < b@.len() ==> #[trigger] bstart(b@, i) == b@[i].0,
            bstart(b@, b@.len() as int) == lo,
        decreases n - lo,
    {
        let hi = if n - lo > m {
            lo + m
        } else {
            n
        };
        let ghost old_b = b@;
        b.push((lo, hi));
        assert forall|i: int| 0 <= i < b@.len() implies #[trigger] bstart(b@, i) == b@[i].0 by {
            if i < old_b.len() {
                assert(bstart(old_b, i) == old_b[i].0);
            }
        }
        lo = hi;
    }
    b
}

/// Concatenation of a sequence of row sequences.
pub open spec fn concat_all(s: Seq<Seq<Seq<Val>>>) -> Seq<Seq<Val>>
    decreases s.len(),
{
    if s.len() == 0 {
        Seq::empty()
    } else {
        concat_all(s.drop_last()) + s.last()
    }
}

proof fn lemma_concat_all_split(s: Seq<Seq<Seq<Val>>>, k: int)
    requires
        0 <= k <= s.len(),
    ensures
        concat_all(s) == concat_all(s.take(k)) + concat_all(s.skip(k)),
    decreases s.len(),
{
    if k == s.len() {
        assert(s.take(k) =~= s);
        assert(s.skip(k) =~= Seq::<Seq<Seq<Val>>>::empty());
        assert(concat_all(s) + Seq::<Seq<Val>>::empty() =~= concat_all(s));
    } else {
        let d = s.drop_last();
        lemma_concat_all_split(d, k);
        assert(d.take(k) =~= s.take(k));
        assert(s.skip(k).drop_last() =~= d.skip(k));
        assert(s.skip(k).last() == s.last());
        assert((concat_all(d.take(k)) + concat_all(d.skip(k))) + s.last() =~= concat_all(
            d.take(k),
        ) + (concat_all(d.skip(k)) + s.last()));
    }
}

/// What a morsel produced: its accumulators, or its first error.
pub open spec fn part_ok(cs: Seq<AggCall>, p: Result<Vec<Acc>, EvalError>, s: Result<
    Seq<AggAbs>,
    EvalError,
>) -> bool {
    match s {
        Ok(t) => p is Ok && accs_ok(cs, p->Ok_0@) && accs_abs(p->Ok_0@) == t,
        Err(e) => p == Err::<Vec<Acc>, EvalError>(e),
    }
}

/// Combine morsel results in scan order, then finish.
fn combine(plan: &ScalarAgg, parts: &Vec<Result<Vec<Acc>, EvalError>>, Ghost(chunks): Ghost<
    Seq<Seq<Seq<Val>>>,
>) -> (r: Result<Vec<Value>, EvalError>)
    requires
        plan.wf(),
        parts@.len() == chunks.len(),
        concat_all(chunks).len() <= i64::MAX,
        forall|i: int|
            0 <= i < chunks.len() ==> part_ok(
                plan.calls@,
                #[trigger] parts@[i],
                agg_rows_from(plan.q(), calls_init(plan.calls@), chunks[i]),
            ),
    ensures
        row_result_view(r) == scalar_agg_spec(plan.q(), concat_all(chunks)),
{
    let ghost q = plan.q();
    let ghost cs = plan.calls@;
    let ghost init = calls_init(cs);
    let mut accs = new_accs(plan);
    let mut k: usize = 0;
    assert(chunks.take(0) =~= Seq::<Seq<Seq<Val>>>::empty());
    while k < parts.len()
        invariant
            k <= parts@.len(),
            parts@.len() == chunks.len(),
            concat_all(chunks).len() <= i64::MAX,
            forall|i: int|
                0 <= i < chunks.len() ==> part_ok(
                    plan.calls@,
                    #[trigger] parts@[i],
                    agg_rows_from(plan.q(), calls_init(plan.calls@), chunks[i]),
                ),
            q == plan.q(),
            cs == plan.calls@,
            init == calls_init(cs),
            accs_ok(cs, accs@),
            agg_rows_from(q, init, concat_all(chunks.take(k as int))) == Ok::<
                Seq<AggAbs>,
                EvalError,
            >(accs_abs(accs@)),
        decreases parts.len() - k,
    {
        let ghost r1 = concat_all(chunks.take(k as int));
        let ghost r2 = chunks[k as int];
        let ghost r12 = concat_all(chunks.take(k + 1));
        proof {
            let t = chunks.take(k + 1);
            assert(t.drop_last() =~= chunks.take(k as int));
            assert(t.last() == r2);
            assert(r12 == r1 + r2);
            lemma_concat_all_split(chunks, k + 1);
            lemma_scalar_merge(q, r1, r2);
        }
        match &parts[k] {
            Err(e) => {
                proof {
                    lemma_rows_concat(q, init, r12, concat_all(chunks.skip(k + 1)));
                }
                return Err(*e);
            },
            Ok(v) => {
                let ghost a = accs_abs(accs@);
                let ghost b = accs_abs(v@);
                let mut j: usize = 0;
                while j < accs.len()
                    invariant
                        j <= accs@.len(),
                        accs_ok(cs, accs@),
                        accs_ok(cs, v@),
                        b == accs_abs(v@),
                        st_wf(cs, a),
                        st_wf(cs, b),
                        forall|i: int| 0 <= i < cs.len() ==> #[trigger] a[i].n + b[i].n <= i64::MAX,
                        forall|i: int| j <= i < cs.len() ==> #[trigger] accs_abs(accs@)[i] == a[i],
                        forall|i: int|
                            0 <= i < j ==> #[trigger] accs_abs(accs@)[i] == calls_merged(cs, a, b)[i],
                    decreases accs.len() - j,
                {
                    let ghost before = accs@;
                    assert(accs_abs(before)[j as int] == a[j as int]);
                    assert(before[j as int].abs() == a[j as int]);
                    assert(v@[j as int].abs() == b[j as int]);
                    assert(before[j as int].func() == cs[j as int].f);
                    assert(v@[j as int].func() == cs[j as int].f);
                    match accs[j].merge(&v[j]) {
                        Ok(()) => {
                            assert(accs@ == before.update(j as int, accs@[j as int]));
                            assert forall|i: int| j + 1 <= i < cs.len() implies #[trigger] accs_abs(
                                accs@,
                            )[i] == a[i] by {
                                assert(accs_abs(before)[i] == a[i]);
                            }
                            assert forall|i: int| 0 <= i < j + 1 implies #[trigger] accs_abs(
                                accs@,
                            )[i] == calls_merged(cs, a, b)[i] by {
                                if i < j {
                                    assert(accs_abs(before)[i] == calls_merged(cs, a, b)[i]);
                                }
                            }
                        },
                        Err(e) => {
                            // Unreachable: the counts fit (`a[j].n + b[j].n <= i64::MAX`).
                            proof {
                                assert(a[j as int].n + b[j as int].n <= i64::MAX);
                                assert(false);
                            }
                            return Err(e);
                        },
                    }
                    j += 1;
                }
                assert(accs_abs(accs@) =~= calls_merged(cs, a, b));
            },
        }
        k += 1;
    }
    assert(chunks.take(k as int) =~= chunks);
    finish_all(plan, &accs)
}

// ===================================================================
// Drivers
// ===================================================================

/// Number of rows in a scan, if it fits the capacity bound.
fn count_rows(slices: &[LeafSlice]) -> (r: Option<u64>)
    requires
        forall|i: int| 0 <= i < slices@.len() ==> (#[trigger] slices@[i]).wf(),
    ensures
        r is Some ==> leaf_rows(slices@).len() == r->0 && r->0 <= i64::MAX,
{
    let mut t: u64 = 0;
    let mut i: usize = 0;
    assert(slices@.take(0) =~= Seq::<LeafSlice>::empty());
    while i < slices.len()
        invariant
            i <= slices@.len(),
            forall|i: int| 0 <= i < slices@.len() ==> (#[trigger] slices@[i]).wf(),
            t == slices_entries(slices@.take(i as int)).len(),
            t <= i64::MAX,
        decreases slices.len() - i,
    {
        let d = slices[i].end - slices[i].start;
        if d as u64 > i64::MAX as u64 - t {
            return None;
        }
        proof {
            let s = slices@.take(i + 1);
            assert(s.drop_last() =~= slices@.take(i as int));
            assert(s.last() == slices@[i as int]);
        }
        t = t + d as u64;
        i += 1;
    }
    assert(slices@.take(i as int) =~= slices@);
    Some(t)
}

proof fn lemma_leaf_chunks(s: Seq<LeafSlice>, b: Seq<(usize, usize)>, chunks: Seq<Seq<Seq<Val>>>, k: int)
    requires
        bounds_ok(b, s.len() as int),
        chunks.len() == b.len(),
        forall|i: int|
            0 <= i < b.len() ==> #[trigger] chunks[i] == leaf_rows(
                s.subrange(b[i].0 as int, b[i].1 as int),
            ),
        0 <= k <= b.len(),
    ensures
        concat_all(chunks.take(k)) == leaf_rows(s.subrange(0, bstart(b, k))),
    decreases k,
{
    if k == 0 {
        assert(chunks.take(0) =~= Seq::<Seq<Seq<Val>>>::empty());
        assert(s.subrange(0, 0) =~= Seq::<LeafSlice>::empty());
        assert(leaf_rows(s.subrange(0, 0)) =~= Seq::<Seq<Val>>::empty());
    } else {
        lemma_leaf_chunks(s, b, chunks, k - 1);
        let t = chunks.take(k);
        assert(t.drop_last() =~= chunks.take(k - 1));
        assert(t.last() == chunks[k - 1]);
        assert(bstart(b, k - 1) == b[k - 1].0);
        let (lo, hi) = (b[k - 1].0 as int, b[k - 1].1 as int);
        assert(s.subrange(0, hi) =~= s.subrange(0, lo) + s.subrange(lo, hi));
        lemma_leaf_rows_concat(s.subrange(0, lo), s.subrange(lo, hi));
    }
}

proof fn lemma_vals_chunks(rows: Seq<Vec<Value>>, b: Seq<(usize, usize)>, chunks: Seq<Seq<Seq<Val>>>, k: int)
    requires
        bounds_ok(b, rows.len() as int),
        chunks.len() == b.len(),
        forall|i: int|
            0 <= i < b.len() ==> #[trigger] chunks[i] == vals_rows(
                rows.subrange(b[i].0 as int, b[i].1 as int),
            ),
        0 <= k <= b.len(),
    ensures
        concat_all(chunks.take(k)) == vals_rows(rows.subrange(0, bstart(b, k))),
    decreases k,
{
    if k == 0 {
        assert(chunks.take(0) =~= Seq::<Seq<Seq<Val>>>::empty());
        assert(vals_rows(rows.subrange(0, 0)) =~= Seq::<Seq<Val>>::empty());
    } else {
        lemma_vals_chunks(rows, b, chunks, k - 1);
        let t = chunks.take(k);
        assert(t.drop_last() =~= chunks.take(k - 1));
        assert(t.last() == chunks[k - 1]);
        assert(bstart(b, k - 1) == b[k - 1].0);
        let (lo, hi) = (b[k - 1].0 as int, b[k - 1].1 as int);
        assert(vals_rows(rows.subrange(0, hi)) =~= vals_rows(rows.subrange(0, lo)) + vals_rows(
            rows.subrange(lo, hi),
        ));
    }
}

/// Aggregate a scan without GROUP BY: morsels of `morsel` slices run in
/// parallel and are merged in scan order. Proven equal to the sequential
/// fold.
pub fn scalar_agg_leaves(slices: &[LeafSlice], plan: &ScalarAgg, morsel: usize) -> (r: Result<
    Vec<Value>,
    EvalError,
>)
    requires
        forall|i: int| 0 <= i < slices@.len() ==> (#[trigger] slices@[i]).wf(),
        plan.wf(),
        morsel > 0,
    ensures
        row_result_view(r) == scalar_agg_spec(plan.q(), leaf_rows(slices@)),
{
    let total = count_rows(slices);
    if total.is_none() {
        // Beyond the capacity bound the merge theorem does not apply: scan
        // sequentially.
        let mut accs = new_accs(plan);
        let mut buf: Vec<Value> = Vec::new();
        match agg_scan_leaves(slices, plan, &mut accs, &mut buf) {
            Ok(()) => {},
            Err(e) => {
                return Err(e);
            },
        }
        return finish_all(plan, &accs);
    }
    let bounds = morsel_bounds(slices.len(), morsel);
    let run = |b: (usize, usize)| -> (p: Result<Vec<Acc>, EvalError>)
        requires
            b.0 <= b.1 <= slices@.len(),
            forall|i: int| 0 <= i < slices@.len() ==> (#[trigger] slices@[i]).wf(),
            plan.wf(),
        ensures
            part_ok(
                plan.calls@,
                p,
                agg_rows_from(
                    plan.q(),
                    calls_init(plan.calls@),
                    leaf_rows(slices@.subrange(b.0 as int, b.1 as int)),
                ),
            ),
        {
            let sub = vstd::slice::slice_subrange(slices, b.0, b.1);
            let mut accs = new_accs(plan);
            let mut buf: Vec<Value> = Vec::new();
            match agg_scan_leaves(sub, plan, &mut accs, &mut buf) {
                Ok(()) => Ok(accs),
                Err(e) => Err(e),
            }
        };
    assert forall|i: int| 0 <= i < bounds@.len() implies #[trigger] run.requires((bounds@[i],)) by {
        assert(bounds@[i].0 <= bounds@[i].1 <= slices@.len());
    }
    let parts = par_map(bounds.as_slice(), run);
    let ghost chunks = Seq::new(
        bounds@.len(),
        |i: int| leaf_rows(slices@.subrange(bounds@[i].0 as int, bounds@[i].1 as int)),
    );
    proof {
        lemma_leaf_chunks(slices@, bounds@, chunks, bounds@.len() as int);
        assert(chunks.take(chunks.len() as int) =~= chunks);
        assert(slices@.subrange(0, slices@.len() as int) =~= slices@);
        assert forall|i: int| 0 <= i < chunks.len() implies part_ok(
            plan.calls@,
            #[trigger] parts@[i],
            agg_rows_from(plan.q(), calls_init(plan.calls@), chunks[i]),
        ) by {
            assert(run.ensures((bounds@[i],), parts@[i]));
        }
    }
    combine(plan, &parts, Ghost(chunks))
}

/// Aggregate materialized rows without GROUP BY: morsels of `morsel` rows
/// run in parallel and are merged in order. Proven equal to the sequential
/// fold.
pub fn scalar_agg_rows(rows: &[Vec<Value>], plan: &ScalarAgg, morsel: usize) -> (r: Result<
    Vec<Value>,
    EvalError,
>)
    requires
        plan.wf(),
        morsel > 0,
    ensures
        row_result_view(r) == scalar_agg_spec(plan.q(), vals_rows(rows@)),
{
    if rows.len() as u64 > i64::MAX as u64 {
        let mut accs = new_accs(plan);
        let mut buf: Vec<Value> = Vec::new();
        match agg_scan_rows(rows, plan, &mut accs, &mut buf) {
            Ok(()) => {},
            Err(e) => {
                return Err(e);
            },
        }
        return finish_all(plan, &accs);
    }
    let bounds = morsel_bounds(rows.len(), morsel);
    let run = |b: (usize, usize)| -> (p: Result<Vec<Acc>, EvalError>)
        requires
            b.0 <= b.1 <= rows@.len(),
            plan.wf(),
        ensures
            part_ok(
                plan.calls@,
                p,
                agg_rows_from(
                    plan.q(),
                    calls_init(plan.calls@),
                    vals_rows(rows@.subrange(b.0 as int, b.1 as int)),
                ),
            ),
        {
            let sub = vstd::slice::slice_subrange(rows, b.0, b.1);
            let mut accs = new_accs(plan);
            let mut buf: Vec<Value> = Vec::new();
            match agg_scan_rows(sub, plan, &mut accs, &mut buf) {
                Ok(()) => Ok(accs),
                Err(e) => Err(e),
            }
        };
    assert forall|i: int| 0 <= i < bounds@.len() implies #[trigger] run.requires((bounds@[i],)) by {
        assert(bounds@[i].0 <= bounds@[i].1 <= rows@.len());
    }
    let parts = par_map(bounds.as_slice(), run);
    let ghost chunks = Seq::new(
        bounds@.len(),
        |i: int| vals_rows(rows@.subrange(bounds@[i].0 as int, bounds@[i].1 as int)),
    );
    proof {
        lemma_vals_chunks(rows@, bounds@, chunks, bounds@.len() as int);
        assert(chunks.take(chunks.len() as int) =~= chunks);
        assert(rows@.subrange(0, rows@.len() as int) =~= rows@);
        assert forall|i: int| 0 <= i < chunks.len() implies part_ok(
            plan.calls@,
            #[trigger] parts@[i],
            agg_rows_from(plan.q(), calls_init(plan.calls@), chunks[i]),
        ) by {
            assert(run.ensures((bounds@[i],), parts@[i]));
        }
    }
    combine(plan, &parts, Ghost(chunks))
}

} // verus!
