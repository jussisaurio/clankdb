//! Aggregation without GROUP BY, and the rows and morsels that the driver in
//! `group` scans.
//!
//! * `scalar_agg_spec`: a left fold over the scanned rows (WHERE, then the
//!   argument list left to right, then every aggregate in order; the first
//!   error in row order wins), then every aggregate is finished left to
//!   right. `lemma_group_scalar` (in `group`) shows that `group_agg_spec`
//!   without GROUP BY and DISTINCT is this one row.
//! * `lemma_scalar_columns`: when it succeeds, output `i` is exactly
//!   `agg_spec(f_i, column_i)`, the aggregate of its argument over the rows
//!   that pass WHERE.
//! * `leaf_rows` / `vals_rows`: the rows of a scan and of materialized rows.
//!   `morsel_bounds` (and `morsel_bounds_in`, drawn from an allocator)
//!   cuts them into morsels; `count_rows` checks the capacity bound.
use crate::agg::*;
use crate::expr::*;
use clank_spec::try_push;
use clank_store::*;
use std::alloc::Allocator;
use vstd::prelude::*;

verus! {

/// One aggregate: its function, the position of its argument in the
/// argument list (`None` for COUNT(*)), and whether it is DISTINCT. The
/// scalar semantics below has no DISTINCT (`group` has).
#[derive(Clone, Copy)]
pub struct AggCall {
    pub f: AggFn,
    pub arg: Option<usize>,
    pub distinct: bool,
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

// ===================================================================
// Semantics
// ===================================================================

/// The value aggregate `c` sees in a row whose arguments evaluated to `vs`.
pub open spec fn call_arg(c: AggCall, vs: Seq<clank_spec::Val>) -> clank_spec::Val {
    match c.arg {
        Some(k) => vs[k as int],
        None => clank_spec::Val::Null,
    }
}

/// Feed one row to aggregates `0..k`, in order; the first error wins.
pub open spec fn calls_step(cs: Seq<AggCall>, st: Seq<AggAbs>, vs: Seq<clank_spec::Val>, k: int) -> Result<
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
pub open spec fn agg_row(q: AggQ, st: Seq<AggAbs>, row: Seq<clank_spec::Val>) -> Result<Seq<AggAbs>, EvalError> {
    match crate::select::pred_holds(q.pred, row) {
        Err(e) => Err(e),
        Ok(false) => Ok(st),
        Ok(true) => match crate::select::eval_list(q.args, row) {
            Err(e) => Err(e),
            Ok(vs) => calls_step(q.cs, st, vs, q.cs.len() as int),
        },
    }
}

/// Left fold of `agg_row` from `st`; the first error (in row order) wins.
pub open spec fn agg_rows_from(q: AggQ, st: Seq<AggAbs>, rows: Seq<Seq<clank_spec::Val>>) -> Result<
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
pub open spec fn calls_finish(cs: Seq<AggCall>, st: Seq<AggAbs>, k: int) -> Result<Seq<clank_spec::Val>, EvalError>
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
pub open spec fn scalar_agg_spec(q: AggQ, rows: Seq<Seq<clank_spec::Val>>) -> Result<Seq<clank_spec::Val>, EvalError> {
    match agg_rows_from(q, calls_init(q.cs), rows) {
        Err(e) => Err(e),
        Ok(st) => calls_finish(q.cs, st, q.cs.len() as int),
    }
}

/// The input of aggregate `c`: its argument in every row that passes WHERE.
pub open spec fn call_vals(q: AggQ, c: AggCall, rows: Seq<Seq<clank_spec::Val>>) -> Seq<clank_spec::Val>
    decreases rows.len(),
{
    if rows.len() == 0 {
        Seq::empty()
    } else {
        let p = call_vals(q, c, rows.drop_last());
        match (crate::select::pred_holds(q.pred, rows.last()), crate::select::eval_list(q.args, rows.last())) {
            (Ok(true), Ok(vs)) => p.push(call_arg(c, vs)),
            _ => p,
        }
    }
}

// ===================================================================
// Theorems
// ===================================================================

/// A successful step of aggregates `0..k` is the pointwise step.
pub proof fn lemma_calls_step_shape(cs: Seq<AggCall>, st: Seq<AggAbs>, vs: Seq<clank_spec::Val>, k: int)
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

pub proof fn lemma_calls_finish_shape(cs: Seq<AggCall>, st: Seq<AggAbs>, k: int)
    requires
        0 <= k,
    ensures
        calls_finish(cs, st, k) is Ok ==> ({
            let r = calls_finish(cs, st, k)->Ok_0;
            &&& r.len() == k
            &&& forall|i: int|
                0 <= i < k ==> agg_finish(cs[i].f, st[i]) == Ok::<clank_spec::Val, EvalError>(#[trigger] r[i])
        }),
    decreases k,
{
    if k > 0 {
        lemma_calls_finish_shape(cs, st, k - 1);
    }
}

pub proof fn lemma_calls_finish_err(cs: Seq<AggCall>, st: Seq<AggAbs>, j: int, k: int)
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

/// THE COLUMN THEOREM (state form): when the fold succeeds, aggregate `i`'s
/// state is the fold of `agg_step` over its own input column.
pub proof fn lemma_scalar_columns(q: AggQ, rows: Seq<Seq<clank_spec::Val>>)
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
            if let Ok(true) = crate::select::pred_holds(q.pred, row) {
                if let Ok(vs) = crate::select::eval_list(q.args, row) {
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
pub proof fn lemma_scalar_spec_columns(q: AggQ, rows: Seq<Seq<clank_spec::Val>>)
    ensures
        scalar_agg_spec(q, rows) is Ok ==> {
            let out = scalar_agg_spec(q, rows)->Ok_0;
            &&& out.len() == q.cs.len()
            &&& forall|i: int|
                0 <= i < q.cs.len() ==> agg_spec(q.cs[i].f, call_vals(q, q.cs[i], rows)) == Ok::<
                    clank_spec::Val,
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

pub open spec fn ents_rows(es: Seq<clank_spec::Entry>) -> Seq<Seq<clank_spec::Val>> {
    es.map_values(|e: clank_spec::Entry| e.1)
}

/// The rows of a scan, in order.
pub open spec fn leaf_rows(s: Seq<LeafSlice>) -> Seq<Seq<clank_spec::Val>> {
    ents_rows(slices_entries(s))
}

/// Materialized rows.
pub open spec fn vals_rows(rows: Seq<Vec<clank_spec::Value>>) -> Seq<Seq<clank_spec::Val>> {
    rows.map_values(|r: Vec<clank_spec::Value>| values_view(r@))
}

pub proof fn lemma_ents_rows_concat(a: Seq<clank_spec::Entry>, b: Seq<clank_spec::Entry>)
    ensures
        ents_rows(a + b) == ents_rows(a) + ents_rows(b),
{
    assert(ents_rows(a + b) =~= ents_rows(a) + ents_rows(b));
}

pub proof fn lemma_leaf_rows_concat(a: Seq<LeafSlice>, b: Seq<LeafSlice>)
    ensures
        leaf_rows(a + b) == leaf_rows(a) + leaf_rows(b),
{
    crate::select::lemma_slices_entries_concat(a, b);
    lemma_ents_rows_concat(slices_entries(a), slices_entries(b));
}

/// The scan seen from slice `si`, row `j`: everything before, then the rest.
pub proof fn lemma_leaf_rows_at(s: Seq<LeafSlice>, si: int, j: int)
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

/// Cut `0..n` into ranges of at most `m` (of one when `m` is zero).
pub fn morsel_bounds(n: usize, m: usize) -> (b: Vec<(usize, usize)>)
    ensures
        bounds_ok(b@, n as int),
{
    let m = if m == 0 {
        1
    } else {
        m
    };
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

/// Cut `0..n` into ranges of at most `m` (of one when `m` is zero), drawn
/// from `alloc`.
pub fn morsel_bounds_in<A: Allocator>(n: usize, m: usize, alloc: A) -> (r: Result<
    Vec<(usize, usize), A>,
    EvalError,
>)
    ensures
        r matches Ok(b) ==> bounds_ok(b@, n as int),
        r matches Err(e) ==> e == EvalError::OutOfMemory,
{
    let m = if m == 0 {
        1
    } else {
        m
    };
    let mut b: Vec<(usize, usize), A> = Vec::new_in(alloc);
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
        if try_push(&mut b, (lo, hi)).is_err() {
            return Err(EvalError::OutOfMemory);
        }
        assert forall|i: int| 0 <= i < b@.len() implies #[trigger] bstart(b@, i) == b@[i].0 by {
            if i < old_b.len() {
                assert(bstart(old_b, i) == old_b[i].0);
            }
        }
        lo = hi;
    }
    Ok(b)
}

/// Concatenation of a sequence of row sequences.
pub open spec fn concat_all(s: Seq<Seq<Seq<clank_spec::Val>>>) -> Seq<Seq<clank_spec::Val>>
    decreases s.len(),
{
    if s.len() == 0 {
        Seq::empty()
    } else {
        concat_all(s.drop_last()) + s.last()
    }
}

pub proof fn lemma_concat_all_split(s: Seq<Seq<Seq<clank_spec::Val>>>, k: int)
    requires
        0 <= k <= s.len(),
    ensures
        concat_all(s) == concat_all(s.take(k)) + concat_all(s.skip(k)),
    decreases s.len(),
{
    if k == s.len() {
        assert(s.take(k) =~= s);
        assert(s.skip(k) =~= Seq::<Seq<Seq<clank_spec::Val>>>::empty());
        assert(concat_all(s) + Seq::<Seq<clank_spec::Val>>::empty() =~= concat_all(s));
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

// ===================================================================
// Scans
// ===================================================================

/// Number of rows in a scan, if it fits the capacity bound.
pub fn count_rows(slices: &[LeafSlice]) -> (r: Option<u64>)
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

pub proof fn lemma_leaf_chunks(s: Seq<LeafSlice>, b: Seq<(usize, usize)>, chunks: Seq<Seq<Seq<clank_spec::Val>>>, k: int)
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
        assert(chunks.take(0) =~= Seq::<Seq<Seq<clank_spec::Val>>>::empty());
        assert(s.subrange(0, 0) =~= Seq::<LeafSlice>::empty());
        assert(leaf_rows(s.subrange(0, 0)) =~= Seq::<Seq<clank_spec::Val>>::empty());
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

pub proof fn lemma_vals_chunks(rows: Seq<Vec<clank_spec::Value>>, b: Seq<(usize, usize)>, chunks: Seq<Seq<Seq<clank_spec::Val>>>, k: int)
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
        assert(chunks.take(0) =~= Seq::<Seq<Seq<clank_spec::Val>>>::empty());
        assert(vals_rows(rows.subrange(0, 0)) =~= Seq::<Seq<clank_spec::Val>>::empty());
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

} // verus!
