//! Morsel-parallel SELECT: the scan, WHERE and projection over
//! materialized rows, and the join probe.
//!
//! * `concat_res` concatenates morsel results in input order; the first
//!   error in input order is the result. `concat_rows` computes it from the
//!   morsel outputs with one reservation, and moves the rows.
//! * `lemma_chunks`: if a function on row sequences splits over `++` (the
//!   first error wins), it maps the concatenation of chunks to the
//!   `concat_res` of its results on the chunks.
//! * `sel_rows` is `select_spec` over rows (`lemma_select_rows`). Without a
//!   limit it splits over `++` (`lemma_sel_split`). Without WHERE, a limit
//!   is a prefix of the input (`lemma_sel_limit`).
//! * `select_morsels`, `sel_morsels` and `join_morsels` cut the input into
//!   morsels, run them through `par_map` and concatenate the results in
//!   input order. Each is proven equal to its sequential spec (`select_spec`,
//!   `sel_rows`, `join_spec`), including which error is reported.
//!   `project_morsels` is the same without WHERE, on the rows up to the
//!   limit. `sel_limit` is `sel_rows` with a limit: it stops there.
//! * `filter_morsels` evaluates WHERE on morsels through `par_map`, then
//!   moves the kept rows to the front in order: proven equal to
//!   `filter_spec`, errors included.
use crate::expr::*;
use crate::join::*;
use crate::par::*;
use crate::scalar::*;
use crate::select::*;
use clank_spec::*;
use clank_store::*;
use std::alloc::Allocator;
use vstd::prelude::*;

verus! {

// ===================================================================
// Concatenation of morsel results
// ===================================================================

/// `x`, then `y`; the first error wins.
pub open spec fn cat_res<T>(x: Result<Seq<T>, EvalError>, y: Result<Seq<T>, EvalError>) -> Result<Seq<T>, EvalError> {
    match x {
        Err(e) => Err(e),
        Ok(a) => match y {
            Err(e) => Err(e),
            Ok(b) => Ok(a + b),
        },
    }
}

/// The results in order, concatenated; the first error wins.
pub open spec fn concat_res<T>(s: Seq<Result<Seq<T>, EvalError>>) -> Result<Seq<T>, EvalError>
    decreases s.len(),
{
    if s.len() == 0 {
        Ok(Seq::empty())
    } else {
        cat_res(concat_res(s.drop_last()), s.last())
    }
}

/// An error in a prefix is the error of the whole.
pub proof fn lemma_concat_res_err<T>(s: Seq<Result<Seq<T>, EvalError>>, k: int)
    requires
        0 <= k <= s.len(),
        concat_res(s.take(k)) is Err,
    ensures
        concat_res(s) == concat_res(s.take(k)),
    decreases s.len() - k,
{
    if k == s.len() {
        assert(s.take(k) =~= s);
    } else {
        assert(s.drop_last().take(k) =~= s.take(k));
        lemma_concat_res_err(s.drop_last(), k);
    }
}

/// A function on row sequences that splits over `++` maps concatenated
/// chunks to the concatenation of its results on the chunks.
pub proof fn lemma_chunks<T>(
    f: spec_fn(Seq<Seq<Val>>) -> Result<Seq<T>, EvalError>,
    chunks: Seq<Seq<Seq<Val>>>,
    specs: Seq<Result<Seq<T>, EvalError>>,
    k: int,
)
    requires
        0 <= k <= chunks.len(),
        specs.len() == chunks.len(),
        forall|i: int| 0 <= i < chunks.len() ==> #[trigger] specs[i] == f(chunks[i]),
        f(Seq::empty()) == Ok::<Seq<T>, EvalError>(Seq::empty()),
        forall|a: Seq<Seq<Val>>, b: Seq<Seq<Val>>| #[trigger] f(a + b) == cat_res(f(a), f(b)),
    ensures
        concat_res(specs.take(k)) == f(concat_all(chunks.take(k))),
    decreases k,
{
    if k == 0 {
        assert(specs.take(0) =~= Seq::<Result<Seq<T>, EvalError>>::empty());
        assert(chunks.take(0) =~= Seq::<Seq<Seq<Val>>>::empty());
    } else {
        lemma_chunks(f, chunks, specs, k - 1);
        let s = specs.take(k);
        assert(s.drop_last() =~= specs.take(k - 1));
        assert(s.last() == specs[k - 1]);
        let c = chunks.take(k);
        assert(c.drop_last() =~= chunks.take(k - 1));
        assert(c.last() == chunks[k - 1]);
        let x = concat_all(chunks.take(k - 1));
        assert(concat_all(c) == x + chunks[k - 1]);
        assert(f(x + chunks[k - 1]) == cat_res(f(x), f(chunks[k - 1])));
    }
}

/// `concat_res` of the morsel results: the first error in input order, or
/// every row in input order. The output is drawn from `alloc` and reserved
/// once; each morsel's rows are moved into it, not copied.
pub fn concat_rows<A: Allocator>(
    parts: Vec<Result<Vec<Vec<Value>, A>, EvalError>>,
    Ghost(specs): Ghost<Seq<Result<Seq<Seq<Val>>, EvalError>>>,
    alloc: A,
) -> (r: Result<Vec<Vec<Value>, A>, EvalError>)
    requires
        parts@.len() == specs.len(),
        forall|i: int| 0 <= i < specs.len() ==> or_oom(rows_view(#[trigger] parts@[i]), specs[i]),
    ensures
        or_oom(rows_view(r), concat_res(specs)),
{
    let n = parts.len();
    // The first error in input order, and the number of rows.
    let mut total: usize = 0;
    let mut k: usize = 0;
    proof {
        assert(specs.take(0) =~= Seq::<Result<Seq<Seq<Val>>, EvalError>>::empty());
    }
    while k < n
        invariant
            k <= n,
            n == parts@.len(),
            parts@.len() == specs.len(),
            forall|i: int| 0 <= i < specs.len() ==> or_oom(rows_view(#[trigger] parts@[i]), specs[i]),
            forall|i: int| 0 <= i < k ==> (#[trigger] parts@[i]) is Ok,
            concat_res(specs.take(k as int)) is Ok,
        decreases n - k,
    {
        proof {
            let s = specs.take(k + 1);
            assert(s.drop_last() =~= specs.take(k as int));
            assert(s.last() == specs[k as int]);
        }
        match &parts[k] {
            Err(e) => {
                proof {
                    if *e != EvalError::OutOfMemory {
                        lemma_concat_res_err(specs, k + 1);
                    }
                }
                return Err(*e);
            },
            Ok(v) => {
                total = match total.checked_add(v.len()) {
                    Some(t) => t,
                    None => {
                        return Err(EvalError::OutOfMemory);
                    },
                };
            },
        }
        k += 1;
    }
    let mut out: Vec<Vec<Value>, A> = Vec::new_in(alloc);
    if out.try_reserve_exact(total).is_err() {
        return Err(EvalError::OutOfMemory);
    }
    let mut parts = parts;
    let mut k: usize = 0;
    proof {
        assert(specs.take(0) =~= Seq::<Result<Seq<Seq<Val>>, EvalError>>::empty());
        assert(out.deep_view() =~= Seq::<Seq<Val>>::empty());
    }
    while k < n
        invariant
            k <= n,
            n == parts@.len(),
            parts@.len() == specs.len(),
            forall|i: int|
                k <= i < specs.len() ==> (#[trigger] parts@[i]) is Ok && rows_view(parts@[i]) == specs[i],
            concat_res(specs.take(k as int)) == Ok::<Seq<Seq<Val>>, EvalError>(out.deep_view()),
        decreases n - k,
    {
        proof {
            let s = specs.take(k + 1);
            assert(s.drop_last() =~= specs.take(k as int));
            assert(s.last() == specs[k as int]);
        }
        let mut p: Result<Vec<Vec<Value>, A>, EvalError> = Err(EvalError::OutOfMemory);
        std::mem::swap(&mut parts[k], &mut p);
        match p {
            Ok(v) => {
                let mut v = v;
                let ghost before = out.deep_view();
                let ghost vd = v.deep_view();
                // `total` was reserved: this moves the rows and does not
                // allocate.
                out.append(&mut v);
                assert(out.deep_view() =~= before + vd);
            },
            Err(e) => {
                return Err(e);
            },
        }
        k += 1;
    }
    proof {
        assert(specs.take(n as int) =~= specs);
    }
    Ok(out)
}

// ===================================================================
// Projection
// ===================================================================

/// `select_spec` over rows instead of entries.
pub open spec fn sel_rows(rows: Seq<Seq<Val>>, pred: Option<Expr>, proj: Seq<Expr>, limit: Option<nat>) -> Result<
    Seq<Seq<Val>>,
    EvalError,
>
    decreases rows.len(),
{
    if rows.len() == 0 || limit == Some(0nat) {
        Ok(Seq::empty())
    } else {
        match pred_holds(pred, rows[0]) {
            Err(e) => Err(e),
            Ok(false) => sel_rows(rows.drop_first(), pred, proj, limit),
            Ok(true) => match eval_list(proj, rows[0]) {
                Err(e) => Err(e),
                Ok(out) => match sel_rows(rows.drop_first(), pred, proj, dec_limit(limit)) {
                    Err(e) => Err(e),
                    Ok(rest) => Ok(seq![out] + rest),
                },
            },
        }
    }
}

pub proof fn lemma_select_rows(es: Seq<Entry>, pred: Option<Expr>, proj: Seq<Expr>, limit: Option<nat>)
    ensures
        select_spec(es, pred, proj, limit) == sel_rows(ents_rows(es), pred, proj, limit),
    decreases es.len(),
{
    if es.len() > 0 && limit != Some(0nat) {
        let r = ents_rows(es);
        assert(r[0] == es[0].1);
        assert(r.drop_first() =~= ents_rows(es.drop_first()));
        lemma_select_rows(es.drop_first(), pred, proj, limit);
        lemma_select_rows(es.drop_first(), pred, proj, dec_limit(limit));
    }
}

/// Without a limit, selecting from `a ++ b` is selecting from `a`, then
/// from `b`; the first error (in `a`, then in `b`) wins.
pub proof fn lemma_sel_split(a: Seq<Seq<Val>>, b: Seq<Seq<Val>>, pred: Option<Expr>, proj: Seq<Expr>)
    ensures
        sel_rows(a + b, pred, proj, None) == cat_res(
            sel_rows(a, pred, proj, None),
            sel_rows(b, pred, proj, None),
        ),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(a + b =~= b);
        if let Ok(y) = sel_rows(b, pred, proj, None) {
            assert(Seq::<Seq<Val>>::empty() + y =~= y);
        }
    } else {
        assert((a + b)[0] == a[0]);
        assert((a + b).drop_first() =~= a.drop_first() + b);
        lemma_sel_split(a.drop_first(), b, pred, proj);
        if let Ok(true) = pred_holds(pred, a[0]) {
            if let Ok(o) = eval_list(proj, a[0]) {
                if let Ok(x) = sel_rows(a.drop_first(), pred, proj, None) {
                    if let Ok(y) = sel_rows(b, pred, proj, None) {
                        assert(seq![o] + (x + y) =~= (seq![o] + x) + y);
                    }
                }
            }
        }
    }
}

/// Without WHERE, a limit of `n` selects from the first `n` rows.
pub proof fn lemma_sel_limit(rows: Seq<Seq<Val>>, proj: Seq<Expr>, n: nat)
    ensures
        sel_rows(rows, None, proj, Some(n)) == sel_rows(
            rows.take(if n < rows.len() {
                n as int
            } else {
                rows.len() as int
            }),
            None,
            proj,
            None,
        ),
    decreases rows.len(),
{
    let m = if n < rows.len() {
        n as int
    } else {
        rows.len() as int
    };
    let t = rows.take(m);
    if m == 0 {
        assert(t =~= Seq::<Seq<Val>>::empty());
    } else {
        assert(t[0] == rows[0]);
        assert(t.drop_first() =~= rows.drop_first().take(m - 1));
        lemma_sel_limit(rows.drop_first(), proj, (n - 1) as nat);
    }
}

/// One row: its projection if `pred` keeps it, none if `pred` drops it, or
/// the error.
proof fn lemma_sel_one(row: Seq<Val>, pred: Option<Expr>, proj: Seq<Expr>)
    ensures
        sel_rows(seq![row], pred, proj, None) == match pred_holds(pred, row) {
            Err(e) => Err(e),
            Ok(false) => Ok(Seq::empty()),
            Ok(true) => match eval_list(proj, row) {
                Err(e) => Err(e),
                Ok(o) => Ok::<Seq<Seq<Val>>, EvalError>(seq![o]),
            },
        },
{
    let s = seq![row];
    assert(s[0] == row);
    assert(s.drop_first() =~= Seq::<Seq<Val>>::empty());
    assert(sel_rows(Seq::<Seq<Val>>::empty(), pred, proj, None) == Ok::<Seq<Seq<Val>>, EvalError>(
        Seq::empty(),
    ));
    if let Ok(true) = pred_holds(pred, row) {
        assert(sel_rows(s, pred, proj, None) == match eval_list(proj, row) {
            Err(e) => Err(e),
            Ok(o) => match sel_rows(s.drop_first(), pred, proj, None) {
                Err(e) => Err(e),
                Ok(rest) => Ok::<Seq<Seq<Val>>, EvalError>(seq![o] + rest),
            },
        });
        if let Ok(o) = eval_list(proj, row) {
            assert(seq![o] + Seq::<Seq<Val>>::empty() =~= seq![o]);
        }
    }
}

/// The projection list over every row, in order.
fn project_seq<A: Allocator>(rows: &[Vec<Value>], proj: &Vec<Expr>, alloc: A) -> (r: Result<
    Vec<Vec<Value>, A>,
    EvalError,
>)
    ensures
        or_oom(rows_view(r), sel_rows(vals_rows(rows@), None, proj@, None)),
{
    let ghost vr = vals_rows(rows@);
    let mut out: Vec<Vec<Value>, A> = Vec::new_in(alloc);
    if out.try_reserve_exact(rows.len()).is_err() {
        return Err(EvalError::OutOfMemory);
    }
    let mut i: usize = 0;
    proof {
        assert(vr.take(0) =~= Seq::<Seq<Val>>::empty());
        assert(out.deep_view() =~= Seq::<Seq<Val>>::empty());
    }
    while i < rows.len()
        invariant
            i <= rows@.len(),
            vr == vals_rows(rows@),
            sel_rows(vr.take(i as int), None, proj@, None) == Ok::<Seq<Seq<Val>>, EvalError>(
                out.deep_view(),
            ),
        decreases rows.len() - i,
    {
        let ghost row = vr[i as int];
        proof {
            assert(vr.take(i + 1) =~= vr.take(i as int) + seq![row]);
            lemma_sel_split(vr.take(i as int), seq![row], None, proj@);
            lemma_sel_one(row, None, proj@);
        }
        let rv = ValuesRow { vals: rows[i].as_slice() };
        assert(rv.row() == row);
        match eval_list_exec(proj, &rv) {
            Err(e) => {
                proof {
                    if e != EvalError::OutOfMemory {
                        assert(vr.take(i + 1) + vr.skip(i + 1) =~= vr);
                        lemma_sel_split(vr.take(i + 1), vr.skip(i + 1), None, proj@);
                    }
                }
                return Err(e);
            },
            Ok(o) => {
                let ghost before = out.deep_view();
                let ghost od = o.deep_view();
                if try_push(&mut out, o).is_err() {
                    return Err(EvalError::OutOfMemory);
                }
                assert(out.deep_view() =~= before + seq![od]);
            },
        }
        i += 1;
    }
    proof {
        assert(vr.take(rows@.len() as int) =~= vr);
    }
    Ok(out)
}

/// The projection list over every row that `pred` keeps, in order.
fn sel_seq<A: Allocator>(rows: &[Vec<Value>], pred: &Option<Expr>, proj: &Vec<Expr>, alloc: A) -> (r: Result<
    Vec<Vec<Value>, A>,
    EvalError,
>)
    ensures
        or_oom(rows_view(r), sel_rows(vals_rows(rows@), *pred, proj@, None)),
{
    let ghost vr = vals_rows(rows@);
    let mut out: Vec<Vec<Value>, A> = Vec::new_in(alloc);
    if out.try_reserve_exact(rows.len()).is_err() {
        return Err(EvalError::OutOfMemory);
    }
    let mut i: usize = 0;
    proof {
        assert(vr.take(0) =~= Seq::<Seq<Val>>::empty());
        assert(out.deep_view() =~= Seq::<Seq<Val>>::empty());
    }
    while i < rows.len()
        invariant
            i <= rows@.len(),
            vr == vals_rows(rows@),
            sel_rows(vr.take(i as int), *pred, proj@, None) == Ok::<Seq<Seq<Val>>, EvalError>(
                out.deep_view(),
            ),
        decreases rows.len() - i,
    {
        let ghost row = vr[i as int];
        proof {
            assert(vr.take(i + 1) =~= vr.take(i as int) + seq![row]);
            lemma_sel_split(vr.take(i as int), seq![row], *pred, proj@);
            lemma_sel_one(row, *pred, proj@);
            assert(vr.take(i + 1) + vr.skip(i + 1) =~= vr);
            lemma_sel_split(vr.take(i + 1), vr.skip(i + 1), *pred, proj@);
        }
        let rv = ValuesRow { vals: rows[i].as_slice() };
        assert(rv.row() == row);
        if pred_exec(pred, &rv)? {
            let o = eval_list_exec(proj, &rv)?;
            let ghost before = out.deep_view();
            let ghost od = o.deep_view();
            if try_push(&mut out, o).is_err() {
                return Err(EvalError::OutOfMemory);
            }
            assert(out.deep_view() =~= before + seq![od]);
        } else {
            assert(out.deep_view() + Seq::<Seq<Val>>::empty() =~= out.deep_view());
        }
        i += 1;
    }
    proof {
        assert(vr.take(rows@.len() as int) =~= vr);
    }
    Ok(out)
}

/// `select` in morsels. Without a limit, morsels of `morsel` slices run
/// through `par_map` and their rows are concatenated in scan order. With a
/// limit, or one morsel at most, `select` scans sequentially (and stops at
/// the limit).
pub fn select_morsels<A: Allocator + Copy + Send + Sync>(
    slices: &[LeafSlice],
    plan: &SelectPlan,
    morsel: usize,
    alloc: A,
) -> (r: Result<Vec<Vec<Value>, A>, EvalError>)
    requires
        forall|i: int| 0 <= i < slices@.len() ==> (#[trigger] slices@[i]).wf(),
    ensures
        or_oom(
            rows_view(r),
            select_spec(slices_entries(slices@), plan.pred, plan.proj@, limit_view(plan.limit)),
        ),
{
    if plan.limit.is_some() || slices.len() <= morsel {
        return select(slices, plan, alloc);
    }
    let bounds = morsel_bounds_in(slices.len(), morsel, alloc)?;
    let run = |b: (usize, usize)| -> (p: Result<Vec<Vec<Value>, A>, EvalError>)
        requires
            b.0 <= b.1 <= slices@.len(),
            forall|i: int| 0 <= i < slices@.len() ==> (#[trigger] slices@[i]).wf(),
            plan.limit is None,
        ensures
            or_oom(
                rows_view(p),
                select_spec(
                    slices_entries(slices@.subrange(b.0 as int, b.1 as int)),
                    plan.pred,
                    plan.proj@,
                    None,
                ),
            ),
        {
            let sub = vstd::slice::slice_subrange(slices, b.0, b.1);
            assert forall|i: int| 0 <= i < sub@.len() implies (#[trigger] sub@[i]).wf() by {
                assert(sub@[i] == slices@[b.0 + i]);
            }
            select(sub, plan, alloc)
        };
    assert forall|i: int| 0 <= i < bounds@.len() implies #[trigger] run.requires((bounds@[i],)) by {
        assert(bounds@[i].0 <= bounds@[i].1 <= slices@.len());
    }
    let parts = par_map(bounds.as_slice(), run);
    let ghost f = |rs: Seq<Seq<Val>>| sel_rows(rs, plan.pred, plan.proj@, None);
    let ghost chunks = Seq::new(
        bounds@.len(),
        |i: int| leaf_rows(slices@.subrange(bounds@[i].0 as int, bounds@[i].1 as int)),
    );
    let ghost specs = Seq::new(bounds@.len(), |i: int| f(chunks[i]));
    proof {
        lemma_leaf_chunks(slices@, bounds@, chunks, bounds@.len() as int);
        assert(chunks.take(chunks.len() as int) =~= chunks);
        assert(specs.take(specs.len() as int) =~= specs);
        assert(slices@.subrange(0, slices@.len() as int) =~= slices@);
        assert forall|a: Seq<Seq<Val>>, b: Seq<Seq<Val>>| #[trigger] f(a + b) == cat_res(f(a), f(b)) by {
            lemma_sel_split(a, b, plan.pred, plan.proj@);
        }
        lemma_chunks(f, chunks, specs, chunks.len() as int);
        lemma_select_rows(slices_entries(slices@), plan.pred, plan.proj@, None);
        assert forall|i: int| 0 <= i < specs.len() implies or_oom(rows_view(#[trigger] parts@[i]), specs[i]) by {
            assert(run.ensures((bounds@[i],), parts@[i]));
            lemma_select_rows(
                slices_entries(slices@.subrange(bounds@[i].0 as int, bounds@[i].1 as int)),
                plan.pred,
                plan.proj@,
                None,
            );
        }
    }
    concat_rows(parts, Ghost(specs), alloc)
}

/// The projection list over the first `limit` rows (all without a limit),
/// in order. Morsels of `morsel` rows run through `par_map` and their rows
/// are concatenated in order.
pub fn project_morsels<A: Allocator + Copy + Send + Sync>(
    rows: &[Vec<Value>],
    proj: &Vec<Expr>,
    limit: Option<u64>,
    morsel: usize,
    alloc: A,
) -> (r: Result<Vec<Vec<Value>, A>, EvalError>)
    ensures
        or_oom(rows_view(r), sel_rows(vals_rows(rows@), None, proj@, limit_view(limit))),
{
    let ghost all = vals_rows(rows@);
    let n = match limit {
        Some(l) => if l < rows.len() as u64 {
            l as usize
        } else {
            rows.len()
        },
        None => rows.len(),
    };
    let rows = vstd::slice::slice_subrange(rows, 0, n);
    proof {
        assert(vals_rows(rows@) =~= all.take(n as int));
        match limit {
            Some(l) => lemma_sel_limit(all, proj@, l as nat),
            None => assert(all.take(n as int) =~= all),
        }
    }
    if rows.len() <= morsel {
        return project_seq(rows, proj, alloc);
    }
    let bounds = morsel_bounds_in(rows.len(), morsel, alloc)?;
    let run = |b: (usize, usize)| -> (p: Result<Vec<Vec<Value>, A>, EvalError>)
        requires
            b.0 <= b.1 <= rows@.len(),
        ensures
            or_oom(rows_view(p), sel_rows(vals_rows(rows@.subrange(b.0 as int, b.1 as int)), None, proj@, None)),
        { project_seq(vstd::slice::slice_subrange(rows, b.0, b.1), proj, alloc) };
    assert forall|i: int| 0 <= i < bounds@.len() implies #[trigger] run.requires((bounds@[i],)) by {
        assert(bounds@[i].0 <= bounds@[i].1 <= rows@.len());
    }
    let parts = par_map(bounds.as_slice(), run);
    let ghost f = |rs: Seq<Seq<Val>>| sel_rows(rs, None, proj@, None);
    let ghost chunks = Seq::new(
        bounds@.len(),
        |i: int| vals_rows(rows@.subrange(bounds@[i].0 as int, bounds@[i].1 as int)),
    );
    let ghost specs = Seq::new(bounds@.len(), |i: int| f(chunks[i]));
    proof {
        lemma_vals_chunks(rows@, bounds@, chunks, bounds@.len() as int);
        assert(chunks.take(chunks.len() as int) =~= chunks);
        assert(specs.take(specs.len() as int) =~= specs);
        assert(rows@.subrange(0, rows@.len() as int) =~= rows@);
        assert forall|a: Seq<Seq<Val>>, b: Seq<Seq<Val>>| #[trigger] f(a + b) == cat_res(f(a), f(b)) by {
            lemma_sel_split(a, b, None, proj@);
        }
        lemma_chunks(f, chunks, specs, chunks.len() as int);
        assert forall|i: int| 0 <= i < specs.len() implies or_oom(rows_view(#[trigger] parts@[i]), specs[i]) by {
            assert(run.ensures((bounds@[i],), parts@[i]));
        }
    }
    concat_rows(parts, Ghost(specs), alloc)
}

/// The projection list over the rows that `pred` keeps, in order. Morsels
/// of `morsel` rows run through `par_map` and their rows are concatenated
/// in order.
pub fn sel_morsels<A: Allocator + Copy + Send + Sync>(
    rows: &[Vec<Value>],
    pred: &Option<Expr>,
    proj: &Vec<Expr>,
    morsel: usize,
    alloc: A,
) -> (r: Result<Vec<Vec<Value>, A>, EvalError>)
    ensures
        or_oom(rows_view(r), sel_rows(vals_rows(rows@), *pred, proj@, None)),
{
    if pred.is_none() {
        // Without WHERE, the projection loop tests no predicate per row.
        return project_morsels(rows, proj, None, morsel, alloc);
    }
    if rows.len() <= morsel {
        return sel_seq(rows, pred, proj, alloc);
    }
    let bounds = morsel_bounds_in(rows.len(), morsel, alloc)?;
    let run = |b: (usize, usize)| -> (p: Result<Vec<Vec<Value>, A>, EvalError>)
        requires
            b.0 <= b.1 <= rows@.len(),
        ensures
            or_oom(rows_view(p), sel_rows(vals_rows(rows@.subrange(b.0 as int, b.1 as int)), *pred, proj@, None)),
        { sel_seq(vstd::slice::slice_subrange(rows, b.0, b.1), pred, proj, alloc) };
    assert forall|i: int| 0 <= i < bounds@.len() implies #[trigger] run.requires((bounds@[i],)) by {
        assert(bounds@[i].0 <= bounds@[i].1 <= rows@.len());
    }
    let parts = par_map(bounds.as_slice(), run);
    let ghost f = |rs: Seq<Seq<Val>>| sel_rows(rs, *pred, proj@, None);
    let ghost chunks = Seq::new(
        bounds@.len(),
        |i: int| vals_rows(rows@.subrange(bounds@[i].0 as int, bounds@[i].1 as int)),
    );
    let ghost specs = Seq::new(bounds@.len(), |i: int| f(chunks[i]));
    proof {
        lemma_vals_chunks(rows@, bounds@, chunks, bounds@.len() as int);
        assert(chunks.take(chunks.len() as int) =~= chunks);
        assert(specs.take(specs.len() as int) =~= specs);
        assert(rows@.subrange(0, rows@.len() as int) =~= rows@);
        assert forall|a: Seq<Seq<Val>>, b: Seq<Seq<Val>>| #[trigger] f(a + b) == cat_res(f(a), f(b)) by {
            lemma_sel_split(a, b, *pred, proj@);
        }
        lemma_chunks(f, chunks, specs, chunks.len() as int);
        assert forall|i: int| 0 <= i < specs.len() implies or_oom(rows_view(#[trigger] parts@[i]), specs[i]) by {
            assert(run.ensures((bounds@[i],), parts@[i]));
        }
    }
    concat_rows(parts, Ghost(specs), alloc)
}

/// The projection list over the rows that `pred` keeps, up to `l` of them,
/// in order (`sel_rows` with the limit `l`). It runs on one thread and
/// stops at the limit, so rows after it are not evaluated.
pub fn sel_limit<A: Allocator>(rows: &[Vec<Value>], pred: &Option<Expr>, proj: &Vec<Expr>, l: usize, alloc: A) -> (r:
    Result<Vec<Vec<Value>, A>, EvalError>)
    ensures
        or_oom(rows_view(r), sel_rows(vals_rows(rows@), *pred, proj@, Some(l as nat))),
{
    let ghost vr = vals_rows(rows@);
    let mut out: Vec<Vec<Value>, A> = Vec::new_in(alloc);
    let mut i: usize = 0;
    proof {
        assert(vr.skip(0) =~= vr);
        assert(out.deep_view() =~= Seq::<Seq<Val>>::empty());
        if let Ok(b) = sel_rows(vr, *pred, proj@, Some(l as nat)) {
            assert(Seq::<Seq<Val>>::empty() + b =~= b);
        }
    }
    while i < rows.len() && out.len() < l
        invariant
            i <= rows@.len(),
            out@.len() <= l,
            vr == vals_rows(rows@),
            sel_rows(vr, *pred, proj@, Some(l as nat)) == cat_res(
                Ok::<Seq<Seq<Val>>, EvalError>(out.deep_view()),
                sel_rows(vr.skip(i as int), *pred, proj@, Some((l - out@.len()) as nat)),
            ),
        decreases rows.len() - i,
    {
        let ghost row = vr[i as int];
        let ghost rest = vr.skip(i as int);
        let ghost n = (l - out@.len()) as nat;
        let ghost next = vr.skip(i + 1);
        proof {
            assert(rest[0] == row);
            assert(rest.drop_first() =~= next);
            assert(sel_rows(rest, *pred, proj@, Some(n)) == match pred_holds(*pred, row) {
                Err(e) => Err(e),
                Ok(false) => sel_rows(next, *pred, proj@, Some(n)),
                Ok(true) => match eval_list(proj@, row) {
                    Err(e) => Err(e),
                    Ok(o) => match sel_rows(next, *pred, proj@, Some((n - 1) as nat)) {
                        Err(e) => Err(e),
                        Ok(t) => Ok::<Seq<Seq<Val>>, EvalError>(seq![o] + t),
                    },
                },
            });
        }
        let rv = ValuesRow { vals: rows[i].as_slice() };
        assert(rv.row() == row);
        if pred_exec(pred, &rv)? {
            let o = eval_list_exec(proj, &rv)?;
            let ghost before = out.deep_view();
            let ghost od = o.deep_view();
            if try_push(&mut out, o).is_err() {
                return Err(EvalError::OutOfMemory);
            }
            proof {
                assert(out.deep_view() =~= before + seq![od]);
                assert((l - out@.len()) as nat == (n - 1) as nat);
                if let Ok(t) = sel_rows(next, *pred, proj@, Some((n - 1) as nat)) {
                    assert(before + (seq![od] + t) =~= (before + seq![od]) + t);
                }
            }
        }
        i += 1;
    }
    proof {
        if i == rows.len() {
            assert(vr.skip(i as int) =~= Seq::<Seq<Val>>::empty());
        }
        assert(out.deep_view() + Seq::<Seq<Val>>::empty() =~= out.deep_view());
    }
    Ok(out)
}

// ===================================================================
// Join
// ===================================================================

pub proof fn lemma_rows_of_vals(s: Seq<Vec<Value>>)
    ensures
        rows_of(s) == vals_rows(s),
{
    assert forall|i: int| 0 <= i < s.len() implies rows_of(s)[i] == vals_rows(s)[i] by {
        lemma_vv_deep(s[i]);
    }
    assert(rows_of(s) =~= vals_rows(s));
}

/// `hash_join` in morsels: the table over `right` is built once, morsels of
/// `morsel` left rows probe it through `par_map`, and their rows are
/// concatenated in left-row order.
pub fn join_morsels<A: Allocator + Copy + Send + Sync>(
    left: &[Vec<Value>],
    right: &[Vec<Value>],
    plan: &JoinPlan,
    morsel: usize,
    alloc: A,
) -> (r: Result<Vec<Vec<Value>, A>, EvalError>)
    ensures
        or_oom(
            rows_view(r),
            join_spec(
                rows_of(left@),
                rows_of(right@),
                plan.left_keys@,
                plan.right_keys@,
                plan.residual,
                plan.left_outer,
                plan.right_width as nat,
            ),
        ),
{
    let t = JoinTable::build(right, plan.right_keys.as_slice(), alloc)?;
    if left.len() <= morsel {
        return probe(&t, left, plan, alloc);
    }
    let bounds = morsel_bounds_in(left.len(), morsel, alloc)?;
    let ghost rs = t.right_view();
    let ghost lk = plan.left_keys@;
    let ghost rk = plan.right_keys@;
    let ghost res = plan.residual;
    let ghost lo = plan.left_outer;
    let ghost w = plan.right_width as nat;
    let tr = &t;
    let run = |b: (usize, usize)| -> (p: Result<Vec<Vec<Value>, A>, EvalError>)
        requires
            b.0 <= b.1 <= left@.len(),
        ensures
            or_oom(
                rows_view(p),
                join_spec(
                    rows_of(left@.subrange(b.0 as int, b.1 as int)),
                    tr.right_view(),
                    plan.left_keys@,
                    plan.right_keys@,
                    plan.residual,
                    plan.left_outer,
                    plan.right_width as nat,
                ),
            ),
        { probe(tr, vstd::slice::slice_subrange(left, b.0, b.1), plan, alloc) };
    assert forall|i: int| 0 <= i < bounds@.len() implies #[trigger] run.requires((bounds@[i],)) by {
        assert(bounds@[i].0 <= bounds@[i].1 <= left@.len());
    }
    let parts = par_map(bounds.as_slice(), run);
    let ghost f = |ls: Seq<Seq<Val>>| join_spec(ls, rs, lk, rk, res, lo, w);
    let ghost chunks = Seq::new(
        bounds@.len(),
        |i: int| vals_rows(left@.subrange(bounds@[i].0 as int, bounds@[i].1 as int)),
    );
    let ghost specs = Seq::new(bounds@.len(), |i: int| f(chunks[i]));
    proof {
        lemma_vals_chunks(left@, bounds@, chunks, bounds@.len() as int);
        assert(chunks.take(chunks.len() as int) =~= chunks);
        assert(specs.take(specs.len() as int) =~= specs);
        assert(left@.subrange(0, left@.len() as int) =~= left@);
        lemma_rows_of_vals(left@);
        assert forall|a: Seq<Seq<Val>>, b: Seq<Seq<Val>>| #[trigger] f(a + b) == cat_res(f(a), f(b)) by {
            lemma_join_split(a, b, rs, lk, rk, res, lo, w);
        }
        lemma_chunks(f, chunks, specs, chunks.len() as int);
        assert forall|i: int| 0 <= i < specs.len() implies or_oom(rows_view(#[trigger] parts@[i]), specs[i]) by {
            assert(run.ensures((bounds@[i],), parts@[i]));
            lemma_rows_of_vals(left@.subrange(bounds@[i].0 as int, bounds@[i].1 as int));
        }
    }
    concat_rows(parts, Ghost(specs), alloc)
}


// ===================================================================
// Filter
// ===================================================================

/// WHERE on each row, in order; the first error in row order wins.
pub open spec fn keep_spec(rows: Seq<Seq<Val>>, pred: Option<Expr>) -> Result<Seq<bool>, EvalError>
    decreases rows.len(),
{
    if rows.len() == 0 {
        Ok(Seq::empty())
    } else {
        match pred_holds(pred, rows[0]) {
            Err(e) => Err(e),
            Ok(b) => match keep_spec(rows.drop_first(), pred) {
                Err(e) => Err(e),
                Ok(ks) => Ok(seq![b] + ks),
            },
        }
    }
}

/// The rows whose flag is set, in order (`ks[i]` is the flag of `rows[i]`).
pub open spec fn keep_rows<T>(rows: Seq<T>, ks: Seq<bool>) -> Seq<T>
    decreases rows.len(),
{
    if rows.len() == 0 {
        Seq::empty()
    } else if ks[rows.len() - 1] {
        keep_rows(rows.drop_last(), ks).push(rows.last())
    } else {
        keep_rows(rows.drop_last(), ks)
    }
}

/// The rows WHERE holds on, in order; the first error in row order wins.
pub open spec fn filter_spec(rows: Seq<Seq<Val>>, pred: Option<Expr>) -> Result<Seq<Seq<Val>>, EvalError> {
    match keep_spec(rows, pred) {
        Err(e) => Err(e),
        Ok(ks) => Ok(keep_rows(rows, ks)),
    }
}

pub open spec fn flags_view<A: Allocator>(r: Result<Vec<bool, A>, EvalError>) -> Result<Seq<bool>, EvalError> {
    match r {
        Ok(v) => Ok(v@),
        Err(e) => Err(e),
    }
}

pub proof fn lemma_keep_len(rows: Seq<Seq<Val>>, pred: Option<Expr>)
    ensures
        keep_spec(rows, pred) matches Ok(ks) ==> ks.len() == rows.len(),
    decreases rows.len(),
{
    if rows.len() > 0 {
        lemma_keep_len(rows.drop_first(), pred);
    }
}

/// WHERE over `a ++ b` is WHERE over `a`, then over `b`; the first error
/// wins.
pub proof fn lemma_keep_split(a: Seq<Seq<Val>>, b: Seq<Seq<Val>>, pred: Option<Expr>)
    ensures
        keep_spec(a + b, pred) == cat_res(keep_spec(a, pred), keep_spec(b, pred)),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(a + b =~= b);
        if let Ok(y) = keep_spec(b, pred) {
            assert(Seq::<bool>::empty() + y =~= y);
        }
    } else {
        assert((a + b)[0] == a[0]);
        assert((a + b).drop_first() =~= a.drop_first() + b);
        lemma_keep_split(a.drop_first(), b, pred);
        if let Ok(f) = pred_holds(pred, a[0]) {
            if let Ok(x) = keep_spec(a.drop_first(), pred) {
                if let Ok(y) = keep_spec(b, pred) {
                    assert(seq![f] + (x + y) =~= (seq![f] + x) + y);
                }
            }
        }
    }
}

pub(crate) proof fn lemma_keep_one(row: Seq<Val>, pred: Option<Expr>)
    ensures
        keep_spec(seq![row], pred) == match pred_holds(pred, row) {
            Err(e) => Err(e),
            Ok(b) => Ok::<Seq<bool>, EvalError>(seq![b]),
        },
{
    let s = seq![row];
    assert(s[0] == row);
    assert(s.drop_first() =~= Seq::<Seq<Val>>::empty());
    assert(keep_spec(Seq::<Seq<Val>>::empty(), pred) == Ok::<Seq<bool>, EvalError>(Seq::empty()));
    if let Ok(b) = pred_holds(pred, row) {
        assert(seq![b] + Seq::<bool>::empty() =~= seq![b]);
    }
}

/// Without WHERE every flag is set.
pub(crate) proof fn lemma_keep_none(rows: Seq<Seq<Val>>)
    ensures
        keep_spec(rows, None) matches Ok(ks) && forall|i: int| 0 <= i < rows.len() ==> #[trigger] ks[i],
    decreases rows.len(),
{
    lemma_keep_len(rows, None);
    if rows.len() > 0 {
        lemma_keep_none(rows.drop_first());
        lemma_keep_len(rows.drop_first(), None);
        let ks = keep_spec(rows, None)->Ok_0;
        let rest = keep_spec(rows.drop_first(), None)->Ok_0;
        assert forall|i: int| 0 <= i < rows.len() implies #[trigger] ks[i] by {
            if i > 0 {
                assert(ks[i] == rest[i - 1]);
            }
        }
    }
}

/// Only the flags of the rows matter.
proof fn lemma_keep_rows_ext<T>(rows: Seq<T>, k1: Seq<bool>, k2: Seq<bool>)
    requires
        forall|i: int| 0 <= i < rows.len() ==> k1[i] == k2[i],
    ensures
        keep_rows(rows, k1) == keep_rows(rows, k2),
    decreases rows.len(),
{
    if rows.len() > 0 {
        lemma_keep_rows_ext(rows.drop_last(), k1, k2);
    }
}

/// With every flag set, every row is kept.
pub(crate) proof fn lemma_keep_rows_all<T>(rows: Seq<T>, ks: Seq<bool>)
    requires
        forall|i: int| 0 <= i < rows.len() ==> #[trigger] ks[i],
    ensures
        keep_rows(rows, ks) == rows,
    decreases rows.len(),
{
    if rows.len() > 0 {
        lemma_keep_rows_all(rows.drop_last(), ks);
        assert(ks[rows.len() - 1]);
        assert(rows.drop_last().push(rows.last()) =~= rows);
    }
}

/// Keeping from `a ++ b` with flags `ka ++ kb` keeps from `a`, then from `b`.
pub proof fn lemma_keep_rows_cat<T>(a: Seq<T>, b: Seq<T>, ka: Seq<bool>, kb: Seq<bool>)
    requires
        ka.len() == a.len(),
        kb.len() >= b.len(),
    ensures
        keep_rows(a + b, ka + kb) == keep_rows(a, ka) + keep_rows(b, kb),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        lemma_keep_rows_ext(a, ka + kb, ka);
        assert(keep_rows(a, ka) + Seq::<T>::empty() =~= keep_rows(a, ka));
    } else {
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
        assert((ka + kb)[(a + b).len() - 1] == kb[b.len() - 1]);
        lemma_keep_rows_cat(a, b.drop_last(), ka, kb);
        let x = keep_rows(a, ka);
        let y = keep_rows(b.drop_last(), kb);
        assert((x + y).push(b.last()) =~= x + y.push(b.last()));
    }
}

/// Keeping commutes with taking the values of rows.
proof fn lemma_keep_rows_vals(rows: Seq<Vec<Value>>, ks: Seq<bool>)
    ensures
        vals_rows(keep_rows(rows, ks)) == keep_rows(vals_rows(rows), ks),
    decreases rows.len(),
{
    if rows.len() > 0 {
        lemma_keep_rows_vals(rows.drop_last(), ks);
        assert(vals_rows(rows.drop_last()) =~= vals_rows(rows).drop_last());
        let k = keep_rows(rows.drop_last(), ks);
        assert(vals_rows(k.push(rows.last())) =~= vals_rows(k).push(values_view(rows.last()@)));
    }
}

/// WHERE on each row, in order.
fn keep_flags<A: Allocator>(rows: &[Vec<Value>], pred: &Option<Expr>, alloc: A) -> (r: Result<Vec<bool, A>, EvalError>)
    ensures
        or_oom(flags_view(r), keep_spec(vals_rows(rows@), *pred)),
{
    let ghost vr = vals_rows(rows@);
    let mut out: Vec<bool, A> = Vec::new_in(alloc);
    if out.try_reserve_exact(rows.len()).is_err() {
        return Err(EvalError::OutOfMemory);
    }
    let mut i: usize = 0;
    proof {
        assert(vr.take(0) =~= Seq::<Seq<Val>>::empty());
    }
    while i < rows.len()
        invariant
            i <= rows@.len(),
            vr == vals_rows(rows@),
            keep_spec(vr.take(i as int), *pred) == Ok::<Seq<bool>, EvalError>(out@),
        decreases rows.len() - i,
    {
        let ghost row = vr[i as int];
        proof {
            assert(vr.take(i + 1) =~= vr.take(i as int) + seq![row]);
            lemma_keep_split(vr.take(i as int), seq![row], *pred);
            lemma_keep_one(row, *pred);
        }
        let rv = ValuesRow { vals: rows[i].as_slice() };
        assert(rv.row() == row);
        match pred_exec(pred, &rv) {
            Err(e) => {
                proof {
                    assert(vr.take(i + 1) + vr.skip(i + 1) =~= vr);
                    lemma_keep_split(vr.take(i + 1), vr.skip(i + 1), *pred);
                }
                return Err(e);
            },
            Ok(b) => {
                let ghost before = out@;
                if try_push(&mut out, b).is_err() {
                    return Err(EvalError::OutOfMemory);
                }
                assert(out@ =~= before + seq![b]);
            },
        }
        i += 1;
    }
    proof {
        assert(vr.take(rows@.len() as int) =~= vr);
    }
    Ok(out)
}

/// Move the rows of `rows[lo..lo + ks.len()]` whose flag is set to
/// `rows[w..]`, in order, and return the end of the moved rows. Rows before
/// `w` and after the range stay.
fn compact<A: Allocator>(rows: &mut Vec<Vec<Value>, A>, w: usize, lo: usize, ks: &Vec<bool, A>) -> (w2: usize)
    requires
        w <= lo,
        lo + ks@.len() <= old(rows)@.len() <= usize::MAX,
    ensures
        final(rows)@.len() == old(rows)@.len(),
        w <= w2 <= lo + ks@.len(),
        final(rows)@.take(w as int) == old(rows)@.take(w as int),
        final(rows)@.subrange(w as int, w2 as int) == keep_rows(
            old(rows)@.subrange(lo as int, lo + ks@.len()),
            ks@,
        ),
        final(rows)@.subrange(lo + ks@.len(), old(rows)@.len() as int) == old(rows)@.subrange(
            lo + ks@.len(),
            old(rows)@.len() as int,
        ),
{
    let ghost o = rows@;
    let ghost src = o.subrange(lo as int, lo + ks@.len());
    let n = ks.len();
    let mut w2 = w;
    let mut j: usize = 0;
    proof {
        assert(src.take(0) =~= Seq::<Vec<Value>>::empty());
        assert(rows@.subrange(w as int, w as int) =~= Seq::<Vec<Value>>::empty());
        assert(rows@.subrange(lo as int, o.len() as int) =~= o.subrange(lo as int, o.len() as int));
    }
    while j < n
        invariant
            n == ks@.len(),
            j <= n,
            w <= w2 <= lo + j,
            lo + n <= o.len(),
            o.len() <= usize::MAX,
            src == o.subrange(lo as int, lo + n),
            rows@.len() == o.len(),
            rows@.take(w as int) == o.take(w as int),
            rows@.subrange(w as int, w2 as int) == keep_rows(src.take(j as int), ks@),
            rows@.subrange(lo + j, o.len() as int) == o.subrange(lo + j, o.len() as int),
        decreases n - j,
    {
        let ghost before = rows@;
        let ghost t = src.take(j + 1);
        proof {
            assert(t.drop_last() =~= src.take(j as int));
            assert(t.last() == src[j as int]);
            assert(src[j as int] == o[lo + j]);
            assert forall|i: int| lo + j <= i < o.len() implies before[i] == o[i] by {
                assert(before[i] == before.subrange(lo + j, o.len() as int)[i - lo - j]);
                assert(o[i] == o.subrange(lo + j, o.len() as int)[i - lo - j]);
            }
        }
        if ks[j] {
            let mut tmp: Vec<Value> = Vec::new();
            std::mem::swap(&mut rows[lo + j], &mut tmp);
            std::mem::swap(&mut rows[w2], &mut tmp);
            proof {
                assert(rows@[w2 as int] == o[lo + j]);
                assert(rows@.take(w as int) =~= o.take(w as int));
                assert(rows@.subrange(w as int, w2 + 1) =~= before.subrange(w as int, w2 as int).push(
                    o[lo + j],
                ));
                assert(rows@.subrange(lo + j + 1, o.len() as int) =~= o.subrange(lo + j + 1, o.len() as int));
            }
            w2 += 1;
        } else {
            proof {
                assert(rows@.subrange(lo + j + 1, o.len() as int) =~= o.subrange(lo + j + 1, o.len() as int));
            }
        }
        j += 1;
    }
    proof {
        assert(src.take(n as int) =~= src);
    }
    w2
}

/// The rows WHERE holds on, in order. Morsels of `morsel` rows evaluate
/// WHERE through `par_map`; then the kept rows move to the front, in order,
/// and the rest are dropped.
#[verifier::loop_isolation(false)]
pub fn filter_morsels<A: Allocator + Copy + Send + Sync>(
    rows: Vec<Vec<Value>, A>,
    pred: &Option<Expr>,
    morsel: usize,
    alloc: A,
) -> (r: Result<Vec<Vec<Value>, A>, EvalError>)
    ensures
        or_oom(rows_view(r), filter_spec(vals_rows(rows@), *pred)),
{
    let ghost o = rows@;
    let ghost vo = vals_rows(o);
    if pred.is_none() {
        proof {
            lemma_keep_none(vo);
            lemma_keep_rows_all(vo, keep_spec(vo, None)->Ok_0);
            lemma_rows_of_vals(o);
            assert(rows.deep_view() =~= rows_of(o));
        }
        return Ok(rows);
    }
    let bounds = morsel_bounds_in(rows.len(), morsel, alloc)?;
    let rs = rows.as_slice();
    let run = |b: (usize, usize)| -> (p: Result<Vec<bool, A>, EvalError>)
        requires
            b.0 <= b.1 <= rs@.len(),
        ensures
            or_oom(flags_view(p), keep_spec(vals_rows(rs@.subrange(b.0 as int, b.1 as int)), *pred)),
        { keep_flags(vstd::slice::slice_subrange(rs, b.0, b.1), pred, alloc) };
    assert forall|i: int| 0 <= i < bounds@.len() implies #[trigger] run.requires((bounds@[i],)) by {
        assert(bounds@[i].0 <= bounds@[i].1 <= rs@.len());
    }
    let parts = par_map(bounds.as_slice(), run);
    let ghost f = |x: Seq<Seq<Val>>| keep_spec(x, *pred);
    let ghost chunks = Seq::new(
        bounds@.len(),
        |i: int| vals_rows(o.subrange(bounds@[i].0 as int, bounds@[i].1 as int)),
    );
    let ghost specs = Seq::new(bounds@.len(), |i: int| f(chunks[i]));
    proof {
        assert forall|i: int| 0 <= i < specs.len() implies or_oom(flags_view(#[trigger] parts@[i]), specs[i]) by {
            assert(run.ensures((bounds@[i],), parts@[i]));
        }
        assert forall|a: Seq<Seq<Val>>, b: Seq<Seq<Val>>| #[trigger] f(a + b) == cat_res(f(a), f(b)) by {
            lemma_keep_split(a, b, *pred);
        }
        assert forall|k: int| 0 <= k <= specs.len() implies concat_res(#[trigger] specs.take(k)) == keep_spec(
            vals_rows(o.subrange(0, bstart(bounds@, k))),
            *pred,
        ) by {
            lemma_chunks(f, chunks, specs, k);
            lemma_vals_chunks(o, bounds@, chunks, k);
        }
        assert(specs.take(0) =~= Seq::<Result<Seq<bool>, EvalError>>::empty());
        assert(o.take(0) =~= Seq::<Vec<Value>>::empty());
    }
    let mut rows = rows;
    let mut w: usize = 0;
    let mut k: usize = 0;
    while k < parts.len()
        invariant
            k <= parts@.len(),
            parts@.len() == bounds@.len(),
            specs.len() == bounds@.len(),
            chunks.len() == bounds@.len(),
            o.len() == rows@.len(),
            vo == vals_rows(o),
            bounds_ok(bounds@, o.len() as int),
            forall|i: int| 0 <= i < specs.len() ==> or_oom(flags_view(#[trigger] parts@[i]), specs[i]),
            forall|i: int| 0 <= i < specs.len() ==> #[trigger] specs[i] == keep_spec(chunks[i], *pred),
            forall|i: int|
                0 <= i < chunks.len() ==> #[trigger] chunks[i] == vals_rows(
                    o.subrange(bounds@[i].0 as int, bounds@[i].1 as int),
                ),
            forall|i: int|
                0 <= i <= specs.len() ==> concat_res(#[trigger] specs.take(i)) == keep_spec(
                    vals_rows(o.subrange(0, bstart(bounds@, i))),
                    *pred,
                ),
            concat_res(specs.take(k as int)) is Ok,
            w <= bstart(bounds@, k as int),
            rows@.take(w as int) == keep_rows(
                o.take(bstart(bounds@, k as int)),
                concat_res(specs.take(k as int))->Ok_0,
            ),
            rows@.subrange(bstart(bounds@, k as int), o.len() as int) == o.subrange(
                bstart(bounds@, k as int),
                o.len() as int,
            ),
        decreases parts@.len() - k,
    {
        let ghost lo = bstart(bounds@, k as int);
        let ghost hi = bstart(bounds@, k + 1);
        let ghost kp = concat_res(specs.take(k as int))->Ok_0;
        proof {
            let s = specs.take(k + 1);
            assert(s.drop_last() =~= specs.take(k as int));
            assert(s.last() == specs[k as int]);
            assert(lo == bounds@[k as int].0);
            assert(hi == bounds@[k as int].1);
            lemma_keep_len(vals_rows(o.subrange(0, lo)), *pred);
            lemma_keep_len(chunks[k as int], *pred);
        }
        match &parts[k] {
            Err(e) => {
                proof {
                    assert(or_oom(flags_view(parts@[k as int]), specs[k as int]));
                    if *e != EvalError::OutOfMemory {
                        assert(specs[k as int] == Err::<Seq<bool>, EvalError>(*e));
                        assert(concat_res(specs.take(k + 1)) == Err::<Seq<bool>, EvalError>(*e));
                        lemma_concat_res_err(specs, k + 1);
                        assert(specs.take(specs.len() as int) =~= specs);
                        assert(o.subrange(0, o.len() as int) =~= o);
                        assert(bstart(bounds@, specs.len() as int) == o.len());
                    }
                }
                return Err(*e);
            },
            Ok(ks) => {
                let ghost before = rows@;
                let ghost w0 = w;
                proof {
                    assert(or_oom(flags_view(parts@[k as int]), specs[k as int]));
                    assert(specs[k as int] == Ok::<Seq<bool>, EvalError>(ks@));
                    assert(ks@.len() == hi - lo);
                    assert(kp.len() == lo);
                    assert(before.subrange(lo, hi) =~= before.subrange(lo, o.len() as int).subrange(0, hi - lo));
                    assert(o.subrange(lo, hi) =~= o.subrange(lo, o.len() as int).subrange(0, hi - lo));
                    assert(before.subrange(hi, o.len() as int) =~= before.subrange(lo, o.len() as int).subrange(
                        hi - lo,
                        o.len() - lo,
                    ));
                    assert(o.subrange(hi, o.len() as int) =~= o.subrange(lo, o.len() as int).subrange(
                        hi - lo,
                        o.len() - lo,
                    ));
                }
                w = compact(&mut rows, w, bounds[k].0, ks);
                proof {
                    assert(o.take(hi) =~= o.take(lo) + o.subrange(lo, hi));
                    lemma_keep_rows_cat(o.take(lo), o.subrange(lo, hi), kp, ks@);
                    assert(rows@.take(w as int) =~= rows@.take(w0 as int) + rows@.subrange(w0 as int, w as int));
                    assert(concat_res(specs.take(k + 1)) == Ok::<Seq<bool>, EvalError>(kp + ks@));
                }
            },
        }
        k += 1;
    }
    rows.truncate(w);
    proof {
        assert(specs.take(specs.len() as int) =~= specs);
        assert(o.subrange(0, o.len() as int) =~= o);
        assert(o.take(o.len() as int) =~= o);
        lemma_keep_rows_vals(o, concat_res(specs)->Ok_0);
        lemma_rows_of_vals(rows@);
        assert(rows.deep_view() =~= rows_of(rows@));
    }
    Ok(rows)
}

} // verus!
