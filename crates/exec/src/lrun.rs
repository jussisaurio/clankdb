//! Running a plan (DESIGN.md, Q2), and Theorem 3.
//!
//! * `run_plan` runs an `LPlan` over the tables of a snapshot. Its result
//!   refines the plan's meaning (`rel_ok`): the good rows as a bag when no
//!   evaluation fails, else an error of the meaning (or `OutOfMemory`).
//! * `run_query` runs the plan of a `Planned`, then ORDER BY (`sort_rows`),
//!   OFFSET, LIMIT and the output width, and its outcome is `allowed` on
//!   the snapshot for the query of the plan as bound.
//! * `theorem_query_results` (Theorem 3): a run of a plan that means the
//!   same as the query's body gives, sorted by the query's keys (ties in any
//!   order), then through OFFSET, LIMIT and the width, an outcome `allowed`
//!   for the query.
use crate::expr::*;
use crate::join::*;
use crate::lhash::*;
use crate::lplan::*;
use crate::lsort::*;
use crate::order::*;
#[cfg(verus_keep_ghost)]
use crate::refine::*;
use crate::select::*;
#[cfg(verus_keep_ghost)]
use clank_spec::bag::*;
use clank_spec::plan as sp;
#[cfg(verus_keep_ghost)]
use clank_spec::rewrite::*;
use clank_spec::*;
use std::alloc::Global;
use vstd::prelude::*;

verus! {

/// The snapshot of the tables `ts`: table `t` has the rows `ts[t]`, and
/// the widths `w`.
pub open spec fn snap(ts: Seq<Vec<Vec<Value>>>, w: Map<nat, nat>) -> sp::Db {
    sp::Db { rows: Map::new(Set::range(0, ts.len()), |t: nat| ts[t as int].deep_view()), widths: w }
}

/// The relation of rows that no evaluation failed on.
pub open spec fn whole(rows: Seq<sp::Row>) -> sp::Rel {
    sp::Rel { good: rows, errs: ISet::empty() }
}

/// A run result the meaning `m` allows: its good rows (as a bag) when no
/// evaluation fails, or one of its errors, or running out of memory.
pub open spec fn rel_ok(r: Result<Seq<sp::Row>, EvalError>, m: sp::Rel) -> bool {
    match r {
        Ok(rows) => sp::same(whole(rows), m),
        Err(e) => e == EvalError::OutOfMemory || names(e, m.errs),
    }
}

/// The query error of an evaluation error.
pub open spec fn query_err(e: EvalError) -> sp::QueryError {
    match fault_of(e) {
        Some(f) => sp::QueryError::Fault(f),
        None => sp::QueryError::OutOfMemory,
    }
}

/// The outcome of a query whose body's run gave `r`: the rows from OFFSET,
/// at most LIMIT, each cut to the query's width.
pub open spec fn finish(q: sp::Query, r: Result<Seq<sp::Row>, EvalError>) -> Result<
    Seq<sp::Row>,
    sp::QueryError,
> {
    match r {
        Ok(rows) => Ok(
            sp::trunc(rows.skip(q.offset as int).take(sp::wanted(q, rows.len()) as int), q.width),
        ),
        Err(e) => Err(query_err(e)),
    }
}

pub open spec fn query_view(r: Result<Vec<Vec<Value>>, sp::QueryError>) -> Result<
    Seq<sp::Row>,
    sp::QueryError,
> {
    match r {
        Ok(v) => Ok(v.deep_view()),
        Err(e) => Err(e),
    }
}

pub open spec fn opt_nat(x: Option<usize>) -> Option<nat> {
    match x {
        Some(k) => Some(k as nat),
        None => None,
    }
}

proof fn lemma_rel_ok_same(r: Result<Seq<sp::Row>, EvalError>, a: sp::Rel, b: sp::Rel)
    requires
        rel_ok(r, a),
        sp::same(a, b),
    ensures
        rel_ok(r, b),
{
}

/// `s` is the run result `r` in the order of `keys`: its rows sorted (ties
/// in any order), or its error.
pub open spec fn ordered(
    keys: Seq<sp::SortKey>,
    r: Result<Seq<sp::Row>, EvalError>,
    s: Result<Seq<sp::Row>, EvalError>,
) -> bool {
    match (r, s) {
        (Ok(a), Ok(b)) => b.to_multiset() == a.to_multiset() && sp::sorted(keys, b),
        (Err(e), Err(f)) => e == f,
        _ => false,
    }
}

/// Theorem 3: each outcome of a query is allowed on its snapshot. `run` is
/// the plan the executor ran (`Planned::plan` gives it with `equiv`), `r`
/// its result (`run_plan` gives it with `rel_ok`); the executor sorts it by
/// the query's keys (`sort_rows` gives `ordered`) and finishes it.
pub proof fn theorem_query_results(
    q: sp::Query,
    run: sp::Plan,
    db: sp::Db,
    r: Result<Seq<sp::Row>, EvalError>,
)
    requires
        sp::db_wf(db),
        sp::equiv(run, q.body, db.widths),
        rel_ok(r, sp::meaning(run, db)),
    ensures
        forall|s: Result<Seq<sp::Row>, EvalError>|
            #[trigger] ordered(q.order, r, s) ==> sp::allowed(q, db, finish(q, s)),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;

    assert forall|s: Result<Seq<sp::Row>, EvalError>| #[trigger]
        ordered(q.order, r, s) implies sp::allowed(q, db, finish(q, s)) by {
        let m = sp::meaning(run, db);
        if let (Ok(a), Ok(b)) = (r, s) {
            assert(sp::same(whole(b), whole(a)));
        }
        assert(rel_ok(s, m));
        lemma_query_sorted(q, run, db, s);
    }
}

/// Theorem 3 for a run whose rows come sorted.
proof fn lemma_query_sorted(q: sp::Query, run: sp::Plan, db: sp::Db, r: Result<Seq<sp::Row>, EvalError>)
    requires
        sp::db_wf(db),
        sp::equiv(run, q.body, db.widths),
        rel_ok(r, sp::meaning(run, db)),
        r matches Ok(rows) ==> sp::sorted(q.order, rows),
    ensures
        sp::allowed(q, db, finish(q, r)),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;

    let (a, b) = (sp::meaning(run, db), sp::meaning(q.body, db));
    assert(sp::same(a, b));
    lemma_rel_ok_same(r, a, b);
    match r {
        Ok(rows) => {
            assert(rows.to_multiset() == b.good.to_multiset());
            assert(rows.len() == b.good.len()) by {
                assert(rows.to_multiset().len() == rows.len());
                assert(b.good.to_multiset().len() == b.good.len());
            }
            let n = rows.len();
            let wn = sp::wanted(q, n);
            let p = rows.skip(q.offset as int).take(wn as int);
            if q.order.len() > 0 {
                assert(rows.skip(q.offset as int).take(wn as int) == p);
            } else {
                assert(p.len() == wn);
                assert(p.to_multiset().subset_of(rows.to_multiset())) by {
                    if wn == 0 {
                        assert forall|x: sp::Row| p.to_multiset().count(x) <= rows.to_multiset().count(
                            x,
                        ) by {
                            assert(!p.contains(x));
                        }
                    } else {
                        let (t, s) = (rows.take(q.offset as int), rows.skip((q.offset + wn) as int));
                        assert(rows =~= t + p + s);
                        lemma_bag_add(t + p, s);
                        lemma_bag_add(t, p);
                    }
                }
                assert(p.to_multiset().subset_of(b.good.to_multiset()));
            }
        },
        Err(e) => {},
    }
}

/// A run of Theorem 3's hypotheses: one table of one row, the query that
/// scans it, run as bound.
pub proof fn witness_query_results() {
    let row: sp::Row = seq![Val::Int(7)];
    let db = sp::Db { rows: map![0nat => seq![row]], widths: map![0nat => 1nat] };
    let q = sp::Query {
        body: sp::Plan::Scan(0),
        order: Seq::empty(),
        offset: 0,
        limit: None,
        width: 1,
    };
    assert(db.rows.dom() =~= db.widths.dom());
    assert(sp::db_wf(db));
    lemma_equiv_refl(q.body, db.widths);
    assert(sp::table(db, 0) == seq![row]);
    assert(ISet::<sp::Fault>::empty() =~= sp::meaning(q.body, db).errs);
    let r = Ok::<Seq<sp::Row>, EvalError>(seq![row]);
    assert(rel_ok(r, sp::meaning(q.body, db)));
    theorem_query_results(q, q.body, db, r);
}

/// `distinct_spec`, the order `distinct_rows` keeps, is the spec's `dedup`.
proof fn lemma_distinct_dedup(s: Seq<sp::Row>)
    ensures
        distinct_spec(s) == sp::dedup(s),
    decreases s.len(),
{
    if s.len() == 0 {
        assert(s =~= Seq::<sp::Row>::empty());
    } else {
        lemma_distinct_dedup(s.drop_last());
        lemma_dedup(s.drop_last(), s.last());
    }
}

/// A copy of `row`.
fn copy_row(row: &Vec<Value>) -> (r: Result<Vec<Value>, EvalError>)
    ensures
        match r {
            Ok(v) => v.deep_view() == row.deep_view(),
            Err(e) => e == EvalError::OutOfMemory,
        },
{
    let mut o: Vec<Value> = Vec::new();
    if o.try_reserve_exact(row.len()).is_err() {
        return Err(EvalError::OutOfMemory);
    }
    let mut k: usize = 0;
    while k < row.len()
        invariant
            0 <= k <= row@.len(),
            o@.len() == k,
            forall|q: int| 0 <= q < k ==> #[trigger] o@[q]@ == row@[q]@,
        decreases row@.len() - k,
    {
        if try_push(&mut o, row[k].clone_value()).is_err() {
            return Err(EvalError::OutOfMemory);
        }
        k += 1;
    }
    assert(o.deep_view() =~= row.deep_view());
    Ok(o)
}

/// A copy of `xs`.
fn copy_rows(xs: &Vec<Vec<Value>>) -> (r: Result<Vec<Vec<Value>>, EvalError>)
    ensures
        match r {
            Ok(v) => v.deep_view() == xs.deep_view(),
            Err(e) => e == EvalError::OutOfMemory,
        },
{
    let mut out: Vec<Vec<Value>> = Vec::new();
    let mut i: usize = 0;
    while i < xs.len()
        invariant
            0 <= i <= xs@.len(),
            out.deep_view() == xs.deep_view().take(i as int),
        decreases xs@.len() - i,
    {
        let row = copy_row(&xs[i])?;
        let ghost before = out.deep_view();
        if try_push(&mut out, row).is_err() {
            return Err(EvalError::OutOfMemory);
        }
        assert(out.deep_view() =~= before.push(xs.deep_view()[i as int]));
        assert(xs.deep_view().take(i + 1) =~= xs.deep_view().take(i as int).push(
            xs.deep_view()[i as int],
        ));
        i += 1;
    }
    assert(xs.deep_view().take(i as int) =~= xs.deep_view());
    Ok(out)
}

/// The rows of `xs` that `e` keeps (`mark`: does not drop), as `filter`
/// (`mark`) gives them.
fn filter_rows(e: &Expr, xs: Vec<Vec<Value>>, mark: bool) -> (r: Result<Vec<Vec<Value>>, EvalError>)
    ensures
        rel_ok(
            rows_view(r),
            if mark {
                sp::mark(lower(*e), whole(xs.deep_view()))
            } else {
                sp::filter(lower(*e), whole(xs.deep_view()))
            },
        ),
{
    let ghost xs0 = xs.deep_view();
    let ghost p = lower(*e);
    let ghost f = if mark {
        sp::passes(p)
    } else {
        sp::keeps(p)
    };
    let mut v = xs;
    let mut out: Vec<Vec<Value>> = Vec::new();
    let n = v.len();
    let mut i: usize = 0;
    while i < n
        invariant
            n == v@.len() == xs0.len(),
            xs0 == xs.deep_view(),
            0 <= i <= n,
            forall|j: int| i <= j < n ==> #[trigger] v@[j].deep_view() == xs0[j],
            out.deep_view() == xs0.take(i as int).filter(f),
            !mark ==> forall|j: int| 0 <= j < i ==> !(sp::holds(p, #[trigger] xs0[j]) is Fail),
            f == if mark {
                sp::passes(p)
            } else {
                sp::keeps(p)
            },
            p == lower(*e),
        decreases n - i,
    {
        let ghost row = xs0[i as int];
        let res = {
            let rv = ValuesRow { vals: v[i].as_slice() };
            proof {
                lemma_vv_deep(v@[i as int]);
            }
            test_in(e, &rv, true)
        };
        proof {
            lemma_ptest_refines(*e, row, true);
        }
        let keep = match res {
            Ok(b) => b,
            Err(x) => if mark {
                true
            } else {
                proof {
                    let f = fault_of(x)->Some_0;
                    assert(sp::fails(p)(xs0[i as int]).contains(f));
                    assert(sp::errs_over(xs0, sp::fails(p)).contains(f));
                }
                return Err(x);
            },
        };
        let ghost before = out.deep_view();
        if keep {
            let mut row_v: Vec<Value> = Vec::new();
            std::mem::swap(&mut v[i], &mut row_v);
            if try_push(&mut out, row_v).is_err() {
                return Err(EvalError::OutOfMemory);
            }
            assert(out.deep_view() =~= before.push(row));
        }
        proof {
            assert(xs0.take(i + 1) =~= xs0.take(i as int).push(row));
            xs0.take(i as int).lemma_filter_push(row, f);
        }
        i += 1;
    }
    proof {
        assert(xs0.take(n as int) =~= xs0);
        if !mark {
            let fe = sp::errs_over(xs0, sp::fails(p));
            assert forall|x: sp::Fault| !fe.contains(x) by {
                if fe.contains(x) {
                    let j = choose|j: int| 0 <= j < xs0.len() && #[trigger] sp::fails(p)(xs0[j]).contains(x);
                    assert(!(sp::holds(p, xs0[j]) is Fail));
                }
            }
            assert(ISet::<sp::Fault>::empty().union(fe) =~= ISet::<sp::Fault>::empty());
        }
    }
    Ok(out)
}

/// What `eval_list` gives is what the spec's projection gives.
pub(crate) proof fn lemma_eval_list_refines(es: Seq<Expr>, row: Seq<Val>)
    ensures
        match eval_list(es, row) {
            Ok(vs) => sp::proj_ok(lowers(es))(row) && vs == sp::proj_row(lowers(es))(row),
            Err(e) => names(e, sp::proj_errs(lowers(es))(row)),
        },
    decreases es.len(),
{
    let les = lowers(es);
    let v = sp::evs(les, row);
    if es.len() == 0 {
        assert(sp::evs_vals(v) =~= Seq::<Val>::empty());
    } else {
        let es1 = es.drop_last();
        lemma_eval_list_refines(es1, row);
        lemma_eval_refines(es.last(), row);
        let v1 = sp::evs(lowers(es1), row);
        assert(v1 =~= v.drop_last());
        assert(v[v.len() - 1] == sp::ev(lower(es.last()), row));
        match eval_list(es1, row) {
            Err(x) => {
                let f = fault_of(x)->Some_0;
                let j = choose|j: int| 0 <= j < v1.len() && #[trigger] sp::errs_of(v1[j]).contains(f);
                assert(sp::errs_of(v[j]).contains(f));
            },
            Ok(vs) => match eval(es.last(), row) {
                Err(x) => {
                    assert(sp::errs_of(v[v.len() - 1]).contains(fault_of(x)->Some_0));
                },
                Ok(y) => {
                    assert forall|j: int| 0 <= j < v.len() implies #[trigger] v[j] is Val by {
                        if j < v.len() - 1 {
                            assert(v1[j] is Val);
                        }
                    }
                    assert(sp::evs_vals(v) =~= vs.push(y));
                },
            },
        }
    }
}

/// The projection `es` of each row of `xs`, as `project` gives it.
fn project_rows(es: &Vec<Expr>, xs: &Vec<Vec<Value>>) -> (r: Result<Vec<Vec<Value>>, EvalError>)
    ensures
        rel_ok(rows_view(r), sp::project(lowers(es@), whole(xs.deep_view()))),
{
    let ghost xs0 = xs.deep_view();
    let ghost les = lowers(es@);
    let mut out: Vec<Vec<Value>> = Vec::new();
    let mut i: usize = 0;
    while i < xs.len()
        invariant
            0 <= i <= xs@.len(),
            xs0 == xs.deep_view(),
            les == lowers(es@),
            out.deep_view() == xs0.take(i as int).map_values(sp::proj_row(les)),
            forall|j: int| 0 <= j < i ==> #[trigger] sp::proj_ok(les)(xs0[j]),
        decreases xs@.len() - i,
    {
        let ghost row = xs0[i as int];
        let res = {
            let rv = ValuesRow { vals: xs[i].as_slice() };
            proof {
                lemma_vv_deep(xs@[i as int]);
            }
            eval_list_exec(es, &rv)
        };
        proof {
            lemma_eval_list_refines(es@, row);
        }
        let vs = match res {
            Ok(vs) => vs,
            Err(x) => {
                proof {
                    if x != EvalError::OutOfMemory {
                        assert(sp::proj_errs(les)(xs0[i as int]).contains(fault_of(x)->Some_0));
                    }
                }
                return Err(x);
            },
        };
        let ghost before = out.deep_view();
        if try_push(&mut out, vs).is_err() {
            return Err(EvalError::OutOfMemory);
        }
        proof {
            assert(out.deep_view() =~= before.push(sp::proj_row(les)(row)));
            assert(xs0.take(i + 1).map_values(sp::proj_row(les)) =~= xs0.take(i as int).map_values(
                sp::proj_row(les),
            ).push(sp::proj_row(les)(row)));
        }
        i += 1;
    }
    proof {
        assert(xs0.take(i as int) =~= xs0);
        lemma_filter_all(xs0, sp::proj_ok(les));
        let fe = sp::errs_over(xs0, sp::proj_errs(les));
        assert forall|x: sp::Fault| !fe.contains(x) by {
            if fe.contains(x) {
                let j = choose|j: int| 0 <= j < xs0.len() && #[trigger] sp::proj_errs(les)(xs0[j]).contains(x);
                assert(sp::proj_ok(les)(xs0[j]));
                let v = sp::evs(les, xs0[j]);
                let k = choose|k: int| 0 <= k < v.len() && #[trigger] sp::errs_of(v[k]).contains(x);
                assert(v[k] is Val);
            }
        }
        assert(ISet::<sp::Fault>::empty().union(fe) =~= ISet::<sp::Fault>::empty());
    }
    Ok(out)
}

/// Each row of `xs` followed by each row of `ys`.
fn cross_rows(xs: &Vec<Vec<Value>>, ys: &Vec<Vec<Value>>) -> (r: Result<Vec<Vec<Value>>, EvalError>)
    ensures
        match r {
            Ok(v) => v.deep_view() == xs.deep_view().flat_map(sp::pairs(ys.deep_view())),
            Err(e) => e == EvalError::OutOfMemory,
        },
{
    let ghost (xd, yd) = (xs.deep_view(), ys.deep_view());
    let ghost f = sp::pairs(yd);
    let mut out: Vec<Vec<Value>> = Vec::new();
    let mut i: usize = 0;
    while i < xs.len()
        invariant
            0 <= i <= xs@.len(),
            xd == xs.deep_view(),
            yd == ys.deep_view(),
            f == sp::pairs(yd),
            out.deep_view() == xd.take(i as int).flat_map(f),
        decreases xs@.len() - i,
    {
        let ghost base = out.deep_view();
        let ghost a = xd[i as int];
        let mut j: usize = 0;
        while j < ys.len()
            invariant
                0 <= i < xs@.len(),
                0 <= j <= ys@.len(),
                xd == xs.deep_view(),
                yd == ys.deep_view(),
                a == xd[i as int],
                out.deep_view() == base + yd.take(j as int).map_values(sp::after(a)),
            decreases ys@.len() - j,
        {
            proof {
                lemma_vv_deep(xs@[i as int]);
                lemma_vv_deep(ys@[j as int]);
            }
            let row = concat_row(xs[i].as_slice(), ys[j].as_slice())?;
            let ghost before = out.deep_view();
            if try_push(&mut out, row).is_err() {
                return Err(EvalError::OutOfMemory);
            }
            proof {
                assert(out.deep_view() =~= before.push(a + yd[j as int]));
                assert(yd.take(j + 1).map_values(sp::after(a)) =~= yd.take(j as int).map_values(
                    sp::after(a),
                ).push(a + yd[j as int]));
            }
            j += 1;
        }
        proof {
            assert(yd.take(j as int) =~= yd);
            assert(xd.take(i + 1) =~= xd.take(i as int).push(a));
            lemma_flat_map_push(xd.take(i as int), a, f);
        }
        i += 1;
    }
    assert(xd.take(i as int) =~= xd);
    Ok(out)
}

/// `e` reading column `i + n` where it read column `i`.
fn shift_by(e: &Expr, n: usize) -> (r: Option<Expr>)
    ensures
        r matches Some(x) ==> lower(x) == shift(lower(*e), n as nat),
    decreases e,
{
    proof {
        reveal_with_fuel(rename, 2);
    }
    match e {
        Expr::Col(i) => if *i <= usize::MAX - n {
            Some(Expr::Col(*i + n))
        } else {
            None
        },
        Expr::Lit(v) => Some(Expr::Lit(v.clone_value())),
        Expr::Unary(op, a) => match shift_by(a, n) {
            Some(x) => Some(Expr::Unary(*op, Box::new(x))),
            None => None,
        },
        Expr::Binary(op, a, b) => match shift_by(a, n) {
            Some(x) => match shift_by(b, n) {
                Some(y) => Some(Expr::Binary(*op, Box::new(x), Box::new(y))),
                None => None,
            },
            None => None,
        },
    }
}

/// Run `p` over the tables `ts`: its result refines the meaning of `p` on
/// the snapshot of `ts`. `g` is the allocator (the glue's `Global`).
pub fn run_plan(p: &LPlan, ts: &Vec<Vec<Vec<Value>>>, g: Global, Ghost(w): Ghost<Map<nat, nat>>) -> (r: Result<
    Vec<Vec<Value>>,
    EvalError,
>)
    ensures
        rel_ok(rows_view(r), sp::meaning(p@, snap(ts@, w))),
    decreases p,
{
    let ghost db = snap(ts@, w);
    match p {
        LPlan::Scan(t) => {
            proof {
                broadcast use vstd::set_lib::range_set_properties;

                assert(sp::table(db, *t as nat) == if (*t as nat) < ts@.len() {
                    ts@[*t as int].deep_view()
                } else {
                    seq![]
                });
            }
            if *t < ts.len() {
                copy_rows(&ts[*t])
            } else {
                let v: Vec<Vec<Value>> = Vec::new();
                assert(v.deep_view() =~= Seq::<sp::Row>::empty());
                Ok(v)
            }
        },
        LPlan::Filter(e, q) | LPlan::Mark(e, q) => {
            let mark = match p {
                LPlan::Mark(..) => true,
                _ => false,
            };
            let xs = run_plan(q, ts, g, Ghost(w))?;
            let ghost (wx, m) = (whole(xs.deep_view()), sp::meaning(q@, db));
            let r = filter_rows(e, xs, mark);
            proof {
                lemma_filter_congr(lower(*e), wx, m);
                if mark {
                    lemma_rel_ok_same(rows_view(r), sp::mark(lower(*e), wx), sp::mark(lower(*e), m));
                } else {
                    lemma_rel_ok_same(rows_view(r), sp::filter(lower(*e), wx), sp::filter(lower(*e), m));
                }
            }
            r
        },
        LPlan::Project(es, q) => {
            let xs = run_plan(q, ts, g, Ghost(w))?;
            let ghost (wx, m) = (whole(xs.deep_view()), sp::meaning(q@, db));
            let r = project_rows(es, &xs);
            proof {
                lemma_project_congr(lowers(es@), wx, m);
                lemma_rel_ok_same(rows_view(r), sp::project(lowers(es@), wx), sp::project(lowers(es@), m));
            }
            r
        },
        LPlan::Cross(l, rp) => {
            let xs = run_plan(l, ts, g, Ghost(w))?;
            let ys = run_plan(rp, ts, g, Ghost(w))?;
            let ghost (ml, mr) = (sp::meaning(l@, db), sp::meaning(rp@, db));
            let ghost (wx, wy) = (whole(xs.deep_view()), whole(ys.deep_view()));
            let r = cross_rows(&xs, &ys);
            proof {
                lemma_cross_congr(wx, ml, wy, mr);
                assert(ISet::<sp::Fault>::empty().union(ISet::<sp::Fault>::empty()) =~= ISet::<sp::Fault>::empty());
            }
            r
        },
        LPlan::Distinct(q) => {
            let xs = run_plan(q, ts, g, Ghost(w))?;
            let ghost (wx, m) = (whole(xs.deep_view()), sp::meaning(q@, db));
            let r = distinct_rows(xs, g);
            proof {
                lemma_distinct_dedup(wx.good);
                lemma_distinct_congr(wx, m);
                lemma_rel_ok_same(rows_view(r), sp::distinct(wx), sp::distinct(m));
            }
            r
        },
        LPlan::Aggregate(keys, aggs, q) => {
            let xs = run_plan(q, ts, g, Ghost(w))?;
            let ghost (wx, m) = (whole(xs.deep_view()), sp::meaning(q@, db));
            let ghost (lk, la) = (lowers(keys@), crate::lplan::aggs_view(aggs@));
            let r = crate::lagg::agg_rows(keys, aggs, &xs);
            proof {
                clank_spec::congr::lemma_aggregate_congr(lk, la, wx, m);
                lemma_rel_ok_same(rows_view(r), sp::aggregate(lk, la, wx), sp::aggregate(lk, la, m));
            }
            r
        },
        LPlan::Hash(lk, rk, n, bl, l, rp) => {
            let ghost (ml, mr) = (sp::meaning(l@, db), sp::meaning(rp@, db));
            let ghost k = eq_keys(lower(*lk), lower(*rk), *n as nat);
            proof {
                reveal_with_fuel(sp::meaning, 2);
                assert(sp::meaning(p@, db) == sp::mark(k, sp::cross(ml, mr)));
            }
            let xs = run_plan(l, ts, g, Ghost(w))?;
            let ys = run_plan(rp, ts, g, Ghost(w))?;
            let ghost (xd, yd) = (xs.deep_view(), ys.deep_view());
            let ghost (wx, wy) = (whole(xd), whole(yd));
            let ghost wc = whole(xd.flat_map(sp::pairs(yd)));
            let ghost cr = sp::cross(ml, mr);
            proof {
                lemma_cross_congr(wx, ml, wy, mr);
                assert(ISet::<sp::Fault>::empty().union(ISet::<sp::Fault>::empty()) =~= ISet::<sp::Fault>::empty());
                assert(sp::same(wc, cr));
                lemma_filter_congr(k, wc, cr);
            }
            // The planner makes a hash node only over left rows of `n`
            // columns and a left key that reads them.
            let r = if rows_len(&xs, *n) && crate::lplan::cols_below(lk, *n) {
                let r = if *bl {
                    hash_rows(rk, lk, &ys, &xs, true, g)
                } else {
                    hash_rows(lk, rk, &xs, &ys, false, g)
                };
                proof {
                    lemma_hash_rows(lower(*lk), lower(*rk), xd, yd, *n as nat, *bl);
                    assert(rel_ok(rows_view(r), sp::mark(k, wc)));
                }
                r
            } else {
                mark_cross(lk, rk, *n, &xs, &ys)
            };
            proof {
                lemma_rel_ok_same(rows_view(r), sp::mark(k, wc), sp::mark(k, cr));
            }
            r
        },
    }
}

/// The reference hash node: the mark of the key equality over the cross
/// product.
fn mark_cross(lk: &Expr, rk: &Expr, n: usize, xs: &Vec<Vec<Value>>, ys: &Vec<Vec<Value>>) -> (r: Result<
    Vec<Vec<Value>>,
    EvalError,
>)
    ensures
        rel_ok(
            rows_view(r),
            sp::mark(
                eq_keys(lower(*lk), lower(*rk), n as nat),
                whole(xs.deep_view().flat_map(sp::pairs(ys.deep_view()))),
            ),
        ),
{
    let c = cross_rows(xs, ys)?;
    let rk2 = match shift_by(rk, n) {
        Some(x) => x,
        None => return Err(EvalError::OutOfMemory),
    };
    let eq = Expr::Binary(BinOp::Eq, Box::new(copy_expr(lk)), Box::new(rk2));
    assert(lower(eq) == eq_keys(lower(*lk), lower(*rk), n as nat));
    filter_rows(&eq, c, true)
}

/// The rows of each table have the table's width.
fn shape_ok(ts: &Vec<Vec<Vec<Value>>>, ws: &Vec<usize>) -> (b: bool)
    ensures
        b ==> sp::db_wf(snap(ts@, wmap(ws@))),
{
    if ts.len() != ws.len() {
        return false;
    }
    let mut t: usize = 0;
    while t < ts.len()
        invariant
            ts@.len() == ws@.len(),
            0 <= t <= ts@.len(),
            forall|u: int, i: int|
                0 <= u < t && 0 <= i < ts@[u]@.len() ==> (#[trigger] ts@[u]@[i])@.len() == ws@[u],
        decreases ts@.len() - t,
    {
        let rows = &ts[t];
        let mut i: usize = 0;
        while i < rows.len()
            invariant
                ts@.len() == ws@.len(),
                0 <= t < ts@.len(),
                rows == ts@[t as int],
                0 <= i <= rows@.len(),
                forall|k: int| 0 <= k < i ==> (#[trigger] rows@[k])@.len() == ws@[t as int],
            decreases rows@.len() - i,
        {
            if rows[i].len() != ws[t] {
                return false;
            }
            i += 1;
        }
        t += 1;
    }
    proof {
        broadcast use vstd::set_lib::range_set_properties;

        let db = snap(ts@, wmap(ws@));
        assert(db.rows.dom() =~= db.widths.dom());
        assert forall|u: nat, i: int| db.rows.contains_key(u) && 0 <= i < db.rows[u].len() implies (
        #[trigger] db.rows[u][i]).len() == db.widths[u] by {
            assert(ts@[u as int]@[i]@.len() == ws@[u as int]);
        }
    }
    true
}

fn to_query_err(e: EvalError) -> (r: sp::QueryError)
    ensures
        r == query_err(e),
{
    match e {
        EvalError::Overflow => sp::QueryError::Fault(sp::Fault::Overflow),
        EvalError::DivByZero => sp::QueryError::Fault(sp::Fault::DivByZero),
        EvalError::TypeMismatch => sp::QueryError::Fault(sp::Fault::TypeMismatch),
        EvalError::BadColumn => sp::QueryError::Fault(sp::Fault::BadColumn),
        EvalError::OutOfMemory => sp::QueryError::OutOfMemory,
    }
}

/// The query of `pl`'s original plan with ORDER BY `keys`, OFFSET, LIMIT
/// and the width.
pub open spec fn query_of(
    pl: &Planned,
    keys: Seq<SortKey>,
    offset: usize,
    limit: Option<usize>,
    width: usize,
) -> sp::Query {
    sp::Query {
        body: pl.orig(),
        order: sp_keys(keys),
        offset: offset as nat,
        limit: opt_nat(limit),
        width: width as nat,
    }
}

/// Run the plan of `pl` over the tables `ts`, then ORDER BY `keys`,
/// OFFSET, LIMIT and the first `width` columns: an outcome `allowed` for
/// the query of the plan as bound. Tables whose rows do not have their
/// width give `Corrupt`, as do a sort key and a `width` beyond a row's.
pub fn run_query(
    pl: &Planned,
    ts: &Vec<Vec<Vec<Value>>>,
    g: Global,
    keys: &[SortKey],
    offset: usize,
    limit: Option<usize>,
    width: usize,
) -> (r: Result<Vec<Vec<Value>>, sp::QueryError>)
    ensures
        sp::allowed(query_of(pl, keys@, offset, limit, width), snap(ts@, pl.w()), query_view(r)),
{
    let ghost q = query_of(pl, keys@, offset, limit, width);
    let ghost db = snap(ts@, pl.w());
    if !shape_ok(ts, pl.widths()) {
        return Err(sp::QueryError::Corrupt);
    }
    let plan = pl.plan();
    let res = run_plan(plan, ts, g, Ghost(pl.w()));
    proof {
        theorem_query_results(q, plan@, db, rows_view(res));
    }
    let mut rows = match res {
        Ok(rows) => rows,
        Err(x) => {
            proof {
                assert(ordered(q.order, rows_view(res), rows_view(res)));
            }
            return Err(to_query_err(x));
        },
    };
    let ghost r0 = rows.deep_view();
    let nkeys = keys.len();
    if nkeys > 0 {
        if !keys_fit(keys, &rows) {
            return Err(sp::QueryError::Corrupt);
        }
        if sort_rows(keys, &mut rows).is_err() {
            return Err(sp::QueryError::OutOfMemory);
        }
        proof {
            lemma_sorted_spec(keys@, rows.deep_view());
        }
    } else {
        proof {
            assert(sp_keys(keys@) =~= Seq::<sp::SortKey>::empty());
        }
    }
    let ghost rd = rows.deep_view();
    proof {
        assert(ordered(q.order, Ok(r0), Ok(rd)));
    }
    let n = rows.len();
    let start = if offset < n {
        offset
    } else {
        n
    };
    let want = match limit {
        Some(k) => if k < n - start {
            k
        } else {
            n - start
        },
        None => n - start,
    };
    assert(want == sp::wanted(q, n as nat));
    let ghost pr = rd.skip(q.offset as int).take(want as int);
    let mut out: Vec<Vec<Value>> = Vec::new();
    let mut k: usize = 0;
    while k < want
        invariant
            n == rows@.len() == rd.len(),
            start + want <= n,
            want > 0 ==> start == offset,
            0 <= k <= want,
            forall|j: int| start + k <= j < n ==> #[trigger] rows@[j].deep_view() == rd[j],
            out.deep_view() == sp::trunc(pr.take(k as int), width as nat),
            pr == rd.skip(q.offset as int).take(want as int),
            q.offset == offset,
            q.width == width,
        decreases want - k,
    {
        let mut v: Vec<Value> = Vec::new();
        std::mem::swap(&mut rows[start + k], &mut v);
        if v.len() < width {
            return Err(sp::QueryError::Corrupt);
        }
        let ghost full = v.deep_view();
        v.truncate(width);
        let ghost before = out.deep_view();
        if try_push(&mut out, v).is_err() {
            return Err(sp::QueryError::OutOfMemory);
        }
        proof {
            assert(pr[k as int] == rd[start + k]);
            assert(full.take(width as int) =~= v.deep_view());
            assert(out.deep_view() =~= before.push(pr[k as int].take(width as int)));
            assert(pr.take(k + 1) =~= pr.take(k as int).push(pr[k as int]));
            assert(sp::trunc(pr.take(k + 1), width as nat) =~= sp::trunc(pr.take(k as int), width as nat).push(
                pr[k as int].take(width as int),
            ));
        }
        k += 1;
    }
    assert(pr.take(want as int) =~= pr);
    Ok(out)
}

} // verus!
