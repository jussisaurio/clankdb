//! The LEFT, semi and anti join of a plan's join node (DESIGN.md, Q2).
//!
//! * `join_one` gives the rows of one left row (`join_rows`) from its
//!   candidates: the left row with each right row that ON may keep or fail
//!   on. It evaluates ON on each candidate; a failing one is the join's
//!   error.
//! * `join_exec` runs `join_one` on each left row in order. When ON is the
//!   equality of a key over the left row and a key over the right row
//!   (`eq_keys`), the candidates are the pairs the hash build of the right
//!   rows finds (`probe_row`), which ON does not drop
//!   (`lemma_eq_keys`); otherwise they are all the pairs.
use crate::expr::*;
#[cfg(verus_keep_ghost)]
use crate::join::lemma_vv_deep;
use crate::join::{concat_row, pad_row};
use crate::lhash::*;
use crate::lplan::*;
#[cfg(verus_keep_ghost)]
use crate::lrun::*;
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

/// The errors of the pairs of the left row `a` with the right rows `ys`.
pub open spec fn pair_errs(on: sp::Expr, a: sp::Row, ys: Seq<sp::Row>) -> ISet<sp::Fault> {
    sp::errs_over(ys, |b: sp::Row| sp::out_errs(sp::holds(on, a + b)))
}

/// The keys of `on` when it is the equality of a key over the first `n`
/// columns and a key over the rest: the left key and the unshifted right
/// key.
fn on_keys(on: &Expr, n: usize) -> (r: Option<(Expr, Expr)>)
    ensures
        r matches Some((x, y)) ==> lower(*on) == eq_keys(lower(x), lower(y), n as nat) && cols_lt(
            lower(x),
            n as nat,
        ),
{
    match on {
        Expr::Binary(BinOp::Eq, a, b) => if cols_below(a, n) {
            match unshift(b, n) {
                Some(y) => Some((copy_expr(a), y)),
                None => None,
            }
        } else {
            None
        },
        _ => None,
    }
}

/// Right rows, and which of them are candidates.
type Cands = (Seq<sp::Row>, spec_fn(sp::Row) -> bool);

/// Add the rows the left row `a` gives (`join_rows`) from the candidates
/// `cs`: `a` with each right row of `ys` that `f` keeps, where `on` drops
/// `a` with every other right row (`yf` is `(ys, f)`).
fn join_one(
    k: &sp::JoinKind,
    on: &Expr,
    a: &[Value],
    cs: Vec<Vec<Value>>,
    m: usize,
    out: &mut Vec<Vec<Value>>,
    Ghost(yf): Ghost<Cands>,
) -> (r: Result<(), EvalError>)
    requires
        cs.deep_view() == yf.0.filter(yf.1).map_values(sp::after(values_view(a@))),
        forall|i: int|
            0 <= i < yf.0.len() ==> #[trigger] (yf.1)(yf.0[i]) || sp::holds(
                lower(*on),
                values_view(a@) + yf.0[i],
            ) is Drop,
    ensures
        match r {
            Ok(()) => final(out).deep_view() == old(out).deep_view() + sp::join_rows(
                *k,
                lower(*on),
                values_view(a@),
                whole(yf.0),
                m as nat,
            ) && forall|i: int|
                0 <= i < yf.0.len() ==> !(sp::holds(lower(*on), values_view(a@) + #[trigger] yf.0[i]) is Fail),
            Err(e) => e == EvalError::OutOfMemory || names(e, pair_errs(lower(*on), values_view(a@), yf.0)),
        },
{
    let ghost ys = yf.0;
    let ghost f = yf.1;
    let ghost av = values_view(a@);
    let ghost p = lower(*on);
    let ghost cd = cs.deep_view();
    let ghost kc = sp::keeps(p);
    let ghost out0 = out.deep_view();
    let ghost ysf = ys.filter(f);
    let left = match k {
        sp::JoinKind::Left => true,
        _ => false,
    };
    let mut v = cs;
    let n = v.len();
    let mut hits: usize = 0;
    let mut i: usize = 0;
    while i < n
        invariant
            n == v@.len() == cd.len(),
            0 <= i <= n,
            forall|j: int| i <= j < n ==> #[trigger] v@[j].deep_view() == cd[j],
            hits == cd.take(i as int).filter(kc).len(),
            left ==> out.deep_view() == out0 + cd.take(i as int).filter(kc),
            !left ==> out.deep_view() == out0,
            forall|j: int| 0 <= j < i ==> !(sp::holds(p, #[trigger] cd[j]) is Fail),
            left == (*k is Left),
            kc == sp::keeps(p),
            p == lower(*on),
            av == values_view(a@),
            ys == yf.0,
            f == yf.1,
            ysf == ys.filter(f),
            cd == ysf.map_values(sp::after(av)),
        decreases n - i,
    {
        let ghost row = cd[i as int];
        let res = {
            let rv = ValuesRow { vals: v[i].as_slice() };
            proof {
                lemma_vv_deep(v@[i as int]);
            }
            test_in(on, &rv, true)
        };
        proof {
            lemma_ptest_refines(*on, row, true);
        }
        let keep = match res {
            Ok(b) => b,
            Err(x) => {
                proof {
                    let fl = fault_of(x)->Some_0;
                    let b = ysf[i as int];
                    assert(ysf.contains(b));
                    ys.lemma_filter_contains_rev(f, b);
                    let q = choose|q: int| 0 <= q < ys.len() && ys[q] == b;
                    assert(row == av + ys[q]);
                    let fe = |b: sp::Row| sp::out_errs(sp::holds(p, av + b));
                    assert(fe(ys[q]).contains(fl));
                    assert(pair_errs(p, av, ys).contains(fl));
                }
                return Err(x);
            },
        };
        let ghost before = out.deep_view();
        if keep {
            hits += 1;
            if left {
                let mut row_v: Vec<Value> = Vec::new();
                std::mem::swap(&mut v[i], &mut row_v);
                if try_push(out, row_v).is_err() {
                    return Err(EvalError::OutOfMemory);
                }
                assert(out.deep_view() =~= before.push(row));
            }
        }
        proof {
            assert(cd.take(i + 1) =~= cd.take(i as int).push(row));
            cd.take(i as int).lemma_filter_push(row, kc);
            if left && keep {
                assert(out0 + cd.take(i + 1).filter(kc) =~= (out0 + cd.take(i as int).filter(kc)).push(
                    row,
                ));
            }
        }
        i += 1;
    }
    let ghost kb = |b: sp::Row| sp::holds(p, av + b) is Keep;
    let ghost matched = ys.filter(kb);
    let ghost g = |b: sp::Row| kc(sp::after(av)(b));
    let ghost fg = |b: sp::Row| f(b) && g(b);
    proof {
        assert(cd.take(n as int) =~= cd);
        // The candidates ON keeps are `a` with the right rows it keeps.
        lemma_map_filter(ysf, sp::after(av), kc);
        assert(cd.filter(kc) == ysf.filter(g).map_values(sp::after(av)));
        lemma_filter_filter(ys, f, g);
        assert(ysf.filter(g) == ys.filter(fg));
        assert forall|q: int| 0 <= q < ys.len() implies #[trigger] fg(ys[q]) == kb(ys[q]) by {
            if !f(ys[q]) {
                assert(sp::holds(p, av + ys[q]) is Drop);
            }
        }
        lemma_filter_ext(ys, fg, kb);
        assert(cd.filter(kc) == matched.map_values(sp::after(av)));
        // No pair fails: a right row `f` keeps is a candidate.
        assert forall|q: int| 0 <= q < ys.len() implies !(sp::holds(p, av + #[trigger] ys[q]) is Fail) by {
            if f(ys[q]) {
                ys.lemma_filter_contains(f, q);
                let j = choose|j: int| 0 <= j < ysf.len() && ysf[j] == ys[q];
                assert(cd[j] == av + ys[q]);
            }
        }
        assert(!(exists|q: int| 0 <= q < ys.len() && #[trigger] sp::holds(p, av + ys[q]) is Fail));
        assert(whole(ys).errs =~= ISet::<sp::Fault>::empty());
        assert(whole(ys).errs.is_empty());
        assert(matched.len() == hits);
    }
    let ghost jr = sp::join_rows(*k, p, av, whole(ys), m as nat);
    match k {
        sp::JoinKind::Left => {
            if hits == 0 {
                let row = pad_row(a, m)?;
                let ghost before = out.deep_view();
                if try_push(out, row).is_err() {
                    return Err(EvalError::OutOfMemory);
                }
                proof {
                    assert(av + crate::join::nulls(m as nat) =~= av + sp::nulls(m as nat));
                    assert(jr =~= seq![av + sp::nulls(m as nat)]);
                    assert(out.deep_view() =~= out0 + jr);
                }
            } else {
                proof {
                    assert(matched.map_values(sp::after(av)) =~= matched.map_values(|b: sp::Row| av + b));
                    assert(out.deep_view() =~= out0 + jr);
                }
            }
        },
        sp::JoinKind::Semi => {
            if hits > 0 {
                let row = pad_row(a, 0)?;
                if try_push(out, row).is_err() {
                    return Err(EvalError::OutOfMemory);
                }
                proof {
                    assert(av + crate::join::nulls(0) =~= av);
                    assert(out.deep_view() =~= out0 + jr);
                }
            } else {
                assert(out.deep_view() =~= out0 + jr);
            }
        },
        sp::JoinKind::Anti => {
            if hits == 0 {
                let row = pad_row(a, 0)?;
                if try_push(out, row).is_err() {
                    return Err(EvalError::OutOfMemory);
                }
                proof {
                    assert(av + crate::join::nulls(0) =~= av);
                    assert(out.deep_view() =~= out0 + jr);
                }
            } else {
                assert(out.deep_view() =~= out0 + jr);
            }
        },
    }
    Ok(())
}

/// The candidates of the left row `a`: `a` with each right row.
fn all_pairs(a: &[Value], ys: &Vec<Vec<Value>>) -> (r: Result<Vec<Vec<Value>>, EvalError>)
    ensures
        match r {
            Ok(v) => v.deep_view() == ys.deep_view().map_values(sp::after(values_view(a@))),
            Err(e) => e == EvalError::OutOfMemory,
        },
{
    let ghost yd = ys.deep_view();
    let ghost av = values_view(a@);
    let mut out: Vec<Vec<Value>> = Vec::new();
    let mut j: usize = 0;
    while j < ys.len()
        invariant
            0 <= j <= ys@.len(),
            yd == ys.deep_view(),
            av == values_view(a@),
            out.deep_view() == yd.take(j as int).map_values(sp::after(av)),
        decreases ys@.len() - j,
    {
        proof {
            lemma_vv_deep(ys@[j as int]);
        }
        let row = concat_row(a, ys[j].as_slice())?;
        let ghost before = out.deep_view();
        if try_push(&mut out, row).is_err() {
            return Err(EvalError::OutOfMemory);
        }
        proof {
            assert(out.deep_view() =~= before.push(av + yd[j as int]));
            assert(yd.take(j + 1).map_values(sp::after(av)) =~= yd.take(j as int).map_values(
                sp::after(av),
            ).push(av + yd[j as int]));
        }
        j += 1;
    }
    assert(yd.take(j as int) =~= yd);
    Ok(out)
}

/// The LEFT, semi or anti join (`k`) of the left rows `xs` and the right
/// rows `ys` on `on`, the right rows of `m` columns.
pub(crate) fn join_exec(
    k: &sp::JoinKind,
    on: &Expr,
    xs: &Vec<Vec<Value>>,
    ys: &Vec<Vec<Value>>,
    m: usize,
    g: Global,
) -> (r: Result<Vec<Vec<Value>>, EvalError>)
    ensures
        rel_ok(
            rows_view(r),
            sp::join(*k, lower(*on), whole(xs.deep_view()), whole(ys.deep_view()), m as nat),
        ),
{
    let ghost xd = xs.deep_view();
    let ghost yd = ys.deep_view();
    let ghost p = lower(*on);
    let ghost jr = |a: sp::Row| sp::join_rows(*k, p, a, whole(yd), m as nat);
    let ghost pe = |a: sp::Row| sp::errs_over(yd, |b: sp::Row| sp::out_errs(sp::holds(p, a + b)));
    let ghost spec = sp::join(*k, p, whole(xd), whole(yd), m as nat);
    let n = if xs.is_empty() {
        0
    } else {
        xs[0].len()
    };
    let keys = if rows_len(xs, n) {
        on_keys(on, n)
    } else {
        None
    };
    let side = match &keys {
        Some((_, y)) => Some(build(y, ys, g)?),
        None => None,
    };
    let mut out: Vec<Vec<Value>> = Vec::new();
    proof {
        lemma_flat_map_empty(xd.take(0), jr);
        assert(out.deep_view() =~= Seq::<sp::Row>::empty());
    }
    let mut i: usize = 0;
    while i < xs.len()
        invariant
            0 <= i <= xs@.len(),
            xd == xs.deep_view(),
            yd == ys.deep_view(),
            p == lower(*on),
            jr == |a: sp::Row| sp::join_rows(*k, p, a, whole(yd), m as nat),
            pe == |a: sp::Row| sp::errs_over(yd, |b: sp::Row| sp::out_errs(sp::holds(p, a + b))),
            spec == sp::join(*k, p, whole(xd), whole(yd), m as nat),
            out.deep_view() == xd.take(i as int).flat_map(jr),
            forall|q: int, j: int|
                0 <= q < i && 0 <= j < yd.len() ==> !(#[trigger] sp::holds(p, xd[q] + yd[j]) is Fail),
            keys matches Some((x, y)) ==> {
                &&& all_len(xd, n as nat)
                &&& p == eq_keys(lower(x), lower(y), n as nat)
                &&& cols_lt(lower(x), n as nat)
                &&& side matches Some(b) && b.wf(lower(y)) && b.rows.deep_view() == yd
            },
        decreases xs@.len() - i,
    {
        let a = xs[i].as_slice();
        let ghost av = xd[i as int];
        proof {
            lemma_vv_deep(xs@[i as int]);
            assert(values_view(a@) == av);
        }
        let ghost mut f: spec_fn(sp::Row) -> bool = |b: sp::Row| true;
        let cs = match (&keys, &side) {
            (Some((x, _)), Some(b)) => {
                let ghost (lx, ly) = (lower(*x), lower(keys->Some_0.1));
                let mut cs: Vec<Vec<Value>> = Vec::new();
                match probe_row(x, Ghost(ly), a, b, false, &mut cs) {
                    Ok(()) => {},
                    Err(e) => return Err(e),
                }
                proof {
                    f = passing(lx, ly, av);
                    let em = emit(lx, ly, av, false);
                    assert forall|q: int| 0 <= q < yd.len() implies #[trigger] em(yd[q]) == if f(yd[q]) {
                        seq![sp::after(av)(yd[q])]
                    } else {
                        Seq::<sp::Row>::empty()
                    } by {}
                    lemma_filter_map_flat_map(yd, f, sp::after(av), em);
                    assert(cs.deep_view() =~= yd.filter(f).map_values(sp::after(av)));
                    assert forall|q: int| 0 <= q < yd.len() implies #[trigger] f(yd[q]) || sp::holds(
                        p,
                        av + yd[q],
                    ) is Drop by {
                        assert(av.len() == n);
                        lemma_eq_keys(lx, ly, av, yd[q]);
                    }
                }
                cs
            },
            _ => {
                let cs = all_pairs(a, ys)?;
                proof {
                    lemma_filter_all(yd, f);
                }
                cs
            },
        };
        match join_one(k, on, a, cs, m, &mut out, Ghost((yd, f))) {
            Ok(()) => {},
            Err(e) => {
                proof {
                    if e != EvalError::OutOfMemory {
                        let fl = fault_of(e)->Some_0;
                        assert(pe(xd[i as int]).contains(fl));
                        assert(sp::errs_over(xd, pe).contains(fl));
                        assert(spec.errs.contains(fl));
                    }
                }
                return Err(e);
            },
        }
        proof {
            assert(xd.take(i + 1) =~= xd.take(i as int).push(av));
            lemma_flat_map_push(xd.take(i as int), av, jr);
        }
        i += 1;
    }
    proof {
        assert(xd.take(i as int) =~= xd);
        assert forall|fl: sp::Fault| !spec.errs.contains(fl) by {
            if sp::errs_over(xd, pe).contains(fl) {
                let q = choose|q: int| 0 <= q < xd.len() && #[trigger] pe(xd[q]).contains(fl);
                let j = choose|j: int|
                    0 <= j < yd.len() && #[trigger] sp::out_errs(sp::holds(p, xd[q] + yd[j])).contains(fl);
                assert(!(sp::holds(p, xd[q] + yd[j]) is Fail));
            }
        }
        assert(spec.errs =~= ISet::<sp::Fault>::empty());
        assert(spec.good == out.deep_view());
    }
    Ok(out)
}

} // verus!
