//! Exec evaluation refines the meaning of expressions (DESIGN.md, Q2):
//! `eval` gives the value `clank_spec::plan::ev` gives the lowered
//! expression (`lower`), or an error in the set it fails with
//! (`lemma_eval_refines`); a predicate (`ptest`, so WHERE, ON and HAVING)
//! keeps, drops or fails as `test` does (`lemma_ptest_refines`).
// The file is all ghost code, which rustc builds erase.
#[cfg(verus_keep_ghost)]
use crate::expr::*;
#[cfg(verus_keep_ghost)]
use crate::lplan::*;
#[cfg(verus_keep_ghost)]
use crate::select::*;
#[cfg(verus_keep_ghost)]
use clank_spec::keyenc::*;
#[cfg(verus_keep_ghost)]
use clank_spec::plan as sp;
#[cfg(verus_keep_ghost)]
use clank_spec::*;
use vstd::prelude::*;

verus! {

/// The spec error an exec error reports; `None` for running out of memory,
/// which the spec allows in place of any outcome.
pub open spec fn fault_of(e: EvalError) -> Option<sp::Fault> {
    match e {
        EvalError::Overflow => Some(sp::Fault::Overflow),
        EvalError::DivByZero => Some(sp::Fault::DivByZero),
        EvalError::TypeMismatch => Some(sp::Fault::TypeMismatch),
        EvalError::BadColumn => Some(sp::Fault::BadColumn),
        EvalError::OutOfMemory => None,
    }
}

/// `e` is one of the errors in `s`.
pub open spec fn names(e: EvalError, s: ISet<sp::Fault>) -> bool {
    fault_of(e) matches Some(f) && s.contains(f)
}

/// An evaluation result the spec allows for `v`: its value, or an error in
/// the set `v` fails with.
pub open spec fn ev_refines(r: Result<Val, EvalError>, v: sp::Ev) -> bool {
    match r {
        Ok(x) => v == sp::Ev::Val(x),
        Err(e) => v matches sp::Ev::Fail(s) && names(e, s),
    }
}

/// A test result the spec allows for `o`: keep, drop, or an error in the
/// set `o` fails with.
pub open spec fn out_refines(r: Result<bool, EvalError>, o: sp::Out) -> bool {
    match r {
        Ok(true) => o is Keep,
        Ok(false) => o is Drop,
        Err(e) => o matches sp::Out::Fail(s) && names(e, s),
    }
}

/// The spec comparison of a comparison operator.
pub open spec fn cmp_of(op: BinOp) -> sp::Cmp {
    match op {
        BinOp::Eq => sp::Cmp::Eq,
        BinOp::Ne => sp::Cmp::Ne,
        BinOp::Lt => sp::Cmp::Lt,
        BinOp::Le => sp::Cmp::Le,
        BinOp::Gt => sp::Cmp::Gt,
        _ => sp::Cmp::Ge,
    }
}

/// The spec arithmetic of an arithmetic operator.
pub open spec fn arith_of(op: BinOp) -> sp::Arith {
    match op {
        BinOp::Add => sp::Arith::Add,
        BinOp::Sub => sp::Arith::Sub,
        BinOp::Mul => sp::Arith::Mul,
        BinOp::Div => sp::Arith::Div,
        _ => sp::Arith::Rem,
    }
}

/// The exec AND of two evaluation results (the AND arm of `eval`).
pub open spec fn and_res(a: Result<Val, EvalError>, b: Result<Val, EvalError>) -> Result<Val, EvalError> {
    match a {
        Err(x) => match b {
            Ok(Val::Bool(false)) => Ok(Val::Bool(false)),
            _ => Err(x),
        },
        Ok(Val::Bool(false)) => Ok(Val::Bool(false)),
        Ok(Val::Bool(true)) => match b {
            Err(x) => Err(x),
            Ok(Val::Bool(y)) => Ok(Val::Bool(y)),
            Ok(Val::Null) => Ok(Val::Null),
            Ok(_) => Err(EvalError::TypeMismatch),
        },
        Ok(Val::Null) => match b {
            Err(x) => Err(x),
            Ok(Val::Bool(false)) => Ok(Val::Bool(false)),
            Ok(Val::Bool(true)) => Ok(Val::Null),
            Ok(Val::Null) => Ok(Val::Null),
            Ok(_) => Err(EvalError::TypeMismatch),
        },
        Ok(_) => match b {
            Ok(Val::Bool(false)) => Ok(Val::Bool(false)),
            _ => Err(EvalError::TypeMismatch),
        },
    }
}

/// The exec OR of two evaluation results (the OR arm of `eval`).
pub open spec fn or_res(a: Result<Val, EvalError>, b: Result<Val, EvalError>) -> Result<Val, EvalError> {
    match a {
        Err(x) => match b {
            Ok(Val::Bool(true)) => Ok(Val::Bool(true)),
            _ => Err(x),
        },
        Ok(Val::Bool(true)) => Ok(Val::Bool(true)),
        Ok(Val::Bool(false)) => match b {
            Err(x) => Err(x),
            Ok(Val::Bool(y)) => Ok(Val::Bool(y)),
            Ok(Val::Null) => Ok(Val::Null),
            Ok(_) => Err(EvalError::TypeMismatch),
        },
        Ok(Val::Null) => match b {
            Err(x) => Err(x),
            Ok(Val::Bool(true)) => Ok(Val::Bool(true)),
            Ok(Val::Bool(false)) => Ok(Val::Null),
            Ok(Val::Null) => Ok(Val::Null),
            Ok(_) => Err(EvalError::TypeMismatch),
        },
        Ok(_) => match b {
            Ok(Val::Bool(true)) => Ok(Val::Bool(true)),
            _ => Err(EvalError::TypeMismatch),
        },
    }
}

/// The test of an evaluated predicate (the last arm of the spec's `test`).
pub open spec fn test_ev(v: sp::Ev, t: bool) -> sp::Out {
    match sp::as_bool(v) {
        sp::Ev::Val(Val::Bool(x)) => if x == t {
            sp::Out::Keep
        } else {
            sp::Out::Drop
        },
        sp::Ev::Val(_) => sp::Out::Drop,
        sp::Ev::Fail(s) => sp::Out::Fail(s),
    }
}

/// `bytes_cmp` is the order `bytes_lt`.
proof fn lemma_bytes_order(x: Seq<u8>, y: Seq<u8>)
    ensures
        (bytes_cmp(x, y) < 0) == bytes_lt(x, y),
        (bytes_cmp(x, y) > 0) == bytes_lt(y, x),
        (bytes_cmp(x, y) == 0) == (x == y),
    decreases x.len(),
{
    if x.len() > 0 && y.len() > 0 {
        lemma_bytes_order(x.drop_first(), y.drop_first());
        if x[0] == y[0] && x.drop_first() == y.drop_first() {
            assert forall|i: int| 0 <= i < x.len() implies x[i] == y[i] by {
                if i > 0 {
                    assert(x[i] == x.drop_first()[i - 1]);
                    assert(y[i] == y.drop_first()[i - 1]);
                }
            }
            assert(x =~= y);
        }
        if x == y {
            assert(x.drop_first() =~= y.drop_first());
        }
    } else if x.len() == 0 && y.len() == 0 {
        assert(x =~= y);
    }
}

/// A comparison of two non-NULL values gives the spec's `compare`.
proof fn lemma_compare(op: BinOp, a: Val, b: Val)
    requires
        is_cmp(op),
        !(a is Null),
        !(b is Null),
    ensures
        ev_refines(eval_binary(op, a, b), sp::compare(cmp_of(op), a, b)),
{
    match (a, b) {
        (Val::Text(x), Val::Text(y)) => {
            lemma_bytes_order(x, y);
        },
        _ => {},
    }
}

/// Checked arithmetic gives the spec's `arith`.
proof fn lemma_arith(op: BinOp, x: i64, y: i64)
    requires
        is_arith(op),
    ensures
        ev_refines(arith(op, x, y), sp::arith(arith_of(op), x, y)),
{
    if y != 0 {
        assert(tdiv(x as int, y as int) == sp::tdiv(x as int, y as int));
        assert(trem(x as int, y as int) == x - y * sp::tdiv(x as int, y as int));
    }
}

proof fn lemma_and_refines(ra: Result<Val, EvalError>, rb: Result<Val, EvalError>, ea: sp::Ev, eb: sp::Ev)
    requires
        ev_refines(ra, ea),
        ev_refines(rb, eb),
    ensures
        ev_refines(and_res(ra, rb), sp::and(ea, eb)),
{
}

proof fn lemma_or_refines(ra: Result<Val, EvalError>, rb: Result<Val, EvalError>, ea: sp::Ev, eb: sp::Ev)
    requires
        ev_refines(ra, ea),
        ev_refines(rb, eb),
    ensures
        ev_refines(or_res(ra, rb), sp::or(ea, eb)),
{
}

proof fn lemma_truth_refines(r: Result<Val, EvalError>, v: sp::Ev, t: bool)
    requires
        ev_refines(r, v),
    ensures
        out_refines(truth(r, t), test_ev(v, t)),
{
}

/// A strict operator on two results that refine `ea` and `eb`.
proof fn lemma_strict_refines(
    op: BinOp,
    ra: Result<Val, EvalError>,
    rb: Result<Val, EvalError>,
    ea: sp::Ev,
    eb: sp::Ev,
    f: spec_fn(Val, Val) -> sp::Ev,
)
    requires
        ev_refines(ra, ea),
        ev_refines(rb, eb),
        forall|x: Val, y: Val|
            !(x is Null) && !(y is Null) ==> ev_refines(#[trigger] eval_binary(op, x, y), f(x, y)),
    ensures
        ev_refines(
            match ra {
                Err(x) => Err(x),
                Ok(va) => match rb {
                    Err(x) => Err(x),
                    Ok(vb) => eval_binary(op, va, vb),
                },
            },
            sp::strict(ea, eb, f),
        ),
{
    match (ra, rb) {
        (Ok(va), Ok(vb)) => {
            if !(va is Null) && !(vb is Null) {
                assert(ev_refines(eval_binary(op, va, vb), f(va, vb)));
            }
        },
        _ => {},
    }
}

/// THEOREM (evaluation refines `ev`): `eval` gives the value `ev` gives the
/// lowered expression, or one of the errors it fails with.
pub proof fn lemma_eval_refines(e: Expr, row: Seq<Val>)
    ensures
        ev_refines(eval(e, row), sp::ev(lower(e), row)),
    decreases e,
{
    match e {
        Expr::Col(i) => {},
        Expr::Lit(v) => {},
        Expr::Unary(op, a) => {
            lemma_eval_refines(*a, row);
            let la = lower(*a);
            let ra = eval(*a, row);
            let ea = sp::ev(la, row);
            match op {
                UnOp::Neg => {
                    assert(lower(e) == sp::Expr::Neg(Box::new(la)));
                },
                UnOp::Not => {
                    assert(lower(e) == sp::Expr::Not(Box::new(la)));
                },
                UnOp::IsNull => {
                    assert(lower(e) == sp::Expr::IsNull(Box::new(la)));
                },
                UnOp::IsNotNull => {
                    let inner = sp::Expr::IsNull(Box::new(la));
                    assert(lower(e) == sp::Expr::Not(Box::new(inner)));
                    let ei = sp::ev(inner, row);
                    assert(sp::ev(lower(e), row) == match sp::as_bool(ei) {
                        sp::Ev::Val(Val::Bool(x)) => sp::Ev::Val(Val::Bool(!x)),
                        r => r,
                    });
                    match ra {
                        Ok(v) => {
                            assert(ei == sp::Ev::Val(Val::Bool(v is Null)));
                        },
                        Err(x) => {
                            assert(ei == ea);
                        },
                    }
                },
            }
        },
        Expr::Binary(op, a, b) => {
            lemma_eval_refines(*a, row);
            lemma_eval_refines(*b, row);
            let ra = eval(*a, row);
            let rb = eval(*b, row);
            let la = lower(*a);
            let lb = lower(*b);
            let ea = sp::ev(la, row);
            let eb = sp::ev(lb, row);
            if op == BinOp::And {
                assert(lower(e) == sp::Expr::And(Box::new(la), Box::new(lb)));
                assert(eval(e, row) == and_res(ra, rb));
                lemma_and_refines(ra, rb, ea, eb);
            } else if op == BinOp::Or {
                assert(lower(e) == sp::Expr::Or(Box::new(la), Box::new(lb)));
                assert(eval(e, row) == or_res(ra, rb));
                lemma_or_refines(ra, rb, ea, eb);
            } else if is_cmp(op) {
                let c = cmp_of(op);
                assert(lower(e) == sp::Expr::Cmp(c, Box::new(la), Box::new(lb)));
                let f = |x: Val, y: Val| sp::compare(c, x, y);
                assert(sp::ev(lower(e), row) == sp::strict(ea, eb, f));
                assert forall|x: Val, y: Val| !(x is Null) && !(y is Null) implies ev_refines(
                    #[trigger] eval_binary(op, x, y),
                    f(x, y),
                ) by {
                    lemma_compare(op, x, y);
                }
                lemma_strict_refines(op, ra, rb, ea, eb, f);
            } else if is_arith(op) {
                let o = arith_of(op);
                assert(lower(e) == sp::Expr::Arith(o, Box::new(la), Box::new(lb)));
                let f = |x: Val, y: Val|
                    match (x, y) {
                        (Val::Int(x), Val::Int(y)) => sp::arith(o, x, y),
                        _ => sp::one(sp::Fault::TypeMismatch),
                    };
                assert(sp::ev(lower(e), row) == sp::strict(ea, eb, f));
                assert forall|x: Val, y: Val| !(x is Null) && !(y is Null) implies ev_refines(
                    #[trigger] eval_binary(op, x, y),
                    f(x, y),
                ) by {
                    match (x, y) {
                        (Val::Int(i), Val::Int(j)) => {
                            lemma_arith(op, i, j);
                        },
                        _ => {},
                    }
                }
                lemma_strict_refines(op, ra, rb, ea, eb, f);
            } else {
                assert(op == BinOp::Concat);
                assert(lower(e) == sp::Expr::Concat(Box::new(la), Box::new(lb)));
                let f = |x: Val, y: Val|
                    match (x, y) {
                        (Val::Text(x), Val::Text(y)) => sp::Ev::Val(Val::Text(x + y)),
                        _ => sp::one(sp::Fault::TypeMismatch),
                    };
                assert(sp::ev(lower(e), row) == sp::strict(ea, eb, f));
                lemma_strict_refines(op, ra, rb, ea, eb, f);
            }
        },
    }
}

/// THEOREM (predicates refine `test`): `ptest` keeps, drops or fails as the
/// spec's `test` of the lowered predicate does, with one of its errors.
pub proof fn lemma_ptest_refines(e: Expr, row: Seq<Val>, t: bool)
    ensures
        out_refines(ptest(e, row, t), sp::test(lower(e), row, t)),
    decreases e,
{
    match e {
        Expr::Binary(op, a, b) => {
            if op == BinOp::And || op == BinOp::Or {
                lemma_ptest_refines(*a, row, t);
                lemma_ptest_refines(*b, row, t);
                let la = lower(*a);
                let lb = lower(*b);
                if op == BinOp::And {
                    assert(lower(e) == sp::Expr::And(Box::new(la), Box::new(lb)));
                } else {
                    assert(lower(e) == sp::Expr::Or(Box::new(la), Box::new(lb)));
                }
            } else {
                lemma_eval_refines(e, row);
                assert(sp::test(lower(e), row, t) == test_ev(sp::ev(lower(e), row), t));
                lemma_truth_refines(eval(e, row), sp::ev(lower(e), row), t);
            }
        },
        Expr::Unary(op, a) => {
            if op == UnOp::Not {
                lemma_ptest_refines(*a, row, !t);
            } else if op == UnOp::IsNotNull {
                lemma_eval_refines(*a, row);
                let inner = sp::Expr::IsNull(Box::new(lower(*a)));
                assert(lower(e) == sp::Expr::Not(Box::new(inner)));
                assert(sp::test(lower(e), row, t) == sp::test(inner, row, !t));
                assert(sp::test(inner, row, !t) == test_ev(sp::ev(inner, row), !t));
                let ei = sp::ev(inner, row);
                match eval(*a, row) {
                    Ok(v) => {
                        assert(ei == sp::Ev::Val(Val::Bool(v is Null)));
                        assert(eval(e, row) == Ok::<Val, EvalError>(Val::Bool(!(v is Null))));
                    },
                    Err(x) => {
                        assert(ei == sp::ev(lower(*a), row));
                        assert(eval(e, row) == Err::<Val, EvalError>(x));
                    },
                }
            } else {
                lemma_eval_refines(e, row);
                assert(sp::test(lower(e), row, t) == test_ev(sp::ev(lower(e), row), t));
                lemma_truth_refines(eval(e, row), sp::ev(lower(e), row), t);
            }
        },
        _ => {
            lemma_eval_refines(e, row);
            assert(sp::test(lower(e), row, t) == test_ev(sp::ev(lower(e), row), t));
            lemma_truth_refines(eval(e, row), sp::ev(lower(e), row), t);
        },
    }
}

/// A WHERE, ON or HAVING predicate refines `holds`.
pub proof fn lemma_pred_refines(p: Expr, row: Seq<Val>)
    ensures
        out_refines(pred_holds(Some(p), row), sp::holds(lower(p), row)),
{
    lemma_ptest_refines(p, row, true);
}

} // verus!
