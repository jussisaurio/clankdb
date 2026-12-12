//! Executable tests for the verified kernels. The proofs already tie the
//! kernels to the spec; these tests pin down the spec's intended meaning on
//! edge cases and exercise the (currently trusted) store contracts end to end.
use crate::vector::*;
use crate::*;
use clank_spec::*;
use clank_store::*;
use std::alloc::Global;
use std::sync::Arc;

// ---- expression builders ----

fn col(i: usize) -> Expr {
    Expr::Col(i)
}
fn int(v: i64) -> Expr {
    Expr::Lit(Value::Int(v))
}
fn text(s: &str) -> Expr {
    Expr::Lit(Value::Text(s.as_bytes().to_vec()))
}
fn null() -> Expr {
    Expr::Lit(Value::Null)
}
fn boolean(b: bool) -> Expr {
    Expr::Lit(Value::Bool(b))
}
fn bin(op: BinOp, a: Expr, b: Expr) -> Expr {
    Expr::Binary(op, Box::new(a), Box::new(b))
}
fn un(op: UnOp, a: Expr) -> Expr {
    Expr::Unary(op, Box::new(a))
}
fn ev(e: &Expr) -> Result<Value, EvalError> {
    eval_row(e, &[])
}
fn tv(s: &str) -> Value {
    Value::Text(s.as_bytes().to_vec())
}

// ===================================================================
// eval
// ===================================================================

#[test]
fn arith_division_edge_cases() {
    use BinOp::*;
    let min = i64::MIN;
    let max = i64::MAX;
    // overflow only for MIN / -1; MIN % -1 is 0
    assert_eq!(ev(&bin(Div, int(min), int(-1))), Err(EvalError::Overflow));
    assert_eq!(ev(&bin(Rem, int(min), int(-1))), Ok(Value::Int(0)));
    assert_eq!(ev(&bin(Div, int(min), int(1))), Ok(Value::Int(min)));
    assert_eq!(ev(&bin(Rem, int(min), int(1))), Ok(Value::Int(0)));
    assert_eq!(ev(&bin(Div, int(min), int(min))), Ok(Value::Int(1)));
    assert_eq!(ev(&bin(Rem, int(min), int(max))), Ok(Value::Int(-1)));
    assert_eq!(ev(&bin(Div, int(max), int(min))), Ok(Value::Int(0)));
    assert_eq!(ev(&bin(Rem, int(max), int(min))), Ok(Value::Int(max)));
    // truncation toward zero; remainder has the dividend's sign
    assert_eq!(ev(&bin(Div, int(-7), int(2))), Ok(Value::Int(-3)));
    assert_eq!(ev(&bin(Rem, int(-7), int(2))), Ok(Value::Int(-1)));
    assert_eq!(ev(&bin(Div, int(7), int(-2))), Ok(Value::Int(-3)));
    assert_eq!(ev(&bin(Rem, int(7), int(-2))), Ok(Value::Int(1)));
    assert_eq!(ev(&bin(Div, int(-7), int(-2))), Ok(Value::Int(3)));
    assert_eq!(ev(&bin(Rem, int(-7), int(-2))), Ok(Value::Int(-1)));
    assert_eq!(ev(&bin(Div, int(7), int(2))), Ok(Value::Int(3)));
    assert_eq!(ev(&bin(Rem, int(7), int(2))), Ok(Value::Int(1)));
    assert_eq!(ev(&bin(Div, int(0), int(-5))), Ok(Value::Int(0)));
    // division by zero
    assert_eq!(ev(&bin(Div, int(1), int(0))), Err(EvalError::DivByZero));
    assert_eq!(ev(&bin(Rem, int(min), int(0))), Err(EvalError::DivByZero));
    // agree with Rust's truncating ops on a sweep (where Rust does not panic)
    let samples = [min, min + 1, -1000, -7, -2, -1, 0, 1, 2, 7, 1000, max - 1, max];
    for &a in &samples {
        for &b in &samples {
            let d = ev(&bin(Div, int(a), int(b)));
            let r = ev(&bin(Rem, int(a), int(b)));
            if b == 0 {
                assert_eq!(d, Err(EvalError::DivByZero));
                assert_eq!(r, Err(EvalError::DivByZero));
            } else {
                assert_eq!(d, a.checked_div(b).map(Value::Int).ok_or(EvalError::Overflow));
                assert_eq!(r, Ok(Value::Int(a.wrapping_rem(b))));
            }
        }
    }
}

#[test]
fn arith_overflow() {
    use BinOp::*;
    let min = i64::MIN;
    let max = i64::MAX;
    assert_eq!(ev(&bin(Add, int(max), int(1))), Err(EvalError::Overflow));
    assert_eq!(ev(&bin(Add, int(max), int(-1))), Ok(Value::Int(max - 1)));
    assert_eq!(ev(&bin(Sub, int(min), int(1))), Err(EvalError::Overflow));
    assert_eq!(ev(&bin(Sub, int(-1), int(min))), Ok(Value::Int(max)));
    assert_eq!(ev(&bin(Mul, int(min), int(-1))), Err(EvalError::Overflow));
    assert_eq!(ev(&bin(Mul, int(1 << 32), int(1 << 31))), Err(EvalError::Overflow));
    assert_eq!(ev(&bin(Mul, int(-(1 << 32)), int(1 << 31))), Ok(Value::Int(min)));
    assert_eq!(ev(&un(UnOp::Neg, int(min))), Err(EvalError::Overflow));
    assert_eq!(ev(&un(UnOp::Neg, int(max))), Ok(Value::Int(-max)));
    assert_eq!(ev(&un(UnOp::Neg, null())), Ok(Value::Null));
}

/// SQL three-valued logic: T/F/N truth tables for AND, OR, NOT.
#[test]
fn null_logic_tables() {
    use BinOp::*;
    let t = || boolean(true);
    let f = || boolean(false);
    let n = null;
    let tt = Ok(Value::Bool(true));
    let ff = Ok(Value::Bool(false));
    let nn = Ok(Value::Null);
    let cases = [
        // (a, b, a AND b, a OR b)
        (t(), t(), tt.clone(), tt.clone()),
        (t(), f(), ff.clone(), tt.clone()),
        (t(), n(), nn.clone(), tt.clone()),
        (f(), t(), ff.clone(), tt.clone()),
        (f(), f(), ff.clone(), ff.clone()),
        (f(), n(), ff.clone(), nn.clone()),
        (n(), t(), nn.clone(), tt.clone()),
        (n(), f(), ff.clone(), nn.clone()),
        (n(), n(), nn.clone(), nn.clone()),
    ];
    for (a, b, and, or) in cases {
        assert_eq!(ev(&bin(And, a.clone(), b.clone())), and, "{a:?} AND {b:?}");
        assert_eq!(ev(&bin(Or, a.clone(), b.clone())), or, "{a:?} OR {b:?}");
    }
    assert_eq!(ev(&un(UnOp::Not, t())), ff);
    assert_eq!(ev(&un(UnOp::Not, f())), tt);
    assert_eq!(ev(&un(UnOp::Not, n())), nn);
    assert_eq!(ev(&un(UnOp::IsNull, n())), tt);
    assert_eq!(ev(&un(UnOp::IsNull, int(0))), ff);
    assert_eq!(ev(&un(UnOp::IsNotNull, n())), ff);
    assert_eq!(ev(&un(UnOp::IsNotNull, text(""))), tt);
    // comparisons and arithmetic with NULL are NULL (never TRUE)
    for op in [Eq, Ne, Lt, Le, Gt, Ge, Add, Sub, Mul, Div, Rem, Concat] {
        assert_eq!(ev(&bin(op, int(1), null())), nn, "{op:?}");
        assert_eq!(ev(&bin(op, null(), int(1))), nn, "{op:?}");
    }
    // strict operators: NULL wins even over a type error / division by zero
    assert_eq!(ev(&bin(Add, null(), text("a"))), nn);
    assert_eq!(ev(&bin(Div, null(), int(0))), nn);
}

#[test]
fn absorbing() {
    use BinOp::*;
    let boom = || bin(Div, int(1), int(0));
    let ovf = || bin(Add, int(i64::MAX), int(1));
    assert_eq!(ev(&bin(And, boolean(false), boom())), Ok(Value::Bool(false)));
    assert_eq!(ev(&bin(Or, boolean(true), boom())), Ok(Value::Bool(true)));
    // a non-decisive left operand evaluates the right one
    assert_eq!(ev(&bin(And, boolean(true), boom())), Err(EvalError::DivByZero));
    assert_eq!(ev(&bin(And, null(), boom())), Err(EvalError::DivByZero));
    assert_eq!(ev(&bin(Or, null(), boom())), Err(EvalError::DivByZero));
    // a failing left operand: a decisive right one absorbs the error
    assert_eq!(ev(&bin(And, boom(), boolean(false))), Ok(Value::Bool(false)));
    assert_eq!(ev(&bin(Or, boom(), boolean(true))), Ok(Value::Bool(true)));
    assert_eq!(ev(&bin(And, boom(), boolean(true))), Err(EvalError::DivByZero));
    assert_eq!(ev(&bin(And, boom(), null())), Err(EvalError::DivByZero));
    assert_eq!(ev(&bin(Or, boom(), boolean(false))), Err(EvalError::DivByZero));
    assert_eq!(ev(&bin(And, boom(), ovf())), Err(EvalError::DivByZero));
    assert_eq!(ev(&bin(Or, ovf(), boom())), Err(EvalError::Overflow));
    // ... and so does it after a non-boolean left operand
    assert_eq!(ev(&bin(And, int(1), boolean(false))), Ok(Value::Bool(false)));
    assert_eq!(ev(&bin(Or, text("x"), boolean(true))), Ok(Value::Bool(true)));
    assert_eq!(ev(&bin(And, int(1), boom())), Err(EvalError::TypeMismatch));
    // first error wins (left to right)
    assert_eq!(ev(&bin(Add, bin(Add, int(i64::MAX), int(1)), boom())), Err(EvalError::Overflow));
    assert_eq!(ev(&bin(Lt, boom(), text("x"))), Err(EvalError::DivByZero));
}

#[test]
fn type_errors() {
    use BinOp::*;
    let tm = Err(EvalError::TypeMismatch);
    assert_eq!(ev(&bin(Add, int(1), text("a"))), tm);
    assert_eq!(ev(&bin(Lt, int(1), text("a"))), tm);
    assert_eq!(ev(&bin(Eq, boolean(true), int(1))), tm);
    assert_eq!(ev(&bin(Concat, int(1), text("a"))), tm);
    assert_eq!(ev(&bin(Add, boolean(true), boolean(true))), tm);
    assert_eq!(ev(&un(UnOp::Not, int(1))), tm);
    assert_eq!(ev(&un(UnOp::Neg, text("a"))), tm);
    assert_eq!(ev(&un(UnOp::Neg, boolean(true))), tm);
    assert_eq!(ev(&bin(And, int(1), boolean(true))), tm);
    assert_eq!(ev(&bin(And, boolean(true), int(1))), tm);
    assert_eq!(ev(&bin(Or, boolean(false), text("x"))), tm);
    assert_eq!(ev(&bin(Or, null(), int(0))), tm);
    // ... but a decisive operand on either side decides
    assert_eq!(ev(&bin(And, boolean(false), int(1))), Ok(Value::Bool(false)));
    assert_eq!(ev(&bin(And, int(1), boolean(false))), Ok(Value::Bool(false)));
    // column references
    let row = [Value::Int(1), tv("x")];
    assert_eq!(eval_row(&col(1), &row), Ok(tv("x")));
    assert_eq!(eval_row(&col(2), &row), Err(EvalError::BadColumn));
    assert_eq!(ev(&col(0)), Err(EvalError::BadColumn));
}

#[test]
fn text_and_bool_comparison() {
    use BinOp::*;
    let yes = Ok(Value::Bool(true));
    let no = Ok(Value::Bool(false));
    assert_eq!(ev(&bin(Lt, text("ab"), text("abc"))), yes);
    assert_eq!(ev(&bin(Gt, text("b"), text("abc"))), yes);
    assert_eq!(ev(&bin(Eq, text(""), text(""))), yes);
    assert_eq!(ev(&bin(Lt, text(""), text("a"))), yes);
    assert_eq!(ev(&bin(Ge, text("abc"), text("abd"))), no);
    assert_eq!(ev(&bin(Ne, text("abc"), text("abc"))), no);
    // bytes compare unsigned
    let hi = Expr::Lit(Value::Text(vec![0xff]));
    assert_eq!(ev(&bin(Gt, hi, text("a"))), yes);
    assert_eq!(ev(&bin(Gt, boolean(true), boolean(false))), yes);
    assert_eq!(ev(&bin(Le, boolean(true), boolean(false))), no);
    assert_eq!(ev(&bin(Concat, text("ab"), text("cd"))), Ok(tv("abcd")));
    assert_eq!(ev(&bin(Eq, bin(Concat, text("a"), text("b")), text("ab"))), yes);
    // sweep: agree with Rust's slice ordering
    let words = ["", "a", "aa", "ab", "b", "ba", "\u{7f}", "zzz"];
    for a in words {
        for b in words {
            let lt = ev(&bin(Lt, text(a), text(b)));
            assert_eq!(lt, Ok(Value::Bool(a.as_bytes() < b.as_bytes())));
            let eq = ev(&bin(Eq, text(a), text(b)));
            assert_eq!(eq, Ok(Value::Bool(a == b)));
        }
    }
}

// ===================================================================
// select
// ===================================================================

const SCHEMA: [ColType; 3] = [ColType::Int, ColType::Text, ColType::Int];

/// Rows (k, "r<k>", c) with c = k % 4 except NULL when k % 5 == 0.
fn sample_rows(keys: &[i64]) -> Vec<Vec<Value>> {
    keys.iter()
        .map(|&k| vec![Value::Int(k), tv(&format!("r{k}")), if k % 5 == 0 { Value::Null } else { Value::Int(k % 4) }])
        .collect()
}

fn leaf(keys: &[i64]) -> Arc<Leaf> {
    let ks: Vec<Key> = keys.iter().map(|&k| Key::int(k)).collect();
    Arc::new(Leaf::from_rows(&SCHEMA, &ks, &sample_rows(keys)))
}

fn whole(l: &Arc<Leaf>) -> LeafSlice {
    LeafSlice { leaf: l.clone(), start: 0, end: l.len() }
}

fn plan(pred: Option<Expr>, proj: Vec<Expr>, limit: Option<u64>) -> SelectPlan {
    SelectPlan { pred, proj, limit }
}

/// WHERE over one row, as `pred_holds`: only TRUE keeps the row.
fn holds(pred: &Option<Expr>, row: &[Value]) -> Result<bool, EvalError> {
    match pred {
        None => Ok(true),
        Some(e) => is(e, row, true),
    }
}

/// Whether `e` is `t` on `row`, as `ptest`: AND, OR and NOT are taken
/// apart, so a conjunct that is FALSE or NULL drops the row even when
/// another one fails.
fn is(e: &Expr, row: &[Value], t: bool) -> Result<bool, EvalError> {
    match e {
        Expr::Binary(op @ (BinOp::And | BinOp::Or), a, b) => {
            let d = (*op == BinOp::And) != t;
            match (is(a, row, t), is(b, row, t)) {
                (Ok(x), _) if x == d => Ok(d),
                (_, Ok(y)) if y == d => Ok(d),
                (Err(e), _) => Err(e),
                (Ok(_), y) => y,
            }
        },
        Expr::Unary(UnOp::Not, a) => is(a, row, !t),
        _ => match eval_row(e, row)? {
            Value::Bool(b) => Ok(b == t),
            Value::Null => Ok(false),
            _ => Err(EvalError::TypeMismatch),
        },
    }
}

/// WHERE takes AND, OR and NOT apart: FALSE and NULL both drop, whatever
/// the other side does.
#[test]
fn where_tests() {
    use BinOp::*;
    let boom = || bin(Div, int(1), int(0));
    let w = |e: Expr| pred_exec(&Some(e), &ValuesRow { vals: &[] });
    // NULL AND err evaluates to the error, but drops the row
    assert_eq!(ev(&bin(And, null(), boom())), Err(EvalError::DivByZero));
    assert_eq!(w(bin(And, null(), boom())), Ok(false));
    assert_eq!(w(bin(And, boom(), null())), Ok(false));
    assert_eq!(w(bin(And, int(1), null())), Ok(false));
    // NOT (a OR b) keeps a row only where a and b are both FALSE
    assert_eq!(w(un(UnOp::Not, bin(Or, boolean(true), boom()))), Ok(false));
    assert_eq!(w(un(UnOp::Not, bin(Or, null(), boom()))), Ok(false));
    assert_eq!(w(un(UnOp::Not, bin(Or, boolean(false), boom()))), Err(EvalError::DivByZero));
    assert_eq!(w(un(UnOp::Not, bin(And, boom(), boolean(false)))), Ok(true));
    assert_eq!(w(bin(Or, boom(), boolean(true))), Ok(true));
    assert_eq!(w(bin(Or, boom(), null())), Err(EvalError::DivByZero));
    assert_eq!(w(int(1)), Err(EvalError::TypeMismatch));
    for e in [bin(And, null(), boom()), bin(Or, boom(), null()), un(UnOp::Not, bin(Or, null(), boom()))] {
        assert_eq!(w(e.clone()), holds(&Some(e), &[]));
    }
}

/// Reference implementation: a direct transcription of `select_spec` over
/// materialized rows.
fn select_ref(slices: &[LeafSlice], p: &SelectPlan) -> Result<Vec<Vec<Value>>, EvalError> {
    let mut rows = Vec::new();
    for s in slices {
        for i in s.start..s.end {
            rows.push(s.leaf.row(i).unwrap());
        }
    }
    let mut out = Vec::new();
    let mut left = p.limit;
    for row in rows {
        if left == Some(0) {
            break;
        }
        if holds(&p.pred, &row)? {
            let mut o = Vec::new();
            for e in &p.proj {
                o.push(eval_row(e, &row)?);
            }
            out.push(o);
            if let Some(n) = left.as_mut() {
                *n -= 1;
            }
        }
    }
    Ok(out)
}

/// Slices over two leaves, with empty slices between: keys 3..17, 40..50
/// and 100..140.
fn mixed_slices() -> Vec<LeafSlice> {
    let a = leaf(&(0..50).collect::<Vec<_>>());
    let b = leaf(&(100..140).collect::<Vec<_>>());
    let empty = leaf(&[]);
    vec![
        LeafSlice { leaf: a.clone(), start: 3, end: 17 },
        LeafSlice { leaf: empty, start: 0, end: 0 },
        LeafSlice { leaf: a.clone(), start: 30, end: 30 },
        LeafSlice { leaf: a, start: 40, end: 50 },
        whole(&b),
    ]
}

#[test]
fn select_filter_project_limit() {
    use BinOp::*;
    let l = leaf(&(1..=20).collect::<Vec<_>>());
    let slices = [whole(&l)];
    // c = 1 (k % 4 == 1, k % 5 != 0)
    let p = plan(Some(bin(Eq, col(2), int(1))), vec![col(0), col(1)], None);
    let r = select(&slices, &p, Global).unwrap();
    let ks: Vec<i64> = vec![1, 9, 13, 17];
    assert_eq!(r, ks.iter().map(|&k| vec![Value::Int(k), tv(&format!("r{k}"))]).collect::<Vec<_>>());
    // limit stops early
    let p = plan(Some(bin(Eq, col(2), int(1))), vec![col(0)], Some(2));
    assert_eq!(select(&slices, &p, Global).unwrap(), vec![vec![Value::Int(1)], vec![Value::Int(9)]]);
    // limit 0: nothing is evaluated
    let p = plan(Some(bin(Div, int(1), int(0))), vec![], Some(0));
    assert_eq!(select(&slices, &p, Global), Ok(vec![]));
    // no predicate, empty projection
    let p = plan(None, vec![], Some(3));
    assert_eq!(select(&slices, &p, Global).unwrap().len(), 3);
    // NULL predicate skips the row: (c IS NULL) rows are exactly k % 5 == 0
    let p = plan(Some(bin(Ge, col(2), int(0))), vec![col(0)], None);
    assert_eq!(select(&slices, &p, Global).unwrap().len(), 16);
    let p = plan(Some(un(UnOp::IsNull, col(2))), vec![col(0)], None);
    assert_eq!(
        select(&slices, &p, Global).unwrap(),
        vec![vec![Value::Int(5)], vec![Value::Int(10)], vec![Value::Int(15)], vec![Value::Int(20)]]
    );
    // text predicate read straight from the column
    let p = plan(Some(bin(Eq, col(1), text("r7"))), vec![bin(Concat, col(1), text("!"))], None);
    assert_eq!(select(&slices, &p, Global).unwrap(), vec![vec![tv("r7!")]]);
    // projection computes; NULL projects as NULL
    let p = plan(Some(bin(Le, col(0), int(5))), vec![bin(Mul, col(0), col(2))], None);
    assert_eq!(
        select(&slices, &p, Global).unwrap(),
        vec![vec![Value::Int(1)], vec![Value::Int(4)], vec![Value::Int(9)], vec![Value::Int(0)], vec![Value::Null]]
    );
}

#[test]
fn select_errors() {
    use BinOp::*;
    let l = leaf(&(1..=20).collect::<Vec<_>>());
    let slices = [whole(&l)];
    // 10 / c fails at k = 4 (c = 0); first error wins
    let p = plan(Some(bin(Gt, bin(Div, int(10), col(2)), int(0))), vec![col(0)], None);
    assert_eq!(select(&slices, &p, Global), Err(EvalError::DivByZero));
    // ... unless the limit is reached first (rows 1, 2, 3 pass)
    let p2 = plan(p.pred.clone(), vec![col(0)], Some(3));
    assert_eq!(select(&slices, &p2, Global), Ok(vec![vec![Value::Int(1)], vec![Value::Int(2)], vec![Value::Int(3)]]));
    let p3 = plan(p.pred.clone(), vec![col(0)], Some(4));
    assert_eq!(select(&slices, &p3, Global), Err(EvalError::DivByZero));
    // non-boolean predicate
    let p = plan(Some(bin(Add, col(0), int(1))), vec![], None);
    assert_eq!(select(&slices, &p, Global), Err(EvalError::TypeMismatch));
    // predicate on a missing column
    let p = plan(Some(bin(Eq, col(3), int(1))), vec![], None);
    assert_eq!(select(&slices, &p, Global), Err(EvalError::BadColumn));
    // projection errors only matter for rows that pass
    let p = plan(Some(bin(Eq, col(0), int(5))), vec![bin(Div, int(1), col(2))], None);
    assert_eq!(select(&slices, &p, Global), Ok(vec![vec![Value::Null]]));
    let p = plan(Some(bin(Eq, col(0), int(4))), vec![bin(Div, int(1), col(2))], None);
    assert_eq!(select(&slices, &p, Global), Err(EvalError::DivByZero));
    // projection list: first error (left to right) wins
    let p = plan(Some(bin(Eq, col(0), int(4))), vec![col(0), bin(Add, col(1), int(1)), bin(Div, int(1), col(2))], None);
    assert_eq!(select(&slices, &p, Global), Err(EvalError::TypeMismatch));
}

#[test]
fn select_multi_slice_matches_reference() {
    use BinOp::*;
    let slices = mixed_slices();
    let preds = vec![
        None,
        Some(bin(Ne, col(2), int(2))),
        Some(bin(Or, bin(Lt, col(0), int(10)), bin(Gt, col(0), int(120)))),
        Some(bin(And, un(UnOp::IsNotNull, col(2)), bin(Ge, col(1), text("r12")))),
        Some(bin(Eq, bin(Rem, col(0), col(2)), int(0))),
        Some(bin(Lt, bin(Div, int(100), col(2)), int(60))),
        Some(boolean(false)),
        Some(null()),
    ];
    let projs = vec![vec![], vec![col(0)], vec![col(1), bin(Concat, col(1), col(1)), col(2)]];
    for pred in &preds {
        for proj in &projs {
            for limit in [None, Some(0), Some(1), Some(5), Some(1000)] {
                let p = plan(pred.clone(), proj.clone(), limit);
                assert_eq!(select(&slices, &p, Global), select_ref(&slices, &p), "{pred:?} {proj:?} {limit:?}");
            }
        }
    }
}

// ===================================================================
// key ranges
// ===================================================================

const EMPTY_OK: fn((i64, i64)) -> bool = |(lo, hi)| lo > hi;

#[test]
fn key_range_extraction() {
    use BinOp::*;
    let k = || col(0);
    let min = i64::MIN;
    let max = i64::MAX;
    let full = (min, max);
    let r = |e: Expr| extract_key_range(&e, 0);
    // single comparisons, both orientations
    assert_eq!(r(bin(Eq, k(), int(5))), (5, 5));
    assert_eq!(r(bin(Eq, int(5), k())), (5, 5));
    assert_eq!(r(bin(Lt, k(), int(5))), (min, 4));
    assert_eq!(r(bin(Le, k(), int(5))), (min, 5));
    assert_eq!(r(bin(Gt, k(), int(5))), (6, max));
    assert_eq!(r(bin(Ge, k(), int(5))), (5, max));
    assert_eq!(r(bin(Lt, int(5), k())), (6, max));
    assert_eq!(r(bin(Le, int(5), k())), (5, max));
    assert_eq!(r(bin(Gt, int(5), k())), (min, 4));
    assert_eq!(r(bin(Ge, int(5), k())), (min, 5));
    // unsatisfiable on the key
    assert!(EMPTY_OK(r(bin(Lt, k(), int(min)))));
    assert!(EMPTY_OK(r(bin(Gt, k(), int(max)))));
    assert!(EMPTY_OK(r(bin(Gt, int(min), k()))));
    assert!(EMPTY_OK(r(bin(And, bin(Eq, k(), int(3)), bin(Eq, k(), int(4))))));
    // AND intersects, OR takes the hull and ignores empty sides
    assert_eq!(r(bin(And, bin(Ge, k(), int(3)), bin(Le, k(), int(7)))), (3, 7));
    assert_eq!(r(bin(And, bin(Ge, k(), int(3)), bin(Eq, col(1), text("x")))), (3, max));
    assert_eq!(r(bin(Or, bin(Eq, k(), int(3)), bin(Eq, k(), int(7)))), (3, 7));
    assert_eq!(r(bin(Or, bin(Lt, k(), int(3)), bin(Gt, k(), int(7)))), full);
    assert_eq!(r(bin(Or, bin(Lt, k(), int(min)), bin(Eq, k(), int(4)))), (4, 4));
    assert_eq!(r(bin(Or, bin(Eq, k(), int(4)), bin(Gt, k(), int(max)))), (4, 4));
    assert!(EMPTY_OK(r(bin(Or, bin(Lt, k(), int(min)), bin(Gt, k(), int(max))))));
    assert_eq!(r(bin(Or, bin(Eq, k(), int(4)), bin(Eq, col(1), text("x")))), full);
    // anything else: full range
    assert_eq!(r(bin(Ne, k(), int(5))), full);
    assert_eq!(r(bin(Eq, col(1), int(5))), full);
    assert_eq!(r(bin(Eq, k(), null())), full);
    assert_eq!(r(bin(Eq, k(), text("5"))), full);
    assert_eq!(r(bin(Eq, bin(Add, k(), int(1)), int(5))), full);
    assert_eq!(r(un(UnOp::Not, bin(Eq, k(), int(5)))), full);
    assert_eq!(r(bin(Add, k(), int(5))), full);
    assert_eq!(r(k()), full);
    assert_eq!(r(boolean(true)), full);
    // a different key column
    assert_eq!(extract_key_range(&bin(Eq, col(2), int(9)), 2), (9, 9));
    assert_eq!(extract_key_range(&bin(Eq, col(2), int(9)), 0), full);
}

/// Brute-force soundness check: every row on which the predicate is TRUE
/// has its key inside the extracted range.
#[test]
fn key_range_sound_on_samples() {
    use BinOp::*;
    let k = || col(0);
    let keys = [i64::MIN, i64::MIN + 1, -10, -1, 0, 1, 3, 4, 5, 6, 7, 10, i64::MAX - 1, i64::MAX];
    let preds = vec![
        bin(Eq, k(), int(5)),
        bin(Lt, k(), int(i64::MIN + 1)),
        bin(Ge, int(4), k()),
        bin(And, bin(Gt, k(), int(-5)), bin(Lt, int(6), k())),
        bin(Or, bin(Le, k(), int(-1)), bin(Eq, k(), int(7))),
        bin(Or, bin(And, bin(Ge, k(), int(3)), bin(Le, k(), int(5))), bin(Gt, k(), int(i64::MAX - 1))),
        bin(And, bin(Or, bin(Eq, k(), int(0)), null()), bin(Ne, k(), int(1))),
        bin(Or, null(), bin(Eq, k(), int(3))),
    ];
    for p in &preds {
        let (lo, hi) = extract_key_range(p, 0);
        for &key in &keys {
            for other in [Value::Null, Value::Int(0), tv("x")] {
                let row = [Value::Int(key), other];
                if eval_row(p, &row) == Ok(Value::Bool(true)) {
                    assert!(lo <= key && key <= hi, "{p:?}: key {key} outside [{lo}, {hi}]");
                }
            }
        }
    }
}

/// The restriction theorem in action: scanning only the extracted range
/// gives the same result as the full scan.
#[test]
fn range_restricted_scan_agrees() {
    use BinOp::*;
    let keys: Vec<i64> = (-20..60).collect();
    let l = leaf(&keys);
    let full = [whole(&l)];
    let preds = vec![
        bin(And, bin(Ge, col(0), int(10)), bin(Lt, col(0), int(25))),
        bin(Or, bin(Eq, col(0), int(-3)), bin(Eq, int(40), col(0))),
        bin(And, bin(Gt, col(0), int(5)), bin(Eq, col(2), int(1))),
    ];
    for pred in preds {
        let (lo, hi) = extract_key_range(&pred, 0);
        let start = keys.iter().position(|&k| k >= lo).unwrap_or(keys.len());
        let end = keys.iter().position(|&k| k > hi).unwrap_or(keys.len()).max(start);
        let restricted = [LeafSlice { leaf: l.clone(), start, end }];
        for limit in [None, Some(1), Some(3)] {
            let p = plan(Some(pred.clone()), vec![col(0), col(1)], limit);
            assert_eq!(select(&restricted, &p, Global), select(&full, &p, Global), "{pred:?} {limit:?}");
        }
    }
}

// ===================================================================
// aggregation (GROUP BY, DISTINCT)
// ===================================================================

/// A reference group: its key, and per aggregate the accumulator and the
/// DISTINCT values taken so far.
type RefGroup = (Vec<Value>, Vec<(Acc, Vec<Value>)>);

/// Reference: a direct transcription of `group_agg_spec` over materialized
/// rows, with a linear key search and explicit DISTINCT value lists.
fn group_ref(rows: &[Vec<Value>], q: &GroupAgg) -> Result<Vec<Vec<Value>>, EvalError> {
    let new_group = || q.calls.iter().map(|c| (Acc::new(c.f), Vec::<Value>::new())).collect::<Vec<_>>();
    let mut groups: Vec<RefGroup> = Vec::new();
    if q.nkeys == 0 {
        groups.push((vec![], new_group()));
    }
    for row in rows {
        if let Some(p) = &q.pred {
            if eval_row(p, row)? != Value::Bool(true) {
                continue;
            }
        }
        let vs = q.args.iter().map(|e| eval_row(e, row)).collect::<Result<Vec<_>, _>>()?;
        let key = vs[..q.nkeys].to_vec();
        let gi = match groups.iter().position(|(k, _)| *k == key) {
            Some(i) => i,
            None => {
                groups.push((key, new_group()));
                groups.len() - 1
            },
        };
        for (c, (acc, seen)) in q.calls.iter().zip(groups[gi].1.iter_mut()) {
            let v = c.arg.map_or(Value::Null, |k| vs[k].clone());
            if c.distinct && (v == Value::Null || seen.contains(&v)) {
                continue;
            }
            acc.update(&v)?;
            if c.distinct {
                seen.push(v);
            }
        }
    }
    let mut out = Vec::new();
    for (key, accs) in groups {
        let mut row = key;
        for (acc, _) in &accs {
            row.push(acc.finish()?);
        }
        out.push(row);
    }
    Ok(out)
}

/// `par_map` is trusted, so check it here: every morsel size must give the
/// single-morsel result, including which error wins, and that result must
/// be the reference. Materialized rows must agree with the leaf scan.
#[test]
fn group_agg_morsels_agree() {
    use AggFn::*;
    use BinOp::*;
    let slices = mixed_slices();
    let rows: Vec<Vec<Value>> = slices.iter().flat_map(|s| (s.start..s.end).map(|i| s.leaf.row(i).unwrap())).collect();
    let calls = |fs: &[(AggFn, Option<usize>, bool)]| {
        fs.iter().map(|&(f, arg, distinct)| AggCall { f, arg, distinct }).collect::<Vec<_>>()
    };
    let cols = || vec![col(0), col(1), col(2)];
    let all = calls(&[
        (CountStar, None, false),
        (Count, Some(2), false),
        (Sum, Some(0), false),
        (Min, Some(1), false),
        (Max, Some(2), false),
        (Sum, Some(2), false),
    ]);
    // Over `[c, k % 7, k, "r<k>"]` grouped by c (NULL when k % 5 == 0).
    let grouped = || vec![col(2), bin(Rem, col(0), int(7)), col(0), col(1)];
    let dist = calls(&[
        (CountStar, None, false),
        (Count, Some(1), true),
        (Sum, Some(1), true),
        (Sum, Some(1), false),
        (Min, Some(3), true),
        (Max, Some(2), true),
        (Count, Some(0), true),
    ]);
    let big = |m: i64| bin(Mul, col(0), int(i64::MAX / m));
    // WHERE fails from row 45 on.
    let late_err = || Some(bin(Or, bin(Lt, col(0), int(45)), bin(Add, col(1), int(1))));
    // (WHERE, arguments, key count, aggregates, expected error)
    type Case = (Option<Expr>, Vec<Expr>, usize, Vec<AggCall>, Option<EvalError>);
    let cases: Vec<Case> = vec![
        (None, vec![], 0, calls(&[(CountStar, None, false)]), None),
        (Some(boolean(false)), vec![], 0, calls(&[(CountStar, None, false)]), None),
        (Some(bin(Ne, col(2), int(2))), vec![col(1)], 1, calls(&[(CountStar, None, false)]), None),
        (None, vec![col(1)], 1, calls(&[(CountStar, None, false)]), None),
        (None, vec![int(1), col(1)], 2, calls(&[(CountStar, None, false)]), None),
        (None, vec![col(2)], 1, calls(&[(CountStar, None, false)]), None),
        (None, vec![col(2), big(20)], 1, calls(&[(CountStar, None, false)]), Some(EvalError::Overflow)),
        (None, cols(), 0, all.clone(), None),
        (Some(bin(Ne, col(2), int(2))), cols(), 0, all.clone(), None),
        // No rows: one group without GROUP BY, none with it.
        (Some(boolean(false)), cols(), 0, all.clone(), None),
        (Some(boolean(false)), cols(), 1, all.clone(), None),
        // GROUP BY c, then GROUP BY (c, k % 3); DISTINCT aggregates.
        (None, grouped(), 1, dist.clone(), None),
        (Some(bin(Gt, col(0), int(10))), grouped(), 1, dist.clone(), None),
        (None, vec![col(2), bin(Rem, col(0), int(3)), col(0)], 2, all.clone(), None),
        // Multi-column group keys and independent inline DISTINCT
        // sets for repeated integers, text and nullable booleans.
        (
            None,
            vec![text("group"), bin(Rem, col(0), int(2)), col(2), col(1), bin(Eq, col(2), int(1))],
            2,
            calls(&[(Count, Some(2), true), (Count, Some(3), true), (Count, Some(4), true)]),
            None,
        ),
        // DISTINCT without GROUP BY.
        (None, grouped(), 0, dist.clone(), None),
        // SUM over text: TypeMismatch at the first row.
        (
            None,
            vec![col(1)],
            0,
            calls(&[(CountStar, None, false), (Sum, Some(0), false)]),
            Some(EvalError::TypeMismatch),
        ),
        (None, vec![col(2), col(1)], 1, calls(&[(Sum, Some(1), true)]), Some(EvalError::TypeMismatch)),
        // The argument overflows from row 40 on. The first error in scan
        // order (Overflow) must win in every split.
        (late_err(), vec![big(20)], 0, calls(&[(Sum, Some(0), false)]), Some(EvalError::Overflow)),
        (late_err(), vec![col(2), big(20)], 1, calls(&[(Sum, Some(1), true)]), Some(EvalError::Overflow)),
        // The group key itself overflows from row 40 on.
        (None, vec![big(20)], 1, calls(&[(CountStar, None, false)]), Some(EvalError::Overflow)),
        // Every value fits, the exact sum does not: Overflow at finish.
        (None, vec![big(200)], 0, calls(&[(Sum, Some(0), false), (CountStar, None, false)]), Some(EvalError::Overflow)),
        (
            None,
            vec![bin(Rem, col(0), int(2)), big(200)],
            1,
            calls(&[(CountStar, None, false), (Sum, Some(1), true)]),
            Some(EvalError::Overflow),
        ),
    ];
    for (pred, args, nkeys, calls, err) in cases {
        let q = GroupAgg { pred, args, nkeys, calls };
        let want = group_agg_leaves(&slices, &q, slices.len());
        assert_eq!(want.as_ref().err(), err.as_ref(), "{:?} {nkeys}", q.pred);
        assert_eq!(want, group_ref(&rows, &q), "reference {:?} {nkeys}", q.pred);
        for m in 1..=slices.len() {
            assert_eq!(group_agg_leaves(&slices, &q, m), want, "leaves m={m} {:?} {nkeys}", q.pred);
        }
        for m in [1, 2, 3, 7, 50, 1000] {
            assert_eq!(group_agg_rows(&rows, &q, m), want, "rows m={m} {:?} {nkeys}", q.pred);
        }
        // The second window either adopts its first partial or appends
        // every partial directly into the preceding fold. Vary both the
        // split and the scan mode, including empty windows and errors.
        for split in 0..=slices.len() {
            // Ordered row batches can also seed a parallel leaf suffix.
            // Every split must preserve the first error and DISTINCT sets.
            let prefix: usize = slices[..split].iter().map(|s| s.end - s.start).sum();
            let plan = GroupAgg { pred: q.pred.clone(), args: q.args.clone(), nkeys, calls: q.calls.clone() };
            let got = rows[..prefix]
                .chunks(3)
                .try_fold(GroupFold::start(plan).unwrap(), |f, batch| f.feed_rows(batch))
                .and_then(|f| f.feed_rows(&[]))
                .and_then(|f| f.feed(&slices[split..], 1))
                .and_then(GroupFold::finish);
            assert_eq!(got, want, "row prefix={prefix} {:?} {nkeys}", q.pred);
            for (first, next) in [(1, 1), (2, 1), (1, usize::MAX), (usize::MAX, 1)] {
                let plan = GroupAgg { pred: q.pred.clone(), args: q.args.clone(), nkeys, calls: q.calls.clone() };
                let got = GroupFold::start(plan)
                    .and_then(|f| f.feed(&slices[..split], first))
                    .and_then(|f| f.feed(&slices[split..], next))
                    .and_then(GroupFold::finish);
                assert_eq!(got, want, "split={split} first={first} next={next} {:?} {nkeys}", q.pred);
            }
        }
    }
    let q = GroupAgg { pred: None, args: cols(), nkeys: 0, calls: all };
    let got = group_agg_leaves(&slices, &q, 1).unwrap();
    assert_eq!(got.len(), 1);
    assert_eq!(got[0][0], Value::Int(64));
    // Groups in first-occurrence order: k = 3, 4, 5, 6, 9 give c = 3, 0,
    // NULL, 2, 1. Every group sees all 7 values of k % 7.
    let q = GroupAgg { pred: None, args: grouped(), nkeys: 1, calls: calls(&[(Count, Some(1), true)]) };
    let got = group_agg_leaves(&slices, &q, 2).unwrap();
    let keys: Vec<Value> = got.iter().map(|r| r[0].clone()).collect();
    assert_eq!(keys, vec![Value::Int(3), Value::Int(0), Value::Null, Value::Int(2), Value::Int(1)]);
    assert!(got.iter().all(|r| r[1] == Value::Int(7)), "{got:?}");
}

#[test]
fn row_batches_only_narrow_the_final_sum() {
    let plan = GroupAgg {
        pred: None,
        args: vec![col(0)],
        nkeys: 0,
        calls: vec![AggCall { f: AggFn::Sum, arg: Some(0), distinct: false }],
    };
    let mut fold = GroupFold::start(plan).unwrap();
    for x in [i64::MAX, 1, -1] {
        fold = fold.feed_rows(&[vec![Value::Int(x)]]).unwrap();
    }
    assert_eq!(fold.finish().unwrap(), vec![vec![Value::Int(i64::MAX)]]);
}

// ===================================================================
// morsel-parallel SELECT
// ===================================================================

/// Morsel sizes for `n` inputs: every size up to `n + 1`, and a large one.
fn morsels(n: usize) -> impl Iterator<Item = usize> {
    (1..=n + 1).chain([1000])
}

/// The projection list over the first `limit` rows, as `sel_rows`.
fn project_ref(rows: &[Vec<Value>], proj: &[Expr], limit: Option<u64>) -> Result<Vec<Vec<Value>>, EvalError> {
    let n = limit.map_or(rows.len(), |l| rows.len().min(usize::try_from(l).unwrap_or(usize::MAX)));
    rows[..n].iter().map(|r| proj.iter().map(|e| eval_row(e, r)).collect()).collect()
}

/// The rows WHERE holds on, as `filter_spec`.
fn filter_ref(rows: &[Vec<Value>], pred: &Option<Expr>) -> Result<Vec<Vec<Value>>, EvalError> {
    let mut out = Vec::new();
    for r in rows {
        if holds(pred, r)? {
            out.push(r.clone());
        }
    }
    Ok(out)
}

/// `(k < at) OR ("r<k>" + 1)`: TypeMismatch on every row from `k = at` on.
fn fails_from(at: i64) -> Expr {
    use BinOp::*;
    bin(Or, bin(Lt, col(0), int(at)), bin(Add, col(1), int(1)))
}

/// `100 / (k - at) > -1000`: DivByZero on the row `k = at`.
fn fails_at(at: i64) -> Expr {
    use BinOp::*;
    bin(Gt, bin(Div, int(100), bin(Sub, col(0), int(at))), int(-1000))
}

/// Every morsel split gives the reference result. When several morsels
/// fail, the first error in scan order wins.
#[test]
fn select_morsels_agree() {
    use BinOp::*;
    let slices = mixed_slices();
    // 100 / c fails at k = 4 (c = 0), in the first slice.
    let div = || bin(Div, int(100), col(2));
    let preds = vec![None, Some(bin(Ne, col(2), int(2))), Some(boolean(false)), Some(null()), Some(fails_from(120))];
    let projs = vec![vec![], vec![col(0), col(1)], vec![col(0), div()]];
    for pred in &preds {
        for proj in &projs {
            for limit in [None, Some(0), Some(3), Some(1000)] {
                let p = plan(pred.clone(), proj.clone(), limit);
                let want = select_ref(&slices, &p);
                for m in morsels(slices.len()) {
                    assert_eq!(select_morsels(&slices, &p, m, Global), want, "m={m} {pred:?} {proj:?} {limit:?}");
                }
            }
        }
    }
    // The first slice fails with DivByZero, the last with TypeMismatch.
    let p = plan(Some(fails_from(120)), vec![div()], None);
    assert_eq!(select_ref(&slices, &p), Err(EvalError::DivByZero));
    let p = plan(Some(fails_from(120)), vec![col(0)], None);
    assert_eq!(select_ref(&slices, &p), Err(EvalError::TypeMismatch));
}

#[test]
fn project_morsels_agree() {
    use BinOp::*;
    let rows = sample_rows(&(0..60).collect::<Vec<_>>());
    // Rows 30 to 59 fail with TypeMismatch, but row 41 fails first with
    // DivByZero: a later morsel reports a different error.
    let projs = vec![vec![], vec![col(1), bin(Mul, col(0), col(2))], vec![fails_at(41), fails_from(30)]];
    for proj in &projs {
        for limit in [None, Some(0), Some(1), Some(30), Some(31), Some(59), Some(1000)] {
            let want = project_ref(&rows, proj, limit);
            for m in morsels(rows.len()) {
                assert_eq!(project_morsels(&rows, proj, limit, m, Global), want, "m={m} {proj:?} {limit:?}");
            }
        }
    }
    assert_eq!(project_ref(&rows, &projs[2], None), Err(EvalError::TypeMismatch));
    assert_eq!(project_ref(&rows, &projs[2], Some(30)).map(|r| r.len()), Ok(30));
}

/// The projection list over the rows WHERE keeps, as `sel_rows` without a
/// limit: the first error in row order, of WHERE or of the projection.
fn sel_ref(rows: &[Vec<Value>], pred: &Option<Expr>, proj: &[Expr]) -> Result<Vec<Vec<Value>>, EvalError> {
    let mut out = Vec::new();
    for r in rows {
        if holds(pred, r)? {
            out.push(proj.iter().map(|e| eval_row(e, r)).collect::<Result<Vec<_>, _>>()?);
        }
    }
    Ok(out)
}

#[test]
fn sel_morsels_agree() {
    use BinOp::*;
    let rows = sample_rows(&(0..60).collect::<Vec<_>>());
    let preds =
        vec![None, Some(bin(Ne, col(2), int(2))), Some(boolean(false)), Some(fails_from(30)), Some(fails_at(41))];
    let projs = vec![vec![], vec![col(1), bin(Mul, col(0), col(2))], vec![fails_at(17)], vec![fails_from(30)]];
    for pred in &preds {
        for proj in &projs {
            let want = sel_ref(&rows, pred, proj);
            for m in morsels(rows.len()) {
                assert_eq!(sel_morsels(&rows, pred, proj, m, Global), want, "m={m} {pred:?} {proj:?}");
            }
        }
    }
    // The projection fails on a kept row before WHERE fails on a later row,
    // and the other way round.
    assert_eq!(sel_ref(&rows, &Some(fails_from(30)), &[fails_at(17)]), Err(EvalError::DivByZero));
    assert_eq!(sel_ref(&rows, &Some(fails_at(41)), &[fails_from(30)]), Err(EvalError::TypeMismatch));
    assert_eq!(sel_ref(&rows, &Some(fails_from(30)), &[fails_at(41)]), Err(EvalError::TypeMismatch));
    assert_eq!(sel_ref(&rows, &Some(bin(Ne, col(2), int(2))), &[col(0)]).map(|r| r.len()), Ok(36));
}

#[test]
fn filter_morsels_agree() {
    use BinOp::*;
    let rows = sample_rows(&(0..60).collect::<Vec<_>>());
    let preds = vec![
        None,
        Some(boolean(false)),
        Some(boolean(true)),
        Some(null()),
        Some(bin(Ne, col(2), int(2))),
        Some(un(UnOp::IsNull, col(2))),
        // TypeMismatch from row 30 on; DivByZero at row 41.
        Some(bin(And, fails_at(41), fails_from(30))),
        Some(fails_from(59)),
    ];
    for pred in &preds {
        let want = filter_ref(&rows, pred);
        for m in morsels(rows.len()) {
            assert_eq!(filter_morsels(rows.clone(), pred, m, Global), want, "m={m} {pred:?}");
        }
    }
    assert_eq!(filter_ref(&rows, &preds[6]), Err(EvalError::TypeMismatch));
    assert_eq!(filter_ref(&rows, &preds[5]).map(|r| r.len()), Ok(12));
}

/// Every split of the left rows into morsels gives the sequential join.
#[test]
fn join_morsels_agree() {
    let left = sample_rows(&(0..40).collect::<Vec<_>>());
    let right = sample_rows(&(0..12).collect::<Vec<_>>());
    // Over `left ++ right`. With key c, left row 26 (c = 2) is the first
    // row from 26 on with a match: TypeMismatch. Row 31 (c = 3) fails with
    // DivByZero.
    let late = bin(BinOp::And, fails_at(31), fails_from(26));
    let residuals = [None, Some(bin(BinOp::Lt, col(0), col(3))), Some(null()), Some(late)];
    for (ri, residual) in residuals.iter().enumerate() {
        for left_outer in [false, true] {
            for keys in [vec![], vec![2], vec![2, 0]] {
                let jp = JoinPlan {
                    left_keys: keys.clone(),
                    right_keys: keys.clone(),
                    residual: residual.clone(),
                    left_outer,
                    right_width: 3,
                };
                let want = hash_join(&left, &right, &jp, Global);
                for m in morsels(left.len()) {
                    assert_eq!(join_morsels(&left, &right, &jp, m, Global), want, "m={m} {jp:?}");
                }
                if ri == 3 && keys == [2] {
                    assert_eq!(want, Err(EvalError::TypeMismatch));
                }
            }
        }
    }
}

/// A meter that refuses charges above `cap` bytes in total.
struct Cap {
    cap: usize,
    used: std::sync::atomic::AtomicUsize,
}

impl Meter for Cap {
    fn try_charge(&self, bytes: usize) -> bool {
        use std::sync::atomic::Ordering::Relaxed;
        self.used.try_update(Relaxed, Relaxed, |u| u.checked_add(bytes).filter(|&n| n <= self.cap)).is_ok()
    }

    fn release(&self, bytes: usize) {
        self.used.fetch_sub(bytes, std::sync::atomic::Ordering::Relaxed);
    }
}

/// Under every budget a kernel returns its exact result or `OutOfMemory`
/// (`or_oom`), and every byte it charged is returned once its output drops.
#[test]
fn metered_kernels_fail_cleanly() {
    use std::sync::atomic::Ordering::Relaxed;
    use BinOp::*;
    let keys: Vec<i64> = (1..=300).collect();
    let l = leaf(&keys);
    let slices = [whole(&l)];
    let rows = sample_rows(&keys);
    let p = plan(Some(bin(Ne, col(2), int(3))), vec![col(0), col(2)], None);
    let pd = plan(None, vec![col(2)], None);
    let jp = JoinPlan { left_keys: vec![2], right_keys: vec![2], residual: None, left_outer: true, right_width: 3 };
    let want = select(&slices, &p, Global).unwrap();
    let want_d = distinct_rows(select(&slices, &pd, Global).unwrap(), Global).unwrap();
    let want_j = hash_join(&rows[..12], &rows, &jp, Global).unwrap();
    let sliced: Vec<LeafSlice> =
        (0..15).map(|i| LeafSlice { leaf: l.clone(), start: i * 20, end: i * 20 + 20 }).collect();
    let proj = vec![col(0), bin(Mul, col(2), int(2))];
    let fp = Some(bin(Ne, col(2), int(3)));
    let want_p = project_ref(&rows, &proj, None).unwrap();
    let want_f = filter_ref(&rows, &fp).unwrap();
    let (mut ok, mut oom) = (0, 0);
    for cap in (0..40_000).step_by(211) {
        let m = Cap { cap, used: std::sync::atomic::AtomicUsize::new(0) };
        let a = Metered(&m);
        let rs = [
            select(&slices, &p, a).map(|r| assert_eq!(r[..], want[..])),
            select(&slices, &pd, a).and_then(|r| distinct_rows(r, a)).map(|r| assert_eq!(r[..], want_d[..])),
            hash_join(&rows[..12], &rows, &jp, a).map(|r| assert_eq!(r[..], want_j[..])),
            select_morsels(&sliced, &p, 4, a).map(|r| assert_eq!(r[..], want[..])),
            project_morsels(&rows, &proj, None, 13, a).map(|r| assert_eq!(r[..], want_p[..])),
            join_morsels(&rows[..12], &rows, &jp, 5, a).map(|r| assert_eq!(r[..], want_j[..])),
            {
                let mut v = Vec::new_in(a);
                v.try_reserve_exact(rows.len())
                    .map_err(|_| EvalError::OutOfMemory)
                    .and_then(|()| {
                        v.extend(rows.iter().cloned());
                        filter_morsels(v, &fp, 17, a)
                    })
                    .map(|r| assert_eq!(r[..], want_f[..]))
            },
        ];
        for r in rs {
            match r {
                Ok(()) => ok += 1,
                Err(e) => {
                    assert_eq!(e, EvalError::OutOfMemory, "cap {cap}");
                    oom += 1;
                },
            }
        }
        assert_eq!(m.used.load(Relaxed), 0, "cap {cap}");
    }
    assert!(ok > 0 && oom > 0, "ok {ok} oom {oom}");
}

// ===================================================================
// the vector path
// ===================================================================

/// Two leaves of 700 and 500 rows, the second scanned from row 3 to 480:
/// several batches per leaf, a partial last batch, and a batch that does
/// not start at row 0.
fn big_slices() -> Vec<LeafSlice> {
    let a = leaf(&(0..700).collect::<Vec<_>>());
    let b = leaf(&(1000..1500).collect::<Vec<_>>());
    vec![whole(&a), LeafSlice { leaf: b, start: 3, end: 480 }]
}

fn slice_rows(slices: &[LeafSlice]) -> Vec<Vec<Value>> {
    slices.iter().flat_map(|s| (s.start..s.end).map(|i| s.leaf.row(i).unwrap())).collect()
}

/// Predicates over `(k, "r<k>", c)` with `c = k % 4`, NULL when `k % 5 == 0`.
/// The first two are guards that must stay on the vector path.
fn vector_preds() -> Vec<Expr> {
    use BinOp::*;
    use UnOp::*;
    vec![
        // x <> 0 AND y / x > 1, and an OR form.
        bin(And, bin(Ne, col(2), int(0)), bin(Gt, bin(Div, col(0), col(2)), int(1))),
        bin(Or, bin(Eq, col(2), int(0)), bin(Gt, bin(Rem, col(0), col(2)), int(0))),
        // Unguarded: DivByZero on the first row with c = 0.
        bin(Gt, bin(Div, col(0), col(2)), int(1)),
        // The guard leaves c = 0 open: DivByZero.
        bin(Or, un(IsNull, col(2)), bin(Eq, bin(Rem, col(0), col(2)), int(1))),
        // Overflow from k = 2 on; an error late in a batch (k = 300).
        bin(Gt, bin(Mul, col(0), int(1 << 62)), int(0)),
        fails_at(300),
        fails_from(1200),
        // Text, NULLs, NOT, negation, literals.
        bin(Ge, col(1), text("r5")),
        bin(And, bin(Ne, col(1), text("r12")), un(IsNotNull, col(2))),
        bin(Lt, col(1), col(1)),
        un(Not, bin(Eq, col(2), int(1))),
        bin(Gt, bin(Add, col(2), int(1)), int(2)),
        bin(Lt, un(Neg, col(2)), int(-1)),
        bin(Eq, col(2), null()),
        null(),
        boolean(true),
        boolean(false),
        bin(Or, bin(And, bin(Gt, col(0), int(100)), bin(Lt, col(0), int(600))), un(IsNull, col(2))),
        // A type error in every row.
        bin(Gt, bin(Add, col(1), int(1)), int(0)),
        // A text operator the kernels do not handle: per row.
        bin(Eq, bin(Concat, col(1), text("!")), text("r7!")),
    ]
}

/// `vec_keep` on every batch: when it answers, the mask is WHERE on each
/// row, and it cannot answer when a row fails. The guards always answer.
#[test]
fn vector_keep_matches_rows() {
    let slices = big_slices();
    for (pi, pred) in vector_preds().iter().enumerate() {
        let mut answered = 0;
        for s in &slices {
            let mut lo = s.start;
            while lo < s.end {
                for n in [1, 7, BATCH] {
                    let n = n.min(s.end - lo);
                    let b = Batch { leaf: &s.leaf, lo, n };
                    let want: Vec<Result<bool, EvalError>> =
                        (lo..lo + n).map(|i| holds(&Some(pred.clone()), &s.leaf.row(i).unwrap())).collect();
                    match vec_keep(pred, &b) {
                        Some(mask) => {
                            answered += 1;
                            for (i, w) in want.iter().enumerate() {
                                assert_eq!(*w, Ok(mask[i]), "{pred:?} row {}", lo + i);
                            }
                        },
                        None => assert!(pi >= 2, "guard {pred:?} fell back at row {lo}"),
                    }
                }
                lo += BATCH.min(s.end - lo);
            }
        }
        if pi < 2 {
            assert!(answered > 0);
        }
    }
}

/// `select` over the batches equals the per-row reference, including which
/// error wins, LIMIT, and projection errors.
#[test]
fn vector_select_agrees() {
    use BinOp::*;
    let slices = big_slices();
    let projs = vec![
        vec![],
        vec![col(0)],
        vec![col(1), bin(Concat, col(1), text("!")), col(2)],
        vec![bin(Div, int(100), col(2))],
    ];
    let mut preds: Vec<Option<Expr>> = vec![None];
    preds.extend(vector_preds().into_iter().map(Some));
    let limits = [None, Some(0), Some(1), Some(5), Some(255), Some(256), Some(257), Some(300), Some(301), Some(2000)];
    for pred in &preds {
        for proj in &projs {
            for limit in limits {
                let p = plan(pred.clone(), proj.clone(), limit);
                assert_eq!(select(&slices, &p, Global), select_ref(&slices, &p), "{pred:?} {proj:?} {limit:?}");
            }
        }
    }
    // The guard keeps rows, without an error.
    let p = plan(preds[1].clone(), vec![col(0)], None);
    assert!(matches!(select(&slices, &p, Global), Ok(r) if !r.is_empty()));
    // The late error: LIMIT 300 stops before k = 300, LIMIT 301 does not.
    let p = plan(Some(fails_at(300)), vec![col(0)], Some(300));
    assert_eq!(select(&slices, &p, Global).map(|r| r.len()), Ok(300));
    let p = plan(Some(fails_at(300)), vec![col(0)], Some(301));
    assert_eq!(select(&slices, &p, Global), Err(EvalError::DivByZero));
}

/// A DISTINCT set starts empty, repeats one value across windows, then
/// promotes on a different value. Each morsel also sees singleton groups
/// that merge into both empty and previously promoted sets.
#[test]
fn grouped_distinct_singletons() {
    let rows = [None, Some(b"a".as_slice()), Some(b"a"), Some(b""), Some(b"\0\xff"), Some(b"a")];
    let mut slices = Vec::new();
    for x in rows {
        let vals = vec![
            vec![Value::Int(1), x.map_or(Value::Null, |v| Value::Text(v.to_vec()))],
            vec![Value::Int(2), Value::Text(vec![0, 255])],
            vec![Value::Int(3), Value::Null],
        ];
        let leaf =
            Arc::new(Leaf::from_rows(&[ColType::Int, ColType::Text], &[Key::int(0), Key::int(1), Key::int(2)], &vals));
        slices.push(whole(&leaf));
    }
    let plan = || GroupAgg {
        pred: None,
        args: vec![col(0), col(1)],
        nkeys: 1,
        calls: vec![AggCall { f: AggFn::Count, arg: Some(1), distinct: true }],
    };
    let rows = slice_rows(&slices);
    let want = group_ref(&rows, &plan()).unwrap();
    assert_eq!(
        want.iter().map(|r| r[1].clone()).collect::<Vec<_>>(),
        vec![Value::Int(3), Value::Int(1), Value::Int(0)]
    );
    for m in [1, 2, 5, 6] {
        assert_eq!(group_agg_rows(&rows, &plan(), m).unwrap(), want);
        assert_eq!(group_agg_leaves(&slices, &plan(), m).unwrap(), want);
        let mut fold = GroupFold::start(plan()).unwrap();
        for window in slices.chunks(2) {
            fold = fold.feed(window, m).unwrap();
        }
        assert_eq!(fold.finish().unwrap(), want);
    }
}

/// Text duplicates and NULLs recur across vector batches, morsels and
/// windows. Once a window is released, earlier values must still compare.
#[test]
fn vector_distinct_across_windows() {
    use AggFn::*;
    let keys = (0..700).map(Key::int).collect::<Vec<_>>();
    let rows = (0..700)
        .map(|i| {
            let text = match i % 7 {
                0 => Value::Null,
                1 => Value::Text(vec![]),
                n => Value::Text([vec![0, 255], vec![n as u8; 513]].concat()),
            };
            vec![Value::Int(i), text]
        })
        .collect::<Vec<_>>();
    let make = || {
        let leaf = Arc::new(Leaf::from_rows(&[ColType::Int, ColType::Text], &keys, &rows));
        vec![whole(&leaf), LeafSlice { leaf, start: 5, end: 523 }]
    };
    let plan = || GroupAgg {
        pred: Some(bin(BinOp::Gt, col(0), int(10))),
        args: vec![col(1), bin(BinOp::Rem, col(0), int(17))],
        nkeys: 0,
        calls: vec![
            AggCall { f: Count, arg: Some(0), distinct: true },
            AggCall { f: CountStar, arg: None, distinct: false },
            AggCall { f: Sum, arg: Some(1), distinct: true },
            AggCall { f: Min, arg: Some(0), distinct: true },
        ],
    };
    let mut all = slice_rows(&make());
    all.extend(slice_rows(&make()));
    let want = group_ref(&all, &plan()).unwrap();
    assert_eq!(want[0], vec![Value::Int(6), Value::Int(2402), Value::Int(136), Value::Text(vec![])]);
    for m in [1, 2] {
        let mut fold = GroupFold::start(plan()).unwrap();
        for _ in 0..2 {
            fold = fold.feed(&make(), m).unwrap();
        }
        assert_eq!(fold.finish().unwrap(), want);
    }
}

/// GROUP BY and ungrouped aggregates over the batches equal the per-row paths
/// (`group_agg_rows` and the reference): small keys found by direct
/// indexing, keys past it, negative, NULL and text keys, and errors in a
/// lane of WHERE, of an argument and of an accumulator.
#[test]
fn vector_group_agrees() {
    use AggFn::*;
    use BinOp::*;
    let slices = big_slices();
    let rows = slice_rows(&slices);
    let calls = |fs: &[(AggFn, Option<usize>, bool)]| {
        fs.iter().map(|&(f, arg, distinct)| AggCall { f, arg, distinct }).collect::<Vec<_>>()
    };
    // Over `[key, k, "r<k>", c]`.
    let all = calls(&[
        (CountStar, None, false),
        (Count, Some(3), false),
        (Sum, Some(1), false),
        (Min, Some(2), false),
        (Max, Some(2), false),
        (Sum, Some(3), false),
        (Max, Some(3), false),
    ]);
    let over = |key: Expr| vec![key, col(0), col(1), col(2)];
    let with = |key: Expr, arg: Expr| vec![key, col(0), col(1), col(2), arg];
    let guard = || bin(And, bin(Ne, col(2), int(0)), bin(Gt, bin(Div, col(0), col(2)), int(1)));
    let cols = || vec![col(0), col(1), col(2)];
    let div300 = || bin(Div, int(100), bin(Sub, col(0), int(300)));
    let big600 = || bin(Mul, col(0), int(i64::MAX / 600));
    type Case = (Option<Expr>, Vec<Expr>, usize, Vec<AggCall>, Option<EvalError>);
    let cases: Vec<Case> = vec![
        // No GROUP BY.
        (
            None,
            cols(),
            0,
            calls(&[(CountStar, None, false), (Sum, Some(0), false), (Min, Some(1), false), (Count, Some(2), false)]),
            None,
        ),
        (Some(guard()), cols(), 0, calls(&[(Sum, Some(0), false), (Max, Some(1), false)]), None),
        // Small keys (direct indexing) with NULL (hashed).
        (None, over(col(2)), 1, all.clone(), None),
        (Some(guard()), over(col(2)), 1, all.clone(), None),
        (None, over(bin(Rem, col(0), int(7))), 1, all.clone(), None),
        // 1000 groups; keys past DMAP_MAX and negative keys.
        (None, over(bin(Rem, col(0), int(1000))), 1, all.clone(), None),
        (None, over(bin(Mul, col(0), int(5))), 1, all.clone(), None),
        (None, over(bin(Sub, bin(Rem, col(0), int(50)), int(25))), 1, all.clone(), None),
        // Text and two-column keys.
        (None, vec![col(1), col(0)], 1, calls(&[(CountStar, None, false), (Sum, Some(1), false)]), None),
        (
            None,
            vec![col(2), bin(Rem, col(0), int(3)), col(0)],
            2,
            calls(&[(CountStar, None, false), (Sum, Some(2), false)]),
            None,
        ),
        // A DISTINCT accumulator fails before a later argument error.
        (None, vec![col(1), div300()], 0, calls(&[(Sum, Some(0), true)]), Some(EvalError::TypeMismatch)),
        (None, vec![col(1), div300()], 0, calls(&[(Count, Some(0), true)]), Some(EvalError::DivByZero)),
        (None, cols(), 0, calls(&[(Sum, Some(1), true)]), Some(EvalError::TypeMismatch)),
        // Grouped DISTINCT: the per-row path.
        (None, over(col(2)), 1, calls(&[(Count, Some(1), true), (Sum, Some(3), false)]), None),
        // An argument that divides by zero, unless WHERE drops that row.
        (None, with(col(2), div300()), 1, calls(&[(Sum, Some(4), false)]), Some(EvalError::DivByZero)),
        (Some(bin(Ne, col(0), int(300))), with(col(2), div300()), 1, calls(&[(Sum, Some(4), false)]), None),
        // An argument that overflows from k = 601 on, unless WHERE drops it.
        (None, with(col(2), big600()), 1, calls(&[(CountStar, None, false)]), Some(EvalError::Overflow)),
        (Some(bin(Lt, col(0), int(600))), with(col(2), big600()), 1, calls(&[(Max, Some(4), false)]), None),
        // WHERE fails from k = 1200 on; at k = 300.
        (Some(fails_from(1200)), over(col(2)), 1, all.clone(), Some(EvalError::TypeMismatch)),
        (Some(fails_at(300)), over(col(2)), 1, all.clone(), Some(EvalError::DivByZero)),
        // SUM over text fails in the accumulator.
        (
            None,
            over(col(2)),
            1,
            calls(&[(CountStar, None, false), (Sum, Some(2), false)]),
            Some(EvalError::TypeMismatch),
        ),
        // Every value fits, the sum does not: Overflow at finish.
        (
            None,
            vec![bin(Rem, col(0), int(2)), bin(Mul, col(0), int(i64::MAX / 2000))],
            1,
            calls(&[(Sum, Some(1), false)]),
            Some(EvalError::Overflow),
        ),
    ];
    for (pred, args, nkeys, calls, err) in cases {
        let q = GroupAgg { pred, args, nkeys, calls };
        let want = group_agg_rows(&rows, &q, 1);
        assert_eq!(want.as_ref().err(), err.as_ref(), "{:?} {:?}", q.pred, q.args);
        assert_eq!(want, group_ref(&rows, &q), "reference {:?} {:?}", q.pred, q.args);
        for m in [1, 2] {
            assert_eq!(group_agg_leaves(&slices, &q, m), want, "leaves m={m} {:?} {:?}", q.pred, q.args);
        }
    }
}

// ===================================================================
// running a plan
// ===================================================================

fn ints(rows: &[&[i64]]) -> Vec<Vec<Value>> {
    rows.iter().map(|r| r.iter().map(|&v| Value::Int(v)).collect()).collect()
}

/// `SELECT DISTINCT a.1, b.1 FROM a, b WHERE a.0 = b.0 AND a.1 > 1`, run as
/// bound and after the planner's rewrites (both conjuncts marked, `a.1 > 1`
/// pushed to `a`, and `a.0 = b.0` made a hash node), with OFFSET and LIMIT.
#[test]
fn run_query_as_bound_and_planned() {
    use crate::lplan::{Dir, LPlan, Planned, Step};
    use crate::lrun::run_query;
    let ts = vec![ints(&[&[1, 5], &[2, 1], &[3, 7], &[3, 7]]), ints(&[&[1, 10], &[3, 30], &[3, 31], &[4, 40]])];
    let bound = || {
        let pred = bin(BinOp::And, bin(BinOp::Eq, col(0), col(2)), bin(BinOp::Gt, col(1), int(1)));
        let cross = LPlan::Cross(Box::new(LPlan::Scan(0)), Box::new(LPlan::Scan(1)));
        let body = LPlan::Project(vec![col(1), col(3)], Box::new(LPlan::Filter(pred, Box::new(cross))));
        Planned::new(LPlan::Distinct(Box::new(body)), vec![2, 2])
    };
    let run = |pl: &Planned, offset: usize, limit: Option<usize>| {
        let Ok(mut rows) = run_query(pl, &ts, Global, &[], offset, limit, 2) else { panic!("the query fails") };
        rows.sort_by_key(|r| format!("{r:?}"));
        rows
    };
    let want = ints(&[&[5, 10], &[7, 30], &[7, 31]]);
    assert_eq!(run(&bound(), 0, None), want);
    let down = |n: usize| vec![Dir::Down; n];
    let pl = bound().apply(&down(2), &Step::Mark(vec![true])).apply(&down(2), &Step::Mark(vec![false]));
    let pl = pl.apply(&down(4), &Step::MarkLeft).apply(&down(3), &Step::Hash(true));
    let hash = match pl.plan() {
        LPlan::Distinct(p) => match &**p {
            LPlan::Project(_, f) => match &**f {
                LPlan::Filter(_, h) => matches!(&**h, LPlan::Hash(..)),
                _ => false,
            },
            _ => false,
        },
        _ => false,
    };
    assert!(hash, "the planned plan has a hash node");
    assert_eq!(run(&pl, 0, None), want);
    assert_eq!(run(&pl, 1, Some(1)).len(), 1);
    assert_eq!(run(&pl, 5, None).len(), 0);
    // A failing predicate is an error of the query.
    let bad = Planned::new(LPlan::Filter(bin(BinOp::Div, int(1), col(0)), Box::new(LPlan::Scan(0))), vec![2]);
    assert!(run_query(&bad, &vec![ints(&[&[0, 0]])], Global, &[], 0, None, 2).is_err());
    // Rows that do not have their table's width are corrupt.
    let short = vec![ints(&[&[1]]), ints(&[&[1, 10]])];
    assert!(run_query(&bound(), &short, Global, &[], 0, None, 2).is_err());
}

/// A hash node gives the rows of the mark of its key equality over the
/// cross product, on either build side: NULL keys, keys of different types
/// and failing keys (division by zero, a type error) included.
#[test]
fn hash_node_matches_mark() {
    use crate::lplan::{LPlan, Planned};
    use crate::lrun::run_query;
    let row = |k: Value, t: i64| vec![k, Value::Int(t)];
    let mixed = vec![
        row(Value::Int(1), 0),
        row(Value::Int(2), 1),
        row(Value::Null, 2),
        row(tv("t"), 3),
        row(Value::Bool(true), 4),
        row(Value::Int(0), 5),
        row(Value::Int(1), 6),
        row(Value::Int(10), 7),
    ];
    let ints = vec![row(Value::Int(1), 10), row(Value::Null, 11), row(Value::Int(5), 12), row(Value::Int(1), 13)];
    let other = vec![row(tv("t"), 20), row(Value::Int(10), 21), row(Value::Bool(true), 22), row(Value::Int(2), 23)];
    let nulls = vec![row(Value::Null, 30), row(Value::Null, 31)];
    let ts = vec![mixed, ints, other, nulls, vec![]];
    let div = |c: usize| bin(BinOp::Div, int(10), col(c));
    // Each key pair, and the right key as the equality reads it.
    let keys = [(col(0), col(0), col(2)), (div(0), col(0), col(2)), (col(0), div(0), div(2)), (div(0), div(0), div(2))];
    let sorted = |pl: LPlan| {
        let Ok(mut rows) = run_query(&Planned::new(pl, vec![2; 5]), &ts, Global, &[], 0, None, 4) else {
            panic!("the join fails")
        };
        rows.sort_by_key(|r| format!("{r:?}"));
        rows
    };
    let mut found = 0;
    for l in 0..ts.len() {
        for r in 0..ts.len() {
            for (lk, rk, shifted) in &keys {
                let eq = bin(BinOp::Eq, lk.clone(), shifted.clone());
                let cross = LPlan::Cross(Box::new(LPlan::Scan(l)), Box::new(LPlan::Scan(r)));
                let want = sorted(LPlan::Mark(eq, Box::new(cross)));
                for bl in [false, true] {
                    let (a, b) = (Box::new(LPlan::Scan(l)), Box::new(LPlan::Scan(r)));
                    let got = sorted(LPlan::Hash(lk.clone(), rk.clone(), 2, bl, a, b));
                    assert_eq!(got, want, "tables {l} and {r}, build left {bl}");
                }
                found += want.len();
            }
        }
    }
    assert!(found > 0);
}

/// Over more rows than one morsel, a filter, a projection and a hash node
/// give the rows that one pass over the table gives, in its order.
#[test]
fn plan_nodes_in_morsels() {
    use crate::lplan::{LPlan, Planned};
    use crate::lrun::run_query;
    use clank_spec::plan::{Fault, QueryError};
    let n: i64 = 10_000;
    let big: Vec<Vec<Value>> = (0..n).map(|i| vec![Value::Int(i), Value::Int(i % 7)]).collect();
    let small: Vec<Vec<Value>> = (0..5).map(|k| vec![Value::Int(k), Value::Int(k * 10)]).collect();
    let ts = vec![big.clone(), small];
    let run = |pl: LPlan, width: usize| run_query(&Planned::new(pl, vec![2, 2]), &ts, Global, &[], 0, None, width);
    let scan = |t: usize| Box::new(LPlan::Scan(t));
    let Ok(got) = run(LPlan::Filter(bin(BinOp::Eq, col(1), int(3)), scan(0)), 2) else { panic!("the filter fails") };
    let want: Vec<_> = big.iter().filter(|r| r[1] == Value::Int(3)).cloned().collect();
    assert_eq!(got, want);
    // The last row divides by zero.
    let last = bin(BinOp::Div, int(1), bin(BinOp::Sub, col(0), int(n - 1)));
    assert!(run(LPlan::Filter(bin(BinOp::Eq, last, int(0)), scan(0)), 2).is_err());
    let Ok(got) = run(LPlan::Project(vec![col(1), col(0)], scan(0)), 2) else { panic!("the projection fails") };
    let want: Vec<_> = big.iter().map(|r| vec![r[1].clone(), r[0].clone()]).collect();
    assert_eq!(got, want);
    // A projection of a filter runs as one select: over the table in place,
    // or over the rows of the plan below.
    let sel = |e: Expr, q: Box<LPlan>| LPlan::Project(vec![col(0)], Box::new(LPlan::Filter(e, q)));
    let three = || bin(BinOp::Eq, col(1), int(3));
    let want: Vec<_> = big.iter().filter(|r| r[1] == Value::Int(3)).map(|r| vec![r[0].clone()]).collect();
    for q in [scan(0), Box::new(LPlan::Filter(boolean(true), scan(0))), Box::new(LPlan::Distinct(scan(0)))] {
        let Ok(mut got) = run(sel(three(), q), 1) else { panic!("the select fails") };
        got.sort_by_key(|r| format!("{r:?}"));
        let mut want = want.clone();
        want.sort_by_key(|r| format!("{r:?}"));
        assert_eq!(got, want);
    }
    let last = bin(BinOp::Div, int(1), bin(BinOp::Sub, col(0), int(n - 1)));
    assert!(matches!(run(sel(bin(BinOp::Eq, last, int(0)), scan(0)), 1), Err(QueryError::Fault(Fault::DivByZero))));
    let last = bin(BinOp::Div, int(1), bin(BinOp::Sub, col(0), int(n - 1)));
    let p = LPlan::Project(vec![last], Box::new(LPlan::Filter(bin(BinOp::Ge, col(0), int(0)), scan(0))));
    assert!(matches!(run(p, 1), Err(QueryError::Fault(Fault::DivByZero))));
    // A table beyond the snapshot has no rows.
    assert!(matches!(run(LPlan::Project(vec![col(0)], scan(5)), 1), Ok(v) if v.is_empty()));
    assert!(matches!(run(sel(three(), scan(5)), 1), Ok(v) if v.is_empty()));
    let key = |r: &Vec<Value>| format!("{r:?}");
    let mut want: Vec<_> = (0..n)
        .filter(|i| i % 7 < 5)
        .map(|i| vec![Value::Int(i), Value::Int(i % 7), Value::Int(i % 7), Value::Int(i % 7 * 10)])
        .collect();
    want.sort_by_key(key);
    for bl in [false, true] {
        let Ok(mut got) = run(LPlan::Hash(col(1), col(0), 2, bl, scan(0), scan(1)), 4) else {
            panic!("the join fails")
        };
        got.sort_by_key(key);
        assert_eq!(got, want, "build left {bl}");
    }
}

/// ORDER BY in `run_query` gives the rows that a stable sort by
/// `sort_order` gives, through OFFSET and LIMIT and cut to the width: NULLs
/// first and last, DESC, ties, values of every type, more rows than a
/// morsel (`par_sort_rows`), and a key beyond the rows an error.
#[test]
fn run_query_orders_rows() {
    use crate::lplan::{LPlan, Planned};
    use crate::lrun::run_query;
    use crate::order::{sort_order, SortKey};
    let mut seed: u64 = 0x9e37_79b9_7f4a_7c15;
    let mut next = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    let val = |r: u64| match r % 6 {
        0 => Value::Null,
        1 => Value::Bool(r % 12 < 6),
        2 => tv(["a", "b", "ab", ""][(r / 6 % 4) as usize]),
        _ => Value::Int((r / 6 % 7) as i64 - 3),
    };
    let mut rows = Vec::new();
    for i in 0..10_000 {
        let (x, y) = (next(), next());
        rows.push(vec![val(x), val(y), Value::Int(i)]);
    }
    let ts = vec![rows.clone()];
    let pl = Planned::new(LPlan::Scan(0), vec![3]);
    let key = |col: usize, desc: bool, nulls_first: bool| SortKey { col, desc, nulls_first };
    let orders = [
        vec![key(0, false, true)],
        vec![key(0, true, false), key(1, false, false)],
        vec![key(1, true, true), key(0, false, true), key(2, true, false)],
    ];
    for keys in &orders {
        for (offset, limit) in [(0, None), (10, Some(25)), (9990, Some(50)), (20_000, None)] {
            let mut want = rows.clone();
            want.sort_by(|a, b| sort_order(keys, a, b));
            let want: Vec<Vec<Value>> = want.into_iter().skip(offset).take(limit.unwrap_or(usize::MAX)).collect();
            let Ok(got) = run_query(&pl, &ts, Global, keys, offset, limit, 3) else { panic!("the query fails") };
            assert_eq!(got, want, "keys {keys:?}, offset {offset}, limit {limit:?}");
        }
    }
    // A key beyond the rows is corrupt.
    assert!(run_query(&pl, &ts, Global, &[key(3, false, false)], 0, None, 3).is_err());
}

/// `par_sort_rows` gives what a stable sort by `sort_order` gives, for every
/// morsel size: ties keep their order across morsels.
#[test]
fn par_sort_rows_is_a_stable_sort() {
    use crate::lsort::par_sort_rows;
    use crate::order::{sort_order, SortKey};
    let keys = [SortKey { col: 1, desc: true, nulls_first: false }, SortKey { col: 0, desc: false, nulls_first: true }];
    for n in [0usize, 1, 2, 3, 5, 64, 1000] {
        // Few distinct keys, NULLs among them; column 2 tells the rows apart.
        let rows: Vec<Vec<Value>> = (0..n)
            .map(|i| {
                let k = i * 7919 % 13;
                let a = if k == 0 { Value::Null } else { Value::Int((k % 5) as i64) };
                vec![a, Value::Int((i % 3) as i64), Value::Int(i as i64)]
            })
            .collect();
        let mut want = rows.clone();
        want.sort_by(|a, b| sort_order(&keys, a, b));
        for morsel in [0usize, 1, 2, 3, 7, 100, 4096] {
            let Ok(got) = par_sort_rows(&keys, rows.clone(), morsel) else { panic!("the sort fails") };
            assert_eq!(got, want, "n {n}, morsel {morsel}");
        }
    }
}

/// Without ORDER BY, a projection at the top of the plan stops after the
/// first OFFSET + LIMIT rows, and a later row that fails is not evaluated.
/// With ORDER BY, or a limit beyond the rows, every row is.
#[test]
fn run_query_stops_at_the_limit() {
    use crate::lplan::{LPlan, Planned};
    use crate::lrun::run_query;
    use crate::order::SortKey;
    use BinOp::*;
    let n = 10_000i64;
    let ts = vec![(0..n).map(|i| vec![Value::Int(i), Value::Int(i % 7)]).collect::<Vec<_>>()];
    // Fails (division by zero) on the last row only; 0 on the others but the
    // one before it.
    let last = || bin(Div, int(1), bin(Sub, col(0), int(n - 1)));
    let sel = |pred: Option<Expr>, proj: Vec<Expr>| {
        let scan = Box::new(LPlan::Scan(0));
        let body = match pred {
            Some(e) => Box::new(LPlan::Filter(e, scan)),
            None => scan,
        };
        Planned::new(LPlan::Project(proj, body), vec![2])
    };
    let ints1 = |xs: &[i64]| xs.iter().map(|&x| vec![Value::Int(x)]).collect::<Vec<_>>();
    // A projection alone.
    let pl = sel(None, vec![col(0), last()]);
    let Ok(got) = run_query(&pl, &ts, Global, &[], 3, Some(4), 2) else { panic!("the limited projection fails") };
    let want: Vec<_> = (3..7).map(|i| vec![Value::Int(i), Value::Int(0)]).collect();
    assert_eq!(got, want);
    assert!(run_query(&pl, &ts, Global, &[], 3, None, 2).is_err());
    // A projection of a filter: the rows WHERE keeps, from OFFSET.
    let pl = sel(Some(bin(And, bin(Eq, col(1), int(3)), bin(Eq, last(), int(0)))), vec![col(0)]);
    let Ok(got) = run_query(&pl, &ts, Global, &[], 2, Some(5), 1) else { panic!("the limited select fails") };
    assert_eq!(got, ints1(&[17, 24, 31, 38, 45]));
    assert!(run_query(&pl, &ts, Global, &[], 2, None, 1).is_err());
    let key = [SortKey { col: 0, desc: false, nulls_first: false }];
    assert!(run_query(&pl, &ts, Global, &key, 2, Some(5), 1).is_err());
    // A limit beyond the kept rows gives them all; OFFSET + LIMIT beyond
    // usize runs without a limit.
    let pl = sel(Some(bin(Eq, col(1), int(3))), vec![col(0)]);
    let all: Vec<i64> = (0..n).filter(|i| i % 7 == 3).collect();
    for (offset, limit) in [(0, Some(all.len())), (0, Some(all.len() + 1)), (5, Some(usize::MAX)), (1, Some(0))] {
        let Ok(got) = run_query(&pl, &ts, Global, &[], offset, limit, 1) else { panic!("the select fails") };
        let want: Vec<i64> = all.iter().copied().skip(offset).take(limit.unwrap_or(usize::MAX)).collect();
        assert_eq!(got, ints1(&want), "offset {offset}, limit {limit:?}");
    }
    let pl = sel(None, vec![col(1)]);
    let Ok(got) = run_query(&pl, &ts, Global, &[], usize::MAX, Some(1), 1) else { panic!("the projection fails") };
    assert!(got.is_empty());
}

/// An aggregate node gives what the glue's fold (`group_agg_rows`) and the
/// reference give over the same rows, error included: COUNT(*) (whose
/// argument is not read, and which is never DISTINCT), DISTINCT, NULLs, no
/// rows, SUM over text and a failing key.
#[test]
fn aggregate_node_matches_fold() {
    use crate::lplan::{LAgg, LPlan, Planned};
    use crate::lrun::run_query;
    use clank_spec::plan::{Fault, QueryError};
    use AggFn::*;
    use BinOp::*;
    let same_err = |e: &EvalError, q: &QueryError| match (e, q) {
        (EvalError::Overflow, QueryError::Fault(Fault::Overflow))
        | (EvalError::DivByZero, QueryError::Fault(Fault::DivByZero))
        | (EvalError::TypeMismatch, QueryError::Fault(Fault::TypeMismatch))
        | (EvalError::BadColumn, QueryError::Fault(Fault::BadColumn))
        | (EvalError::OutOfMemory, QueryError::OutOfMemory) => true,
        _ => false,
    };
    // Rows `[a, b, t]`: a = i % 4 (NULL when 7 divides i), b = i % 5 (NULL
    // when 3 divides i), t = "r<i % 6>".
    let rows: Vec<Vec<Value>> = (0..40i64)
        .map(|i| {
            let a = if i % 7 == 0 { Value::Null } else { Value::Int(i % 4) };
            let b = if i % 3 == 0 { Value::Null } else { Value::Int(i % 5) };
            vec![a, b, tv(&format!("r{}", i % 6))]
        })
        .collect();
    let agg = |f: AggFn, arg: Expr, distinct: bool| LAgg { f, arg, distinct };
    let all = || {
        vec![
            agg(CountStar, bin(Div, int(1), int(0)), true),
            agg(Count, col(1), false),
            agg(Count, col(1), true),
            agg(Sum, col(1), false),
            agg(Sum, col(1), true),
            agg(Min, col(2), false),
            agg(Max, col(1), false),
            agg(Max, col(2), true),
            agg(Min, col(0), true),
        ]
    };
    // (keys, aggregates, rows, expected error)
    type Case = (Vec<Expr>, Vec<LAgg>, Vec<Vec<Value>>, Option<EvalError>);
    let cases: Vec<Case> = vec![
        (vec![], all(), rows.clone(), None),
        (vec![col(0)], all(), rows.clone(), None),
        (vec![col(0), bin(Rem, col(1), int(2))], all(), rows.clone(), None),
        (vec![], all(), vec![], None),
        (vec![col(0)], all(), vec![], None),
        // SUM over text.
        (vec![col(0)], vec![agg(Sum, col(2), false)], rows.clone(), Some(EvalError::TypeMismatch)),
        (vec![], vec![agg(Sum, col(2), true)], rows.clone(), Some(EvalError::TypeMismatch)),
        // A key that divides by b = 0 (first at row 5) and SUM over text
        // (row 0): the fold reports the first in row order.
        (vec![bin(Div, int(10), col(1))], vec![agg(Count, col(1), false)], rows.clone(), Some(EvalError::DivByZero)),
        (vec![bin(Div, int(10), col(1))], vec![agg(Sum, col(2), false)], rows.clone(), Some(EvalError::TypeMismatch)),
    ];
    for (keys, aggs, rows, err) in cases {
        let nk = keys.len();
        let mut args = keys.clone();
        let mut calls = Vec::new();
        for (j, a) in aggs.iter().enumerate() {
            let star = a.f == CountStar;
            args.push(if star { null() } else { a.arg.clone() });
            calls.push(AggCall { f: a.f, arg: Some(nk + j), distinct: !star && a.distinct });
        }
        let q = GroupAgg { pred: None, args, nkeys: nk, calls };
        let want = group_agg_rows(&rows, &q, 7);
        assert_eq!(want.as_ref().err(), err.as_ref(), "{keys:?}");
        assert_eq!(want, group_ref(&rows, &q), "reference {keys:?}");
        let width = nk + aggs.len();
        let pl = Planned::new(LPlan::Aggregate(keys.clone(), aggs, Box::new(LPlan::Scan(0))), vec![3]);
        match (run_query(&pl, &vec![rows.clone()], Global, &[], 0, None, width), &want) {
            (Ok(got), Ok(want)) => assert_eq!(&got, want, "{keys:?}"),
            (Err(got), Err(want)) => assert!(same_err(want, &got), "{keys:?}: {want:?}"),
            (got, _) => panic!("{keys:?}: the node gives {:?}", got.is_ok()),
        }
    }
    // No rows and no key: one group, COUNT(*) 0 and SUM NULL.
    let pl = Planned::new(
        LPlan::Aggregate(
            vec![],
            vec![agg(CountStar, null(), false), agg(Sum, col(1), false)],
            Box::new(LPlan::Scan(0)),
        ),
        vec![3],
    );
    let Ok(got) = run_query(&pl, &vec![vec![]], Global, &[], 0, None, 2) else { panic!("the query fails") };
    assert_eq!(got, vec![vec![Value::Int(0), Value::Null]]);
}

/// The rows of a LEFT (0), semi (1) or anti (2) join by its definition:
/// each left row with the right rows ON keeps, else padded (LEFT) or itself
/// (anti); semi keeps a left row with a match. `None` when ON fails on a
/// pair.
fn join_ref(k: usize, on: &Expr, l: &[Vec<Value>], r: &[Vec<Value>], m: usize) -> Option<Vec<Vec<Value>>> {
    let mut out = Vec::new();
    for a in l {
        let mut matched = Vec::new();
        for b in r {
            let row: Vec<Value> = a.iter().chain(b).cloned().collect();
            match test_in(on, &ValuesRow { vals: &row }, true) {
                Ok(true) => matched.push(row),
                Ok(false) => {},
                Err(_) => return None,
            }
        }
        match k {
            0 if matched.is_empty() => out.push(a.iter().cloned().chain((0..m).map(|_| Value::Null)).collect()),
            0 => out.extend(matched),
            1 if !matched.is_empty() => out.push(a.clone()),
            2 if matched.is_empty() => out.push(a.clone()),
            _ => {},
        }
    }
    Some(out)
}

/// A join node gives the rows of its definition, on the hash path (ON a
/// key equality, either key failing) and on every pair (any other ON): NULL
/// keys, keys of different types, an empty side, and a failing ON an
/// error. Steps at the node's root leave it as it is; steps below it keep
/// its rows.
#[test]
fn join_node_matches_definition() {
    use crate::lplan::{Dir, LPlan, Planned, Step};
    use crate::lrun::run_query;
    use clank_spec::plan::JoinKind;
    use BinOp::*;
    let row = |k: Value, t: i64| vec![k, Value::Int(t)];
    let left_ints = vec![
        row(Value::Int(1), 0),
        row(Value::Int(2), 1),
        row(Value::Null, 2),
        row(Value::Int(0), 3),
        row(Value::Int(1), 4),
        row(Value::Int(10), 5),
        row(Value::Int(7), 6),
    ];
    let left_mixed = vec![row(Value::Int(1), 0), row(tv("t"), 1), row(Value::Bool(true), 2), row(Value::Null, 3)];
    let right_ints = vec![
        row(Value::Int(1), 10),
        row(Value::Null, 11),
        row(Value::Int(5), 12),
        row(Value::Int(1), 13),
        row(Value::Int(10), 14),
    ];
    let right_mixed = vec![row(tv("t"), 20), row(Value::Int(10), 21), row(Value::Bool(true), 22)];
    let nulls = vec![row(Value::Null, 30), row(Value::Null, 31)];
    let ts = vec![left_ints, left_mixed, vec![], right_ints, right_mixed, nulls, vec![]];
    let kind = |k: usize| match k {
        0 => JoinKind::Left,
        1 => JoinKind::Semi,
        _ => JoinKind::Anti,
    };
    let ons = [
        bin(Eq, col(0), col(2)),
        bin(Eq, bin(Div, int(10), col(0)), col(2)),
        bin(Eq, col(0), bin(Div, int(10), col(2))),
        bin(Eq, bin(Add, col(0), int(0)), bin(Sub, col(2), int(0))),
        bin(And, bin(Eq, col(0), col(2)), bin(Lt, col(1), col(3))),
        bin(Eq, col(2), col(0)),
        bin(Gt, col(1), col(3)),
        boolean(true),
    ];
    let run = |pl: &Planned, w: usize| {
        run_query(pl, &ts, Global, &[], 0, None, w).map(|mut rows| {
            rows.sort_by_key(|r| format!("{r:?}"));
            rows
        })
    };
    let scan = |t: usize| Box::new(LPlan::Scan(t));
    let (mut rows, mut errs) = (0, 0);
    for l in 0..3 {
        for r in 3..7 {
            for on in &ons {
                for k in 0..3 {
                    let w = if k == 0 { 4 } else { 2 };
                    let pl = Planned::new(LPlan::Join(kind(k), on.clone(), scan(l), scan(r)), vec![2; 7]);
                    let got = run(&pl, w);
                    match join_ref(k, on, &ts[l], &ts[r], 2) {
                        Some(mut want) => {
                            want.sort_by_key(|r| format!("{r:?}"));
                            rows += want.len();
                            assert_eq!(got.ok(), Some(want), "tables {l} and {r}, kind {k}, {on:?}");
                        },
                        None => {
                            errs += 1;
                            assert!(got.is_err(), "tables {l} and {r}, kind {k}, {on:?}");
                        },
                    }
                }
            }
        }
    }
    assert!(rows > 0 && errs > 0);
    // Under a filter on each side, before and after steps.
    let filtered = |t: usize| Box::new(LPlan::Filter(bin(Gt, col(1), int(0)), scan(t)));
    for k in 0..3 {
        let w = if k == 0 { 4 } else { 2 };
        let bound =
            || Planned::new(LPlan::Join(kind(k), bin(Eq, col(0), col(2)), filtered(0), filtered(3)), vec![2; 7]);
        let want = run(&bound(), w).ok();
        assert!(want.as_ref().is_some_and(|w| !w.is_empty()), "kind {k}");
        for step in [Step::Commute, Step::AssocLeft, Step::AssocRight, Step::Hash(true), Step::MarkLeft] {
            assert_eq!(run(&bound().apply(&vec![], &step), w).ok(), want, "kind {k}");
        }
        let pl = bound().apply(&vec![Dir::Left], &Step::Mark(vec![])).apply(&vec![Dir::Right], &Step::Mark(vec![]));
        assert_eq!(run(&pl, w).ok(), want, "kind {k}, marked");
    }
}

/// Shared group, join and DISTINCT hashes read complete words and any
/// trailing bytes. Cross-check all lengths and offsets with SQL equality.
#[test]
fn text_groups_across_word_boundaries() {
    use std::collections::BTreeMap;
    let mut ids = BTreeMap::new();
    let mut expected = Vec::<Vec<Value>>::new();
    let mut slices = Vec::new();
    for window in 0..5usize {
        let mut keys = Vec::new();
        let mut rows = Vec::new();
        for i in 0..512usize {
            let j = (i * 197 + window * 37) % 512;
            let mut s = vec![0; j % 64];
            if let Some(b) = s.last_mut() {
                *b = (j / 64) as u8;
            }
            if s.len() > 1 {
                s[0] = 255;
            }
            let pos = *ids.entry(s.clone()).or_insert_with(|| {
                expected.push(vec![Value::Text(s.clone()), Value::Int(0)]);
                expected.len() - 1
            });
            if let Value::Int(c) = &mut expected[pos][1] {
                *c += 1;
            }
            keys.push(Key::int(i as i64));
            rows.push(vec![Value::Text(s)]);
        }
        let leaf = Arc::new(Leaf::from_rows(&[ColType::Text], &keys, &rows));
        slices.push(whole(&leaf));
    }
    let plan = || GroupAgg {
        pred: None,
        nkeys: 1,
        args: vec![col(0)],
        calls: vec![AggCall { f: AggFn::CountStar, arg: None, distinct: false }],
    };
    for morsel in [1, 2, 5] {
        let mut fold = GroupFold::start(plan()).unwrap();
        for window in slices.chunks(3) {
            fold = fold.feed(window, morsel).unwrap();
        }
        assert_eq!(fold.finish().unwrap(), expected);
    }
}
