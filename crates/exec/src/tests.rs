//! Executable tests for the verified kernels. The proofs already tie the
//! kernels to the spec; these tests pin down the spec's intended meaning on
//! edge cases and exercise the (currently trusted) store contracts end to end.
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
fn short_circuit() {
    use BinOp::*;
    let boom = || bin(Div, int(1), int(0));
    assert_eq!(ev(&bin(And, boolean(false), boom())), Ok(Value::Bool(false)));
    assert_eq!(ev(&bin(Or, boolean(true), boom())), Ok(Value::Bool(true)));
    // a non-decisive left operand evaluates the right one
    assert_eq!(ev(&bin(And, boolean(true), boom())), Err(EvalError::DivByZero));
    assert_eq!(ev(&bin(And, null(), boom())), Err(EvalError::DivByZero));
    assert_eq!(ev(&bin(Or, null(), boom())), Err(EvalError::DivByZero));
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
    // ... but a decisive left operand never looks at the right one
    assert_eq!(ev(&bin(And, boolean(false), int(1))), Ok(Value::Bool(false)));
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
    Arc::new(Leaf::from_rows(&SCHEMA, keys, &sample_rows(keys)))
}

fn whole(l: &Arc<Leaf>) -> LeafSlice {
    LeafSlice { leaf: l.clone(), start: 0, end: l.len() }
}

fn plan(pred: Option<Expr>, proj: Vec<Expr>, limit: Option<u64>) -> SelectPlan {
    SelectPlan { pred, proj, limit }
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
        let keep = match &p.pred {
            None => true,
            Some(e) => match eval_row(e, &row)? {
                Value::Bool(b) => b,
                Value::Null => false,
                _ => return Err(EvalError::TypeMismatch),
            },
        };
        if keep {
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
    let a = leaf(&(0..50).collect::<Vec<_>>());
    let b = leaf(&(100..140).collect::<Vec<_>>());
    let empty = leaf(&[]);
    let slices = vec![
        LeafSlice { leaf: a.clone(), start: 3, end: 17 },
        LeafSlice { leaf: empty.clone(), start: 0, end: 0 },
        LeafSlice { leaf: a.clone(), start: 30, end: 30 },
        LeafSlice { leaf: a.clone(), start: 40, end: 50 },
        whole(&b),
    ];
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
// aggregation without GROUP BY
// ===================================================================

/// `par_map` is trusted, so check it here: every morsel size must give the
/// single-morsel result, including which error wins. Materialized rows must
/// agree with the leaf scan.
#[test]
fn scalar_agg_morsels_agree() {
    use AggFn::*;
    use BinOp::*;
    let a = leaf(&(0..50).collect::<Vec<_>>());
    let b = leaf(&(100..140).collect::<Vec<_>>());
    let empty = leaf(&[]);
    let slices = vec![
        LeafSlice { leaf: a.clone(), start: 3, end: 17 },
        LeafSlice { leaf: empty.clone(), start: 0, end: 0 },
        LeafSlice { leaf: a.clone(), start: 30, end: 30 },
        LeafSlice { leaf: a.clone(), start: 40, end: 50 },
        whole(&b),
    ];
    let rows: Vec<Vec<Value>> = slices.iter().flat_map(|s| (s.start..s.end).map(|i| s.leaf.row(i).unwrap())).collect();
    let calls = |fs: &[(AggFn, Option<usize>)]| fs.iter().map(|&(f, arg)| AggCall { f, arg }).collect::<Vec<_>>();
    let all =
        calls(&[(CountStar, None), (Count, Some(2)), (Sum, Some(0)), (Min, Some(1)), (Max, Some(2)), (Sum, Some(2))]);
    let cases: Vec<(Option<Expr>, Vec<Expr>, Vec<AggCall>)> = vec![
        (None, vec![col(0), col(1), col(2)], all.clone()),
        (Some(bin(Ne, col(2), int(2))), vec![col(0), col(1), col(2)], all.clone()),
        (Some(boolean(false)), vec![col(0), col(1), col(2)], all.clone()),
        // SUM over text: TypeMismatch at the first row.
        (None, vec![col(1)], calls(&[(CountStar, None), (Sum, Some(0))])),
        // The argument overflows from row 40 on; WHERE fails from row 45 on.
        // The first error in scan order (Overflow) must win in every split.
        (
            Some(bin(Or, bin(Lt, col(0), int(45)), bin(Add, col(1), int(1)))),
            vec![bin(Mul, col(0), int(i64::MAX / 20))],
            calls(&[(Sum, Some(0))]),
        ),
        // Every value fits, the exact sum does not: Overflow at finish.
        (None, vec![bin(Mul, col(0), int(i64::MAX / 200))], calls(&[(Sum, Some(0)), (CountStar, None)])),
    ];
    let expect_err =
        [None, None, None, Some(EvalError::TypeMismatch), Some(EvalError::Overflow), Some(EvalError::Overflow)];
    for ((pred, args, calls), err) in cases.into_iter().zip(expect_err) {
        let q = ScalarAgg { pred, args, calls };
        let want = scalar_agg_leaves(&slices, &q, slices.len());
        assert_eq!(want.as_ref().err(), err.as_ref(), "{:?}", q.pred);
        for m in 1..=slices.len() {
            assert_eq!(scalar_agg_leaves(&slices, &q, m), want, "leaves m={m} {:?}", q.pred);
        }
        for m in [1, 2, 3, 7, 50, 1000] {
            assert_eq!(scalar_agg_rows(&rows, &q, m), want, "rows m={m} {:?}", q.pred);
        }
    }
    let q = ScalarAgg { pred: None, args: vec![col(0), col(1), col(2)], calls: all };
    assert_eq!(scalar_agg_leaves(&slices, &q, 1).unwrap()[0], Value::Int(64));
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
    let (mut ok, mut oom) = (0, 0);
    for cap in (0..40_000).step_by(211) {
        let m = Cap { cap, used: std::sync::atomic::AtomicUsize::new(0) };
        let a = Metered(&m);
        let rs = [
            select(&slices, &p, a).map(|r| assert_eq!(r[..], want[..])),
            select(&slices, &pd, a).and_then(|r| distinct_rows(r, a)).map(|r| assert_eq!(r[..], want_d[..])),
            hash_join(&rows[..12], &rows, &jp, a).map(|r| assert_eq!(r[..], want_j[..])),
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
