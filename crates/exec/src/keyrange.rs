use crate::expr::*;
// Used only by ghost code, which rustc builds erase.
#[cfg(verus_keep_ghost)]
use crate::group::*;
#[cfg(verus_keep_ghost)]
use crate::scalar::*;
#[cfg(verus_keep_ghost)]
use crate::select::*;
use clank_spec::*;
use clank_store::*;
use std::alloc::Allocator;
use vstd::prelude::*;

verus! {

/// Every row on which `pred` is TRUE has its key column (an Int) inside
/// `[lo, hi]`.
pub open spec fn key_range_sound(pred: Expr, key_col: nat, lo: i64, hi: i64) -> bool {
    forall|row: Seq<Val>|
        key_col < row.len() && row[key_col as int] is Int && #[trigger] eval(pred, row) == Ok(
            Val::Bool(true),
        ) ==> lo <= row[key_col as int]->Int_0 <= hi
}

// ===================================================================
// Key-range extraction
// ===================================================================

/// `key <op> v` holds (for a comparison operator).
pub open spec fn cmp_true(op: BinOp, x: int, v: int) -> bool {
    is_cmp(op) && cmp_holds(op, int_cmp(x, v))
}

/// The mirror of a comparison: `v <op> x` iff `x <flip(op)> v`.
pub open spec fn flip_spec(op: BinOp) -> BinOp {
    match op {
        BinOp::Lt => BinOp::Gt,
        BinOp::Le => BinOp::Ge,
        BinOp::Gt => BinOp::Lt,
        BinOp::Ge => BinOp::Le,
        o => o,
    }
}

fn flip(op: BinOp) -> (r: BinOp)
    ensures
        r == flip_spec(op),
{
    match op {
        BinOp::Lt => BinOp::Gt,
        BinOp::Le => BinOp::Ge,
        BinOp::Gt => BinOp::Lt,
        BinOp::Ge => BinOp::Le,
        o => o,
    }
}

proof fn lemma_flip(op: BinOp, x: int, v: int)
    ensures
        cmp_true(op, v, x) == cmp_true(flip_spec(op), x, v),
{
}

/// Comparisons whose TRUE set is exactly an interval (all but `<>`).
pub open spec fn exact_op(op: BinOp) -> bool {
    is_cmp(op) && op != BinOp::Ne
}

fn is_exact_op(op: BinOp) -> (b: bool)
    ensures
        b == exact_op(op),
{
    match op {
        BinOp::Eq | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => true,
        _ => false,
    }
}

/// The keys `x` with `x <op> v`, as an inclusive range (empty: lo > hi);
/// for an exact operator, exactly those keys.
fn cmp_range(op: BinOp, v: i64) -> (r: (i64, i64))
    ensures
        forall|x: i64| cmp_true(op, x as int, v as int) ==> r.0 <= x <= r.1,
        exact_op(op) ==> forall|x: i64| r.0 <= x <= r.1 ==> cmp_true(op, x as int, v as int),
{
    match op {
        BinOp::Eq => (v, v),
        BinOp::Lt => {
            if v == i64::MIN {
                (i64::MAX, i64::MIN)
            } else {
                (i64::MIN, v - 1)
            }
        },
        BinOp::Le => (i64::MIN, v),
        BinOp::Gt => {
            if v == i64::MAX {
                (i64::MAX, i64::MIN)
            } else {
                (v + 1, i64::MAX)
            }
        },
        BinOp::Ge => (v, i64::MAX),
        _ => (i64::MIN, i64::MAX),
    }
}

/// `Col(k) <op> Lit(Int(v))` is TRUE only if the comparison holds on the key.
proof fn lemma_eval_col_lit(e: Expr, k: usize, v: i64, row: Seq<Val>)
    requires
        e matches Expr::Binary(op, a, b) && op != BinOp::And && op != BinOp::Or && *a == Expr::Col(k) && *b == Expr::Lit(Value::Int(v)),
        k < row.len(),
        row[k as int] is Int,
        eval(e, row) == Ok::<Val, EvalError>(Val::Bool(true)),
    ensures
        cmp_true(e->Binary_0, row[k as int]->Int_0 as int, v as int),
{
    if let Expr::Binary(op, a, b) = e {
        assert(eval(*a, row) == Ok::<Val, EvalError>(row[k as int]));
        assert(eval(*b, row) == Ok::<Val, EvalError>(Val::Int(v)));
    }
}

/// `Lit(Int(v)) <op> Col(k)` is TRUE only if the comparison holds.
proof fn lemma_eval_lit_col(e: Expr, k: usize, v: i64, row: Seq<Val>)
    requires
        e matches Expr::Binary(op, a, b) && op != BinOp::And && op != BinOp::Or && *a == Expr::Lit(
            Value::Int(v),
        ) && *b == Expr::Col(k),
        k < row.len(),
        row[k as int] is Int,
        eval(e, row) == Ok::<Val, EvalError>(Val::Bool(true)),
    ensures
        cmp_true(e->Binary_0, v as int, row[k as int]->Int_0 as int),
{
    if let Expr::Binary(op, a, b) = e {
        assert(eval(*a, row) == Ok::<Val, EvalError>(Val::Int(v)));
        assert(eval(*b, row) == Ok::<Val, EvalError>(row[k as int]));
    }
}

const FULL: (i64, i64) = (i64::MIN, i64::MAX);

proof fn lemma_full_sound(e: Expr, k: nat)
    ensures
        key_range_sound(e, k, i64::MIN, i64::MAX),
{
}

/// A comparison node that is not AND/OR.
fn cmp_node_range(e: &Expr, k: usize) -> (r: (i64, i64))
    requires
        e matches Expr::Binary(op, _, _) && op != BinOp::And && op != BinOp::Or,
    ensures
        key_range_sound(*e, k as nat, r.0, r.1),
{
    let Expr::Binary(op, a, b) = e else {
        proof {
            lemma_full_sound(*e, k as nat);
        }
        return FULL;
    };
    match (&**a, &**b) {
        (Expr::Col(c), Expr::Lit(Value::Int(v))) => {
            if *c == k {
                let r = cmp_range(*op, *v);
                assert forall|row: Seq<Val>|
                    k < row.len() && row[k as int] is Int && #[trigger] eval(*e, row) == Ok(
                        Val::Bool(true),
                    ) implies r.0 <= row[k as int]->Int_0 <= r.1 by {
                    lemma_eval_col_lit(*e, k, *v, row);
                }
                return r;
            }
        },
        (Expr::Lit(Value::Int(v)), Expr::Col(c)) => {
            if *c == k {
                let fop = flip(*op);
                let r = cmp_range(fop, *v);
                assert forall|row: Seq<Val>|
                    k < row.len() && row[k as int] is Int && #[trigger] eval(*e, row) == Ok(
                        Val::Bool(true),
                    ) implies r.0 <= row[k as int]->Int_0 <= r.1 by {
                    lemma_eval_lit_col(*e, k, *v, row);
                    lemma_flip(*op, row[k as int]->Int_0 as int, *v as int);
                }
                return r;
            }
        },
        _ => {},
    }
    proof {
        lemma_full_sound(*e, k as nat);
    }
    FULL
}

fn range(e: &Expr, k: usize) -> (r: (i64, i64))
    ensures
        key_range_sound(*e, k as nat, r.0, r.1),
    decreases e,
{
    match e {
        Expr::Binary(BinOp::And, a, b) => {
            let (l1, h1) = range(a, k);
            let (l2, h2) = range(b, k);
            let lo = if l1 >= l2 {
                l1
            } else {
                l2
            };
            let hi = if h1 <= h2 {
                h1
            } else {
                h2
            };
            // AND is TRUE only if both sides are TRUE.
            assert forall|row: Seq<Val>|
                k < row.len() && row[k as int] is Int && #[trigger] eval(*e, row) == Ok(
                    Val::Bool(true),
                ) implies lo <= row[k as int]->Int_0 <= hi by {
                assert(eval(**a, row) == Ok::<Val, EvalError>(Val::Bool(true)));
                assert(eval(**b, row) == Ok::<Val, EvalError>(Val::Bool(true)));
            }
            (lo, hi)
        },
        Expr::Binary(BinOp::Or, a, b) => {
            let (l1, h1) = range(a, k);
            let (l2, h2) = range(b, k);
            // OR is TRUE only if one side is TRUE; an empty side never is.
            let r = if l1 > h1 {
                (l2, h2)
            } else if l2 > h2 {
                (l1, h1)
            } else {
                (
                    if l1 <= l2 {
                        l1
                    } else {
                        l2
                    },
                    if h1 >= h2 {
                        h1
                    } else {
                        h2
                    },
                )
            };
            assert forall|row: Seq<Val>|
                k < row.len() && row[k as int] is Int && #[trigger] eval(*e, row) == Ok(
                    Val::Bool(true),
                ) implies r.0 <= row[k as int]->Int_0 <= r.1 by {
                assert(eval(**a, row) == Ok::<Val, EvalError>(Val::Bool(true)) || eval(**b, row)
                    == Ok::<Val, EvalError>(Val::Bool(true)));
            }
            r
        },
        Expr::Binary(_, _, _) => cmp_node_range(e, k),
        _ => {
            proof {
                lemma_full_sound(*e, k as nat);
            }
            FULL
        },
    }
}

/// Derive a key range from conjunctions/disjunctions of comparisons between
/// the key column and integer literals (the full range if nothing applies).
pub fn extract_key_range(pred: &Expr, key_col: usize) -> (r: (i64, i64))
    ensures
        key_range_sound(*pred, key_col as nat, r.0, r.1),
{
    range(pred, key_col)
}

// ===================================================================
// Restricting the scan to the key range
// ===================================================================

proof fn lemma_in_range_cons(rows: Seq<Entry>, lo: i64, hi: i64)
    requires
        rows.len() > 0,
    ensures
        entries_in_range(rows, lo, hi) == (if in_range(rows[0], lo, hi) {
            seq![rows[0]]
        } else {
            Seq::<Entry>::empty()
        }) + entries_in_range(rows.drop_first(), lo, hi),
{
    assert(rows =~= seq![rows[0]] + rows.drop_first());
    rows.drop_first().lemma_filter_prepend(rows[0], |e: Entry| in_range(e, lo, hi));
}

proof fn lemma_in_range_empty(rows: Seq<Entry>, lo: i64, hi: i64)
    requires
        rows.len() == 0,
    ensures
        entries_in_range(rows, lo, hi) == Seq::<Entry>::empty(),
{
    reveal(Seq::filter);
    assert(entries_in_range(rows, lo, hi) =~= Seq::<Entry>::empty());
}

/// `[lo, hi]` and the residual `rest` restrict a scan of `rows` filtered by
/// `pred`: a row outside the range is never TRUE under `pred`, and on a row
/// inside it `rest` filters as `pred` does (same truth value, same error).
pub open spec fn restricts(rows: Seq<Entry>, pred: Option<Expr>, rest: Option<Expr>, lo: i64, hi: i64) -> bool {
    forall|i: int|
        0 <= i < rows.len() ==> if in_range(#[trigger] rows[i], lo, hi) {
            pred_holds(rest, rows[i].1) == pred_holds(pred, rows[i].1)
        } else {
            pred_holds(pred, rows[i].1) != Ok::<bool, EvalError>(true)
        }
}

/// Scanning only `[lo, hi]` and filtering with `rest` gives the successful
/// result of filtering all of `rows` with `pred`.
///
/// Why this holds without sortedness and despite LIMIT: the restricted rows
/// are a subsequence of `rows`. Every out-of-range row that the full scan
/// reaches evaluates the predicate to `Ok(false)` (not TRUE by `restricts`,
/// and not an error because the full select is Ok), so it contributes
/// nothing and does not consume the limit. Hence both scans produce the same
/// rows in the same order and exhaust the limit at the same in-range row;
/// whatever comes after that (in either sequence) is never evaluated by
/// either scan.
pub proof fn lemma_restricts_select(
    rows: Seq<Entry>,
    pred: Option<Expr>,
    rest: Option<Expr>,
    lo: i64,
    hi: i64,
    proj: Seq<Expr>,
    limit: Option<nat>,
)
    requires
        restricts(rows, pred, rest, lo, hi),
        select_spec(rows, pred, proj, limit) is Ok,
    ensures
        select_spec(entries_in_range(rows, lo, hi), rest, proj, limit) == select_spec(
            rows,
            pred,
            proj,
            limit,
        ),
    decreases rows.len(),
{
    let sub = entries_in_range(rows, lo, hi);
    if rows.len() == 0 {
        lemma_in_range_empty(rows, lo, hi);
    } else if limit == Some(0nat) {
    } else {
        let x = rows[0];
        let tl = rows.drop_first();
        let sub_tl = entries_in_range(tl, lo, hi);
        lemma_in_range_cons(rows, lo, hi);
        assert(restricts(tl, pred, rest, lo, hi)) by {
            assert forall|i: int| 0 <= i < tl.len() implies if in_range(#[trigger] tl[i], lo, hi) {
                pred_holds(rest, tl[i].1) == pred_holds(pred, tl[i].1)
            } else {
                pred_holds(pred, tl[i].1) != Ok::<bool, EvalError>(true)
            } by {
                assert(tl[i] == rows[i + 1]);
            }
        }
        assert(rows[0] == x);
        if in_range(x, lo, hi) {
            assert(sub =~= seq![x] + sub_tl);
            assert(sub[0] == x);
            assert(sub.drop_first() =~= sub_tl);
            assert(pred_holds(rest, x.1) == pred_holds(pred, x.1));
            match pred_holds(pred, x.1) {
                Ok(false) => {
                    lemma_restricts_select(tl, pred, rest, lo, hi, proj, limit);
                },
                Ok(true) => {
                    let lim2 = match limit {
                        Some(n) => Some((n - 1) as nat),
                        None => None,
                    };
                    lemma_restricts_select(tl, pred, rest, lo, hi, proj, lim2);
                },
                Err(_) => {},
            }
        } else {
            assert(sub =~= sub_tl);
            // Out of range: the predicate is not TRUE here (`restricts`),
            // and not an error (the full select is Ok), so the row is
            // skipped.
            assert(pred_holds(pred, x.1) != Ok::<bool, EvalError>(true));
            assert(pred_holds(pred, x.1) == Ok::<bool, EvalError>(false));
            lemma_restricts_select(tl, pred, rest, lo, hi, proj, limit);
        }
    }
}

/// Restricting the scan to a sound key range does not change a successful
/// result (`lemma_restricts_select` with the predicate as its own residual).
pub proof fn lemma_range_restrict(
    rows: Seq<Entry>,
    pred: Expr,
    proj: Seq<Expr>,
    limit: Option<nat>,
    key_col: nat,
    lo: i64,
    hi: i64,
)
    requires
        pk_consistent(rows, key_col),
        key_range_sound(pred, key_col, lo, hi),
        select_spec(rows, Some(pred), proj, limit) is Ok,
    ensures
        select_spec(entries_in_range(rows, lo, hi), Some(pred), proj, limit) == select_spec(
            rows,
            Some(pred),
            proj,
            limit,
        ),
{
    assert forall|i: int| 0 <= i < rows.len() implies if in_range(#[trigger] rows[i], lo, hi) {
        pred_holds(Some(pred), rows[i].1) == pred_holds(Some(pred), rows[i].1)
    } else {
        pred_holds(Some(pred), rows[i].1) != Ok::<bool, EvalError>(true)
    } by {
        assert(key_col < rows[i].1.len() && rows[i].1[key_col as int] == Val::Int(rows[i].0));
        if !in_range(rows[i], lo, hi) {
            assert(eval(pred, rows[i].1) != Ok::<Val, EvalError>(Val::Bool(true)));
        }
    }
    lemma_restricts_select(rows, Some(pred), Some(pred), lo, hi, proj, limit);
}

// ===================================================================
// Exact key ranges: dropping the conjuncts the range already decides
// ===================================================================

/// How AND, OR and WHERE read an evaluation result: booleans and NULL as
/// themselves, any other value as a type error.
pub open spec fn as_bool(r: Result<Val, EvalError>) -> Result<Val, EvalError> {
    match r {
        Ok(Val::Bool(b)) => Ok(Val::Bool(b)),
        Ok(Val::Null) => Ok(Val::Null),
        Ok(_) => Err(EvalError::TypeMismatch),
        Err(e) => Err(e),
    }
}

/// The row's key column holds an Int inside `[lo, hi]`.
pub open spec fn key_in(row: Seq<Val>, k: nat, lo: i64, hi: i64) -> bool {
    k < row.len() && row[k as int] is Int && lo <= row[k as int]->Int_0 && row[k as int]->Int_0
        <= hi
}

/// On every row whose key is in `[lo, hi]`, the residual decides exactly as
/// `pred` does: `None` means `pred` is TRUE there; `Some(r)` means `r` and
/// `pred` have the same boolean reading (same truth value, same error).
pub open spec fn residual_exact(pred: Expr, rest: Option<Expr>, k: nat, lo: i64, hi: i64) -> bool {
    forall|row: Seq<Val>| #[trigger]
        key_in(row, k, lo, hi) ==> match rest {
            None => eval(pred, row) == Ok::<Val, EvalError>(Val::Bool(true)),
            Some(r) => as_bool(eval(r, row)) == as_bool(eval(pred, row)),
        }
}

/// `Col(k) <op> Lit(Int(v))` (or mirrored) with an exact operator: its key
/// range, on which it is TRUE everywhere.
fn cmp_exact(e: &Expr, k: usize) -> (r: Option<(i64, i64)>)
    ensures
        r matches Some((lo, hi)) ==> key_range_sound(*e, k as nat, lo, hi) && forall|row: Seq<Val>|
            #[trigger] key_in(row, k as nat, lo, hi) ==> eval(*e, row) == Ok::<Val, EvalError>(
                Val::Bool(true),
            ),
{
    let Expr::Binary(op, a, b) = e else { return None };
    if !is_exact_op(*op) {
        return None;
    }
    match (&**a, &**b) {
        (Expr::Col(c), Expr::Lit(Value::Int(v))) => {
            if *c != k {
                return None;
            }
            let r = cmp_range(*op, *v);
            assert forall|row: Seq<Val>|
                k < row.len() && row[k as int] is Int && #[trigger] eval(*e, row) == Ok(
                    Val::Bool(true),
                ) implies r.0 <= row[k as int]->Int_0 <= r.1 by {
                lemma_eval_col_lit(*e, k, *v, row);
            }
            assert forall|row: Seq<Val>| #[trigger] key_in(row, k as nat, r.0, r.1) implies eval(
                *e,
                row,
            ) == Ok::<Val, EvalError>(Val::Bool(true)) by {
                let x = row[k as int]->Int_0;
                assert(eval(**a, row) == Ok::<Val, EvalError>(row[k as int]));
                assert(eval(**b, row) == Ok::<Val, EvalError>(Val::Int(*v)));
                assert(cmp_true(*op, x as int, *v as int));
            }
            Some(r)
        },
        (Expr::Lit(Value::Int(v)), Expr::Col(c)) => {
            if *c != k {
                return None;
            }
            let fop = flip(*op);
            let r = cmp_range(fop, *v);
            assert forall|row: Seq<Val>|
                k < row.len() && row[k as int] is Int && #[trigger] eval(*e, row) == Ok(
                    Val::Bool(true),
                ) implies r.0 <= row[k as int]->Int_0 <= r.1 by {
                lemma_eval_lit_col(*e, k, *v, row);
                lemma_flip(*op, row[k as int]->Int_0 as int, *v as int);
            }
            assert forall|row: Seq<Val>| #[trigger] key_in(row, k as nat, r.0, r.1) implies eval(
                *e,
                row,
            ) == Ok::<Val, EvalError>(Val::Bool(true)) by {
                let x = row[k as int]->Int_0;
                assert(eval(**a, row) == Ok::<Val, EvalError>(Val::Int(*v)));
                assert(eval(**b, row) == Ok::<Val, EvalError>(row[k as int]));
                assert(cmp_true(fop, x as int, *v as int));
                lemma_flip(*op, x as int, *v as int);
            }
            Some(r)
        },
        _ => None,
    }
}

fn split(e: Expr, k: usize) -> (r: (i64, i64, Option<Expr>))
    ensures
        key_range_sound(e, k as nat, r.0, r.1),
        residual_exact(e, r.2, k as nat, r.0, r.1),
    decreases e,
{
    let ghost ge = e;
    if let Expr::Binary(BinOp::And, a, b) = e {
        let ghost ga = *a;
        let ghost gb = *b;
        let (l1, h1, r1) = split(*a, k);
        let (l2, h2, r2) = split(*b, k);
        let lo = if l1 >= l2 {
            l1
        } else {
            l2
        };
        let hi = if h1 <= h2 {
            h1
        } else {
            h2
        };
        assert forall|row: Seq<Val>|
            k < row.len() && row[k as int] is Int && #[trigger] eval(ge, row) == Ok(
                Val::Bool(true),
            ) implies lo <= row[k as int]->Int_0 <= hi by {
            assert(eval(ga, row) == Ok::<Val, EvalError>(Val::Bool(true)));
            assert(eval(gb, row) == Ok::<Val, EvalError>(Val::Bool(true)));
        }
        // Keep the surviving conjuncts in their original order.
        let rest = match (r1, r2) {
            (None, None) => None,
            (Some(x), None) => Some(x),
            (None, Some(y)) => Some(y),
            (Some(x), Some(y)) => Some(Expr::Binary(BinOp::And, Box::new(x), Box::new(y))),
        };
        assert forall|row: Seq<Val>| #[trigger] key_in(row, k as nat, lo, hi) implies match rest {
            None => eval(ge, row) == Ok::<Val, EvalError>(Val::Bool(true)),
            Some(r) => as_bool(eval(r, row)) == as_bool(eval(ge, row)),
        } by {
            assert(key_in(row, k as nat, l1, h1));
            assert(key_in(row, k as nat, l2, h2));
        }
        (lo, hi, rest)
    } else {
        match cmp_exact(&e, k) {
            Some((lo, hi)) => (lo, hi, None),
            None => {
                let (lo, hi) = range(&e, k);
                (lo, hi, Some(e))
            },
        }
    }
}

/// Like `extract_key_range`, and also returns the residual predicate: the
/// conjuncts that the key range does not already decide, in their original
/// order (`None`: the range decides everything).
pub fn split_key_range(pred: Expr, key_col: usize) -> (r: (i64, i64, Option<Expr>))
    ensures
        key_range_sound(pred, key_col as nat, r.0, r.1),
        residual_exact(pred, r.2, key_col as nat, r.0, r.1),
{
    split(pred, key_col)
}

/// On an in-range row the residual and the predicate filter alike.
proof fn lemma_residual_holds(
    pred: Expr,
    rest: Option<Expr>,
    k: nat,
    lo: i64,
    hi: i64,
    row: Seq<Val>,
)
    requires
        residual_exact(pred, rest, k, lo, hi),
        key_in(row, k, lo, hi),
    ensures
        pred_holds(rest, row) == pred_holds(Some(pred), row),
{
}

/// With every row's key column holding its key, a sound key range and an
/// exact residual restrict the scan.
pub proof fn lemma_key_restricts(rows: Seq<Entry>, pred: Expr, rest: Option<Expr>, k: nat, lo: i64, hi: i64)
    requires
        pk_consistent(rows, k),
        key_range_sound(pred, k, lo, hi),
        residual_exact(pred, rest, k, lo, hi),
    ensures
        restricts(rows, Some(pred), rest, lo, hi),
{
    assert forall|i: int| 0 <= i < rows.len() implies if in_range(#[trigger] rows[i], lo, hi) {
        pred_holds(rest, rows[i].1) == pred_holds(Some(pred), rows[i].1)
    } else {
        pred_holds(Some(pred), rows[i].1) != Ok::<bool, EvalError>(true)
    } by {
        let row = rows[i].1;
        assert(k < row.len() && row[k as int] == Val::Int(rows[i].0));
        if in_range(rows[i], lo, hi) {
            assert(key_in(row, k, lo, hi));
            lemma_residual_holds(pred, rest, k, lo, hi, row);
        } else {
            assert(eval(pred, row) != Ok::<Val, EvalError>(Val::Bool(true)));
        }
    }
}

/// Scanning only the key range and filtering with the residual gives the
/// result of filtering the full scan with `pred`, whenever the latter
/// succeeds. On the rows that remain, the residual reports the same errors
/// as `pred`, so this adds no caveat beyond `lemma_range_restrict`'s.
pub proof fn lemma_split_restrict(
    rows: Seq<Entry>,
    pred: Expr,
    rest: Option<Expr>,
    proj: Seq<Expr>,
    limit: Option<nat>,
    k: nat,
    lo: i64,
    hi: i64,
)
    requires
        pk_consistent(rows, k),
        key_range_sound(pred, k, lo, hi),
        residual_exact(pred, rest, k, lo, hi),
        select_spec(rows, Some(pred), proj, limit) is Ok,
    ensures
        select_spec(entries_in_range(rows, lo, hi), rest, proj, limit) == select_spec(
            rows,
            Some(pred),
            proj,
            limit,
        ),
{
    lemma_key_restricts(rows, pred, rest, k, lo, hi);
    lemma_restricts_select(rows, Some(pred), rest, lo, hi, proj, limit);
}

// ===================================================================
// The restricted scan of a keyed table
// ===================================================================

proof fn lemma_in_range_push(rows: Seq<Entry>, lo: i64, hi: i64)
    requires
        rows.len() > 0,
    ensures
        entries_in_range(rows, lo, hi) == (if in_range(rows.last(), lo, hi) {
            entries_in_range(rows.drop_last(), lo, hi).push(rows.last())
        } else {
            entries_in_range(rows.drop_last(), lo, hi)
        }),
{
    reveal(Seq::filter);
}

/// The group query `q` with its WHERE replaced by `p`.
pub open spec fn with_pred(q: GroupQ, p: Option<Expr>) -> GroupQ {
    GroupQ { pred: p, args: q.args, nkeys: q.nkeys, cs: q.cs }
}

proof fn lemma_restricts_tbl(rows: Seq<Entry>, q: GroupQ, rest: Option<Expr>, lo: i64, hi: i64, t: TblAbs)
    requires
        restricts(rows, q.pred, rest, lo, hi),
        tbl_rows_from(q, t, ents_rows(rows)) is Ok,
    ensures
        tbl_rows_from(with_pred(q, rest), t, ents_rows(entries_in_range(rows, lo, hi))) == tbl_rows_from(
            q,
            t,
            ents_rows(rows),
        ),
    decreases rows.len(),
{
    let q2 = with_pred(q, rest);
    let sub = entries_in_range(rows, lo, hi);
    if rows.len() == 0 {
        lemma_in_range_empty(rows, lo, hi);
        assert(ents_rows(sub) =~= Seq::<Seq<Val>>::empty());
        assert(ents_rows(rows) =~= Seq::<Seq<Val>>::empty());
    } else {
        let a = rows.drop_last();
        let x = rows.last();
        let sub_a = entries_in_range(a, lo, hi);
        lemma_in_range_push(rows, lo, hi);
        assert(restricts(a, q.pred, rest, lo, hi)) by {
            assert forall|i: int| 0 <= i < a.len() implies if in_range(#[trigger] a[i], lo, hi) {
                pred_holds(rest, a[i].1) == pred_holds(q.pred, a[i].1)
            } else {
                pred_holds(q.pred, a[i].1) != Ok::<bool, EvalError>(true)
            } by {
                assert(a[i] == rows[i]);
            }
        }
        assert(ents_rows(rows).drop_last() =~= ents_rows(a));
        assert(ents_rows(rows).last() == x.1);
        lemma_restricts_tbl(a, q, rest, lo, hi, t);
        assert(rows[rows.len() - 1] == x);
        let u = tbl_rows_from(q, t, ents_rows(a))->Ok_0;
        if in_range(x, lo, hi) {
            assert(sub == sub_a.push(x));
            assert(ents_rows(sub).drop_last() =~= ents_rows(sub_a));
            assert(ents_rows(sub).last() == x.1);
            assert(pred_holds(rest, x.1) == pred_holds(q.pred, x.1));
            assert(tbl_row(q2, u, x.1) == tbl_row(q, u, x.1));
        } else {
            assert(sub == sub_a);
            assert(pred_holds(q.pred, x.1) != Ok::<bool, EvalError>(true));
            assert(pred_holds(q.pred, x.1) == Ok::<bool, EvalError>(false));
        }
    }
}

/// The aggregation of a restricted scan with the residual as its WHERE is
/// the successful aggregation of all of `rows` with `q`'s WHERE.
pub proof fn lemma_restricts_group(rows: Seq<Entry>, q: GroupQ, rest: Option<Expr>, lo: i64, hi: i64)
    requires
        restricts(rows, q.pred, rest, lo, hi),
        group_agg_spec(q, ents_rows(rows)) is Ok,
    ensures
        group_agg_spec(with_pred(q, rest), ents_rows(entries_in_range(rows, lo, hi))) == group_agg_spec(
            q,
            ents_rows(rows),
        ),
{
    assert(tbl_init(with_pred(q, rest)) == tbl_init(q));
    lemma_restricts_tbl(rows, q, rest, lo, hi, tbl_init(q));
}

/// What `scan_where` returns: the slices, the residual predicate, and the
/// key range `[lo, hi]` that was read.
pub type KeyScan<A> = (Vec<LeafSlice, A>, Option<Expr>, i64, i64);

/// The rows of `t` that `pred` may keep, as morsels, and the residual
/// predicate `rest` still to apply to them. The range `[lo, hi]` is the key
/// range of `pred` on the table's primary key (`split_key_range`), or the
/// full range without a key or a predicate; the scan reads only it.
///
/// The table's type invariant (`Keyed::inv`, through `Keyed::pk`) gives
/// `pk_consistent`, so the slices with `rest` filter, select and aggregate
/// exactly as all of `t` with `pred` does, whenever the latter succeeds.
pub fn scan_where<S: Storage, A: Allocator>(t: &Keyed<S>, pred: Option<Expr>, alloc: A) -> (r: Result<
    KeyScan<A>,
    StorageError,
>)
    ensures
        r matches Ok((s, rest, lo, hi)) ==> {
            &&& forall|i: int| 0 <= i < s@.len() ==> (#[trigger] s@[i]).wf()
            &&& forall|i: int| 0 <= i < s@.len() ==> (#[trigger] s@[i]).leaf.schema() == t.schema()
            &&& slices_entries(s@) == entries_in_range(t.entries(), lo, hi)
            &&& restricts(t.entries(), pred, rest, lo, hi)
            &&& forall|proj: Seq<Expr>, limit: Option<nat>|
                #![trigger select_spec(t.entries(), pred, proj, limit)]
                select_spec(t.entries(), pred, proj, limit) is Ok ==> select_spec(
                    slices_entries(s@),
                    rest,
                    proj,
                    limit,
                ) == select_spec(t.entries(), pred, proj, limit)
            &&& forall|q: GroupQ|
                #![trigger group_agg_spec(q, ents_rows(t.entries()))]
                q.pred == pred && group_agg_spec(q, ents_rows(t.entries())) is Ok ==> group_agg_spec(
                    with_pred(q, rest),
                    leaf_rows(s@),
                ) == group_agg_spec(q, ents_rows(t.entries()))
        },
{
    let ghost gpred = pred;
    let pk = t.pk();
    let (lo, hi, rest) = match pred {
        Some(p) => match pk {
            Some(k) => {
                let ghost gp = p;
                let r = split_key_range(p, k);
                proof {
                    lemma_key_restricts(t.entries(), gp, r.2, k as nat, r.0, r.1);
                }
                r
            },
            None => (i64::MIN, i64::MAX, Some(p)),
        },
        None => (i64::MIN, i64::MAX, None),
    };
    proof {
        if lo == i64::MIN && hi == i64::MAX && rest == gpred {
            assert forall|i: int| 0 <= i < t.entries().len() implies if in_range(
                #[trigger] t.entries()[i],
                lo,
                hi,
            ) {
                pred_holds(rest, t.entries()[i].1) == pred_holds(gpred, t.entries()[i].1)
            } else {
                pred_holds(gpred, t.entries()[i].1) != Ok::<bool, EvalError>(true)
            } by {}
        }
        assert(restricts(t.entries(), gpred, rest, lo, hi));
    }
    let s = t.scan(lo, hi, alloc)?;
    proof {
        assert forall|proj: Seq<Expr>, limit: Option<nat>|
            #![trigger select_spec(t.entries(), gpred, proj, limit)]
            select_spec(t.entries(), gpred, proj, limit) is Ok implies select_spec(
                slices_entries(s@),
                rest,
                proj,
                limit,
            ) == select_spec(t.entries(), gpred, proj, limit) by {
            lemma_restricts_select(t.entries(), gpred, rest, lo, hi, proj, limit);
        }
        assert forall|q: GroupQ|
            #![trigger group_agg_spec(q, ents_rows(t.entries()))]
            q.pred == gpred && group_agg_spec(q, ents_rows(t.entries())) is Ok implies group_agg_spec(
                with_pred(q, rest),
                leaf_rows(s@),
            ) == group_agg_spec(q, ents_rows(t.entries())) by {
            lemma_restricts_group(t.entries(), q, rest, lo, hi);
        }
    }
    Ok((s, rest, lo, hi))
}

} // verus!
