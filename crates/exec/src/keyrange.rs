use crate::expr::*;
// Used only by ghost code, which rustc builds erase.
#[cfg(verus_keep_ghost)]
use crate::select::*;
use clank_spec::*;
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

/// The key column of every row holds the row's key.
pub open spec fn pk_consistent(rows: Seq<Entry>, key_col: nat) -> bool {
    forall|i: int|
        0 <= i < rows.len() ==> key_col < (#[trigger] rows[i]).1.len() && rows[i].1[key_col as int]
            == Val::Int(rows[i].0)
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

/// Restricting the scan to a sound key range does not change a successful
/// result.
///
/// Why this holds without sortedness and despite LIMIT: the restricted rows
/// are a subsequence of `rows`. Every out-of-range row that the full scan
/// reaches evaluates the predicate to `Ok(false)` (not TRUE by soundness, and
/// not an error because the full select is Ok), so it contributes nothing and
/// does not consume the limit. Hence both scans produce the same rows in the
/// same order and exhaust the limit at the same in-range row; whatever comes
/// after that (in either sequence) is never evaluated by either scan.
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
        assert(pk_consistent(tl, key_col)) by {
            assert forall|i: int| 0 <= i < tl.len() implies key_col < (#[trigger] tl[i]).1.len()
                && tl[i].1[key_col as int] == Val::Int(tl[i].0) by {
                assert(tl[i] == rows[i + 1]);
            }
        }
        assert(key_col < x.1.len() && x.1[key_col as int] == Val::Int(x.0));
        if in_range(x, lo, hi) {
            assert(sub =~= seq![x] + sub_tl);
            assert(sub[0] == x);
            assert(sub.drop_first() =~= sub_tl);
            match pred_holds(Some(pred), x.1) {
                Ok(false) => {
                    lemma_range_restrict(tl, pred, proj, limit, key_col, lo, hi);
                },
                Ok(true) => {
                    let lim2 = match limit {
                        Some(n) => Some((n - 1) as nat),
                        None => None,
                    };
                    lemma_range_restrict(tl, pred, proj, lim2, key_col, lo, hi);
                },
                Err(_) => {},
            }
        } else {
            assert(sub =~= sub_tl);
            // Out of range: the predicate is not TRUE here (soundness), and
            // not an error (the full select is Ok), so the row is skipped.
            assert(eval(pred, x.1) != Ok::<Val, EvalError>(Val::Bool(true)));
            assert(pred_holds(Some(pred), x.1) == Ok::<bool, EvalError>(false));
            lemma_range_restrict(tl, pred, proj, limit, key_col, lo, hi);
        }
    }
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

/// `select_spec` sees the predicate only through `pred_holds`.
pub proof fn lemma_select_pred_ext(
    rows: Seq<Entry>,
    p1: Option<Expr>,
    p2: Option<Expr>,
    proj: Seq<Expr>,
    limit: Option<nat>,
)
    requires
        forall|i: int|
            0 <= i < rows.len() ==> pred_holds(p1, (#[trigger] rows[i]).1) == pred_holds(
                p2,
                rows[i].1,
            ),
    ensures
        select_spec(rows, p1, proj, limit) == select_spec(rows, p2, proj, limit),
    decreases rows.len(),
{
    if rows.len() == 0 || limit == Some(0nat) {
    } else {
        let tl = rows.drop_first();
        assert forall|i: int| 0 <= i < tl.len() implies pred_holds(p1, (#[trigger] tl[i]).1)
            == pred_holds(p2, tl[i].1) by {
            assert(tl[i] == rows[i + 1]);
        }
        assert(pred_holds(p1, rows[0].1) == pred_holds(p2, rows[0].1));
        let lim2 = match limit {
            Some(n) => Some((n - 1) as nat),
            None => None,
        };
        lemma_select_pred_ext(tl, p1, p2, proj, limit);
        lemma_select_pred_ext(tl, p1, p2, proj, lim2);
    }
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

/// Every row of a restricted, key-consistent scan has its key in range.
proof fn lemma_restricted_keys(rows: Seq<Entry>, k: nat, lo: i64, hi: i64)
    requires
        pk_consistent(rows, k),
    ensures
        forall|i: int|
            0 <= i < entries_in_range(rows, lo, hi).len() ==> #[trigger] key_in(
                entries_in_range(rows, lo, hi)[i].1,
                k,
                lo,
                hi,
            ),
    decreases rows.len(),
{
    if rows.len() == 0 {
        lemma_in_range_empty(rows, lo, hi);
    } else {
        let tl = rows.drop_first();
        lemma_in_range_cons(rows, lo, hi);
        assert(pk_consistent(tl, k)) by {
            assert forall|i: int| 0 <= i < tl.len() implies k < (#[trigger] tl[i]).1.len()
                && tl[i].1[k as int] == Val::Int(tl[i].0) by {
                assert(tl[i] == rows[i + 1]);
            }
        }
        lemma_restricted_keys(tl, k, lo, hi);
        let sub = entries_in_range(rows, lo, hi);
        let sub_tl = entries_in_range(tl, lo, hi);
        assert(k < rows[0].1.len() && rows[0].1[k as int] == Val::Int(rows[0].0));
        if in_range(rows[0], lo, hi) {
            assert forall|i: int| 0 <= i < sub.len() implies #[trigger] key_in(sub[i].1, k, lo, hi) by {
                if i > 0 {
                    assert(sub[i] == sub_tl[i - 1]);
                }
            }
        } else {
            assert(sub =~= sub_tl);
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
    lemma_range_restrict(rows, pred, proj, limit, k, lo, hi);
    let sub = entries_in_range(rows, lo, hi);
    lemma_restricted_keys(rows, k, lo, hi);
    assert forall|i: int| 0 <= i < sub.len() implies pred_holds(rest, (#[trigger] sub[i]).1)
        == pred_holds(Some(pred), sub[i].1) by {
        assert(key_in(sub[i].1, k, lo, hi));
        lemma_residual_holds(pred, rest, k, lo, hi, sub[i].1);
    }
    lemma_select_pred_ext(sub, rest, Some(pred), proj, limit);
}

} // verus!
