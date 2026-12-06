use crate::expr::*;
#[allow(unused_imports)] // used by ghost code only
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

/// The keys `x` with `x <op> v`, as an inclusive range (empty: lo > hi).
fn cmp_range(op: BinOp, v: i64) -> (r: (i64, i64))
    ensures
        forall|x: i64| cmp_true(op, x as int, v as int) ==> r.0 <= x <= r.1,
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

} // verus!
