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

proof fn lemma_in_range_cons(rows: Seq<Entry>, lo: Seq<u8>, hi: Option<Seq<u8>>)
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

proof fn lemma_in_range_empty(rows: Seq<Entry>, lo: Seq<u8>, hi: Option<Seq<u8>>)
    requires
        rows.len() == 0,
    ensures
        entries_in_range(rows, lo, hi) == Seq::<Entry>::empty(),
{
    reveal(Seq::filter);
    assert(entries_in_range(rows, lo, hi) =~= Seq::<Entry>::empty());
}

/// The key range `[lo, hi)` and the residual `rest` restrict a scan of
/// `rows` filtered by `pred`: a row outside the range is never TRUE under
/// `pred`, and on a row inside it `rest` filters as `pred` does (same truth
/// value, same error).
pub open spec fn restricts(
    rows: Seq<Entry>,
    pred: Option<Expr>,
    rest: Option<Expr>,
    lo: Seq<u8>,
    hi: Option<Seq<u8>>,
) -> bool {
    forall|i: int|
        0 <= i < rows.len() ==> if in_range(#[trigger] rows[i], lo, hi) {
            pred_holds(rest, rows[i].1) == pred_holds(pred, rows[i].1)
        } else {
            pred_holds(pred, rows[i].1) != Ok::<bool, EvalError>(true)
        }
}

/// Scanning only `[lo, hi)` and filtering with `rest` gives the successful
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
    lo: Seq<u8>,
    hi: Option<Seq<u8>>,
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

// ===================================================================
// Exact key ranges: dropping the conjuncts the range already decides
// ===================================================================

/// The row's key column holds an Int inside `[lo, hi]`.
pub open spec fn col_in(row: Seq<Val>, k: nat, lo: i64, hi: i64) -> bool {
    k < row.len() && row[k as int] is Int && lo <= row[k as int]->Int_0 && row[k as int]->Int_0
        <= hi
}

/// On every row whose key is in `[lo, hi]`, the residual decides exactly as
/// `pred` does: `None` means `pred` holds there; `Some(r)` means `r` and
/// `pred` filter alike (`ptest`: same decision, same error).
pub open spec fn residual_exact(pred: Expr, rest: Option<Expr>, k: nat, lo: i64, hi: i64) -> bool {
    forall|row: Seq<Val>| #[trigger]
        col_in(row, k, lo, hi) ==> match rest {
            None => ptest(pred, row, true) == Ok::<bool, EvalError>(true),
            Some(r) => ptest(r, row, true) == ptest(pred, row, true),
        }
}

/// `Col(k) <op> Lit(Int(v))` (or mirrored) with an exact operator: its key
/// range, on which it is TRUE everywhere.
fn cmp_exact(e: &Expr, k: usize) -> (r: Option<(i64, i64)>)
    ensures
        r matches Some((lo, hi)) ==> key_range_sound(*e, k as nat, lo, hi) && forall|row: Seq<Val>|
            #[trigger] col_in(row, k as nat, lo, hi) ==> eval(*e, row) == Ok::<Val, EvalError>(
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
            assert forall|row: Seq<Val>| #[trigger] col_in(row, k as nat, r.0, r.1) implies eval(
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
            assert forall|row: Seq<Val>| #[trigger] col_in(row, k as nat, r.0, r.1) implies eval(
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
        assert forall|row: Seq<Val>| #[trigger] col_in(row, k as nat, lo, hi) implies match rest {
            None => ptest(ge, row, true) == Ok::<bool, EvalError>(true),
            Some(r) => ptest(r, row, true) == ptest(ge, row, true),
        } by {
            assert(col_in(row, k as nat, l1, h1));
            assert(col_in(row, k as nat, l2, h2));
        }
        (lo, hi, rest)
    } else {
        match cmp_exact(&e, k) {
            Some((lo, hi)) => {
                assert forall|row: Seq<Val>| #[trigger] col_in(row, k as nat, lo, hi) implies ptest(
                    ge,
                    row,
                    true,
                ) == Ok::<bool, EvalError>(true) by {
                    lemma_ptest_eval(ge, row, true);
                }
                (lo, hi, None)
            },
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
        col_in(row, k, lo, hi),
    ensures
        pred_holds(rest, row) == pred_holds(Some(pred), row),
{
}

/// The entry of a tree keyed by one INTEGER NOT NULL ASC column: its key is
/// the encoding of the Int in that column.
proof fn lemma_word_entry(d: KeyDefV, e: Entry)
    requires
        word_key(d),
        row_key(d, e.1) == Some(e.0),
    ensures
        d.idx.len() == 1,
        d.idx[0] < e.1.len(),
        e.1[d.idx[0] as int] is Int,
        e.0 == enc_int(e.1[d.idx[0] as int]->Int_0),
{
    let pr = project(e.1, d.idx);
    assert(pr.len() == 1);
    assert(pr[0] == e.1[d.idx[0] as int]);
    assert(key_val_fits(d.cols[0], pr[0]));
    let x = pr[0]->Int_0;
    assert(pr.drop_first() =~= Seq::<Val>::empty());
    assert(enc_key(d.cols.drop_first(), pr.drop_first()) =~= Seq::<u8>::empty());
    assert(enc_val(d.cols[0], pr[0]) == enc_int(x));
    assert(enc_key(d.cols, pr) =~= enc_int(x));
}

/// `hi` is the exclusive bound just after the word key of `h`, as
/// `Key::next_word` returns it.
pub open spec fn word_after(h: i64, hi: Option<Seq<u8>>) -> bool {
    match hi {
        Some(k) => forall|w: u64|
            #![trigger be_bytes(8, w as nat)]
            bytes_lt(be_bytes(8, w as nat), k) <==> !bytes_lt(enc_int(h), be_bytes(8, w as nat)),
        None => forall|w: u64|
            #![trigger be_bytes(8, w as nat)]
            !bytes_lt(enc_int(h), be_bytes(8, w as nat)),
    }
}

/// The byte range `[enc_int(l), word_after(h))` holds exactly the word keys
/// of `l..=h`.
proof fn lemma_word_range(l: i64, h: i64, hi: Option<Seq<u8>>, x: i64)
    requires
        word_after(h, hi),
    ensures
        clank_spec::key_in(enc_int(x), enc_int(l), hi) == (l <= x && x <= h),
{
    let w: u64 = (x as int + 0x8000_0000_0000_0000int) as u64;
    assert(be_bytes(8, w as nat) == enc_int(x));
    if x != l {
        lemma_int_order(x, l);
    } else {
        lemma_bytes_lt_irrefl(enc_int(x));
    }
    if x != h {
        lemma_int_order(h, x);
    } else {
        lemma_bytes_lt_irrefl(enc_int(x));
    }
}

/// In a tree keyed by one INTEGER column, a sound integer range `l..=h` of
/// that column and an exact residual restrict the scan to the byte range
/// `[enc_int(l), hi)`: `hi` is just after `h`, or `enc_int(l)` itself (the
/// empty range) when `l > h`.
pub proof fn lemma_word_restricts(
    rows: Seq<Entry>,
    d: KeyDefV,
    pred: Expr,
    rest: Option<Expr>,
    l: i64,
    h: i64,
    hi: Option<Seq<u8>>,
)
    requires
        pk_consistent(rows, d),
        word_key(d),
        d.idx.len() == 1,
        key_range_sound(pred, d.idx[0], l, h),
        residual_exact(pred, rest, d.idx[0], l, h),
        l <= h ==> word_after(h, hi),
        l > h ==> hi == Some(enc_int(l)),
    ensures
        restricts(rows, Some(pred), rest, enc_int(l), hi),
{
    let k = d.idx[0];
    assert forall|i: int| 0 <= i < rows.len() implies if in_range(#[trigger] rows[i], enc_int(l), hi) {
        pred_holds(rest, rows[i].1) == pred_holds(Some(pred), rows[i].1)
    } else {
        pred_holds(Some(pred), rows[i].1) != Ok::<bool, EvalError>(true)
    } by {
        let row = rows[i].1;
        lemma_word_entry(d, rows[i]);
        let x = row[k as int]->Int_0;
        if l <= h {
            lemma_word_range(l, h, hi, x);
            if in_range(rows[i], enc_int(l), hi) {
                assert(col_in(row, k, l, h));
                lemma_residual_holds(pred, rest, k, l, h, row);
            } else if ptest(pred, row, true) == Ok::<bool, EvalError>(true) {
                lemma_ptest_true(pred, row, true);
            }
        } else {
            assert(!in_range(rows[i], enc_int(l), hi));
            if ptest(pred, row, true) == Ok::<bool, EvalError>(true) {
                lemma_ptest_true(pred, row, true);
            }
        }
    }
}

// ===================================================================
// Key prefixes fixed by equality conjuncts
// ===================================================================

proof fn lemma_bytes_cmp_eq(x: Seq<u8>, y: Seq<u8>)
    ensures
        (bytes_cmp(x, y) == 0) == (x == y),
    decreases x.len(),
{
    if x.len() > 0 && y.len() > 0 {
        lemma_bytes_cmp_eq(x.drop_first(), y.drop_first());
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

/// `a = b` is TRUE only on equal values.
proof fn lemma_eq_true(a: Val, b: Val)
    requires
        eval_binary(BinOp::Eq, a, b) == Ok::<Val, EvalError>(Val::Bool(true)),
    ensures
        a == b,
{
    match (a, b) {
        (Val::Text(x), Val::Text(y)) => {
            lemma_bytes_cmp_eq(x, y);
        },
        _ => {},
    }
}

/// On every row where `p` holds (`ptest`, WHERE's reading), the key column
/// `idx[i]` holds `vals[i]`.
pub open spec fn fixes(p: Expr, idx: Seq<nat>, vals: Seq<Val>) -> bool {
    forall|row: Seq<Val>, i: int|
        #![trigger ptest(p, row, true), vals[i]]
        0 <= i < vals.len() && ptest(p, row, true) == Ok::<bool, EvalError>(true) ==> idx[i]
            < row.len() && row[idx[i] as int] == vals[i]
}

/// The value that a conjunct `Col(c) = v` or `v = Col(c)` (`v` a literal)
/// of the top-level AND of `e` fixes column `c` to: where `e` holds, a
/// conjunct of its top-level AND holds, and `Col(c) = v` holds only where
/// it evaluates to TRUE.
fn eq_lit(e: &Expr, c: usize) -> (r: Option<Value>)
    ensures
        r matches Some(v) ==> forall|row: Seq<Val>|
            #[trigger] ptest(*e, row, true) == Ok::<bool, EvalError>(true) ==> c < row.len()
                && row[c as int] == v@,
    decreases e,
{
    match e {
        Expr::Binary(BinOp::And, a, b) => match eq_lit(a, c) {
            Some(v) => {
                assert forall|row: Seq<Val>|
                    #[trigger] ptest(*e, row, true) == Ok::<bool, EvalError>(
                        true,
                    ) implies c < row.len() && row[c as int] == v@ by {
                    assert(ptest(**a, row, true) == Ok::<bool, EvalError>(true));
                }
                Some(v)
            },
            None => match eq_lit(b, c) {
                Some(v) => {
                    assert forall|row: Seq<Val>|
                        #[trigger] ptest(*e, row, true) == Ok::<bool, EvalError>(
                            true,
                        ) implies c < row.len() && row[c as int] == v@ by {
                        assert(ptest(**b, row, true) == Ok::<bool, EvalError>(true));
                    }
                    Some(v)
                },
                None => None,
            },
        },
        Expr::Binary(BinOp::Eq, a, b) => match (&**a, &**b) {
            (Expr::Col(x), Expr::Lit(v)) => {
                if *x != c {
                    return None;
                }
                assert forall|row: Seq<Val>|
                    #[trigger] ptest(*e, row, true) == Ok::<bool, EvalError>(
                        true,
                    ) implies c < row.len() && row[c as int] == v@ by {
                    assert(eval(*e, row) == Ok::<Val, EvalError>(Val::Bool(true)));
                    assert(c < row.len());
                    assert(eval(**a, row) == Ok::<Val, EvalError>(row[c as int]));
                    assert(eval(**b, row) == Ok::<Val, EvalError>(v@));
                    lemma_eq_true(row[c as int], v@);
                }
                Some(v.clone_value())
            },
            (Expr::Lit(v), Expr::Col(x)) => {
                if *x != c {
                    return None;
                }
                assert forall|row: Seq<Val>|
                    #[trigger] ptest(*e, row, true) == Ok::<bool, EvalError>(
                        true,
                    ) implies c < row.len() && row[c as int] == v@ by {
                    assert(eval(*e, row) == Ok::<Val, EvalError>(Val::Bool(true)));
                    assert(eval(**a, row) == Ok::<Val, EvalError>(v@));
                    assert(c < row.len());
                    assert(eval(**b, row) == Ok::<Val, EvalError>(row[c as int]));
                    lemma_eq_true(v@, row[c as int]);
                }
                Some(v.clone_value())
            },
            _ => None,
        },
        _ => None,
    }
}

/// One more column that `p` fixes extends the values it fixes.
proof fn lemma_fixes_push(p: Expr, idx: Seq<nat>, vals: Seq<Val>, v: Val)
    requires
        fixes(p, idx, vals),
        vals.len() < idx.len(),
        forall|row: Seq<Val>|
            #[trigger] ptest(p, row, true) == Ok::<bool, EvalError>(true) ==> idx[vals.len() as int]
                < row.len() && row[idx[vals.len() as int] as int] == v,
    ensures
        fixes(p, idx, vals.push(v)),
{
    let w = vals.push(v);
    // Triggered on `idx[i]` too: the goal `idx[i] < row.len()` does not
    // mention `w[i]`.
    assert forall|row: Seq<Val>, i: int|
        #![trigger ptest(p, row, true), w[i]]
        #![trigger ptest(p, row, true), idx[i]]
        0 <= i < w.len() && ptest(p, row, true) == Ok::<bool, EvalError>(true) implies idx[i]
            < row.len() && row[idx[i] as int] == w[i] by {
        if i < vals.len() {
            assert(w[i] == vals[i]);
        }
    }
}

/// The values that the equality conjuncts of `p` fix the leading key
/// columns `idx` to, as far as each is fixed.
fn eq_prefix(p: &Expr, idx: &Vec<usize>) -> (r: Vec<Value>)
    ensures
        r@.len() <= idx@.len(),
        fixes(*p, idx@.map_values(|i: usize| i as nat), r@.map_values(|v: Value| v@)),
{
    let ghost gidx = idx@.map_values(|i: usize| i as nat);
    let mut vals: Vec<Value> = Vec::new();
    let mut i: usize = 0;
    while i < idx.len()
        invariant
            i <= idx@.len(),
            vals@.len() == i,
            gidx == idx@.map_values(|i: usize| i as nat),
            fixes(*p, gidx, vals@.map_values(|v: Value| v@)),
        decreases idx@.len() - i,
    {
        match eq_lit(p, idx[i]) {
            Some(v) => {
                let ghost old_vals = vals@;
                let ghost gv = v@;
                vals.push(v);
                proof {
                    let ovv = old_vals.map_values(|v: Value| v@);
                    assert(gidx[i as int] == idx@[i as int] as nat);
                    lemma_fixes_push(*p, gidx, ovv, gv);
                    assert(vals@.map_values(|v: Value| v@) =~= ovv.push(gv));
                }
            },
            None => {
                return vals;
            },
        }
        i += 1;
    }
    vals
}

/// The key prefix of the values `vals` in the first columns of `d`:
/// `enc_key` of them, if they fit those columns.
fn prefix_key(d: &KeyDef, vals: &Vec<Value>) -> (r: Option<Key>)
    requires
        vals@.len() <= d.cols@.len(),
    ensures
        r matches Some(k) ==> k@ == enc_key(
            d@.cols.take(vals@.len() as int),
            vals@.map_values(|v: Value| v@),
        ),
{
    let n = vals.len();
    let mut cols: Vec<KeyCol> = Vec::with_capacity(n);
    let mut idx: Vec<usize> = Vec::with_capacity(n);
    let mut i: usize = 0;
    while i < n
        invariant
            n == vals@.len(),
            n <= d.cols@.len(),
            i <= n,
            cols@ =~= d.cols@.take(i as int),
            idx@.len() == i,
            forall|a: int| 0 <= a < i ==> idx@[a] == a,
        decreases n - i,
    {
        cols.push(d.cols[i]);
        idx.push(i);
        assert(d.cols@.take(i + 1) =~= d.cols@.take(i as int).push(d.cols@[i as int]));
        i += 1;
    }
    let pd = KeyDef { cols, idx };
    let s = vals.as_slice();
    let r = pd.key_of(s);
    proof {
        let vv = vals@.map_values(|v: Value| v@);
        assert(s@ == vals@);
        let pr = project(vv, pd@.idx);
        assert(pr =~= vv);
    }
    r
}

/// A predicate that fixes the leading key columns to `vals` holds only on
/// rows whose key starts with `p`, the key prefix of `vals`: the rows of
/// `[p, prefix_end(p))`. With the whole predicate as the residual, that
/// range restricts the scan.
pub proof fn lemma_prefix_restricts(rows: Seq<Entry>, d: KeyDefV, pred: Expr, vals: Seq<Val>, p: Seq<u8>)
    requires
        pk_consistent(rows, d),
        vals.len() <= d.cols.len(),
        fixes(pred, d.idx, vals),
        p == enc_key(d.cols.take(vals.len() as int), vals),
    ensures
        restricts(rows, Some(pred), Some(pred), p, prefix_end(p)),
{
    let n = vals.len() as int;
    assert forall|i: int| 0 <= i < rows.len() implies if in_range(#[trigger] rows[i], p, prefix_end(p)) {
        pred_holds(Some(pred), rows[i].1) == pred_holds(Some(pred), rows[i].1)
    } else {
        pred_holds(Some(pred), rows[i].1) != Ok::<bool, EvalError>(true)
    } by {
        let row = rows[i].1;
        let key = rows[i].0;
        if ptest(pred, row, true) == Ok::<bool, EvalError>(true) {
            assert(row_key(d, row) == Some(key));
            let pr = project(row, d.idx);
            assert(pr.len() == d.cols.len());
            assert(key == enc_key(d.cols, pr));
            lemma_enc_key_split(d.cols, pr, n);
            assert forall|a: int| 0 <= a < n implies #[trigger] pr.take(n)[a] == vals[a] by {
                assert(d.idx[a] < row.len() && row[d.idx[a] as int] == vals[a]);
            }
            assert(pr.take(n) =~= vals);
            let tail = enc_key(d.cols.skip(n), pr.skip(n));
            assert(key == p + tail);
            assert(key.take(p.len() as int) =~= p);
            lemma_prefix_range(p, key);
            assert(in_range(rows[i], p, prefix_end(p)));
        }
    }
}

// ===================================================================
// The restricted scan of a keyed table
// ===================================================================

proof fn lemma_in_range_push(rows: Seq<Entry>, lo: Seq<u8>, hi: Option<Seq<u8>>)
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

proof fn lemma_restricts_tbl(
    rows: Seq<Entry>,
    q: GroupQ,
    rest: Option<Expr>,
    lo: Seq<u8>,
    hi: Option<Seq<u8>>,
    t: TblAbs,
)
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
pub proof fn lemma_restricts_group(
    rows: Seq<Entry>,
    q: GroupQ,
    rest: Option<Expr>,
    lo: Seq<u8>,
    hi: Option<Seq<u8>>,
)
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
/// key range `[lo, hi)` that was read.
pub type KeyScan<A> = (Vec<LeafSlice, A>, Option<Expr>, Key, Option<Key>);

/// The whole key space, with `pred` itself as the residual.
proof fn lemma_full_restricts(rows: Seq<Entry>, pred: Option<Expr>)
    ensures
        restricts(rows, pred, pred, Seq::<u8>::empty(), None),
{
    assert forall|i: int| 0 <= i < rows.len() implies in_range(#[trigger] rows[i], Seq::<u8>::empty(), None) by {
        lemma_bytes_lt_empty(rows[i].0);
    }
}

/// The key range of `pred` in a tree keyed by `d`, and the residual: for
/// one INTEGER column, `split_key_range` on it, so the range decides the
/// conjuncts on the key; otherwise the prefix that the equality conjuncts
/// fix the leading key columns to, with all of `pred` as the residual.
#[inline]
fn key_bounds(d: &KeyDef, pred: Expr) -> (r: (Key, Option<Key>, Option<Expr>))
    ensures
        forall|rows: Seq<Entry>|
            #[trigger] pk_consistent(rows, d@) ==> restricts(rows, Some(pred), r.2, r.0@, opt_key_view(r.1)),
{
    let ghost gp = pred;
    if d.word() && d.idx.len() == 1 {
        let k = d.idx[0];
        proof {
            assert(d@.idx[0] == k as nat);
        }
        let (l, h, rest) = split_key_range(pred, k);
        let lo = Key::int(l);
        let hi = if l > h {
            Some(Key::int(l))
        } else {
            let hk = Key::int(h);
            let n = hk.next_word();
            proof {
                assert(word_after(h, opt_key_view(n)));
            }
            n
        };
        proof {
            assert forall|rows: Seq<Entry>| #[trigger] pk_consistent(rows, d@) implies restricts(
                rows,
                Some(gp),
                rest,
                lo@,
                opt_key_view(hi),
            ) by {
                lemma_word_restricts(rows, d@, gp, rest, l, h, opt_key_view(hi));
            }
        }
        return (lo, hi, rest);
    }
    let vals = eq_prefix(&pred, &d.idx);
    let n = vals.len();
    if n > 0 && n <= d.cols.len() {
        if let Some(p) = prefix_key(d, &vals) {
            let hi = p.prefix_end();
            proof {
                let vv = vals@.map_values(|v: Value| v@);
                assert(d@.idx == d.idx@.map_values(|i: usize| i as nat));
                assert forall|rows: Seq<Entry>| #[trigger] pk_consistent(rows, d@) implies restricts(
                    rows,
                    Some(gp),
                    Some(gp),
                    p@,
                    opt_key_view(hi),
                ) by {
                    lemma_prefix_restricts(rows, d@, gp, vv, p@);
                }
            }
            return (p, hi, Some(pred));
        }
    }
    proof {
        assert forall|rows: Seq<Entry>| #[trigger] pk_consistent(rows, d@) implies restricts(
            rows,
            Some(gp),
            Some(gp),
            Seq::<u8>::empty(),
            None,
        ) by {
            lemma_full_restricts(rows, Some(gp));
        }
    }
    (Key::empty(), None, Some(pred))
}

/// Derive the range once, before fetching any windows.
pub fn scan_bounds<S: Storage>(t: &Keyed<S>, pred: Option<Expr>) -> (r: (Key, Option<Key>, Option<Expr>))
    ensures
        restricts(t.entries(), pred, r.2, r.0@, opt_key_view(r.1)),
{
    let ghost gpred = pred;
    let (lo, hi, rest) = match pred {
        Some(p) => match t.key_def() {
            Some(d) => {
                let r = key_bounds(d, p);
                proof {
                    assert(pk_consistent(t.entries(), d@));
                }
                r
            },
            None => {
                proof {
                    lemma_full_restricts(t.entries(), gpred);
                }
                (Key::empty(), None, Some(p))
            },
        },
        None => {
            proof {
                lemma_full_restricts(t.entries(), gpred);
            }
            (Key::empty(), None, None)
        },
    };
    (lo, hi, rest)
}

/// The rows of `t` that `pred` may keep, as morsels, and the residual
/// predicate `rest` still to apply to them. The range `[lo, hi)` is the key
/// range of `pred` in the table's key (`key_bounds`), or the whole table
/// without a key or a predicate; the scan reads only it.
///
/// The table's type invariant (`Keyed::inv`, through `Keyed::key_def`)
/// gives `pk_consistent`, so the slices with `rest` filter, select and
/// aggregate exactly as all of `t` with `pred` does, whenever the latter
/// succeeds.
pub fn scan_where<S: Storage, A: Allocator>(t: &Keyed<S>, pred: Option<Expr>, alloc: A) -> (r: Result<
    KeyScan<A>,
    StorageError,
>)
    ensures
        r matches Ok((s, rest, lo, hi)) ==> {
            &&& forall|i: int| 0 <= i < s@.len() ==> (#[trigger] s@[i]).wf()
            &&& forall|i: int| 0 <= i < s@.len() ==> (#[trigger] s@[i]).leaf.schema() == t.schema()
            &&& slices_entries(s@) == entries_in_range(t.entries(), lo@, opt_key_view(hi))
            &&& restricts(t.entries(), pred, rest, lo@, opt_key_view(hi))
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
    let (lo, hi, rest) = scan_bounds(t, pred);
    let ghost glo = lo@;
    let ghost ghi = opt_key_view(hi);
    proof {
        assert(restricts(t.entries(), gpred, rest, glo, ghi));
    }
    let s = t.scan(&lo, &hi, alloc)?;
    proof {
        assert forall|proj: Seq<Expr>, limit: Option<nat>|
            #![trigger select_spec(t.entries(), gpred, proj, limit)]
            select_spec(t.entries(), gpred, proj, limit) is Ok implies select_spec(
                slices_entries(s@),
                rest,
                proj,
                limit,
            ) == select_spec(t.entries(), gpred, proj, limit) by {
            lemma_restricts_select(t.entries(), gpred, rest, glo, ghi, proj, limit);
        }
        assert forall|q: GroupQ|
            #![trigger group_agg_spec(q, ents_rows(t.entries()))]
            q.pred == gpred && group_agg_spec(q, ents_rows(t.entries())) is Ok implies group_agg_spec(
                with_pred(q, rest),
                leaf_rows(s@),
            ) == group_agg_spec(q, ents_rows(t.entries())) by {
            lemma_restricts_group(t.entries(), q, rest, glo, ghi);
        }
    }
    Ok((s, rest, lo, hi))
}

} // verus!
