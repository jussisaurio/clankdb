//! Join, DISTINCT and static totality kernels.
//!
//! STATUS: plain Rust with the contracts below; the verified replacement
//! (same public API) is tracked in the trust ledger.
//!
//! Semantics (the contracts the verified version proves):
//!
//! * `join_spec(L, R, plan)`: a left-to-right nested loop. For each left row
//!   `l` (in order), for each right row `r` (in order) whose key columns
//!   match (`keys_match`: every left key value is non-NULL and equal to the
//!   right key value), evaluate `pred_holds(residual, l ++ r)`: an error is
//!   the result (first error in (l, r) order wins), TRUE emits `l ++ r`. With
//!   `left_outer`, a left row that emitted nothing emits `l ++ NULL^w`
//!   instead (`w = right_width`).
//! * Refinement (why key extraction is sound): if `on = c1 AND .. AND cn`
//!   and the conjuncts at the key positions are `l.x = r.y` on columns of the
//!   same type, then whenever the reference nested loop over `on` succeeds,
//!   `join_spec` with those keys and `residual = AND of the other conjuncts
//!   (original order)` returns the same rows. (Pairs whose keys are FALSE or
//!   NULL never satisfy `on`; on pairs whose keys are TRUE, the residual
//!   evaluates exactly the conjuncts `on` evaluates.)
//! * `distinct_rows(rows)`: the subsequence of rows with no equal row before
//!   them (SQL DISTINCT: NULLs compare equal), first occurrences in order.
//! * `pred_total(e, types)`: if TRUE, `pred_holds(Some(e), row)` is `Ok` for
//!   every row whose values conform to `types` (each NULL or of the
//!   column's type). Used to decide which predicates may be evaluated on
//!   more rows than the reference semantics evaluates them on (pushdown
//!   below a join) without introducing errors.
use crate::expr::*;
#[allow(unused_imports)]
use clank_spec::{ColType, Val, Value};
use vstd::prelude::*;

/// An equi-join of materialized rows.
#[derive(Clone, Debug)]
pub struct JoinPlan {
    /// `left_keys[i]` (a column of the left rows) is matched against
    /// `right_keys[i]` (a column of the right rows).
    pub left_keys: Vec<usize>,
    pub right_keys: Vec<usize>,
    /// Evaluated over `left ++ right` for key-matching pairs.
    pub residual: Option<Expr>,
    /// LEFT OUTER JOIN: an unmatched left row is padded with NULLs.
    pub left_outer: bool,
    /// Width of right rows (the padding width).
    pub right_width: usize,
}

verus! {

/// A row that is the concatenation of two materialized rows, read without
/// copying.
pub struct PairRow<'a> {
    pub left: &'a [Value],
    pub right: &'a [Value],
}

impl<'a> RowView for PairRow<'a> {
    open spec fn wf(&self) -> bool {
        self.left@.len() + self.right@.len() <= usize::MAX
    }

    open spec fn row(&self) -> Seq<Val> {
        values_view(self.left@) + values_view(self.right@)
    }

    fn ncols(&self) -> (n: usize) {
        self.left.len() + self.right.len()
    }

    fn col(&self, c: usize) -> (v: ValRef<'_>) {
        if c < self.left.len() {
            value_ref(&self.left[c])
        } else {
            value_ref(&self.right[c - self.left.len()])
        }
    }
}

} // verus!

fn mix(mut x: u64) -> u64 {
    // splitmix64 finalizer.
    x ^= x >> 30;
    x = x.wrapping_mul(0xbf58_476d_1ce4_e5b9);
    x ^= x >> 27;
    x = x.wrapping_mul(0x94d0_49bb_1331_11eb);
    x ^ (x >> 31)
}

fn hash_value(v: &Value, h: u64) -> u64 {
    match v {
        Value::Null => mix(h ^ 0x6e75_6c6c),
        Value::Bool(b) => mix(h ^ (2 + *b as u64)),
        Value::Int(i) => mix(h ^ (*i as u64)).wrapping_add(1),
        Value::Text(t) => {
            let mut x = h ^ 0xcbf2_9ce4_8422_2325;
            for &b in t {
                x = (x ^ b as u64).wrapping_mul(0x0100_0000_01b3);
            }
            mix(x ^ t.len() as u64)
        },
    }
}

fn hash_cols(row: &[Value], cols: &[usize]) -> u64 {
    let mut h = 0x1234_5678_9abc_def0;
    for &c in cols {
        h = hash_value(&row[c], h);
    }
    h
}

fn hash_row(row: &[Value]) -> u64 {
    let mut h = 0x0fed_cba9_8765_4321;
    for v in row {
        h = hash_value(v, h);
    }
    h
}

const NIL: usize = usize::MAX;

/// Hash table over the right rows: `heads[h & mask]` is the first row of a
/// chain linked by `next`; chains list rows in ascending order.
pub struct JoinTable<'a> {
    right: &'a [Vec<Value>],
    keys: Vec<usize>,
    heads: Vec<usize>,
    next: Vec<usize>,
    mask: u64,
}

impl<'a> JoinTable<'a> {
    /// Rows with a NULL key value can never match and are left out.
    pub fn build(right: &'a [Vec<Value>], right_keys: &[usize]) -> JoinTable<'a> {
        let nb = right.len().max(1).next_power_of_two();
        let mask = (nb - 1) as u64;
        let mut heads = vec![NIL; nb];
        let mut next = vec![NIL; right.len()];
        // Insert back to front so that every chain is in ascending order.
        for i in (0..right.len()).rev() {
            let r = &right[i];
            if right_keys.iter().any(|&c| matches!(r[c], Value::Null)) {
                continue;
            }
            let b = (hash_cols(r, right_keys) & mask) as usize;
            next[i] = heads[b];
            heads[b] = i;
        }
        JoinTable { right, keys: right_keys.to_vec(), heads, next, mask }
    }
}

/// `join_spec(left, table.right, plan)`.
pub fn probe(t: &JoinTable<'_>, left: &[Vec<Value>], plan: &JoinPlan) -> Result<Vec<Vec<Value>>, EvalError> {
    debug_assert_eq!(t.keys, plan.right_keys);
    let mut out = Vec::new();
    for l in left {
        let mut matched = false;
        if !plan.left_keys.iter().any(|&c| matches!(l[c], Value::Null)) {
            let mut i = t.heads[(hash_cols(l, &plan.left_keys) & t.mask) as usize];
            while i != NIL {
                let r = &t.right[i];
                if plan.left_keys.iter().zip(&plan.right_keys).all(|(&a, &b)| l[a] == r[b])
                    && crate::select::pred_exec(&plan.residual, &PairRow { left: l, right: r })?
                {
                    let mut row = Vec::with_capacity(l.len() + r.len());
                    row.extend_from_slice(l);
                    row.extend_from_slice(r);
                    out.push(row);
                    matched = true;
                }
                i = t.next[i];
            }
        }
        if plan.left_outer && !matched {
            let mut row = Vec::with_capacity(l.len() + plan.right_width);
            row.extend_from_slice(l);
            row.resize(l.len() + plan.right_width, Value::Null);
            out.push(row);
        }
    }
    Ok(out)
}

/// `join_spec(left, right, plan)`.
pub fn hash_join(left: &[Vec<Value>], right: &[Vec<Value>], plan: &JoinPlan) -> Result<Vec<Vec<Value>>, EvalError> {
    probe(&JoinTable::build(right, &plan.right_keys), left, plan)
}

/// First occurrences, in order (NULLs compare equal).
pub fn distinct_rows(rows: Vec<Vec<Value>>) -> Vec<Vec<Value>> {
    let nb = rows.len().max(1).next_power_of_two();
    let mask = (nb - 1) as u64;
    let mut heads = vec![NIL; nb];
    let mut next = vec![NIL; rows.len()];
    let mut keep = vec![false; rows.len()];
    for i in 0..rows.len() {
        let b = (hash_row(&rows[i]) & mask) as usize;
        let mut j = heads[b];
        let mut dup = false;
        while j != NIL {
            if rows[j] == rows[i] {
                dup = true;
                break;
            }
            j = next[j];
        }
        if !dup {
            keep[i] = true;
            next[i] = heads[b];
            heads[b] = i;
        }
    }
    rows.into_iter().zip(keep).filter_map(|(r, k)| k.then_some(r)).collect()
}

/// Static type of an expression that cannot fail on conforming rows.
#[derive(Clone, Copy, PartialEq, Eq)]
enum STy {
    Int,
    Text,
    Bool,
    /// Always NULL (a NULL literal).
    Null,
}

fn sty(e: &Expr, types: &[ColType]) -> Option<STy> {
    use STy::*;
    let fits = |t: STy, want: STy| t == want || t == Null;
    match e {
        Expr::Col(i) => match types.get(*i)? {
            ColType::Int => Some(Int),
            ColType::Text => Some(Text),
        },
        Expr::Lit(v) => Some(match v {
            Value::Null => Null,
            Value::Int(_) => Int,
            Value::Text(_) => Text,
            Value::Bool(_) => Bool,
        }),
        Expr::Unary(UnOp::IsNull | UnOp::IsNotNull, x) => sty(x, types).map(|_| Bool),
        Expr::Unary(UnOp::Not, x) => fits(sty(x, types)?, Bool).then_some(Bool),
        Expr::Unary(UnOp::Neg, _) => None,
        Expr::Binary(op, a, b) => {
            let (ta, tb) = (sty(a, types)?, sty(b, types)?);
            match op {
                BinOp::And | BinOp::Or => (fits(ta, Bool) && fits(tb, Bool)).then_some(Bool),
                BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                    (ta == tb || ta == Null || tb == Null).then_some(Bool)
                },
                BinOp::Concat => (fits(ta, Text) && fits(tb, Text)).then_some(Text),
                _ => None,
            }
        },
    }
}

/// TRUE only if `pred_holds(Some(e), row)` cannot fail on rows conforming
/// to `types`.
pub fn pred_total(e: &Expr, types: &[ColType]) -> bool {
    matches!(sty(e, types), Some(STy::Bool | STy::Null))
}
