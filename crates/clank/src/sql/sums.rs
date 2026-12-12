//! Reuse one exact integer summary for a family of sums over a single column.
//! The plan shape and window stitching live here. Per-offset evaluation,
//! overflow and finalization live in clank_exec::affine.
use crate::error::{Error, Result};
use crate::mem::reserve;
use crate::txn::Scan;
use clank_exec::{affine::AffineSum, AggFn, BinOp, Expr, GroupAgg};
use clank_spec::{Column, Metered, Value};

fn shift(expr: &Expr) -> Option<(usize, i64)> {
    match expr {
        Expr::Col(c) => Some((*c, 0)),
        Expr::Binary(BinOp::Add, a, b) => match (&**a, &**b) {
            (Expr::Col(c), Expr::Lit(Value::Int(k))) | (Expr::Lit(Value::Int(k)), Expr::Col(c)) => Some((*c, *k)),
            _ => None,
        },
        _ => None,
    }
}

// Require every expression to be covered, in call order. Skipping even
// an unused argument could hide an evaluation error.
fn family(q: &GroupAgg) -> Option<(usize, i64, i64)> {
    if q.pred.is_some() || q.nkeys != 0 || q.calls.len() < 2 || q.calls.len() != q.args.len() {
        return None;
    }
    let (col, first) = shift(q.args.first()?)?;
    let (mut lo, mut hi) = (first, first);
    for (i, (call, expr)) in q.calls.iter().zip(&q.args).enumerate() {
        if call.f != AggFn::Sum || call.distinct || call.arg != Some(i) {
            return None;
        }
        let (c, k) = shift(expr)?;
        if c != col {
            return None;
        }
        lo = lo.min(k);
        hi = hi.max(k);
    }
    Some((col, lo, hi))
}

pub(super) fn try_sums(scan: &mut Scan<Metered<'_>>, q: &GroupAgg) -> Result<Option<Vec<Vec<Value>>>> {
    let Some((col, lo, hi)) = family(q) else { return Ok(None) };
    let Some(first) = scan.slices.first() else { return Ok(None) };
    if !matches!(first.leaf.get_column(col), Some(Column::Int { .. })) {
        return Ok(None);
    }
    let mut acc = AffineSum::empty();
    loop {
        for sl in &scan.slices {
            let Some(column @ Column::Int { .. }) = sl.leaf.get_column(col) else {
                return Err(Error::Corrupt("invalid integer aggregate column".into()));
            };
            // Scan returns valid slices. Only the non-NULL input count
            // can exhaust the accumulator on an integer column.
            let next = acc.feed(column, sl.start, sl.end); // trust-site:sum.feed
            acc = next.ok_or(clank_exec::EvalError::Overflow)?;
        }
        // Every intermediate x+k lies between x+lo and x+hi. Resolve
        // expression overflow before fetching another window. SUM itself
        // can still return to range through cancellation in later windows.
        acc.check(lo)?;
        acc.check(hi)?;
        if !scan.advance()? {
            break;
        }
    }
    let mut row = Vec::new();
    reserve(&mut row, q.args.len())?;
    for expr in &q.args {
        let (_, k) = shift(expr).ok_or_else(|| Error::Bind("invalid sum expression".into()))?;
        row.push(acc.finish(k)?);
    }
    Ok(Some(vec![row]))
}
