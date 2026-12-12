//! Reuse one exact integer summary for a family of sums over a single column.
//! The plan shape and window stitching live here. Per-offset evaluation,
//! overflow and finalization live in clank_exec::affine.
use crate::error::{Error, Result};
use crate::mem::reserve;
use crate::txn::Scan;
use clank_exec::{affine::AffineSum, morsel_bounds, par_map, AggFn, BinOp, Expr, GroupAgg};
use clank_spec::{Column, Metered, Value};
use clank_store::LeafSlice;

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
    if q.pred.is_some() || q.nkeys != 0 || q.calls.len() != q.args.len() {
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

#[inline]
fn feed(mut acc: AffineSum, slices: &[LeafSlice], col: usize) -> Result<AffineSum> {
    for sl in slices {
        let Some(column @ Column::Int { .. }) = sl.leaf.get_column(col) else {
            return Err(Error::Corrupt("invalid integer aggregate column".into()));
        };
        // Scan returns valid slices. Only the non-NULL input count
        // can exhaust the accumulator on an integer column.
        let next = acc.feed(column, sl.start, sl.end); // trust-site:sum.feed
        acc = next.ok_or(clank_exec::EvalError::Overflow)?;
    }
    Ok(acc)
}

pub(super) fn try_sums<'a>(
    scan: &mut Scan<Metered<'a>>,
    q: &GroupAgg,
    morsel: impl Fn(&Scan<Metered<'a>>) -> usize,
) -> Result<Option<Vec<Vec<Value>>>> {
    let Some((col, lo, hi)) = family(q) else { return Ok(None) };
    let Some(first) = scan.slices.first() else { return Ok(None) };
    if !matches!(first.leaf.get_column(col), Some(Column::Int { .. })) {
        return Ok(None);
    }
    let mut acc = AffineSum::empty();
    loop {
        let slices = scan.slices.as_slice();
        let size = morsel(scan);
        if slices.len() <= size {
            acc = feed(acc, slices, col)?;
        } else {
            acc = parallel(acc, slices, size, col)?;
        }
        // Every intermediate x+k lies between x+lo and x+hi. Resolve
        // expression overflow before fetching another window. SUM itself
        // can still return to range through cancellation in later windows.
        acc.check(lo)?;
        if lo != hi {
            acc.check(hi)?;
        }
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

#[inline(never)]
fn parallel(mut acc: AffineSum, slices: &[LeafSlice], size: usize, col: usize) -> Result<AffineSum> {
    // At most one fixed-size partial per worker. Join in scan
    // order before advancing or checking any projected sum.
    let bounds = morsel_bounds(slices.len(), size);
    let parts = par_map(&bounds, |(a, b)| {
        let part = slices.get(a..b).ok_or_else(|| Error::Corrupt("invalid sum partition".into()))?;
        feed(AffineSum::empty(), part, col)
    });
    for part in parts {
        acc = acc.merge(part?).ok_or(clank_exec::EvalError::Overflow)?; // trust-site:sum.merge
    }
    Ok(acc)
}
