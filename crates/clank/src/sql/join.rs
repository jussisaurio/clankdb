//! Multi-table FROM: left-deep join chains.
//!
//! Reference semantics: tables are combined left to right by nested loops.
//! Each step evaluates its whole ON predicate on every (left row, right row)
//! pair in (left, right) order, and LEFT JOIN pads a left row that matched
//! nothing with NULLs. WHERE is then evaluated on every combined row.
//!
//! The plan moves conjuncts:
//! * A conjunct is moved only if it is *total* (`pred_total`: it cannot fail
//!   on rows of the declared column types). A moved conjunct can be pushed
//!   into a table scan (where `extract_key_range` narrows it to a key
//!   range), become a hash-join key, or be evaluated right after the step
//!   that introduces its last table.
//! * Every other conjunct stays at its reference position (its own step's
//!   residual, or the final WHERE filter), in original order.
//! * Moves follow the usual algebra. A filter on columns of earlier tables
//!   commutes with later inner and left joins. For inner joins, ON and WHERE
//!   conjuncts are interchangeable. A LEFT JOIN accepts pushdown only into
//!   its right input (an ON conjunct on the right table alone) and evaluates
//!   WHERE conjuncts on its right table after the padding.
//!
//! A non-total conjunct is therefore evaluated only on rows where the
//! reference also evaluates it, with the same values. This holds because
//! moved conjuncts that are not TRUE remove rows without evaluating
//! anything else. Hash keys come from total `l.x = r.y` conjuncts, so
//! `join_spec`'s refinement theorem applies. Result: whenever the reference
//! evaluation succeeds, the plan returns the same rows in the same order
//! (the hash join keeps nested-loop order). The plan can succeed where the
//! reference fails, but not the reverse.
use super::bind::*;
use super::query::{concat_ordered, object_name, project, scan_source, Rows, MORSEL_ROWS, PAR_MIN_ROWS};
use crate::error::{Error, Result};
use crate::mem::{push, reserve};
use crate::txn::Txn;
use clank_exec::{pred_exec, pred_total, probe, BinOp, Expr, JoinPlan, JoinTable, ValuesRow};
use clank_spec::{ColType, Metered, TableDef, Value};
use rayon::prelude::*;
use sqlparser::ast;
use std::collections::HashSet;
use std::sync::Arc;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum JoinKind {
    First,
    Inner,
    Cross,
    Left,
}

/// One table of FROM, in join order.
pub struct FromTable<'a> {
    /// The name the query looks the table up by.
    pub name: String,
    pub def: Arc<TableDef>,
    pub alias: Option<String>,
    pub kind: JoinKind,
    pub on: Option<&'a ast::Expr>,
}

/// One table of FROM after binding: its ON condition is bound over the
/// tables joined so far.
pub struct BoundTable {
    /// The name the query looks the table up by.
    pub name: String,
    /// The definition the query was bound against.
    pub def: Arc<TableDef>,
    pub kind: JoinKind,
    pub on: Option<PExpr>,
}

fn table_factor(txn: &Txn, f: &ast::TableFactor) -> Result<(String, Arc<TableDef>, Option<String>)> {
    match f {
        ast::TableFactor::Table { name, alias, args: None, with_hints, .. }
            if with_hints.is_empty() && alias.as_ref().is_none_or(|a| a.columns.is_empty()) =>
        {
            let name = object_name(name)?;
            let def = txn.table(&name)?;
            Ok((name, def, alias.as_ref().map(|a| a.name.value.clone())))
        },
        other => Err(Error::Unsupported(format!("FROM {other}"))),
    }
}

pub fn parse_from<'a>(txn: &Txn, from: &'a [ast::TableWithJoins]) -> Result<Vec<FromTable<'a>>> {
    use ast::JoinConstraint as C;
    use ast::JoinOperator as J;
    let mut out: Vec<FromTable<'a>> = Vec::new();
    for twj in from {
        let (name, def, alias) = table_factor(txn, &twj.relation)?;
        let kind = if out.is_empty() { JoinKind::First } else { JoinKind::Cross };
        out.push(FromTable { name, def, alias, kind, on: None });
        for j in &twj.joins {
            let (kind, on) = match &j.join_operator {
                J::Join(C::On(e)) | J::Inner(C::On(e)) => (JoinKind::Inner, Some(e)),
                J::Join(C::None) | J::Inner(C::None) | J::CrossJoin(C::None) => (JoinKind::Cross, None),
                J::Left(C::On(e)) | J::LeftOuter(C::On(e)) => (JoinKind::Left, Some(e)),
                _ => return Err(Error::Unsupported(format!("join: {j}"))),
            };
            let (name, def, alias) = table_factor(txn, &j.relation)?;
            out.push(FromTable { name, def, alias, kind, on });
        }
    }
    let mut seen = HashSet::new();
    for t in &out {
        let q = t.alias.clone().unwrap_or_else(|| t.def.name_str()).to_ascii_lowercase();
        if !seen.insert(q.clone()) {
            return Err(Error::Bind(format!("table name specified more than once: {q}")));
        }
    }
    Ok(out)
}

/// Keep the rows satisfying `pred`, in order; the first error (in row
/// order) wins. The flags are allocated with `alloc`.
pub fn filter_rows<'q>(mut rows: Rows<'q>, pred: &Option<Expr>, alloc: Metered<'q>) -> Result<Rows<'q>> {
    if pred.is_none() {
        return Ok(rows);
    }
    let flags = |c: &[Vec<Value>]| -> Result<Vec<bool, Metered<'q>>> {
        let mut k = Vec::new_in(alloc);
        reserve(&mut k, c.len())?;
        for r in c {
            push(&mut k, pred_exec(pred, &ValuesRow { vals: r })?)?;
        }
        Ok(k)
    };
    let keep = if rows.len() < PAR_MIN_ROWS {
        flags(&rows)?
    } else {
        let parts: Vec<_> = rows.par_chunks(MORSEL_ROWS).map(flags).collect();
        let mut k = Vec::new_in(alloc);
        reserve(&mut k, rows.len())?;
        for p in parts {
            k.extend(p?);
        }
        k
    };
    // `retain` visits every row once, in order.
    let mut keep = keep.into_iter();
    rows.retain(|_| keep.next() == Some(true));
    Ok(rows)
}

/// Where the conjuncts of one join step go.
#[derive(Default)]
struct Step {
    /// Pushed into this table's scan (local column indexes).
    scan: Vec<Expr>,
    /// Hash keys: (column of the combined left row, column of this table).
    keys: Vec<(usize, usize)>,
    /// Total non-key conjuncts evaluated on matching pairs.
    residual_total: Vec<Expr>,
    /// This step's non-total ON conjuncts, in original order.
    residual_rest: Vec<Expr>,
    /// Evaluated on this step's output (after LEFT JOIN padding).
    post: Vec<Expr>,
}

struct Layout {
    /// `offs[i]`: first combined column of table `i`; `offs[n]`: width.
    offs: Vec<usize>,
    types: Vec<ColType>,
}

impl Layout {
    fn table_of(&self, col: usize) -> usize {
        self.offs.partition_point(|&o| o <= col) - 1
    }

    /// Sorted, distinct tables referenced by `e`.
    fn tables(&self, e: &Expr) -> Vec<usize> {
        let mut cols = Vec::new();
        cols_of(e, &mut cols);
        let mut ts: Vec<usize> = cols.into_iter().map(|c| self.table_of(c)).collect();
        ts.sort_unstable();
        ts.dedup();
        ts
    }

    /// `l = r` with one side a column of table `m` and the other a column
    /// of an earlier table: (left column, local right column).
    fn equi_key(&self, e: &Expr, m: usize) -> Option<(usize, usize)> {
        let Expr::Binary(BinOp::Eq, a, b) = e else { return None };
        let (Expr::Col(x), Expr::Col(y)) = (&**a, &**b) else { return None };
        let (lo, hi) = (self.offs[m], self.offs[m + 1]);
        let right = |c: usize| (lo..hi).contains(&c);
        if right(*x) && *y < lo {
            Some((*y, *x - lo))
        } else if right(*y) && *x < lo {
            Some((*x, *y - lo))
        } else {
            None
        }
    }
}

fn place_total(c: Expr, from: &[BoundTable], lay: &Layout, steps: &mut [Step]) {
    let ts = lay.tables(&c);
    let m = ts.last().copied().unwrap_or(0);
    if from[m].kind == JoinKind::Left {
        steps[m].post.push(c);
    } else if ts.len() <= 1 {
        let off = lay.offs[m];
        steps[m].scan.push(remap(&c, &|i| i - off));
    } else {
        match lay.equi_key(&c, m) {
            Some(k) => steps[m].keys.push(k),
            None => steps[m].residual_total.push(c),
        }
    }
}

fn materialize<'q>(txn: &mut Txn, def: &TableDef, pred: Option<Expr>, alloc: Metered<'q>) -> Result<Rows<'q>> {
    let all = (0..def.cols.len()).map(Expr::Col).collect();
    project(scan_source(txn, def, pred, alloc)?, all, None, alloc)
}

fn join<'q>(left: Rows<'q>, right: &[Vec<Value>], plan: &JoinPlan, alloc: Metered<'q>) -> Result<Rows<'q>> {
    let t = JoinTable::build(right, &plan.right_keys, alloc)?;
    if left.len() < PAR_MIN_ROWS {
        return Ok(probe(&t, &left, plan, alloc)?);
    }
    concat_ordered(left.par_chunks(MORSEL_ROWS).map(|c| probe(&t, c, plan, alloc)).collect(), alloc)
}

/// Evaluate FROM (two or more tables) with the ON conditions `ons` (one per
/// table, with parameters filled in) and WHERE `pred` (bound over all the
/// tables' columns in order). The rows are allocated with `alloc`.
pub fn run_joins<'q>(
    txn: &mut Txn,
    from: &[BoundTable],
    ons: Vec<Option<Expr>>,
    pred: Option<Expr>,
    alloc: Metered<'q>,
) -> Result<Rows<'q>> {
    let n = from.len();
    let mut offs = vec![0];
    let mut types = Vec::new();
    for t in from {
        offs.push(offs.last().unwrap() + t.def.cols.len());
        types.extend(t.def.cols.iter().map(|c| c.ty));
    }
    let lay = Layout { offs, types };
    let mut steps: Vec<Step> = (0..n).map(|_| Step::default()).collect();

    // ON clauses: the planner checked they hold no aggregate.
    for (i, (t, on)) in from.iter().zip(ons).enumerate() {
        let Some(on) = on else { continue };
        let mut cs = Vec::new();
        conjuncts(on, &mut cs);
        for c in cs {
            let total = pred_total(&c, &lay.types);
            match t.kind {
                JoinKind::Left => {
                    let ts = lay.tables(&c);
                    if total && ts.iter().all(|&x| x == i) {
                        let off = lay.offs[i];
                        steps[i].scan.push(remap(&c, &|x| x - off));
                    } else if let Some(k) = total.then(|| lay.equi_key(&c, i)).flatten() {
                        steps[i].keys.push(k);
                    } else if total {
                        steps[i].residual_total.push(c);
                    } else {
                        steps[i].residual_rest.push(c);
                    }
                },
                _ => {
                    if total {
                        place_total(c, from, &lay, &mut steps);
                    } else {
                        steps[i].residual_rest.push(c);
                    }
                },
            }
        }
    }
    let mut final_filter = Vec::new();
    if let Some(p) = pred {
        let mut cs = Vec::new();
        conjuncts(p, &mut cs);
        for c in cs {
            if pred_total(&c, &lay.types) {
                place_total(c, from, &lay, &mut steps);
            } else {
                final_filter.push(c);
            }
        }
    }

    let mut steps = steps.into_iter();
    let first = steps.next().expect("two or more tables");
    let mut rows = materialize(txn, &from[0].def, and_all(first.scan), alloc)?;
    for (i, st) in steps.enumerate().map(|(i, s)| (i + 1, s)) {
        if rows.is_empty() {
            // Nothing can come out of the remaining joins, whatever those
            // tables hold: the result does not depend on them.
            return Ok(rows);
        }
        let right = materialize(txn, &from[i].def, and_all(st.scan), alloc)?;
        let mut residual = st.residual_total;
        residual.extend(st.residual_rest);
        let plan = JoinPlan {
            left_keys: st.keys.iter().map(|k| k.0).collect(),
            right_keys: st.keys.iter().map(|k| k.1).collect(),
            residual: and_all(residual),
            left_outer: from[i].kind == JoinKind::Left,
            right_width: from[i].def.cols.len(),
        };
        rows = join(rows, &right, &plan, alloc)?;
        rows = filter_rows(rows, &and_all(st.post), alloc)?;
    }
    filter_rows(rows, &and_all(final_filter), alloc)
}
