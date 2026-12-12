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
use super::query::{morsel_size, object_name, project, scan_source, select_window, Rows, Source, MORSEL_ROWS};
use crate::error::{Error, Result};
use crate::optimizer::ProbePaths;
use crate::txn::Txn;
use clank_exec::{
    filter_morsels, join_morsels, join_probes, pred_total, probe, singleton_probe, BinOp, Expr, JoinPlan, JoinTable,
    SelectPlan,
};
use clank_spec::{ColType, Metered, TableDef, Value};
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
    pub def: Arc<TableDef>,
    pub alias: Option<String>,
    pub kind: JoinKind,
    pub on: Option<&'a ast::Expr>,
}

/// One table of FROM after binding: its ON condition is bound over the
/// tables joined so far.
pub struct BoundTable {
    /// The definition the query was bound against.
    pub def: Arc<TableDef>,
    pub kind: JoinKind,
    pub on: Option<PExpr>,
}

fn table_factor(txn: &Txn, f: &ast::TableFactor) -> Result<(Arc<TableDef>, Option<String>)> {
    match f {
        ast::TableFactor::Table { name, alias, args: None, with_hints, .. }
            if with_hints.is_empty() && alias.as_ref().is_none_or(|a| a.columns.is_empty()) =>
        {
            let name = object_name(name)?;
            let def = txn.table(&name)?;
            Ok((def, alias.as_ref().map(|a| a.name.value.clone())))
        },
        other => Err(Error::Unsupported(format!("FROM {other}"))),
    }
}

pub fn parse_from<'a>(txn: &Txn, from: &'a [ast::TableWithJoins]) -> Result<Vec<FromTable<'a>>> {
    use ast::JoinConstraint as C;
    use ast::JoinOperator as J;
    let mut out: Vec<FromTable<'a>> = Vec::new();
    for twj in from {
        let (def, alias) = table_factor(txn, &twj.relation)?;
        let kind = if out.is_empty() { JoinKind::First } else { JoinKind::Cross };
        out.push(FromTable { def, alias, kind, on: None });
        for j in &twj.joins {
            let (kind, on) = match &j.join_operator {
                J::Join(C::On(e)) | J::Inner(C::On(e)) => (JoinKind::Inner, Some(e)),
                J::Join(C::None) | J::Inner(C::None) | J::CrossJoin(C::None) => (JoinKind::Cross, None),
                J::Left(C::On(e)) | J::LeftOuter(C::On(e)) => (JoinKind::Left, Some(e)),
                _ => return Err(Error::Unsupported(format!("join: {j}"))),
            };
            let (def, alias) = table_factor(txn, &j.relation)?;
            out.push(FromTable { def, alias, kind, on });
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
/// order) wins. The verified `filter_morsels` evaluates `pred` on morsels on
/// all cores. The flags are allocated with `alloc`.
pub fn filter_rows<'q>(rows: Rows<'q>, pred: &Option<Expr>, alloc: Metered<'q>) -> Result<Rows<'q>> {
    let morsel = morsel_size(rows.len(), rows.len(), MORSEL_ROWS);
    Ok(filter_morsels(rows, pred, morsel, alloc)?)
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

impl Step {
    fn plan(&mut self, right: &BoundTable) -> JoinPlan {
        let mut residual = std::mem::take(&mut self.residual_total);
        residual.append(&mut self.residual_rest);
        JoinPlan {
            left_keys: self.keys.iter().map(|k| k.0).collect(),
            right_keys: self.keys.iter().map(|k| k.1).collect(),
            residual: and_all(residual),
            left_outer: right.kind == JoinKind::Left,
            right_width: right.def.cols.len(),
        }
    }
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

    /// Columns are contiguous in FROM order. Predicate placement only
    /// needs the last referenced table and whether it is the only one.
    fn table_span(&self, e: &Expr) -> Option<(usize, usize)> {
        column_span(e).map(|(lo, hi)| (self.table_of(lo), self.table_of(hi)))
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
    let (first, m) = lay.table_span(&c).unwrap_or((0, 0));
    if from[m].kind == JoinKind::Left {
        steps[m].post.push(c);
    } else if first == m {
        let off = lay.offs[m];
        steps[m].scan.push(if off == 0 { c } else { remap(&c, &|i| i - off) });
    } else {
        match lay.equi_key(&c, m) {
            Some(k) => steps[m].keys.push(k),
            None => steps[m].residual_total.push(c),
        }
    }
}

fn materialize<'q>(
    txn: &mut Txn,
    def: &TableDef,
    pred: Option<Expr>,
    live: &[bool],
    alloc: Metered<'q>,
) -> Result<Rows<'q>> {
    let all = clank_exec::join_projection(live)?;
    project(scan_source(txn, def, pred, alloc)?, all, None, alloc)
}

/// The same plan is applied to consecutive left slices. lemma_join_split
/// preserves order, duplicates, padding and the first residual error.
fn join<'q>(left: &[Vec<Value>], right: &[Vec<Value>], plan: &JoinPlan, alloc: Metered<'q>) -> Result<Rows<'q>> {
    let morsel = morsel_size(left.len(), left.len(), MORSEL_ROWS);
    Ok(join_morsels(left, right, plan, morsel, alloc)?)
}

/// The local predicate belongs to the right relation. Only the binding
/// from the current left row is disposable when switching to a hash join.
struct ProbeInput<'a> {
    def: &'a TableDef,
    types: &'a [ColType],
    local: Option<Expr>,
    path: ProbePaths,
    live: &'a [bool],
}

fn restrict(local: Option<Expr>, binding: Option<Expr>) -> Option<Expr> {
    match (local, binding) {
        (Some(p), Some(key)) => {
            let e = Expr::Binary(BinOp::And, Box::new(key), Box::new(p)); // trust-site:planner.local
            Some(e)
        },
        (p, None) | (None, p) => p,
    }
}

/// A single scan can always take a runtime filter without splitting the
/// input. Charge the extra seeks and per-row execution for a split join.
/// If a filter is declined or a range is wide, hash the untouched suffix.
fn probe_join<'q>(
    txn: &mut Txn,
    right: ProbeInput,
    left: &[Vec<Value>],
    plan: &JoinPlan,
    mut probes: usize,
    alloc: Metered<'q>,
) -> Result<Rows<'q>> {
    let ProbeInput { def, types, local, path, live } = right;
    if left.len() == 1 {
        let pred = singleton_probe(left, plan, types); // trust-site:planner.probe
        let right = materialize(txn, def, restrict(local, pred), live, alloc)?;
        return join(left, &right, plan, alloc);
    }
    let mut out = Vec::new_in(alloc);
    let mut prices = txn.join_inputs(def.id, path.primary, local.as_ref(), size_of_val(left))?;
    let mut remaining = left;
    let tried_build = !prices.prefer_probes(probes, 1);
    if tried_build {
        if txn.query_budget().unlimited() {
            let all = materialize(txn, def, local, live, alloc)?;
            return join(left, &all, plan, alloc);
        }
        // A failed attempt exposes no rows. Drop all build state before
        // probing the same snapshot. Keep its conservative dependencies.
        let build = materialize(txn, def, local.clone(), live, alloc).and_then(|all| join(left, &all, plan, alloc));
        if !matches!(build, Err(Error::OutOfMemory)) {
            return build;
        }
    }
    while let Some((row, tail)) = remaining.split_first() {
        let one = std::slice::from_ref(row);
        if join_probes(one, plan) == 0 {
            if plan.left_outer {
                append(&mut out, join(one, &[], plan, alloc)?)?;
            }
            remaining = tail;
            continue;
        }
        let Some(pred) = singleton_probe(one, plan, types) else { break };
        let before = crate::pages::page_reads();
        let src = scan_source(txn, def, restrict(local.clone(), Some(pred)), alloc)?;
        prices.observe(crate::pages::page_reads().saturating_sub(before));
        if let Source::Leaves { scan, .. } = &src {
            let hits = scan.slices.iter().map(|s| s.end.saturating_sub(s.start)).sum();
            // A wide or declined lookup may have delivered the same
            // local range for every binding. Build that range only once.
            if !path.contains(scan.index) || scan.more() || prices.full_scan(hits) {
                break;
            }
            // On retry the build is no longer available. Only continue
            // with point fanout, even for a non-unique secondary index.
            let keep = if tried_build { hits <= 1 } else { prices.prefer_probes(probes, hits) };
            if !keep {
                break;
            }
        } else if tried_build {
            // Only a completed narrowed scan can establish point fanout.
            break;
        }
        let proj = clank_exec::join_projection(live)?;
        let found = project(src, proj, None, alloc)?;
        let batch = join(one, &found, plan, alloc)?; // trust-site:planner.split
        append(&mut out, batch)?;
        probes = probes.saturating_sub(1);
        remaining = tail;
    }
    if !remaining.is_empty() {
        if tried_build {
            // Do not pay for another build or repeat a hot range.
            return Err(Error::OutOfMemory);
        }
        let all = materialize(txn, def, local, live, alloc)?;
        append(&mut out, join(remaining, &all, plan, alloc)?)?;
    }
    Ok(out)
}

fn append<'q>(out: &mut Rows<'q>, batch: Rows<'q>) -> Result<()> {
    if out.is_empty() {
        *out = batch;
    } else {
        out.try_reserve(batch.len()).map_err(|_| Error::OutOfMemory)?;
        out.extend(batch);
    }
    Ok(())
}

mod reorder;

fn layout(from: &[BoundTable]) -> Layout {
    let n = from.len();
    let mut offs = Vec::with_capacity(n.saturating_add(1));
    offs.push(0);
    let mut types = Vec::with_capacity(from.iter().map(|t| t.def.cols.len()).sum());
    for t in from {
        offs.push(offs.last().unwrap() + t.def.cols.len());
        types.extend(t.def.cols.iter().map(|c| c.ty));
    }
    Layout { offs, types }
}

type Emit<'a> = dyn FnMut(&[Vec<Value>]) + 'a;

/// A sink sees a prefix in nested-loop order. The return value of
/// run_joins holds the unconsumed suffix. Only private, discardable
/// state may be updated until the entire join succeeds.
pub(super) struct Consumer<'a> {
    pub live: &'a [Expr],
    pub emit: Option<&'a mut Emit<'a>>,
}

/// Evaluate FROM (two or more tables) with the ON conditions `ons` (one per
/// table, with parameters filled in) and WHERE `pred` (bound over all the
/// tables' columns in order). The rows are allocated with `alloc`.
pub(super) fn run_joins<'q>(
    txn: &mut Txn,
    from: &[BoundTable],
    ons: Vec<Option<Expr>>,
    pred: Option<Expr>,
    sink: Consumer,
    alloc: Metered<'q>,
    unordered_count: bool,
) -> Result<Rows<'q>> {
    let consumer = sink.live;
    let n = from.len();
    let lay = layout(from);
    let width = lay.types.len();
    // Mark every original dependency before splitting or remapping
    // predicates. Keep ordinals stable for hash keys, LEFT padding and
    // residuals. The consumer sees group keys and argument expressions
    // for aggregates, or the complete projection (including ORDER BY).
    let mut inline = [false; 64];
    let mut spill = Vec::new_in(alloc);
    let used = if let Some(bits) = inline.get_mut(..width) {
        bits
    } else {
        crate::mem::reserve(&mut spill, width)?;
        spill.resize(width, false);
        spill.as_mut_slice()
    };

    if unordered_count && consumer.is_empty() {
        if let Some((tables, clauses)) = reorder::propose(txn, from, &ons, &pred, &lay, alloc) {
            // No rows have escaped. Keep conservative dependencies on
            // retry, and never suppress a storage or evaluation error.
            let target = layout(&tables);
            let mut steps: Vec<Step> = (0..n).map(|_| Step::default()).collect();
            // The checker establishes totality of every conjunct on
            // this schema. Place by reference, independent of ON slots.
            for clause in clauses {
                // These references are already in the target layout.
                clank_exec::mark_live(&clause, used); // trust-site:planner.remask
                let mut terms = Vec::new();
                conjuncts(clause, &mut terms);
                for term in terms {
                    place_total(term, &tables, &target, &mut steps);
                }
            }
            let result = execute_steps(txn, &tables, target, steps, Vec::new(), used, alloc); // trust-site:planner.reorder
            if !matches!(result, Err(Error::OutOfMemory)) {
                return result;
            }
            // Discard slots from the failed physical order before retry.
            used.fill(false);
        }
    }
    let mut steps: Vec<Step> = (0..n).map(|_| Step::default()).collect();

    for e in ons.iter().flatten().chain(pred.iter()).chain(consumer) {
        clank_exec::mark_live(e, used); // trust-site:planner.mask
    }

    // ON clauses: the planner checked they hold no aggregate.
    for (i, (t, on)) in from.iter().zip(ons).enumerate() {
        let Some(on) = on else { continue };
        let mut cs = Vec::new();
        conjuncts(on, &mut cs);
        for c in cs {
            let total = pred_total(&c, &lay.types);
            match t.kind {
                JoinKind::Left => {
                    if total && lay.table_span(&c).is_none_or(|span| span == (i, i)) {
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

    if let (Some(emit), [left, right], [first, last]) = (sink.emit, from, steps.as_mut_slice()) {
        // Keep searchable joins under the existing cost model. All
        // predicates here are total, so a later filter cannot overtake
        // a residual error. Neither trial planning nor retry emits rows.
        if final_filter.is_empty() && last.residual_rest.is_empty() && !last.keys.is_empty() {
            let keys: Vec<_> = last.keys.iter().map(|k| k.1).collect();
            let local = and_all(std::mem::take(&mut last.scan));
            if txn.probe_path(right.def.id, local.as_ref(), &keys).is_none() {
                let (ll, rl) = used.split_at(left.def.cols.len());
                let (mut scan, pred) =
                    txn.scan_batched(left.def.id, and_all(std::mem::take(&mut first.scan)), usize::MAX, 1, alloc)?;
                let select = SelectPlan { pred, proj: clank_exec::join_projection(ll)?, limit: None };
                let plan = last.plan(right);
                let post = and_all(std::mem::take(&mut last.post));
                // Delay the right read until the first usable key. A
                // NULL-only prefix still contributes LEFT padding.
                let mut batch = loop {
                    let rows = select_window(&scan, &select, alloc)?;
                    scan.release_window();
                    if join_probes(&rows, &plan) != 0 {
                        break rows;
                    }
                    if plan.left_outer {
                        emit(&filter_rows(join(&rows, &[], &plan, alloc)?, &post, alloc)?);
                    }
                    if !scan.advance()? {
                        return Ok(Vec::new_in(alloc));
                    }
                };
                let build = materialize(txn, &right.def, local, rl, alloc)?;
                let table = JoinTable::build(&build, &plan.right_keys, alloc)?;
                loop {
                    feed_batch(&table, &batch, &plan, &post, alloc, emit)?; // trust-site:planner.batch
                    drop(batch);
                    if !scan.advance()? {
                        return Ok(Vec::new_in(alloc));
                    }
                    batch = select_window(&scan, &select, alloc)?;
                    scan.release_window();
                }
            }
            last.scan.extend(local);
        }
    }

    execute_steps(txn, from, lay, steps, final_filter, used, alloc)
}

fn execute_steps<'q>(
    txn: &mut Txn,
    from: &[BoundTable],
    lay: Layout,
    steps: Vec<Step>,
    final_filter: Vec<Expr>,
    used: &[bool],
    alloc: Metered<'q>,
) -> Result<Rows<'q>> {
    let columns = |i: usize| {
        lay.offs
            .get(i)
            .zip(lay.offs.get(i.saturating_add(1)))
            .and_then(|(&lo, &hi)| used.get(lo..hi))
            .ok_or_else(|| Error::Bind("invalid join column layout".into()))
    };
    let mut steps = steps.into_iter();
    let first = steps.next().expect("two or more tables");
    let mut rows = materialize(txn, &from[0].def, and_all(first.scan), columns(0)?, alloc)?;
    for (i, mut st) in steps.enumerate().map(|(i, s)| (i + 1, s)) {
        if rows.is_empty() {
            // Nothing can come out of the remaining joins, whatever those
            // tables hold: the result does not depend on them.
            return Ok(rows);
        }
        let plan = st.plan(&from[i]);
        let def = &from[i].def;
        let live = columns(i)?;
        let schema =
            lay.offs.get(i).and_then(|off| lay.types.get(*off..)).and_then(|types| types.get(..def.cols.len()));
        let local = and_all(st.scan);
        let searchable = schema.zip(txn.probe_path(def.id, local.as_ref(), &plan.right_keys));
        // Only a searchable join needs the exact count. For a build, one
        // usable key is enough to rule out skipping the entire right input.
        let probes =
            if searchable.is_some() || rows.first().is_some_and(|r| join_probes(std::slice::from_ref(r), &plan) == 0) {
                join_probes(&rows, &plan)
            } else {
                rows.len()
            };
        rows = if probes == 0 {
            join(&rows, &[], &plan, alloc)? // trust-site:planner.empty
        } else if let Some((types, path)) = searchable {
            let right = ProbeInput { def, types, local, path, live };
            probe_join(txn, right, &rows, &plan, probes, alloc)?
        } else {
            let right = materialize(txn, def, local, live, alloc)?;
            join(&rows, &right, &plan, alloc)?
        };
        rows = filter_rows(rows, &and_all(st.post), alloc)?;
    }
    filter_rows(rows, &and_all(final_filter), alloc)
}

/// By lemma_join_split each successful prefix may be emitted once.
/// On memory pressure keep the smaller width for the rest of this page.
/// Thus even a hot page incurs at most logarithmically many retries.
fn feed_batch<'q>(
    table: &JoinTable<'_, Metered<'q>>,
    rows: &[Vec<Value>],
    plan: &JoinPlan,
    post: &Option<Expr>,
    alloc: Metered<'q>,
    emit: &mut Emit<'_>,
) -> Result<()> {
    let mut pending = rows;
    let mut width = rows.len();
    while !pending.is_empty() {
        let n = width.min(pending.len());
        let (batch, rest) = pending.split_at(n);
        let result =
            probe(table, batch, plan, alloc).map_err(Error::from).and_then(|joined| filter_rows(joined, post, alloc));
        match result {
            Err(Error::OutOfMemory) if n > 1 => width = n / 2,
            other => {
                emit(&other?);
                pending = rest;
            },
        }
    }
    Ok(())
}
