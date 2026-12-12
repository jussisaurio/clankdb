//! SELECT planning and execution.
//!
//! A SELECT is bound once into a `QueryPlan` (see `plan_select`), which
//! reads no parameter value. Each execution fills in the parameters
//! (`bind::lower`) and runs the plan. The connection keeps the plan of each
//! cached statement and runs it again while it is current.
//!
//! Single-table queries run directly on the verified kernels:
//! * the WHERE clause is narrowed to a primary-key range with the verified
//!   `scan_bounds` (proven: restricting the scan never changes a successful
//!   result, and the conjuncts the range decides are dropped);
//! * filter + project + limit is the verified `select` over leaf slices;
//! * large windows run in parallel morsels. Aggregations spanning
//!   windows carry one verified fold in scan order.
//!
//! Aggregates have order-independent semantics (SUM is exact and errors only
//! if the final result is out of range), so parallel aggregation is
//! deterministic by construction.
//!
//! Every statement gets a memory budget (`crate::mem`). The vectors it
//! fills (scan slices, filtered and projected rows, join tables, sets
//! for SELECT DISTINCT, sort scratch) are charged to it. Group tables and
//! aggregate DISTINCT sets are still unmetered. When a charge is refused the
//! statement fails with `Error::OutOfMemory`. The result rows are moved
//! into a vector outside the budget when the statement returns them.
use super::bind::*;
use super::join::{filter_rows, parse_from, run_joins, BoundTable, Consumer, FromTable};
use crate::error::{Error, Result};
use crate::mem::{push, reserve};
use crate::txn::{Scan, Txn};
use clank_exec::delivery::Delivery;
use clank_exec::{
    distinct_rows, eval_row, group_agg_leaves, group_agg_rows, keys_fit, project_morsels, row_order, select_morsels,
    sort_order, AggCall, Expr, GroupAgg, GroupFold, SelectPlan, SortKey,
};
use clank_spec::{ColDef, Metered, TableDef, Value};

use rayon::prelude::*;
use sqlparser::ast;
use std::alloc::{Allocator, Global};
use std::sync::Arc;

/// Leaves per scan morsel (a leaf holds up to 1024 rows).
const MORSEL_SLICES: usize = 8;
/// Rows per morsel for materialized inputs.
pub(crate) const MORSEL_ROWS: usize = 4096;
/// Below this many input rows, run sequentially.
pub(crate) const PAR_MIN_ROWS: usize = 32 * 1024;

#[derive(Clone, Debug, Default, PartialEq)]
pub struct QueryResult {
    pub columns: Vec<String>,
    pub rows: Vec<Vec<Value>>,
}

/// Rows charged to a statement's budget.
pub type Rows<'q> = Vec<Vec<Value>, Metered<'q>>;

/// Rows a query reads from, charged to the statement's budget `'q`.
pub enum Source<'q> {
    /// One table: the leaf slices of the scanned key range and the predicate
    /// still to apply.
    Leaves { scan: Scan<Metered<'q>>, pred: Option<Expr> },
    /// Materialized rows (already filtered).
    Rows(Rows<'q>),
}

/// Move rows built outside the budget into a vector allocated with `alloc`.
fn adopt<A: Allocator>(rows: Vec<Vec<Value>>, alloc: A) -> Result<Vec<Vec<Value>, A>> {
    let mut out = Vec::new_in(alloc);
    reserve(&mut out, rows.len())?;
    out.extend(rows);
    Ok(out)
}

/// The morsel size for `n` input items: one morsel below `PAR_MIN_ROWS`
/// rows, else `m`.
pub(crate) fn morsel_size(n: usize, rows: usize, m: usize) -> usize {
    if rows < PAR_MIN_ROWS {
        n.max(1)
    } else {
        m
    }
}

/// The same verified selector for streaming, budgeted intermediate
/// results and direct delivery to the caller.
#[inline]
pub(super) fn select_window<A: Allocator + Copy + Send + Sync>(
    scan: &Scan<Metered<'_>>,
    plan: &SelectPlan,
    alloc: A,
) -> Result<Vec<Vec<Value>, A>> {
    let slices = &scan.slices;
    let rows = slices.iter().map(|s| s.end.saturating_sub(s.start)).sum();
    let morsel = morsel_size(slices.len(), rows, MORSEL_SLICES);
    Ok(select_morsels(slices, plan, morsel, alloc)?)
}

/// Consume each projected window before advancing. LIMIT counts matching
/// rows, so an empty window does not exhaust the scan.
fn project_windows<A: Allocator + Copy + Send + Sync>(
    mut scan: Scan<Metered<'_>>,
    plan: &mut SelectPlan,
    alloc: A,
    (limit, offset): (Option<u64>, u64),
    mut emit: impl FnMut(Vec<Vec<Value>, A>, usize, usize) -> Result<()>,
) -> Result<()> {
    let mut delivery = Delivery::new(plan.limit, offset, limit);
    loop {
        let batch = select_window(&scan, plan, alloc)?;
        let window = delivery.window(batch.len());
        let (start, count) = window.slice();
        delivery = window.finish(emit(batch, start, count))?;
        plan.limit = delivery.stop();
        if plan.limit == Some(0) || !scan.advance()? {
            return Ok(());
        }
    }
}

fn collect_windows<A: Allocator + Copy + Send + Sync>(
    scan: Scan<Metered<'_>>,
    plan: &mut SelectPlan,
    alloc: A,
) -> Result<Vec<Vec<Value>, A>> {
    if !scan.more() {
        return select_window(&scan, plan, alloc);
    }
    let mut out = Vec::new_in(alloc);
    project_windows(scan, plan, alloc, (None, 0), |batch, _, _| {
        if out.is_empty() {
            out = batch;
        } else {
            out.try_reserve(batch.len()).map_err(|_| Error::OutOfMemory)?;
            out.extend(batch);
        }
        Ok(())
    })?;
    Ok(out)
}

/// Filter + project (+ limit) a source. The output is allocated with
/// `alloc`. The verified kernels split the input into morsels, run them on
/// all cores and concatenate the results in input order (`clank_exec::morsel`:
/// proven equal to the sequential spec, errors included). With a limit, a
/// scan runs sequentially and stops early.
pub fn project<'q>(src: Source<'q>, proj: Vec<Expr>, limit: Option<u64>, alloc: Metered<'q>) -> Result<Rows<'q>> {
    match src {
        Source::Leaves { scan, pred } => collect_windows(scan, &mut SelectPlan { pred, proj, limit }, alloc),
        Source::Rows(rows) => {
            // The rows that the limit keeps decide the parallelism.
            let n = limit.and_then(|l| usize::try_from(l).ok()).map_or(rows.len(), |l| l.min(rows.len()));
            let morsel = morsel_size(n, n, MORSEL_ROWS);
            Ok(project_morsels(&rows, &proj, limit, morsel, alloc)?)
        },
    }
}

// ---------------------------------------------------------------- aggregation

/// A worker cannot overlap work with itself. For state that grows with
/// cardinality, avoid replicating unmetered tables under any finite budget.
/// This bounds replication only. The prefix still needs a metered allocator.
fn aggregate_workers(rows: usize, growing: bool, unlimited: bool) -> usize {
    if rows < PAR_MIN_ROWS || (growing && !unlimited) {
        1
    } else {
        rayon::current_num_threads()
    }
}

#[test]
fn aggregate_replication_respects_enclosing_limits() {
    use crate::mem::Budget;
    let parent = std::sync::Arc::new(Budget::new(1 << 20, None));
    let unlimited = Budget::new(usize::MAX, None);
    for workers in [1, 4] {
        rayon::ThreadPoolBuilder::new().num_threads(workers).build().unwrap().install(|| {
            for rows in [PAR_MIN_ROWS, usize::MAX] {
                for budget in [Budget::new(1 << 20, None), Budget::new(usize::MAX, Some(parent.clone()))] {
                    assert_eq!(aggregate_workers(rows, true, budget.unlimited()), 1);
                    assert_eq!(aggregate_workers(rows, false, budget.unlimited()), workers);
                }
                assert_eq!(aggregate_workers(rows, true, unlimited.unlimited()), workers);
            }
        });
    }
}

/// Run an aggregation: one output row per group, `[group keys.., aggs..]`,
/// in first-occurrence order. Without GROUP BY there is exactly one output row.
///
/// Eligible sums share an exact summary (`sums::try_sums`). Otherwise
/// the rows and the error come from the verified driver
/// (`clank_exec::group`): proven equal to `group_agg_spec`, the left fold
/// over the scanned rows, for every morsel size. It checks `GroupAgg::wf`
/// (argument indices in range) at run time and refuses an ill-formed plan.
///
/// `args` are the group-key expressions, then the aggregate arguments.
fn aggregate(
    src: Source,
    args: Vec<Expr>,
    nkeys: usize,
    calls: &[AggCall],
    unlimited: bool,
) -> Result<Vec<Vec<Value>>> {
    let distinct = calls.iter().any(|call| call.distinct);
    let growing = nkeys != 0 || distinct;
    let calls = calls.to_vec();
    let out = match src {
        Source::Leaves { mut scan, pred } => {
            let q = GroupAgg { pred, args, nkeys, calls };
            let multi = scan.more();
            // The prefix already holds all earlier groups. Limit extra
            // tables to one per worker and keep a single DISTINCT set
            // per group across windows until partial state is metered.
            let morsel = |scan: &Scan<Metered<'_>>| {
                let slices = &scan.slices;
                if slices.len() <= MORSEL_SLICES {
                    return slices.len().max(1);
                }
                let rows: usize = slices.iter().map(|s| s.end.saturating_sub(s.start)).sum();
                let workers = aggregate_workers(rows, growing, unlimited);
                if workers == 1 || (multi && distinct) {
                    slices.len().max(1)
                } else {
                    slices.len().div_ceil(workers).max(MORSEL_SLICES)
                }
            };
            if let Some(rows) = super::sums::try_sums(&mut scan, &q, morsel)? {
                return Ok(rows);
            }
            if multi {
                let mut fold = GroupFold::start(q)?;
                loop {
                    fold = fold.feed(&scan.slices, morsel(&scan))?;
                    if !scan.advance()? {
                        break;
                    }
                }
                fold.finish()
            } else {
                group_agg_leaves(&scan.slices, &q, morsel(&scan))
            }
        },
        Source::Rows(rows) => {
            let q = GroupAgg { pred: None, args, nkeys, calls };
            let workers = aggregate_workers(rows.len(), growing, unlimited);
            let morsel = rows.len().div_ceil(workers).max(MORSEL_ROWS);
            group_agg_rows(&rows, &q, morsel)
        },
    };
    Ok(out?)
}

fn result_range(n: usize, limit: Option<u64>, offset: u64) -> std::ops::Range<usize> {
    let start = usize::try_from(offset).unwrap_or(usize::MAX).min(n);
    let end = limit.map_or(n, |l| start.saturating_add(usize::try_from(l).unwrap_or(usize::MAX)).min(n));
    start..end
}

/// Select the requested ranks from completed groups before projecting.
/// A direct column or literal cannot fault on a discarded row. Remap
/// ORDER BY through the projection, including any hidden columns. The
/// ordinary path sorts by group key then stably by ORDER BY, so even ties
/// at either boundary must use the full group row as the secondary order.
fn rank_groups<'a>(
    groups: &'a mut [Vec<Value>],
    proj: &[Expr],
    keys: &[SortKey],
    range: std::ops::Range<usize>,
    alloc: Metered<'_>,
) -> Result<Option<&'a [Vec<Value>]>> {
    let mut last = None;
    for expr in proj {
        match expr {
            Expr::Col(i) => last = last.max(Some(*i)),
            Expr::Lit(_) => {},
            _ => return Ok(None),
        }
    }
    if last.is_some_and(|i| groups.iter().any(|g| i >= g.len())) {
        return Ok(None);
    }
    let mut order = Vec::new_in(alloc);
    // This scratch space is optional. A long ORDER BY list on very
    // few groups can cost more than the ordinary stable sort.
    if reserve(&mut order, keys.len()).is_err() {
        return Ok(None);
    }
    for key in keys {
        let Some(Expr::Col(col)) = proj.get(key.col) else { return Ok(None) };
        order.push(SortKey { col: *col, ..*key });
    }
    if !keys_fit(&order, groups) {
        return Err(Error::Bind("internal: ORDER BY key outside the group".into()));
    }
    if range.is_empty() {
        return Ok(Some(&[]));
    }
    let cmp = |a: &Vec<Value>, b: &Vec<Value>| sort_order(&order, a, b).then_with(|| row_order(a, b));
    let prefix = if range.end < groups.len() {
        groups.select_nth_unstable_by(range.end, cmp).0 // trust-site:group.rank
    } else {
        groups
    };
    if range.start >= prefix.len() {
        return Err(Error::Bind("internal: invalid group ranks".into()));
    }
    if range.start > 0 {
        prefix.select_nth_unstable_by(range.start, cmp);
    }
    let (_, winners) = prefix.split_at_mut(range.start);
    winners.sort_unstable_by(cmp);
    Ok(Some(winners))
}

// ---------------------------------------------------------------- planning

pub fn object_name(n: &ast::ObjectName) -> Result<String> {
    match n.0.as_slice() {
        [p] => match p.as_ident() {
            Some(id) => Ok(id.value.clone()),
            None => Err(Error::Unsupported(format!("name {n}"))),
        },
        _ => Err(Error::Unsupported(format!("qualified name {n}"))),
    }
}

/// The scope of one table in FROM: shared from the catalog unless aliased.
pub fn scope_of(txn: &Txn, def: &TableDef, alias: Option<&str>) -> Arc<Scope> {
    match (alias, txn.catalog().scope(def.id)) {
        (None, Some(s)) => s.clone(),
        _ => Arc::new(table_scope(def, alias.unwrap_or(&def.name_str()))),
    }
}

pub fn table_scope(def: &TableDef, qual: &str) -> Scope {
    Scope {
        cols: def
            .cols
            .iter()
            .map(|c| {
                let display = String::from_utf8_lossy(&c.name).into_owned();
                ColInfo { qual: qual.to_ascii_lowercase(), name: display.to_ascii_lowercase(), display, ty: c.ty }
            })
            .collect(),
    }
}

/// Scan one table with a predicate, narrowing the key range first. Records
/// the scanned range as the transaction's read. The slices are allocated
/// with `alloc`.
pub fn scan_source<'q>(txn: &mut Txn, def: &TableDef, pred: Option<Expr>, alloc: Metered<'q>) -> Result<Source<'q>> {
    scan_with_window(txn, def, pred, alloc, usize::MAX)
}

fn scan_with_window<'q>(
    txn: &mut Txn,
    def: &TableDef,
    pred: Option<Expr>,
    alloc: Metered<'q>,
    pages: usize,
) -> Result<Source<'q>> {
    let (scan, pred) = txn.scan_where(def.id, pred, pages, alloc)?;
    Ok(Source::Leaves { scan, pred })
}

enum Item<'a> {
    /// (expression, output name, whether the name is an explicit alias)
    Ast(&'a ast::Expr, String, bool),
    Col(usize, String),
}

fn expand_projection<'a>(s: &'a ast::Select, scope: &Scope) -> Result<Vec<Item<'a>>> {
    let mut items = Vec::new();
    for it in &s.projection {
        match it {
            ast::SelectItem::UnnamedExpr(e) => {
                let name = match e {
                    ast::Expr::Identifier(id) => id.value.clone(),
                    ast::Expr::CompoundIdentifier(p) => p.last().map(|i| i.value.clone()).unwrap_or_default(),
                    e => e.to_string(),
                };
                items.push(Item::Ast(e, name, false));
            },
            ast::SelectItem::ExprWithAlias { expr, alias } => items.push(Item::Ast(expr, alias.value.clone(), true)),
            ast::SelectItem::Wildcard(_) => {
                if scope.cols.is_empty() {
                    return Err(Error::Bind("SELECT * with no tables specified".into()));
                }
                for (i, c) in scope.cols.iter().enumerate() {
                    items.push(Item::Col(i, c.display.clone()));
                }
            },
            ast::SelectItem::QualifiedWildcard(kind, _) => {
                let q = match kind {
                    ast::SelectItemQualifiedWildcardKind::ObjectName(n) => object_name(n)?.to_ascii_lowercase(),
                    _ => return Err(Error::Unsupported(format!("{it}"))),
                };
                let before = items.len();
                for (i, c) in scope.cols.iter().enumerate() {
                    if c.qual == q {
                        items.push(Item::Col(i, c.display.clone()));
                    }
                }
                if items.len() == before {
                    return Err(Error::Bind(format!("no such table: {q}")));
                }
            },
            other => return Err(Error::Unsupported(format!("select item {other}"))),
        }
    }
    Ok(items)
}

/// LIMIT and OFFSET, bound but not evaluated: they can hold parameters.
fn limit_exprs(q: &ast::Query) -> Result<(Option<PExpr>, Option<PExpr>)> {
    let (l, o) = match &q.limit_clause {
        None => (None, None),
        Some(ast::LimitClause::LimitOffset { limit, offset, limit_by }) => {
            if !limit_by.is_empty() {
                return Err(Error::Unsupported("LIMIT BY".into()));
            }
            (limit.as_ref(), offset.as_ref().map(|o| &o.value))
        },
        Some(ast::LimitClause::OffsetCommaLimit { offset, limit }) => (Some(limit), Some(offset)),
    };
    let scope = Scope::default();
    let b = Binder::new(&scope);
    Ok((l.map(|e| b.expr(e)).transpose()?, o.map(|e| b.expr(e)).transpose()?))
}

/// The value of a LIMIT or OFFSET expression.
fn limit_value(e: &Option<PExpr>, params: &[Value], what: &str) -> Result<Option<i64>> {
    let Some(e) = e else { return Ok(None) };
    match eval_row(&lower(e, params)?, &[])? {
        Value::Int(i) => Ok(Some(i)),
        _ => Err(Error::Bind(format!("{what} must be an integer"))),
    }
}

fn reject_select_extras(s: &ast::Select) -> Result<()> {
    let bad = s.top.is_some()
        || s.into.is_some()
        || !s.lateral_views.is_empty()
        || s.prewhere.is_some()
        || !s.connect_by.is_empty()
        || !s.cluster_by.is_empty()
        || !s.distribute_by.is_empty()
        || !s.sort_by.is_empty()
        || !s.named_window.is_empty()
        || s.qualify.is_some()
        || s.value_table_mode.is_some()
        || s.exclude.is_some();
    if bad {
        return Err(Error::Unsupported(format!("SELECT clause in: {s}")));
    }
    Ok(())
}

/// What a query runs, inside any parentheses.
enum Body<'a> {
    Select(&'a ast::Select, &'a ast::Query),
    Values(&'a ast::Values),
}

fn body(q: &ast::Query) -> Result<Body<'_>> {
    if q.with.is_some() || q.fetch.is_some() || !q.locks.is_empty() || !q.pipe_operators.is_empty() {
        return Err(Error::Unsupported(format!("query form: {q}")));
    }
    match &*q.body {
        ast::SetExpr::Select(s) => Ok(Body::Select(s, q)),
        ast::SetExpr::Values(v) => {
            if q.order_by.is_some() || q.limit_clause.is_some() {
                return Err(Error::Unsupported("ORDER BY / LIMIT on VALUES".into()));
            }
            Ok(Body::Values(v))
        },
        ast::SetExpr::Query(inner) if q.order_by.is_none() && q.limit_clause.is_none() => body(inner),
        other => Err(Error::Unsupported(format!("query form: {other}"))),
    }
}

fn values_result(v: &ast::Values, params: &[Value]) -> Result<QueryResult> {
    let rows = values_rows(v, params)?;
    let n = rows.first().map_or(0, |r| r.len());
    Ok(QueryResult { columns: (1..=n).map(|i| format!("column{i}")).collect(), rows })
}

/// Run a query, bound afresh.
pub fn run_query(txn: &mut Txn, q: &ast::Query, params: &[Value]) -> Result<QueryResult> {
    match body(q)? {
        Body::Select(s, q) => plan_select(txn, s, q)?.execute(txn, params),
        Body::Values(v) => values_result(v, params),
    }
}

fn lower_projection(es: &[PExpr], scratch: &mut Vec<Expr>, params: &[Value]) -> Result<Vec<Expr>> {
    let mut out = std::mem::take(scratch);
    out.reserve(es.len());
    for e in es {
        out.push(super::bind::lower(e, params)?);
    }
    Ok(out)
}

/// ORDER BY permits skipping the sort on a primary-key scan, but the
/// ordered query contract still observes faults beyond the output range.
/// Check after parameter substitution, before access-path selection.
fn scan_stop(
    txn: &Txn,
    ordered: bool,
    table: u32,
    pred: &Option<Expr>,
    proj: &[Expr],
    requested: Option<u64>,
) -> Option<u64> {
    requested.filter(|_| !ordered || clank_exec::join::scan_total(pred, proj, txn.scan_schema(table)))
}

/// The evaluation limit in `plan` and the output range are independent.
/// A fallible ordered scan evaluates every window and retains only the
/// requested rows. This also handles a zero LIMIT and hidden sort keys.
fn deliver(
    scan: Scan<Metered<'_>>,
    plan: &mut SelectPlan,
    bounds: (Option<u64>, u64),
    width: usize,
    alloc: Metered<'_>,
    mut visit: impl FnMut(Vec<Value>) -> Result<()>,
) -> Result<()> {
    project_windows(scan, plan, alloc, bounds, |batch, start, count| {
        for mut row in batch.into_iter().skip(start).take(count) {
            if row.len() < width {
                return Err(Error::Bind("short projection".into()));
            }
            row.truncate(width);
            visit(row)?;
        }
        Ok(())
    })
}

pub(crate) enum Visitor<'a> {
    Rows(&'a mut dyn FnMut(&[Value]) -> Result<()>),
    Refs(&'a mut dyn FnMut(&[clank_exec::ValRef<'_>]) -> Result<()>),
}

/// Borrow only within the pinned window. The evaluation limit can be
/// larger than the delivery range: ordered projections must report
/// arithmetic failures even on rows discarded by OFFSET or LIMIT.
fn deliver_refs(
    mut scan: Scan<Metered<'_>>,
    plan: &SelectPlan,
    (limit, offset): (Option<u64>, u64),
    width: usize,
    alloc: Metered<'_>,
    visit: &mut dyn FnMut(&[clank_exec::ValRef<'_>]) -> Result<()>,
) -> Result<()> {
    let mut delivery = Delivery::new(plan.limit, offset, limit);
    if delivery.stop() == Some(0) {
        return Ok(());
    }
    loop {
        {
            let mut row = Vec::new_in(alloc);
            for sl in &scan.slices {
                for i in sl.start..sl.end {
                    if plan.pred.is_some()
                        && !clank_exec::pred_exec(&plan.pred, &clank_exec::LeafRow { leaf: &sl.leaf, i })?
                    {
                        continue;
                    }
                    let window = delivery.projected(clank_exec::project_refs(&sl.leaf, i, &plan.proj, &mut row))?;
                    let result = if window.slice().1 == 0 {
                        Ok(())
                    } else {
                        visit(row.get(..width).ok_or_else(|| Error::Bind("short projection".into()))?)
                    };
                    delivery = window.finish(result)?;
                    if delivery.stop() == Some(0) {
                        return Ok(());
                    }
                }
            }
        }
        if !scan.advance()? {
            return Ok(());
        }
    }
}

/// Stream a single ordered scan. Reject blocking operators before emitting
/// any rows. No retries after delivery, even if a later page fails.
pub(crate) fn stream(
    txn: &mut Txn,
    stmts: &mut [super::Prepared],
    params: &[Value],
    built: &mut u64,
    visit: Visitor,
) -> Result<()> {
    let unsupported = || {
        Error::Unsupported(
            "streaming requires a single-table SELECT in scan order without DISTINCT or aggregation".into(),
        )
    };
    let [stmt] = stmts else { return Err(unsupported()) };
    let ast::Statement::Query(q) = &stmt.ast else { return Err(unsupported()) };
    let Ready::Select(p) = cached_plan(txn, q, &mut stmt.plan, built)? else { return Err(unsupported()) };
    let [t] = p.from.as_slice() else { return Err(unsupported()) };
    if p.distinct || p.agg.is_some() || p.having.is_some() || !(p.keys.is_empty() || p.elide_sort) {
        return Err(unsupported());
    }
    let budget = txn.query_budget();
    let alloc = budget.alloc();
    let pred = lower_opt(&p.pred, params)?;
    let proj = lower_projection(&p.proj, &mut p.scratch, params)?;
    let (limit, offset) = p.bounds(params)?;
    let requested = limit.map(|n| n.saturating_add(offset));
    let stop = scan_stop(txn, p.elide_sort, t.def.id, &pred, &proj, requested); // trust-site:limit.stream
    let (scan, pred) = txn.scan_where(t.def.id, pred, 1, alloc)?;
    let mut plan = SelectPlan { pred, proj, limit: stop };
    let result = match visit {
        Visitor::Rows(f) => deliver(scan, &mut plan, (limit, offset), p.columns.len(), alloc, |row| f(&row)),
        Visitor::Refs(f) => deliver_refs(scan, &plan, (limit, offset), p.columns.len(), alloc, f),
    };
    plan.proj.clear();
    p.scratch = plan.proj;
    result
}

/// Run a query with the plan kept in `slot`. The plan in `slot` runs if it
/// is current. Else the query is bound afresh, and the new plan replaces
/// it. `built` counts the plans built.
pub(super) fn run_cached(
    txn: &mut Txn,
    q: &ast::Query,
    slot: &mut Option<QueryPlan>,
    params: &[Value],
    built: &mut u64,
) -> Result<QueryResult> {
    match cached_plan(txn, q, slot, built)? {
        Ready::Select(p) => p.execute(txn, params),
        Ready::Values(v) => values_result(v, params),
    }
}

enum Ready<'a> {
    Select(&'a mut QueryPlan),
    Values(&'a ast::Values),
}

/// Both delivery modes validate against the transaction's catalog. Never
/// cache a snapshot, parameter value, cursor or callback.
fn cached_plan<'a>(
    txn: &Txn,
    q: &'a ast::Query,
    slot: &'a mut Option<QueryPlan>,
    built: &mut u64,
) -> Result<Ready<'a>> {
    if slot.as_ref().is_some_and(|p| !p.is_current(txn)) {
        *slot = None; // trust-site:planner.invalidate
    }
    let p = match slot {
        Some(p) => p,
        None => match body(q)? {
            Body::Select(s, q) => {
                let p = slot.insert(plan_select(txn, s, q)?);
                *built = built.saturating_add(1);
                p
            },
            Body::Values(v) => return Ok(Ready::Values(v)),
        },
    };
    Ok(Ready::Select(p))
}

/// Evaluate a VALUES list of constant rows.
pub fn values_rows(v: &ast::Values, params: &[Value]) -> Result<Vec<Vec<Value>>> {
    let scope = Scope::default();
    let b = Binder::new(&scope);
    let mut out = Vec::with_capacity(v.rows.len());
    let mut width = None;
    for r in &v.rows {
        let row = r
            .content
            .iter()
            .map(|e| match e {
                // A literal or parameter binds to `Lit(v)`, which evaluates
                // to `v`: take it directly.
                ast::Expr::Value(v) => literal_value(&v.value, params),
                e => Ok(eval_row(&b.expr_with(e, params)?, &[])?),
            })
            .collect::<Result<Vec<Value>>>()?;
        if *width.get_or_insert(row.len()) != row.len() {
            return Err(Error::Bind("all VALUES must have the same number of terms".into()));
        }
        out.push(row);
    }
    Ok(out)
}

/// A bound SELECT. It holds everything that binding decides, with each
/// parameter left as `PExpr::Param`. Binding reads no parameter value, so
/// one plan serves every execution of its statement. It stays valid while
/// each table it bound has the same definition (`is_current`). `execute`
/// fills in the parameters and runs it.
pub struct QueryPlan {
    from: Vec<BoundTable>,
    pred: Option<PExpr>,
    /// The aggregation (`None`: not an aggregate query).
    agg: Option<AggPlan>,
    having: Option<PExpr>,
    /// Over the source rows, or over the aggregation output. The first
    /// `columns.len()` are the output; the rest are hidden ORDER BY keys.
    proj: Vec<PExpr>,
    /// Reuse the outer allocation only. No parameter or row survives a run.
    scratch: Vec<Expr>,
    columns: Vec<String>,
    keys: Vec<SortKey>,
    /// ORDER BY is the primary key, ascending, of a single-table scan: the
    /// scan is already in that order.
    elide_sort: bool,
    distinct: bool,
    limit: Option<PExpr>,
    offset: Option<PExpr>,
}

/// The aggregation operator: its argument expressions (the group keys,
/// then the aggregate arguments) and its calls.
struct AggPlan {
    args: Vec<PExpr>,
    nkeys: usize,
    calls: Vec<AggCall>,
}

impl AggPlan {
    fn new(ctx: AggCtx) -> AggPlan {
        let nkeys = ctx.groups.len();
        let mut args = ctx.groups;
        let calls = ctx
            .aggs
            .into_iter()
            .map(|a| {
                let arg = a.arg.map(|e| {
                    let i = args.len();
                    args.push(e);
                    i
                });
                AggCall { f: a.func, arg, distinct: a.distinct }
            })
            .collect();
        AggPlan { args, nkeys, calls }
    }
}

/// Equal definitions. A plan bound against one is the plan that binding
/// against the other makes. The patterns name every field, so a new field
/// does not compile until it is compared here.
pub(super) fn same_def(a: &Arc<TableDef>, b: &Arc<TableDef>) -> bool {
    let TableDef { id, name, cols, pk, on, unique } = &**a;
    let same_col = |x: &ColDef, y: &ColDef| {
        let ColDef { name, ty, not_null } = x;
        *name == y.name && *ty == y.ty && *not_null == y.not_null
    };
    Arc::ptr_eq(a, b)
        || (*id == b.id
            && *name == b.name
            && *pk == b.pk
            && *on == b.on
            && *unique == b.unique
            && cols.len() == b.cols.len()
            && cols.iter().zip(&b.cols).all(|(x, y)| same_col(x, y)))
}

/// Bind the FROM tables' ON conditions, each over the tables joined so far.
/// Returns the tables and the scope of all their columns.
fn bind_from(txn: &Txn, from: Vec<FromTable<'_>>) -> Result<(Vec<BoundTable>, Arc<Scope>)> {
    let joined = from.len() > 1;
    let mut all = Scope::default();
    let mut one = None;
    let mut out = Vec::with_capacity(from.len());
    for t in from {
        let s = scope_of(txn, &t.def, t.alias.as_deref());
        if joined {
            all = all.concat(&s);
        } else {
            one = Some(s);
        }
        let on = match t.on {
            Some(on) if contains_agg(on) => return Err(Error::Bind("misuse of aggregate function in ON".into())),
            Some(on) => Some(Binder::new(&all).expr(on)?),
            None => None,
        };
        out.push(BoundTable { def: t.def, kind: t.kind, on });
    }
    Ok((out, one.unwrap_or_else(|| Arc::new(all))))
}

/// Bind a SELECT. Reads the definitions of the tables it names from `txn`,
/// and no parameter value.
fn plan_select(txn: &Txn, s: &ast::Select, q: &ast::Query) -> Result<QueryPlan> {
    reject_select_extras(s)?;
    let distinct = match &s.distinct {
        None | Some(ast::Distinct::All) => false,
        Some(ast::Distinct::Distinct) => true,
        Some(d) => return Err(Error::Unsupported(format!("{d}"))),
    };
    let (from, scope) = bind_from(txn, parse_from(txn, &s.from)?)?;
    let binder = Binder::new(&scope);
    let items = expand_projection(s, &scope)?;
    let pred = match &s.selection {
        Some(w) => {
            if contains_agg(w) {
                return Err(Error::Bind("misuse of aggregate function in WHERE".into()));
            }
            Some(binder.expr(w)?)
        },
        None => None,
    };
    let group_asts: &[ast::Expr] = match &s.group_by {
        ast::GroupByExpr::Expressions(v, mods) if mods.is_empty() => v,
        other => return Err(Error::Unsupported(format!("{other}"))),
    };
    let order_asts: &[ast::OrderByExpr] = match &q.order_by {
        None => &[],
        Some(ob) => match &ob.kind {
            ast::OrderByKind::Expressions(v) if ob.interpolate.is_none() => v,
            _ => return Err(Error::Unsupported(format!("{ob}"))),
        },
    };
    let is_agg = !group_asts.is_empty()
        || s.having.is_some()
        || items.iter().any(|i| matches!(i, Item::Ast(e, _, _) if contains_agg(e)))
        || order_asts.iter().any(|o| contains_agg(&o.expr));

    // Bind the projection, then ORDER BY keys (as projection ordinals,
    // output aliases, or extra hidden columns).
    let mut ctx = AggCtx::default();
    if is_agg {
        for g in group_asts {
            let e = match g {
                ast::Expr::Value(ast::ValueWithSpan { value: ast::Value::Number(n, _), .. }) => {
                    let i = parse_int(n)?;
                    match ordinal(i).and_then(|c| items.get(c)) {
                        Some(Item::Ast(e, _, _)) if !contains_agg(e) => binder.expr(e)?,
                        Some(Item::Col(c, _)) => PExpr::Col(*c),
                        _ => return Err(Error::Bind(format!("GROUP BY term out of range or aggregate: {i}"))),
                    }
                },
                g => {
                    if contains_agg(g) {
                        return Err(Error::Bind("aggregate functions are not allowed in GROUP BY".into()));
                    }
                    binder.expr(g)?
                },
            };
            ctx.groups.push(e);
        }
    }
    let bind_out = |e: &ast::Expr, ctx: &mut AggCtx| -> Result<PExpr> {
        if is_agg {
            binder.agg_expr(e, ctx)
        } else {
            binder.expr(e)
        }
    };
    let mut proj: Vec<PExpr> = Vec::with_capacity(items.len());
    let mut columns = Vec::with_capacity(items.len());
    for it in &items {
        match it {
            Item::Ast(e, name, _) => {
                proj.push(bind_out(e, &mut ctx)?);
                columns.push(name.clone());
            },
            Item::Col(c, name) => {
                let e = if is_agg {
                    match ctx.groups.iter().position(|g| *g == PExpr::Col(*c)) {
                        Some(i) => PExpr::Col(i),
                        None => {
                            return Err(Error::Bind(format!(
                                "column {name} must appear in GROUP BY or be used in an aggregate function"
                            )))
                        },
                    }
                } else {
                    PExpr::Col(*c)
                };
                proj.push(e);
                columns.push(name.clone());
            },
        }
    }
    let nout = proj.len();
    let mut keys = Vec::with_capacity(order_asts.len());
    for o in order_asts {
        if o.with_fill.is_some() {
            return Err(Error::Unsupported("WITH FILL".into()));
        }
        let desc = match &o.options.sort {
            None | Some(ast::OrderBySort::Asc) => false,
            Some(ast::OrderBySort::Desc) => true,
            Some(other) => return Err(Error::Unsupported(format!("ORDER BY {other:?}"))),
        };
        let nulls_first = o.options.nulls_first.unwrap_or(!desc);
        let col = match &o.expr {
            ast::Expr::Value(ast::ValueWithSpan { value: ast::Value::Number(n, _), .. }) => {
                let i = parse_int(n)?;
                match ordinal(i).filter(|&c| c < nout) {
                    Some(c) => c,
                    None => return Err(Error::Bind(format!("ORDER BY term out of range: {i}"))),
                }
            },
            e => match output_alias(&items, e) {
                Some(c) => c,
                None => {
                    let b = bind_out(e, &mut ctx)?;
                    match proj.iter().position(|p| *p == b) {
                        Some(c) => c,
                        None => {
                            let c = proj.len();
                            proj.push(b);
                            c
                        },
                    }
                },
            },
        };
        keys.push(SortKey { col, desc, nulls_first });
    }
    if distinct && proj.len() > nout {
        return Err(Error::Bind("for SELECT DISTINCT, ORDER BY expressions must appear in select list".into()));
    }
    // HAVING: a predicate over the aggregation output.
    let having = match &s.having {
        Some(h) => Some(binder.agg_expr(h, &mut ctx)?),
        None => None,
    };
    let (limit, offset) = limit_exprs(q)?;

    // ORDER BY <pk> ASC on a single-table scan is already in key order.
    let elide_sort = !is_agg
        && match (keys.as_slice(), from.as_slice()) {
            ([k], [t]) => {
                !k.desc
                    && match t.def.pk.as_slice() {
                        [pk] => usize::try_from(*pk).is_ok_and(|pk| proj.get(k.col) == Some(&PExpr::Col(pk))),
                        _ => false,
                    }
            },
            _ => false,
        };
    let agg = is_agg.then(|| AggPlan::new(ctx));
    Ok(QueryPlan {
        from,
        pred,
        agg,
        having,
        proj,
        scratch: Vec::new(),
        columns,
        keys,
        elide_sort,
        distinct,
        limit,
        offset,
    })
}

impl QueryPlan {
    fn bounds(&self, params: &[Value]) -> Result<(Option<u64>, u64)> {
        // A negative limit means no limit; a negative offset means 0.
        let limit = limit_value(&self.limit, params, "LIMIT")?.and_then(|v| u64::try_from(v).ok());
        let offset = limit_value(&self.offset, params, "OFFSET")?.map_or(0, |v| u64::try_from(v).unwrap_or(0));
        Ok((limit, offset))
    }

    /// Whether every table the plan bound has, in `txn`'s catalog, the
    /// definition the plan was bound against. Binding reads nothing else
    /// from the catalog, so binding afresh would make this same plan.
    /// The catalog has one namespace. Comparing the complete definition
    /// (including the name) also covers id reuse after a DDL rollback.
    pub fn is_current(&self, txn: &Txn) -> bool {
        self.from.iter().all(|t| txn.catalog().get(t.def.id).is_some_and(|d| same_def(d, &t.def)))
    }

    #[inline]
    fn source<'q>(
        &self,
        txn: &mut Txn,
        params: &[Value],
        pred: Option<Expr>,
        alloc: Metered<'q>,
        pushed: Option<u64>,
        consumer: &[Expr],
    ) -> Result<Source<'q>> {
        Ok(match self.from.as_slice() {
            // One empty row, filtered by `pred`.
            [] => {
                let mut one = Vec::new_in(alloc);
                push(&mut one, Vec::new())?;
                Source::Rows(filter_rows(one, &pred, alloc)?)
            },
            [t] => scan_with_window(txn, &t.def, pred, alloc, if pushed.is_some() { 1 } else { usize::MAX })?,
            from => {
                let ons = self.from.iter().map(|t| lower_opt(&t.on, params)).collect::<Result<Vec<_>>>()?;
                let unordered_count = from.len() >= 3
                    && self.agg.as_ref().is_some_and(|a| {
                        a.nkeys == 0
                            && a.args.is_empty()
                            && matches!(
                                a.calls.as_slice(),
                                [AggCall { f: AggFunc::CountStar, arg: None, distinct: false }]
                            )
                    })
                    && matches!(self.proj.as_slice(), [PExpr::Col(0)])
                    && self.columns.len() == 1
                    && self.having.is_none()
                    && self.keys.is_empty()
                    && !self.distinct
                    && self.limit.is_none()
                    && self.offset.is_none();
                Source::Rows(run_joins(
                    txn,
                    from,
                    ons,
                    pred,
                    Consumer { live: consumer, emit: None },
                    alloc,
                    unordered_count,
                )?)
            },
        })
    }

    /// Fill in `params` and run the plan.
    pub fn execute(&mut self, txn: &mut Txn, params: &[Value]) -> Result<QueryResult> {
        let budget = txn.query_budget();
        let alloc = budget.alloc();
        let pred = lower_opt(&self.pred, params)?;
        let agg_args = match &self.agg {
            Some(a) => lower_all(&a.args, params)?,
            None => Vec::new(),
        };
        let proj = lower_projection(&self.proj, &mut self.scratch, params)?;
        let having = lower_opt(&self.having, params)?;
        let (limit, offset) = self.bounds(params)?;

        let sorted = self.keys.is_empty() || self.elide_sort;
        let pushed =
            if sorted && !self.distinct && self.agg.is_none() { limit.map(|l| l.saturating_add(offset)) } else { None };
        if pushed.is_some() {
            if let [t] = self.from.as_slice() {
                let stop = scan_stop(txn, self.elide_sort, t.def.id, &pred, &proj, pushed); // trust-site:limit.collect
                                                                                            // Discard OFFSET rows per window instead of accumulating
                                                                                            // the entire prefix against the statement budget.
                if stop.is_none() || offset != 0 {
                    let (scan, pred) = txn.scan_where(t.def.id, pred, 1, alloc)?;
                    let mut plan = SelectPlan { pred, proj, limit: stop };
                    let mut kept = Vec::new_in(alloc);
                    let result = deliver(scan, &mut plan, (limit, offset), self.columns.len(), alloc, |row| {
                        push(&mut kept, row)
                    });
                    plan.proj.clear();
                    self.scratch = plan.proj;
                    result?;
                    let mut rows = Vec::new();
                    reserve(&mut rows, kept.len())?;
                    rows.extend(kept);
                    return Ok(QueryResult { columns: self.columns.clone(), rows });
                }
            }
        }
        // The metadata result replaces only the aggregate. HAVING,
        // projection, ordering and limits still run exactly as before.
        let count = match (self.from.as_slice(), &self.agg) {
            ([t], Some(a))
                if pred.is_none()
                    && a.nkeys == 0
                    && agg_args.is_empty()
                    && matches!(
                        a.calls.as_slice(),
                        [AggCall { f: AggFunc::CountStar, arg: None, distinct: false }]
                    ) =>
            {
                txn.table_count(t.def.id)? // trust-site:count.bind
            },
            _ => None,
        };
        let nproj = proj.len();
        let nout = self.columns.len();
        // A final projection that needs no trimming can return the kernel's
        // vector directly. Never bypass a finite parent budget.
        let mut rows = match &self.agg {
            None => {
                if sorted && !self.distinct && offset == 0 && nproj == nout && budget.unlimited() {
                    if let [t] = self.from.as_slice() {
                        let pages = if pushed.is_some() { 1 } else { usize::MAX };
                        let (scan, pred) = txn.scan_where(t.def.id, pred, pages, alloc)?;
                        let mut plan = SelectPlan { pred, proj, limit };
                        let rows = collect_windows(scan, &mut plan, Global)?;
                        plan.proj.clear();
                        self.scratch = plan.proj;
                        return Ok(QueryResult { columns: self.columns.clone(), rows });
                    }
                }
                let src = self.source(txn, params, pred, alloc, pushed, &proj)?;
                project(src, proj, pushed, alloc)?
            },
            Some(a) => {
                let mut groups = match count {
                    Some(n) => vec![vec![Value::Int(n)]],
                    None if self.from.len() == 2 && !budget.unlimited() => {
                        let ons = self.from.iter().map(|t| lower_opt(&t.on, params)).collect::<Result<Vec<_>>>()?;
                        // Start on first delivery. A materialized fallback
                        // retains its normal parallel aggregation policy.
                        // Remember a row error until all upstream I/O succeeds.
                        let mut fold = None;
                        let mut emit = |batch: &[Vec<Value>]| {
                            let state = fold.take().unwrap_or_else(|| {
                                GroupFold::start(GroupAgg {
                                    pred: None,
                                    args: agg_args.clone(),
                                    nkeys: a.nkeys,
                                    calls: a.calls.clone(),
                                })
                            });
                            fold = Some(state.and_then(|f| f.feed_rows(batch)));
                        };
                        let tail = run_joins(
                            txn,
                            &self.from,
                            ons,
                            pred,
                            Consumer { live: &agg_args, emit: Some(&mut emit) },
                            alloc,
                            false,
                        )?;
                        match fold {
                            Some(state) => state?.feed_rows(&tail)?.finish()?,
                            None => aggregate(Source::Rows(tail), agg_args, a.nkeys, &a.calls, false)?,
                        }
                    },
                    None => aggregate(
                        self.source(txn, params, pred, alloc, pushed, &agg_args)?,
                        agg_args,
                        a.nkeys,
                        &a.calls,
                        budget.unlimited(),
                    )?,
                };
                if a.nkeys > 0 {
                    let range = result_range(groups.len(), limit, offset);
                    if !sorted && !self.distinct && having.is_none() && limit.is_some() && range.len() < groups.len() {
                        // The fold reuses its key array, including spare slots.
                        let bytes = groups.capacity().checked_mul(size_of::<Vec<Value>>()).ok_or(Error::OutOfMemory)?;
                        let _held = budget.hold(bytes)?;
                        if let Some(winners) = rank_groups(&mut groups, &proj, &self.keys, range, alloc)? {
                            let n = winners.len();
                            let selected =
                                project_morsels(winners, &proj, None, morsel_size(n, n, MORSEL_ROWS), alloc)?;
                            let mut rows = Vec::new();
                            reserve(&mut rows, n)?;
                            rows.extend(selected.into_iter().map(|mut row| {
                                row.truncate(nout);
                                row
                            }));
                            return Ok(QueryResult { columns: self.columns.clone(), rows });
                        }
                    }
                    // Keys lead each row and are pairwise distinct.
                    groups.sort_unstable_by(|a, b| row_order(a, b));
                }
                // The fold already returns [keys..., calls...]. An identity
                // projection needs neither a second evaluation nor a copy.
                if having.is_none()
                    && sorted
                    && !self.distinct
                    && limit.is_none()
                    && offset == 0
                    && nproj == nout
                    && a.nkeys.checked_add(a.calls.len()) == Some(nout)
                    && proj.iter().enumerate().all(|(i, e)| matches!(e, Expr::Col(j) if i == *j))
                    && budget.unlimited()
                {
                    return Ok(QueryResult { columns: self.columns.clone(), rows: groups });
                }
                let groups = filter_rows(adopt(groups, alloc)?, &having, alloc)?;
                project(Source::Rows(groups), proj, None, alloc)?
            },
        };
        if self.distinct {
            rows = distinct_rows(rows, alloc)?;
        }

        if !sorted {
            // The sort takes its scratch space (at most one row handle per row)
            // from the global allocator: hold that much of the budget meanwhile.
            let scratch = rows.len().checked_mul(size_of::<Vec<Value>>()).ok_or(Error::OutOfMemory)?;
            let _held = budget.hold(scratch)?;
            // Each key's column indexes `proj`, and each row holds one value per
            // column of `proj`. The verified `keys_fit` checks that this gives
            // `sort_order` its precondition.
            if !keys_fit(&self.keys, &rows) {
                return Err(Error::Bind("internal: ORDER BY key outside the row".into()));
            }
            let cmp = |a: &Vec<Value>, b: &Vec<Value>| sort_order(&self.keys, a, b);
            if rows.len() >= PAR_MIN_ROWS {
                rows.par_sort_by(cmp);
            } else {
                rows.sort_by(cmp);
            }
        }
        let range = result_range(rows.len(), limit, offset);
        // The result belongs to the caller: move it out of the budget.
        let mut out: Vec<Vec<Value>> = Vec::new();
        reserve(&mut out, range.len())?;
        out.extend(rows.into_iter().skip(range.start).take(range.len()));
        if nproj > nout {
            for r in &mut out {
                r.truncate(nout);
            }
        }
        Ok(QueryResult { columns: self.columns.clone(), rows: out })
    }
}

/// The 0-based column of a 1-based ordinal (`None` below 1).
fn ordinal(i: i64) -> Option<usize> {
    usize::try_from(i).ok().and_then(|i| i.checked_sub(1))
}

/// The output column that ORDER BY term `e` names by its explicit alias.
fn output_alias(items: &[Item<'_>], e: &ast::Expr) -> Option<usize> {
    let ast::Expr::Identifier(id) = e else { return None };
    items.iter().position(|it| matches!(it, Item::Ast(_, n, true) if n.eq_ignore_ascii_case(&id.value)))
}
