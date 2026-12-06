//! SELECT execution.
//!
//! Single-table queries run directly on the verified kernels:
//! * the WHERE clause is narrowed to a primary-key range with the verified
//!   `split_key_range` (sound: restricting the scan never changes a
//!   successful result, and the conjuncts the range decides are dropped);
//! * filter + project + limit is the verified `select` over leaf slices;
//! * scans and aggregations are split into morsels (runs of leaves) and run
//!   on all cores; morsel results are combined in scan order, so the output
//!   is identical to the sequential evaluation (and so is the error, if any).
//!
//! Aggregates have order-independent semantics (SUM is exact and errors only
//! if the final result is out of range), so parallel aggregation is
//! deterministic by construction.
//!
//! Every statement gets a memory budget (`crate::mem`). The vectors it
//! fills (scan slices, filtered and projected rows, join tables, DISTINCT
//! sets, sort scratch) are charged to it; when a charge is refused the
//! statement fails with `Error::OutOfMemory`. The result rows are moved
//! into a vector outside the budget when the statement returns them.
use super::bind::*;
use super::join::{filter_rows, parse_from, run_joins};
use crate::error::{Error, Result};
use crate::mem::{push, reserve};
use crate::txn::Txn;
use clank_exec::{
    distinct_rows, eval_in, eval_list_exec, eval_row, pred_exec, scalar_agg_leaves, scalar_agg_rows, select,
    split_key_range, to_value, Acc, AggCall, EvalError, Expr, LeafRow, RowView, ScalarAgg, SelectPlan, ValuesRow,
};
use clank_spec::{Metered, TableDef, Value};
use clank_store::LeafSlice;
use rayon::prelude::*;
use sqlparser::ast;
use std::alloc::Allocator;
use std::cmp::Ordering;
use std::collections::{HashMap, HashSet};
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

/// Total order on values used for ORDER BY, MIN/MAX and group output:
/// NULL < BOOLEAN < INTEGER < TEXT; text compares bytewise (memcmp).
pub fn total_cmp(a: &Value, b: &Value) -> Ordering {
    fn rank(v: &Value) -> u8 {
        match v {
            Value::Null => 0,
            Value::Bool(_) => 1,
            Value::Int(_) => 2,
            Value::Text(_) => 3,
        }
    }
    match (a, b) {
        (Value::Bool(x), Value::Bool(y)) => x.cmp(y),
        (Value::Int(x), Value::Int(y)) => x.cmp(y),
        (Value::Text(x), Value::Text(y)) => x.cmp(y),
        _ => rank(a).cmp(&rank(b)),
    }
}

pub fn rows_cmp(a: &[Value], b: &[Value]) -> Ordering {
    for (x, y) in a.iter().zip(b) {
        let c = total_cmp(x, y);
        if c != Ordering::Equal {
            return c;
        }
    }
    a.len().cmp(&b.len())
}

/// Rows charged to a statement's budget.
pub type Rows<'q> = Vec<Vec<Value>, Metered<'q>>;

/// Rows a query reads from, charged to the statement's budget `'q`.
pub enum Source<'q> {
    /// One table: the leaf slices of the scanned key range and the predicate
    /// still to apply.
    Leaves { slices: Vec<LeafSlice, Metered<'q>>, pred: Option<Expr>, rows: usize },
    /// Materialized rows (already filtered).
    Rows(Rows<'q>),
}

/// Combine per-morsel results in scan order: the first error wins. The
/// output is allocated with `alloc`.
pub(crate) fn concat_ordered<A: Allocator, E>(
    parts: Vec<std::result::Result<Vec<Vec<Value>, A>, E>>,
    alloc: A,
) -> Result<Vec<Vec<Value>, A>>
where
    Error: From<E>,
{
    let mut out = Vec::new_in(alloc);
    reserve(&mut out, parts.iter().map(|p| p.as_ref().map_or(0, |v| v.len())).sum())?;
    for p in parts {
        out.extend(p?);
    }
    Ok(out)
}

/// Move rows built outside the budget into a vector allocated with `alloc`.
fn adopt<A: Allocator>(rows: Vec<Vec<Value>>, alloc: A) -> Result<Vec<Vec<Value>, A>> {
    let mut out = Vec::new_in(alloc);
    reserve(&mut out, rows.len())?;
    out.extend(rows);
    Ok(out)
}

/// Filter + project (+ limit) a source. The output is allocated with
/// `alloc`.
pub fn project<'q>(src: Source<'q>, proj: Vec<Expr>, limit: Option<u64>, alloc: Metered<'q>) -> Result<Rows<'q>> {
    match src {
        Source::Leaves { slices, pred, rows } => {
            let plan = SelectPlan { pred, proj, limit };
            // With a limit the sequential scan stops early; run it as is.
            if limit.is_some() || rows < PAR_MIN_ROWS || slices.len() <= MORSEL_SLICES {
                return Ok(select(&slices, &plan, alloc)?);
            }
            concat_ordered(slices.par_chunks(MORSEL_SLICES).map(|m| select(m, &plan, alloc)).collect(), alloc)
        },
        Source::Rows(rows) => {
            let n = limit.map_or(rows.len(), |l| (l.min(rows.len() as u64)) as usize);
            let rows = &rows[..n];
            let eval = |chunk: &[Vec<Value>]| -> Result<Rows<'q>> {
                let mut out = Vec::new_in(alloc);
                reserve(&mut out, chunk.len())?;
                for r in chunk {
                    push(&mut out, eval_list_exec(&proj, &ValuesRow { vals: r })?)?;
                }
                Ok(out)
            };
            if n < PAR_MIN_ROWS {
                return eval(rows);
            }
            concat_ordered(rows.par_chunks(MORSEL_ROWS).map(eval).collect(), alloc)
        },
    }
}

// ---------------------------------------------------------------- aggregation

/// State of one aggregate (in one group). A plain aggregate is the verified
/// accumulator (`clank_exec::agg`). DISTINCT also keeps the values seen and
/// passes only new ones to the accumulator; the order in which they arrive
/// does not change the result (`lemma_merge_comm`).
enum AggState {
    Plain(Acc),
    Distinct(HashSet<Value>, Acc),
}

struct AggPlan {
    /// Group-key expressions followed by aggregate arguments.
    args: Vec<Expr>,
    ngroups: usize,
    /// (function, index into `args` of its argument, distinct)
    funcs: Vec<(AggFunc, Option<usize>, bool)>,
}

impl AggPlan {
    fn new(ctx: &AggCtx) -> AggPlan {
        let mut args = ctx.groups.clone();
        let mut funcs = Vec::new();
        for a in &ctx.aggs {
            let idx = a.arg.as_ref().map(|e| {
                args.push(e.clone());
                args.len() - 1
            });
            funcs.push((a.func, idx, a.distinct));
        }
        AggPlan { args, ngroups: ctx.groups.len(), funcs }
    }

    fn init(&self) -> Vec<AggState> {
        self.funcs
            .iter()
            .map(
                |&(f, _, distinct)| {
                    if distinct {
                        AggState::Distinct(HashSet::new(), Acc::new(f))
                    } else {
                        AggState::Plain(Acc::new(f))
                    }
                },
            )
            .collect()
    }
}

/// Argument of COUNT(*), which ignores its value.
static NO_ARG: Value = Value::Null;

fn update(st: &mut AggState, v: Option<&Value>) -> std::result::Result<(), EvalError> {
    let v = v.unwrap_or(&NO_ARG);
    match st {
        AggState::Plain(a) => a.update(v),
        AggState::Distinct(seen, a) => {
            // A value already seen was accepted then, and acceptance does
            // not depend on the state (`lemma_step_err`): skipping it is
            // exact.
            if !matches!(v, Value::Null) && !seen.contains(v) {
                a.update(v)?;
                seen.insert(v.clone());
            }
            Ok(())
        },
    }
}

fn merge(a: &mut AggState, b: AggState) -> std::result::Result<(), EvalError> {
    match (a, b) {
        (AggState::Plain(x), AggState::Plain(y)) => x.merge(&y),
        (AggState::Distinct(seen, x), AggState::Distinct(other, _)) => {
            for v in other {
                if !seen.contains(&v) {
                    x.update(&v)?;
                    seen.insert(v);
                }
            }
            Ok(())
        },
        _ => unreachable!("states of one plan have the same shape"),
    }
}

fn finish(st: AggState) -> std::result::Result<Value, EvalError> {
    match st {
        AggState::Plain(a) | AggState::Distinct(_, a) => a.finish(),
    }
}

/// Partial aggregation result of one morsel.
enum Partial {
    Single(Vec<AggState>),
    Groups(HashMap<Vec<Value>, Vec<AggState>>),
}

fn agg_rows<R: RowView>(
    rows: impl Iterator<Item = R>,
    pred: &Option<Expr>,
    plan: &AggPlan,
) -> std::result::Result<Partial, EvalError> {
    let mut single = plan.init();
    let mut groups: HashMap<Vec<Value>, Vec<AggState>> = HashMap::new();
    // One argument buffer for all rows. Filling it is exactly what
    // `eval_list_exec` does (left to right, first error wins), without a
    // fresh allocation per row.
    let mut vals: Vec<Value> = Vec::with_capacity(plan.args.len());
    for r in rows {
        if !pred_exec(pred, &r)? {
            continue;
        }
        vals.clear();
        for e in &plan.args {
            vals.push(to_value(eval_in(e, &r)?));
        }
        let st = if plan.ngroups == 0 {
            &mut single
        } else {
            let key = &vals[..plan.ngroups];
            if !groups.contains_key(key) {
                groups.insert(key.to_vec(), plan.init());
            }
            groups.get_mut(key).expect("inserted above")
        };
        for (s, &(_, idx, _)) in st.iter_mut().zip(&plan.funcs) {
            update(s, idx.map(|i| &vals[i]))?;
        }
    }
    Ok(if plan.ngroups == 0 { Partial::Single(single) } else { Partial::Groups(groups) })
}

fn leaf_rows(m: &[LeafSlice]) -> impl Iterator<Item = LeafRow<'_>> {
    m.iter().flat_map(|s| (s.start..s.end).map(move |i| LeafRow { leaf: &s.leaf, i }))
}

/// Aggregation without GROUP BY or DISTINCT: the verified morsel-parallel
/// driver (`clank_exec::scalar`), proven equal to the sequential fold. Its
/// precondition `ScalarAgg::wf` (argument indices in range) holds by
/// construction in `AggPlan::new`.
fn scalar_aggregate(src: &Source, plan: &AggPlan) -> Result<Vec<Value>> {
    let calls: Vec<AggCall> = plan.funcs.iter().map(|&(f, arg, _)| AggCall { f, arg }).collect();
    debug_assert!(calls.iter().all(|c| c.arg.is_none_or(|k| k < plan.args.len())));
    let out = match src {
        Source::Leaves { slices, pred, rows } => {
            let q = ScalarAgg { pred: pred.clone(), args: plan.args.clone(), calls };
            // Small scans run as one morsel, inline.
            let morsel = if *rows < PAR_MIN_ROWS { slices.len().max(1) } else { MORSEL_SLICES };
            scalar_agg_leaves(slices, &q, morsel)
        },
        Source::Rows(rows) => {
            let q = ScalarAgg { pred: None, args: plan.args.clone(), calls };
            let morsel = if rows.len() < PAR_MIN_ROWS { rows.len().max(1) } else { MORSEL_ROWS };
            scalar_agg_rows(rows, &q, morsel)
        },
    };
    Ok(out?)
}

/// Run an aggregation: one output row per group, `[group keys.., aggs..]`,
/// ordered by group key. Without GROUP BY there is exactly one output row.
fn aggregate(src: &Source, ctx: &AggCtx) -> Result<Vec<Vec<Value>>> {
    let plan = AggPlan::new(ctx);
    if plan.ngroups == 0 && plan.funcs.iter().all(|&(_, _, distinct)| !distinct) {
        return Ok(vec![scalar_aggregate(src, &plan)?]);
    }
    let parts: Vec<std::result::Result<Partial, EvalError>> = match src {
        Source::Leaves { slices, pred, rows } => {
            if *rows < PAR_MIN_ROWS {
                vec![agg_rows(leaf_rows(slices), pred, &plan)]
            } else {
                slices.par_chunks(MORSEL_SLICES).map(|m| agg_rows(leaf_rows(m), pred, &plan)).collect()
            }
        },
        Source::Rows(rows) => {
            let it = |c: &[Vec<Value>]| agg_rows(c.iter().map(|r| ValuesRow { vals: r }), &None, &plan);
            if rows.len() < PAR_MIN_ROWS {
                vec![it(rows)]
            } else {
                rows.par_chunks(MORSEL_ROWS).map(it).collect()
            }
        },
    };
    // Merge in morsel order; the first error (in scan order) wins.
    let mut single = plan.init();
    let mut groups: HashMap<Vec<Value>, Vec<AggState>> = HashMap::new();
    for p in parts {
        match p? {
            Partial::Single(st) => {
                for (a, b) in single.iter_mut().zip(st) {
                    merge(a, b)?;
                }
            },
            Partial::Groups(g) => {
                for (k, st) in g {
                    match groups.get_mut(&k) {
                        Some(cur) => {
                            for (a, b) in cur.iter_mut().zip(st) {
                                merge(a, b)?;
                            }
                        },
                        None => {
                            groups.insert(k, st);
                        },
                    }
                }
            },
        }
    }
    let fin = |key: Vec<Value>, st: Vec<AggState>| -> Result<Vec<Value>> {
        let mut row = key;
        for s in st {
            row.push(finish(s)?);
        }
        Ok(row)
    };
    if plan.ngroups == 0 {
        return Ok(vec![fin(Vec::new(), single)?]);
    }
    let mut groups: Vec<(Vec<Value>, Vec<AggState>)> = groups.into_iter().collect();
    groups.sort_by(|a, b| rows_cmp(&a.0, &b.0));
    groups.into_iter().map(|(k, s)| fin(k, s)).collect()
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
    match (alias, txn.catalog.scope(def.id)) {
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
    // The residual drops the conjuncts the key range already decides; on
    // in-range rows it filters exactly as `pred` (`lemma_split_restrict`).
    let (lo, hi, pred) = match (pred, def.pk) {
        (Some(p), Some(k)) => split_key_range(p, k as usize),
        (p, _) => (i64::MIN, i64::MAX, p),
    };
    let slices = txn.scan(def.id, lo, hi, alloc)?;
    let rows = slices.iter().map(|s| s.end - s.start).sum();
    Ok(Source::Leaves { slices, pred, rows })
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

fn limit_value(e: &ast::Expr, params: &[Value], what: &str) -> Result<i64> {
    match eval_const(e, params)? {
        Value::Int(i) => Ok(i),
        _ => Err(Error::Bind(format!("{what} must be an integer"))),
    }
}

/// (limit, offset); a negative limit means no limit.
fn limits(q: &ast::Query, params: &[Value]) -> Result<(Option<u64>, u64)> {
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
    let limit = match l {
        Some(e) => {
            let v = limit_value(e, params, "LIMIT")?;
            if v < 0 {
                None
            } else {
                Some(v as u64)
            }
        },
        None => None,
    };
    let offset = match o {
        Some(e) => limit_value(e, params, "OFFSET")?.max(0) as u64,
        None => 0,
    };
    Ok((limit, offset))
}

struct SortKey {
    /// Index into the extended output row.
    col: usize,
    desc: bool,
    nulls_first: bool,
}

fn key_cmp(a: &Value, b: &Value, k: &SortKey) -> Ordering {
    match (matches!(a, Value::Null), matches!(b, Value::Null)) {
        (true, true) => Ordering::Equal,
        (true, false) => {
            if k.nulls_first {
                Ordering::Less
            } else {
                Ordering::Greater
            }
        },
        (false, true) => {
            if k.nulls_first {
                Ordering::Greater
            } else {
                Ordering::Less
            }
        },
        _ => {
            let c = total_cmp(a, b);
            if k.desc {
                c.reverse()
            } else {
                c
            }
        },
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

pub fn run_query(txn: &mut Txn, q: &ast::Query, params: &[Value]) -> Result<QueryResult> {
    if q.with.is_some() || q.fetch.is_some() || !q.locks.is_empty() || !q.pipe_operators.is_empty() {
        return Err(Error::Unsupported(format!("query form: {q}")));
    }
    match &*q.body {
        ast::SetExpr::Select(s) => run_select(txn, s, q, params),
        ast::SetExpr::Values(v) => {
            if q.order_by.is_some() || q.limit_clause.is_some() {
                return Err(Error::Unsupported("ORDER BY / LIMIT on VALUES".into()));
            }
            let rows = values_rows(v, params)?;
            let n = rows.first().map_or(0, |r| r.len());
            Ok(QueryResult { columns: (1..=n).map(|i| format!("column{i}")).collect(), rows })
        },
        ast::SetExpr::Query(inner) if q.order_by.is_none() && q.limit_clause.is_none() => run_query(txn, inner, params),
        other => Err(Error::Unsupported(format!("query form: {other}"))),
    }
}

/// Evaluate a VALUES list of constant rows.
pub fn values_rows(v: &ast::Values, params: &[Value]) -> Result<Vec<Vec<Value>>> {
    let scope = Scope::default();
    let b = Binder::new(&scope, params);
    let mut out = Vec::with_capacity(v.rows.len());
    let mut width = None;
    for r in &v.rows {
        let row = r
            .content
            .iter()
            .map(|e| match e {
                // A literal or parameter binds to `Lit(v)`, which evaluates
                // to `v`: take it directly.
                ast::Expr::Value(v) => b.literal(&v.value),
                e => Ok(eval_row(&b.expr(e)?, &[])?),
            })
            .collect::<Result<Vec<Value>>>()?;
        if *width.get_or_insert(row.len()) != row.len() {
            return Err(Error::Bind("all VALUES must have the same number of terms".into()));
        }
        out.push(row);
    }
    Ok(out)
}

fn run_select(txn: &mut Txn, s: &ast::Select, q: &ast::Query, params: &[Value]) -> Result<QueryResult> {
    reject_select_extras(s)?;
    let budget = txn.query_budget();
    let alloc = budget.alloc();
    let distinct = match &s.distinct {
        None | Some(ast::Distinct::All) => false,
        Some(ast::Distinct::Distinct) => true,
        Some(d) => return Err(Error::Unsupported(format!("{d}"))),
    };
    let from = parse_from(txn, &s.from)?;
    let scopes: Vec<Arc<Scope>> = from.iter().map(|t| scope_of(txn, &t.def, t.alias.as_deref())).collect();
    let scope = match scopes.as_slice() {
        [] => Arc::new(Scope::default()),
        [one] => one.clone(),
        [first, rest @ ..] => Arc::new(rest.iter().fold((**first).clone(), |acc, s| acc.concat(s))),
    };
    let table = match from.as_slice() {
        [one] => Some(one),
        _ => None,
    };
    let binder = Binder::new(&scope, params);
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
                    match items.get((i as usize).wrapping_sub(1)) {
                        Some(Item::Ast(e, _, _)) if !contains_agg(e) => binder.expr(e)?,
                        Some(Item::Col(c, _)) => Expr::Col(*c),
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
    let bind_out = |e: &ast::Expr, ctx: &mut AggCtx| -> Result<Expr> {
        if is_agg {
            binder.agg_expr(e, ctx)
        } else {
            binder.expr(e)
        }
    };
    let mut proj: Vec<Expr> = Vec::with_capacity(items.len());
    let mut columns = Vec::with_capacity(items.len());
    for it in &items {
        match it {
            Item::Ast(e, name, _) => {
                proj.push(bind_out(e, &mut ctx)?);
                columns.push(name.clone());
            },
            Item::Col(c, name) => {
                let e = if is_agg {
                    match ctx.groups.iter().position(|g| expr_eq(g, &Expr::Col(*c))) {
                        Some(i) => Expr::Col(i),
                        None => {
                            return Err(Error::Bind(format!(
                                "column {name} must appear in GROUP BY or be used in an aggregate function"
                            )))
                        },
                    }
                } else {
                    Expr::Col(*c)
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
                if i < 1 || i as usize > nout {
                    return Err(Error::Bind(format!("ORDER BY term out of range: {i}")));
                }
                i as usize - 1
            },
            ast::Expr::Identifier(id) if alias_pos(&items, &id.value).is_some() => {
                alias_pos(&items, &id.value).unwrap()
            },
            e => {
                let b = bind_out(e, &mut ctx)?;
                match proj.iter().position(|p| expr_eq(p, &b)) {
                    Some(i) => i,
                    None => {
                        proj.push(b);
                        proj.len() - 1
                    },
                }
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
    let (limit, offset) = limits(q, params)?;

    // Source.
    let src = match from.len() {
        1 => scan_source(txn, &from[0].def, pred, alloc)?,
        n if n > 1 => Source::Rows(run_joins(txn, &from, &scopes, pred, params, alloc)?),
        _ => {
            let keep = match &pred {
                None => true,
                Some(p) => pred_exec(&Some(p.clone()), &ValuesRow { vals: &[] })?,
            };
            let mut one = Vec::new_in(alloc);
            if keep {
                push(&mut one, Vec::new())?;
            }
            Source::Rows(one)
        },
    };

    // ORDER BY <pk> ASC on a single-table scan is already in key order.
    let elide_sort = !is_agg
        && keys.len() == 1
        && !keys[0].desc
        && table.is_some_and(|t| t.def.pk.is_some_and(|pk| expr_eq(&proj[keys[0].col], &Expr::Col(pk as usize))));
    let sorted = keys.is_empty() || elide_sort;

    let nproj = proj.len();
    let mut rows = if is_agg {
        let groups = filter_rows(adopt(aggregate(&src, &ctx)?, alloc)?, &having, alloc)?;
        project(Source::Rows(groups), proj, None, alloc)?
    } else {
        let pushed = if sorted && !distinct { limit.map(|l| l.saturating_add(offset)) } else { None };
        project(src, proj, pushed, alloc)?
    };
    if distinct {
        rows = distinct_rows(rows, alloc)?;
    }

    if !sorted {
        // The sort takes its scratch space (at most one row handle per row)
        // from the global allocator: hold that much of the budget meanwhile.
        let scratch = rows.len().checked_mul(size_of::<Vec<Value>>()).ok_or(Error::OutOfMemory)?;
        let _held = budget.hold(scratch)?;
        let cmp = |a: &Vec<Value>, b: &Vec<Value>| {
            for k in &keys {
                let c = key_cmp(&a[k.col], &b[k.col], k);
                if c != Ordering::Equal {
                    return c;
                }
            }
            Ordering::Equal
        };
        if rows.len() >= PAR_MIN_ROWS {
            rows.par_sort_by(cmp);
        } else {
            rows.sort_by(cmp);
        }
    }
    let start = (offset as usize).min(rows.len());
    let end = limit.map_or(rows.len(), |l| start.saturating_add(l as usize).min(rows.len()));
    // The result belongs to the caller: move it out of the budget.
    let mut out: Vec<Vec<Value>> = Vec::new();
    reserve(&mut out, end.saturating_sub(start))?;
    out.extend(rows.into_iter().skip(start).take(end.saturating_sub(start)));
    if nproj > nout {
        for r in &mut out {
            r.truncate(nout);
        }
    }
    Ok(QueryResult { columns, rows: out })
}

/// Position of the output column with explicit alias `name`.
fn alias_pos(items: &[Item<'_>], name: &str) -> Option<usize> {
    items.iter().position(|it| matches!(it, Item::Ast(_, n, true) if n.eq_ignore_ascii_case(name)))
}
