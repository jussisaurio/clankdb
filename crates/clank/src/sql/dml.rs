//! INSERT / UPDATE / DELETE / CREATE TABLE / DROP TABLE.
//!
//! DML produces sorted batches. Transactions apply them privately through
//! `Keyed::apply_checked`, or validate the last unindexed statement with
//! `Keyed::accepts_batch` and let the commit lane apply it once.
//! Key uniqueness under concurrency is enforced by recording a point read
//! for every key a statement creates: two transactions creating the same key
//! cannot both commit.
use super::bind::*;
use super::query::{object_name, run_query, same_def, scan_source, scope_of, values_rows, Source};
use crate::catalog::rowid_col;
use crate::error::{Error, Result};
use crate::txn::{Batches, KeySource, StmtWrites, Txn};
use clank_exec::{eval_list_exec, pred_exec, Expr, LeafRow};
use clank_spec::{key_less, ColDef, ColType, Key, KeyDef, KeyOp, TableDef, Value};
use sqlparser::ast;
use std::collections::{BTreeMap, HashSet};
use std::sync::Arc;

pub struct Ctx<'a> {
    pub txn: &'a mut Txn,
    pub params: &'a [Value],
    pub rowids: &'a dyn KeySource,
}

fn type_name(v: &Value) -> &'static str {
    match v {
        Value::Null => "NULL",
        Value::Int(_) => "INTEGER",
        Value::Text(_) => "TEXT",
        Value::Bool(_) => "BOOLEAN",
    }
}

fn not_null_err(def: &TableDef, col: &ColDef) -> Error {
    Error::Constraint(format!("NOT NULL constraint failed: {}.{}", def.name_str(), String::from_utf8_lossy(&col.name)))
}

/// Fit a value to a column: strict typing, except that booleans are stored
/// in INTEGER columns as 0/1.
fn coerce(v: Value, def: &TableDef, c: usize) -> Result<Value> {
    let col = &def.cols[c];
    match (v, col.ty) {
        (Value::Null, _) => {
            if col.not_null && rowid_col(def) != Some(c) {
                return Err(not_null_err(def, col));
            }
            Ok(Value::Null)
        },
        (Value::Int(i), ColType::Int) => Ok(Value::Int(i)),
        (Value::Bool(b), ColType::Int) => Ok(Value::Int(b as i64)),
        (Value::Text(t), ColType::Text) => Ok(Value::Text(t)),
        (v, ty) => Err(Error::Constraint(format!(
            "cannot store {} value in {} column {}.{}",
            type_name(&v),
            if ty == ColType::Int { "INTEGER" } else { "TEXT" },
            def.name_str(),
            String::from_utf8_lossy(&col.name)
        ))),
    }
}

fn col_index(def: &TableDef, name: &str) -> Result<usize> {
    def.cols
        .iter()
        .position(|c| String::from_utf8_lossy(&c.name).eq_ignore_ascii_case(name))
        .ok_or_else(|| Error::Bind(format!("table {} has no column named {name}", def.name_str())))
}

fn unique_err(def: &TableDef) -> Error {
    let t = def.name_str();
    let cols: Vec<String> = def
        .pk
        .iter()
        .filter_map(|&p| def.cols.get(usize::try_from(p).ok()?))
        .map(|c| format!("{t}.{}", String::from_utf8_lossy(&c.name)))
        .collect();
    let cols = if cols.is_empty() { format!("{t}.rowid") } else { cols.join(", ") };
    Error::Constraint(format!("UNIQUE constraint failed: {cols}"))
}

/// The columns an index or a PRIMARY KEY lists, by position in `cols`:
/// each a plain column name, ascending, named once.
fn key_cols(cols: &[ColDef], list: &[ast::IndexColumn], what: &str) -> Result<Vec<u32>> {
    let mut out = Vec::with_capacity(list.len());
    for ic in list {
        let ast::Expr::Identifier(id) = &ic.column.expr else {
            return Err(Error::Unsupported(format!("{what} ({})", ic.column.expr)));
        };
        if !matches!(ic.column.options.sort, None | Some(ast::OrderBySort::Asc)) || ic.operator_class.is_some() {
            return Err(Error::Unsupported(format!("{what} column {}", ic.column)));
        }
        let i = cols
            .iter()
            .position(|c: &ColDef| String::from_utf8_lossy(&c.name).eq_ignore_ascii_case(&id.value))
            .ok_or_else(|| Error::Bind(format!("no such column: {}", id.value)))?;
        let i = u32::try_from(i).map_err(|_| Error::Unsupported("too many columns".into()))?;
        if out.contains(&i) {
            return Err(Error::Bind(format!("column {} named twice in {what}", id.value)));
        }
        out.push(i);
    }
    Ok(out)
}

/// How a table's rows are keyed.
enum RowKey {
    /// By a rowid: the value of the INTEGER PRIMARY KEY column, or a
    /// hidden one (`None`).
    Id(Option<usize>),
    /// By the encoding of the PRIMARY KEY columns.
    Cols(KeyDef),
}

impl RowKey {
    fn of(def: &TableDef) -> RowKey {
        match rowid_col(def) {
            Some(c) => RowKey::Id(Some(c)),
            None => match def.key_def() {
                Some(d) => RowKey::Cols(d),
                None => RowKey::Id(None),
            },
        }
    }

    /// The column of the rowid, if the row holds it.
    fn rowid(&self) -> Option<usize> {
        match self {
            RowKey::Id(c) => *c,
            RowKey::Cols(_) => None,
        }
    }

    /// The key of `row`. `None`: a rowid the row does not hold.
    fn key(&self, def: &TableDef, row: &[Value]) -> Result<Option<Key>> {
        match self {
            RowKey::Id(Some(c)) => Ok(match row.get(*c) {
                Some(Value::Int(k)) => Some(Key::int(*k)),
                _ => None,
            }),
            RowKey::Id(None) => Ok(None),
            RowKey::Cols(d) => match d.key_of(row) {
                Some(k) => Ok(Some(k)),
                None => Err(Error::Constraint(format!("NOT NULL constraint failed: {} primary key", def.name_str()))),
            },
        }
    }
}

/// Run an INSERT. `values` is the plan of its VALUES list, if it has one.
pub fn insert(cx: &mut Ctx, ins: &ast::Insert, values: Option<&ValuesPlan>) -> Result<u64> {
    let (n, batches) = insert_batches(cx, ins, values)?;
    cx.txn.apply_batches(batches)?;
    Ok(n)
}

pub(super) fn insert_batches(cx: &mut Ctx, ins: &ast::Insert, values: Option<&ValuesPlan>) -> Result<(u64, Batches)> {
    if ins.or.is_some() || ins.on.is_some() || ins.returning.is_some() || ins.overwrite || ins.table_alias.is_some() {
        return Err(Error::Unsupported(format!("INSERT form: {ins}")));
    }
    let name = match &ins.table {
        ast::TableObject::TableName(n) => object_name(n)?,
        other => return Err(Error::Unsupported(format!("INSERT INTO {other}"))),
    };
    let def = cx.txn.table(&name)?;
    let ncols = def.cols.len();
    let targets: Vec<usize> = if ins.columns.is_empty() {
        (0..ncols).collect()
    } else {
        let mut seen = HashSet::new();
        let mut t = Vec::with_capacity(ins.columns.len());
        for c in &ins.columns {
            let i = col_index(&def, &object_name(c)?)?;
            if !seen.insert(i) {
                return Err(Error::Bind(format!("column {c} specified more than once")));
            }
            t.push(i);
        }
        t
    };
    let source = ins.source.as_ref().ok_or_else(|| Error::Unsupported("INSERT without VALUES or SELECT".into()))?;
    let input = match &*source.body {
        ast::SetExpr::Values(v) if source.order_by.is_none() && source.limit_clause.is_none() => {
            match values.and_then(|p| p.rows(cx.params)) {
                Some(rows) => rows,
                None => values_rows(v, cx.params)?,
            }
        },
        _ => run_query(cx.txn, source, cx.params)?.rows,
    };

    // Build full rows; collect explicit keys. When the values name every
    // column in order, each input row becomes the stored row in place.
    let in_order = targets.len() == ncols && targets.iter().enumerate().all(|(i, &c)| i == c);
    let kind = RowKey::of(&def);
    let rowid = kind.rowid();
    let mut rows: Vec<(Option<Key>, Vec<Value>)> = Vec::with_capacity(input.len());
    let mut max_explicit: Option<i64> = None;
    for vals in input {
        if vals.len() != targets.len() {
            return Err(Error::Bind(format!(
                "table {} has {} columns but {} values were supplied",
                def.name_str(),
                targets.len(),
                vals.len()
            )));
        }
        let row = if in_order {
            let mut row = vals;
            for (c, v) in row.iter_mut().enumerate() {
                *v = coerce(std::mem::replace(v, Value::Null), &def, c)?;
            }
            row
        } else {
            let mut row = vec![Value::Null; ncols];
            for (&c, v) in targets.iter().zip(vals) {
                row[c] = coerce(v, &def, c)?;
            }
            row
        };
        for (c, col) in def.cols.iter().enumerate() {
            if col.not_null && rowid != Some(c) && matches!(row[c], Value::Null) {
                return Err(not_null_err(&def, col));
            }
        }
        let key = kind.key(&def, &row)?;
        if let (Some(k), Some(_)) = (&key, rowid) {
            if let Some(k) = k.as_int() {
                max_explicit = Some(max_explicit.map_or(k, |m| m.max(k)));
            }
        }
        rows.push((key, row));
    }

    // Allocate keys for rows without one.
    let mut keys = cx.txn.new_keys(def.id)?;
    let nauto = rows.iter().filter(|(k, _)| k.is_none()).count();
    let mut next = if nauto > 0 { keys.alloc(cx.rowids, max_explicit, nauto)? } else { 0 };
    // An explicit key is never handed out (`observe` keeps a maximum).
    if let Some(m) = max_explicit {
        cx.rowids.observe(def.id, m);
    }
    let n = rows.len() as u64;
    let mut batch: Vec<KeyOp> = Vec::with_capacity(rows.len());
    let mut ascending = true;
    for (key, mut row) in rows {
        let k = match key {
            Some(k) => k,
            None => {
                let k = next;
                next = next.wrapping_add(1);
                if let Some(v) = rowid.and_then(|c| row.get_mut(c)) {
                    *v = Value::Int(k);
                }
                Key::int(k)
            },
        };
        if keys.taken(&k)? {
            return Err(unique_err(&def));
        }
        ascending &= batch.last().is_none_or(|p: &KeyOp| key_less(&p.key, &k));
        batch.push(KeyOp { key: k, row: Some(row) });
    }
    if ascending {
        // Strictly ascending keys are distinct and already a sorted batch.
        Ok((n, vec![(def.id, batch)]))
    } else {
        let mut w = StmtWrites::default();
        for op in batch {
            if w.get(def.id, &op.key).is_some() {
                return Err(unique_err(&def));
            }
            w.put(def.id, op.key, op.row);
        }
        Ok((n, w.batches()))
    }
}

fn single_table(twj: &ast::TableWithJoins) -> Result<(String, Option<String>)> {
    if !twj.joins.is_empty() {
        return Err(Error::Unsupported("joins in UPDATE/DELETE".into()));
    }
    match &twj.relation {
        ast::TableFactor::Table { name, alias, args: None, .. } => {
            Ok((object_name(name)?, alias.as_ref().map(|a| a.name.value.clone())))
        },
        other => Err(Error::Unsupported(format!("table reference {other}"))),
    }
}

fn bind_where(b: &Binder, sel: &Option<ast::Expr>) -> Result<Option<PExpr>> {
    match sel {
        None => Ok(None),
        Some(e) if contains_agg(e) => Err(Error::Bind("misuse of aggregate function in WHERE".into())),
        Some(e) => Ok(Some(b.expr(e)?)),
    }
}

/// Matching rows of a single-table scan: (key, leaf row index) visitor.
fn for_each_match(src: Source, mut f: impl FnMut(&LeafRow<'_>) -> Result<()>) -> Result<()> {
    let Source::Leaves { mut scan, pred } = src else { unreachable!("scan_source yields leaves") };
    loop {
        for s in &scan.slices {
            for i in s.start..s.end {
                let r = LeafRow { leaf: &s.leaf, i };
                if pred_exec(&pred, &r)? {
                    f(&r)?;
                }
            }
        }
        if !scan.advance()? {
            return Ok(());
        }
    }
}

/// Only name binding and key shape depend on the target definition.
/// Parameters, access paths and index maintenance belong to the current
/// transaction, including when another connection has added an index.
pub(super) struct UpdatePlan {
    def: Arc<TableDef>,
    assignments: Vec<(usize, PExpr)>,
    pred: Option<PExpr>,
    kind: RowKey,
}

impl UpdatePlan {
    fn bind(cx: &Ctx, u: &ast::Update, def: &Arc<TableDef>, alias: Option<&str>) -> Result<(Self, Vec<Expr>)> {
        let mut exprs = Vec::with_capacity(u.assignments.len());
        let scope = scope_of(cx.txn, def, alias);
        let b = Binder::new(&scope);
        let mut assignments = Vec::with_capacity(u.assignments.len());
        for a in &u.assignments {
            let c = match &a.target {
                ast::AssignmentTarget::ColumnName(n) => {
                    let n = match n.0.as_slice() {
                        [.., last] => last.as_ident().map(|i| i.value.as_str()).unwrap_or_default(),
                        [] => "",
                    };
                    col_index(def, n)?
                },
                other => return Err(Error::Unsupported(format!("assignment to {other}"))),
            };
            if assignments.iter().any(|(i, _)| *i == c) {
                return Err(Error::Bind(format!(
                    "column {} assigned twice",
                    String::from_utf8_lossy(&def.cols[c].name)
                )));
            }
            if contains_agg(&a.value) {
                return Err(Error::Bind("misuse of aggregate function in UPDATE".into()));
            }
            let expr = b.expr(&a.value)?;
            // Lower before checking the next assignment or WHERE. An
            // earlier missing parameter must win over later bind errors.
            exprs.push(lower(&expr, cx.params)?);
            assignments.push((c, expr));
        }
        let pred = bind_where(&b, &u.selection)?;
        Ok((Self { def: def.clone(), assignments, pred, kind: RowKey::of(def) }, exprs))
    }
}

pub fn update(cx: &mut Ctx, u: &ast::Update) -> Result<u64> {
    update_cached(cx, u, &mut None)
}

pub(super) fn update_cached(cx: &mut Ctx, u: &ast::Update, cache: &mut Option<Box<UpdatePlan>>) -> Result<u64> {
    let (n, batches) = update_batches(cx, u, cache)?;
    cx.txn.apply_batches(batches)?;
    Ok(n)
}

pub(super) fn update_batches(
    cx: &mut Ctx,
    u: &ast::Update,
    cache: &mut Option<Box<UpdatePlan>>,
) -> Result<(u64, Batches)> {
    if u.from.is_some() || u.returning.is_some() || u.or.is_some() || !u.order_by.is_empty() || u.limit.is_some() {
        return Err(Error::Unsupported(format!("UPDATE form: {u}")));
    }
    let (name, alias) = single_table(&u.table)?;
    let def = cx.txn.table(&name)?;
    let (plan, exprs) = match cache {
        Some(plan) if same_def(&plan.def, &def) => {
            let mut exprs = Vec::with_capacity(plan.assignments.len());
            for (_, expr) in &plan.assignments {
                exprs.push(lower(expr, cx.params)?); // trust-site:planner.update
            }
            (plan, exprs)
        },
        _ => {
            let (plan, exprs) = UpdatePlan::bind(cx, u, &def, alias.as_deref())?;
            (cache.insert(Box::new(plan)), exprs)
        },
    };
    let UpdatePlan { assignments, pred, kind, .. } = plan.as_ref();
    let pred = lower_opt(pred, cx.params)?;
    let budget = cx.txn.query_budget();
    let src = scan_source(cx.txn, &def, pred, budget.alloc())?;

    // Evaluate every new row against the pre-statement state.
    // If no assignment can change the key, each scanned row is already
    // a final operation. Both primary and secondary scans emit ascending
    // primary keys. apply_batches verifies order and row-key agreement.
    let preserves_key = match kind {
        RowKey::Id(c) => c.is_none_or(|i| !assignments.iter().any(|(c, _)| *c == i)),
        RowKey::Cols(d) => !d.idx.iter().any(|i| assignments.iter().any(|(c, _)| c == i)),
    };
    let mut batch = Vec::new();
    let mut changes: Vec<(Key, Key, Vec<Value>)> = Vec::new();
    for_each_match(src, |r| {
        let vals = eval_list_exec(&exprs, r)?;
        let mut row = r.leaf.row(r.i)?;
        for (&(c, _), v) in assignments.iter().zip(vals) {
            row[c] = coerce(v, &def, c)?;
        }
        let old = r.leaf.key(r.i);
        if preserves_key {
            batch.push(KeyOp { key: old, row: Some(row) });
            return Ok(());
        }
        let new = match (kind.key(&def, &row)?, kind.rowid().and_then(|c| def.cols.get(c))) {
            (Some(k), _) => k,
            (None, None) => old.clone_key(),
            (None, Some(col)) => return Err(not_null_err(&def, col)),
        };
        changes.push((old, new, row));
        Ok(())
    })?;

    if preserves_key {
        let n = u64::try_from(batch.len()).map_err(|_| Error::OutOfMemory)?;
        return Ok((n, if batch.is_empty() { Vec::new() } else { vec![(def.id, batch)] }));
    }
    // Set semantics for key changes: the final state must have unique keys.
    let mut w = StmtWrites::default();
    for (old, new, _) in &changes {
        if old != new {
            w.put(def.id, old.clone_key(), None);
        }
    }
    let mut moved = Vec::new();
    let n = changes.len() as u64;
    for (old, new, row) in changes {
        if old == new {
            w.put(def.id, old, Some(row));
        } else {
            moved.push((new, row));
        }
    }
    for (new, row) in moved {
        // Each key in `w` is recorded already: the scan read it, or an
        // earlier pass of this loop did.
        let clash = match w.get(def.id, &new) {
            Some(Some(_)) => true,
            Some(None) => false,
            None => cx.txn.get(def.id, &new)?.is_some(),
        };
        if clash {
            return Err(unique_err(&def));
        }
        if let (Some(_), Some(k)) = (kind.rowid(), new.as_int()) {
            cx.rowids.observe(def.id, k);
        }
        w.put(def.id, new, Some(row));
    }
    Ok((n, w.batches()))
}

pub fn delete(cx: &mut Ctx, d: &ast::Delete) -> Result<u64> {
    let (n, batches) = delete_batches(cx, d)?;
    cx.txn.apply_batches(batches)?;
    Ok(n)
}

pub(super) fn delete_batches(cx: &mut Ctx, d: &ast::Delete) -> Result<(u64, Batches)> {
    if d.using.is_some() || d.returning.is_some() || !d.order_by.is_empty() || d.limit.is_some() || !d.tables.is_empty()
    {
        return Err(Error::Unsupported(format!("DELETE form: {d}")));
    }
    let from = match &d.from {
        ast::FromTable::WithFromKeyword(v) | ast::FromTable::WithoutKeyword(v) => v,
    };
    let [twj] = from.as_slice() else {
        return Err(Error::Unsupported("DELETE from several tables".into()));
    };
    let (name, alias) = single_table(twj)?;
    let def = cx.txn.table(&name)?;
    let scope = scope_of(cx.txn, &def, alias.as_deref());
    let b = Binder::new(&scope);
    let pred = lower_opt(&bind_where(&b, &d.selection)?, cx.params)?;
    let budget = cx.txn.query_budget();
    let src = scan_source(cx.txn, &def, pred, budget.alloc())?;
    let mut w = StmtWrites::default();
    let mut n = 0u64;
    for_each_match(src, |r| {
        w.put(def.id, r.leaf.key(r.i), None);
        n += 1;
        Ok(())
    })?;
    Ok((n, w.batches()))
}

pub fn create_table(cx: &mut Ctx, ct: &ast::CreateTable) -> Result<()> {
    if ct.or_replace || ct.temporary || ct.query.is_some() || ct.like.is_some() || ct.clone.is_some() {
        return Err(Error::Unsupported(format!("CREATE TABLE form: {ct}")));
    }
    let name = object_name(&ct.name)?;
    if cx.txn.catalog().lookup(&name).is_some() {
        if ct.if_not_exists {
            return Ok(());
        }
        return Err(Error::Bind(format!("table {name} already exists")));
    }
    let mut cols = Vec::with_capacity(ct.columns.len());
    let mut pk: Option<Vec<u32>> = None;
    let mut names = HashSet::new();
    let set_pk = |pk: &mut Option<Vec<u32>>, p: Vec<u32>| -> Result<()> {
        if pk.is_some() {
            return Err(Error::Bind(format!("table {name} has more than one primary key")));
        }
        *pk = Some(p);
        Ok(())
    };
    for (i, c) in ct.columns.iter().enumerate() {
        if !names.insert(c.name.value.to_ascii_lowercase()) {
            return Err(Error::Bind(format!("duplicate column name: {}", c.name.value)));
        }
        let ty = col_type(&c.data_type)?;
        let mut not_null = false;
        for o in &c.options {
            match &o.option {
                ast::ColumnOption::Null => {},
                ast::ColumnOption::NotNull => not_null = true,
                ast::ColumnOption::PrimaryKey(_) => {
                    let i = u32::try_from(i).map_err(|_| Error::Unsupported("too many columns".into()))?;
                    set_pk(&mut pk, vec![i])?
                },
                other => return Err(Error::Unsupported(format!("column constraint {other}"))),
            }
        }
        cols.push(ColDef { name: c.name.value.as_bytes().to_vec(), ty, not_null });
    }
    for tc in &ct.constraints {
        match tc {
            ast::TableConstraint::PrimaryKey(p) => set_pk(&mut pk, key_cols(&cols, &p.columns, "PRIMARY KEY")?)?,
            other => return Err(Error::Unsupported(format!("table constraint {other}"))),
        }
    }
    if cols.is_empty() {
        return Err(Error::Bind("a table needs at least one column".into()));
    }
    let mut def =
        TableDef { id: 0, name: name.as_bytes().to_vec(), cols, pk: pk.unwrap_or_default(), on: 0, unique: false };
    // A key column other than the rowid holds no NULL: the key is the
    // encoding of the columns' values.
    if rowid_col(&def).is_none() {
        for &p in &def.pk {
            if let Some(c) = usize::try_from(p).ok().and_then(|p| def.cols.get_mut(p)) {
                c.not_null = true;
            }
        }
    }
    cx.txn.create_table(def)
}

/// CREATE [UNIQUE] INDEX [IF NOT EXISTS] name ON table (columns): an
/// index on one or more columns, each ascending (DESIGN.md, S6).
pub fn create_index(cx: &mut Ctx, ci: &ast::CreateIndex) -> Result<()> {
    let plain = ci.using.is_none()
        && !ci.concurrently
        && !ci.r#async
        && ci.include.is_empty()
        && ci.nulls_distinct.is_none()
        && ci.with.is_empty()
        && ci.predicate.is_none()
        && ci.index_options.is_empty()
        && ci.alter_options.is_empty();
    let Some(name) = ci.name.as_ref().filter(|_| plain) else {
        return Err(Error::Unsupported(format!("CREATE INDEX form: {ci}")));
    };
    let name = object_name(name)?;
    if cx.txn.catalog().has_name(&name) {
        if ci.if_not_exists {
            return Ok(());
        }
        return Err(Error::Bind(format!("index {name} already exists")));
    }
    let table = object_name(&ci.table_name)?;
    let base = cx.txn.table(&table)?;
    let pk = key_cols(&base.cols, &ci.columns, "index")?;
    let cols = pk.iter().filter_map(|&p| usize::try_from(p).ok().and_then(|p| base.cols.get(p))).cloned().collect();
    let def = TableDef { id: 0, name: name.as_bytes().to_vec(), cols, pk, on: base.id, unique: ci.unique };
    cx.txn.create_index(def)
}

pub fn drop_tables(cx: &mut Ctx, if_exists: bool, names: &[ast::ObjectName]) -> Result<()> {
    let mut ids = BTreeMap::new();
    for n in names {
        let n = object_name(n)?;
        match cx.txn.catalog().lookup(&n) {
            Some(d) => {
                ids.insert(d.id, ());
            },
            None if if_exists => {},
            None => return Err(Error::Bind(format!("no such table: {n}"))),
        }
    }
    for id in ids.into_keys() {
        cx.txn.drop_table(id);
    }
    Ok(())
}
