//! INSERT / UPDATE / DELETE / CREATE TABLE / DROP TABLE.
//!
//! Every write statement produces a `StmtWrites` (a sorted batch per table)
//! that the transaction validates and applies with the verified
//! `Keyed::apply_checked` (each row fits the schema and holds its key in the
//! key column); a failing statement changes nothing.
//! Key uniqueness under concurrency is enforced by recording a point read
//! for every key a statement creates: two transactions creating the same key
//! cannot both commit.
use super::bind::*;
use super::query::{object_name, run_query, scan_source, scope_of, values_rows, Source};
use crate::error::{Error, Result};
use crate::txn::{RowIds, StmtWrites, Txn};
use clank_exec::{eval_list_exec, pred_exec, Expr, LeafRow};
use clank_spec::{ColDef, ColType, KeyOp, TableDef, Value};
use sqlparser::ast;
use std::collections::{BTreeMap, HashSet};

pub struct Ctx<'a> {
    pub txn: &'a mut Txn,
    pub params: &'a [Value],
    pub rowids: &'a RowIds,
}

fn type_name(v: &Value) -> &'static str {
    match v {
        Value::Null => "NULL",
        Value::Int(_) => "INTEGER",
        Value::Text(_) => "TEXT",
        Value::Bool(_) => "BOOLEAN",
    }
}

/// Fit a value to a column: strict typing, except that booleans are stored
/// in INTEGER columns as 0/1.
fn coerce(v: Value, def: &TableDef, c: usize) -> Result<Value> {
    let col = &def.cols[c];
    match (v, col.ty) {
        (Value::Null, _) => {
            if col.not_null && def.pk != Some(c as u32) {
                return Err(Error::Constraint(format!(
                    "NOT NULL constraint failed: {}.{}",
                    def.name_str(),
                    String::from_utf8_lossy(&col.name)
                )));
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
    let col = def.pk.map_or("rowid".to_string(), |c| String::from_utf8_lossy(&def.cols[c as usize].name).into_owned());
    Error::Constraint(format!("UNIQUE constraint failed: {}.{col}", def.name_str()))
}

/// Run an INSERT. `values` is the plan of its VALUES list, if it has one.
pub fn insert(cx: &mut Ctx, ins: &ast::Insert, values: Option<&ValuesPlan>) -> Result<u64> {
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
    let mut rows: Vec<(Option<i64>, Vec<Value>)> = Vec::with_capacity(input.len());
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
            if col.not_null && def.pk != Some(c as u32) && matches!(row[c], Value::Null) {
                return Err(Error::Constraint(format!(
                    "NOT NULL constraint failed: {}.{}",
                    def.name_str(),
                    String::from_utf8_lossy(&col.name)
                )));
            }
        }
        let key = match def.pk {
            Some(c) => match row[c as usize] {
                Value::Int(k) => Some(k),
                _ => None,
            },
            None => None,
        };
        if let Some(k) = key {
            max_explicit = Some(max_explicit.map_or(k, |m| m.max(k)));
        }
        rows.push((key, row));
    }

    // Allocate keys for rows without one.
    let tree = cx.txn.tree(def.id);
    let tree_max = tree.max_key()?;
    let nauto = rows.iter().filter(|(k, _)| k.is_none()).count();
    let mut next = if nauto > 0 {
        let floor = tree_max.into_iter().chain(max_explicit).max().map_or(1, |m| m as i128 + 1);
        cx.rowids.alloc(def.id, floor, nauto)?
    } else {
        0
    };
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
                k
            },
        };
        if let Some(c) = def.pk {
            row[c as usize] = Value::Int(k);
        }
        cx.txn.note_read(def.id, k, k);
        if tree_max.is_some_and(|m| k <= m) && tree.get(k)?.is_some() {
            return Err(unique_err(&def));
        }
        ascending &= batch.last().is_none_or(|p| p.key < k);
        batch.push(KeyOp { key: k, row: Some(row) });
    }
    if ascending {
        // Strictly ascending keys are distinct and already a sorted batch.
        cx.txn.apply_batches(vec![(def.id, batch)])?;
    } else {
        let mut w = StmtWrites::default();
        for op in batch {
            if w.get(def.id, op.key).is_some() {
                return Err(unique_err(&def));
            }
            w.put(def.id, op.key, op.row);
        }
        cx.txn.apply_stmt(w)?;
    }
    Ok(n)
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

fn where_pred(b: &Binder, sel: &Option<ast::Expr>, params: &[Value]) -> Result<Option<Expr>> {
    match sel {
        None => Ok(None),
        Some(e) if contains_agg(e) => Err(Error::Bind("misuse of aggregate function in WHERE".into())),
        Some(e) => Ok(Some(b.expr_with(e, params)?)),
    }
}

/// Matching rows of a single-table scan: (key, leaf row index) visitor.
fn for_each_match(src: &Source, mut f: impl FnMut(&LeafRow<'_>) -> Result<()>) -> Result<()> {
    let Source::Leaves { slices, pred, .. } = src else { unreachable!("scan_source yields leaves") };
    for s in slices {
        for i in s.start..s.end {
            let r = LeafRow { leaf: &s.leaf, i };
            if pred_exec(pred, &r)? {
                f(&r)?;
            }
        }
    }
    Ok(())
}

pub fn update(cx: &mut Ctx, u: &ast::Update) -> Result<u64> {
    if u.from.is_some() || u.returning.is_some() || u.or.is_some() || !u.order_by.is_empty() || u.limit.is_some() {
        return Err(Error::Unsupported(format!("UPDATE form: {u}")));
    }
    let (name, alias) = single_table(&u.table)?;
    let def = cx.txn.table(&name)?;
    let scope = scope_of(cx.txn, &def, alias.as_deref());
    let b = Binder::new(&scope);
    let mut targets = Vec::with_capacity(u.assignments.len());
    let mut exprs = Vec::with_capacity(u.assignments.len());
    for a in &u.assignments {
        let c = match &a.target {
            ast::AssignmentTarget::ColumnName(n) => {
                let n = match n.0.as_slice() {
                    [.., last] => last.as_ident().map(|i| i.value.clone()).unwrap_or_default(),
                    [] => String::new(),
                };
                col_index(&def, &n)?
            },
            other => return Err(Error::Unsupported(format!("assignment to {other}"))),
        };
        if targets.contains(&c) {
            return Err(Error::Bind(format!("column {} assigned twice", String::from_utf8_lossy(&def.cols[c].name))));
        }
        if contains_agg(&a.value) {
            return Err(Error::Bind("misuse of aggregate function in UPDATE".into()));
        }
        targets.push(c);
        exprs.push(b.expr_with(&a.value, cx.params)?);
    }
    let pred = where_pred(&b, &u.selection, cx.params)?;
    let budget = cx.txn.query_budget();
    let src = scan_source(cx.txn, &def, pred, budget.alloc())?;

    // Evaluate every new row against the pre-statement state.
    let mut changes: Vec<(i64, i64, Vec<Value>)> = Vec::new();
    for_each_match(&src, |r| {
        let vals = eval_list_exec(&exprs, r)?;
        let mut row = r.leaf.row(r.i)?;
        for (&c, v) in targets.iter().zip(vals) {
            row[c] = coerce(v, &def, c)?;
        }
        let old = r.leaf.key(r.i);
        let new = match def.pk {
            Some(c) => match row[c as usize] {
                Value::Int(k) => k,
                _ => {
                    return Err(Error::Constraint(format!(
                        "NOT NULL constraint failed: {}.{}",
                        def.name_str(),
                        String::from_utf8_lossy(&def.cols[c as usize].name)
                    )))
                },
            },
            None => old,
        };
        changes.push((old, new, row));
        Ok(())
    })?;
    drop(src);

    // Set semantics for key changes: the final state must have unique keys.
    let tree = cx.txn.tree(def.id);
    let mut w = StmtWrites::default();
    for (old, new, _) in &changes {
        if old != new {
            w.put(def.id, *old, None);
        }
    }
    let mut moved = Vec::new();
    for (old, new, row) in changes.iter() {
        if old == new {
            w.put(def.id, *old, Some(row.clone()));
        } else {
            moved.push((*new, row.clone()));
        }
    }
    let n = changes.len() as u64;
    drop(changes);
    for (new, row) in moved {
        cx.txn.note_read(def.id, new, new);
        let clash = match w.get(def.id, new) {
            Some(Some(_)) => true,
            Some(None) => false,
            None => tree.get(new)?.is_some(),
        };
        if clash {
            return Err(unique_err(&def));
        }
        cx.rowids.observe(def.id, new);
        w.put(def.id, new, Some(row));
    }
    cx.txn.apply_stmt(w)?;
    Ok(n)
}

pub fn delete(cx: &mut Ctx, d: &ast::Delete) -> Result<u64> {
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
    let pred = where_pred(&b, &d.selection, cx.params)?;
    let budget = cx.txn.query_budget();
    let src = scan_source(cx.txn, &def, pred, budget.alloc())?;
    let mut w = StmtWrites::default();
    let mut n = 0u64;
    for_each_match(&src, |r| {
        w.put(def.id, r.leaf.key(r.i), None);
        n += 1;
        Ok(())
    })?;
    drop(src);
    cx.txn.apply_stmt(w)?;
    Ok(n)
}

pub fn create_table(cx: &mut Ctx, ct: &ast::CreateTable) -> Result<()> {
    if ct.or_replace || ct.temporary || ct.query.is_some() || ct.like.is_some() || ct.clone.is_some() {
        return Err(Error::Unsupported(format!("CREATE TABLE form: {ct}")));
    }
    let name = object_name(&ct.name)?;
    if cx.txn.catalog.lookup(&name).is_some() {
        if ct.if_not_exists {
            return Ok(());
        }
        return Err(Error::Bind(format!("table {name} already exists")));
    }
    let mut cols = Vec::with_capacity(ct.columns.len());
    let mut pk: Option<u32> = None;
    let mut names = HashSet::new();
    let set_pk = |pk: &mut Option<u32>, i: usize| -> Result<()> {
        if pk.is_some() {
            return Err(Error::Bind(format!("table {name} has more than one primary key")));
        }
        *pk = Some(i as u32);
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
                ast::ColumnOption::PrimaryKey(_) => set_pk(&mut pk, i)?,
                other => return Err(Error::Unsupported(format!("column constraint {other}"))),
            }
        }
        cols.push(ColDef { name: c.name.value.as_bytes().to_vec(), ty, not_null });
    }
    for tc in &ct.constraints {
        match tc {
            ast::TableConstraint::PrimaryKey(p) => {
                let [ic] = p.columns.as_slice() else {
                    return Err(Error::Unsupported("composite PRIMARY KEY".into()));
                };
                let ast::Expr::Identifier(id) = &ic.column.expr else {
                    return Err(Error::Unsupported(format!("PRIMARY KEY ({})", ic.column.expr)));
                };
                let i = cols
                    .iter()
                    .position(|c: &ColDef| String::from_utf8_lossy(&c.name).eq_ignore_ascii_case(&id.value))
                    .ok_or_else(|| Error::Bind(format!("no such column: {}", id.value)))?;
                set_pk(&mut pk, i)?;
            },
            other => return Err(Error::Unsupported(format!("table constraint {other}"))),
        }
    }
    if let Some(p) = pk {
        if cols[p as usize].ty != ColType::Int {
            return Err(Error::Unsupported("only INTEGER PRIMARY KEY is supported".into()));
        }
    }
    if cols.is_empty() {
        return Err(Error::Bind("a table needs at least one column".into()));
    }
    cx.txn.create_table(TableDef { id: 0, name: name.as_bytes().to_vec(), cols, pk })
}

pub fn drop_tables(cx: &mut Ctx, if_exists: bool, names: &[ast::ObjectName]) -> Result<()> {
    let mut ids = BTreeMap::new();
    for n in names {
        let n = object_name(n)?;
        match cx.txn.catalog.lookup(&n) {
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
