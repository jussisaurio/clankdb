//! SQL front end: parsing, binding and statement dispatch.
//!
//! This layer is ordinary (unverified) glue. It turns SQL into calls on the
//! verified kernels: `select`/`pred_exec`/`eval_list_exec` for evaluation,
//! `scan_where` and `extract_key_range` for pushdown, and
//! `Keyed::apply_checked` (`ops_pk_ok`, `ops_valid`, `Storage::apply`) for
//! writes.
pub mod bind;
pub mod dml;
pub mod join;
pub mod query;
mod sums;

use crate::error::{Error, Result};
use crate::txn::{KeySource, Txn};
use clank_spec::Value;
pub use query::QueryResult;
use sqlparser::ast::{self, Statement};
use sqlparser::dialect::GenericDialect;
use sqlparser::parser::Parser;
use sqlparser::tokenizer::{Token, Tokenizer};

/// Parse a SQL string into statements. Anonymous `?` placeholders are
/// numbered per statement (`?1`, `?2`, ...), continuing after the largest
/// explicit `?N`/`$N` seen so far in that statement.
pub fn parse(sql: &str) -> Result<Vec<Statement>> {
    let dialect = GenericDialect {};
    let mut tokens = Tokenizer::new(&dialect, sql).tokenize_with_location().map_err(|e| Error::Parse(e.to_string()))?;
    let mut next = 1usize;
    for t in &mut tokens {
        match &mut t.token {
            Token::SemiColon => next = 1,
            Token::Placeholder(p) if p == "?" => {
                *p = format!("?{next}");
                next = next.checked_add(1).ok_or_else(|| Error::Bind("parameter number overflow".into()))?;
            },
            Token::Placeholder(p) => {
                if let Ok(n) = p.trim_start_matches(['?', '$']).parse::<usize>() {
                    next = next.max(n.checked_add(1).ok_or_else(|| Error::Bind("parameter number overflow".into()))?);
                }
            },
            _ => {},
        }
    }
    Parser::new(&dialect).with_tokens_with_locations(tokens).parse_statements().map_err(|e| Error::Parse(e.to_string()))
}

/// A parsed statement and its caches. The AST stays immutable for the
/// lifetime of the SELECT, UPDATE and VALUES bindings derived from it.
pub struct Prepared {
    ast: Statement,
    plan: Option<query::QueryPlan>,
    update: Option<Box<dml::UpdatePlan>>,
    /// The VALUES list of an INSERT, read once.
    values: Option<bind::ValuesPlan>,
}

impl Prepared {
    /// The parsed statement. Prepare a new statement to change the SQL.
    pub fn ast(&self) -> &Statement {
        &self.ast
    }

    /// A SELECT: it reads and writes nothing.
    pub fn is_query(&self) -> bool {
        matches!(self.ast, Statement::Query(_))
    }
}

/// Parse a SQL string into statements without plans.
pub fn prepare(sql: &str) -> Result<Vec<Prepared>> {
    Ok(parse(sql)?
        .into_iter()
        .map(|ast| {
            let values = match &ast {
                Statement::Insert(ast::Insert { source: Some(q), .. }) => match &*q.body {
                    ast::SetExpr::Values(v) => bind::ValuesPlan::new(v),
                    _ => None,
                },
                _ => None,
            };
            Prepared { ast, plan: None, update: None, values }
        })
        .collect())
}

/// What a statement produced.
#[derive(Debug, Clone, PartialEq)]
pub enum Output {
    Rows(QueryResult),
    Affected(u64),
    Ok,
}

/// Transaction-control statements, handled by the connection.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Control {
    Begin,
    Commit,
    Rollback,
}

pub fn control(s: &Statement) -> Result<Option<Control>> {
    Ok(match s {
        Statement::StartTransaction { .. } => Some(Control::Begin),
        Statement::Commit { chain: false, .. } => Some(Control::Commit),
        Statement::Rollback { chain: false, savepoint: None } => Some(Control::Rollback),
        Statement::Commit { .. } | Statement::Rollback { .. } => {
            return Err(Error::Unsupported(format!("{s}")));
        },
        _ => None,
    })
}

/// Execute one non-control statement inside `txn`. A SELECT runs the plan
/// kept in `p` while it is current, else binds afresh and keeps the new
/// plan; `built` counts the plans built.
pub fn exec_stmt(
    txn: &mut Txn,
    rowids: &dyn KeySource,
    p: &mut Prepared,
    params: &[Value],
    built: &mut u64,
) -> Result<Output> {
    let mut cx = dml::Ctx { txn, params, rowids };
    match &p.ast {
        Statement::Query(q) => Ok(Output::Rows(query::run_cached(cx.txn, q, &mut p.plan, params, built)?)),
        Statement::Insert(i) => Ok(Output::Affected(dml::insert(&mut cx, i, p.values.as_ref())?)),
        Statement::Update(u) => Ok(Output::Affected(dml::update_cached(&mut cx, u, &mut p.update)?)),
        Statement::Delete(d) => Ok(Output::Affected(dml::delete(&mut cx, d)?)),
        Statement::CreateTable(ct) => dml::create_table(&mut cx, ct).map(|_| Output::Ok),
        Statement::CreateIndex(ci) => dml::create_index(&mut cx, ci).map(|_| Output::Ok),
        Statement::Drop { object_type: ast::ObjectType::Table, if_exists, names, cascade: false, .. } => {
            dml::drop_tables(&mut cx, *if_exists, names).map(|_| Output::Ok)
        },
        other => Err(Error::Unsupported(format!("statement: {other}"))),
    }
}

/// Consume a one-statement transaction. No later SQL can observe it.
pub(crate) fn exec_final(
    mut txn: Txn,
    rowids: &dyn KeySource,
    p: &mut Prepared,
    params: &[Value],
    built: &mut u64,
) -> Result<(Output, crate::txn::Finished)> {
    let mut cx = dml::Ctx { txn: &mut txn, params, rowids };
    let (n, batches) = match &p.ast {
        Statement::Insert(i) => dml::insert_batches(&mut cx, i, p.values.as_ref())?,
        Statement::Update(u) => dml::update_batches(&mut cx, u, &mut p.update)?,
        Statement::Delete(d) => dml::delete_batches(&mut cx, d)?,
        _ => return Ok((exec_stmt(&mut txn, rowids, p, params, built)?, txn.finish())),
    };
    Ok((Output::Affected(n), txn.finish_dml(batches)?))
}
