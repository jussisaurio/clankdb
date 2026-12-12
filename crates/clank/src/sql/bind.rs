//! Name resolution and lowering of SQL expressions onto the verified
//! expression language (`clank_exec::Expr`). Everything the evaluator can
//! express is lowered exactly (BETWEEN and IN become their textbook
//! definitions); everything else is rejected, never approximated.
//!
//! Binding reads no parameter value. It makes a `PExpr`, which keeps each
//! parameter as a `Param` node, so one binding serves every parameter list.
//! `lower` puts the values in and makes the `Expr` the kernels run. It is
//! the only reader of parameter values.
use crate::error::{Error, Result};
use clank_exec::{BinOp, Expr, UnOp};
use clank_spec::{ColType, Value};
use sqlparser::ast;

#[derive(Clone, Debug)]
pub struct ColInfo {
    /// Table name or alias (lowercase).
    pub qual: String,
    /// Column name (lowercase).
    pub name: String,
    /// Column name as declared.
    pub display: String,
    pub ty: ColType,
}

#[derive(Clone, Debug, Default)]
pub struct Scope {
    pub cols: Vec<ColInfo>,
}

impl Scope {
    pub fn resolve(&self, qual: Option<&str>, name: &str) -> Result<usize> {
        // `ColInfo` names are stored lowercase: compare case-insensitively
        // without allocating.
        let mut hit = None;
        for (i, c) in self.cols.iter().enumerate() {
            if c.name.eq_ignore_ascii_case(name) && qual.is_none_or(|q| c.qual.eq_ignore_ascii_case(q)) {
                if hit.is_some() {
                    return Err(Error::Bind(format!("ambiguous column name: {}", name.to_ascii_lowercase())));
                }
                hit = Some(i);
            }
        }
        hit.ok_or_else(|| {
            let name = name.to_ascii_lowercase();
            match qual {
                Some(q) => Error::Bind(format!("no such column: {}.{name}", q.to_ascii_lowercase())),
                None => Error::Bind(format!("no such column: {name}")),
            }
        })
    }

    pub fn concat(&self, other: &Scope) -> Scope {
        let mut cols = self.cols.clone();
        cols.extend(other.cols.iter().cloned());
        Scope { cols }
    }
}

/// Aggregate functions: the verified kernel's `AggFn`.
pub use clank_exec::AggFn as AggFunc;

/// A bound expression whose parameters are not yet filled in.
///
/// Equality is structural. A parameter equals only the same parameter, not
/// a literal or another parameter with the same value. So every decision
/// that binding makes by comparing expressions (ORDER BY or GROUP BY terms
/// against the select list, merging equal aggregates) is the same for all
/// parameter values. (`?2` and `$2` are the same value but different
/// texts, so they compare unequal. That only makes binding stricter.)
#[derive(Clone, Debug, PartialEq)]
pub enum PExpr {
    Col(usize),
    Lit(Value),
    /// A parameter: its 1-based number and its text (`?2`, `$2`).
    Param(usize, Box<str>),
    Unary(UnOp, Box<PExpr>),
    Binary(BinOp, Box<PExpr>, Box<PExpr>),
}

/// Fill in the parameters: each `Param` becomes the literal of its value.
/// The only error is a parameter without a value.
pub fn lower(e: &PExpr, params: &[Value]) -> Result<Expr> {
    Ok(match e {
        PExpr::Col(i) => Expr::Col(*i),
        PExpr::Lit(v) => Expr::Lit(v.clone()),
        PExpr::Param(n, text) => Expr::Lit(param(*n, text, params)?),
        PExpr::Unary(op, x) => Expr::Unary(*op, Box::new(lower(x, params)?)),
        PExpr::Binary(op, a, b) => Expr::Binary(*op, Box::new(lower(a, params)?), Box::new(lower(b, params)?)),
    })
}

pub fn lower_opt(e: &Option<PExpr>, params: &[Value]) -> Result<Option<Expr>> {
    e.as_ref().map(|e| lower(e, params)).transpose()
}

pub fn lower_all(es: &[PExpr], params: &[Value]) -> Result<Vec<Expr>> {
    es.iter().map(|e| lower(e, params)).collect()
}

/// The value of parameter `n` (1-based), whose text is `text`.
fn param(n: usize, text: &str, params: &[Value]) -> Result<Value> {
    n.checked_sub(1)
        .and_then(|i| params.get(i))
        .cloned()
        .ok_or_else(|| Error::Bind(format!("missing value for parameter {text}")))
}

/// The number of a placeholder (`?N` or `$N`).
fn param_number(p: &str) -> Result<usize> {
    p.trim_start_matches(['?', '$']).parse().map_err(|_| Error::Bind(format!("bad parameter {p}")))
}

#[derive(Clone, Debug)]
pub struct AggSpec {
    pub func: AggFunc,
    pub arg: Option<PExpr>,
    pub distinct: bool,
}

/// Aggregation context: the output row of the aggregation operator is
/// `[group keys..., aggregate results...]`.
#[derive(Default)]
pub struct AggCtx {
    pub groups: Vec<PExpr>,
    pub aggs: Vec<AggSpec>,
}

impl AggCtx {
    fn register(&mut self, spec: AggSpec) -> PExpr {
        let same = |a: &AggSpec| a.func == spec.func && a.distinct == spec.distinct && a.arg == spec.arg;
        let i = match self.aggs.iter().position(same) {
            Some(i) => i,
            None => {
                let i = self.aggs.len();
                self.aggs.push(spec);
                i
            },
        };
        PExpr::Col(self.groups.len().saturating_add(i))
    }
}

pub fn has_col(e: &PExpr) -> bool {
    match e {
        PExpr::Col(_) => true,
        PExpr::Lit(_) | PExpr::Param(..) => false,
        PExpr::Unary(_, x) => has_col(x),
        PExpr::Binary(_, a, b) => has_col(a) || has_col(b),
    }
}

/// Inclusive column extent, or None for a constant expression.
pub fn column_span(e: &Expr) -> Option<(usize, usize)> {
    match e {
        Expr::Col(i) => Some((*i, *i)),
        Expr::Lit(_) => None,
        Expr::Unary(_, x) => column_span(x),
        Expr::Binary(_, a, b) => match (column_span(a), column_span(b)) {
            (Some((l, h)), Some((x, y))) => Some((l.min(x), h.max(y))),
            (span, None) | (None, span) => span,
        },
    }
}

/// Rewrite column indexes.
pub fn remap(e: &Expr, f: &dyn Fn(usize) -> usize) -> Expr {
    match e {
        Expr::Col(i) => Expr::Col(f(*i)),
        Expr::Lit(v) => Expr::Lit(v.clone()),
        Expr::Unary(op, x) => Expr::Unary(*op, Box::new(remap(x, f))),
        Expr::Binary(op, a, b) => Expr::Binary(*op, Box::new(remap(a, f)), Box::new(remap(b, f))),
    }
}

pub fn and_all(mut v: Vec<Expr>) -> Option<Expr> {
    let mut acc = if v.is_empty() { return None } else { v.remove(0) };
    for e in v {
        acc = Expr::Binary(BinOp::And, Box::new(acc), Box::new(e));
    }
    Some(acc)
}

/// Split a predicate into its top-level conjuncts.
pub fn conjuncts(e: Expr, out: &mut Vec<Expr>) {
    match e {
        Expr::Binary(BinOp::And, a, b) => {
            conjuncts(*a, out);
            conjuncts(*b, out);
        },
        e => out.push(e),
    }
}

fn bin(op: BinOp, a: PExpr, b: PExpr) -> PExpr {
    PExpr::Binary(op, Box::new(a), Box::new(b))
}

pub struct Binder<'a> {
    pub scope: &'a Scope,
}

fn agg_func(f: &ast::Function) -> Option<AggFunc> {
    if f.name.0.len() != 1 {
        return None;
    }
    let n = &f.name.0[0].as_ident()?.value;
    [("count", AggFunc::Count), ("sum", AggFunc::Sum), ("min", AggFunc::Min), ("max", AggFunc::Max)]
        .into_iter()
        .find(|(k, _)| n.eq_ignore_ascii_case(k))
        .map(|(_, f)| f)
}

/// Does the AST contain an aggregate call?
pub fn contains_agg(e: &ast::Expr) -> bool {
    use ast::Expr as A;
    match e {
        A::Function(f) => agg_func(f).is_some(),
        A::Nested(x) | A::IsNull(x) | A::IsNotNull(x) | A::IsTrue(x) | A::IsFalse(x) => contains_agg(x),
        A::UnaryOp { expr, .. } => contains_agg(expr),
        A::BinaryOp { left, right, .. } => contains_agg(left) || contains_agg(right),
        A::Between { expr, low, high, .. } => contains_agg(expr) || contains_agg(low) || contains_agg(high),
        A::In { expr, target: ast::InTarget::List(l), .. } => contains_agg(expr) || l.iter().any(contains_agg),
        _ => false,
    }
}

pub fn parse_int(s: &str) -> Result<i64> {
    s.parse::<i64>().map_err(|_| {
        if s.contains(['.', 'e', 'E']) {
            Error::Unsupported(format!("non-integer numeric literal {s}"))
        } else {
            Error::Bind(format!("integer literal out of range: {s}"))
        }
    })
}

/// The value of a constant literal (not a parameter).
fn const_value(v: &ast::Value) -> Result<Value> {
    use ast::Value as V;
    Ok(match v {
        V::Number(s, _) => Value::Int(parse_int(s)?),
        V::SingleQuotedString(s) => Value::Text(s.as_bytes().to_vec()),
        V::Boolean(b) => Value::Bool(*b),
        V::Null => Value::Null,
        other => return Err(Error::Unsupported(format!("literal {other}"))),
    })
}

/// Bind a literal or parameter.
pub fn literal(v: &ast::Value) -> Result<PExpr> {
    match v {
        ast::Value::Placeholder(p) => Ok(PExpr::Param(param_number(p)?, p.as_str().into())),
        v => Ok(PExpr::Lit(const_value(v)?)),
    }
}

/// The value of a literal or parameter: `lower(literal(v))` without the
/// intermediate expression.
pub fn literal_value(v: &ast::Value, params: &[Value]) -> Result<Value> {
    match v {
        ast::Value::Placeholder(p) => param(param_number(p)?, p, params),
        v => const_value(v),
    }
}

/// A VALUES list of literals and parameters, read once per prepared
/// statement, so that each run fills in the parameters without walking the
/// syntax tree. It gives the rows that `literal_value` gives for each term.
pub struct ValuesPlan {
    width: usize,
    /// The terms of every row, row after row.
    terms: Vec<Term>,
}

enum Term {
    /// The parameter at this index of `params`.
    Param(usize),
    Const(Value),
}

impl ValuesPlan {
    /// The plan of `v`, if its rows have one width and every term is a
    /// literal or a parameter. Any other list runs through the binder.
    pub fn new(v: &ast::Values) -> Option<ValuesPlan> {
        let width = v.rows.first()?.content.len();
        if width == 0 {
            return None;
        }
        let mut terms = Vec::with_capacity(v.rows.len().saturating_mul(width));
        for r in &v.rows {
            if r.content.len() != width {
                return None;
            }
            for e in &r.content {
                let ast::Expr::Value(x) = e else { return None };
                terms.push(match &x.value {
                    ast::Value::Placeholder(p) => Term::Param(param_number(p).ok()?.checked_sub(1)?),
                    other => Term::Const(const_value(other).ok()?),
                });
            }
        }
        Some(ValuesPlan { width, terms })
    }

    /// The rows with `params` filled in, or `None` if a parameter is
    /// missing (the binder then reports it).
    pub fn rows(&self, params: &[Value]) -> Option<Vec<Vec<Value>>> {
        let mut out = Vec::with_capacity(self.terms.len().checked_div(self.width).unwrap_or(0));
        for terms in self.terms.chunks(self.width) {
            let mut row = Vec::with_capacity(self.width);
            for t in terms {
                row.push(match t {
                    Term::Param(i) => params.get(*i)?.clone(),
                    Term::Const(v) => v.clone(),
                });
            }
            out.push(row);
        }
        Some(out)
    }
}

impl<'a> Binder<'a> {
    pub fn new(scope: &'a Scope) -> Self {
        Binder { scope }
    }

    /// Bind a scalar expression (no aggregates).
    pub fn expr(&self, e: &ast::Expr) -> Result<PExpr> {
        self.bind(e, None)
    }

    /// Bind a scalar expression and fill in `params` (for statements that
    /// run once).
    pub fn expr_with(&self, e: &ast::Expr, params: &[Value]) -> Result<Expr> {
        lower(&self.expr(e)?, params)
    }

    /// Bind an expression over the output of aggregation.
    pub fn agg_expr(&self, e: &ast::Expr, ctx: &mut AggCtx) -> Result<PExpr> {
        self.bind(e, Some(ctx))
    }

    fn bind(&self, e: &ast::Expr, mut ctx: Option<&mut AggCtx>) -> Result<PExpr> {
        use ast::Expr as A;
        if let Some(c) = ctx.as_deref_mut() {
            if let A::Function(f) = e {
                if let Some(func) = agg_func(f) {
                    return self.aggregate(f, func, c);
                }
            }
            if !contains_agg(e) {
                let pe = self.bind(e, None)?;
                if let Some(i) = c.groups.iter().position(|g| *g == pe) {
                    return Ok(PExpr::Col(i));
                }
                if !has_col(&pe) {
                    return Ok(pe);
                }
                if matches!(e, A::Identifier(_) | A::CompoundIdentifier(_)) {
                    return Err(Error::Bind(format!(
                        "column {e} must appear in GROUP BY or be used in an aggregate function"
                    )));
                }
            }
        }
        Ok(match e {
            A::Identifier(id) => PExpr::Col(self.scope.resolve(None, &id.value)?),
            A::CompoundIdentifier(parts) => match parts.as_slice() {
                [t, c] => PExpr::Col(self.scope.resolve(Some(&t.value), &c.value)?),
                _ => return Err(Error::Unsupported(format!("qualified name {e}"))),
            },
            A::Nested(x) => self.bind(x, ctx)?,
            A::Value(v) => literal(&v.value)?,
            A::IsNull(x) => PExpr::Unary(UnOp::IsNull, Box::new(self.bind(x, ctx)?)),
            A::IsNotNull(x) => PExpr::Unary(UnOp::IsNotNull, Box::new(self.bind(x, ctx)?)),
            A::UnaryOp { op, expr } => match op {
                ast::UnaryOperator::Plus => self.bind(expr, ctx)?,
                ast::UnaryOperator::Not => PExpr::Unary(UnOp::Not, Box::new(self.bind(expr, ctx)?)),
                ast::UnaryOperator::Minus => {
                    // Fold negative literals so that i64::MIN is expressible.
                    if let A::Value(ast::ValueWithSpan { value: ast::Value::Number(s, _), .. }) = &**expr {
                        PExpr::Lit(Value::Int(parse_int(&format!("-{s}"))?))
                    } else {
                        PExpr::Unary(UnOp::Neg, Box::new(self.bind(expr, ctx)?))
                    }
                },
                other => return Err(Error::Unsupported(format!("operator {other}"))),
            },
            A::BinaryOp { left, op, right } => {
                use ast::BinaryOperator as B;
                let op = match op {
                    B::Plus => BinOp::Add,
                    B::Minus => BinOp::Sub,
                    B::Multiply => BinOp::Mul,
                    B::Divide => BinOp::Div,
                    B::Modulo => BinOp::Rem,
                    B::Eq => BinOp::Eq,
                    B::NotEq => BinOp::Ne,
                    B::Lt => BinOp::Lt,
                    B::LtEq => BinOp::Le,
                    B::Gt => BinOp::Gt,
                    B::GtEq => BinOp::Ge,
                    B::And => BinOp::And,
                    B::Or => BinOp::Or,
                    B::StringConcat => BinOp::Concat,
                    other => return Err(Error::Unsupported(format!("operator {other}"))),
                };
                let l = self.bind(left, ctx.as_deref_mut())?;
                let r = self.bind(right, ctx)?;
                bin(op, l, r)
            },
            A::Between { expr, negated, low, high } => {
                let x = self.bind(expr, ctx.as_deref_mut())?;
                let lo = self.bind(low, ctx.as_deref_mut())?;
                let hi = self.bind(high, ctx)?;
                let b = bin(BinOp::And, bin(BinOp::Ge, x.clone(), lo), bin(BinOp::Le, x, hi));
                if *negated {
                    PExpr::Unary(UnOp::Not, Box::new(b))
                } else {
                    b
                }
            },
            A::In { expr, target: ast::InTarget::List(list), negated, .. } => {
                let x = self.bind(expr, ctx.as_deref_mut())?;
                let mut acc: Option<PExpr> = None;
                for item in list {
                    let eq = bin(BinOp::Eq, x.clone(), self.bind(item, ctx.as_deref_mut())?);
                    acc = Some(match acc {
                        None => eq,
                        Some(a) => bin(BinOp::Or, a, eq),
                    });
                }
                let b = acc.unwrap_or(PExpr::Lit(Value::Bool(false)));
                if *negated {
                    PExpr::Unary(UnOp::Not, Box::new(b))
                } else {
                    b
                }
            },
            A::Function(f) if agg_func(f).is_some() => {
                return Err(Error::Bind(format!("aggregate function not allowed here: {e}")));
            },
            other => return Err(Error::Unsupported(format!("expression {other}"))),
        })
    }

    fn aggregate(&self, f: &ast::Function, func: AggFunc, ctx: &mut AggCtx) -> Result<PExpr> {
        let ast::FunctionArguments::List(list) = &f.args else {
            return Err(Error::Bind(format!("{f}: expected one argument")));
        };
        if f.filter.is_some() || f.over.is_some() || !list.clauses.is_empty() {
            return Err(Error::Unsupported(format!("{f}")));
        }
        let distinct = matches!(list.duplicate_treatment, Some(ast::DuplicateTreatment::Distinct));
        let [arg] = list.args.as_slice() else {
            return Err(Error::Bind(format!("{f}: expected one argument")));
        };
        let spec = match arg {
            ast::FunctionArg::Unnamed(ast::FunctionArgExpr::Wildcard) if func == AggFunc::Count && !distinct => {
                AggSpec { func: AggFunc::CountStar, arg: None, distinct: false }
            },
            ast::FunctionArg::Unnamed(ast::FunctionArgExpr::Expr(x)) => {
                if contains_agg(x) {
                    return Err(Error::Bind("nested aggregate functions".into()));
                }
                AggSpec { func, arg: Some(self.expr(x)?), distinct }
            },
            _ => return Err(Error::Unsupported(format!("{f}"))),
        };
        Ok(ctx.register(spec))
    }
}

pub fn col_type(dt: &ast::DataType) -> Result<ColType> {
    use ast::DataType as D;
    Ok(match dt {
        D::Int(_) | D::Integer(_) | D::BigInt(_) | D::SmallInt(_) | D::TinyInt(_) | D::Int8(_) | D::Int64 => {
            ColType::Int
        },
        D::Text
        | D::Varchar(_)
        | D::Char(_)
        | D::Character(_)
        | D::CharacterVarying(_)
        | D::String(_)
        | D::Nvarchar(_) => ColType::Text,
        other => return Err(Error::Unsupported(format!("column type {other} (supported: INTEGER, TEXT)"))),
    })
}
