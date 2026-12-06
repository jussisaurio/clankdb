//! Name resolution and lowering of SQL expressions onto the verified
//! expression language (`clank_exec::Expr`). Everything the evaluator can
//! express is lowered exactly (BETWEEN and IN become their textbook
//! definitions); everything else is rejected, never approximated.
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

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AggFunc {
    CountStar,
    Count,
    Sum,
    Min,
    Max,
}

#[derive(Clone, Debug)]
pub struct AggSpec {
    pub func: AggFunc,
    pub arg: Option<Expr>,
    pub distinct: bool,
}

/// Aggregation context: the output row of the aggregation operator is
/// `[group keys..., aggregate results...]`.
#[derive(Default)]
pub struct AggCtx {
    pub groups: Vec<Expr>,
    pub aggs: Vec<AggSpec>,
}

impl AggCtx {
    fn register(&mut self, spec: AggSpec) -> Expr {
        let ng = self.groups.len();
        for (i, a) in self.aggs.iter().enumerate() {
            if a.func == spec.func
                && a.distinct == spec.distinct
                && match (&a.arg, &spec.arg) {
                    (None, None) => true,
                    (Some(x), Some(y)) => expr_eq(x, y),
                    _ => false,
                }
            {
                return Expr::Col(ng + i);
            }
        }
        self.aggs.push(spec);
        Expr::Col(ng + self.aggs.len() - 1)
    }
}

pub fn expr_eq(a: &Expr, b: &Expr) -> bool {
    match (a, b) {
        (Expr::Col(x), Expr::Col(y)) => x == y,
        (Expr::Lit(x), Expr::Lit(y)) => x == y,
        (Expr::Unary(o1, x), Expr::Unary(o2, y)) => o1 == o2 && expr_eq(x, y),
        (Expr::Binary(o1, a1, b1), Expr::Binary(o2, a2, b2)) => o1 == o2 && expr_eq(a1, a2) && expr_eq(b1, b2),
        _ => false,
    }
}

pub fn has_col(e: &Expr) -> bool {
    match e {
        Expr::Col(_) => true,
        Expr::Lit(_) => false,
        Expr::Unary(_, x) => has_col(x),
        Expr::Binary(_, a, b) => has_col(a) || has_col(b),
    }
}

/// Columns referenced by `e`.
pub fn cols_of(e: &Expr, out: &mut Vec<usize>) {
    match e {
        Expr::Col(i) => out.push(*i),
        Expr::Lit(_) => {},
        Expr::Unary(_, x) => cols_of(x, out),
        Expr::Binary(_, a, b) => {
            cols_of(a, out);
            cols_of(b, out);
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

fn bin(op: BinOp, a: Expr, b: Expr) -> Expr {
    Expr::Binary(op, Box::new(a), Box::new(b))
}

pub struct Binder<'a> {
    pub scope: &'a Scope,
    pub params: &'a [Value],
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

impl<'a> Binder<'a> {
    pub fn new(scope: &'a Scope, params: &'a [Value]) -> Self {
        Binder { scope, params }
    }

    pub fn literal(&self, v: &ast::Value) -> Result<Value> {
        use ast::Value as V;
        Ok(match v {
            V::Number(s, _) => Value::Int(parse_int(s)?),
            V::SingleQuotedString(s) => Value::Text(s.as_bytes().to_vec()),
            V::Boolean(b) => Value::Bool(*b),
            V::Null => Value::Null,
            V::Placeholder(p) => {
                let n: usize = p
                    .trim_start_matches(['?', '$'])
                    .parse()
                    .map_err(|_| Error::Bind(format!("bad parameter {p}")))?;
                self.params
                    .get(n.wrapping_sub(1))
                    .cloned()
                    .ok_or_else(|| Error::Bind(format!("missing value for parameter {p}")))?
            },
            other => return Err(Error::Unsupported(format!("literal {other}"))),
        })
    }

    /// Bind a scalar expression (no aggregates).
    pub fn expr(&self, e: &ast::Expr) -> Result<Expr> {
        self.bind(e, None)
    }

    /// Bind an expression over the output of aggregation.
    pub fn agg_expr(&self, e: &ast::Expr, ctx: &mut AggCtx) -> Result<Expr> {
        self.bind(e, Some(ctx))
    }

    fn bind(&self, e: &ast::Expr, mut ctx: Option<&mut AggCtx>) -> Result<Expr> {
        use ast::Expr as A;
        if let Some(c) = ctx.as_deref_mut() {
            if let A::Function(f) = e {
                if let Some(func) = agg_func(f) {
                    return self.aggregate(f, func, c);
                }
            }
            if !contains_agg(e) {
                let pe = self.bind(e, None)?;
                if let Some(i) = c.groups.iter().position(|g| expr_eq(g, &pe)) {
                    return Ok(Expr::Col(i));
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
            A::Identifier(id) => Expr::Col(self.scope.resolve(None, &id.value)?),
            A::CompoundIdentifier(parts) => match parts.as_slice() {
                [t, c] => Expr::Col(self.scope.resolve(Some(&t.value), &c.value)?),
                _ => return Err(Error::Unsupported(format!("qualified name {e}"))),
            },
            A::Nested(x) => self.bind(x, ctx)?,
            A::Value(v) => Expr::Lit(self.literal(&v.value)?),
            A::IsNull(x) => Expr::Unary(UnOp::IsNull, Box::new(self.bind(x, ctx)?)),
            A::IsNotNull(x) => Expr::Unary(UnOp::IsNotNull, Box::new(self.bind(x, ctx)?)),
            A::UnaryOp { op, expr } => match op {
                ast::UnaryOperator::Plus => self.bind(expr, ctx)?,
                ast::UnaryOperator::Not => Expr::Unary(UnOp::Not, Box::new(self.bind(expr, ctx)?)),
                ast::UnaryOperator::Minus => {
                    // Fold negative literals so that i64::MIN is expressible.
                    if let A::Value(ast::ValueWithSpan { value: ast::Value::Number(s, _), .. }) = &**expr {
                        Expr::Lit(Value::Int(parse_int(&format!("-{s}"))?))
                    } else {
                        Expr::Unary(UnOp::Neg, Box::new(self.bind(expr, ctx)?))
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
                    Expr::Unary(UnOp::Not, Box::new(b))
                } else {
                    b
                }
            },
            A::In { expr, target: ast::InTarget::List(list), negated, .. } => {
                let x = self.bind(expr, ctx.as_deref_mut())?;
                let mut acc: Option<Expr> = None;
                for item in list {
                    let eq = bin(BinOp::Eq, x.clone(), self.bind(item, ctx.as_deref_mut())?);
                    acc = Some(match acc {
                        None => eq,
                        Some(a) => bin(BinOp::Or, a, eq),
                    });
                }
                let b = acc.unwrap_or(Expr::Lit(Value::Bool(false)));
                if *negated {
                    Expr::Unary(UnOp::Not, Box::new(b))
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

    fn aggregate(&self, f: &ast::Function, func: AggFunc, ctx: &mut AggCtx) -> Result<Expr> {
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

/// Bind a constant expression (no columns) and evaluate it.
pub fn eval_const(e: &ast::Expr, params: &[Value]) -> Result<Value> {
    let scope = Scope::default();
    let x = Binder::new(&scope, params).expr(e)?;
    Ok(clank_exec::eval_row(&x, &[])?)
}

pub fn col_type(dt: &ast::DataType) -> Result<ColType> {
    use ast::DataType as D;
    Ok(match dt {
        D::Int(_) | D::Integer(_) | D::BigInt(_) | D::SmallInt(_) | D::TinyInt(_) | D::Int8(_) | D::Int64 => {
            ColType::Int
        },
        D::Text | D::Varchar(_) | D::Char(_) | D::Character(_) | D::CharacterVarying(_) | D::String(_)
        | D::Nvarchar(_) => ColType::Text,
        other => return Err(Error::Unsupported(format!("column type {other} (supported: INTEGER, TEXT)"))),
    })
}
