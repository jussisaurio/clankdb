use vstd::prelude::*;

verus! {

/// Spec-level SQL value. This is the domain over which all query and
/// storage semantics are defined.
pub enum Val {
    Null,
    Int(i64),
    Text(Seq<u8>),
    Bool(bool),
}

/// Executable SQL value: the exec carrier of `Val`.
#[derive(Debug, PartialEq, Eq, Hash)]
pub enum Value {
    Null,
    Int(i64),
    Text(Vec<u8>),
    Bool(bool),
}

impl View for Value {
    type V = Val;

    open spec fn view(&self) -> Val {
        match self {
            Value::Null => Val::Null,
            Value::Int(i) => Val::Int(*i),
            Value::Text(t) => Val::Text(t@),
            Value::Bool(b) => Val::Bool(*b),
        }
    }
}

impl DeepView for Value {
    type V = Val;

    open spec fn deep_view(&self) -> Val {
        self@
    }
}

impl Value {
    /// Verified clone (verified code must use this, not `Clone::clone`).
    pub fn clone_value(&self) -> (r: Value)
        ensures
            r@ == self@,
    {
        match self {
            Value::Null => Value::Null,
            Value::Int(i) => Value::Int(*i),
            Value::Text(t) => {
                let c = t.clone();
                assert(c@ =~= t@);
                Value::Text(c)
            },
            Value::Bool(b) => Value::Bool(*b),
        }
    }
}

/// Declared storage type of a column. Booleans exist only as expression
/// results in this version; storage types are INTEGER and TEXT.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ColType {
    Int,
    Text,
}

/// `v` can be stored in a column of type `t` (NULL fits every type; NOT NULL
/// is enforced above the storage layer).
pub open spec fn val_fits(v: Val, t: ColType) -> bool {
    match v {
        Val::Null => true,
        Val::Int(_) => t == ColType::Int,
        Val::Text(_) => t == ColType::Text,
        Val::Bool(_) => false,
    }
}

/// A spec row conforms to a schema.
pub open spec fn row_fits(r: Seq<Val>, s: Seq<ColType>) -> bool {
    &&& r.len() == s.len()
    &&& forall|i: int| 0 <= i < r.len() ==> #[trigger] val_fits(r[i], s[i])
}

/// Spec view of an exec row.
pub open spec fn row_view(r: &Vec<Value>) -> Seq<Val> {
    r.deep_view()
}

pub fn val_fits_exec(v: &Value, t: ColType) -> (b: bool)
    ensures
        b == val_fits(v@, t),
{
    match v {
        Value::Null => true,
        Value::Int(_) => matches!(t, ColType::Int),
        Value::Text(_) => matches!(t, ColType::Text),
        Value::Bool(_) => false,
    }
}

/// Verified row clone.
pub fn clone_row(r: &Vec<Value>) -> (o: Vec<Value>)
    ensures
        o.deep_view() == r.deep_view(),
{
    let mut o: Vec<Value> = Vec::with_capacity(r.len());
    let mut i: usize = 0;
    while i < r.len()
        invariant
            0 <= i <= r.len(),
            o.len() == i,
            forall|j: int| 0 <= j < i ==> #[trigger] o[j]@ == r[j]@,
        decreases r.len() - i,
    {
        o.push(r[i].clone_value());
        i += 1;
    }
    assert(o.deep_view() =~= r.deep_view());
    o
}

/// Verified runtime check that an exec row conforms to a schema.
pub fn row_fits_exec(r: &Vec<Value>, s: &[ColType]) -> (b: bool)
    ensures
        b == row_fits(r.deep_view(), s@),
{
    if r.len() != s.len() {
        return false;
    }
    let mut i: usize = 0;
    while i < r.len()
        invariant
            0 <= i <= r.len(),
            r.len() == s.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] val_fits(r.deep_view()[j], s@[j]),
        decreases r.len() - i,
    {
        assert(r.deep_view()[i as int] == r@[i as int]@);
        if !val_fits_exec(&r[i], s[i]) {
            return false;
        }
        i += 1;
    }
    true
}

} // verus!

// ---- unverified conveniences for engine code (not callable from verified code) ----

impl Clone for Value {
    fn clone(&self) -> Self {
        match self {
            Value::Null => Value::Null,
            Value::Int(i) => Value::Int(*i),
            Value::Text(t) => Value::Text(t.clone()),
            Value::Bool(b) => Value::Bool(*b),
        }
    }
}

impl std::fmt::Display for Value {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Value::Null => write!(f, "NULL"),
            Value::Int(i) => write!(f, "{i}"),
            Value::Text(t) => write!(f, "{}", String::from_utf8_lossy(t)),
            Value::Bool(b) => write!(f, "{}", if *b { "true" } else { "false" }),
        }
    }
}

impl From<i64> for Value {
    fn from(v: i64) -> Value {
        Value::Int(v)
    }
}

impl From<bool> for Value {
    fn from(v: bool) -> Value {
        Value::Bool(v)
    }
}

impl From<&str> for Value {
    fn from(v: &str) -> Value {
        Value::Text(v.as_bytes().to_vec())
    }
}

impl From<String> for Value {
    fn from(v: String) -> Value {
        Value::Text(v.into_bytes())
    }
}

impl<T: Into<Value>> From<Option<T>> for Value {
    fn from(v: Option<T>) -> Value {
        v.map_or(Value::Null, Into::into)
    }
}
