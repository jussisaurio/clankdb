use crate::value::*;
use vstd::prelude::*;

verus! {

/// A columnar vector (one column of a leaf block). Layout is Arrow-like:
/// fixed-width values + validity, or offsets + byte heap + validity.
///
/// Kernels operate directly on these arrays; their meaning is fixed by
/// `Column::val`.
pub enum Column {
    Int { vals: Vec<i64>, valid: Vec<bool> },
    Text { offsets: Vec<usize>, data: Vec<u8>, valid: Vec<bool> },
}

impl Column {
    /// Number of rows in the column.
    pub open spec fn spec_len(&self) -> nat {
        match self {
            Column::Int { valid, .. } => valid.len() as nat,
            Column::Text { valid, .. } => valid.len() as nat,
        }
    }

    pub open spec fn ty(&self) -> ColType {
        match self {
            Column::Int { .. } => ColType::Int,
            Column::Text { .. } => ColType::Text,
        }
    }

    /// Structural well-formedness.
    pub open spec fn wf(&self) -> bool {
        match self {
            Column::Int { vals, valid } => vals.len() == valid.len(),
            Column::Text { offsets, data, valid } => {
                &&& offsets.len() == valid.len() + 1
                &&& offsets[0] == 0
                &&& offsets[valid.len() as int] == data.len()
                &&& forall|i: int, j: int|
                    0 <= i <= j < offsets.len() ==> #[trigger] offsets[i] <= #[trigger] offsets[j]
            },
        }
    }

    /// The meaning of row `i` of this column.
    pub open spec fn val(&self, i: int) -> Val {
        match self {
            Column::Int { vals, valid } => if valid[i] {
                Val::Int(vals[i])
            } else {
                Val::Null
            },
            Column::Text { offsets, data, valid } => if valid[i] {
                Val::Text(data@.subrange(offsets[i] as int, offsets[i + 1] as int))
            } else {
                Val::Null
            },
        }
    }

    pub fn len(&self) -> (n: usize)
        ensures
            n == self.spec_len(),
    {
        match self {
            Column::Int { valid, .. } => valid.len(),
            Column::Text { valid, .. } => valid.len(),
        }
    }

    /// Materialize row `i` as an exec value.
    pub fn get(&self, i: usize) -> (v: Value)
        requires
            self.wf(),
            i < self.spec_len(),
        ensures
            v@ == self.val(i as int),
    {
        match self {
            Column::Int { vals, valid } => {
                if valid[i] {
                    Value::Int(vals[i])
                } else {
                    Value::Null
                }
            },
            Column::Text { offsets, data, valid } => {
                if valid[i] {
                    let s = offsets[i];
                    let e = offsets[i + 1];
                    assert(offsets[i as int] <= offsets[i + 1]);
                    let mut out: Vec<u8> = Vec::with_capacity(e - s);
                    let mut k = s;
                    while k < e
                        invariant
                            s <= k <= e <= data.len(),
                            out@ =~= data@.subrange(s as int, k as int),
                        decreases e - k,
                    {
                        out.push(data[k]);
                        k += 1;
                    }
                    Value::Text(out)
                } else {
                    Value::Null
                }
            },
        }
    }
}

} // verus!
