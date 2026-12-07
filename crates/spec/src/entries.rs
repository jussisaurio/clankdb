//! Sorted key/row sequences and the batch-apply semantics.
//!
//! A table's contents are a strictly key-sorted `Seq<Entry>`. Every write to
//! a table — from a transaction, from log replay, from checkpoint load — is a
//! strictly key-sorted batch of `KeyOp`s, and its meaning is `apply_ops`.
//! The persistent B+tree, the log replay path and the commit pipeline are all
//! proven against this one definition.
use crate::value::*;
use vstd::prelude::*;

verus! {

/// (primary key, row)
pub type Entry = (i64, Seq<Val>);

/// Spec view of a key operation: `Some(row)` = upsert, `None` = delete.
pub type OpV = (i64, Option<Seq<Val>>);

/// Strictly increasing keys.
pub open spec fn keys_sorted(s: Seq<Entry>) -> bool {
    forall|i: int, j: int| 0 <= i < j < s.len() ==> (#[trigger] s[i]).0 < (#[trigger] s[j]).0
}

/// Strictly increasing keys.
pub open spec fn ops_sorted(s: Seq<OpV>) -> bool {
    forall|i: int, j: int| 0 <= i < j < s.len() ==> (#[trigger] s[i]).0 < (#[trigger] s[j]).0
}

/// Every row of `s` conforms to `schema`.
pub open spec fn entries_fit(s: Seq<Entry>, schema: Seq<ColType>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> #[trigger] row_fits(s[i].1, schema)
}

/// Every upsert row of `s` conforms to `schema`.
pub open spec fn ops_fit(s: Seq<OpV>, schema: Seq<ColType>) -> bool {
    forall|i: int|
        0 <= i < s.len() ==> match (#[trigger] s[i]).1 {
            Some(r) => row_fits(r, schema),
            None => true,
        }
}

/// The entries an op contributes when it does not meet an existing key.
pub open spec fn op_entries(op: OpV) -> Seq<Entry> {
    match op.1 {
        Some(r) => seq![(op.0, r)],
        None => Seq::empty(),
    }
}

/// THE storage semantics: merge a sorted batch into a sorted table.
/// Upserts replace or insert, deletes remove (deleting an absent key is a
/// no-op).
pub open spec fn apply_ops(base: Seq<Entry>, ops: Seq<OpV>) -> Seq<Entry>
    decreases base.len() + ops.len(),
{
    if ops.len() == 0 {
        base
    } else if base.len() == 0 {
        op_entries(ops[0]) + apply_ops(base, ops.drop_first())
    } else if base[0].0 < ops[0].0 {
        seq![base[0]] + apply_ops(base.drop_first(), ops)
    } else if ops[0].0 < base[0].0 {
        op_entries(ops[0]) + apply_ops(base, ops.drop_first())
    } else {
        op_entries(ops[0]) + apply_ops(base.drop_first(), ops.drop_first())
    }
}

/// The key column of every row holds the row's key.
pub open spec fn pk_consistent(rows: Seq<Entry>, key_col: nat) -> bool {
    forall|i: int|
        0 <= i < rows.len() ==> key_col < (#[trigger] rows[i]).1.len() && rows[i].1[key_col as int]
            == Val::Int(rows[i].0)
}

/// The key column of every upsert row holds the op's key.
pub open spec fn ops_pk_consistent(ops: Seq<OpV>, key_col: nat) -> bool {
    forall|i: int|
        0 <= i < ops.len() ==> match (#[trigger] ops[i]).1 {
            Some(r) => key_col < r.len() && r[key_col as int] == Val::Int(ops[i].0),
            None => true,
        }
}

proof fn lemma_pk_concat(a: Seq<Entry>, b: Seq<Entry>, k: nat)
    requires
        pk_consistent(a, k),
        pk_consistent(b, k),
    ensures
        pk_consistent(a + b, k),
{
    assert forall|i: int| 0 <= i < (a + b).len() implies k < (#[trigger] (a + b)[i]).1.len() && (a
        + b)[i].1[k as int] == Val::Int((a + b)[i].0) by {
        if i < a.len() {
            assert((a + b)[i] == a[i]);
        } else {
            assert((a + b)[i] == b[i - a.len()]);
        }
    }
}

/// Applying a batch whose upsert rows hold their keys keeps every row of
/// the table holding its key.
pub proof fn lemma_apply_pk(base: Seq<Entry>, ops: Seq<OpV>, k: nat)
    requires
        pk_consistent(base, k),
        ops_pk_consistent(ops, k),
    ensures
        pk_consistent(apply_ops(base, ops), k),
    decreases base.len() + ops.len(),
{
    if ops.len() > 0 {
        let otl = ops.drop_first();
        assert(ops_pk_consistent(otl, k)) by {
            assert forall|i: int| 0 <= i < otl.len() implies match (#[trigger] otl[i]).1 {
                Some(r) => k < r.len() && r[k as int] == Val::Int(otl[i].0),
                None => true,
            } by {
                assert(otl[i] == ops[i + 1]);
            }
        }
        assert(ops[0] == ops[0]);
        assert(pk_consistent(op_entries(ops[0]), k)) by {
            match ops[0].1 {
                Some(r) => {
                    assert(op_entries(ops[0])[0] == (ops[0].0, r));
                },
                None => {},
            }
        }
        if base.len() > 0 {
            let btl = base.drop_first();
            assert(pk_consistent(btl, k)) by {
                assert forall|i: int| 0 <= i < btl.len() implies k < (#[trigger] btl[i]).1.len()
                    && btl[i].1[k as int] == Val::Int(btl[i].0) by {
                    assert(btl[i] == base[i + 1]);
                }
            }
            assert(base[0] == base[0]);
            assert(pk_consistent(seq![base[0]], k)) by {
                assert(seq![base[0]][0] == base[0]);
            }
            if base[0].0 < ops[0].0 {
                lemma_apply_pk(btl, ops, k);
                lemma_pk_concat(seq![base[0]], apply_ops(btl, ops), k);
            } else if ops[0].0 < base[0].0 {
                lemma_apply_pk(base, otl, k);
                lemma_pk_concat(op_entries(ops[0]), apply_ops(base, otl), k);
            } else {
                lemma_apply_pk(btl, otl, k);
                lemma_pk_concat(op_entries(ops[0]), apply_ops(btl, otl), k);
            }
        } else {
            lemma_apply_pk(base, otl, k);
            lemma_pk_concat(op_entries(ops[0]), apply_ops(base, otl), k);
        }
    }
}

/// Entries whose key lies in the inclusive range [lo, hi].
pub open spec fn in_range(e: Entry, lo: i64, hi: i64) -> bool {
    lo <= e.0 && e.0 <= hi
}

pub open spec fn entries_in_range(s: Seq<Entry>, lo: i64, hi: i64) -> Seq<Entry> {
    s.filter(|e: Entry| in_range(e, lo, hi))
}

/// Point lookup semantics.
pub open spec fn lookup(s: Seq<Entry>, k: i64) -> Option<Seq<Val>>
    decreases s.len(),
{
    if s.len() == 0 {
        None
    } else if s[0].0 == k {
        Some(s[0].1)
    } else {
        lookup(s.drop_first(), k)
    }
}

/// Map view of a table (the vocabulary of the isolation proofs).
pub open spec fn entries_map(s: Seq<Entry>) -> Map<i64, Seq<Val>>
    decreases s.len(),
{
    if s.len() == 0 {
        Map::empty()
    } else {
        entries_map(s.drop_last()).insert(s.last().0, s.last().1)
    }
}

/// Map view of a batch of ops.
pub open spec fn ops_map(s: Seq<OpV>) -> Map<i64, Option<Seq<Val>>>
    decreases s.len(),
{
    if s.len() == 0 {
        Map::empty()
    } else {
        ops_map(s.drop_last()).insert(s.last().0, s.last().1)
    }
}

/// Apply a map of ops to a map table.
pub open spec fn apply_ops_map(
    m: Map<i64, Seq<Val>>,
    ops: Map<i64, Option<Seq<Val>>>,
) -> Map<i64, Seq<Val>> {
    Map::new(
        m.dom().difference(ops.dom()).union(ops.dom().filter(|k: i64| ops[k] is Some)),
        |k: i64|
            if ops.contains_key(k) {
                ops[k]->Some_0
            } else {
                m[k]
            },
    )
}

/// Executable key operation.
pub struct KeyOp {
    pub key: i64,
    pub row: Option<Vec<Value>>,
}

impl View for KeyOp {
    type V = OpV;

    open spec fn view(&self) -> OpV {
        (
            self.key,
            match &self.row {
                Some(r) => Some(r.deep_view()),
                None => None,
            },
        )
    }
}

impl DeepView for KeyOp {
    type V = OpV;

    open spec fn deep_view(&self) -> OpV {
        self@
    }
}

pub open spec fn ops_view(s: Seq<KeyOp>) -> Seq<OpV> {
    s.map_values(|o: KeyOp| o@)
}

impl KeyOp {
    pub fn clone_op(&self) -> (r: KeyOp)
        ensures
            r@ == self@,
    {
        match &self.row {
            Some(row) => KeyOp { key: self.key, row: Some(clone_row(row)) },
            None => KeyOp { key: self.key, row: None },
        }
    }
}

/// Verified runtime check: a batch is strictly sorted and every upsert row
/// conforms to the schema. Unverified callers use this to establish the
/// preconditions of verified storage operations.
pub fn ops_valid(ops: &[KeyOp], schema: &[ColType]) -> (b: bool)
    ensures
        b == (ops_sorted(ops_view(ops@)) && ops_fit(ops_view(ops@), schema@)),
{
    let mut i: usize = 0;
    while i < ops.len()
        invariant
            0 <= i <= ops.len(),
            forall|a: int, b: int|
                0 <= a < b < i ==> (#[trigger] ops_view(ops@)[a]).0 < (#[trigger] ops_view(
                    ops@,
                )[b]).0,
            forall|a: int|
                0 <= a < i ==> match (#[trigger] ops_view(ops@)[a]).1 {
                    Some(r) => row_fits(r, schema@),
                    None => true,
                },
        decreases ops.len() - i,
    {
        proof {
            assert(ops_view(ops@)[i as int] == ops@[i as int]@);
            if i > 0 {
                assert(ops_view(ops@)[i - 1] == ops@[i - 1]@);
            }
        }
        if i > 0 && ops[i - 1].key >= ops[i].key {
            proof {
                assert(ops_view(ops@)[i - 1].0 >= ops_view(ops@)[i as int].0);
            }
            return false;
        }
        match &ops[i].row {
            Some(r) => {
                if !row_fits_exec(r, schema) {
                    proof {
                        assert(ops_view(ops@)[i as int].1 == Some(r.deep_view()));
                    }
                    return false;
                }
            },
            None => {},
        }
        proof {
            if i > 0 {
                assert forall|a: int| #![trigger ops_view(ops@)[a]] 0 <= a < i implies ops_view(ops@)[a].0 < ops_view(
                    ops@,
                )[i as int].0 by {
                    assert(ops_view(ops@)[a].0 < ops_view(ops@)[i - 1].0 || a == i - 1) by {
                        if a < i - 1 {
                        }
                    }
                }
            }
        }
        i += 1;
    }
    true
}

/// Verified runtime check, one compare per upsert row: the key column of
/// every upsert row holds the op's key (`ops_pk_consistent`).
pub fn ops_pk_ok(ops: &[KeyOp], k: usize) -> (b: bool)
    ensures
        b == ops_pk_consistent(ops_view(ops@), k as nat),
{
    let mut i: usize = 0;
    while i < ops.len()
        invariant
            0 <= i <= ops.len(),
            forall|a: int|
                0 <= a < i ==> match (#[trigger] ops_view(ops@)[a]).1 {
                    Some(r) => k < r.len() && r[k as int] == Val::Int(ops_view(ops@)[a].0),
                    None => true,
                },
        decreases ops.len() - i,
    {
        let op = &ops[i];
        proof {
            assert(ops_view(ops@)[i as int] == op@);
        }
        match &op.row {
            Some(r) => {
                if k >= r.len() {
                    return false;
                }
                proof {
                    assert(r.deep_view()[k as int] == r@[k as int]@);
                }
                match &r[k] {
                    Value::Int(v) => {
                        if *v != op.key {
                            return false;
                        }
                    },
                    _ => {
                        return false;
                    },
                }
            },
            None => {},
        }
        i += 1;
    }
    true
}

} // verus!

impl Clone for KeyOp {
    fn clone(&self) -> Self {
        KeyOp { key: self.key, row: self.row.clone() }
    }
}

impl std::fmt::Debug for KeyOp {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match &self.row {
            Some(r) => write!(f, "Put({}, {:?})", self.key, r),
            None => write!(f, "Del({})", self.key),
        }
    }
}
