//! Sorted key/row sequences and the batch-apply semantics.
//!
//! A tree's contents are a strictly key-sorted `Seq<Entry>`: keys are byte
//! strings (`key`), ordered by `bytes_lt`. Every write to a tree — from a
//! transaction, from log replay, from checkpoint load — is a strictly
//! key-sorted batch of `KeyOp`s, and its meaning is `apply_ops`. The
//! persistent B+tree, the log replay path and the commit pipeline are all
//! proven against this one definition.
use crate::key::*;
#[cfg(verus_keep_ghost)]
use crate::keyenc::*;
use crate::value::*;
use vstd::prelude::*;

verus! {

broadcast use group_bytes_lt;

/// (key, row)
pub type Entry = (Seq<u8>, Seq<Val>);

/// Spec view of a key operation: `Some(row)` = upsert, `None` = delete.
pub type OpV = (Seq<u8>, Option<Seq<Val>>);

/// Strictly increasing keys.
pub open spec fn keys_sorted(s: Seq<Entry>) -> bool {
    forall|i: int, j: int| 0 <= i < j < s.len() ==> bytes_lt((#[trigger] s[i]).0, (#[trigger] s[j]).0)
}

/// Strictly increasing keys.
pub open spec fn ops_sorted(s: Seq<OpV>) -> bool {
    forall|i: int, j: int| 0 <= i < j < s.len() ==> bytes_lt((#[trigger] s[i]).0, (#[trigger] s[j]).0)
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
    } else if bytes_lt(base[0].0, ops[0].0) {
        seq![base[0]] + apply_ops(base.drop_first(), ops)
    } else if bytes_lt(ops[0].0, base[0].0) {
        op_entries(ops[0]) + apply_ops(base, ops.drop_first())
    } else {
        op_entries(ops[0]) + apply_ops(base.drop_first(), ops.drop_first())
    }
}

/// Every row's tree key is the key of the row (`row_key`): the encoding
/// of its key columns.
pub open spec fn pk_consistent(rows: Seq<Entry>, d: KeyDefV) -> bool {
    forall|i: int| 0 <= i < rows.len() ==> row_key(d, (#[trigger] rows[i]).1) == Some(rows[i].0)
}

/// Every upsert row's key is the op's key.
pub open spec fn ops_pk_consistent(ops: Seq<OpV>, d: KeyDefV) -> bool {
    forall|i: int|
        0 <= i < ops.len() ==> match (#[trigger] ops[i]).1 {
            Some(r) => row_key(d, r) == Some(ops[i].0),
            None => true,
        }
}

proof fn lemma_pk_concat(a: Seq<Entry>, b: Seq<Entry>, d: KeyDefV)
    requires
        pk_consistent(a, d),
        pk_consistent(b, d),
    ensures
        pk_consistent(a + b, d),
{
    assert forall|i: int| 0 <= i < (a + b).len() implies row_key(d, (#[trigger] (a + b)[i]).1)
        == Some((a + b)[i].0) by {
        if i < a.len() {
            assert((a + b)[i] == a[i]);
        } else {
            assert((a + b)[i] == b[i - a.len()]);
        }
    }
}

/// Applying a batch whose upsert rows hold their keys keeps every row of
/// the tree holding its key.
pub proof fn lemma_apply_pk(base: Seq<Entry>, ops: Seq<OpV>, d: KeyDefV)
    requires
        pk_consistent(base, d),
        ops_pk_consistent(ops, d),
    ensures
        pk_consistent(apply_ops(base, ops), d),
    decreases base.len() + ops.len(),
{
    if ops.len() > 0 {
        let otl = ops.drop_first();
        assert(ops_pk_consistent(otl, d)) by {
            assert forall|i: int| 0 <= i < otl.len() implies match (#[trigger] otl[i]).1 {
                Some(r) => row_key(d, r) == Some(otl[i].0),
                None => true,
            } by {
                assert(otl[i] == ops[i + 1]);
            }
        }
        assert(ops[0] == ops[0]);
        assert(pk_consistent(op_entries(ops[0]), d)) by {
            match ops[0].1 {
                Some(r) => {
                    assert(op_entries(ops[0])[0] == (ops[0].0, r));
                },
                None => {},
            }
        }
        if base.len() > 0 {
            let btl = base.drop_first();
            assert(pk_consistent(btl, d)) by {
                assert forall|i: int| 0 <= i < btl.len() implies row_key(d, (#[trigger] btl[i]).1)
                    == Some(btl[i].0) by {
                    assert(btl[i] == base[i + 1]);
                }
            }
            assert(base[0] == base[0]);
            assert(pk_consistent(seq![base[0]], d)) by {
                assert(seq![base[0]][0] == base[0]);
            }
            if bytes_lt(base[0].0, ops[0].0) {
                lemma_apply_pk(btl, ops, d);
                lemma_pk_concat(seq![base[0]], apply_ops(btl, ops), d);
            } else if bytes_lt(ops[0].0, base[0].0) {
                lemma_apply_pk(base, otl, d);
                lemma_pk_concat(op_entries(ops[0]), apply_ops(base, otl), d);
            } else {
                lemma_apply_pk(btl, otl, d);
                lemma_pk_concat(op_entries(ops[0]), apply_ops(btl, otl), d);
            }
        } else {
            lemma_apply_pk(base, otl, d);
            lemma_pk_concat(op_entries(ops[0]), apply_ops(base, otl), d);
        }
    }
}

/// Entries whose key lies in the half-open range `[lo, hi)` (`hi` `None`:
/// no upper bound).
pub open spec fn in_range(e: Entry, lo: Seq<u8>, hi: Option<Seq<u8>>) -> bool {
    key_in(e.0, lo, hi)
}

pub open spec fn entries_in_range(s: Seq<Entry>, lo: Seq<u8>, hi: Option<Seq<u8>>) -> Seq<Entry> {
    s.filter(|e: Entry| in_range(e, lo, hi))
}

/// Point lookup semantics.
pub open spec fn lookup(s: Seq<Entry>, k: Seq<u8>) -> Option<Seq<Val>>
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
pub open spec fn entries_map(s: Seq<Entry>) -> Map<Seq<u8>, Seq<Val>>
    decreases s.len(),
{
    if s.len() == 0 {
        Map::empty()
    } else {
        entries_map(s.drop_last()).insert(s.last().0, s.last().1)
    }
}

/// Map view of a batch of ops.
pub open spec fn ops_map(s: Seq<OpV>) -> Map<Seq<u8>, Option<Seq<Val>>>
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
    m: Map<Seq<u8>, Seq<Val>>,
    ops: Map<Seq<u8>, Option<Seq<Val>>>,
) -> Map<Seq<u8>, Seq<Val>> {
    Map::new(
        m.dom().difference(ops.dom()).union(ops.dom().filter(|k: Seq<u8>| ops[k] is Some)),
        |k: Seq<u8>|
            if ops.contains_key(k) {
                ops[k]->Some_0
            } else {
                m[k]
            },
    )
}

/// Executable key operation.
pub struct KeyOp {
    pub key: Key,
    pub row: Option<Vec<Value>>,
}

impl View for KeyOp {
    type V = OpV;

    open spec fn view(&self) -> OpV {
        (
            self.key@,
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
            Some(row) => KeyOp { key: self.key.clone_key(), row: Some(clone_row(row)) },
            None => KeyOp { key: self.key.clone_key(), row: None },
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
                0 <= a < b < i ==> bytes_lt(
                    (#[trigger] ops_view(ops@)[a]).0,
                    (#[trigger] ops_view(ops@)[b]).0,
                ),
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
        if i > 0 && !key_less(&ops[i - 1].key, &ops[i].key) {
            proof {
                assert(!bytes_lt(ops_view(ops@)[i - 1].0, ops_view(ops@)[i as int].0));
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
                assert forall|a: int| #![trigger ops_view(ops@)[a]] 0 <= a < i implies bytes_lt(
                    ops_view(ops@)[a].0,
                    ops_view(ops@)[i as int].0,
                ) by {
                    if a < i - 1 {
                        assert(bytes_lt(ops_view(ops@)[a].0, ops_view(ops@)[i - 1].0));
                    }
                }
            }
        }
        i += 1;
    }
    true
}

/// Verified runtime check: the key of every upsert row is the op's key
/// (`ops_pk_consistent`). For a tree of word keys it costs one compare per
/// row; for other keys it encodes each row into one buffer, so it allocates
/// once.
pub fn ops_pk_ok(ops: &[KeyOp], d: &KeyDef) -> (b: bool)
    ensures
        b == ops_pk_consistent(ops_view(ops@), d@),
{
    let wc = d.word_col();
    let mut buf: Vec<u8> = Vec::new();
    let mut i: usize = 0;
    while i < ops.len()
        invariant
            0 <= i <= ops.len(),
            wc is Some <==> (word_key(d@) && d@.idx.len() == 1),
            wc matches Some(x) ==> d@.idx[0] == x,
            forall|a: int|
                0 <= a < i ==> match (#[trigger] ops_view(ops@)[a]).1 {
                    Some(r) => row_key(d@, r) == Some(ops_view(ops@)[a].0),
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
                proof {
                    assert(r.deep_view() =~= r@.map_values(|v: Value| v@));
                }
                let ok = match wc {
                    Some(x) => d.row_has_word(x, r.as_slice(), &op.key),
                    None => d.row_has_key(r.as_slice(), &op.key, &mut buf),
                };
                if !ok {
                    return false;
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
        KeyOp { key: self.key.clone(), row: self.row.clone() }
    }
}

impl std::fmt::Debug for KeyOp {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match &self.row {
            Some(r) => write!(f, "Put({:?}, {:?})", self.key, r),
            None => write!(f, "Del({:?})", self.key),
        }
    }
}
