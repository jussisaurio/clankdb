//! Rebuild secondary indexes after loading the base rows separately.
use super::*;

verus! {

broadcast use {vstd::std_specs::hash::group_hash_axioms, vstd::laws_eq::group_laws_eq};

/// Use only the schema's ordered index definitions. Every data-bearing
/// field comes from the independently restored table.
pub open spec fn assembled(rows: DbV, schema: DbV) -> DbV {
    Map::new(
        rows.dom(),
        |id: u32| (rows[id].0, rows[id].1, rows[id].2, schema[id].3),
    )
}

pub open spec fn compatible_base(rows: TableV, schema: TableV) -> bool {
    &&& rows.0 == schema.0
    &&& rows.1 == schema.1
    &&& rows.3.len() == 0
    &&& schema.2.len() == 0
}

fn same_type(a: ColType, b: ColType) -> (r: bool)
    ensures r == (a == b),
{
    matches!((a, b), (ColType::Int, ColType::Int) | (ColType::Text, ColType::Text))
}

fn same_columns(a: &[ColType], b: &[ColType]) -> (r: bool)
    ensures r ==> a@ == b@,
{
    if a.len() != b.len() { return false; }
    let mut i = 0;
    while i < a.len()
        invariant i <= a.len() == b.len(), forall|j: int| 0 <= j < i ==> #[trigger] a@[j] == b@[j],
        decreases a.len() - i,
    {
        if !same_type(a[i], b[i]) { return false; }
        i += 1;
    }
    assert(a@ =~= b@);
    true
}

fn same_key(a: &KeyDef, b: &KeyDef) -> (r: bool)
    ensures r ==> a@ == b@,
{
    if a.cols.len() != b.cols.len() || a.idx.len() != b.idx.len() { return false; }
    let mut i = 0;
    while i < a.cols.len()
        invariant i <= a.cols.len() == b.cols.len(), forall|j: int| 0 <= j < i ==> #[trigger] a.cols@[j] == b.cols@[j],
        decreases a.cols.len() - i,
    {
        let x = a.cols[i];
        let y = b.cols[i];
        if !same_type(x.ty, y.ty) || x.desc != y.desc || x.nullable != y.nullable { return false; }
        assert(x == y);
        i += 1;
    }
    assert(a.cols@ =~= b.cols@);
    let mut j = 0;
    while j < a.idx.len()
        invariant j <= a.idx.len() == b.idx.len(), forall|k: int| 0 <= k < j ==> #[trigger] a.idx@[k] == b.idx@[k],
        decreases a.idx.len() - j,
    {
        if a.idx[j] != b.idx[j] { return false; }
        j += 1;
    }
    assert(a.idx@ =~= b.idx@);
    true
}

fn rebuild<S: Storage, A: Allocator + Copy>(
    ctx: &S::Ctx, rows: &Indexed<S>, schema: &Indexed<S>, alloc: A,
) -> (r: Result<Indexed<S>, StorageError>)
    ensures r matches Ok(t) ==> {
        &&& compatible_base(rows.table(), schema.table())
        &&& t.table() == (rows.table().0, rows.table().1, rows.table().2, schema.table().3)
    },
{
    let base = rows.rows();
    let empty = schema.rows();
    if !rows.indexes().is_empty() || empty.max_key()?.is_some()
        || !same_columns(base.schema_exec(), empty.schema_exec()) {
        return Err(StorageError::Corrupt);
    }
    match (base.key_def(), empty.key_def()) {
        (None, None) => {},
        (Some(a), Some(b)) => if !same_key(a, b) { return Err(StorageError::Corrupt); },
        _ => return Err(StorageError::Corrupt),
    }
    let indexes = schema.indexes();
    let mut t = rows.clone();
    let mut i = 0;
    assert(rows.table().3 =~= schema.table().3.take(0));
    while i < indexes.len()
        invariant
            i <= indexes.len() == schema.table().3.len(),
            indexes@.map_values(|x: IndexTree<S>| (x.id, x.def@)) == schema.table().3,
            t.table() == (rows.table().0, rows.table().1, rows.table().2, schema.table().3.take(i as int)),
        decreases indexes.len() - i,
    {
        let ix = &indexes[i];
        assert(schema.table().3[i as int] == (ix.id, ix.def@));
        assert(schema.table().3.take(i + 1) =~= t.table().3.push((ix.id, ix.def@)));
        t = t.add_index(ctx, ix.id, ix.def.clone_def(), alloc)?;
        i += 1;
    }
    assert(t.table().3 =~= schema.table().3);
    Ok(t)
}

impl<S: Storage> Tables<S> {
    /// Consume the restored rows only after a DDL-only replay produced
    /// the schema. Refuse missing or mismatched tables. A failed rebuild
    /// discards every tree constructed so far.
    pub fn assemble<A: Allocator + Copy>(self, ctx: &S::Ctx, schema: &Tables<S>, alloc: A)
        -> (r: Result<Tables<S>, StorageError>)
        ensures
            r matches Ok(t) ==> t@ == assembled(self@, schema@),
            r is Ok ==> self@.dom() == schema@.dom(),
            r is Ok ==> forall|k: u32| #[trigger] self@.contains_key(k)
                ==> compatible_base(self@[k], schema@[k]),
    {
        proof {
            use_type_invariant(&self);
            use_type_invariant(schema);
            lemma_inv(&self.map);
            lemma_inv(&schema.map);
        }
        let count = self.map.len();
        if count != schema.map.len() { return Err(StorageError::Corrupt); }
        let mut out: HashMap<u32, Indexed<S>> = HashMap::new();
        let ghost want = assembled(self@, schema@);
        for id in schema.map.keys()
            invariant
                want == assembled(self@, schema@),
                map_ok(&out),
                out@.dom().subset_of(schema@.dom()),
                out@.dom().subset_of(self@.dom()),
                forall|k: u32| #[trigger] out@.contains_key(k) ==> out@[k].table() == want[k]
                    && compatible_base(self@[k], schema@[k]),
        {
            let Some(rows) = self.indexed(*id) else { return Err(StorageError::Corrupt) };
            let Some(def) = schema.indexed(*id) else { return Err(StorageError::Corrupt) };
            let t = rebuild(ctx, rows, def, alloc)?;
            assert(t.table() == want[*id]);
            out.insert(*id, t);
        }
        proof { lemma_inv(&out); }
        // Cardinality plus subset proves coverage without depending on
        // hash iteration order or trusting it to visit every id.
        if out.len() != count { return Err(StorageError::Corrupt); }
        proof {
            vstd::set_lib::lemma_subset_equality(out@.dom(), schema.map@.dom());
            vstd::set_lib::lemma_subset_equality(out@.dom(), self.map@.dom());
            assert(map_view(out@) =~= want);
            assert forall|k: u32| #[trigger] self@.contains_key(k)
                implies compatible_base(self@[k], schema@[k]) by {
                assert(out@.contains_key(k));
            }
        }
        Ok(Tables { map: out })
    }
}

}

#[cfg(test)]
mod tests {
    use super::*;
    use std::alloc::Global;

    struct Memory;
    impl Pages for Memory {
        type Page = Leaf;

        fn store(&self, leaf: Arc<Leaf>) -> Result<Arc<Leaf>, StorageError> {
            Ok(leaf)
        }

        fn load(&self, r: &LeafRef<Leaf>) -> Result<Arc<Leaf>, StorageError> {
            Ok(r.page().clone())
        }
    }

    fn key(i: usize) -> KeyDef {
        KeyDef { cols: vec![KeyCol { ty: ColType::Int, desc: false, nullable: false }], idx: vec![i] }
    }

    #[test]
    fn assemble_rebuilds_in_order_and_rejects_mismatches() {
        let pages = Arc::new(Memory);
        let empty = |k| Indexed::<Tree<Memory>>::empty(&pages, vec![ColType::Int; 2], k).unwrap();
        let base = empty(Some(key(0)));
        let ops: Vec<_> =
            (0..1000).map(|i| KeyOp { key: Key::int(i), row: Some(vec![Value::Int(i), Value::Int(i % 11)]) }).collect();
        let (loaded, _) = base.apply(&ops).unwrap().unwrap();
        let defs = base.add_index(&pages, 9, key(1), Global).unwrap().add_index(&pages, 3, key(0), Global).unwrap();
        let tables = |id, t| Tables { map: HashMap::from([(id, t), (4, empty(None))]) };
        let rows = tables(1, loaded.clone());
        let schema = tables(1, defs.clone());
        let result = rows.clone().assemble(&pages, &schema, Global).unwrap();
        assert_eq!(result.get(4).unwrap().row_count(), 0);
        let indexed = result.indexed(1).unwrap();
        assert_eq!(indexed.rows().row_count(), ops.len());
        let actual: Vec<_> = indexed.indexes().iter().map(|ix| (ix.id, ix.tree.row_count())).collect();
        assert_eq!(actual, [(9, ops.len()), (3, ops.len())]);
        let wrong_type =
            Indexed::<Tree<Memory>>::empty(&pages, vec![ColType::Int, ColType::Text], Some(key(0))).unwrap();
        for wrong in [
            Tables::empty(),
            tables(2, defs),
            tables(1, loaded),
            tables(1, empty(None)),
            tables(1, empty(Some(key(1)))),
            tables(1, wrong_type),
        ] {
            assert!(matches!(rows.clone().assemble(&pages, &wrong, Global), Err(StorageError::Corrupt)));
        }
        assert!(matches!(result.assemble(&pages, &schema, Global), Err(StorageError::Corrupt)));
    }
}
