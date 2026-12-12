//! Reconstitute a base table before replaying index definitions. Bind
//! the id, schema and primary key together before accepting any leaves.
use super::*;

verus! {

broadcast use {vstd::std_specs::hash::group_hash_axioms, vstd::laws_eq::group_laws_eq};

/// Inspect only validity, even for arbitrarily wide text.
fn all_present(col: &Column) -> (ok: bool)
    ensures ok ==> forall|i: int| 0 <= i < col.spec_len() ==> #[trigger] col.val(i) != Val::Null,
{
    let valid = match col {
        Column::Int { valid, .. } => valid,
        Column::Text { valid, .. } => valid,
    };
    let mut i = 0;
    while i < valid.len()
        invariant i <= valid.len(), forall|j: int| 0 <= j < i ==> #[trigger] valid@[j],
        decreases valid.len() - i,
    {
        if !valid[i] { return false; }
        i += 1;
    }
    true
}

pub struct TableLoader<P: Pages> {
    id: u32,
    tree: TreeLoader<P>,
    required: Vec<bool>,
}

impl<P: Pages> TableLoader<P> {
    pub closed spec fn required(&self) -> Seq<bool> { self.required@ }
    pub closed spec fn id(&self) -> u32 { self.id }
    pub closed spec fn table(&self) -> TableV {
        (self.tree.schema(), self.tree.key_view(), self.tree.entries(), Seq::empty())
    }

    pub fn new(pages: Arc<P>, def: &TableDef) -> (r: Option<Self>)
        ensures
            r is Some <==> def.id != 0 && def.on == 0,
            r matches Some(l) ==> l.required() == def@.2.map_values(|c: ColDefV| c.2),
            r matches Some(l) ==> l.id() == def.id && l.table() == (
                def_schema(def@), table_key(def@), Seq::<Entry>::empty(), Seq::<(u32, KeyDefV)>::empty(),
            ),
    {
        if def.id == 0 || def.on != 0 { return None; }
        let tree = TreeLoader::new(pages, schema_of(def), def.key_def());
        assert(tree.entries() =~= Seq::<Entry>::empty());
        let mut required = Vec::with_capacity(def.cols.len());
        while required.len() < def.cols.len()
            invariant
                required.len() <= def.cols.len(),
                forall|c: int| 0 <= c < required.len() ==> #[trigger] required@[c] == def@.2[c].2,
            decreases def.cols.len() - required.len(),
        {
            let c = required.len();
            assert(def@.2[c as int] == def.cols@[c as int]@);
            required.push(def.cols[c].not_null);
        }
        assert(required@ =~= def@.2.map_values(|c: ColDefV| c.2));
        Some(Self { id: def.id, tree, required })
    }

    pub fn push(self, leaf: Arc<Leaf>) -> (r: Result<Self, StorageError>)
        ensures
            r matches Ok(l) ==> l.required() == self.required() &&
                forall|c: int, i: int| 0 <= c < self.required().len() && self.required()[c]
                    && 0 <= i < leaf.entries().len() ==> #[trigger] leaf.entries()[i].1[c] != Val::Null,
            r matches Ok(l) ==> l.id() == self.id() && l.table() == (
                self.table().0, self.table().1, self.table().2 + leaf.entries(), self.table().3,
            ) && leaf.schema() == self.table().0,
    {
        if leaf.ncols() != self.required.len() { return Err(StorageError::Corrupt); }
        let mut c = 0;
        while c < self.required.len()
            invariant
                c <= self.required.len() == leaf.schema().len(),
                forall|j: int, i: int| 0 <= j < c && self.required@[j]
                    && 0 <= i < leaf.entries().len() ==> #[trigger] leaf.entries()[i].1[j] != Val::Null,
            decreases self.required.len() - c,
        {
            if self.required[c] {
                let col = leaf.column(c);
                if !all_present(col) { return Err(StorageError::Corrupt); }
                assert forall|i: int| 0 <= i < leaf.entries().len() implies
                    #[trigger] leaf.entries()[i].1[c as int] != Val::Null by {
                    assert(col.val(i) == leaf.entries()[i].1[c as int]);
                }
            }
            c += 1;
        }
        Ok(Self { id: self.id, tree: self.tree.push(leaf)?, required: self.required })
    }

    /// Never overwrite an earlier table. No index roots are trusted.
    pub fn install(self, tables: Tables<Tree<P>>) -> (r: Option<Tables<Tree<P>>>)
        ensures
            r is Some <==> !tables@.contains_key(self.id()),
            r matches Some(t) ==> t@ == tables@.insert(self.id(), self.table()),
    {
        proof {
            use_type_invariant(&tables);
            lemma_inv(&tables.map);
        }
        let ghost prior = tables@;
        if tables.map.contains_key(&self.id) { return None; }
        let rows = Keyed::from_pages(self.tree);
        let t = Indexed::new(rows);
        let mut map = tables.map;
        map.insert(self.id, t);
        let result = Tables { map };
        assert(result@ =~= prior.insert(self.id(), self.table()));
        Some(result)
    }
}

}
