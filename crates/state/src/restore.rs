//! Reconstitute a base table before replaying index definitions. Bind
//! the id, schema and primary key together before accepting any leaves.
use super::*;

verus! {

broadcast use {vstd::std_specs::hash::group_hash_axioms, vstd::laws_eq::group_laws_eq};

pub struct TableLoader<P: Pages> {
    id: u32,
    tree: TreeLoader<P>,
}

impl<P: Pages> TableLoader<P> {
    pub closed spec fn id(&self) -> u32 { self.id }
    pub closed spec fn table(&self) -> TableV {
        (self.tree.schema(), self.tree.key_view(), self.tree.entries(), Seq::empty())
    }

    pub fn new(pages: Arc<P>, def: &TableDef) -> (r: Option<Self>)
        ensures
            r is Some <==> def.id != 0 && def.on == 0,
            r matches Some(l) ==> l.id() == def.id && l.table() == (
                def_schema(def@), table_key(def@), Seq::<Entry>::empty(), Seq::<(u32, KeyDefV)>::empty(),
            ),
    {
        if def.id == 0 || def.on != 0 { return None; }
        let tree = TreeLoader::new(pages, schema_of(def), def.key_def());
        assert(tree.entries() =~= Seq::<Entry>::empty());
        Some(Self { id: def.id, tree })
    }

    pub fn push(self, leaf: Arc<Leaf>) -> (r: Result<Self, StorageError>)
        ensures
            r matches Ok(l) ==> l.id() == self.id() && l.table() == (
                self.table().0, self.table().1, self.table().2 + leaf.entries(), self.table().3,
            ) && leaf.schema() == self.table().0,
    {
        Ok(Self { id: self.id, tree: self.tree.push(leaf)? })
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
