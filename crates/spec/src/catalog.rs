use crate::key::*;
use crate::keyenc::*;
use crate::value::*;
use vstd::prelude::*;

verus! {

#[derive(Debug)]
pub struct ColDef {
    pub name: Vec<u8>,
    pub ty: ColType,
    pub not_null: bool,
}

/// A table or index definition. For a table (`on` 0), `pk` lists the
/// PRIMARY KEY columns, in key order; the row key is their encoding
/// (`table_key`). Empty means the table is keyed by a hidden INTEGER
/// rowid. For an index on the table `on`, `cols` are the indexed columns,
/// in key order, and `pk` their positions in that table's rows; the index
/// key is their encoding (`index_def`) followed by the row's table key.
/// `unique` is set on an index whose keys are unique, which the
/// transactions check.
#[derive(Debug)]
pub struct TableDef {
    pub id: u32,
    pub name: Vec<u8>,
    pub cols: Vec<ColDef>,
    pub pk: Vec<u32>,
    pub on: u32,
    pub unique: bool,
}

pub type ColDefV = (Seq<u8>, ColType, bool);

pub type TableDefV = (u32, Seq<u8>, Seq<ColDefV>, Seq<u32>, u32, bool);

impl View for ColDef {
    type V = ColDefV;

    open spec fn view(&self) -> ColDefV {
        (self.name@, self.ty, self.not_null)
    }
}

impl DeepView for ColDef {
    type V = ColDefV;

    open spec fn deep_view(&self) -> ColDefV {
        self@
    }
}

impl View for TableDef {
    type V = TableDefV;

    open spec fn view(&self) -> TableDefV {
        (self.id, self.name@, self.cols.deep_view(), self.pk@, self.on, self.unique)
    }
}

impl DeepView for TableDef {
    type V = TableDefV;

    open spec fn deep_view(&self) -> TableDefV {
        self@
    }
}

/// The key of a table: its PRIMARY KEY columns in key order, each NOT NULL
/// ASC (`None`: the table is keyed by a hidden rowid). A key column outside
/// the row gives a key that no row has.
pub open spec fn table_key(d: TableDefV) -> Option<KeyDefV> {
    if d.3.len() == 0 {
        None
    } else {
        Some(
            KeyDefV {
                cols: d.3.map_values(|p: u32| pk_col(d, p)),
                idx: d.3.map_values(|p: u32| p as nat),
            },
        )
    }
}

/// The key column of the column at position `p`: its type, NOT NULL, ASC.
pub open spec fn pk_col(d: TableDefV, p: u32) -> KeyCol {
    KeyCol {
        ty: if p < d.2.len() {
            d.2[p as int].1
        } else {
            ColType::Int
        },
        desc: false,
        nullable: false,
    }
}

/// The key columns of the index `d`: its columns ASC, nullable unless NOT
/// NULL, at the positions `pk` in the table's rows.
pub open spec fn index_def(d: TableDefV) -> KeyDefV {
    KeyDefV { cols: d.2.map_values(|c: ColDefV| index_col(c)), idx: d.3.map_values(|p: u32| p as nat) }
}

pub open spec fn index_col(c: ColDefV) -> KeyCol {
    KeyCol { ty: c.1, desc: false, nullable: !c.2 }
}

pub open spec fn opt_def_view(d: Option<KeyDef>) -> Option<KeyDefV> {
    match d {
        Some(d) => Some(d@),
        None => None,
    }
}

impl TableDef {
    /// `table_key` at run time.
    pub fn key_def(&self) -> (r: Option<KeyDef>)
        ensures
            opt_def_view(r) == table_key(self@),
    {
        if self.pk.len() == 0 {
            return None;
        }
        let mut cols: Vec<KeyCol> = Vec::with_capacity(self.pk.len());
        let mut idx: Vec<usize> = Vec::with_capacity(self.pk.len());
        let ghost d = self@;
        let mut i: usize = 0;
        while i < self.pk.len()
            invariant
                d == self@,
                0 < self.pk.len(),
                i <= self.pk.len(),
                cols@.len() == i,
                idx@.len() == i,
                forall|j: int| 0 <= j < i ==> #[trigger] cols@[j] == pk_col(d, d.3[j]),
                forall|j: int| 0 <= j < i ==> #[trigger] idx@[j] as nat == d.3[j] as nat,
            decreases self.pk.len() - i,
        {
            let p = self.pk[i];
            let ty = if (p as usize) < self.cols.len() {
                assert(d.2[p as int] == self.cols@[p as int]@);
                self.cols[p as usize].ty
            } else {
                ColType::Int
            };
            cols.push(KeyCol { ty, desc: false, nullable: false });
            idx.push(p as usize);
            i += 1;
        }
        let r = KeyDef { cols, idx };
        assert(r@.cols =~= table_key(d)->Some_0.cols);
        assert(r@.idx =~= table_key(d)->Some_0.idx);
        Some(r)
    }

    /// `index_def` at run time.
    pub fn index_def(&self) -> (r: KeyDef)
        ensures
            r@ == index_def(self@),
    {
        let mut cols: Vec<KeyCol> = Vec::with_capacity(self.cols.len());
        let ghost d = self@;
        let mut i: usize = 0;
        while i < self.cols.len()
            invariant
                d == self@,
                i <= self.cols.len(),
                cols@.len() == i,
                forall|j: int| 0 <= j < i ==> #[trigger] cols@[j] == index_col(d.2[j]),
            decreases self.cols.len() - i,
        {
            assert(d.2[i as int] == self.cols@[i as int]@);
            let c = &self.cols[i];
            cols.push(KeyCol { ty: c.ty, desc: false, nullable: !c.not_null });
            i += 1;
        }
        let mut idx: Vec<usize> = Vec::with_capacity(self.pk.len());
        let mut j: usize = 0;
        while j < self.pk.len()
            invariant
                d == self@,
                j <= self.pk.len(),
                idx@.len() == j,
                forall|k: int| 0 <= k < j ==> #[trigger] idx@[k] as nat == d.3[k] as nat,
            decreases self.pk.len() - j,
        {
            idx.push(self.pk[j] as usize);
            j += 1;
        }
        let r = KeyDef { cols, idx };
        assert(r@.cols =~= index_def(d).cols);
        assert(r@.idx =~= index_def(d).idx);
        r
    }
}

/// Catalog id 0 is reserved: the catalog itself is modelled as the single
/// key (CATALOG_TABLE, CATALOG_KEY) for isolation purposes.
pub const CATALOG_TABLE: u32 = 0;

pub const CATALOG_KEY: i64 = 0;

} // verus!

impl Clone for ColDef {
    fn clone(&self) -> Self {
        ColDef { name: self.name.clone(), ty: self.ty, not_null: self.not_null }
    }
}

impl Clone for TableDef {
    fn clone(&self) -> Self {
        TableDef {
            id: self.id,
            name: self.name.clone(),
            cols: self.cols.clone(),
            pk: self.pk.clone(),
            on: self.on,
            unique: self.unique,
        }
    }
}

impl TableDef {
    pub fn schema(&self) -> Vec<ColType> {
        self.cols.iter().map(|c| c.ty).collect()
    }

    pub fn name_str(&self) -> String {
        String::from_utf8_lossy(&self.name).into_owned()
    }
}
