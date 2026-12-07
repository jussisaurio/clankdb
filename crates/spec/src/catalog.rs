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

/// A table definition. `pk` lists the PRIMARY KEY columns, in key order;
/// the row key is their encoding (`table_key`). Empty means the table is
/// keyed by a hidden INTEGER rowid.
#[derive(Debug)]
pub struct TableDef {
    pub id: u32,
    pub name: Vec<u8>,
    pub cols: Vec<ColDef>,
    pub pk: Vec<u32>,
}

pub type ColDefV = (Seq<u8>, ColType, bool);

pub type TableDefV = (u32, Seq<u8>, Seq<ColDefV>, Seq<u32>);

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
        (self.id, self.name@, self.cols.deep_view(), self.pk@)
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
        TableDef { id: self.id, name: self.name.clone(), cols: self.cols.clone(), pk: self.pk.clone() }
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
