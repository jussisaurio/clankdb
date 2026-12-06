use crate::value::*;
use vstd::prelude::*;

verus! {

#[derive(Debug)]
pub struct ColDef {
    pub name: Vec<u8>,
    pub ty: ColType,
    pub not_null: bool,
}

/// A table definition. `pk` is the index of the INTEGER PRIMARY KEY column
/// (whose value is the row key); `None` means the table is keyed by a hidden
/// rowid.
#[derive(Debug)]
pub struct TableDef {
    pub id: u32,
    pub name: Vec<u8>,
    pub cols: Vec<ColDef>,
    pub pk: Option<u32>,
}

pub type ColDefV = (Seq<u8>, ColType, bool);

pub type TableDefV = (u32, Seq<u8>, Seq<ColDefV>, Option<u32>);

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
        (self.id, self.name@, self.cols.deep_view(), self.pk)
    }
}

impl DeepView for TableDef {
    type V = TableDefV;

    open spec fn deep_view(&self) -> TableDefV {
        self@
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
        TableDef { id: self.id, name: self.name.clone(), cols: self.cols.clone(), pk: self.pk }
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
