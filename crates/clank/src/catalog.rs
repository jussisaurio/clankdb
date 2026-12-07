//! The schema catalog: an immutable value shared by snapshots.
//!
//! It holds the tables and their indexes. Tables and indexes share one id
//! space and one namespace; an index is a `TableDef` whose `on` names its
//! table (DESIGN.md, S6).
use crate::error::{Error, Result};
use crate::sql::bind::Scope;
use clank_spec::{ColType, TableDef};
use std::collections::{BTreeMap, HashMap};
use std::sync::Arc;

#[derive(Clone, Debug)]
pub struct Catalog {
    tables: BTreeMap<u32, Arc<TableDef>>,
    names: HashMap<String, u32>,
    /// Name-resolution scope of each table (qualified by its own name),
    /// built once per schema change instead of once per statement.
    scopes: BTreeMap<u32, Arc<Scope>>,
    /// The indexes, by id.
    indexes: BTreeMap<u32, Arc<TableDef>>,
    /// Next table or index id to allocate. Id 0 is the catalog itself.
    pub next_id: u32,
}

impl Default for Catalog {
    fn default() -> Self {
        Catalog {
            tables: BTreeMap::new(),
            names: HashMap::new(),
            scopes: BTreeMap::new(),
            indexes: BTreeMap::new(),
            next_id: 1,
        }
    }
}

pub fn norm(name: &str) -> String {
    name.to_ascii_lowercase()
}

/// The column of a one-column INTEGER PRIMARY KEY (SQLite's rowid alias):
/// the row's key is its value, and a NULL inserted into it asks for a new
/// key. A table without one is keyed by its PRIMARY KEY columns, or by a
/// hidden rowid without them.
pub fn rowid_col(def: &TableDef) -> Option<usize> {
    let [p] = def.pk.as_slice() else { return None };
    let c = usize::try_from(*p).ok()?;
    (def.cols.get(c)?.ty == ColType::Int).then_some(c)
}

impl Catalog {
    pub fn get(&self, id: u32) -> Option<&Arc<TableDef>> {
        self.tables.get(&id)
    }

    pub fn lookup(&self, name: &str) -> Option<&Arc<TableDef>> {
        let id = if name.bytes().any(|b| b.is_ascii_uppercase()) {
            self.names.get(&norm(name))
        } else {
            self.names.get(name)
        };
        id.and_then(|id| self.tables.get(id))
    }

    /// A copy that shares no reference-counted allocation with `self`.
    pub fn deep_clone(&self) -> Catalog {
        Catalog {
            tables: self.tables.iter().map(|(&id, d)| (id, Arc::new((**d).clone()))).collect(),
            names: self.names.clone(),
            scopes: self.scopes.iter().map(|(&id, s)| (id, Arc::new((**s).clone()))).collect(),
            indexes: self.indexes.iter().map(|(&id, d)| (id, Arc::new((**d).clone()))).collect(),
            next_id: self.next_id,
        }
    }

    /// The unaliased scope of table `id`.
    pub fn scope(&self, id: u32) -> Option<&Arc<Scope>> {
        self.scopes.get(&id)
    }

    pub fn tables(&self) -> impl Iterator<Item = &Arc<TableDef>> {
        self.tables.values()
    }

    /// The index `id`.
    pub fn index(&self, id: u32) -> Option<&Arc<TableDef>> {
        self.indexes.get(&id)
    }

    /// The indexes, by id.
    pub fn indexes(&self) -> impl Iterator<Item = &Arc<TableDef>> {
        self.indexes.values()
    }

    /// A table or an index is called `name`.
    pub fn has_name(&self, name: &str) -> bool {
        self.names.contains_key(&norm(name))
    }

    pub fn len(&self) -> usize {
        self.tables.len()
    }

    pub fn is_empty(&self) -> bool {
        self.tables.is_empty()
    }

    /// Validate and insert a definition (used by DDL and by replay): a
    /// table, or an index if `on` names its table.
    pub fn create(&mut self, def: TableDef) -> Result<()> {
        if def.id == clank_spec::CATALOG_TABLE {
            return Err(Error::Corrupt("table id 0 is reserved".into()));
        }
        let name = norm(&def.name_str());
        if self.tables.contains_key(&def.id) || self.indexes.contains_key(&def.id) || self.names.contains_key(&name) {
            return Err(Error::Bind(format!("table {} already exists", def.name_str())));
        }
        if def.on != 0 {
            return self.create_index(def, name);
        }
        for (i, &p) in def.pk.iter().enumerate() {
            let col = usize::try_from(p).ok().and_then(|p| def.cols.get(p));
            if col.is_none() || def.pk.iter().take(i).any(|&q| q == p) {
                return Err(Error::Corrupt("bad primary key column".into()));
            }
        }
        self.next_id = self.next_id.max(def.id.saturating_add(1));
        self.scopes.insert(def.id, Arc::new(crate::sql::query::table_scope(&def, &name)));
        self.names.insert(name, def.id);
        self.tables.insert(def.id, Arc::new(def));
        Ok(())
    }

    /// Insert the index `def` (named `name`) of the table `def.on`: one or
    /// more distinct columns of the table, each as the table defines it.
    fn create_index(&mut self, def: TableDef, name: String) -> Result<()> {
        let base = self.tables.get(&def.on).ok_or_else(|| Error::Corrupt("index of an unknown table".into()))?;
        if def.pk.is_empty() || def.pk.len() != def.cols.len() {
            return Err(Error::Corrupt("bad index columns".into()));
        }
        for (i, (&p, c)) in def.pk.iter().zip(&def.cols).enumerate() {
            let col = usize::try_from(p).ok().and_then(|p| base.cols.get(p));
            let same = col.is_some_and(|b| b.name == c.name && b.ty == c.ty && b.not_null == c.not_null);
            if !same || def.pk.iter().take(i).any(|&q| q == p) {
                return Err(Error::Corrupt("bad index column".into()));
            }
        }
        self.next_id = self.next_id.max(def.id.saturating_add(1));
        self.names.insert(name, def.id);
        self.indexes.insert(def.id, Arc::new(def));
        Ok(())
    }

    /// Remove the table `id` and its indexes.
    pub fn drop_table(&mut self, id: u32) -> Option<Arc<TableDef>> {
        let def = self.tables.remove(&id)?;
        self.scopes.remove(&id);
        self.names.remove(&norm(&def.name_str()));
        let gone: Vec<u32> = self.indexes.values().filter(|d| d.on == id).map(|d| d.id).collect();
        for x in gone {
            if let Some(d) = self.indexes.remove(&x) {
                self.names.remove(&norm(&d.name_str()));
            }
        }
        Some(def)
    }
}
