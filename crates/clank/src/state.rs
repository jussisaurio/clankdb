//! Database state values and THE apply functions.
//!
//! A `DbState` is an immutable snapshot: the catalog plus the tables
//! (`clank_state::Tables`, one persistent table version per table).
//! The commit lane applies verified parts through `Tables::apply_parts`.
//! Recovery hands checkpoint and WAL batches to `ReplayTables::replay`.
//! A batch boundary may split a run of writes. Applying both halves
//! has the original effect (`lemma_apply_log_cat`). Writes go
//! through the verified `Keyed::apply_checked`, which runs the certifying
//! checks `ops_pk_ok` and `ops_valid` and then `Storage::apply`.
//!
//! Experimental snapshot restore also installs checked base tables with
//! `TableLoader` before applying the index definitions through replay.
//! The catalog (names and scopes) is glue: [`apply_parts`], `ReplayState::apply` and
//! [`replay_records`] apply the table definitions among the parts to it.
use crate::catalog::Catalog;
use crate::error::{Error, Result};
use crate::pages::PageCache;
use clank_spec::TableDef;
use clank_state::{ReplayError, Tables};
use clank_wal::{EpochRecord, LogOp, RecordPart};
use std::alloc::Global;
use std::sync::Arc;

/// The storage backend of every table. This is the one place the engine
/// names it; every table operation goes through `Keyed`, which reaches the
/// backend only through the verified `Storage` trait, and the backend has
/// no other public operations.
pub type Backend = clank_store::Tree<PageCache>;

/// A table version: the backend, wrapped in the verified `Keyed`, whose
/// type invariant is that every row's key is the encoding of its
/// primary-key columns.
pub type Table = clank_store::Keyed<Backend>;

#[derive(Clone)]
pub struct DbState {
    /// Last epoch reflected in this state.
    pub epoch: u64,
    pub catalog: Arc<Catalog>,
    /// The table versions, installed by verified loading or replay.
    pub tables: Tables<Backend>,
    /// Where every table keeps its leaves.
    pub pages: Arc<PageCache>,
    pub(crate) scan_policy: Option<Arc<dyn crate::ScanPolicy>>,
}

impl DbState {
    /// The empty database, with tables in `pages`.
    pub fn new(pages: Arc<PageCache>) -> DbState {
        DbState { epoch: 0, catalog: Arc::default(), tables: Tables::empty(), pages, scan_policy: None }
    }

    /// A copy that shares the tables but owns its catalog, so that
    /// reference counts touched per statement live in memory private to
    /// one connection.
    pub fn private_copy(&self) -> DbState {
        self.with_catalog(Arc::new(self.catalog.deep_clone()))
    }

    fn with_catalog(&self, catalog: Arc<Catalog>) -> DbState {
        DbState {
            epoch: self.epoch,
            catalog,
            tables: self.tables.clone(),
            pages: self.pages.clone(),
            scan_policy: self.scan_policy.clone(),
        }
    }

    pub fn tree(&self, id: u32) -> Option<&Arc<Table>> {
        self.tables.get(id)
    }

    pub fn table(&self, name: &str) -> Option<(&Arc<TableDef>, &Arc<Table>)> {
        let def = self.catalog.lookup(name)?;
        Some((def, self.tables.get(def.id)?))
    }
}

/// Keep the published snapshot paired with a private copy derived only
/// from that snapshot. Neither side can be replaced independently.
#[derive(Default)]
pub(crate) struct SessionSnapshot(Option<(Arc<DbState>, Arc<DbState>)>);

impl SessionSnapshot {
    pub(crate) fn lookup(&self, current: &Arc<DbState>) -> Option<Arc<DbState>> {
        let (shared, private) = self.0.as_ref()?;
        Arc::ptr_eq(shared, current).then(|| private.clone())
    }

    pub(crate) fn refresh(&mut self, current: Arc<DbState>) -> Arc<DbState> {
        // The prior snapshot pins the catalog allocation. DDL uses
        // Arc::make_mut, so identity covers scopes, indexes and next_id.
        // Always take tables and epoch from the new publication.
        let copy = match &self.0 {
            Some((shared, private)) if Arc::ptr_eq(&shared.catalog, &current.catalog) => {
                current.with_catalog(private.catalog.clone()) // trust-site:catalog.reuse
            },
            _ => current.private_copy(),
        };
        let private = Arc::new(copy);
        self.0 = Some((current, private.clone()));
        private
    }
}

/// Apply the table definition of `op`, if any, to the catalog.
fn catalog_op(catalog: &mut Arc<Catalog>, op: &LogOp) -> Result<()> {
    match op {
        LogOp::CreateTable(def) => {
            Arc::make_mut(catalog).create(def.clone()).map_err(|e| Error::Corrupt(e.to_string()))
        },
        LogOp::DropTable { table } => match Arc::make_mut(catalog).drop_table(*table) {
            Some(_) => Ok(()),
            None => Err(Error::Corrupt(format!("drop of unknown table {table}"))),
        },
        LogOp::Put { .. } | LogOp::Del { .. } => Ok(()),
    }
}

fn replay_error(e: ReplayError) -> Error {
    match e {
        ReplayError::Invalid => Error::Corrupt("a logged operation does not apply to the tables".into()),
        ReplayError::Storage(e) => e.into(),
    }
}

/// Apply the table definitions among `parts` to the catalog, in order.
fn catalog_parts(catalog: &mut Arc<Catalog>, parts: &[RecordPart]) -> Result<()> {
    for part in parts {
        if let RecordPart::Op(op) = part {
            catalog_op(catalog, op)?;
        }
    }
    Ok(())
}

/// Apply the operations of an epoch record, given in parts, in order: the
/// table definitions to the catalog, then the parts to the tables through
/// the verified `Tables::apply_parts`. On an error, `state` is partly
/// changed; the callers drop it.
pub fn apply_parts(state: &mut DbState, parts: &[RecordPart]) -> Result<()> {
    catalog_parts(&mut state.catalog, parts)?;
    state.tables.apply_parts(&state.pages, parts, Global).map_err(replay_error)
}

/// Replay the records `recs`, one by one, in order: each to the tables
/// through the verified `Tables::replay`, then its table definitions (from
/// the parts that `Tables::replay` returns) to the catalog. The state's
/// epoch becomes each record's in turn. On an error, `state` is partly
/// changed; the caller drops it.
pub fn replay_records(state: &mut DbState, recs: impl IntoIterator<Item = EpochRecord>) -> Result<()> {
    for rec in recs {
        let epoch = rec.epoch;
        let parts = state.tables.replay(&state.pages, rec, Global).map_err(replay_error)?;
        catalog_parts(&mut state.catalog, &parts)?;
        state.epoch = epoch;
    }
    Ok(())
}

/// No query can observe a table before its indexes have been built.
#[derive(Clone)]
pub(crate) struct ReplayState {
    tables: clank_state::ReplayTables<Backend>,
    catalog: Arc<Catalog>,
    pages: Arc<PageCache>,
}

impl ReplayState {
    pub fn new(pages: Arc<PageCache>) -> Self {
        Self { tables: clank_state::ReplayTables::empty(), catalog: Arc::default(), pages }
    }

    /// The caller discards the entire candidate on error.
    pub fn apply(&mut self, ops: Vec<LogOp>) -> Result<()> {
        let before = std::mem::replace(&mut self.tables, clank_state::ReplayTables::empty());
        let (tables, parts) = before.replay(&self.pages, ops, Global).map_err(replay_error)?;
        self.tables = tables;
        // Observe definitions at the position of each write. Later DDL
        // in this same batch can remove or replace the table.
        for part in parts {
            match part {
                RecordPart::Op(LogOp::CreateTable(def)) => {
                    Arc::make_mut(&mut self.catalog).create(def).map_err(|e| Error::Corrupt(e.to_string()))?;
                },
                RecordPart::Op(op @ LogOp::DropTable { .. }) => catalog_op(&mut self.catalog, &op)?,
                RecordPart::Op(_) => return Err(Error::Corrupt("ungrouped write in replay".into())),
                RecordPart::Writes { table, ops } => {
                    let def =
                        self.catalog.get(table).ok_or_else(|| Error::Corrupt(format!("missing table {table}")))?;
                    if def.cols.iter().any(|c| c.not_null) {
                        let valid = clank_state::constraints::writes_present(def, &ops); // trust-site:recovery.required
                        if !valid {
                            return Err(Error::Corrupt(format!("NULL in required column of table {table}")));
                        }
                    }
                },
            }
        }
        Ok(())
    }

    pub fn finish(self) -> Result<DbState> {
        let tables = self.tables.finish(&self.pages, Global)?;
        // The WAL can temporarily contain equal secondary keys during
        // a legal swap. Only check uniqueness on the final ordered tree.
        let mut remaining = self.catalog.indexes().filter(|d| d.unique).count();
        if remaining != 0 {
            for table in self.catalog.tables() {
                let t =
                    tables.indexed(table.id).ok_or_else(|| Error::Corrupt(format!("missing table {}", table.id)))?;
                for ix in t.indexes() {
                    let def = self
                        .catalog
                        .index(ix.id)
                        .filter(|d| d.on == table.id)
                        .ok_or_else(|| Error::Corrupt(format!("missing definition for index {}", ix.id)))?;
                    if def.unique {
                        let unique = ix.unique(Global)?; // trust-site:recovery.unique
                        if !unique {
                            return Err(Error::Corrupt(format!("duplicate key in unique index {}", def.id)));
                        }
                        remaining =
                            remaining.checked_sub(1).ok_or_else(|| Error::Corrupt("extra unique index".into()))?;
                    }
                }
            }
            if remaining != 0 {
                return Err(Error::Corrupt("missing unique index".into()));
            }
        }
        Ok(DbState { epoch: 0, tables, catalog: self.catalog, pages: self.pages, scan_policy: None })
    }
}
