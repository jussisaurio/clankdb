//! Database state values and THE apply function.
//!
//! A `DbState` is an immutable snapshot: catalog plus one persistent table
//! version per table. The committer, log replay and checkpoint load all
//! advance state through exactly one function, [`apply_log_ops`], so the
//! in-memory state is by construction the replay of the log. Every batch
//! handed to the verified `Storage::apply` is first certified by the
//! verified `ops_valid` check, which establishes its precondition.
use crate::catalog::Catalog;
use crate::error::{Error, Result};
use crate::pages::PageCache;
use clank_spec::{ops_valid, KeyOp, TableDef};
use clank_store::Storage;
use clank_wal::LogOp;
use std::collections::HashMap;
use std::sync::Arc;

/// The storage backend. This is the one place the engine names it; every
/// table operation goes through the verified `Storage` trait, and the
/// backend has no other public operations.
pub type Table = clank_store::Tree<PageCache>;

#[derive(Clone)]
pub struct DbState {
    /// Last epoch reflected in this state.
    pub epoch: u64,
    pub catalog: Arc<Catalog>,
    pub trees: HashMap<u32, Arc<Table>>,
    /// Where every table keeps its leaves.
    pub pages: Arc<PageCache>,
}

impl DbState {
    /// The empty database, with tables in `pages`.
    pub fn new(pages: Arc<PageCache>) -> DbState {
        DbState { epoch: 0, catalog: Arc::default(), trees: HashMap::new(), pages }
    }

    /// A copy that shares the trees but owns its catalog, so that reference
    /// counts touched per statement live in memory private to one
    /// connection.
    pub fn private_copy(&self) -> DbState {
        DbState {
            epoch: self.epoch,
            catalog: Arc::new(self.catalog.deep_clone()),
            trees: self.trees.clone(),
            pages: self.pages.clone(),
        }
    }

    pub fn tree(&self, id: u32) -> Option<&Arc<Table>> {
        self.trees.get(&id)
    }

    pub fn table(&self, name: &str) -> Option<(&Arc<TableDef>, &Arc<Table>)> {
        let def = self.catalog.lookup(name)?;
        Some((def, self.trees.get(&def.id)?))
    }
}

fn flush(state: &mut DbState, table: u32, run: &mut Vec<KeyOp>) -> Result<()> {
    if run.is_empty() {
        return Ok(());
    }
    let tree = state.trees.get(&table).ok_or_else(|| Error::Corrupt(format!("write to unknown table {table}")))?;
    // Certifying check: establishes `ops_sorted` and `ops_fit` for the
    // verified `apply`.
    if !ops_valid(run, tree.schema_exec()) {
        return Err(Error::Corrupt(format!("invalid write batch for table {table}")));
    }
    let next = tree.apply(run)?;
    state.trees.insert(table, Arc::new(next));
    run.clear();
    Ok(())
}

/// Apply a sequence of logged operations, in order. Consecutive Put/Del ops
/// on one table with strictly increasing keys form one batch.
pub fn apply_log_ops(state: &mut DbState, ops: Vec<LogOp>) -> Result<()> {
    let mut run: Vec<KeyOp> = Vec::new();
    let mut run_table = 0u32;
    for op in ops {
        match op {
            LogOp::CreateTable(def) => {
                flush(state, run_table, &mut run)?;
                let id = def.id;
                let empty = Table::new(&state.pages, def.schema())?;
                Arc::make_mut(&mut state.catalog).create(def).map_err(|e| Error::Corrupt(e.to_string()))?;
                state.trees.insert(id, Arc::new(empty));
            },
            LogOp::DropTable { table } => {
                flush(state, run_table, &mut run)?;
                if Arc::make_mut(&mut state.catalog).drop_table(table).is_none() {
                    return Err(Error::Corrupt(format!("drop of unknown table {table}")));
                }
                state.trees.remove(&table);
            },
            LogOp::Put { table, key, row } => {
                if table != run_table || run.last().is_some_and(|o| o.key >= key) {
                    flush(state, run_table, &mut run)?;
                    run_table = table;
                }
                run.push(KeyOp { key, row: Some(row) });
            },
            LogOp::Del { table, key } => {
                if table != run_table || run.last().is_some_and(|o| o.key >= key) {
                    flush(state, run_table, &mut run)?;
                    run_table = table;
                }
                run.push(KeyOp { key, row: None });
            },
        }
    }
    flush(state, run_table, &mut run)
}
