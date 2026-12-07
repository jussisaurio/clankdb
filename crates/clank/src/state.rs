//! Database state values and THE apply function.
//!
//! A `DbState` is an immutable snapshot: catalog plus one persistent table
//! version per table. The committer, log replay and checkpoint load all
//! advance state through exactly one function, [`apply_parts`], so the
//! in-memory state is by construction the replay of the log. The committer
//! applies the parts whose record it logs (the verified `encode_parts`);
//! replay groups a decoded record into parts with [`into_parts`]. The two
//! give the same batches, because the committer never puts two writes
//! parts of one table next to each other. Every batch handed to the
//! verified `Storage::apply` is first certified by the verified
//! `ops_valid` check, which establishes its precondition.
use crate::catalog::Catalog;
use crate::error::{Error, Result};
use crate::pages::PageCache;
use clank_spec::{ops_valid, KeyOp, TableDef};
use clank_store::Storage;
use clank_wal::{LogOp, RecordPart};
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

/// Apply one batch of writes to `table`.
fn apply_batch(state: &mut DbState, table: u32, run: &[KeyOp]) -> Result<()> {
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
    Ok(())
}

/// Apply the operations of an epoch record, given in parts, in order. The
/// writes of a `Writes` part apply as batches: each maximal run of strictly
/// increasing keys is one batch.
pub fn apply_parts(state: &mut DbState, parts: &[RecordPart]) -> Result<()> {
    for part in parts {
        match part {
            RecordPart::Writes { table, ops } => {
                for run in ops.chunk_by(|a, b| a.key < b.key) {
                    apply_batch(state, *table, run)?;
                }
            },
            RecordPart::Op(LogOp::CreateTable(def)) => {
                let id = def.id;
                let empty = Table::new(&state.pages, def.schema())?;
                Arc::make_mut(&mut state.catalog).create(def.clone()).map_err(|e| Error::Corrupt(e.to_string()))?;
                state.trees.insert(id, Arc::new(empty));
            },
            RecordPart::Op(LogOp::DropTable { table }) => {
                if Arc::make_mut(&mut state.catalog).drop_table(*table).is_none() {
                    return Err(Error::Corrupt(format!("drop of unknown table {table}")));
                }
                state.trees.remove(table);
            },
            RecordPart::Op(LogOp::Put { table, key, row }) => {
                apply_batch(state, *table, &[KeyOp { key: *key, row: Some(row.clone()) }])?;
            },
            RecordPart::Op(LogOp::Del { table, key }) => {
                apply_batch(state, *table, &[KeyOp { key: *key, row: None }])?;
            },
        }
    }
    Ok(())
}

/// Group logged operations into parts: each maximal sequence of writes to
/// one table is one `Writes` part. The parts encode as the same record.
pub fn into_parts(ops: Vec<LogOp>) -> Vec<RecordPart> {
    let mut parts: Vec<RecordPart> = Vec::new();
    for op in ops {
        let (table, op) = match op {
            LogOp::Put { table, key, row } => (table, KeyOp { key, row: Some(row) }),
            LogOp::Del { table, key } => (table, KeyOp { key, row: None }),
            op => {
                parts.push(RecordPart::Op(op));
                continue;
            },
        };
        match parts.last_mut() {
            Some(RecordPart::Writes { table: t, ops }) if *t == table => ops.push(op),
            _ => parts.push(RecordPart::Writes { table, ops: vec![op] }),
        }
    }
    parts
}

/// Apply a sequence of logged operations, in order: the parts that
/// `into_parts` groups them into.
pub fn apply_log_ops(state: &mut DbState, ops: Vec<LogOp>) -> Result<()> {
    apply_parts(state, &into_parts(ops))
}
