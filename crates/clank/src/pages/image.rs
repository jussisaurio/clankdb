//! Append-only images of one tree or a complete database snapshot.
//! The caller owns an exclusive data file and publishes the returned root
//! separately after syncing the directory. Each tree streams one leaf at
//! a time. Directories, the catalog and routing metadata remain resident.
//! Index rebuilds use the replay path's scan windows. Automatic checkpoints
//! still use logical records until the pager owns root publication.
use super::{Page, PageCache};
use crate::mem::{Budget, MemLimits};
use crate::state::{apply_parts, DbState};
use crate::txn::{RowIds, Txn};
use crate::vfs::{read_exact_at, VFile};
use crate::{sql, Output, QueryResult, Value};
use crate::{Error, Result};
use clank_durable::append::AppendCursor;
use clank_spec::{ColType, KeyDef};
use clank_state::TableLoader;
use clank_store::{Keyed, Leaf, Pages, StorageError, Tree, TreeLoader};
use clank_wal::{crc32c, decode_record, encode_record, EpochRecord, LogOp, RecordPart};
use clank_wal::{decode_page, encode_page, BLOCK_SIZE, PAGE_HDR};
use std::collections::HashMap;
use std::sync::{Arc, Weak};

type Table = Keyed<Tree<PageCache>>;
type Reuse = HashMap<u64, (Weak<Page>, Address)>;
const SNAPSHOT: &[u8; 8] = b"CLSNAP01";
const MAGIC: &[u8; 8] = b"CLTREE01";

fn corrupt() -> Error {
    Error::Corrupt("invalid tree image".into())
}

fn number(n: usize) -> Result<u64> {
    u64::try_from(n).map_err(|_| corrupt())
}

fn offset(block: u64) -> Result<u64> {
    block.checked_mul(number(BLOCK_SIZE)?).ok_or_else(corrupt)
}

#[derive(Clone, Copy)]
struct Address {
    block: u64,
    epoch: u64,
    size: u64,
    crc: u32,
}

fn take<const N: usize>(input: &mut &[u8]) -> Result<[u8; N]> {
    let (a, rest) = input.split_first_chunk().ok_or_else(corrupt)?;
    *input = rest;
    Ok(*a)
}

impl Address {
    fn emit(self, out: &mut Vec<u8>) {
        out.extend(self.block.to_le_bytes());
        out.extend(self.epoch.to_le_bytes());
        out.extend(self.size.to_le_bytes());
        out.extend(self.crc.to_le_bytes());
    }

    fn parse(input: &mut &[u8]) -> Result<Self> {
        Ok(Self {
            block: u64::from_le_bytes(take(input)?),
            epoch: u64::from_le_bytes(take(input)?),
            size: u64::from_le_bytes(take(input)?),
            crc: u32::from_le_bytes(take(input)?),
        })
    }

    fn read<'a>(self, file: &dyn VFile, limit: u64, buf: &'a mut Vec<u8>) -> Result<&'a [u8]> {
        let start = offset(self.block)?;
        if self.size == 0
            || !self.size.is_multiple_of(number(BLOCK_SIZE)?)
            || start.checked_add(self.size).is_none_or(|end| end > limit)
        {
            return Err(corrupt());
        }
        let size = usize::try_from(self.size).map_err(|_| corrupt())?;
        buf.clear();
        buf.try_reserve_exact(size).map_err(|_| Error::OutOfMemory)?;
        buf.resize(size, 0);
        read_exact_at(file, start, buf)?;
        let h = decode_page(buf, self.block).ok_or_else(corrupt)?;
        let end = PAGE_HDR.checked_add(h.len).ok_or_else(corrupt)?;
        let padding = buf.get(end..).ok_or_else(corrupt)?;
        if h.epoch != self.epoch || h.crc != self.crc || padding.len() >= BLOCK_SIZE || padding.iter().any(|&b| b != 0)
        {
            return Err(corrupt());
        }
        buf.get(PAGE_HDR..end).ok_or_else(corrupt)
    }
}

/// Keep this descriptor with the corresponding schema and key definition.
#[derive(Clone, Copy)]
pub struct TreeRoot(Address);

/// An immutable restored cut. The scratch cache must remain exclusive to
/// this process. Query allocations share the supplied database budget.
pub struct Snapshot {
    state: Arc<DbState>,
    memory: Option<Arc<Budget>>,
    limits: MemLimits,
}

impl Snapshot {
    pub fn epoch(&self) -> u64 {
        self.state.epoch
    }

    /// Execute exactly one read-only statement on this fixed snapshot.
    pub fn query(&self, sql: &str, params: &[Value]) -> Result<QueryResult> {
        let mut statements = sql::prepare(sql)?;
        let [stmt] = statements.as_mut_slice() else {
            return Err(Error::Txn("expected one snapshot query".into()));
        };
        if !stmt.is_query() {
            return Err(Error::Txn("snapshot is read-only".into()));
        }
        let mut txn = Txn::begin_query(self.state.clone(), self.memory.as_ref(), self.limits);
        match sql::exec_stmt(&mut txn, &RowIds::default(), stmt, params, &mut 0)? {
            Output::Rows(rows) => Ok(rows),
            _ => Err(Error::Txn("expected a query result".into())),
        }
    }

    /// Consume the cut for subsequent WAL replay.
    pub fn into_state(self) -> DbState {
        Arc::unwrap_or_clone(self.state)
    }
}

/// Reuse is scoped to the same file and the exact immutable page allocation.
/// Weak references prevent address reuse without pinning cache frames.
pub struct TreeFile {
    file: Arc<dyn VFile>,
    previous: Reuse,
    /// Never regress below a root we have synced or validated, even
    /// if length and EOF observations subsequently agree on a lie.
    floor: u64,
}

struct Writer<'a> {
    file: &'a dyn VFile,
    cursor: AppendCursor,
    epoch: u64,
    frame: Vec<u8>,
}

fn check_frame_size(len: usize) -> Result<()> {
    len.checked_add(PAGE_HDR).and_then(|n| n.checked_add(BLOCK_SIZE)).ok_or(Error::OutOfMemory)?;
    Ok(())
}

impl Writer<'_> {
    fn write(&mut self, data: &[u8]) -> Result<Address> {
        let block = self.cursor.block();
        check_frame_size(data.len())?;
        self.frame.clear();
        encode_page(block, self.epoch, data, &mut self.frame);
        let size = number(self.frame.len())?;
        let crc = decode_page(&self.frame, block).ok_or_else(corrupt)?.crc;
        let start = self.cursor.reserve(&self.frame).ok_or_else(corrupt)?;
        self.file.write_at(start, &self.frame)?;
        Ok(Address { block, epoch: self.epoch, size, crc })
    }
}

fn probe(file: &dyn VFile, off: u64) -> Result<usize> {
    loop {
        match file.read_at(off, &mut [0]) {
            Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
            result => return Ok(result?),
        }
    }
}

impl TreeFile {
    pub fn new(file: Arc<dyn VFile>) -> Self {
        Self { file, previous: HashMap::new(), floor: 0 }
    }

    fn writer(&self, epoch: u64) -> Result<Writer<'_>> {
        let file = self.file.as_ref();
        // An understated length would turn an append into an overwrite
        // of a previously published root. Check the last byte and EOF
        // before any writes, including on the first append after reopen.
        let len = file.len()?;
        let last = match len.checked_sub(1) {
            Some(off) => probe(file, off)?,
            None => 0,
        };
        let eof = probe(file, len)?;
        let cursor = AppendCursor::start(len, self.floor, last, eof).ok_or_else(corrupt)?;
        Ok(Writer { file, cursor, epoch, frame: Vec::new() })
    }

    /// Sync changed leaves and their ordered directory. A failed write
    /// leaves the old directory and reuse map untouched.
    pub fn append(&mut self, cache: &PageCache, tree: &Table, epoch: u64) -> Result<TreeRoot> {
        let mut writer = self.writer(epoch)?;
        let mut next = Reuse::new();
        let root = self.append_tree(&mut writer, cache, tree, &mut next)?;
        writer.file.sync()?;
        self.floor = writer.cursor.end();
        self.previous = next;
        Ok(TreeRoot(root))
    }

    fn append_tree(
        &self,
        writer: &mut Writer<'_>,
        cache: &PageCache,
        tree: &Table,
        next: &mut Reuse,
    ) -> Result<Address> {
        let mut dir = MAGIC.to_vec();
        dir.extend(number(tree.row_count())?.to_le_bytes());
        let initial = (writer, dir, next, Vec::new());
        let (writer, dir, _, _) = tree.fold_pages(initial, &|(writer, mut dir, next, mut data), r| {
            let page = r.page();
            if !Arc::ptr_eq(&page.cache, &cache.0) {
                return Err(corrupt());
            }
            let weak = Arc::downgrade(page);
            let addr = match self.previous.get(&page.pno) {
                Some((old, a)) if old.ptr_eq(&weak) && a.epoch <= writer.epoch => *a,
                _ => {
                    data.clear();
                    cache.load(r)?.encode(&mut data);
                    writer.write(&data)?
                },
            };
            addr.emit(&mut dir);
            next.insert(page.pno, (weak, addr));
            Ok((writer, dir, next, data))
        })?;
        writer.write(&dir)
    }

    /// Export all base trees and the catalog under one checksummed root.
    /// The caller persists the returned token separately after syncing
    /// the directory. No part of this operation retires log generations.
    pub(crate) fn append_snapshot(&mut self, state: &DbState) -> Result<Vec<u8>> {
        let mut writer = self.writer(state.epoch)?;
        let mut next = Reuse::new();
        let mut dir = SNAPSHOT.to_vec();
        dir.extend(state.catalog.next_id.to_le_bytes());
        dir.extend(number(state.catalog.len())?.to_le_bytes());
        let mut ops = Vec::new();
        for def in state.catalog.tables() {
            let tree = state.tree(def.id).ok_or_else(corrupt)?;
            let addr = self.append_tree(&mut writer, &state.pages, tree, &mut next)?;
            dir.extend(def.id.to_le_bytes());
            addr.emit(&mut dir);
            ops.push(LogOp::CreateTable((**def).clone()));
        }
        ops.extend(state.catalog.indexes().map(|d| LogOp::CreateTable((**d).clone())));
        encode_record(&EpochRecord { epoch: state.epoch, ops }, &mut dir);
        let root = writer.write(&dir)?;
        let mut token = Vec::new();
        root.emit(&mut token);
        token.extend(crc32c(&token).to_le_bytes());
        writer.file.sync()?;
        self.floor = writer.cursor.end();
        self.previous = next;
        Ok(token)
    }

    /// Validate the complete tree before making any restored page reusable.
    pub fn restore(
        &mut self,
        root: TreeRoot,
        cache: Arc<PageCache>,
        schema: Vec<ColType>,
        key: Option<KeyDef>,
    ) -> Result<Table> {
        let file = self.file.as_ref();
        let mut dir = Vec::new();
        let image = Directory::read(file, root.0, file.len()?, &mut dir)?;
        // A validated root protects the prefix even if a later read fails.
        self.floor = self.floor.max(offset(root.0.block)?.checked_add(root.0.size).ok_or_else(corrupt)?);
        let loader = TreeLoader::new(cache, schema, key);
        let tree = Keyed::from_pages(image.load(file, loader, TreeLoader::push)?);
        let mut next = Reuse::new();
        image.remember(&tree, &mut next)?;
        self.previous = next;
        Ok(tree)
    }

    /// Restore a token from Database::write_snapshot into a fresh page
    /// cache. Rebuild indexes through replay only after all tables pass.
    /// Query limits apply to SQL execution after restore.
    pub fn restore_snapshot(&mut self, token: &[u8], cache: Arc<PageCache>, limits: MemLimits) -> Result<Snapshot> {
        let (body, crc) = token.split_last_chunk::<4>().ok_or_else(corrupt)?;
        if crc32c(body) != u32::from_le_bytes(*crc) {
            return Err(corrupt());
        }
        let mut rest = body;
        let root = Address::parse(&mut rest)?;
        if !rest.is_empty() {
            return Err(corrupt());
        }
        let file = self.file.as_ref();
        let mut dir = Vec::new();
        let mut input = root.read(file, file.len()?, &mut dir)?;
        // A validated root protects the prefix even if a later read fails.
        self.floor = self.floor.max(offset(root.block)?.checked_add(root.size).ok_or_else(corrupt)?);
        if &take(&mut input)? != SNAPSHOT {
            return Err(corrupt());
        }
        let next_id = u32::from_le_bytes(take(&mut input)?);
        let count = usize::try_from(u64::from_le_bytes(take(&mut input)?)).map_err(|_| corrupt())?;
        // Each entry is one table id followed by its frame address.
        let len = count.checked_mul(32).ok_or_else(corrupt)?;
        let (mut refs, catalog) = input.split_at_checked(len).ok_or_else(corrupt)?;
        let record = decode_record(catalog).ok_or_else(corrupt)?;
        if record.epoch != root.epoch || record.ops.len() < count {
            return Err(corrupt());
        }
        let mut state = DbState::new(cache);
        let mut next = Reuse::new();
        let mut directory = Vec::new();
        for (i, op) in record.ops.into_iter().enumerate() {
            let LogOp::CreateTable(def) = op else {
                return Err(corrupt());
            };
            if i < count {
                let id = u32::from_le_bytes(take(&mut refs)?);
                let addr = Address::parse(&mut refs)?;
                if def.id != id || def.on != 0 || def.unique || addr.epoch != root.epoch {
                    return Err(corrupt());
                }
                let loader = TableLoader::new(state.pages.clone(), &def).ok_or_else(corrupt)?;
                Arc::make_mut(&mut state.catalog).create(def).map_err(|_| corrupt())?;
                let image = Directory::read(file, addr, offset(root.block)?, &mut directory)?;
                let loaded = image.load(file, loader, TableLoader::push)?;
                state.tables = loaded.install(state.tables).ok_or_else(corrupt)?;
                image.remember(state.tree(id).ok_or_else(corrupt)?, &mut next)?;
            } else {
                if def.on == 0 {
                    return Err(corrupt());
                }
                let id = def.id;
                apply_parts(&mut state, &[RecordPart::Op(LogOp::CreateTable(def))])?;
                let def = state.catalog.index(id).ok_or_else(corrupt)?;
                if def.unique {
                    let base = state.tables.indexed(def.on).ok_or_else(corrupt)?;
                    let ix = base.indexes().iter().find(|x| x.id == id).ok_or_else(corrupt)?;
                    crate::txn::check_unique_all(ix, def).map_err(|e| match e {
                        Error::Constraint(_) => corrupt(),
                        other => other,
                    })?;
                }
            }
        }
        if !refs.is_empty() || next_id < state.catalog.next_id {
            return Err(corrupt());
        }
        Arc::make_mut(&mut state.catalog).next_id = next_id;
        state.epoch = root.epoch;
        self.previous = next;
        Ok(Snapshot { state: Arc::new(state), memory: Budget::nest(None, limits.database), limits })
    }
}

struct Directory<'a> {
    addr: Address,
    rows: u64,
    refs: &'a [u8],
}

impl<'a> Directory<'a> {
    fn read(file: &dyn VFile, addr: Address, limit: u64, buf: &'a mut Vec<u8>) -> Result<Self> {
        let mut input = addr.read(file, limit, buf)?;
        if &take(&mut input)? != MAGIC {
            return Err(corrupt());
        }
        let rows = u64::from_le_bytes(take(&mut input)?);
        Ok(Self { addr, rows, refs: input })
    }

    fn load<B>(
        &self,
        file: &dyn VFile,
        mut loader: B,
        push: impl Fn(B, Arc<Leaf>) -> std::result::Result<B, StorageError>,
    ) -> Result<B> {
        let mut input = self.refs;
        let mut buf = Vec::new();
        while !input.is_empty() {
            let addr = Address::parse(&mut input)?;
            if addr.epoch > self.addr.epoch {
                return Err(corrupt());
            }
            let bytes = addr.read(file, offset(self.addr.block)?, &mut buf)?;
            loader = push(loader, Arc::new(Leaf::decode(bytes)?))?;
        }
        Ok(loader)
    }

    fn remember(&self, tree: &Table, next: &mut Reuse) -> Result<()> {
        if number(tree.row_count())? != self.rows {
            return Err(corrupt());
        }
        let (_, rest) = tree.fold_pages((next, self.refs), &|(next, mut refs), r| {
            let page = r.page();
            let addr = Address::parse(&mut refs)?;
            next.insert(page.pno, (Arc::downgrade(page), addr));
            Ok::<_, Error>((next, refs))
        })?;
        if !rest.is_empty() {
            return Err(corrupt());
        }
        Ok(())
    }
}
