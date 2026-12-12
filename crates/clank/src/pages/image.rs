//! Append-only images of one tree. The owner supplies an exclusive data file
//! and publishes the returned root separately, after syncing the directory.
//! Only the directory and one leaf at a time need be buffered. The SQL
//! checkpointer still uses logical records until catalog publication is ready.
use super::{Page, PageCache};
use crate::vfs::{read_exact_at, VFile};
use crate::{Error, Result};
use clank_spec::{ColType, KeyDef};
use clank_store::{Keyed, Leaf, Pages, Tree, TreeLoader};
use clank_wal::{decode_page, encode_page, BLOCK_SIZE, PAGE_HDR};
use std::collections::HashMap;
use std::sync::{Arc, Weak};

type Table = Keyed<Tree<PageCache>>;
type Reuse = HashMap<u64, (Weak<Page>, Address)>;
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

/// Reuse is scoped to the same file and the exact immutable page allocation.
/// Weak references prevent address reuse without pinning cache frames.
pub struct TreeFile {
    file: Arc<dyn VFile>,
    previous: Reuse,
}

struct Writer<'a> {
    file: &'a dyn VFile,
    block: u64,
    epoch: u64,
    frame: Vec<u8>,
}

fn check_frame_size(len: usize) -> Result<()> {
    len.checked_add(PAGE_HDR).and_then(|n| n.checked_add(BLOCK_SIZE)).ok_or(Error::OutOfMemory)?;
    Ok(())
}

impl Writer<'_> {
    fn write(&mut self, data: &[u8]) -> Result<Address> {
        let block = self.block;
        check_frame_size(data.len())?;
        self.frame.clear();
        encode_page(block, self.epoch, data, &mut self.frame);
        let size = number(self.frame.len())?;
        let crc = decode_page(&self.frame, block).ok_or_else(corrupt)?.crc;
        let start = offset(block)?;
        self.block = start.checked_add(size).ok_or_else(corrupt)?.div_ceil(number(BLOCK_SIZE)?);
        self.file.write_at(start, &self.frame)?;
        Ok(Address { block, epoch: self.epoch, size, crc })
    }
}

impl TreeFile {
    pub fn new(file: Arc<dyn VFile>) -> Self {
        Self { file, previous: HashMap::new() }
    }

    /// Sync changed leaves and their ordered directory. A failed write
    /// leaves the old directory and reuse map untouched.
    pub fn append(&mut self, cache: &PageCache, tree: &Table, epoch: u64) -> Result<TreeRoot> {
        let file = self.file.as_ref();
        let block = file.len()?.div_ceil(number(BLOCK_SIZE)?);
        let writer = Writer { file, block, epoch, frame: Vec::new() };
        let mut dir = MAGIC.to_vec();
        dir.extend(number(tree.row_count())?.to_le_bytes());
        let initial = (writer, dir, Reuse::new(), Vec::new());
        let (mut writer, dir, next, _) =
            tree.fold_pages(initial, &|(mut writer, mut dir, mut next, mut data), r| {
                let page = r.page();
                if !Arc::ptr_eq(&page.cache, &cache.0) {
                    return Err(corrupt());
                }
                let weak = Arc::downgrade(page);
                let addr = match self.previous.get(&page.pno) {
                    Some((old, a)) if old.ptr_eq(&weak) && a.epoch <= epoch => *a,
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
        let root = writer.write(&dir)?;
        file.sync()?;
        self.previous = next;
        Ok(TreeRoot(root))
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
        let mut directory = Vec::new();
        let mut input = root.0.read(file, file.len()?, &mut directory)?;
        if &take(&mut input)? != MAGIC {
            return Err(corrupt());
        }
        let rows = u64::from_le_bytes(take(&mut input)?);
        let refs = input;
        let mut loader = TreeLoader::new(cache, schema, key);
        let mut buf = Vec::new();
        while !input.is_empty() {
            let addr = Address::parse(&mut input)?;
            if addr.epoch > root.0.epoch {
                return Err(corrupt());
            }
            let bytes = addr.read(file, offset(root.0.block)?, &mut buf)?;
            loader = loader.push(Arc::new(Leaf::decode(bytes)?))?;
        }
        let tree = Keyed::from_pages(loader);
        if number(tree.row_count())? != rows {
            return Err(corrupt());
        }
        let (next, rest) = tree.fold_pages((Reuse::new(), refs), &|(mut next, mut refs), r| {
            let page = r.page();
            let addr = Address::parse(&mut refs)?;
            next.insert(page.pno, (Arc::downgrade(page), addr));
            Ok::<_, Error>((next, refs))
        })?;
        if !rest.is_empty() {
            return Err(corrupt());
        }
        self.previous = next;
        Ok(tree)
    }
}
