//! On-disk layout, recovery and checkpoints.
//!
//! Files (all in one directory):
//! * `MANIFEST`: two 4 KiB superblock slots; the valid one with the higher
//!   sequence number is current.
//! * `log.<g>`: redo log generation `g`: framed epoch records, blocks
//!   numbered from 0 (`frame_record` / `recover`, verified).
//! * `ckpt.<i>`: checkpoint: the full state at `ckpt_epoch`, framed exactly
//!   like a log with generation `i`.
//!
//! The protocol itself (recovery, the log writer, checkpoints) lives in the
//! verified sans-io machines of `clank-durable`, which state and prove its
//! safety properties. This module only executes their IO commands against a
//! [`Vfs`] (`Files`: the one place where file ids meet file names) and
//! applies what recovery replays.
//!
//! Only the database may hand recovered files to the commit pipeline.
//! ```compile_fail,E0603
//! use clank::durability::open_and_recover;
//! ```
#![expect(clippy::disallowed_methods, reason = "driver: listed in checks/effects.txt")]
use crate::error::{Error, Result};
use crate::pages::PAGE_FILE;
use crate::state::{DbState, ReplayState};
use crate::vfs::{VFile, Vfs};
use clank_durable::ckpt::Checkpointer;
use clank_durable::log_stream::LogEvent;
use clank_durable::model::Res;
use clank_durable::recovery::{RCmd, RFail, Recovery};
use clank_durable::stream::CheckpointStream;
use clank_durable::writer::LogWriter;
use clank_durable::{FileId, Io};
use clank_spec::{Key, TableDef, Value};
use clank_store::Pages;
use clank_wal::{LogOp, BLOCK_SIZE};
use std::collections::HashMap;
use std::sync::Arc;

pub const MANIFEST: &str = "MANIFEST";

/// The page file of the page checkpointer. (`pages` is the page cache's.)
pub const DATA: &str = "data";

pub fn log_name(gen: u64) -> String {
    format!("log.{gen:010}")
}

pub fn ckpt_name(id: u64) -> String {
    format!("ckpt.{id:010}")
}

fn parse_name(name: &str, prefix: &str) -> Option<u64> {
    name.strip_prefix(prefix)?.parse().ok()
}

pub fn file_name(f: FileId) -> String {
    match f {
        FileId::Manifest => MANIFEST.to_string(),
        FileId::Log(g) => log_name(g),
        FileId::Ckpt(i) => ckpt_name(i),
        FileId::Pages => DATA.to_string(),
    }
}

/// The file a directory entry is, if it is one of ours under its canonical
/// name.
pub fn file_id(name: &str) -> Option<FileId> {
    if name == MANIFEST {
        return Some(FileId::Manifest);
    }
    if name == DATA {
        return Some(FileId::Pages);
    }
    if let Some(g) = parse_name(name, "log.").filter(|g| log_name(*g) == name) {
        return Some(FileId::Log(g));
    }
    parse_name(name, "ckpt.").filter(|i| ckpt_name(*i) == name).map(FileId::Ckpt)
}

/// The kinds of file in the database directory. Each has a simulator
/// counter of the corrupt reads detected in it
/// ([`FileKind::corrupt_counter`]). The simulation test refuses a file of
/// no kind and requires the counter of each kind it sees, so a new kind of
/// file cannot go untested.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FileKind {
    Manifest,
    Log,
    Ckpt,
    /// The page file ([`PAGE_FILE`]).
    Pages,
}

impl FileKind {
    /// The kind of the file named `name`, if it is one of ours.
    pub fn of(name: &str) -> Option<FileKind> {
        if name == PAGE_FILE {
            return Some(FileKind::Pages);
        }
        Some(match file_id(name)? {
            FileId::Manifest => FileKind::Manifest,
            FileId::Log(_) => FileKind::Log,
            FileId::Ckpt(_) => FileKind::Ckpt,
            // The page checkpointer's page file ([`DATA`]); nothing makes it
            // yet.
            FileId::Pages => FileKind::Pages,
        })
    }

    /// The simulator counter of a corrupt read detected in a file of this
    /// kind.
    pub fn corrupt_counter(self) -> &'static str {
        match self {
            FileKind::Manifest => "corrupt.manifest",
            FileKind::Log => "corrupt.log",
            FileKind::Ckpt => "corrupt.ckpt",
            FileKind::Pages => "corrupt.pages",
        }
    }

    /// The kind of file whose contents recovery found bad, if `why` says
    /// that (and not an I/O error or a bug).
    fn failed(why: &RFail) -> Option<FileKind> {
        match why {
            // No valid superblock, or one that names files that are not
            // there.
            RFail::NoSuperblock | RFail::CkptMissing | RFail::StrayLog(_) => Some(FileKind::Manifest),
            RFail::CkptBlocks(..) | RFail::CkptEpoch => Some(FileKind::Ckpt),
            RFail::EpochGap(..) | RFail::LogCut(..) => Some(FileKind::Log),
            RFail::Io | RFail::Overflow | RFail::Protocol => None,
        }
    }
}

/// Executes the machines' IO commands against a [`Vfs`]: every command is
/// carried out exactly as issued and its result reported back (`Res::Err`
/// for any failure; the error itself is kept for the caller).
pub(crate) struct Files {
    vfs: Arc<dyn Vfs>,
    open: HashMap<FileId, Arc<dyn VFile>>,
    /// The most recent IO error.
    err: Option<Error>,
    /// The buffer of the last `WriteAt`, for reuse.
    pub spare: Option<Vec<u8>>,
}

impl Files {
    pub fn new(vfs: Arc<dyn Vfs>) -> Files {
        Files { vfs, open: HashMap::new(), err: None, spare: None }
    }

    /// A table holding only the handle of `f` (if open here).
    pub fn split(&mut self, f: FileId) -> Files {
        let mut out = Files::new(self.vfs.clone());
        if let Some(h) = self.open.remove(&f) {
            out.open.insert(f, h);
        }
        out
    }

    /// Close `f` (if open).
    pub fn close(&mut self, f: FileId) {
        self.open.remove(&f);
    }

    /// The error behind the last `Res::Err`.
    pub fn take_err(&mut self) -> Error {
        self.err.take().unwrap_or_else(|| Error::Io("I/O failed".into()))
    }

    fn handle(&self, f: FileId) -> std::io::Result<&Arc<dyn VFile>> {
        self.open.get(&f).ok_or_else(|| std::io::Error::other(format!("{} is not open", file_name(f))))
    }

    fn done(&mut self, r: std::io::Result<()>) -> Res {
        match r {
            Ok(()) => Res::Ok,
            Err(e) => {
                self.err = Some(e.into()); // trust-site:io.error
                Res::Err
            },
        }
    }

    fn install(&mut self, f: FileId, result: std::io::Result<Arc<dyn VFile>>) -> Res {
        match result {
            Ok(h) => {
                self.open.insert(f, h);
                Res::Ok
            },
            Err(e) => self.done(Err(e)),
        }
    }

    pub fn run(&mut self, io: Io) -> Res {
        match io {
            Io::List => match self.vfs.list() {
                Ok(names) => {
                    let mut ids = Vec::with_capacity(names.len());
                    let mut other = false;
                    for n in &names {
                        match file_id(n) {
                            Some(f) => ids.push(f),
                            None => other |= n.starts_with("log.") || n.starts_with("ckpt."),
                        }
                    }
                    Res::Names(ids, other)
                },
                Err(e) => self.done(Err(e)),
            },
            Io::Open(f) => self.install(f, self.vfs.open(&file_name(f))),
            Io::CreateNew(f) => self.install(f, self.vfs.create_new(&file_name(f))), // trust-site:recovery.create
            Io::Create(f) => self.install(f, self.vfs.create(&file_name(f))),
            Io::Read(f) => match self.handle(f).and_then(|h| crate::vfs::read_whole_file(h.as_ref())) {
                Ok(v) => Res::Data(v),
                Err(e) => self.done(Err(e)),
            },
            Io::WriteAt(f, off, v) => {
                let r = self.handle(f).and_then(|h| h.write_at(off, &v));
                self.spare = Some(v);
                self.done(r)
            },
            Io::Sync(f) => {
                let r = self.handle(f).and_then(|h| h.sync());
                self.done(r)
            },
            Io::SyncDir => {
                let r = self.vfs.sync_dir();
                self.done(r)
            },
            Io::Remove(f) => {
                self.open.remove(&f);
                let r = self.vfs.remove(&file_name(f));
                self.done(r)
            },
        }
    }
}

/// Everything `open` needs to resume.
pub(crate) struct Recovered {
    pub state: DbState,
    /// The log writer, on a freshly created log generation, and that file.
    pub writer: LogWriter,
    pub log: Files,
    /// The checkpointer and its files (the manifest).
    pub ckpt: Checkpointer,
    pub ckpt_files: Files,
    pub replayed_records: u64,
}

fn recovery_error(why: RFail, files: &mut Files) -> Error {
    match why {
        RFail::Io => files.take_err(),
        RFail::NoSuperblock => Error::Corrupt("no valid superblock in MANIFEST".into()),
        RFail::CkptMissing => Error::Corrupt(format!("checkpoint missing: {}", files.take_err())),
        RFail::CkptBlocks(found, want) => {
            Error::Corrupt(format!("checkpoint has {found} valid blocks, manifest says {want}"))
        },
        RFail::CkptEpoch => Error::Corrupt("checkpoint record with wrong epoch".into()),
        RFail::EpochGap(found, want) => Error::Corrupt(format!("epoch {found} found where {want} expected")),
        RFail::StrayLog(g) => Error::Corrupt(format!("log generation {g} exists past a missing generation")),
        RFail::LogCut(g, b, j, m) => Error::Corrupt(format!(
            "log generation {g} stops at block {b}, but its block {j} was written after {m} blocks were synced"
        )),
        RFail::Overflow => Error::Corrupt("epoch or log generation out of range".into()),
        RFail::Protocol => Error::Io("internal: recovery protocol violation".into()),
    }
}

/// Feed every whole block once, in order, and return the exact partial
/// suffix. Probe EOF even on an empty file. Only the last window can
/// contain a partial block.
fn read_blocks<S>(
    file: &dyn VFile,
    len: u64,
    mut stream: S,
    mut feed: impl FnMut(S, u64, &[u8]) -> Result<S>,
) -> Result<(S, Vec<u8>)> {
    const WINDOW: usize = 16 * BLOCK_SIZE;
    let invalid = || Error::Io("invalid recovery window".into());
    let mut buf = vec![0; usize::try_from(len).unwrap_or(usize::MAX).min(WINDOW)];
    let mut offset = 0u64;
    loop {
        let remaining = len.checked_sub(offset).ok_or_else(invalid)?;
        let n = usize::try_from(remaining).unwrap_or(usize::MAX).min(buf.len());
        let window = buf.get_mut(..n).ok_or_else(invalid)?;
        let end = offset.checked_add(u64::try_from(n).map_err(|_| invalid())?).ok_or_else(invalid)?;
        crate::vfs::read_extent(file, offset, window, end == len)?;
        let (blocks, tail) = window.as_chunks::<BLOCK_SIZE>();
        let mut at = offset;
        for block in blocks {
            stream = feed(stream, at, block)?;
            at = at.checked_add(u64::try_from(BLOCK_SIZE).map_err(|_| invalid())?).ok_or_else(invalid)?;
        }
        if end == len {
            return Ok((stream, tail.to_vec()));
        }
        offset = end;
    }
}

/// Stage one record at a time in the private, disposable state. The file
/// is immutable. A stale size, a bad suffix or a failed sync aborts open
/// before publishing any rows or cleaning up the previous generation.
fn stage_checkpoint(
    file: &dyn VFile,
    state: &mut ReplayState,
    id: u64,
    epoch: u64,
    blocks: u64,
) -> Result<CheckpointStream> {
    use crate::vfs::read_extent;
    let invalid =
        || Error::Corrupt(format!("checkpoint {id} must contain exactly {blocks} valid blocks at epoch {epoch}"));
    let len = file.len()?;
    if blocks.checked_mul(u64::try_from(BLOCK_SIZE).map_err(|_| invalid())?) != Some(len) {
        // Distinguish an inconsistent VFS length from a corrupt file.
        if let Some(last) = len.checked_sub(1) {
            read_extent(file, last, &mut [0], true)?;
        } else {
            read_extent(file, 0, &mut [], true)?;
        }
        return Err(invalid());
    }
    let (stream, _) = read_blocks(file, len, CheckpointStream::new(id, epoch), |stream, _, block| {
        let (next, record) = stream.feed(block).ok_or_else(invalid)?;
        if let Some(rec) = record {
            state.apply(rec.ops)?; // trust-site:recovery.stream
        }
        Ok(next)
    })?;
    if !stream.complete(id, epoch, blocks) {
        return Err(invalid());
    }
    Ok(stream)
}

/// Keep the last complete prefix intact while a WAL group is open. An
/// invalid operation in a torn group must disappear along with the group.
/// A complete group with a replay error invalidates the entire open, but
/// the scanner keeps reading for higher-priority read, mark or epoch errors.
#[derive(Default)]
struct LogReplay {
    pending: Option<Result<ReplayState>>,
    failed: Option<Error>,
}

impl LogReplay {
    fn accept(&mut self, state: &mut ReplayState, event: LogEvent) -> bool {
        let (epoch, ops) = match event {
            LogEvent::Stage(ops) => (None, ops),
            LogEvent::Commit(epoch, ops) => (Some(epoch), ops),
            LogEvent::Stop => {
                self.pending = None;
                return false;
            },
        };
        if self.failed.is_some() {
            return epoch.is_some();
        }
        // Single-batch records need no rollback snapshot. On failure
        // recovery discards the entire state before it becomes visible.
        if epoch.is_none() && !ops.is_empty() && self.pending.is_none() {
            self.pending = Some(Ok(state.clone()));
        }
        if !ops.is_empty() {
            let target = match self.pending.as_mut() {
                Some(Ok(candidate)) => Some(candidate),
                Some(Err(_)) => None,
                None => Some(&mut *state),
            };
            if let Some(target) = target {
                let result = target.apply(ops); // trust-site:recovery.replay
                if let Err(err) = result {
                    self.pending = Some(Err(err));
                }
            }
        }
        if epoch.is_none() {
            return false;
        }
        match self.pending.take() {
            Some(Ok(candidate)) => *state = candidate,
            Some(Err(err)) => {
                self.failed = Some(err);
                return true;
            },
            None => {},
        }
        true
    }
}

/// Run recovery (`clank_durable::recovery`) on `vfs` and replay what it
/// hands out into private staging tables. In the simulator (`sim`), a
/// failure that bad file contents explain is counted under the file's kind.
pub(crate) fn open_and_recover(
    vfs: &Arc<dyn Vfs>,
    pages: Arc<crate::pages::PageCache>,
    sim: bool,
) -> Result<Recovered> {
    let mut building = Some(ReplayState::new(pages));
    let mut ready = None;
    let mut files = Files::new(vfs.clone());
    let mut m = Recovery::start();
    let mut replayed = 0u64;
    let mut staged_file = None;
    let mut c = m.step();
    let (gen, state) = loop {
        c = match c {
            RCmd::Io(Io::Read(f @ FileId::Ckpt(id))) => {
                let Some((expected, epoch, blocks)) = m.checkpoint_target() else {
                    return Err(recovery_error(RFail::Protocol, &mut files));
                };
                if id != expected {
                    return Err(recovery_error(RFail::Protocol, &mut files));
                }
                let state = building.as_mut().ok_or_else(|| recovery_error(RFail::Protocol, &mut files))?;
                let staged = stage_checkpoint(files.handle(f)?.as_ref(), state, id, epoch, blocks);
                if sim && matches!(staged, Err(Error::Corrupt(_))) {
                    crate::sim::count(FileKind::Ckpt.corrupt_counter());
                }
                m.checkpoint_read(staged?)
            },
            RCmd::Io(Io::Read(f @ FileId::Log(_))) => {
                let state = building.as_mut().ok_or_else(|| recovery_error(RFail::Protocol, &mut files))?;
                let file = files.handle(f)?.as_ref();
                let mut replay = LogReplay::default();
                // Only the first rejected block can move the cut. Keep it
                // for a consistency check if no later mark rules out a tear.
                let mut rejected = None;
                let (stream, tail) = read_blocks(file, file.len()?, m.log_stream(), |stream, at, block| {
                    let (next, event) = stream.feed(block).ok_or_else(|| Error::Io("invalid log block".into()))?;
                    if rejected.is_none() && matches!(event, LogEvent::Stop) {
                        rejected = Some((at, block.to_vec()));
                    }
                    if replay.accept(state, event) {
                        replayed = replayed.checked_add(1).ok_or_else(|| Error::Corrupt("too many records".into()))?;
                    }
                    Ok(next)
                })?;
                let cmd = m.log_read(stream, &tail);
                if !matches!(cmd, RCmd::Fail(_)) {
                    if let Some((at, first)) = rejected {
                        // An immutable crash image cannot change between
                        // reads. Never pick either version on disagreement.
                        let mut again = [0; BLOCK_SIZE];
                        crate::vfs::read_extent(file, at, &mut again, false)?; // trust-site:recovery.tail
                        if first.as_slice() != again {
                            if sim {
                                crate::sim::count(FileKind::Log.corrupt_counter());
                            }
                            return Err(Error::Corrupt(format!("inconsistent WAL reads at byte {at}")));
                        }
                    }
                    if let Some(err) = replay.failed {
                        return Err(err);
                    }
                    staged_file = Some(f);
                }
                cmd
            },
            RCmd::Io(io) => {
                // The verified machine creates a fresh log only after
                // syncing all input. Finish every index before that IO.
                if matches!(io, Io::CreateNew(FileId::Log(_))) {
                    let replay = building.take().ok_or_else(|| recovery_error(RFail::Protocol, &mut files))?;
                    ready = Some(replay.finish()?); // trust-site:recovery.finish
                }
                let r = files.run(io);
                if let Some(f) = staged_file.take() {
                    files.close(f);
                }
                m.io_done(r)
            },
            RCmd::Replay(..) => return Err(recovery_error(RFail::Protocol, &mut files)),
            RCmd::Done(_, gen, epoch) => {
                let mut state = ready.ok_or_else(|| recovery_error(RFail::Protocol, &mut files))?;
                state.epoch = epoch;
                break (gen, state);
            },
            RCmd::Fail(why) => {
                if let Some(k) = FileKind::failed(&why).filter(|_| sim) {
                    crate::sim::count(k.corrupt_counter());
                }
                return Err(recovery_error(why, &mut files));
            },
        }
    };
    let Some((writer, ckpt)) = m.finish() else {
        return Err(Error::Io("internal: recovery did not finish".into()));
    };
    let log = files.split(FileId::Log(gen));
    let ckpt_files = files.split(FileId::Manifest);
    Ok(Recovered { state, writer, log, ckpt, ckpt_files, replayed_records: replayed })
}

/// Limit both narrow-row batching and the owned data in wide batches.
/// A row is indivisible. A row over the target gets its own record.
const CKPT_BATCH_BYTES: usize = 1 << 20;
const CKPT_CHUNK: usize = 4096;

/// Enumerate an immutable cut in replay order. The sink owns framing
/// and IO. An error stops traversal before loading another leaf.
pub(crate) fn checkpoint_records(state: &DbState, mut emit: impl FnMut(Vec<LogOp>) -> Result<()>) -> Result<()> {
    let defs: Vec<TableDef> = state.catalog.tables().map(|d| (**d).clone()).collect();
    emit(defs.iter().cloned().map(LogOp::CreateTable).collect())?;
    for def in &defs {
        let tree = state.tables.get(def.id).ok_or_else(|| Error::Corrupt(format!("no table {}", def.id)))?;
        // A whole-table checkpoint needs no range search or pinned
        // window. Release each leaf before resolving the next handle.
        let (_, ops, _) =
            tree.fold_pages((&mut emit, Vec::with_capacity(CKPT_CHUNK), 0usize), &|(sink, mut ops, mut retained),
                                                                                   page|
             -> Result<_> {
                let leaf = state.pages.load(page)?;
                for i in 0..leaf.len() {
                    let row: Vec<Value> = leaf.row(i)?;
                    let key = leaf.key(i);
                    let mut size = std::mem::size_of::<LogOp>().saturating_add(std::mem::size_of_val(row.as_slice()));
                    if let Key::B(b) = &key {
                        size = size.saturating_add(b.len());
                    }
                    for value in &row {
                        if let Value::Text(b) = value {
                            size = size.saturating_add(b.len());
                        }
                    }
                    if !ops.is_empty() && (ops.len() == CKPT_CHUNK || retained.saturating_add(size) > CKPT_BATCH_BYTES)
                    {
                        sink(std::mem::take(&mut ops))?;
                        retained = 0;
                    }
                    retained = retained.saturating_add(size);
                    ops.push(LogOp::Put { table: def.id, key, row });
                }
                Ok((sink, ops, retained))
            })?;
        if !ops.is_empty() {
            emit(ops)?;
        }
    }
    // The indexes, built from the rows when the image is replayed.
    let ixs: Vec<LogOp> = state.catalog.indexes().map(|d| LogOp::CreateTable((**d).clone())).collect();
    if !ixs.is_empty() {
        emit(ixs)?;
    }
    Ok(())
}
