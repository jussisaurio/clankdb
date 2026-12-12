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
//! [`Vfs`] ([`Files`]: the one place where file ids meet file names) and
//! applies what recovery replays.
#![expect(clippy::disallowed_methods, reason = "driver: listed in checks/effects.txt")]
use crate::error::{Error, Result};
use crate::pages::PAGE_FILE;
use crate::state::{replay_records, DbState};
use crate::vfs::{VFile, Vfs};
use clank_durable::ckpt::{Checkpointer, CkptImage};
use clank_durable::model::Res;
use clank_durable::recovery::{RCmd, RFail, Recovery};
use clank_durable::writer::LogWriter;
use clank_durable::{FileId, Io};
use clank_spec::{Key, TableDef, Value};
use clank_wal::LogOp;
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
pub struct Files {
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
                self.err = Some(e.into());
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

    fn run_recovery(&mut self, io: Io) -> Res {
        // Only a manifest we already inspected can be reinitialized after
        // interrupted bootstrap. Never truncate a name missing from List.
        match io {
            Io::Create(FileId::Manifest) if self.open.contains_key(&FileId::Manifest) => self.run(io),
            Io::Create(f) => self.install(f, self.vfs.create_new(&file_name(f))), // trust-site:recovery.create
            _ => self.run(io),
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
            Io::Create(f) => self.install(f, self.vfs.create(&file_name(f))),
            Io::Read(f) => match self.handle(f).and_then(|h| h.read_all()) {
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
pub struct Recovered {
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

/// Run recovery (`clank_durable::recovery`) on `vfs` and replay what it
/// hands out onto the empty database `state`. In the simulator (`sim`), a
/// failure that bad file contents explain is counted under the file's kind.
pub fn open_and_recover(vfs: &Arc<dyn Vfs>, mut state: DbState, sim: bool) -> Result<Recovered> {
    let mut files = Files::new(vfs.clone());
    let mut m = Recovery::start();
    let mut replayed = 0;
    let mut c = m.step();
    let gen = loop {
        c = match c {
            RCmd::Io(io) => {
                let r = files.run_recovery(io);
                m.io_done(r)
            },
            RCmd::Replay(f, recs) => {
                if matches!(f, FileId::Log(_)) {
                    replayed += recs.len() as u64;
                }
                replay_records(&mut state, recs)?; // trust-site:recovery.replay
                m.step()
            },
            RCmd::Done(_, gen, epoch) => {
                state.epoch = epoch;
                break gen;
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

/// Rows per checkpoint record.
const CKPT_CHUNK: usize = 4096;

/// Serialize `state` as checkpoint `id` (framed with generation `id`).
pub fn checkpoint_image(state: &DbState, id: u64) -> Result<CkptImage> {
    // Refused only past `u64::MAX` blocks.
    let emit = |img: CkptImage, ops: Vec<LogOp>| -> Result<CkptImage> {
        img.push(ops).ok_or_else(|| Error::Io("checkpoint image too large".into()))
    };
    let defs: Vec<TableDef> = state.catalog.tables().map(|d| (**d).clone()).collect();
    let mut img = emit(CkptImage::new(id, state.epoch), defs.iter().cloned().map(LogOp::CreateTable).collect())?;
    for def in &defs {
        let tree = state.tables.get(def.id).ok_or_else(|| Error::Corrupt(format!("no table {}", def.id)))?;
        let mut ops = Vec::with_capacity(CKPT_CHUNK);
        let mut scan = crate::txn::Scan::start(tree, &Key::empty(), &None, state.pages.window(), std::alloc::Global)?;
        loop {
            for s in &scan.slices {
                for i in s.start..s.end {
                    let row: Vec<Value> = s.leaf.row(i)?;
                    ops.push(LogOp::Put { table: def.id, key: s.leaf.key(i), row });
                    if ops.len() == CKPT_CHUNK {
                        img = emit(img, std::mem::take(&mut ops))?;
                    }
                }
            }
            if !scan.advance()? {
                break;
            }
        }
        if !ops.is_empty() {
            img = emit(img, ops)?;
        }
    }
    // The indexes, built from the rows when the image is replayed.
    let ixs: Vec<LogOp> = state.catalog.indexes().map(|d| LogOp::CreateTable((**d).clone())).collect();
    if !ixs.is_empty() {
        img = emit(img, ixs)?;
    }
    Ok(img)
}
