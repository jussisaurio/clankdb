//! Machine-level tests: recovery, the log writer and the checkpointer, driven
//! against an in-memory directory with crash images and IO-error injection.
//!
//! `Disk` keeps, per file, what reads see, what survives a crash, and the
//! writes since the last sync, as `SimVfs` in `crates/clank` does. A scenario
//! opens a fresh database, commits in batches, rotates, and runs three
//! checkpoints interleaved with commits under several schedules. The disk is
//! snapshot before every IO command. For every snapshot the tests build crash
//! images (every combination, up to a cap, of: each non-durable name kept or
//! lost, each unsynced write lost / landed / torn at sector granularity, each
//! removed-but-not-dir-synced file revived) and recover from each, checking:
//!
//! * recovery succeeds and rebuilds exactly the committed state at an epoch
//!   `E` with `acked <= E <= submitted` (P1, P5);
//! * from the extreme images, a crash at every IO of that recovery recovers
//!   again, and so does a crash anywhere in a session that continues from it,
//!   never below what that recovery published (P5).
//!
//! Every IO command is checked as it is issued: log writes go to a generation
//! that did not exist at recovery, whose name is durable, at its end, with
//! exactly the bytes `frame_record` produces (P2); the manifest is written
//! only after the checkpoint it names is synced and dir-synced, in slot
//! `seq % 2`, with `seq` above the durable one (P4), or by recovery with the
//! durable superblock one lower (P5); a file is removed only when the synced
//! manifest does not name it (P4), and by recovery only when no slot of it
//! names the file (P5).
//!
//! IO-error injection fails each IO in turn and checks fail-stop (P3) and
//! recovery from the resulting disk, with and without a crash.
//!
//! The page checkpointer (`pager`) is driven through runs that write pages,
//! free them and reuse them, with refused requests and failed IO.
use std::collections::hash_map::DefaultHasher;
use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::hash::{Hash, Hasher};

use clank_durable::ckpt::{is_named, CCmd, CFail, Checkpointer, CkptImage, ImageEvent, ImagePart};
use clank_durable::log_stream::LogEvent;
use clank_durable::model::{slot_image, Res};
use clank_durable::pager::{PCmd, PFail, PageReq, PageRun, Pager};
use clank_durable::recovery::{pick, RCmd, RFail, Recovery};
use clank_durable::writer::{LogWriter, WCmd, WFail};
use clank_durable::{FileId, Io};
use clank_wal::{decode_superblock, encode_record, frame_record, EpochRecord, LogOp, Superblock, BLOCK_SIZE, SB_SLOT};
use vstd::prelude::Ghost;

const SECTOR: usize = 512;

/// Debug builds run a smaller sweep.
const FULL: bool = !cfg!(debug_assertions);

// ------------------------------------------------------------------ records

/// The operations of epoch `e`. Every fourth epoch's record spans blocks.
fn ops(e: u64) -> Vec<LogOp> {
    let mut v = vec![LogOp::Del { table: (e % 3) as u32, key: clank_wal::Key::W(e) }];
    if e.is_multiple_of(4) {
        v.extend((0..400).map(|i| LogOp::Del { table: 9, key: clank_wal::Key::W(e * 1000 + i) }));
    }
    v
}

fn payload(e: u64) -> Vec<u8> {
    let mut out = Vec::new();
    encode_record(&EpochRecord { epoch: e, ops: ops(e) }, &mut out);
    out
}

// Independent buffered consumer of the incremental stream.
fn assemble(pending: &mut Vec<LogOp>, event: LogEvent) -> Option<EpochRecord> {
    match event {
        LogEvent::Stage(ops) => pending.extend(ops),
        LogEvent::Commit(epoch, ops) => {
            pending.extend(ops);
            return Some(EpochRecord { epoch, ops: std::mem::take(pending) });
        },
        LogEvent::Stop => pending.clear(),
    }
    None
}

type State = BTreeSet<(u32, u64)>;

fn apply(s: &mut State, ops: Vec<LogOp>) {
    for op in ops {
        match op {
            LogOp::Del { table, key: clank_wal::Key::W(key) } => {
                s.insert((table, key));
            },
            _ => panic!("unexpected op"),
        }
    }
}

fn expected(e: u64) -> State {
    let mut s = State::new();
    for x in 1..=e {
        apply(&mut s, ops(x));
    }
    s
}

/// A checkpoint image of the state at `epoch`, built like `checkpoint_records`,
/// and its bytes, framed by hand.
fn ckpt_image(epoch: u64, id: u64) -> (CkptImage, Vec<u8>) {
    let mut out = Vec::new();
    let mut blocks = 0u64;
    let mut img = Some(CkptImage::new(id, epoch));
    let mut emit = |ops: Vec<LogOp>, out: &mut Vec<u8>| {
        let mut p = Vec::new();
        let rec = EpochRecord { epoch, ops };
        encode_record(&rec, &mut p);
        blocks += frame_record(id, blocks, 0, &p, out);
        img = img.take().and_then(|i| i.push(rec.ops));
    };
    emit(vec![], &mut out);
    let keys: Vec<(u32, u64)> = expected(epoch).into_iter().collect();
    for c in keys.chunks(300) {
        emit(c.iter().map(|&(table, key)| LogOp::Del { table, key: clank_wal::Key::W(key) }).collect(), &mut out);
    }
    (img.expect("the image fits"), out)
}

// --------------------------------------------------------------------- disk

type Key = (u8, u64);

/// Writes as (offset, bytes) pieces, in order.
type Writes = Vec<(u64, Vec<u8>)>;

fn key(f: FileId) -> Key {
    match f {
        FileId::Manifest => (0, 0),
        FileId::Log(g) => (1, g),
        FileId::Ckpt(i) => (2, i),
        FileId::Pages => (3, 0),
    }
}

fn fid(k: Key) -> FileId {
    match k.0 {
        0 => FileId::Manifest,
        1 => FileId::Log(k.1),
        2 => FileId::Ckpt(k.1),
        _ => FileId::Pages,
    }
}

fn write_into(buf: &mut Vec<u8>, off: u64, data: &[u8]) {
    let off = off as usize;
    if buf.len() < off + data.len() {
        buf.resize(off + data.len(), 0);
    }
    buf[off..off + data.len()].copy_from_slice(data);
}

#[derive(Clone, Default)]
struct File {
    /// What reads see.
    data: Vec<u8>,
    /// What survives a crash.
    durable: Vec<u8>,
    /// Writes since the last sync, in order.
    unsynced: Writes,
}

#[derive(Clone, Default)]
struct Disk {
    files: BTreeMap<Key, File>,
    /// Names whose existence is durable.
    dnames: BTreeSet<Key>,
    /// Durable files removed since the last directory sync.
    grave: BTreeMap<Key, Vec<u8>>,
    /// IO commands executed.
    ops: usize,
    /// IO command number `fail` returns `Err` and has no effect.
    fail: Option<usize>,
}

/// One choice a crash makes.
enum Dim {
    /// A file whose name is not durable: lost (0) or kept (1).
    Keep(Key),
    /// An unsynced write of a file: which of its pieces land.
    Write(Key, usize, Vec<Writes>),
    /// A removed file whose removal is not durable: gone (0) or back (1).
    Revive(Key),
}

impl Dim {
    fn radix(&self) -> usize {
        match self {
            Dim::Keep(_) | Dim::Revive(_) => 2,
            Dim::Write(_, _, t) => t.len(),
        }
    }
}

/// The ways one write can land: nothing, all of it, or torn.
fn tears(off: u64, w: &[u8]) -> Vec<Writes> {
    let n = w.len().div_ceil(SECTOR);
    let piece = |a: usize, b: usize| (off + (a * SECTOR) as u64, w[a * SECTOR..(b * SECTOR).min(w.len())].to_vec());
    let mut v = vec![vec![], vec![piece(0, n)]];
    if n > 1 {
        v.push(vec![piece(0, 1)]);
        v.push(vec![piece(0, n - 1)]);
        v.push(vec![piece(n - 1, n)]);
        v.push(vec![piece(1, n)]);
    }
    let per_block = BLOCK_SIZE / SECTOR;
    if n > 2 * per_block {
        // The second block is lost, the rest lands.
        v.push(vec![piece(0, per_block), piece(2 * per_block, n)]);
    }
    v
}

fn splitmix(s: &mut u64) -> u64 {
    *s = s.wrapping_add(0x9E3779B97F4A7C15);
    let mut z = *s;
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58476D1CE4E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D049BB133111EB);
    z ^ (z >> 31)
}

impl Disk {
    fn run(&mut self, io: &Io) -> Res {
        let n = self.ops;
        self.ops += 1;
        if self.fail == Some(n) {
            return Res::Err;
        }
        match io {
            Io::List => Res::Names(self.files.keys().map(|&k| fid(k)).collect(), false),
            Io::Open(f) => {
                if self.files.contains_key(&key(*f)) {
                    Res::Ok
                } else {
                    Res::Err
                }
            },
            Io::Read(f) => match self.files.get(&key(*f)) {
                Some(x) => Res::Data(x.data.clone()),
                None => Res::Err,
            },
            Io::CreateNew(f) if self.files.contains_key(&key(*f)) => Res::Err,
            Io::CreateNew(f) | Io::Create(f) => {
                let k = key(*f);
                let named = self.dnames.contains(&k);
                let x = self.files.entry(k).or_default();
                x.data.clear();
                x.unsynced.clear();
                if !named {
                    x.durable.clear();
                }
                Res::Ok
            },
            Io::WriteAt(f, off, b) => match self.files.get_mut(&key(*f)) {
                Some(x) => {
                    write_into(&mut x.data, *off, b);
                    x.unsynced.push((*off, b.clone()));
                    Res::Ok
                },
                None => Res::Err,
            },
            Io::Sync(f) => match self.files.get_mut(&key(*f)) {
                Some(x) => {
                    x.durable = x.data.clone();
                    x.unsynced.clear();
                    Res::Ok
                },
                None => Res::Err,
            },
            Io::SyncDir => {
                self.dnames = self.files.keys().copied().collect();
                self.grave.clear();
                Res::Ok
            },
            Io::Remove(f) => {
                let k = key(*f);
                match self.files.remove(&k) {
                    Some(x) => {
                        if self.dnames.contains(&k) {
                            self.grave.insert(k, x.durable);
                        }
                        Res::Ok
                    },
                    None => Res::Err,
                }
            },
        }
    }

    /// The superblock a recovery would pick from the durable manifest.
    fn durable_sb(&self) -> Option<Superblock> {
        self.files.get(&(0, 0)).and_then(|f| pick(&f.durable))
    }

    fn put(&mut self, k: Key, data: Vec<u8>) {
        self.files.insert(k, File { data: data.clone(), durable: data, unsynced: vec![] });
        self.dnames.insert(k);
    }

    fn dims(&self) -> Vec<Dim> {
        let mut v = Vec::new();
        for (k, f) in &self.files {
            if !self.dnames.contains(k) {
                v.push(Dim::Keep(*k));
            }
            for (i, (off, w)) in f.unsynced.iter().enumerate() {
                v.push(Dim::Write(*k, i, tears(*off, w)));
            }
        }
        for k in self.grave.keys() {
            if !self.files.contains_key(k) {
                v.push(Dim::Revive(*k));
            }
        }
        v
    }

    fn image(&self, dims: &[Dim], pick: &[usize]) -> Disk {
        let mut kept = BTreeSet::new();
        let mut revived = BTreeSet::new();
        let mut lands: BTreeMap<(Key, usize), &Writes> = BTreeMap::new();
        for (d, &p) in dims.iter().zip(pick) {
            match d {
                Dim::Keep(k) if p == 1 => {
                    kept.insert(*k);
                },
                Dim::Revive(k) if p == 1 => {
                    revived.insert(*k);
                },
                Dim::Write(k, i, t) => {
                    lands.insert((*k, *i), &t[p]);
                },
                _ => {},
            }
        }
        let mut out = Disk::default();
        for (k, f) in &self.files {
            if !self.dnames.contains(k) && !kept.contains(k) {
                continue;
            }
            let mut data = f.durable.clone();
            for i in 0..f.unsynced.len() {
                for (off, b) in lands[&(*k, i)] {
                    write_into(&mut data, *off, b);
                }
            }
            out.put(*k, data);
        }
        for (k, b) in &self.grave {
            if !out.files.contains_key(k) && revived.contains(k) {
                out.put(*k, b.clone());
            }
        }
        out
    }

    fn fingerprint(&self) -> u64 {
        let mut h = DefaultHasher::new();
        for (k, f) in &self.files {
            k.hash(&mut h);
            f.durable.hash(&mut h);
        }
        h.finish()
    }

    /// Distinct crash images: every one when there are at most `cap`, else
    /// `cap` of them. The first two are the extremes: nothing unsynced
    /// survives, and everything does.
    fn crash_images(&self, cap: usize, seed: u64) -> Vec<Disk> {
        let dims = self.dims();
        let radix: Vec<usize> = dims.iter().map(Dim::radix).collect();
        let mut picks = vec![vec![0; dims.len()], radix.iter().map(|&r| 1.min(r - 1)).collect()];
        let total = radix.iter().try_fold(1usize, |a, &r| a.checked_mul(r)).filter(|&t| t <= cap);
        match total {
            Some(t) => {
                for mut i in 0..t {
                    picks.push(
                        radix
                            .iter()
                            .map(|&r| {
                                let x = i % r;
                                i /= r;
                                x
                            })
                            .collect(),
                    );
                }
            },
            None => {
                let mut s = seed;
                for _ in 2..cap {
                    picks.push(radix.iter().map(|&r| (splitmix(&mut s) % r as u64) as usize).collect());
                }
            },
        }
        let mut seen = HashSet::new();
        let mut out = Vec::new();
        for p in picks {
            let d = self.image(&dims, &p);
            if seen.insert(d.fingerprint()) {
                out.push(d);
            }
            if out.len() >= cap {
                break;
            }
        }
        out
    }

    /// Per file: name, visible and durable length, unsynced writes, and
    /// whether the name is durable.
    fn layout(&self) -> String {
        let mut v: Vec<String> = self
            .files
            .iter()
            .map(|(k, f)| {
                let named = if self.dnames.contains(k) { "" } else { " (name not durable)" };
                format!(
                    "{:?} {}/{} bytes, {} unsynced{named}",
                    fid(*k),
                    f.data.len(),
                    f.durable.len(),
                    f.unsynced.len()
                )
            })
            .collect();
        v.extend(self.grave.keys().map(|k| format!("{:?} removed", fid(*k))));
        v.join("; ")
    }

    /// The disk a restart without power loss sees: the same one, with
    /// unsynced data visible but still not durable.
    fn restart(&self) -> Disk {
        Disk { ops: 0, fail: None, ..self.clone() }
    }
}

// ------------------------------------------------------------------ session

fn rfail(f: &RFail) -> String {
    match f {
        RFail::Io => "Io".into(),
        RFail::NoSuperblock => "NoSuperblock".into(),
        RFail::CkptMissing => "CkptMissing".into(),
        RFail::CkptBlocks(a, b) => format!("CkptBlocks({a}, {b})"),
        RFail::CkptEpoch => "CkptEpoch".into(),
        RFail::EpochGap(a, b) => format!("EpochGap({a}, {b})"),
        RFail::StrayLog(g) => format!("StrayLog({g})"),
        RFail::LogCut(g, b, j, m) => format!("LogCut({g}, {b}, {j}, {m})"),
        RFail::Overflow => "Overflow".into(),
        RFail::Protocol => "Protocol".into(),
    }
}

fn wfail(f: &WFail) -> &'static str {
    match f {
        WFail::Io => "Io",
        WFail::Poisoned => "Poisoned",
        WFail::Protocol => "Protocol",
    }
}

/// A crash point: the disk before an IO command, and the epoch range a
/// recovery from it may end at.
struct Snap {
    d: Disk,
    floor: u64,
    ceil: u64,
}

/// Which machine issues its next IO when both have one.
#[derive(Clone)]
enum Sched {
    Writer,
    Ckpt,
    Alt(bool),
    Rand(u64),
}

impl Sched {
    fn writer_turn(&mut self) -> bool {
        match self {
            Sched::Writer => true,
            Sched::Ckpt => false,
            Sched::Alt(b) => {
                *b = !*b;
                *b
            },
            Sched::Rand(s) => splitmix(s) & 1 == 1,
        }
    }
}

/// One process lifetime: recovery, then the log writer and the checkpointer.
struct Sess {
    d: Disk,
    snaps: Option<Vec<Snap>>,
    /// Every epoch up to `floor` was acknowledged or published.
    floor: u64,
    /// No epoch above `ceil` was ever committed.
    ceil: u64,
    /// Log generations present when recovery started.
    existed: BTreeSet<u64>,
    /// Recovery is running.
    recovering: bool,
    /// Per log generation: the bytes `frame_record` makes of its commits.
    expect: BTreeMap<u64, (Vec<u8>, u64)>,
    w: Option<LogWriter>,
    c: Option<Checkpointer>,
    gen: u64,
    /// The writer's last committed epoch.
    epoch: u64,
    published: u64,
    acked: u64,
    wfailed: bool,
    /// The running checkpoint's id and image.
    ck_image: Option<(u64, Vec<u8>)>,
    ck_done: usize,
    ck_failed: usize,
}

impl Sess {
    fn new(d: Disk, floor: u64, ceil: u64, snaps: bool) -> Sess {
        Sess {
            d,
            snaps: snaps.then(Vec::new),
            floor,
            ceil,
            existed: BTreeSet::new(),
            recovering: false,
            expect: BTreeMap::new(),
            w: None,
            c: None,
            gen: 0,
            epoch: 0,
            published: 0,
            acked: 0,
            wfailed: false,
            ck_image: None,
            ck_done: 0,
            ck_failed: 0,
        }
    }

    fn w(&mut self) -> &mut LogWriter {
        self.w.as_mut().unwrap()
    }

    fn c(&mut self) -> &mut Checkpointer {
        self.c.as_mut().unwrap()
    }

    fn snap(&mut self) {
        if let Some(s) = &mut self.snaps {
            s.push(Snap { d: self.d.clone(), floor: self.floor, ceil: self.ceil });
        }
    }

    fn io(&mut self, io: &Io) -> Res {
        self.check(io);
        self.snap();
        self.d.run(io)
    }

    /// The per-command safety checks.
    fn check(&self, io: &Io) {
        let d = &self.d;
        match io {
            Io::CreateNew(FileId::Log(g)) | Io::Create(FileId::Log(g)) => {
                assert!(!self.existed.contains(g), "P2: log {g} existed at recovery");
                assert!(!d.files.contains_key(&(1, *g)), "P2: log {g} exists");
            },
            Io::WriteAt(FileId::Log(g), off, b) => {
                assert!(!self.existed.contains(g), "P2: write to log {g}, which existed at recovery");
                assert!(d.dnames.contains(&(1, *g)), "P5: log {g} written before its name is durable");
                assert_eq!(*off as usize, d.files[&(1, *g)].data.len(), "P2: log {g} write not at its end");
                let (want, _) = &self.expect[g];
                let off = *off as usize;
                assert!(want.len() >= off + b.len() && want[off..off + b.len()] == b[..], "P2: log bytes");
            },
            Io::WriteAt(FileId::Ckpt(i), off, b) => {
                let (id, img) = self.ck_image.as_ref().expect("checkpoint write outside a run");
                assert_eq!(i, id);
                let pos = *off as usize;
                assert_eq!(pos, d.files[&(2, *id)].data.len());
                assert_eq!(&img[pos..pos + b.len()], b);
            },
            Io::Sync(FileId::Ckpt(id)) if !self.recovering => {
                let (want, bytes) = self.ck_image.as_ref().unwrap();
                assert_eq!(id, want);
                assert_eq!(&d.files[&(2, *id)].data, bytes);
            },
            Io::WriteAt(FileId::Manifest, off, b) => {
                assert_eq!(*off as usize % SB_SLOT, 0);
                let cur = d.durable_sb();
                for (j, chunk) in b.chunks(SB_SLOT).enumerate() {
                    let slot = *off / SB_SLOT as u64 + j as u64;
                    let Some(s) = decode_superblock(chunk) else { continue };
                    assert_eq!(s.seq % 2, slot, "P4: superblock in the wrong slot");
                    if let Some(c) = cur {
                        if self.recovering {
                            // The superblock recovery took, one lower, into
                            // the other slot (P5).
                            assert_eq!(s, Superblock { seq: c.seq.wrapping_sub(1), ..c }, "P5: manifest write");
                        } else {
                            assert!(s.seq > c.seq, "P4: seq not increasing");
                        }
                    }
                    if s.ckpt_id != 0 {
                        let k = (2, s.ckpt_id);
                        let f = d.files.get(&k).expect("P4: manifest names a missing checkpoint");
                        assert!(d.dnames.contains(&k), "P4: checkpoint name not dir-synced");
                        assert!(f.unsynced.is_empty() && f.durable == f.data, "P4: checkpoint not synced");
                        assert_eq!(f.durable.len() as u64, s.ckpt_blocks * BLOCK_SIZE as u64);
                    }
                }
            },
            Io::Remove(f) => {
                assert!(*f != FileId::Manifest);
                let m = d.files.get(&(0, 0)).expect("remove without a manifest");
                assert!(
                    d.dnames.contains(&(0, 0)) && m.unsynced.is_empty(),
                    "P4: remove before the manifest is synced"
                );
                let s = d.durable_sb().expect("P4: remove without a durable superblock");
                assert!(!is_named(&s, *f), "P4: removing {f:?}, which the manifest names");
                if self.recovering {
                    // No valid slot names it, so a read that takes the
                    // newer slot for bad cannot make it needed (P5).
                    for chunk in m.durable.chunks(SB_SLOT) {
                        if let Some(o) = decode_superblock(chunk) {
                            assert!(!is_named(&o, *f), "P5: removing {f:?}, which a manifest slot names");
                        }
                    }
                }
            },
            _ => {},
        }
    }

    /// Runs recovery; returns the recovered epoch.
    fn recover(&mut self) -> Result<u64, String> {
        self.existed = self.d.files.keys().filter(|k| k.0 == 1).map(|k| k.1).collect();
        self.expect.clear();
        self.recovering = true;
        let mut m = Recovery::start();
        let mut state = State::new();
        // (from a log, epoch) of every replayed record, in order.
        let mut epochs: Vec<(bool, u64)> = Vec::new();
        let mut ckpt: Option<u64> = None;
        let mut last_log: Option<u64> = None;
        let mut err = false;
        let mut c = m.step();
        let (sb, gen, epoch) = loop {
            if err {
                assert!(matches!(c, RCmd::Fail(_)), "P3: recovery went on after an IO error");
            }
            c = match c {
                RCmd::Io(io) => {
                    if let Io::Create(f) | Io::CreateNew(f) = io {
                        if matches!(io, Io::Create(_)) {
                            assert!(matches!(f, FileId::Manifest) && self.d.files.contains_key(&key(f)));
                        }
                        let d = &self.d;
                        let durable = d.files.keys().all(|k| d.dnames.contains(k)) && d.grave.is_empty();
                        assert!(durable, "P5: recovery creates {f:?} before the directory it found is durable");
                    }
                    let r = self.io(&io);
                    err = matches!(r, Res::Err);
                    // Runs that snapshot every IO use the production
                    // streaming path. Also keep the whole-image oracle
                    // exercised on the resulting crash images.
                    if let (Some(_), Some((id, epoch, blocks)), Res::Data(bytes)) =
                        (&self.snaps, m.checkpoint_target(), &r)
                    {
                        assert!(ckpt.is_none() && last_log.is_none());
                        ckpt = Some(id);
                        let mut stream = clank_durable::stream::CheckpointStream::new(id, epoch);
                        let (input, rest) = bytes.as_chunks::<BLOCK_SIZE>();
                        assert!(rest.is_empty());
                        for block in input {
                            let (next, record) = stream.feed(block).expect("checkpoint block");
                            stream = next;
                            if let Some(record) = record {
                                epochs.push((false, record.epoch));
                                apply(&mut state, record.ops);
                            }
                        }
                        assert!(stream.complete(id, epoch, blocks));
                        m.checkpoint_read(stream)
                    } else if let (Some(_), Io::Read(FileId::Log(g)), Res::Data(bytes)) = (&self.snaps, &io, &r) {
                        assert!(last_log.is_none_or(|h| *g > h), "P5: logs replayed out of order");
                        last_log = Some(*g);
                        let mut stream = m.log_stream();
                        let mut pending = Vec::new();
                        let (input, rest) = bytes.as_chunks::<BLOCK_SIZE>();
                        for block in input {
                            let (next, record) = stream.feed(block).expect("log block");
                            stream = next;
                            if let Some(record) = assemble(&mut pending, record) {
                                epochs.push((true, record.epoch));
                                apply(&mut state, record.ops);
                            }
                        }
                        m.log_read(&stream, rest)
                    } else {
                        m.io_done(r)
                    }
                },
                RCmd::Replay(f, recs) => {
                    let log = match f {
                        FileId::Ckpt(id) => {
                            assert!(ckpt.is_none() && last_log.is_none(), "P5: checkpoint replayed out of order");
                            ckpt = Some(id);
                            false
                        },
                        FileId::Log(g) => {
                            assert!(last_log.is_none_or(|h| g > h), "P5: logs replayed out of order");
                            last_log = Some(g);
                            true
                        },
                        FileId::Manifest | FileId::Pages => panic!("{f:?} replayed"),
                    };
                    for r in recs {
                        epochs.push((log, r.epoch));
                        apply(&mut state, r.ops);
                    }
                    m.step()
                },
                RCmd::Done(sb, gen, epoch) => break (sb, gen, epoch),
                RCmd::Fail(why) => {
                    assert!(m.finish().is_none(), "P3: a failed recovery handed out machines");
                    self.recovering = false;
                    return Err(rfail(&why));
                },
            };
        };
        self.recovering = false;
        let (w, c) = m.finish().expect("recovery finished");
        assert_eq!(ckpt.unwrap_or(0), sb.ckpt_id, "P5: replayed checkpoint");
        let mut want = sb.ckpt_epoch;
        for &(log, e) in &epochs {
            if log {
                want += 1;
                assert_eq!(e, want, "P5: log epochs not contiguous after the checkpoint");
            } else {
                assert_eq!(e, sb.ckpt_epoch, "P5: checkpoint record epoch");
            }
        }
        assert_eq!(epoch, want);
        assert!(
            self.floor <= epoch && epoch <= self.ceil,
            "P1: recovered {epoch}, not in [{}, {}]",
            self.floor,
            self.ceil
        );
        assert!(state == expected(epoch), "P5: recovered state differs from the state at epoch {epoch}");
        // The disk after recovery: superblock durable, the new generation
        // created and dir-synced, nothing unnamed left.
        let d = &self.d;
        assert_eq!(d.durable_sb(), Some(sb), "P5: recovered superblock not durable");
        assert!(!self.existed.contains(&gen) && gen >= sb.log_gen, "P5: new generation {gen}");
        let nf = &d.files[&(1, gen)];
        assert!(d.dnames.contains(&(1, gen)) && nf.data.is_empty() && nf.durable.is_empty());
        for g in sb.log_gen..gen {
            assert!(d.files.contains_key(&(1, g)), "P5: generation {g} missing below the new one");
        }
        for k in d.files.keys() {
            assert!(d.dnames.contains(k), "P5: {k:?} not dir-synced");
            assert!(k.0 == 0 || is_named(&sb, fid(*k)), "P5: unnamed {k:?} left after recovery");
            assert!(k.0 != 1 || k.1 <= gen, "P5: log past the new generation");
        }
        assert_eq!((w.gen(), w.epoch(), c.cur()), (gen, epoch, sb));
        self.w = Some(w);
        self.c = Some(c);
        self.gen = gen;
        self.epoch = epoch;
        self.published = epoch;
        self.acked = epoch;
        self.floor = self.floor.max(epoch);
        self.expect.insert(gen, (Vec::new(), 0));
        Ok(epoch)
    }

    /// Handles writer commands until it needs IO or is idle.
    fn wsettle(&mut self, mut c: WCmd) -> Option<Io> {
        loop {
            c = match c {
                WCmd::Idle => return None,
                WCmd::Io(io) => return Some(io),
                WCmd::Publish(e) => {
                    assert!(self.published <= e && e <= self.epoch, "publish {e}");
                    self.published = e;
                    self.floor = self.floor.max(e);
                    self.w().step()
                },
                WCmd::Ack(e) => {
                    assert!(self.acked <= e && e <= self.published, "P1: ack {e} before publish");
                    self.acked = e;
                    self.w().step()
                },
                WCmd::Rotated(g) => {
                    assert_eq!(g, self.gen + 1);
                    self.gen = g;
                    self.w().step()
                },
                WCmd::Fail(why) => panic!("writer failed without an IO error: {}", wfail(&why)),
            };
        }
    }

    fn wstep(&mut self, io: Io) -> Option<Io> {
        let r = self.io(&io);
        let err = matches!(r, Res::Err);
        if let Io::WriteAt(_, _, b) = io {
            self.w().recycle(b);
        }
        let c = self.w().io_done(r);
        if err {
            assert!(matches!(c, WCmd::Fail(WFail::Io)), "P3: writer went on after an IO error");
            self.wfailed = true;
            self.check_stopped();
            return None;
        }
        self.wsettle(c)
    }

    /// P3: a failed writer refuses every event, with no IO and no ack.
    fn check_stopped(&mut self) {
        let e = self.epoch + 1;
        let p = payload(e);
        let g = self.gen + 1;
        let w = self.w();
        assert!(w.is_failed());
        for c in [w.commit(e, &p), w.flush(), w.rotate(g), w.step(), w.io_done(Res::Ok), w.poison()] {
            assert!(matches!(c, WCmd::Fail(WFail::Poisoned)), "P3: failed writer accepted an event");
        }
    }

    /// Commits `n` epochs and flushes them; returns the first IO.
    fn batch(&mut self, n: u64) -> Option<Io> {
        if self.wfailed {
            return None;
        }
        // Every earlier batch of this generation was written and synced,
        // so each commit's mark is the generation's blocks before this one.
        let mark = self.expect[&self.gen].1;
        for _ in 0..n {
            let e = self.epoch + 1;
            let p = payload(e);
            let g = self.gen;
            let (buf, blocks) = self.expect.get_mut(&g).unwrap();
            *blocks += frame_record(g, *blocks, mark, &p, buf);
            let c = self.w().commit(e, &p);
            assert!(matches!(c, WCmd::Idle), "a small commit stays buffered");
            self.epoch = e;
            self.ceil = self.ceil.max(e);
        }
        let c = self.w().flush();
        self.wsettle(c)
    }

    fn run_batch(&mut self, n: u64) {
        let mut io = self.batch(n);
        while let Some(x) = io {
            io = self.wstep(x);
        }
        if !self.wfailed {
            assert_eq!(self.acked, self.epoch, "P1: flushed batch not acknowledged");
        }
    }

    fn rotate(&mut self) -> bool {
        if self.wfailed {
            return false;
        }
        let g = self.gen + 1;
        self.expect.insert(g, (Vec::new(), 0));
        let c = self.w().rotate(g);
        let mut io = self.wsettle(c);
        while let Some(x) = io {
            io = self.wstep(x);
        }
        !self.wfailed && self.gen == g
    }

    /// Rotates, then checkpoints the state at the rotation boundary while
    /// committing `batches`, interleaving IO by `sched`.
    fn checkpoint(&mut self, batches: &[u64], sched: &mut Sched) {
        let mut q = batches.iter();
        let mut cio = None;
        let seq = self.c().cur().seq;
        let mut parts = std::collections::VecDeque::new();
        let boundary = self.epoch;
        if self.rotate() {
            let (id, epoch) = (self.gen, self.epoch);
            let (img, image) = ckpt_image(epoch, id);
            let (buffered, count) = img.into_parts();
            assert_eq!(buffered, image);
            let (records, n) = clank_wal::recover(id, &image);
            assert_eq!(n, count);
            let mut first = 0;
            for r in records {
                let part = ImagePart::encode(id, epoch, first, r.ops).unwrap();
                first = part.next_block();
                parts.push_back(part);
            }
            assert_eq!(first, count);
            self.ck_image = Some((id, image));
            let c = self.c().stream(id, epoch, id, ImageEvent::Start);
            cio = self.csettle(c, seq);
        }
        let mut wio = None;
        loop {
            if wio.is_none() {
                if let Some(&n) = q.next() {
                    wio = self.batch(n);
                }
            }
            let writer = match (wio.is_some(), cio.is_some()) {
                (false, false) if q.len() == 0 => break,
                (false, false) => continue,
                (true, false) => true,
                (false, true) => false,
                (true, true) => sched.writer_turn(),
            };
            if writer {
                let x = wio.take().unwrap();
                wio = self.wstep(x);
            } else {
                let x = cio.take().unwrap();
                cio = self.cstep(x, seq, boundary, &mut parts);
            }
        }
        self.ck_image = None;
    }

    fn csettle(&mut self, c: CCmd, seq: u64) -> Option<Io> {
        match c {
            CCmd::Io(io) => Some(io),
            CCmd::Done(sb) => {
                let id = self.ck_image.as_ref().unwrap().0;
                assert_eq!((sb.ckpt_id, sb.seq), (id, seq + 1), "P4: checkpoint superblock");
                assert_eq!(self.c().cur(), sb);
                assert_eq!(self.d.durable_sb(), Some(sb), "P4: checkpoint done, manifest not durable");
                for k in self.d.files.keys() {
                    assert!(k.0 == 0 || is_named(&sb, fid(*k)), "P4: unnamed {k:?} left after GC");
                }
                self.ck_done += 1;
                None
            },
            CCmd::Idle => panic!("checkpointer idle mid-run"),
            CCmd::Fail(CFail::Io) => panic!("checkpointer failed without an IO error"),
            CCmd::Fail(CFail::Protocol) => panic!("checkpoint request refused"),
        }
    }

    fn cstep(&mut self, io: Io, seq: u64, epoch: u64, parts: &mut std::collections::VecDeque<ImagePart>) -> Option<Io> {
        let r = self.io(&io);
        let err = matches!(r, Res::Err);
        let c = match io {
            Io::CreateNew(FileId::Ckpt(id)) | Io::WriteAt(FileId::Ckpt(id), _, _) => {
                let ev = match parts.pop_front() {
                    Some(part) => ImageEvent::Append(r, part),
                    None => ImageEvent::Seal(r),
                };
                self.c().stream(id, epoch, id, ev)
            },
            _ => self.c().io_done(r),
        };
        if err {
            assert!(matches!(c, CCmd::Fail(CFail::Io)), "P3: checkpointer went on after an IO error");
            assert!(self.c().is_idle());
            self.ck_failed += 1;
            return None;
        }
        self.csettle(c, seq)
    }
}

/// Epochs 1..=12, three checkpoints (at epochs 3, 7, 10, the first two
/// concurrent with two batches each) and one rotation without a checkpoint.
fn scenario(s: &mut Sess, sched: &mut Sched) {
    s.run_batch(1);
    s.run_batch(2);
    s.checkpoint(&[1, 2], sched);
    s.run_batch(1);
    s.checkpoint(&[1, 1], sched);
    s.rotate();
    s.run_batch(1);
    s.checkpoint(&[1], sched);
    s.run_batch(1);
}

const EPOCHS: u64 = 12;

fn schedules() -> Vec<Sched> {
    let all = vec![Sched::Alt(false), Sched::Rand(1), Sched::Writer, Sched::Ckpt, Sched::Alt(true), Sched::Rand(2)];
    let n = if FULL { all.len() } else { 2 };
    all.into_iter().take(n).collect()
}

#[derive(Default)]
struct Stats {
    points: usize,
    images: usize,
    recoveries: usize,
}

fn recover_ok(d: Disk, floor: u64, ceil: u64, snaps: bool, st: &mut Stats) -> Sess {
    let layout = d.layout();
    let mut s = Sess::new(d, floor, ceil, snaps);
    if let Err(why) = s.recover() {
        panic!("recovery failed: {why}; disk: {layout}");
    }
    st.recoveries += 1;
    s
}

/// Recovers from `img`; when `deep`, also crashes at every IO of that
/// recovery and of a session continuing from it, and recovers again.
fn check_image(img: Disk, floor: u64, ceil: u64, deep: bool, seed: u64, st: &mut Stats) {
    let mut s = recover_ok(img, floor, ceil, deep, st);
    if !deep {
        return;
    }
    let inner = if FULL { 3 } else { 1 };
    for (q, p) in s.snaps.take().unwrap().into_iter().enumerate() {
        for x in p.d.crash_images(inner, seed ^ q as u64) {
            recover_ok(x, p.floor, p.ceil, false, st);
        }
    }
    s.snaps = Some(Vec::new());
    s.run_batch(1);
    s.checkpoint(&[1], &mut Sched::Alt(false));
    s.run_batch(2);
    s.snap();
    assert!(!s.wfailed && s.ck_done == 1);
    for (q, p) in s.snaps.take().unwrap().into_iter().enumerate() {
        for x in p.d.crash_images(inner, seed ^ (q as u64) << 32) {
            recover_ok(x, p.floor, p.ceil, false, st);
        }
    }
}

#[test]
fn crash_at_every_point() {
    let cap = if FULL { 256 } else { 24 };
    let deep = if FULL { 2 } else { 1 };
    let mut st = Stats::default();
    for (i, sched) in schedules().into_iter().enumerate() {
        let mut s = Sess::new(Disk::default(), 0, 0, true);
        s.recover().expect("fresh open");
        scenario(&mut s, &mut sched.clone());
        assert_eq!((s.acked, s.ck_done, s.ck_failed), (EPOCHS, 3, 0));
        s.snap();
        for (p, snap) in s.snaps.take().unwrap().into_iter().enumerate() {
            st.points += 1;
            let seed = (i as u64) << 40 | (p as u64) << 20;
            // The process dies here and restarts without a power loss.
            check_image(snap.d.restart(), snap.floor, snap.ceil, true, seed | 0xFFFFF, &mut st);
            for (j, img) in snap.d.crash_images(cap, seed).into_iter().enumerate() {
                st.images += 1;
                check_image(img, snap.floor, snap.ceil, j < deep, seed | j as u64, &mut st);
            }
        }
    }
    println!(
        "machine crash test: {} schedules, {} crash points, {} crash images, {} recoveries",
        schedules().len(),
        st.points,
        st.images,
        st.recoveries
    );
}

#[test]
fn io_error_at_every_point() {
    let mut st = Stats::default();
    let mut faults = 0;
    for sched in schedules().into_iter().take(2) {
        let (n, rec_ios) = {
            let mut s = Sess::new(Disk::default(), 0, 0, false);
            s.recover().unwrap();
            let r = s.d.ops;
            scenario(&mut s, &mut sched.clone());
            (s.d.ops, r)
        };
        for k in 0..n {
            faults += 1;
            let d = Disk { fail: Some(k), ..Disk::default() };
            let mut s = Sess::new(d, 0, 0, false);
            match s.recover() {
                Err(why) => {
                    assert!(k < rec_ios, "recovery failed without an IO error: {why}");
                    // Open again on the same disk.
                    assert_eq!(s.recover(), Ok(0));
                },
                Ok(_) => assert!(k >= rec_ios, "P3: recovery ignored an IO error"),
            }
            scenario(&mut s, &mut sched.clone());
            if !s.wfailed {
                assert_eq!(s.acked, EPOCHS);
            }
            if k >= rec_ios {
                assert!(s.wfailed || s.ck_failed == 1, "the fault hit neither machine");
            }
            // Restart without power loss, and after one.
            check_image(s.d.restart(), s.floor, s.ceil, true, k as u64, &mut st);
            for img in s.d.crash_images(16, k as u64) {
                recover_ok(img, s.floor, s.ceil, false, &mut st);
            }
        }
    }
    println!("machine io-error test: {faults} faults, {} recoveries", st.recoveries);
}

#[test]
fn io_error_during_recovery() {
    let mut s = Sess::new(Disk::default(), 0, 0, true);
    s.recover().unwrap();
    scenario(&mut s, &mut Sched::Alt(false));
    s.snap();
    // Restarts with and without power loss at every few crash points.
    let step = if FULL { 3 } else { 12 };
    let mut images = Vec::new();
    for (p, snap) in s.snaps.take().unwrap().into_iter().enumerate().step_by(step) {
        images.push((snap.d.restart(), snap.floor, snap.ceil));
        for x in snap.d.crash_images(4, p as u64) {
            images.push((x, snap.floor, snap.ceil));
        }
    }
    let mut faults = 0;
    for (img, floor, ceil) in images {
        let e0 = recover_ok(img.clone(), floor, ceil, false, &mut Stats::default());
        let n = e0.d.ops;
        for k in 0..n {
            faults += 1;
            let mut d = img.clone();
            d.fail = Some(k);
            let mut s = Sess::new(d, floor, ceil, false);
            assert!(s.recover().is_err(), "P3: recovery ignored an IO error at IO {k}");
            s.d.fail = None;
            let after = s.d.clone();
            assert_eq!(s.recover(), Ok(e0.epoch), "recovery after a failed recovery");
            // A crash after the failed recovery.
            for x in after.crash_images(4, k as u64) {
                recover_ok(x, floor, ceil, false, &mut Stats::default());
            }
        }
    }
    println!("machine recovery io-error test: {faults} faults");
}

#[test]
fn batch_cap_starts_a_write() {
    // Three 12 MiB payloads: the third commit crosses MAX_WRITE and starts
    // the batch; it is one write and one sync, then publish and ack.
    let mut s = Sess::new(Disk::default(), 0, 0, false);
    s.recover().unwrap();
    let w = s.w.as_mut().unwrap();
    let pay: Vec<Vec<u8>> = (1..=3u8).map(|i| vec![i; 12 << 20]).collect();
    let mut want = Vec::new();
    let mut blocks = 0;
    for p in &pay {
        blocks += frame_record(1, blocks, 0, p, &mut want);
    }
    assert!(matches!(w.commit(1, &pay[0]), WCmd::Idle));
    assert!(matches!(w.commit(2, &pay[1]), WCmd::Idle));
    let WCmd::Io(io) = w.commit(3, &pay[2]) else { panic!("no write at the cap") };
    let Io::WriteAt(FileId::Log(1), 0, ref b) = io else { panic!("not a log write") };
    assert!(*b == want);
    let r = s.d.run(&io);
    let w = s.w.as_mut().unwrap();
    let WCmd::Io(io) = w.io_done(r) else { panic!("no sync") };
    assert!(matches!(io, Io::Sync(FileId::Log(1))));
    let r = s.d.run(&io);
    let w = s.w.as_mut().unwrap();
    assert!(matches!(w.io_done(r), WCmd::Publish(3)));
    assert!(matches!(w.step(), WCmd::Ack(3)));
    assert!(matches!(w.step(), WCmd::Idle));
    assert!(matches!(w.flush(), WCmd::Idle));
}

#[test]
fn protocol_violations_stop_the_writer() {
    let open = || {
        let mut s = Sess::new(Disk::default(), 0, 0, false);
        s.recover().unwrap();
        s
    };
    // An epoch out of order.
    let mut s = open();
    let w = s.w();
    assert!(matches!(w.commit(2, &payload(2)), WCmd::Fail(WFail::Protocol)));
    assert!(matches!(w.commit(1, &payload(1)), WCmd::Fail(WFail::Poisoned)));
    // Rotation with unflushed commits, or to a non-successor generation.
    let mut s = open();
    let w = s.w();
    assert!(matches!(w.commit(1, &payload(1)), WCmd::Idle));
    assert!(matches!(w.rotate(2), WCmd::Fail(WFail::Protocol)));
    let mut s = open();
    assert!(matches!(s.w().rotate(3), WCmd::Fail(WFail::Protocol)));
    // Poison.
    let mut s = open();
    let w = s.w();
    assert!(matches!(w.poison(), WCmd::Fail(WFail::Poisoned)));
    assert!(w.is_failed());
    assert!(matches!(w.flush(), WCmd::Fail(WFail::Poisoned)));
    // A checkpoint that is not newer than the current one.
    let mut s = open();
    let (img, _) = ckpt_image(0, 0);
    assert!(matches!(s.c().start(0, 0, 1, img), CCmd::Fail(CFail::Protocol)));
    // An image of another checkpoint, or of another epoch.
    let mut s = open();
    let (img, _) = ckpt_image(0, 5);
    assert!(matches!(s.c().start(4, 0, 1, img), CCmd::Fail(CFail::Protocol)));
    let (img, _) = ckpt_image(0, 6);
    assert!(matches!(s.c().start(6, 1, 1, img), CCmd::Fail(CFail::Protocol)));
}

/// The verified witness run of Theorem 1 goes all the way: one epoch is
/// acknowledged, and recovery from the crash image reaches it.
#[test]
fn theorem_witness_runs() {
    assert_eq!(clank_durable::witness::witness_durable(), Some((1, 1)));
}

// ------------------------------------------------------- page checkpointer

/// A disk whose manifest names `sb`, with an empty page file, and stale
/// files for the first run to remove.
fn pager_disk(sb: &Superblock) -> Disk {
    let mut d = Disk::default();
    let mut m = vec![0u8; 2 * SB_SLOT];
    write_into(&mut m, (sb.seq % 2) * SB_SLOT as u64, &slot_image(sb));
    d.put(key(FileId::Manifest), m);
    d.put(key(FileId::Pages), vec![]);
    d.put(key(FileId::Log(0)), vec![1]);
    d.put(key(FileId::Ckpt(5)), vec![2]);
    d
}

/// Run a page checkpoint of `req` to its end; the result and the page
/// writes it issued.
fn pager_run(p: &mut Pager, d: &mut Disk, req: PageReq) -> (PCmd, Vec<(u64, usize)>) {
    let mut writes = Vec::new();
    let mut c = p.start(req);
    while let PCmd::Io(io) = c {
        if let Io::WriteAt(FileId::Pages, off, b) = &io {
            writes.push((*off, b.len()));
        }
        let r = d.run(&io);
        c = p.io_done(r);
    }
    assert!(p.is_idle());
    (c, writes)
}

fn page_req(seq: u64, runs: &[(u64, usize, u8)], frees: &[u64]) -> PageReq {
    PageReq {
        epoch: seq,
        log_gen: seq,
        root: 100 + seq,
        runs: runs.iter().map(|&(block, n, tag)| PageRun { block, bytes: vec![tag; n * BLOCK_SIZE] }).collect(),
        frees: frees.to_vec(),
    }
}

/// The durable block `b` of the page file.
fn durable_block(d: &Disk, b: u64) -> Vec<u8> {
    let f = &d.files[&key(FileId::Pages)];
    let a = b as usize * BLOCK_SIZE;
    f.durable[a..a + BLOCK_SIZE].to_vec()
}

/// The page checkpointer writes exactly the runs it is given, switches the
/// manifest, removes the files the new superblock does not name, and
/// reuses a block only once neither the current superblock nor the one
/// before it reaches it.
#[test]
fn pager_writes_changed_pages() {
    let sb = Superblock { seq: 1, ckpt_epoch: 0, ckpt_id: 0, ckpt_blocks: 0, log_gen: 1 };
    let mut d = pager_disk(&sb);
    let mut p = Pager::new(sb, 0, Ghost::assume_new(), Ghost::assume_new());

    // Blocks 0, 1 and 3: two page writes, then the switch.
    let (c, w) = pager_run(&mut p, &mut d, page_req(2, &[(0, 2, 1), (3, 1, 2)], &[]));
    let PCmd::Done(s) = c else { panic!("run 2 failed") };
    assert_eq!((s.seq, s.ckpt_id, s.log_gen), (2, 102, 2));
    assert_eq!(w, vec![(3 * BLOCK_SIZE as u64, BLOCK_SIZE), (0, 2 * BLOCK_SIZE)]);
    assert_eq!(d.durable_sb(), Some(s));
    assert_eq!(durable_block(&d, 1), vec![1; BLOCK_SIZE]);
    assert_eq!(durable_block(&d, 3), vec![2; BLOCK_SIZE]);
    let left: Vec<FileId> = d.files.keys().map(|&k| fid(k)).collect();
    assert_eq!(left, vec![FileId::Manifest, FileId::Pages]);

    // A block of the current image is refused; the machine stays usable.
    let (c, w) = pager_run(&mut p, &mut d, page_req(3, &[(1, 1, 9)], &[]));
    assert!(matches!(c, PCmd::Fail(PFail::Protocol)));
    assert!(w.is_empty());
    // Runs that overlap, or are not whole blocks, are refused.
    let bad = PageReq { runs: vec![PageRun { block: 5, bytes: vec![0; 100] }], ..page_req(3, &[], &[]) };
    assert!(matches!(pager_run(&mut p, &mut d, bad).0, PCmd::Fail(PFail::Protocol)));
    let (c, _) = pager_run(&mut p, &mut d, page_req(3, &[(5, 2, 9), (6, 1, 9)], &[]));
    assert!(matches!(c, PCmd::Fail(PFail::Protocol)));

    // Free block 3, write block 5.
    let (c, w) = pager_run(&mut p, &mut d, page_req(3, &[(5, 1, 3)], &[3]));
    assert!(matches!(c, PCmd::Done(s) if s.seq == 3));
    assert_eq!(w, vec![(5 * BLOCK_SIZE as u64, BLOCK_SIZE)]);
    // Block 3 is still reached by superblock 2, the one before the current.
    let (c, _) = pager_run(&mut p, &mut d, page_req(4, &[(3, 1, 4)], &[]));
    assert!(matches!(c, PCmd::Fail(PFail::Protocol)));
    // After one more switch it is free.
    let (c, _) = pager_run(&mut p, &mut d, page_req(4, &[(7, 1, 4)], &[]));
    assert!(matches!(c, PCmd::Done(s) if s.seq == 4));
    let (c, w) = pager_run(&mut p, &mut d, page_req(5, &[(3, 1, 5)], &[]));
    assert!(matches!(c, PCmd::Done(s) if s.seq == 5));
    assert_eq!(w, vec![(3 * BLOCK_SIZE as u64, BLOCK_SIZE)]);
    assert_eq!(durable_block(&d, 3), vec![5; BLOCK_SIZE]);
    assert_eq!(durable_block(&d, 0), vec![1; BLOCK_SIZE]);

    // A failed page write ends the run; the next run goes.
    d.fail = Some(d.ops);
    let (c, _) = pager_run(&mut p, &mut d, page_req(6, &[(8, 1, 6)], &[]));
    assert!(matches!(c, PCmd::Fail(PFail::Io)));
    assert_eq!(d.durable_sb().map(|s| s.seq), Some(5));
    let (c, _) = pager_run(&mut p, &mut d, page_req(6, &[(8, 1, 6)], &[]));
    assert!(matches!(c, PCmd::Done(s) if s.seq == 6));

    // A failed manifest sync: the other slot may hold the new superblock,
    // so every later run is refused until reopen.
    d.fail = Some(d.ops + 3);
    let (c, _) = pager_run(&mut p, &mut d, page_req(7, &[(9, 1, 7)], &[]));
    assert!(matches!(c, PCmd::Fail(PFail::Stuck)));
    let (c, w) = pager_run(&mut p, &mut d, page_req(7, &[(10, 1, 7)], &[]));
    assert!(matches!(c, PCmd::Fail(PFail::Stuck)));
    assert!(w.is_empty());
}

#[test]
fn append_only_pager_protects_the_entire_published_prefix() {
    let sb = Superblock { seq: 1, ckpt_epoch: 0, ckpt_id: 0, ckpt_blocks: 0, log_gen: 1 };
    let mut d = pager_disk(&sb);
    let mut p = Pager::append_only(sb, 0, Ghost::assume_new(), Ghost::assume_new());
    let first = || page_req(2, &[(0, 1, 1), (3, 2, 2)], &[]);
    // The highest run was written, the lower one failed. The published
    // prefix does not advance until the manifest sync succeeds.
    d.fail = Some(d.ops + 1);
    assert!(matches!(pager_run(&mut p, &mut d, first()).0, PCmd::Fail(PFail::Io)));
    assert_eq!(d.durable_sb(), Some(sb));
    let (cmd, writes) = pager_run(&mut p, &mut d, first());
    assert!(matches!(cmd, PCmd::Done(_)));
    assert_eq!(writes, vec![(3 * BLOCK_SIZE as u64, 2 * BLOCK_SIZE), (0, BLOCK_SIZE)]);
    for seq in [3, 4] {
        assert!(matches!(pager_run(&mut p, &mut d, page_req(seq, &[], &[0, 4])).0, PCmd::Done(_)));
    }
    // Even holes and blocks freed two switches ago stay unavailable.
    for block in 0..5 {
        let (cmd, writes) = pager_run(&mut p, &mut d, page_req(5, &[(block, 1, 9)], &[]));
        assert!(matches!(cmd, PCmd::Fail(PFail::Protocol)));
        assert!(writes.is_empty());
    }
    let sb = d.durable_sb().unwrap();
    let mut p = Pager::append_only(sb, 5, Ghost::assume_new(), Ghost::assume_new());
    assert!(matches!(pager_run(&mut p, &mut d, page_req(5, &[(4, 1, 9)], &[])).0, PCmd::Fail(PFail::Protocol)));
    assert!(matches!(pager_run(&mut p, &mut d, page_req(5, &[(5, 1, 5)], &[])).0, PCmd::Done(_)));
    assert_eq!(durable_block(&d, 0), vec![1; BLOCK_SIZE]);
    assert_eq!(durable_block(&d, 4), vec![2; BLOCK_SIZE]);
    assert_eq!(durable_block(&d, 5), vec![5; BLOCK_SIZE]);

    // Failure after issuing a manifest write still requires reopen.
    d.fail = Some(d.ops + 3);
    assert!(matches!(pager_run(&mut p, &mut d, page_req(6, &[(6, 1, 6)], &[])).0, PCmd::Fail(PFail::Stuck)));
    assert!(matches!(pager_run(&mut p, &mut d, page_req(7, &[(7, 1, 7)], &[])).0, PCmd::Fail(PFail::Stuck)));
}

#[test]
fn pager_cleanup_errors_keep_the_published_image() {
    let faults: [fn(&Io) -> bool; 3] =
        [|io| matches!(io, Io::List), |io| matches!(io, Io::Remove(_)), |io| matches!(io, Io::SyncDir)];
    for append in [false, true] {
        for fault in faults {
            let sb = Superblock { seq: 1, ckpt_epoch: 0, ckpt_id: 0, ckpt_blocks: 0, log_gen: 1 };
            let mut d = pager_disk(&sb);
            let mut p = if append {
                Pager::append_only(sb, 0, Ghost::assume_new(), Ghost::assume_new())
            } else {
                Pager::new(sb, 0, Ghost::assume_new(), Ghost::assume_new())
            };
            let req = || PageReq { root: 2, ..page_req(2, &[(1, 2, 7)], &[]) };
            // Only a failure before
            // publication lets the caller retry these addresses.
            d.fail = Some(d.ops);
            assert!(matches!(pager_run(&mut p, &mut d, req()).0, PCmd::Fail(PFail::Io)));
            assert_eq!(p.cur(), sb);
            let published = Superblock { seq: 2, ckpt_epoch: 2, ckpt_id: 2, ckpt_blocks: 0, log_gen: 2 };
            let mut cmd = p.start(req());
            while let PCmd::Io(io) = cmd {
                if fault(&io) {
                    assert_eq!(p.cur(), published);
                    assert_eq!(d.durable_sb(), Some(published));
                    d.fail = Some(d.ops);
                }
                cmd = p.io_done(d.run(&io));
            }
            assert!(matches!(cmd, PCmd::Fail(PFail::Cleanup(s)) if s == published));
            assert!(p.is_idle());
            assert_eq!(p.cur(), published);
            for crash in d.crash_images(16, 0) {
                assert_eq!(crash.durable_sb(), Some(published));
                for block in [1, 2] {
                    assert_eq!(durable_block(&crash, block), vec![7; BLOCK_SIZE]);
                }
            }
            for block in [1, 2] {
                let (cmd, writes) = pager_run(&mut p, &mut d, page_req(3, &[(block, 1, 9)], &[]));
                assert!(matches!(cmd, PCmd::Fail(PFail::Protocol)));
                assert!(writes.is_empty());
            }
            let next = PageReq { root: 3, ..page_req(3, &[(3, 1, 8)], &[]) };
            assert!(matches!(pager_run(&mut p, &mut d, next).0, PCmd::Done(s) if s.seq == 3));
            assert_eq!(durable_block(&d, 2), vec![7; BLOCK_SIZE]);
        }
    }
}

#[test]
fn checkpoint_stream_requires_canonical_complete_records() {
    use clank_durable::stream::CheckpointStream;
    let new = || CheckpointStream::new(7, 42);
    let framed = |id, start, mark, epoch, count| {
        let ops = (0..count).map(|table| LogOp::DropTable { table }).collect();
        let mut payload = Vec::new();
        encode_record(&EpochRecord { epoch, ops }, &mut payload);
        let mut bytes = Vec::new();
        frame_record(id, start, mark, &payload, &mut bytes);
        bytes
    };
    // These have valid checksums and payloads, but belong to another
    // generation, block position, log or epoch.
    for block in [framed(8, 0, 0, 42, 0), framed(7, 1, 0, 42, 0), framed(7, 0, 1, 42, 0), framed(7, 0, 0, 43, 0)] {
        assert!(new().feed(&block).is_none());
    }
    let bytes = framed(7, 0, 0, 42, 2000);
    let (blocks, tail) = bytes.as_chunks::<BLOCK_SIZE>();
    assert!(tail.is_empty() && blocks.len() >= 3);
    assert!(new().feed(&blocks[1]).is_none());
    let (partial, rec) = new().feed(&blocks[0]).unwrap();
    assert!(rec.is_none());
    assert!(!partial.complete(7, 42, 0));
    assert!(partial.feed(&blocks[2]).is_none());
    let mut stream = new();
    for (i, b) in blocks.iter().enumerate() {
        let (next, rec) = stream.feed(b).unwrap();
        assert_eq!(rec.map(|r| r.ops.len()), (i + 1 == blocks.len()).then_some(2000));
        stream = next;
    }
    let n = blocks.len() as u64;
    assert!(stream.complete(7, 42, n));
    assert!(!stream.complete(7, 42, n + 1));
    assert!(!stream.complete(8, 42, n));
    assert!(!stream.complete(7, 41, n));
}

#[test]
fn streamed_checkpoint_rejects_bad_parts_before_manifest_io() {
    let append = |id, epoch, first| ImageEvent::Append(Res::Ok, ImagePart::encode(id, epoch, first, vec![]).unwrap());
    assert!(ImagePart::encode(1, 0, u64::MAX / BLOCK_SIZE as u64, vec![]).is_none());
    for ev in [append(4, 0, 0), append(5, 1, 0), append(5, 0, 1), ImageEvent::Seal(Res::Ok)] {
        let mut s = Sess::new(Disk::default(), 0, 0, false);
        s.recover().unwrap();
        let c = s.c();
        assert!(matches!(c.stream(5, 0, 1, ImageEvent::Start), CCmd::Io(Io::CreateNew(FileId::Ckpt(5)))));
        assert!(matches!(c.stream(5, 0, 1, ev), CCmd::Fail(CFail::Protocol)));
        assert!(c.is_idle());
        assert!(matches!(c.stream(5, 0, 1, ImageEvent::Start), CCmd::Fail(CFail::Protocol)));
        assert!(matches!(c.stream(6, 0, 1, ImageEvent::Start), CCmd::Io(Io::CreateNew(FileId::Ckpt(6)))));
        assert!(matches!(c.stream(6, 0, 1, append(6, 0, 0)), CCmd::Io(Io::WriteAt(FileId::Ckpt(6), 0, _))));
        assert!(matches!(c.stream(6, 0, 1, append(6, 0, 0)), CCmd::Fail(CFail::Protocol)));
        assert!(c.is_idle());
    }
}

#[test]
fn log_stream_matches_buffered_recovery_and_damage_witness() {
    use clank_durable::log_stream::LogStream;
    use clank_wal::{recover, tail_witness};
    let check = |bytes: &[u8], start: u64| {
        let (want, n) = recover(7, bytes);
        let mut stream = LogStream::new(7, start);
        let mut pending = Vec::new();
        let (blocks, tail) = bytes.as_chunks::<BLOCK_SIZE>();
        let mut seen = 0;
        let mut rejected = None;
        assert!(matches!(stream.confirmation(), Ok(None)));
        for (i, block) in blocks.iter().enumerate() {
            let (next, rec) = stream.feed(block).unwrap();
            stream = next;
            if matches!(rec, clank_durable::log_stream::LogEvent::Stop) {
                rejected.get_or_insert(((i * BLOCK_SIZE) as u64, block.as_slice()));
            }
            assert_eq!(stream.confirmation().ok(), Some(rejected));
            if let Some(rec) = assemble(&mut pending, rec) {
                let mut a = vec![];
                let mut b = vec![];
                encode_record(&rec, &mut a);
                encode_record(&want[seen], &mut b);
                assert_eq!(a, b);
                seen += 1;
            }
        }
        assert_eq!(seen, want.len());
        let expected = if let Some((j, m)) = tail_witness(7, bytes, n) {
            Err(RFail::LogCut(7, n, j, m))
        } else {
            want.iter()
                .try_fold(start, |last, r| {
                    let e = last.checked_add(1).ok_or(RFail::Overflow)?;
                    if r.epoch == e {
                        Ok(e)
                    } else {
                        Err(RFail::EpochGap(r.epoch, e))
                    }
                })
                .map(|e| (n, e))
        };
        assert_eq!(stream.finish(tail).map_err(|e| rfail(&e)), expected.map_err(|e| rfail(&e)));
    };
    let mut image = vec![];
    for e in 1..=12 {
        let i = (image.len() / BLOCK_SIZE) as u64;
        frame_record(7, i, i, &payload(e), &mut image);
    }
    for i in (0..=image.len()).step_by(SECTOR) {
        check(&image[..i], 0);
        if i < image.len() {
            image[i] ^= 1;
            check(&image, 0);
            image[i] ^= 1;
        }
    }
    check(&image, 3);
    check(&image, u64::MAX);
    // A witness inside a still-incomplete group must be remembered,
    // then forgotten if the group does complete.
    let mut group = vec![];
    frame_record(7, 0, 1, &payload(4), &mut group);
    assert!(group.len() > BLOCK_SIZE);
    check(&group[..BLOCK_SIZE], 3);
    check(&group, 3);
    // A valid envelope with an undecodable record also ends the scan.
    let mut bad = vec![];
    frame_record(7, 0, 0, &[0xff], &mut bad);
    check(&bad, 0);
    frame_record(7, 1, 1, &payload(2), &mut bad);
    check(&bad, 0);
}

#[test]
fn log_stream_waits_for_last_even_after_all_operations_arrive() {
    use clank_durable::log_stream::LogStream;
    use clank_wal::{crc32c, recover, FLAG_FIRST, FLAG_LAST, HEADER_SIZE, MAGIC, PAYLOAD_MAX};

    // The scanner accepts short interior blocks, including empty chunks.
    fn append(image: &mut Vec<u8>, flags: u8, chunk: &[u8]) {
        let no = (image.len() / BLOCK_SIZE) as u64;
        let mut b = [0; BLOCK_SIZE];
        b[..4].copy_from_slice(&MAGIC.to_le_bytes());
        b[4..12].copy_from_slice(&7u64.to_le_bytes());
        b[12..20].copy_from_slice(&no.to_le_bytes());
        b[20..24].copy_from_slice(&(chunk.len() as u32).to_le_bytes());
        b[24] = flags;
        b[HEADER_SIZE..HEADER_SIZE + chunk.len()].copy_from_slice(chunk);
        let crc = crc32c(&b);
        b[36..40].copy_from_slice(&crc.to_le_bytes());
        image.extend_from_slice(&b);
    }

    let ops = (0..4924).map(|i| LogOp::Del { table: 1, key: clank_wal::Key::W(i) }).collect();
    let mut bytes = vec![];
    encode_record(&EpochRecord { epoch: 1, ops }, &mut bytes);
    for split in 0..=16 {
        let mut image = vec![];
        append(&mut image, FLAG_FIRST, &bytes[..split]);
        for chunk in bytes[split..].chunks(PAYLOAD_MAX) {
            append(&mut image, 0, chunk);
        }
        for suffix in [&[][..], &[1][..]] {
            let mut input = image.clone();
            append(&mut input, FLAG_LAST, suffix);
            let mut stream = LogStream::new(7, 0);
            let mut staged = Vec::new();
            for block in image.as_chunks::<BLOCK_SIZE>().0 {
                let (next, event) = stream.feed(block).unwrap();
                assert!(matches!(event, LogEvent::Stage(_)));
                assert!(assemble(&mut staged, event).is_none());
                stream = next;
            }
            assert_eq!(staged.len(), 4924);
            assert_eq!(stream.finish(&[]).ok(), Some((0, 0)));
            let (next, event) = stream.feed(&input[image.len()..]).unwrap();
            let rec = assemble(&mut staged, event);
            let (expected, blocks) = recover(7, &input);
            assert_eq!(rec.is_some(), suffix.is_empty());
            assert_eq!(expected.len(), usize::from(rec.is_some()));
            assert_eq!(next.finish(&[]).ok(), Some((blocks, expected.len() as u64)));
            if let Some(record) = rec {
                let mut out = vec![];
                encode_record(&record, &mut out);
                assert_eq!(out, bytes);
            }
        }
    }
}
