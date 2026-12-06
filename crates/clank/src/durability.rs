//! On-disk layout, recovery and checkpoints.
//!
//! Files (all in one directory):
//! * `MANIFEST`: two 4 KiB superblock slots; the valid one with the higher
//!   sequence number is current (`pick_superblock`, verified).
//! * `log.<g>`: redo log generation `g`: framed epoch records, blocks
//!   numbered from 0 (`frame_record` / `recover`, verified).
//! * `ckpt.<i>`: checkpoint: the full state at `ckpt_epoch`, framed exactly
//!   like a log with generation `i`.
//!
//! Invariants that make recovery a pure function of the directory:
//! 1. A log generation is never appended to after a crash: recovery always
//!    starts a new generation, so the verified crash model (`crash_ok`:
//!    every block past the durable prefix is either the intended one or
//!    rejected) holds per file.
//! 2. Generations are created in order and the directory entry is synced
//!    before the first record is written, so the live generations form a
//!    contiguous range `log_gen ..`.
//! 3. Epoch numbers are contiguous across the checkpoint and all live logs;
//!    a gap or repeat is reported as corruption, never skipped.
//! 4. A checkpoint file is fully synced before the manifest names it; files
//!    no manifest names are garbage and are removed on open.
#![expect(clippy::disallowed_methods, reason = "driver: listed in checks/effects.txt")]
use crate::error::{Error, Result};
use crate::state::{apply_log_ops, DbState};
use crate::vfs::{VFile, Vfs};
use clank_spec::{TableDef, Value};
use clank_wal::{
    decode_superblock, encode_record, encode_superblock, frame_record, pick_superblock, recover, EpochRecord, LogOp,
    Superblock, BLOCK_SIZE, SB_SLOT,
};
use std::sync::Arc;

pub const MANIFEST: &str = "MANIFEST";

pub fn log_name(gen: u64) -> String {
    format!("log.{gen:010}")
}

pub fn ckpt_name(id: u64) -> String {
    format!("ckpt.{id:010}")
}

fn parse_name(name: &str, prefix: &str) -> Option<u64> {
    name.strip_prefix(prefix)?.parse().ok()
}

/// Write superblock `sb` into its slot (seq mod 2) and make it durable.
pub fn write_manifest(vfs: &dyn Vfs, file: &dyn VFile, sb: &Superblock) -> Result<()> {
    let _ = vfs;
    let mut slot = encode_superblock(sb);
    slot.resize(SB_SLOT, 0);
    file.write_at((sb.seq % 2) * SB_SLOT as u64, &slot)?;
    file.sync()?;
    Ok(())
}

fn read_manifest(file: &dyn VFile) -> Result<Option<Superblock>> {
    let bytes = file.read_all()?;
    let slot = |i: usize| {
        let s = i * SB_SLOT;
        if bytes.len() >= s + SB_SLOT {
            decode_superblock(&bytes[s..s + SB_SLOT])
        } else {
            None
        }
    };
    Ok(pick_superblock(slot(0), slot(1)))
}

/// Everything `open` needs to resume.
pub struct Recovered {
    pub state: DbState,
    pub manifest: Arc<dyn VFile>,
    pub sb: Superblock,
    /// The freshly created log generation to append to.
    pub gen: u64,
    pub log: Arc<dyn VFile>,
    pub replayed_records: u64,
}

fn apply_record(state: &mut DbState, rec: EpochRecord, expect_epoch: u64) -> Result<()> {
    if rec.epoch != expect_epoch {
        return Err(Error::Corrupt(format!("epoch {} found where {} expected", rec.epoch, expect_epoch)));
    }
    apply_log_ops(state, rec.ops)?;
    state.epoch = expect_epoch;
    Ok(())
}

pub fn open_and_recover(vfs: &dyn Vfs) -> Result<Recovered> {
    let names = vfs.list()?;
    let has_data = names.iter().any(|n| n.starts_with("log.") || n.starts_with("ckpt."));

    // 1. Manifest.
    let mut sb = None;
    let mut manifest = None;
    if vfs.exists(MANIFEST) {
        let f = vfs.open(MANIFEST)?;
        sb = read_manifest(&*f)?;
        manifest = Some(f);
    }
    let (manifest, sb) = match (manifest, sb) {
        (Some(f), Some(sb)) => (f, sb),
        (_, None) if !has_data => {
            // Fresh database (or a creation that never became durable).
            let f = vfs.create(MANIFEST)?;
            f.write_at(0, &vec![0u8; 2 * SB_SLOT])?;
            let sb = Superblock { seq: 1, ckpt_epoch: 0, ckpt_id: 0, ckpt_blocks: 0, log_gen: 1 };
            write_manifest(vfs, &*f, &sb)?;
            vfs.sync_dir()?;
            (f, sb)
        },
        _ => return Err(Error::Corrupt("no valid superblock in MANIFEST".into())),
    };

    // 2. Checkpoint.
    let mut state = DbState::default();
    if sb.ckpt_id != 0 {
        let f = vfs.open(&ckpt_name(sb.ckpt_id)).map_err(|e| Error::Corrupt(format!("checkpoint missing: {e}")))?;
        let bytes = f.read_all()?;
        let (recs, blocks) = recover(sb.ckpt_id, &bytes);
        if blocks != sb.ckpt_blocks {
            return Err(Error::Corrupt(format!(
                "checkpoint has {blocks} valid blocks, manifest says {}",
                sb.ckpt_blocks
            )));
        }
        for rec in recs {
            if rec.epoch != sb.ckpt_epoch {
                return Err(Error::Corrupt("checkpoint record with wrong epoch".into()));
            }
            apply_log_ops(&mut state, rec.ops)?;
        }
        state.epoch = sb.ckpt_epoch;
    }

    // 3. Log generations, in order, while they exist.
    let mut gen = sb.log_gen;
    let mut replayed = 0;
    while vfs.exists(&log_name(gen)) {
        let f = vfs.open(&log_name(gen))?;
        // Whatever we read must stay what is on disk: make it durable first.
        f.sync()?;
        let bytes = f.read_all()?;
        let (recs, _blocks) = recover(gen, &bytes);
        for rec in recs {
            let e = state.epoch + 1;
            apply_record(&mut state, rec, e)?;
            replayed += 1;
        }
        gen += 1;
    }

    // 4. A fresh generation for new commits (never append to a recovered one).
    let log = vfs.create(&log_name(gen))?;
    vfs.sync_dir()?;

    // 5. Garbage: logs before the manifest's range, unreferenced checkpoints.
    let mut removed = false;
    for n in vfs.list()? {
        let dead = parse_name(&n, "log.").is_some_and(|g| g < sb.log_gen)
            || parse_name(&n, "ckpt.").is_some_and(|i| i != sb.ckpt_id);
        if dead {
            vfs.remove(&n)?;
            removed = true;
        }
    }
    if removed {
        vfs.sync_dir()?;
    }

    Ok(Recovered { state, manifest, sb, gen, log, replayed_records: replayed })
}

/// Rows per checkpoint record.
const CKPT_CHUNK: usize = 4096;

/// Serialize `state` as checkpoint `id` (framed with generation `id`).
/// Returns the file image and its block count.
pub fn checkpoint_image(state: &DbState, id: u64) -> (Vec<u8>, u64) {
    let mut out = Vec::new();
    let mut blocks = 0u64;
    let mut payload = Vec::new();
    let mut emit = |ops: Vec<LogOp>, out: &mut Vec<u8>, blocks: &mut u64| {
        payload.clear();
        encode_record(&EpochRecord { epoch: state.epoch, ops }, &mut payload);
        *blocks += frame_record(id, *blocks, &payload, out);
    };
    let defs: Vec<TableDef> = state.catalog.tables().map(|d| (**d).clone()).collect();
    emit(defs.iter().cloned().map(LogOp::CreateTable).collect(), &mut out, &mut blocks);
    for def in &defs {
        let tree = &state.trees[&def.id];
        let mut ops = Vec::with_capacity(CKPT_CHUNK);
        for s in tree.scan(i64::MIN, i64::MAX) {
            for i in s.start..s.end {
                let row: Vec<Value> = s.leaf.row(i);
                ops.push(LogOp::Put { table: def.id, key: s.leaf.key(i), row });
                if ops.len() == CKPT_CHUNK {
                    emit(std::mem::take(&mut ops), &mut out, &mut blocks);
                }
            }
        }
        if !ops.is_empty() {
            emit(ops, &mut out, &mut blocks);
        }
    }
    let _ = BLOCK_SIZE;
    (out, blocks)
}

/// Write checkpoint `id` for `state` and switch the manifest to it.
/// `log_gen` is the first log generation holding epochs after `state.epoch`.
pub fn write_checkpoint(
    vfs: &dyn Vfs,
    manifest: &dyn VFile,
    cur: &Superblock,
    state: &DbState,
    id: u64,
    log_gen: u64,
) -> Result<Superblock> {
    let (image, blocks) = checkpoint_image(state, id);
    let f = vfs.create(&ckpt_name(id))?;
    f.write_at(0, &image)?;
    f.sync()?;
    vfs.sync_dir()?;
    let sb = Superblock { seq: cur.seq + 1, ckpt_epoch: state.epoch, ckpt_id: id, ckpt_blocks: blocks, log_gen };
    write_manifest(vfs, manifest, &sb)?;
    // The new manifest is durable: everything it does not name is garbage.
    for n in vfs.list()? {
        let dead =
            parse_name(&n, "log.").is_some_and(|g| g < log_gen) || parse_name(&n, "ckpt.").is_some_and(|i| i != id);
        if dead {
            vfs.remove(&n)?;
        }
    }
    vfs.sync_dir()?;
    Ok(sb)
}
