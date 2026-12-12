//! The durability protocol as sans-io state machines, verified with Verus.
//!
//! Each machine is a plain value that takes events (IO completions, read
//! data, commit epochs, requests) and returns one command at a time as plain
//! data. None of them touches files, threads or clocks; the drivers in
//! `crates/clank` execute the commands against a `Vfs` and feed back the
//! results.
//!
//! * [`writer::LogWriter`]: group commit (one write + one fsync per batch),
//!   log rotation, publish/ack after durability, fail-stop.
//! * [`ckpt::Checkpointer`]: checkpoint file, manifest switch, garbage
//!   collection.
//! * [`pager::Pager`]: the page checkpointer (page writes, manifest
//!   switch, garbage collection), built to replace the checkpointer.
//! * [`recovery::Recovery`]: manifest choice, checkpoint and log replay,
//!   fresh log generation, garbage collection.
//! * [`committer::Committer`]: the epoch queue between the commit lane and
//!   the log writer; seals the rotation boundary.
//! * [`engine::Engine`]: committer, log writer and checkpointer as one
//!   machine with two command lanes (log and checkpoint). It owns the
//!   checkpoint trigger and the rotation boundary.
//! * [`compose`]: the log writer's and the checkpointer's IO touch disjoint
//!   files, so each keeps the other's start condition on one disk.
//! * [`restart`]: recovery on a disk a crash left (Theorem 1, to the
//!   records replayed: `restart::theorem_durable`).
//! * [`rebuild`]: the tables those records give (Theorem 1, to the tables:
//!   `rebuild::theorem_durable_tables`).
//! * [`witness`]: a run that meets every hypothesis of Theorem 1, driven
//!   against an in-memory disk.
//!
//! Every machine keeps a ghost trace of what it emitted and what it was told
//! (`model::Fact`). The safety properties are stated over that trace and
//! over the abstract disk the trace produces (`model::disk_of`), and each
//! machine proves them as an invariant of every step.

pub mod append;
pub mod ckpt;
pub mod committer;
pub mod compose;
pub mod engine;
pub mod log_stream;
pub mod model;
pub mod pager;
pub mod rebuild;
pub mod recovery;
pub mod restart;
pub mod stream;
pub mod witness;
pub mod writer;

pub use model::{FileId, Io};
