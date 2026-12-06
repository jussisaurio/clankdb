//! The durability protocol as sans-io state machines, verified with Verus.
//!
//! Three machines, each a plain value that takes events (IO completions,
//! read data, commit epochs, requests) and returns one command at a time as
//! plain data. None of them touches files, threads or clocks; the drivers in
//! `crates/clank` execute the commands against a `Vfs` and feed back the
//! results.
//!
//! * [`writer::LogWriter`]: group commit (one write + one fsync per batch),
//!   log rotation, publish/ack after durability, fail-stop.
//! * [`ckpt::Checkpointer`]: checkpoint file, manifest switch, garbage
//!   collection.
//! * [`recovery::Recovery`]: manifest choice, checkpoint and log replay,
//!   fresh log generation, garbage collection.
//!
//! Every machine keeps a ghost trace of what it emitted and what it was told
//! (`model::Fact`). The safety properties are stated over that trace and
//! over the abstract disk the trace produces (`model::disk_of`), and each
//! machine proves them as an invariant of every step.

pub mod ckpt;
pub mod model;
pub mod recovery;
pub mod writer;

pub use model::{FileId, Io};
