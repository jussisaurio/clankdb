//! Write-ahead log: record codec, block framing, crash recovery, superblock.
//!
//! On-disk unit: 4 KiB blocks, appended and never rewritten. Each epoch's
//! record is framed into one or more blocks (FIRST/LAST flags). Recovery is a
//! pure function of the bytes on disk, and is proven to return a prefix of
//! the logged records that contains every record that was durable, under the
//! crash model stated in `frame::crash_ok`.
// Verus-friendly idioms that clippy flags: an explicit `match` instead of
// `matches!`/`Option::map`, `x = x + 1`, `&Vec` parameters (their view is
// what the specs talk about).
#![allow(
    clippy::match_like_matches_macro,
    clippy::manual_map,
    clippy::assign_op_pattern,
    clippy::ptr_arg,
    clippy::collapsible_match,
    clippy::chunks_exact_to_as_chunks
)]
pub mod codec;
pub mod crc;
pub mod frame;
pub mod page;
pub mod superblock;
pub mod tables;

pub use codec::*;
pub use crc::*;
pub use frame::*;
pub use page::*;
pub use superblock::*;
pub use tables::*;
