//! Write-ahead log: record codec, block framing, crash recovery, superblock.
//!
//! On-disk unit: 4 KiB blocks, appended and never rewritten. Each epoch's
//! record is framed into one or more blocks (FIRST/LAST flags). Recovery is a
//! pure function of the bytes on disk, and is proven to return a prefix of
//! the logged records that contains every record that was durable, under the
//! crash model stated in `frame::crash_ok`.
pub mod codec;
pub mod crc;
pub mod frame;
pub mod superblock;

pub use codec::*;
pub use crc::*;
pub use frame::*;
pub use superblock::*;
