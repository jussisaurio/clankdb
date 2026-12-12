//! # clank-spec — the shared formal vocabulary of ClankDB.
//!
//! Every verified crate states its contracts in terms of the definitions in
//! this crate. Nothing here is "implementation": the exec types are the
//! narrowest possible carriers of the spec types, and every exec function in
//! this crate is verified except the `Metered` allocator shim in `mem`
//! (listed in `checks/trust.txt`).
//!
//! Layering (see DESIGN.md):
//!   value    — SQL values (`Val` spec / `Value` exec), column types, rows
//!   column   — columnar storage vectors and their meaning (`Column::val`)
//!   entries  — sorted (key,row) sequences, key-ops and the batch-apply
//!              semantics every storage structure must refine
//!   catalog  — table definitions
//!   keys     — global keys and key ranges (the vocabulary of isolation)
//!   mem      — fallible growth and the metered allocator (memory budgets)
//!   keyenc   — the order-preserving encoding of a tuple as a byte string,
//!              and its proofs
//!   key      — keys at run time (`Key`), their order, and the key of a row
//!   index    — the content of a secondary index and how a write changes it
//!   plan     — the meaning of expressions, plans and queries (the new
//!              query core; not re-exported)
//!   bag      — sequences compared as multisets, and the operations that
//!              keep them equal
//!   rewrite  — the rewrites a planner may apply, each proven to keep the
//!              meaning of a plan (`equiv`)
//!   congr    — a rewrite below an aggregate or a join keeps the meaning of
//!              the whole
// Verified code is written in the Rust subset Verus accepts, in the shape its
// proofs follow. Clippy's style rewrites (`matches!`, `if let` chains,
// `RangeInclusive::contains`, `is_multiple_of`, slices for `&Vec` in
// spec-facing signatures, ...) are often unsupported there, so they are off.
#![allow(
    clippy::single_match,
    clippy::collapsible_match,
    clippy::ptr_arg,
    clippy::len_zero,
    clippy::len_without_is_empty,
    clippy::manual_map,
    clippy::manual_range_contains,
    clippy::manual_is_multiple_of,
    clippy::implicit_saturating_sub,
    clippy::vec_init_then_push,
    clippy::explicit_auto_deref,
    clippy::match_like_matches_macro,
    clippy::needless_range_loop
)]

pub mod bag;
pub mod catalog;
pub mod column;
pub mod congr;
pub mod entries;
pub mod index;
pub mod key;
pub mod key_split;
pub mod keyenc;
pub mod keys;
pub mod mem;
pub mod plan;
pub mod rewrite;
pub mod value;

pub use catalog::*;
pub use column::*;
pub use entries::*;
pub use index::*;
pub use key::*;
pub use keyenc::*;
pub use keys::*;
pub use mem::*;
pub use value::*;
