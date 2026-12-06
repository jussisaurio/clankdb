//! # clank-spec — the shared formal vocabulary of ClankDB.
//!
//! Every verified crate states its contracts in terms of the definitions in
//! this crate. Nothing here is "implementation": the exec types are the
//! narrowest possible carriers of the spec types, and every exec function in
//! this crate is verified.
//!
//! Layering (see DESIGN.md):
//!   value    — SQL values (`Val` spec / `Value` exec), column types, rows
//!   column   — columnar storage vectors and their meaning (`Column::val`)
//!   entries  — sorted (key,row) sequences, key-ops and the batch-apply
//!              semantics every storage structure must refine
//!   catalog  — table definitions
//!   keys     — global keys and key ranges (the vocabulary of isolation)
#![allow(unused_imports)]

pub mod catalog;
pub mod column;
pub mod entries;
pub mod keys;
pub mod value;

pub use catalog::*;
pub use column::*;
pub use entries::*;
pub use keys::*;
pub use value::*;
