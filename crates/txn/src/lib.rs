//! Deterministic epoch-batched optimistic concurrency control.
//!
//! * `validate`: the commit decision procedure (exact spec `decisions`).
//! * `coalesce`: merging write batches (right wins), and its agreement with
//!   sequential application under `apply_ops`.
//! * `theory`: the serializability theorem — committing a validated batch
//!   whose transactions each computed their writes from their own snapshot
//!   yields exactly the state of running the committed transactions serially,
//!   in batch order, on the latest state.
pub mod coalesce;
pub mod theory;
pub mod validate;

pub use coalesce::*;
pub use theory::*;
pub use validate::*;
