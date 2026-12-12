//! Physical search over alternatives with the same required properties.
//! The caller owns eligibility and materialization. The model sees only
//! work estimates and cannot synthesize a plan, keys or predicate.
//!
//! The first search is over complete equality ranges of secondary indexes.
//! Each delivers base keys in primary-key order with the full predicate
//! left to check. The range is already in hand when we price its remaining
//! work: one base lookup per actual hit. A competing range costs at least
//! an index descent to inspect. This is a local model of tree seeks, not a
//! latency predictor. See backlog/plan-in-glue.md for the wider plan search.

/// Relative cost of a B+tree descent, in consistent units. Default to
/// counting tree descents. A database may supply measured weights.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CostModel {
    pub index_seek: u64,
    pub table_seek: u64,
}

impl Default for CostModel {
    fn default() -> Self {
        Self { index_seek: 1, table_seek: 1 }
    }
}

impl CostModel {
    pub(crate) fn table_lookups(self, hits: usize) -> u128 {
        u128::from(self.table_seek).saturating_mul(u128::try_from(hits).unwrap_or(u128::MAX))
    }
}

/// One winner for a single set of required properties. Hold only the
/// incumbent and the challenger. Ties keep the earlier plan for stable
/// execution and reproducible simulation.
pub(crate) struct Search<T> {
    winner: Option<(u128, T)>,
}

impl<T> Search<T> {
    pub(crate) fn new() -> Self {
        Self { winner: None }
    }

    /// The best possible challenger would have zero remaining work.
    /// Stop if even that saving cannot pay for inspecting it.
    pub(crate) fn worth_exploring(&self, inspection: u128) -> bool {
        self.winner.as_ref().is_none_or(|(cost, _)| inspection < *cost)
    }

    pub(crate) fn offer(&mut self, cost: u128, plan: T) {
        if self.winner.as_ref().is_none_or(|(best, _)| cost < *best) {
            self.winner = Some((cost, plan));
        }
    }

    pub(crate) fn finish(self) -> Option<T> {
        self.winner.map(|(_, plan)| plan)
    }
}
