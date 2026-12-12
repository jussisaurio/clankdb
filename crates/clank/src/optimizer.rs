//! Physical search over alternatives with the same required properties.
//! The caller owns eligibility and materialization. The model sees only
//! work estimates and cannot synthesize a plan, keys or predicate.
//!
//! Compare the primary range against complete secondary equality ranges.
//! Each delivers rows in primary-key order. Price remaining work only.
//! Secondary ranges in hand need one base lookup per actual hit. A new
//! range costs at least an index descent to inspect. The primary range
//! still needs its initial seek and sequential scan. These local prices
//! omit cache residency and projected widths. See backlog/plan-in-glue.md.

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
    /// Pessimistic scan estimate until page-density statistics are
    /// available. Charge one table access per potentially occupied key,
    /// including the initial seek even for a missing key. The span can
    /// only reduce the estimate. It never restricts execution.
    pub(crate) fn primary_range(self, rows: usize, span: Option<u128>) -> u128 {
        let n = u128::try_from(rows).unwrap_or(u128::MAX);
        let visits = span.map_or(n, |width| width.min(n)).max(1);
        visits.saturating_mul(u128::from(self.table_seek))
    }

    pub(crate) fn table_lookups(self, hits: usize) -> u128 {
        u128::from(self.table_seek).saturating_mul(u128::try_from(hits).unwrap_or(u128::MAX))
    }
}

/// Inclusive signed endpoints can cover 2^64 distinct keys.
pub(crate) fn integer_span((lo, hi): (i64, i64)) -> u128 {
    if hi < lo {
        0
    } else {
        u128::from(hi.abs_diff(lo)).saturating_add(1)
    }
}

/// One winner for a single set of required properties. Hold only the
/// incumbent and the challenger. Ties keep the earlier plan for stable
/// execution and reproducible simulation.
pub(crate) struct Search<T> {
    cost: u128,
    winner: T,
}

impl<T> Search<T> {
    pub(crate) fn new(cost: u128, winner: T) -> Self {
        Self { cost, winner }
    }

    pub(crate) fn incumbent(&self) -> &T {
        &self.winner
    }

    /// A challenger must be able to beat the incumbent even after
    /// paying for inspection or the rows already seen in its range.
    pub(crate) fn worth_exploring(&self, lower_bound: u128) -> bool {
        lower_bound < self.cost
    }

    pub(crate) fn offer(&mut self, cost: u128, plan: T) {
        if cost < self.cost {
            self.cost = cost;
            self.winner = plan;
        }
    }

    pub(crate) fn finish(self) -> T {
        self.winner
    }
}
