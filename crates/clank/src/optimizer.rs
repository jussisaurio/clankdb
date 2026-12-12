//! Physical search over alternatives with the same required properties.
//! The caller owns eligibility and materialization. The model sees only
//! work estimates and cannot synthesize a plan, keys or predicate.
//!
//! For access paths, compare the primary range against complete secondary equality ranges.
//! Each delivers rows in primary-key order. Price remaining work only.
//! Secondary ranges in hand need one base lookup per actual hit. A new
//! range costs at least an index descent to inspect. The primary range
//! still needs its initial seek and sequential scan. These scan prices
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

/// Marginal prices for binding and executing separate right scans versus
/// materializing and hashing the right input once. Shared output work is
/// omitted. All prices use the same units within this comparison.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct JoinCosts {
    pub build_row: u64,
    pub primary_probe: u64,
    pub secondary_probe: u64,
    pub extra_hit: u64,
}

impl Default for JoinCosts {
    fn default() -> Self {
        Self { build_row: 50, primary_probe: 750, secondary_probe: 1300, extra_hit: 500 }
    }
}

/// Approximate incremental nanoseconds for a page file read and decode.
/// Calibrated by comparing the zero-frame and warm cases of join_prices.
pub const DEFAULT_PAGE_READ: u64 = 6500;

/// Facts available before either alternative is run. The frame count is
/// capacity, not a promise that this table owns the whole pool.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct JoinInputs {
    pub table: u32,
    pub rows: usize,
    pub frames: usize,
}

/// Price the same remaining left input, including a possible restart
/// with a hash build if a probe revealed high fanout.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum JoinWork {
    Build,
    Probe { primary: bool, probes: usize, hits_per_probe: usize },
}

fn wide(n: usize) -> u128 {
    u128::try_from(n).unwrap_or(u128::MAX)
}

impl JoinCosts {
    /// Estimate steady-state page misses under uniform independent accesses.
    /// Approximate leaf occupancy by the tree's split target. Scans visit
    /// each base leaf once. Secondary probes compete for frames across both
    /// trees. This ignores key locality, sharding and other queries.
    pub fn price(self, input: JoinInputs, work: JoinWork, page_read: u64) -> u128 {
        let leaves = input.rows.div_ceil(clank_store::LEAF_TARGET);
        let read = u128::from(page_read);
        match work {
            JoinWork::Build => {
                let cpu = wide(input.rows).saturating_mul(u128::from(self.build_row));
                cpu.saturating_add(wide(leaves.saturating_sub(input.frames)).saturating_mul(read))
            },
            JoinWork::Probe { primary, probes, hits_per_probe } => {
                let descents = if primary { 1 } else { 2 };
                let working = leaves.saturating_mul(descents);
                let miss = read
                    .saturating_mul(wide(working.saturating_sub(input.frames)))
                    .checked_div(wide(working))
                    .unwrap_or(0);
                let cpu = if primary { self.primary_probe } else { self.secondary_probe };
                let seek = u128::from(cpu).saturating_add(wide(descents).saturating_mul(miss));
                let extra_hit = u128::from(self.extra_hit).saturating_add(miss);
                let extra = wide(hits_per_probe.saturating_sub(1)).saturating_mul(extra_hit);
                wide(probes).saturating_mul(seek.saturating_add(extra))
            },
        }
    }
}

/// Keep eligibility outside the replaceable price function. The outer
/// vector alone must fit for a build. The allocator checks actual use.
pub(crate) struct JoinEstimate {
    input: JoinInputs,
    primary: bool,
    build: Option<u128>,
    policy: Option<std::sync::Arc<dyn crate::ScanPolicy>>,
}

impl JoinEstimate {
    pub(crate) fn new(
        input: JoinInputs,
        primary: bool,
        budget: usize,
        policy: Option<std::sync::Arc<dyn crate::ScanPolicy>>,
    ) -> Self {
        let mut estimate = Self { input, primary, build: None, policy };
        let bytes = input.rows.checked_mul(std::mem::size_of::<Vec<clank_spec::Value>>());
        if bytes.is_some_and(|n| n <= budget) {
            estimate.build = Some(estimate.price(JoinWork::Build));
        }
        estimate
    }

    fn price(&self, work: JoinWork) -> u128 {
        match &self.policy {
            Some(p) => p.join_cost(self.input, work),
            None => JoinCosts::default().price(self.input, work, DEFAULT_PAGE_READ),
        }
    }

    pub(crate) fn full_scan(&self, hits: usize) -> bool {
        hits == self.input.rows
    }

    pub(crate) fn prefer_probes(&self, probes: usize, hits_per_probe: usize) -> bool {
        self.build
            .is_none_or(|build| self.price(JoinWork::Probe { primary: self.primary, probes, hits_per_probe }) < build)
    }
}
