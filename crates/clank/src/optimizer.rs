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

/// Build pricing sees estimated rows and leaf visits for the local
/// predicate. Probe pricing sees the full relation for locality. The frame count is
/// capacity, not a promise that this table owns the whole pool.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct JoinInputs {
    pub table: u32,
    pub rows: usize,
    pub leaves: usize,
    pub frames: usize,
}

/// Price the same remaining left input, including a possible restart
/// with a hash build if a probe revealed high fanout.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum JoinWork {
    Build,
    Probe {
        primary: bool,
        probes: usize,
        hits_per_probe: usize,
        /// Completed physical probes, including the current range if open.
        scanned: usize,
        /// Buffer misses after the initial binding warmed its path.
        rereads: u64,
    },
}

fn wide(n: usize) -> u128 {
    u128::try_from(n).unwrap_or(u128::MAX)
}

impl JoinCosts {
    /// Scans visit each base leaf once at its actual occupancy.
    /// Start with the price of reaching a page, then use measured page
    /// reads to price the suffix. This allows adjacent and repeated probes
    /// to keep their locality even when the whole table exceeds capacity.
    pub fn price(self, input: JoinInputs, work: JoinWork, page_read: u64) -> u128 {
        let leaves = input.leaves;
        let read = u128::from(page_read);
        match work {
            JoinWork::Build => {
                let cpu = wide(input.rows).saturating_mul(u128::from(self.build_row));
                cpu.saturating_add(wide(leaves.saturating_sub(input.frames)).saturating_mul(read))
            },
            JoinWork::Probe { primary, probes, hits_per_probe, scanned, rereads } => {
                let descents = if primary { 1 } else { 2 };
                let cpu = if primary { self.primary_probe } else { self.secondary_probe };
                let extra = wide(hits_per_probe.saturating_sub(1)).saturating_mul(u128::from(self.extra_hit));
                let work = wide(probes).saturating_mul(u128::from(cpu).saturating_add(extra));
                // After opening a range, its I/O is sunk. We can still
                // discard it before projection and hash the same suffix.
                let pending = probes.saturating_sub(usize::from(scanned > 0));
                let io = if input.frames == 0 {
                    wide(pending).saturating_mul(wide(descents)).saturating_mul(read)
                } else if scanned == 0 && leaves.saturating_mul(descents) > input.frames {
                    wide(descents).saturating_mul(read)
                } else {
                    // One scan alone says nothing about reuse. The mean
                    // after warmup accounts for both index and table I/O.
                    let per_probe = u128::from(rereads)
                        .saturating_mul(read)
                        .checked_div(wide(scanned.saturating_sub(1)))
                        .unwrap_or(0);
                    wide(pending).saturating_mul(per_probe)
                };
                work.saturating_add(io)
            },
        }
    }
}

/// Keep eligibility outside the replaceable price function. Check the
/// estimated fixed footprint before comparing build and probe costs.
pub(crate) struct JoinEstimate {
    input: JoinInputs,
    primary: bool,
    build: Option<u128>,
    scanned: usize,
    rereads: u64,
    policy: Option<std::sync::Arc<dyn crate::ScanPolicy>>,
}

impl JoinEstimate {
    pub(crate) fn new(
        input: JoinInputs,
        build: JoinInputs,
        primary: bool,
        columns: usize,
        budget: usize,
        policy: Option<std::sync::Arc<dyn crate::ScanPolicy>>,
    ) -> Self {
        let mut estimate = Self { input, primary, build: None, scanned: 0, rereads: 0, policy };
        if Self::fits(build.rows, columns, budget) {
            estimate.build = Some(estimate.price(build, JoinWork::Build));
        }
        estimate
    }

    pub(crate) fn fits(rows: usize, columns: usize, budget: usize) -> bool {
        // materialize projects every column. Price both the row handle
        // and its cells, plus the heads and next arrays in join.rs.
        // Payloads, vector growth, output and concurrent usage remain
        // outside this estimate.
        use clank_spec::Value;
        let bytes = columns
            .checked_mul(size_of::<Value>())
            .and_then(|cells| cells.checked_add(size_of::<Vec<Value>>()))
            .and_then(|width| rows.checked_mul(width))
            .and_then(|matrix| {
                let heads = rows.checked_next_power_of_two()?;
                let index = heads.checked_add(rows)?.checked_mul(size_of::<usize>())?;
                matrix.checked_add(index)
            });
        bytes.is_some_and(|n| n <= budget)
    }

    fn price(&self, input: JoinInputs, work: JoinWork) -> u128 {
        match &self.policy {
            Some(p) => p.join_cost(input, work),
            None => JoinCosts::default().price(input, work, DEFAULT_PAGE_READ),
        }
    }

    pub(crate) fn observe(&mut self, reads: u64) {
        if self.scanned > 0 {
            self.rereads = self.rereads.saturating_add(reads);
        }
        self.scanned = self.scanned.saturating_add(1);
    }

    pub(crate) fn full_scan(&self, hits: usize) -> bool {
        hits == self.input.rows
    }

    pub(crate) fn prefer_probes(&self, probes: usize, hits_per_probe: usize) -> bool {
        self.build.is_none_or(|build| {
            self.price(
                self.input,
                JoinWork::Probe {
                    primary: self.primary,
                    probes,
                    hits_per_probe,
                    scanned: self.scanned,
                    rereads: self.rereads,
                },
            ) < build
        })
    }
}

/// Access paths narrowed by a left binding. The scan can choose
/// among these and local-only alternatives for each actual binding.
pub(crate) struct ProbePaths {
    pub primary: bool,
    secondary: Vec<u32>,
}

impl ProbePaths {
    pub fn contains(&self, index: Option<u32>) -> bool {
        index.map_or(self.primary, |id| self.secondary.contains(&id))
    }

    pub fn enumerate<'a>(
        primary: &[usize],
        secondary: impl Iterator<Item = (u32, &'a [usize])>,
        local: impl Fn(usize) -> bool,
        bindings: &[usize],
        allowed: impl Fn(u32, &[usize]) -> bool,
    ) -> Option<Self> {
        // A primary prefix must grow. A secondary equality must become
        // complete and require at least one column from the left.
        let primary = primary.iter().find(|&&c| !local(c)).is_some_and(|c| bindings.contains(c));
        let mut paths = Self { primary, secondary: Vec::new() };
        for (id, key) in secondary {
            let mut missing = key.iter().filter(|&&c| !local(c)).peekable();
            if missing.peek().is_some() && missing.all(|c| bindings.contains(c)) && allowed(id, key) {
                paths.secondary.push(id);
            }
        }
        (primary || !paths.secondary.is_empty()).then_some(paths)
    }
}

#[test]
fn probe_paths_require_strictly_more_key_information() {
    // Enumerate overlapping, disjoint and redundant bindings. The
    // reference compares prefix lengths before and after each binding.
    let pk = [0, 1, 2];
    let indexes = [(5, &[2, 1][..]), (7, &[3][..])];
    for fixed in 0u32..16 {
        for bound in 0u32..16 {
            let has = |mask: u32, col: usize| mask & (1 << col) != 0;
            let keys: Vec<_> = (0..4).filter(|&i| has(bound, i)).collect();
            for disabled in [None, Some(5), Some(7)] {
                let paths = ProbePaths::enumerate(
                    &pk,
                    indexes.into_iter(),
                    |i| has(fixed, i),
                    &keys,
                    |id, _| Some(id) != disabled,
                );
                let chosen = |id| paths.as_ref().is_some_and(|p| p.contains(id));
                let prefix = |mask| pk.iter().take_while(|&&i| has(mask, i)).count();
                assert_eq!(chosen(None), prefix(fixed | bound) > prefix(fixed));
                for (id, cols) in indexes {
                    let complete = |mask| cols.iter().all(|&i| has(mask, i));
                    assert_eq!(chosen(Some(id)), Some(id) != disabled && complete(fixed | bound) && !complete(fixed));
                }
            }
        }
    }
}

pub(crate) mod order;
