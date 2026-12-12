//! Connected left-deep search for a graph of inner joins. The graph must
//! have only total predicates, with each edge identifying two aliases, not
//! catalog ids. An order is a proposal, never a proof of legality.
//!
//! One winner per subset suffices only when the parent needs an unordered
//! bag, and estimates and available paths for the next edge depend on the
//! subset, not how it was produced. Do not use order-specific observations,
//! cache feedback or reordering-sensitive costs here.
use super::{JoinInputs, JoinWork};
use clank_spec::Metered;

#[derive(Clone, Copy)]
pub(crate) struct Alias {
    pub(crate) neighbors: u64,
    pub(crate) full: JoinInputs,
    pub(crate) filtered: JoinInputs,
}

#[derive(Clone, Copy)]
pub(crate) struct Required {
    pub(crate) input_order: bool,
    pub(crate) first_error: bool,
    pub(crate) row_goal: Option<u64>,
    pub(crate) outer_bindings: u64,
}

#[derive(Clone, Copy)]
pub(crate) struct Limits {
    pub(crate) groups: usize,
    pub(crate) transitions: usize,
}

/// Estimates must be deterministic and bounded per call. Prices share one
/// unit. Cardinalities rank alternatives, never justify omitting a scan.
pub(crate) trait Model {
    fn joined_rows(&self, set: u64) -> usize;
    /// Estimated candidates per eligible primary and secondary binding.
    fn hits(&self, prefix: u64, right: usize) -> [Option<usize>; 2];
    fn price(&self, input: JoinInputs, work: JoinWork) -> u128;
    fn build(&self, _right: usize, input: JoinInputs) -> u128 {
        self.price(input, JoinWork::Build)
    }
    /// Seed scan including materialization.
    fn seed(&self, input: JoinInputs) -> u128;
    /// Join output materialization. Unlike the choice within one join,
    /// two different prefixes can have different output costs.
    fn emit(&self, set: u64, rows: usize) -> u128;
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) enum KeepOriginal {
    Properties,
    InvalidGraph,
    Disconnected,
    Effort,
    Memory,
    Saturated,
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Proposal {
    pub(crate) order: Vec<usize>,
    pub(crate) cost: u128,
    pub(crate) groups: usize,
    pub(crate) transitions: usize,
}

#[derive(Clone, Copy)]
struct Group {
    set: u64,
    frontier: u64,
    rows: usize,
    cost: u128,
    parent: usize,
    last: usize,
}

fn extension(model: &impl Model, prefix: &Group, alias: Alias, right: usize, rows: usize) -> u128 {
    if prefix.set == 0 {
        return model.seed(alias.filtered);
    }
    let mut cost = model.build(right, alias.filtered);
    let [primary, secondary] = model.hits(prefix.set, right);
    for (primary, hits) in [(true, primary), (false, secondary)] {
        if let Some(hits_per_probe) = hits {
            let work = JoinWork::Probe { primary, probes: prefix.rows, hits_per_probe, scanned: 0, rereads: 0 };
            cost = cost.min(model.price(alias.full, work));
        }
    }
    cost.saturating_add(model.emit(prefix.set | (1 << right), rows))
}

pub(crate) fn search_in(
    alloc: Metered,
    graph: &[Alias],
    req: Required,
    limits: Limits,
    model: &impl Model,
) -> Result<Proposal, KeepOriginal> {
    use KeepOriginal::*;
    if req.input_order || req.first_error || req.row_goal.is_some() || req.outer_bindings != 0 {
        return Err(Properties);
    }
    let n = graph.len();
    if !(2..=64).contains(&n) {
        return Err(InvalidGraph);
    }
    let all = u64::MAX >> (64usize.saturating_sub(n));
    for (i, node) in graph.iter().enumerate() {
        let bit = 1u64 << i;
        if node.neighbors & (!all | bit) != 0
            || graph
                .iter()
                .enumerate()
                .any(|(j, other)| (node.neighbors & (1 << j) != 0) != (other.neighbors & bit != 0))
        {
            return Err(InvalidGraph);
        }
    }
    // Each level extends only the finalized winners of the preceding
    // level. Sort the offers by subset and cost in place. Keep a single
    // back pointer per winning group. No unmetered hash table or dense
    // allocation indexed by every possible subset.
    let mut groups = Vec::new_in(alloc);
    groups.try_reserve(1).map_err(|_| Memory)?;
    groups.push(Group { set: 0, frontier: all, rows: 0, cost: 0, parent: 0, last: 0 });
    let mut offers = Vec::new_in(alloc);
    let mut transitions = 0usize;
    let mut start = 0;
    for _ in 0..n {
        offers.clear();
        for (i, g) in groups.iter().enumerate().skip(start) {
            let mut next = g.frontier;
            while next != 0 {
                if transitions == limits.transitions {
                    return Err(Effort);
                }
                transitions = transitions.saturating_add(1);
                let right = usize::try_from(next.trailing_zeros()).map_err(|_| InvalidGraph)?;
                next &= next.wrapping_sub(1);
                let alias = *graph.get(right).ok_or(InvalidGraph)?;
                let set = g.set | (1 << right);
                let frontier = if i == 0 { alias.neighbors } else { (g.frontier | alias.neighbors) & !set };
                let rows = if i == 0 { alias.filtered.rows } else { model.joined_rows(set) };
                let cost = g.cost.saturating_add(extension(model, g, alias, right, rows));
                offers.try_reserve(1).map_err(|_| Memory)?;
                offers.push(Group { set, frontier, rows, cost, parent: i, last: right });
            }
        }
        if offers.is_empty() {
            return Err(Disconnected);
        }
        // On ties prefer the original order, comparing from the end.
        offers.sort_unstable_by_key(|g| (g.set, g.cost, std::cmp::Reverse(g.last)));
        start = groups.len();
        let mut previous = 0;
        for &g in offers.iter() {
            if g.set == previous {
                continue;
            }
            if groups.len() > limits.groups {
                return Err(Effort);
            }
            previous = g.set;
            groups.try_reserve(1).map_err(|_| Memory)?;
            groups.push(g);
        }
    }
    let cost = groups.get(start).ok_or(Disconnected)?.cost;
    if cost == u128::MAX {
        return Err(Saturated);
    }
    // Only the proposed permutation (at most 64 ordinals) escapes.
    let mut order = Vec::new();
    order.try_reserve_exact(n).map_err(|_| Memory)?;
    while start != 0 {
        let g = groups.get(start).ok_or(InvalidGraph)?;
        order.push(g.last);
        start = g.parent;
    }
    order.reverse();
    Ok(Proposal { order, cost, groups: groups.len().saturating_sub(1), transitions })
}

#[cfg(test)]
mod tests;
