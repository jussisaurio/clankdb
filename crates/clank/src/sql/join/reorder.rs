//! Propose an order using only resident statistics. An edge enters this
//! graph only when both sides have a single-column unique lookup. On a
//! connected subset, each row of any alias then matches at most one
//! combination. Min cardinality is a conservative estimate independent
//! of join order, including for self joins and nullable unique indexes.
use super::*;
use crate::optimizer::order::{search_in, Alias, Limits, Model, Required};
use crate::optimizer::{JoinCosts, JoinEstimate, JoinInputs, JoinWork, DEFAULT_PAGE_READ};
use clank_exec::remap::checked_predicates;

#[derive(Default, Clone, Copy)]
struct Links {
    primary: u64,
    secondary: u64,
}
impl Links {
    fn connect(&mut self, neighbor: usize, primary: bool) {
        if primary {
            self.primary |= 1 << neighbor;
        } else {
            self.secondary |= 1 << neighbor;
        }
    }
}

struct Prices<'a> {
    graph: &'a [Alias],
    links: &'a [Links],
    tables: &'a [BoundTable],
    policy: Option<&'a dyn crate::ScanPolicy>,
    budget: usize,
}
impl Model for Prices<'_> {
    fn joined_rows(&self, set: u64) -> usize {
        self.graph
            .iter()
            .enumerate()
            .filter(|(i, _)| set & (1 << i) != 0)
            .map(|(_, a)| a.filtered.rows)
            .min()
            .unwrap_or(0)
    }
    fn hits(&self, prefix: u64, right: usize) -> [Option<usize>; 2] {
        let Some(l) = self.links.get(right) else {
            return [None, None];
        };
        [l.primary, l.secondary].map(|mask| (mask & prefix != 0).then_some(1))
    }
    fn price(&self, input: JoinInputs, work: JoinWork) -> u128 {
        match self.policy {
            Some(p) => p.join_cost(input, work),
            None => JoinCosts::default().price(input, work, DEFAULT_PAGE_READ),
        }
    }
    fn build(&self, right: usize, input: JoinInputs) -> u128 {
        if self.tables.get(right).is_none_or(|t| !JoinEstimate::fits(input.rows, t.def.cols.len(), self.budget)) {
            return u128::MAX;
        }
        self.price(input, JoinWork::Build)
    }
    fn seed(&self, input: JoinInputs) -> u128 {
        self.price(input, JoinWork::Build)
    }
    fn emit(&self, _set: u64, rows: usize) -> u128 {
        let costs = self.policy.map_or_else(JoinCosts::default, |p| p.join_costs());
        u128::from(costs.build_row).saturating_mul(u128::try_from(rows).unwrap_or(u128::MAX))
    }
}

pub(super) fn propose(
    txn: &Txn,
    from: &[BoundTable],
    ons: &[Option<Expr>],
    pred: &Option<Expr>,
    lay: &Layout,
    alloc: Metered,
) -> Option<(Vec<BoundTable>, Vec<Expr>)> {
    let n = from.len();
    if !(3..=64).contains(&n)
        || ons.len() != n
        || from.first()?.kind != JoinKind::First
        || ons.first()?.is_some()
        || from.iter().skip(1).any(|t| !matches!(t.kind, JoinKind::Inner | JoinKind::Cross))
    {
        return None;
    }
    let mut links = vec![Links::default(); n];
    let mut locals = vec![Vec::new(); n];
    for (i, p) in ons.iter().chain(std::iter::once(pred)).enumerate() {
        let Some(p) = p else { continue };
        let end = *lay.offs.get(i.saturating_add(1).min(n))?;
        if !pred_total(p, lay.types.get(..end)?) {
            return None;
        }
        let mut cs = Vec::new();
        conjuncts(p.clone(), &mut cs);
        for c in cs {
            let Some((a, b)) = lay.table_span(&c) else { continue };
            let off = *lay.offs.get(a)?;
            if a == b {
                locals.get_mut(a)?.push(remap(&c, &|k| k.saturating_sub(off)));
            } else if let Some((x, y)) = lay.equi_key(&c, b) {
                let left = txn.unique_probe(from.get(a)?.def.id, x.checked_sub(off)?);
                let right = txn.unique_probe(from.get(b)?.def.id, y);
                if let (Some(l), Some(r)) = (left, right) {
                    links.get_mut(a)?.connect(b, l);
                    links.get_mut(b)?.connect(a, r);
                }
            }
        }
    }
    let mut graph = Vec::with_capacity(n);
    for ((t, l), local) in from.iter().zip(&links).zip(locals) {
        let neighbors = l.primary | l.secondary;
        if neighbors == 0 {
            return None;
        }
        let (full, filtered) = txn.order_inputs(t.def.id, and_all(local))?;
        graph.push(Alias { neighbors, full, filtered });
    }
    let prices = Prices {
        graph: &graph,
        links: &links,
        tables: from,
        policy: txn.join_policy(),
        budget: txn.query_budget().ceiling(),
    };
    let req = Required { input_order: false, first_error: false, row_goal: None, outer_bindings: 0 };
    // Bound planner effort independently of execution cardinalities.
    let limits = Limits { groups: 4096, transitions: 32768 };
    let order = search_in(alloc, &graph, req, limits, &prices).ok()?.order;
    if order.iter().copied().eq(0..n) {
        return None;
    }
    let clauses = checked_predicates(ons, pred, &lay.types, &lay.offs, &order)?;
    if clauses.len() > n {
        return None;
    }
    let tables = order
        .iter()
        .enumerate()
        .map(|(i, &a)| {
            Some(BoundTable {
                def: from.get(a)?.def.clone(),
                kind: if i == 0 { JoinKind::First } else { JoinKind::Inner },
                on: None,
            })
        })
        .collect::<Option<Vec<_>>>()?;
    Some((tables, clauses))
}
