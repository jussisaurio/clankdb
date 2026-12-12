use super::*;
use crate::optimizer::{JoinCosts, DEFAULT_PAGE_READ};

const BAG: Required = Required { input_order: false, first_error: false, row_goal: None, outer_bindings: 0 };
const LIMITS: Limits = Limits { groups: 1024, transitions: 8192 };

struct Fixture {
    chain: Option<usize>,
    page_read: u64,
    emit_row: u128,
}

impl Model for Fixture {
    fn joined_rows(&self, set: u64) -> usize {
        if let Some(selected) = self.chain {
            return if set & 4 != 0 { selected } else { 32768 };
        }
        ((set as usize % 1024) * 239) % 1024
    }
    fn hits(&self, prefix: u64, right: usize) -> [Option<usize>; 2] {
        if self.chain.is_some() {
            return [
                (prefix >> (right + 1) & 1 != 0).then_some(1),
                (right > 0 && prefix >> (right - 1) & 1 != 0).then_some(1),
            ];
        }
        let x = (prefix as usize).wrapping_add(right);
        [(x % 3 == 1).then_some(1), (!x.is_multiple_of(3)).then_some(x % 5)]
    }
    fn price(&self, input: JoinInputs, work: JoinWork) -> u128 {
        JoinCosts::default().price(input, work, self.page_read)
    }
    // Proxy only: use one build's CPU and page charges for the seed, and
    // charge a separate per-row copy price for intermediate output.
    fn seed(&self, input: JoinInputs) -> u128 {
        self.price(input, JoinWork::Build)
    }
    fn emit(&self, _set: u64, rows: usize) -> u128 {
        self.emit_row.saturating_mul(rows as u128)
    }
}

fn fixture() -> Fixture {
    Fixture { chain: None, page_read: DEFAULT_PAGE_READ, emit_row: JoinCosts::default().build_row.into() }
}

fn graph(n: usize, mut edges: u64) -> Vec<Alias> {
    let mut nodes: Vec<_> = (0..n)
        .map(|i| {
            let full = JoinInputs { table: 1, rows: 10000 + i, leaves: 50, frames: i };
            Alias { neighbors: 0, full, filtered: JoinInputs { rows: (i * 71) % 251, leaves: i + 1, ..full } }
        })
        .collect();
    for i in 0..n {
        for j in i + 1..n {
            if edges & 1 != 0 {
                nodes[i].neighbors |= 1 << j;
                nodes[j].neighbors |= 1 << i;
            }
            edges >>= 1;
        }
    }
    nodes
}

// Independent scoring from a complete permutation. No memo, frontier,
// predecessor chain or pruning. Check all cross-product exclusions.
fn score(nodes: &[Alias], order: &[usize], model: &impl Model) -> Option<u128> {
    assert_eq!(nodes.len(), order.len());
    let mut cost = 0u128;
    let mut prefix = 0;
    let mut probes = 0;
    for &right in order {
        let node = nodes[right];
        let bit = 1 << right;
        assert_eq!(prefix & bit, 0);
        if prefix == 0 {
            cost = model.seed(node.filtered);
            probes = node.filtered.rows;
        } else {
            if prefix & node.neighbors == 0 {
                return None;
            }
            let mut prices = vec![model.price(node.filtered, JoinWork::Build)];
            for (i, hits) in model.hits(prefix, right).into_iter().enumerate() {
                if let Some(hits_per_probe) = hits {
                    prices.push(model.price(
                        node.full,
                        JoinWork::Probe { primary: i == 0, probes, hits_per_probe, scanned: 0, rereads: 0 },
                    ));
                }
            }
            probes = model.joined_rows(prefix | bit);
            cost = cost.saturating_add(*prices.iter().min().unwrap()).saturating_add(model.emit(prefix | bit, probes));
        }
        prefix |= bit;
    }
    Some(cost)
}

fn exhaustive(nodes: &[Alias], order: &mut [usize], i: usize, model: &impl Model) -> Option<u128> {
    if i == order.len() {
        return score(nodes, order, model);
    }
    (i..order.len())
        .filter_map(|j| {
            order.swap(i, j);
            let price = exhaustive(nodes, order, i + 1, model);
            order.swap(i, j);
            price
        })
        .min()
}

#[test]
fn all_graphs_through_five_aliases() {
    for n in 2..=5 {
        for edges in 0..1 << (n * (n - 1) / 2) {
            let g = graph(n, edges);
            for read in [0, DEFAULT_PAGE_READ] {
                let model = Fixture { page_read: read, ..fixture() };
                let best = exhaustive(&g, &mut (0..n).collect::<Vec<_>>(), 0, &model);
                let result = search(&g, BAG, LIMITS, &model);
                if let Some(best) = best {
                    let winner = result.unwrap();
                    assert_eq!(winner.cost, best);
                    assert_eq!(score(&g, &winner.order, &model), Some(best));
                } else {
                    assert_eq!(result, Err(KeepOriginal::Disconnected));
                }
            }
        }
    }
}

#[test]
fn selective_last_alias() {
    // Measured three-way permutation join. Aliases c,b,a share one table id.
    let mut g = graph(3, 0b101);
    let full = JoinInputs { table: 1, rows: 32768, leaves: 63, frames: 0 };
    for a in &mut g {
        a.full = full;
        a.filtered = full;
    }
    for n in [2, 8, 4096] {
        let model = Fixture { chain: Some(n), ..fixture() };
        g[2].filtered = JoinInputs { rows: n, leaves: if n == 4096 { 8 } else { 1 }, ..full };
        let winner = search(&g, BAG, LIMITS, &model).unwrap();
        let original = score(&g, &[0, 1, 2], &model).unwrap();
        let best = exhaustive(&g, &mut [0, 1, 2], 0, &model).unwrap();
        assert_eq!(winner.cost, best);
        assert!(winner.cost < original);
        if n == 2 {
            assert_eq!(winner.order, [2, 1, 0]);
            assert_eq!(winner.cost, 6600 + 2 * (14500 + 100));
        }
        eprintln!("n={n} original={original} {winner:?}");
    }
}

#[test]
fn limits_and_properties_keep_the_original() {
    use KeepOriginal::*;
    let model = fixture();
    let req = BAG;
    let g = graph(5, u64::MAX);
    for r in [
        Required { input_order: true, ..req },
        Required { first_error: true, ..req },
        Required { row_goal: Some(1), ..req },
        Required { outer_bindings: 1, ..req },
    ] {
        assert_eq!(search(&g, r, LIMITS, &model), Err(Properties));
    }
    let win = search(&g, req, LIMITS, &model).unwrap();
    // Complete graph: 2^n-1 nonempty groups, n*2^(n-1) incoming edges.
    assert_eq!((win.groups, win.transitions), (31, 80));
    assert_eq!(search(&g, req, Limits { groups: 31, transitions: 80 }, &model), Ok(win));
    for limits in [Limits { groups: 30, ..LIMITS }, Limits { transitions: 79, ..LIMITS }] {
        assert_eq!(search(&g, req, limits, &model), Err(Effort));
    }
    assert_eq!(search(&g, req, LIMITS, &Fixture { emit_row: u128::MAX, ..fixture() }), Err(Saturated));
    assert_eq!(search(&graph(65, 0), req, LIMITS, &model), Err(InvalidGraph));
    assert_eq!(search(&graph(64, u64::MAX), req, Limits { transitions: 10, ..LIMITS }, &model), Err(Effort));
    let mut malformed = g;
    malformed[1].neighbors = 0;
    assert_eq!(search(&malformed, req, LIMITS, &model), Err(InvalidGraph));
}

#[test]
fn sparse_chain_reaches_the_highest_bit() {
    // All connected subsets are intervals. Every nonsingleton interval
    // can be reached from its two endpoint removals.
    let mut g = graph(64, 0);
    for i in 1..64 {
        g[i].neighbors |= 1 << (i - 1);
        g[i - 1].neighbors |= 1 << i;
    }
    let model = fixture();
    let limits = Limits { groups: 64 * 65 / 2, transitions: 64 * 64 };
    let win = search(&g, BAG, limits, &model).unwrap();
    assert_eq!((win.groups, win.transitions), (limits.groups, limits.transitions));
    assert_eq!(score(&g, &win.order, &model), Some(win.cost));
}

fn search(graph: &[Alias], req: Required, limits: Limits, model: &impl Model) -> Result<Proposal, KeepOriginal> {
    let budget = crate::mem::Budget::new(usize::MAX, None);
    search_in(budget.alloc(), graph, req, limits, model)
}

#[test]
fn refusal_refunds_all_levels() {
    let g = graph(5, u64::MAX);
    for bytes in [0, 512, 2048, 4096] {
        let budget = crate::mem::Budget::new(bytes, None);
        assert_eq!(search_in(budget.alloc(), &g, BAG, LIMITS, &fixture()), Err(KeepOriginal::Memory));
        assert_eq!(budget.used(), 0);
    }
}
