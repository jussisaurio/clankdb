//! Serializability of epoch-batched OCC.
//!
//! Model: the database is a map from global keys to rows. A transaction is a
//! program from the database it observes to the set of writes it performs;
//! it is *well formed* w.r.t. its declared read ranges and write keys if its
//! writes depend only on the keys inside its read ranges and only touch its
//! declared write keys. (The engine guarantees this by recording every range
//! it scans and every key it writes; see DESIGN.md, trust ledger.)
// Used only by ghost code, which rustc builds erase.
#[cfg(verus_keep_ghost)]
use crate::validate::*;
use clank_spec::*;
use vstd::prelude::*;

verus! {

broadcast use group_bytes_lt;

pub type Db = Map<GKeyV, Seq<Val>>;

/// Writes: `Some(row)` = upsert, `None` = delete.
pub type Ws = Map<GKeyV, Option<Seq<Val>>>;

pub open spec fn apply_ws(db: Db, ws: Ws) -> Db {
    Map::new(
        db.dom().difference(ws.dom()).union(ws.dom().filter(|k: GKeyV| ws[k] is Some)),
        |k: GKeyV|
            if ws.contains_key(k) {
                ws[k]->Some_0
            } else {
                db[k]
            },
    )
}

pub open spec fn covered(reads: Seq<KeyRangeV>, k: GKeyV) -> bool {
    exists|i: int| 0 <= i < reads.len() && range_contains(#[trigger] reads[i], k)
}

/// `a` and `b` are indistinguishable through `reads`.
pub open spec fn agree_on(a: Db, b: Db, reads: Seq<KeyRangeV>) -> bool {
    forall|k: GKeyV|
        #[trigger] covered(reads, k) ==> a.contains_key(k) == b.contains_key(k) && (a.contains_key(
            k,
        ) ==> a[k] == b[k])
}

pub ghost struct Program {
    pub reads: Seq<KeyRangeV>,
    pub writes: Seq<GKeyV>,
    pub body: spec_fn(Db) -> Ws,
}

pub open spec fn program_wf(p: Program) -> bool {
    &&& forall|a: Db, b: Db| agree_on(a, b, p.reads) ==> (p.body)(a) == (p.body)(b)
    &&& forall|db: Db, k: GKeyV| #[trigger] (p.body)(db).contains_key(k) ==> p.writes.contains(k)
}

/// The history is explained by a sequence of states and write sets:
/// `states[i]` is the database after epoch `h.base + i`.
pub open spec fn history_explains(h: HistV, states: Seq<Db>, ws: Seq<Ws>) -> bool {
    &&& states.len() == h.sets.len() + 1
    &&& ws.len() == h.sets.len()
    &&& forall|i: int|
        #![trigger ws[i]]
        0 <= i < h.sets.len() ==> states[i + 1] == apply_ws(states[i], ws[i]) && forall|k: GKeyV|
            #[trigger] ws[i].contains_key(k) ==> h.sets[i].contains(k)
}

/// What actually happens: each committed transaction's writes were computed
/// from its own snapshot, and are applied in batch order on the latest state.
pub open spec fn run_actual(
    h: HistV,
    states: Seq<Db>,
    progs: Seq<Program>,
    reqs: Seq<ReqV>,
    dec: Seq<bool>,
    n: nat,
) -> Db
    decreases n,
{
    if n == 0 {
        states.last()
    } else {
        let prev = run_actual(h, states, progs, reqs, dec, (n - 1) as nat);
        let i = n - 1;
        if dec[i] {
            apply_ws(prev, (progs[i].body)(states[reqs[i].0 - h.base]))
        } else {
            prev
        }
    }
}

/// The serial execution of the committed transactions, in batch order.
pub open spec fn run_serial(start: Db, progs: Seq<Program>, dec: Seq<bool>, n: nat) -> Db
    decreases n,
{
    if n == 0 {
        start
    } else {
        let prev = run_serial(start, progs, dec, (n - 1) as nat);
        let i = n - 1;
        if dec[i] {
            apply_ws(prev, (progs[i].body)(prev))
        } else {
            prev
        }
    }
}

// ---------------------------------------------------------------------------
// Proof of the serializability theorem.
// ---------------------------------------------------------------------------

/// A write set that does not touch `k` leaves `k` alone.
pub proof fn lemma_apply_ws_outside(db: Db, ws: Ws, k: GKeyV)
    requires
        !ws.contains_key(k),
    ensures
        apply_ws(db, ws).contains_key(k) == db.contains_key(k),
        db.contains_key(k) ==> apply_ws(db, ws)[k] == db[k],
{
}

pub proof fn lemma_agree_refl(a: Db, reads: Seq<KeyRangeV>)
    ensures
        agree_on(a, a, reads),
{
}

pub proof fn lemma_agree_trans(a: Db, b: Db, c: Db, reads: Seq<KeyRangeV>)
    requires
        agree_on(a, b, reads),
        agree_on(b, c, reads),
    ensures
        agree_on(a, c, reads),
{
    assert forall|k: GKeyV| #[trigger] covered(reads, k) implies a.contains_key(k) == c.contains_key(k)
        && (a.contains_key(k) ==> a[k] == c[k]) by {}
}

/// Applying a write set that misses every range of `reads` is invisible
/// through `reads`.
pub proof fn lemma_agree_apply(db: Db, w: Ws, wkeys: Seq<GKeyV>, reads: Seq<KeyRangeV>)
    requires
        forall|k: GKeyV| #[trigger] w.contains_key(k) ==> wkeys.contains(k),
        !ranges_hit(reads, wkeys),
    ensures
        agree_on(db, apply_ws(db, w), reads),
{
    assert forall|k: GKeyV| #[trigger] covered(reads, k) implies db.contains_key(k) == apply_ws(
        db,
        w,
    ).contains_key(k) && (db.contains_key(k) ==> db[k] == apply_ws(db, w)[k]) by {
        if w.contains_key(k) {
            assert(wkeys.contains(k));
            let b = choose|b: int| 0 <= b < wkeys.len() && wkeys[b] == k;
            let a = choose|a: int| 0 <= a < reads.len() && range_contains(#[trigger] reads[a], k);
            assert(range_contains(reads[a], wkeys[b]));
            assert(ranges_hit(reads, wkeys));
        }
        lemma_apply_ws_outside(db, w, k);
    }
}

/// The states from epoch `base + s` up to the latest one agree on `reads`
/// if no epoch after `base + s` wrote into `reads`.
pub proof fn lemma_hist_agree(
    h: HistV,
    states: Seq<Db>,
    ws: Seq<Ws>,
    reads: Seq<KeyRangeV>,
    s: int,
)
    requires
        history_explains(h, states, ws),
        0 <= s <= h.sets.len(),
        forall|e: int|
            h.base + s < e <= h.latest() ==> !#[trigger] ranges_hit(reads, h.writes_of(e)),
    ensures
        agree_on(states[s], states.last(), reads),
    decreases h.sets.len() - s,
{
    if s == h.sets.len() {
        lemma_agree_refl(states[s], reads);
    } else {
        lemma_hist_agree(h, states, ws, reads, s + 1);
        let e = h.base + s + 1;
        assert(h.writes_of(e) == h.sets[s]);
        assert(!ranges_hit(reads, h.writes_of(e)));
        assert(states[s + 1] == apply_ws(states[s], ws[s]));
        lemma_agree_apply(states[s], ws[s], h.sets[s], reads);
        lemma_agree_trans(states[s], states[s + 1], states.last(), reads);
    }
}

/// Running committed programs that never write into `reads` is invisible
/// through `reads`.
pub proof fn lemma_serial_agree(
    start: Db,
    progs: Seq<Program>,
    dec: Seq<bool>,
    reads: Seq<KeyRangeV>,
    n: nat,
)
    requires
        n <= progs.len(),
        n <= dec.len(),
        forall|j: int|
            0 <= j < n && #[trigger] dec[j] ==> program_wf(progs[j]) && !ranges_hit(
                reads,
                progs[j].writes,
            ),
    ensures
        agree_on(start, run_serial(start, progs, dec, n), reads),
    decreases n,
{
    if n == 0 {
        lemma_agree_refl(start, reads);
    } else {
        let m = (n - 1) as nat;
        lemma_serial_agree(start, progs, dec, reads, m);
        let prev = run_serial(start, progs, dec, m);
        let i = n - 1;
        if dec[i] {
            let p = progs[i];
            let w = (p.body)(prev);
            assert forall|k: GKeyV| #[trigger] w.contains_key(k) implies p.writes.contains(k) by {
                assert(program_wf(p));
            }
            lemma_agree_apply(prev, w, p.writes, reads);
            lemma_agree_trans(start, prev, apply_ws(prev, w), reads);
        }
    }
}

/// A committed transaction observed exactly what it would observe serially.
pub proof fn lemma_committed_observes(
    h: HistV,
    states: Seq<Db>,
    ws: Seq<Ws>,
    progs: Seq<Program>,
    reqs: Seq<ReqV>,
    i: int,
)
    requires
        history_explains(h, states, ws),
        progs.len() == reqs.len(),
        forall|i: int|
            0 <= i < reqs.len() ==> program_wf(#[trigger] progs[i]) && reqs[i].1 == progs[i].reads
                && reqs[i].2 == progs[i].writes,
        0 <= i < reqs.len(),
        decisions(h, reqs)[i],
    ensures
        (progs[i].body)(states[reqs[i].0 - h.base]) == (progs[i].body)(
            run_serial(states.last(), progs, decisions(h, reqs), i as nat),
        ),
{
    let dec = decisions(h, reqs);
    lemma_decisions_index(h, reqs, i);
    let r = reqs[i];
    let reads = r.1;
    assert(req_ok(h, r));
    let s = r.0 - h.base;
    assert forall|e: int| h.base + s < e <= h.latest() implies !#[trigger] ranges_hit(
        reads,
        h.writes_of(e),
    ) by {}
    lemma_hist_agree(h, states, ws, reads, s);
    assert forall|j: int| 0 <= j < i && #[trigger] dec[j] implies program_wf(progs[j])
        && !ranges_hit(reads, progs[j].writes) by {
        assert(program_wf(progs[j]) && reqs[j].2 == progs[j].writes);
        assert(!batch_conflict(reqs, dec, i));
    }
    let ser = run_serial(states.last(), progs, dec, i as nat);
    lemma_serial_agree(states.last(), progs, dec, reads, i as nat);
    lemma_agree_trans(states[s], states.last(), ser, reads);
    assert(program_wf(progs[i]));
    assert(progs[i].reads == reads);
}

/// The actual (snapshot-computed) run equals the serial run, given that every
/// committed transaction observed what it would observe serially.
pub proof fn lemma_run_eq(
    h: HistV,
    states: Seq<Db>,
    progs: Seq<Program>,
    reqs: Seq<ReqV>,
    dec: Seq<bool>,
    n: nat,
)
    requires
        forall|i: int|
            0 <= i < n && #[trigger] dec[i] ==> (progs[i].body)(states[reqs[i].0 - h.base]) == (
            progs[i].body)(run_serial(states.last(), progs, dec, i as nat)),
    ensures
        run_actual(h, states, progs, reqs, dec, n) == run_serial(states.last(), progs, dec, n),
    decreases n,
{
    if n > 0 {
        lemma_run_eq(h, states, progs, reqs, dec, (n - 1) as nat);
    }
}

/// Serializability theorem.
pub proof fn theorem_serializable(
    h: HistV,
    states: Seq<Db>,
    ws: Seq<Ws>,
    progs: Seq<Program>,
    reqs: Seq<ReqV>,
)
    requires
        history_explains(h, states, ws),
        progs.len() == reqs.len(),
        forall|i: int|
            0 <= i < reqs.len() ==> program_wf(#[trigger] progs[i]) && reqs[i].1 == progs[i].reads
                && reqs[i].2 == progs[i].writes,
    ensures
        ({
            let dec = decisions(h, reqs);
            &&& forall|n: nat|
                n <= reqs.len() ==> #[trigger] run_actual(h, states, progs, reqs, dec, n)
                    == run_serial(states.last(), progs, dec, n)
            // each committed transaction observed exactly what it would have
            // observed running serially
            &&& forall|i: int|
                0 <= i < reqs.len() && #[trigger] dec[i] ==> (progs[i].body)(
                    states[reqs[i].0 - h.base],
                ) == (progs[i].body)(run_serial(states.last(), progs, dec, i as nat))
        }),
{
    let dec = decisions(h, reqs);
    lemma_decisions_len(h, reqs);
    assert forall|i: int| 0 <= i < reqs.len() && #[trigger] dec[i] implies (progs[i].body)(
        states[reqs[i].0 - h.base],
    ) == (progs[i].body)(run_serial(states.last(), progs, dec, i as nat)) by {
        lemma_committed_observes(h, states, ws, progs, reqs, i);
    }
    assert forall|n: nat| n <= reqs.len() implies #[trigger] run_actual(h, states, progs, reqs, dec, n)
        == run_serial(states.last(), progs, dec, n) by {
        lemma_run_eq(h, states, progs, reqs, dec, n);
    }
}

/// A program that reads key `k` (through range `r`) and writes it: it
/// deletes `k` if it is present and inserts an empty row if it is not.
pub open spec fn toggle(k: GKeyV, r: KeyRangeV) -> Program {
    Program {
        reads: seq![r],
        writes: seq![k],
        body: |db: Db|
            Map::<GKeyV, Option<Seq<Val>>>::empty().insert(
                k,
                if db.contains_key(k) {
                    None
                } else {
                    Some(Seq::empty())
                },
            ),
    }
}

/// A program that reads `k` (through a range that holds it) and writes
/// only `k` is well formed.
pub proof fn lemma_toggle_wf(k: GKeyV, r: KeyRangeV)
    requires
        range_contains(r, k),
    ensures
        program_wf(toggle(k, r)),
{
    let p = toggle(k, r);
    assert(range_contains(p.reads[0], k));
    assert(covered(p.reads, k));
    assert forall|a: Db, b: Db| agree_on(a, b, p.reads) implies (p.body)(a) == (p.body)(b) by {
        assert(a.contains_key(k) == b.contains_key(k));
    }
    assert forall|db: Db, x: GKeyV| #[trigger] (p.body)(db).contains_key(x) implies p.writes.contains(x) by {
        assert(p.writes[0] == x);
    }
}

/// THE WITNESS of `theorem_serializable`: a history and a batch that meet
/// its `requires`, so its hypotheses do not contradict each other. Keys are
/// the one-byte strings 1 and 2 of tree 1, read through the ranges
/// `[1, 2)` and `[2, 3)`. Epoch 1 wrote key 1. Of the batch, request 0 reads and writes key 1 at the
/// latest snapshot and commits; request 1 reads key 1 at snapshot 0 and
/// aborts on epoch 1; request 2 reads key 1 at the latest snapshot and
/// aborts on request 0; request 3 reads and writes key 2 and commits.
pub proof fn witness_serializable() {
    let k = GKeyV { table: 1, key: seq![1u8] };
    let k2 = GKeyV { table: 1, key: seq![2u8] };
    let r = KeyRangeV { table: 1, lo: seq![1u8], hi: Some(seq![2u8]) };
    let r2 = KeyRangeV { table: 1, lo: seq![2u8], hi: Some(seq![3u8]) };
    assert(bytes_lt(seq![1u8], seq![2u8]));
    assert(bytes_lt(seq![2u8], seq![3u8]));
    assert(range_contains(r, k));
    assert(range_contains(r2, k2));
    assert(!range_contains(r2, k));
    let h = HistV { base: 0, sets: seq![seq![k]] };
    let db0 = Map::<GKeyV, Seq<Val>>::empty();
    let w0 = Map::<GKeyV, Option<Seq<Val>>>::empty().insert(k, Some(Seq::empty()));
    let states = seq![db0, apply_ws(db0, w0)];
    let ws = seq![w0];
    let p = toggle(k, r);
    let p2 = toggle(k2, r2);
    let progs = seq![p, p, p, p2];
    let q: ReqV = (1, seq![r], seq![k]);
    let reqs = seq![q, (0u64, seq![r], seq![k]), q, (1u64, seq![r2], seq![k2])];
    lemma_toggle_wf(k, r);
    lemma_toggle_wf(k2, r2);
    assert(h.sets[0][0] == k);
    assert(history_explains(h, states, ws));
    assert forall|i: int| 0 <= i < reqs.len() implies program_wf(#[trigger] progs[i]) && reqs[i].1 == progs[i].reads
        && reqs[i].2 == progs[i].writes by {}
    theorem_serializable(h, states, ws, progs, reqs);
    // The batch reaches every outcome of `decisions`.
    assert(range_contains(seq![r][0], seq![k][0]));
    assert(ranges_hit(seq![r], seq![k]));
    assert(!ranges_hit(seq![r2], seq![k]));
    assert(h.writes_of(1) == seq![k]);
    assert(ranges_hit(reqs[1].1, h.writes_of(1)));
    assert(req_ok(h, reqs[0]));
    assert(!req_ok(h, reqs[1]));
    assert(req_ok(h, reqs[2]));
    assert(req_ok(h, reqs[3]));
    assert(reqs.drop_last() =~= reqs.take(3));
    assert(reqs.take(3).drop_last() =~= reqs.take(2));
    assert(reqs.take(2).drop_last() =~= reqs.take(1));
    assert(reqs.take(1).drop_last() =~= Seq::<ReqV>::empty());
    assert(decisions(h, Seq::<ReqV>::empty()) =~= Seq::<bool>::empty());
    assert(reqs.take(1).last() == reqs[0] && reqs.take(2).last() == reqs[1] && reqs.take(3).last() == reqs[2]);
    assert(decisions(h, reqs.take(1)) =~= seq![true]);
    assert(decisions(h, reqs.take(2)) =~= seq![true, false]);
    let d3 = decisions(h, reqs.take(3));
    assert(d3[0] && ranges_hit(reqs.take(3)[2].1, reqs.take(3)[0].2));
    assert(d3 =~= seq![true, false, false]);
    assert forall|j: int| 0 <= j < d3.len() && #[trigger] d3[j] implies !ranges_hit(reqs.last().1, reqs[j].2) by {
        assert(j == 0);
    }
    assert(decisions(h, reqs) =~= seq![true, false, false, true]);
}

} // verus!
