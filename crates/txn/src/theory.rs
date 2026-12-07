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

pub type Db = Map<GKey, Seq<Val>>;

/// Writes: `Some(row)` = upsert, `None` = delete.
pub type Ws = Map<GKey, Option<Seq<Val>>>;

pub open spec fn apply_ws(db: Db, ws: Ws) -> Db {
    Map::new(
        db.dom().difference(ws.dom()).union(ws.dom().filter(|k: GKey| ws[k] is Some)),
        |k: GKey|
            if ws.contains_key(k) {
                ws[k]->Some_0
            } else {
                db[k]
            },
    )
}

pub open spec fn covered(reads: Seq<KeyRange>, k: GKey) -> bool {
    exists|i: int| 0 <= i < reads.len() && range_contains(#[trigger] reads[i], k)
}

/// `a` and `b` are indistinguishable through `reads`.
pub open spec fn agree_on(a: Db, b: Db, reads: Seq<KeyRange>) -> bool {
    forall|k: GKey|
        #[trigger] covered(reads, k) ==> a.contains_key(k) == b.contains_key(k) && (a.contains_key(
            k,
        ) ==> a[k] == b[k])
}

pub ghost struct Program {
    pub reads: Seq<KeyRange>,
    pub writes: Seq<GKey>,
    pub body: spec_fn(Db) -> Ws,
}

pub open spec fn program_wf(p: Program) -> bool {
    &&& forall|a: Db, b: Db| agree_on(a, b, p.reads) ==> (p.body)(a) == (p.body)(b)
    &&& forall|db: Db, k: GKey| #[trigger] (p.body)(db).contains_key(k) ==> p.writes.contains(k)
}

/// The history is explained by a sequence of states and write sets:
/// `states[i]` is the database after epoch `h.base + i`.
pub open spec fn history_explains(h: HistV, states: Seq<Db>, ws: Seq<Ws>) -> bool {
    &&& states.len() == h.sets.len() + 1
    &&& ws.len() == h.sets.len()
    &&& forall|i: int|
        #![trigger ws[i]]
        0 <= i < h.sets.len() ==> states[i + 1] == apply_ws(states[i], ws[i]) && forall|k: GKey|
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
pub proof fn lemma_apply_ws_outside(db: Db, ws: Ws, k: GKey)
    requires
        !ws.contains_key(k),
    ensures
        apply_ws(db, ws).contains_key(k) == db.contains_key(k),
        db.contains_key(k) ==> apply_ws(db, ws)[k] == db[k],
{
}

pub proof fn lemma_agree_refl(a: Db, reads: Seq<KeyRange>)
    ensures
        agree_on(a, a, reads),
{
}

pub proof fn lemma_agree_trans(a: Db, b: Db, c: Db, reads: Seq<KeyRange>)
    requires
        agree_on(a, b, reads),
        agree_on(b, c, reads),
    ensures
        agree_on(a, c, reads),
{
    assert forall|k: GKey| #[trigger] covered(reads, k) implies a.contains_key(k) == c.contains_key(k)
        && (a.contains_key(k) ==> a[k] == c[k]) by {}
}

/// Applying a write set that misses every range of `reads` is invisible
/// through `reads`.
pub proof fn lemma_agree_apply(db: Db, w: Ws, wkeys: Seq<GKey>, reads: Seq<KeyRange>)
    requires
        forall|k: GKey| #[trigger] w.contains_key(k) ==> wkeys.contains(k),
        !ranges_hit(reads, wkeys),
    ensures
        agree_on(db, apply_ws(db, w), reads),
{
    assert forall|k: GKey| #[trigger] covered(reads, k) implies db.contains_key(k) == apply_ws(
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
    reads: Seq<KeyRange>,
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
    reads: Seq<KeyRange>,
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
            assert forall|k: GKey| #[trigger] w.contains_key(k) implies p.writes.contains(k) by {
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

} // verus!
