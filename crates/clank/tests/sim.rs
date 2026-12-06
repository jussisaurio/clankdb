//! Deterministic simulation of the whole engine.
//!
//! With `Options::sim` the database starts no threads: a connection that
//! would wait steps the commit, log and checkpoint lanes itself, in an
//! order drawn from a seed. One seed drives everything: the SQL workload on
//! several connections (interleaved transactions, autocommit statements,
//! explicit and size-triggered checkpoints), the engine's interleaving,
//! power cuts, crash images, clean shutdowns and recovery.
//!
//! Checked against an independent model:
//!   * every statement's outcome, and every read inside and outside a
//!     transaction;
//!   * serializability: a committed writing transaction, replayed in commit
//!     order on the model, makes the same statements fail;
//!   * recovery gives exactly the acknowledged state, or the in-flight
//!     commit's state if power failed during it; after a clean shutdown,
//!     exactly the acknowledged state;
//!   * no error is reported as internal (a protocol violation or a stalled
//!     simulation);
//!   * the same seed gives the same run.
mod common;

use clank::vfs::{SimRng, SimVfs, Vfs};
use clank::{Connection, Database, Error, Options, Output};
use common::{gen_op, is_io, read_all, rows_of, Model, Op, SELECT_ALL};
use std::collections::BTreeMap;
use std::sync::Arc;

#[derive(Default)]
struct Stats {
    crashes: u64,
    clean: u64,
    commits: u64,
    txn_commits: u64,
    conflicts: u64,
    checkpoints: u64,
    checkpoints_failed: u64,
    auto_rotations: u64,
    pending_won: u64,
    pending_lost: u64,
}

/// A fingerprint of a run's observable outcomes.
struct Trace(u64);

impl Trace {
    fn note(&mut self, x: u64) {
        self.0 = (self.0 ^ x).wrapping_mul(0x0100_0000_01b3);
    }
}

/// An open transaction: its view of the table and its statements, with
/// whether each succeeded.
struct Open {
    snap: Model,
    view: Model,
    ops: Vec<(Op, bool)>,
}

struct Conn {
    c: Connection,
    txn: Option<Open>,
}

/// An I/O error, never an internal one.
fn io(seed: u64, e: &Error) -> bool {
    if let Error::Io(m) = e {
        assert!(!m.contains("internal"), "seed {seed}: {m}");
    }
    is_io(e)
}

fn open(seed: u64, cycle: u64, vfs: &SimVfs, opts: &Options) -> (Database, u64) {
    let (db, info) = Database::open_info(Arc::new(vfs.clone()) as Arc<dyn Vfs>, opts.clone())
        .unwrap_or_else(|e| panic!("seed {seed} cycle {cycle}: recovery failed: {e}"));
    (db, info.replayed_records)
}

/// One seeded run: several cycles of work, each ending in a crash or a
/// clean shutdown, then recovery. Returns the run's fingerprint.
fn scenario(seed: u64, st: &mut Stats) -> u64 {
    let mut rng = SimRng::new(seed);
    let opts = Options {
        checkpoint_bytes: match rng.below(3) {
            0 => u64::MAX,
            1 => 256 + rng.below(1024),
            _ => 2048 + rng.below(16384),
        },
        max_batch: 1 + rng.below(4) as usize,
        history_epochs: 2 + rng.below(64) as usize,
        sim: Some(rng.next()),
        // A buffer pool smaller than the data: leaves go through the page file.
        pool_pages: (seed % 4) as usize,
        ..Options::default()
    };
    let mut tr = Trace(0xcbf2_9ce4_8422_2325);
    let mut vfs = SimVfs::new();
    let mut model: Model = BTreeMap::new();
    let mut pending: Option<Model> = None;
    let mut created = false;

    for cycle in 0..5 {
        let (db, replayed) = open(seed, cycle, &vfs, &opts);
        tr.note(replayed);
        if created {
            // Which outcome recovery chose; both are legal.
            let got = read_all(&db);
            if got != model {
                match &pending {
                    Some(p) if *p == got => {
                        st.pending_won += 1;
                        model = got;
                    },
                    _ => panic!(
                        "seed {seed} cycle {cycle}: recovered state is neither the acknowledged state nor the in-flight one\n\
                         acked:   {model:?}\npending: {pending:?}\ngot:     {got:?}"
                    ),
                }
            } else if pending.is_some() {
                st.pending_lost += 1;
            }
        } else {
            // Table creation is itself a commit; make it before any fault.
            db.connect().execute("CREATE TABLE t (id INTEGER PRIMARY KEY, a INTEGER, b TEXT)").unwrap();
            created = true;
        }
        pending = None;
        if cycle == 4 {
            break;
        }

        let power_cut = rng.below(3) != 0;
        if power_cut {
            vfs.fail_after(1 + rng.below(120));
        }
        let mut conns: Vec<Conn> = (0..1 + rng.below(3)).map(|_| Conn { c: db.connect(), txn: None }).collect();
        let mut log_bytes = db.log_bytes();
        'work: for _ in 0..1 + rng.below(80) {
            let i = rng.below(conns.len() as u64) as usize;
            let conn = &mut conns[i];
            let action = rng.below(16);
            tr.note(action);
            if action == 0 {
                // Explicit checkpoint. Failure loses nothing.
                match db.checkpoint() {
                    Ok(()) => st.checkpoints += 1,
                    Err(e) if io(seed, &e) => st.checkpoints_failed += 1,
                    Err(e) => panic!("seed {seed}: checkpoint -> {e}"),
                }
            } else if let Some(mut t) = conn.txn.take() {
                match action {
                    1..=8 => {
                        let op = gen_op(&mut rng);
                        let (sql, params) = op.sql();
                        let ok = op.apply(&mut t.view);
                        match conn.c.execute_with(&sql, &params) {
                            Ok(Output::Affected(n)) => {
                                assert!(ok, "seed {seed}: {op:?} should fail");
                                tr.note(n);
                            },
                            Err(Error::Constraint(_)) => assert!(!ok, "seed {seed}: {op:?} failed"),
                            // A page write failed: nothing committed.
                            Err(e) if io(seed, &e) => break 'work,
                            other => panic!("seed {seed}: {op:?} -> {other:?}"),
                        }
                        t.ops.push((op, ok));
                        conn.txn = Some(t);
                    },
                    9 => {
                        let r = conn.c.query(SELECT_ALL, &[]).unwrap_or_else(|e| panic!("seed {seed}: read -> {e}"));
                        assert_eq!(rows_of(r), t.view, "seed {seed}: a transaction's read differs from its view");
                        conn.txn = Some(t);
                    },
                    10 => {
                        conn.c.execute("ROLLBACK").unwrap();
                    },
                    _ => {
                        // Commit order is the serial order: replay on the
                        // committed state. A transaction that wrote nothing
                        // may commit at its snapshot instead.
                        let mut after = model.clone();
                        let same = t.ops.iter().all(|(op, ok)| op.apply(&mut after) == *ok);
                        let wrote = t.view != t.snap;
                        match conn.c.execute("COMMIT") {
                            Ok(_) if !wrote => tr.note(1),
                            Ok(_) => {
                                assert!(same, "seed {seed}: not serializable: {:?}", t.ops);
                                model = after;
                                st.commits += 1;
                                st.txn_commits += 1;
                                tr.note(2);
                            },
                            Err(Error::Conflict) => {
                                st.conflicts += 1;
                                tr.note(3);
                            },
                            Err(e) if io(seed, &e) => {
                                if wrote && same {
                                    pending = Some(after);
                                }
                                break 'work;
                            },
                            Err(e) => panic!("seed {seed}: COMMIT -> {e}"),
                        }
                    },
                }
            } else {
                match action {
                    1..=3 => match conn.c.execute("BEGIN") {
                        Ok(_) => conn.txn = Some(Open { snap: model.clone(), view: model.clone(), ops: Vec::new() }),
                        Err(e) if io(seed, &e) => break 'work,
                        Err(e) => panic!("seed {seed}: BEGIN -> {e}"),
                    },
                    4 => match conn.c.query(SELECT_ALL, &[]) {
                        Ok(r) => assert_eq!(rows_of(r), model, "seed {seed}: a read differs from the model"),
                        Err(e) if io(seed, &e) => break 'work,
                        Err(e) => panic!("seed {seed}: read -> {e}"),
                    },
                    _ => {
                        let op = gen_op(&mut rng);
                        let (sql, params) = op.sql();
                        let mut after = model.clone();
                        let ok = op.apply(&mut after);
                        match conn.c.execute_with(&sql, &params) {
                            Ok(_) => {
                                assert!(ok, "seed {seed}: {op:?} should fail");
                                model = after;
                                st.commits += 1;
                                tr.note(4);
                            },
                            Err(Error::Constraint(_)) => {
                                assert!(!ok, "seed {seed}: {op:?} failed");
                                tr.note(5);
                            },
                            Err(e) if io(seed, &e) => {
                                // The statement ran fully before its commit failed.
                                pending = Some(after);
                                break 'work;
                            },
                            Err(e) => panic!("seed {seed}: {op:?} -> {e}"),
                        }
                    },
                }
            }
            let now = db.log_bytes();
            if now < log_bytes && action != 0 {
                // Rotated by the size trigger, not by an explicit checkpoint.
                st.auto_rotations += 1;
            }
            log_bytes = now;
        }
        tr.note(db.epoch());
        tr.note(vfs.ops());

        if !power_cut && rng.below(2) == 0 {
            // Clean shutdown: everything acknowledged is on disk, and
            // nothing else.
            drop(conns);
            drop(db);
            vfs = vfs.crash_image(rng.next());
            st.clean += 1;
            let (db, _) = open(seed, cycle, &vfs, &opts);
            assert_eq!(read_all(&db), model, "seed {seed} cycle {cycle}: state after a clean shutdown");
        } else {
            // Crash: an image of the running system.
            let image = vfs.crash_image(rng.next());
            drop(conns);
            drop(db);
            vfs = image;
            st.crashes += 1;
        }
    }
    tr.0
}

fn seeds() -> u64 {
    std::env::var("CLANK_SIM_SEEDS").ok().and_then(|s| s.parse().ok()).unwrap_or(300)
}

#[test]
fn simulation_matches_model() {
    let n = seeds();
    let mut st = Stats::default();
    for seed in 0..n {
        scenario(seed, &mut st);
    }
    eprintln!(
        "simulation: {n} seeds, {} crashes, {} clean shutdowns, {} commits ({} multi-statement), {} conflicts, \
         {} checkpoints ({} failed), {} size-triggered rotations, in-flight commit survived {} / lost {}",
        st.crashes,
        st.clean,
        st.commits,
        st.txn_commits,
        st.conflicts,
        st.checkpoints,
        st.checkpoints_failed,
        st.auto_rotations,
        st.pending_won,
        st.pending_lost
    );
    assert!(st.crashes > 0 && st.clean > 0 && st.conflicts > 0 && st.auto_rotations > 0);
}

#[test]
fn simulation_is_deterministic() {
    let mut st = Stats::default();
    for seed in 0..seeds().min(50) {
        assert_eq!(scenario(seed, &mut st), scenario(seed, &mut st), "seed {seed}: two runs differ");
    }
}
