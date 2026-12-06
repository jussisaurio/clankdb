//! Crash-recovery testing against an independent model.
//!
//! A seeded workload of autocommit statements, multi-statement transactions
//! and checkpoints runs on the in-memory crash-simulating file system. At a
//! random point power is cut (every later I/O fails) or a crash image is
//! taken of the live system. The image keeps an arbitrary subset of unsynced
//! writes, some torn at sector granularity. Recovery must then
//!   * succeed (never report corruption), and
//!   * produce exactly the last acknowledged state, or - if a commit was in
//!     flight when power failed - possibly that commit's state,
//!
//! and the recovered database must keep working through further crashes.
use clank::vfs::{SimRng, SimVfs, Vfs};
use clank::{Database, Error, Options, Output, Value};
use std::collections::BTreeMap;
use std::sync::Arc;

type Row = (Option<i64>, Option<String>);
type Model = BTreeMap<i64, Row>;

#[derive(Clone, Debug)]
enum Op {
    Insert(i64, Option<i64>, Option<String>),
    Update { lo: i64, hi: i64, d: i64 },
    Delete { lo: i64, hi: i64 },
}

impl Op {
    fn sql(&self) -> (String, Vec<Value>) {
        match self {
            Op::Insert(k, a, b) => {
                ("INSERT INTO t (id, a, b) VALUES (?, ?, ?)".into(), vec![(*k).into(), (*a).into(), b.clone().into()])
            },
            Op::Update { lo, hi, d } => (
                "UPDATE t SET a = a + ? WHERE id BETWEEN ? AND ?".into(),
                vec![(*d).into(), (*lo).into(), (*hi).into()],
            ),
            Op::Delete { lo, hi } => {
                ("DELETE FROM t WHERE id >= ? AND id <= ?".into(), vec![(*lo).into(), (*hi).into()])
            },
        }
    }

    /// Apply to the model. `false` = the statement must fail (duplicate key).
    fn apply(&self, m: &mut Model) -> bool {
        match self {
            Op::Insert(k, a, b) => {
                if m.contains_key(k) {
                    return false;
                }
                m.insert(*k, (*a, b.clone()));
            },
            Op::Update { lo, hi, d } => {
                for (_, r) in m.range_mut(*lo..=*hi) {
                    r.0 = r.0.map(|a| a + d);
                }
            },
            Op::Delete { lo, hi } => {
                let ks: Vec<i64> = m.range(*lo..=*hi).map(|(k, _)| *k).collect();
                for k in ks {
                    m.remove(&k);
                }
            },
        }
        true
    }
}

fn gen_op(rng: &mut SimRng) -> Op {
    let key = |rng: &mut SimRng| rng.below(64) as i64 + 1;
    match rng.below(10) {
        0..=5 => {
            let a = if rng.below(8) == 0 { None } else { Some(rng.below(1000) as i64) };
            let b = if rng.below(8) == 0 { None } else { Some(format!("v{}", rng.below(100_000))) };
            Op::Insert(key(rng), a, b)
        },
        6..=7 => {
            let lo = key(rng);
            Op::Update { lo, hi: lo + rng.below(8) as i64, d: rng.below(21) as i64 - 10 }
        },
        _ => {
            let lo = key(rng);
            Op::Delete { lo, hi: lo + rng.below(4) as i64 }
        },
    }
}

fn read_all(db: &Database) -> Model {
    let r = db.connect().query("SELECT id, a, b FROM t ORDER BY id", &[]).expect("read after recovery");
    r.rows
        .into_iter()
        .map(|row| {
            let k = match row[0] {
                Value::Int(k) => k,
                ref v => panic!("bad key {v:?}"),
            };
            let a = match row[1] {
                Value::Int(a) => Some(a),
                Value::Null => None,
                ref v => panic!("bad a {v:?}"),
            };
            let b = match &row[2] {
                Value::Text(t) => Some(String::from_utf8(t.clone()).unwrap()),
                Value::Null => None,
                v => panic!("bad b {v:?}"),
            };
            (k, (a, b))
        })
        .collect()
}

fn is_io(e: &Error) -> bool {
    matches!(e, Error::Io(_))
}

struct Stats {
    crashes: u64,
    pending_won: u64,
    pending_lost: u64,
    commits: u64,
}

/// One seeded scenario: several crash/recover cycles.
fn scenario(seed: u64, st: &mut Stats) {
    let mut rng = SimRng::new(seed);
    let opts = Options {
        checkpoint_bytes: if rng.below(2) == 0 { u64::MAX } else { 2048 + rng.below(16384) },
        ..Options::default()
    };
    let mut vfs = SimVfs::new();
    let mut model: Model = BTreeMap::new();
    let mut created = false;

    for cycle in 0..4 {
        let db = Database::open_with(Arc::new(vfs.clone()) as Arc<dyn Vfs>, opts.clone())
            .unwrap_or_else(|e| panic!("seed {seed} cycle {cycle}: recovery failed: {e}"));
        let got = if created { read_all(&db) } else { Model::new() };
        assert_eq!(got, model, "seed {seed} cycle {cycle}: recovered state differs from model");

        let mut c = db.connect();
        if !created {
            // Table creation is itself a commit that can be lost; do it
            // before arming the failure so later cycles can rely on it.
            c.execute("CREATE TABLE t (id INTEGER PRIMARY KEY, a INTEGER, b TEXT)").unwrap();
            created = true;
        }
        // Either cut power after a random number of I/O operations, or
        // take a crash image of the running system after N steps.
        let power_cut = rng.below(3) != 0;
        if power_cut {
            vfs.fail_after(1 + rng.below(60));
        }
        let steps = 1 + rng.below(40);
        let mut pending: Option<Model> = None;
        'work: for _ in 0..steps {
            match rng.below(12) {
                0 => {
                    // Explicit checkpoint. Failure loses nothing.
                    if let Err(e) = db.checkpoint() {
                        assert!(is_io(&e), "seed {seed}: checkpoint error {e}");
                        break 'work;
                    }
                },
                1..=3 => {
                    // Multi-statement transaction.
                    let mut tm = model.clone();
                    match c.execute("BEGIN") {
                        Ok(_) => {},
                        Err(e) if is_io(&e) => break 'work, // poisoned by a failed background write
                        Err(e) => panic!("seed {seed}: BEGIN -> {e}"),
                    }
                    for _ in 0..1 + rng.below(4) {
                        let op = gen_op(&mut rng);
                        let (sql, params) = op.sql();
                        let ok = op.apply(&mut tm);
                        match c.execute_with(&sql, &params) {
                            Ok(Output::Affected(_)) => assert!(ok, "seed {seed}: {op:?} should fail"),
                            Err(Error::Constraint(_)) => assert!(!ok, "seed {seed}: {op:?} failed"),
                            other => panic!("seed {seed}: {op:?} -> {other:?}"),
                        }
                    }
                    match c.execute("COMMIT") {
                        Ok(_) => {
                            model = tm;
                            st.commits += 1;
                        },
                        Err(e) if is_io(&e) => {
                            pending = Some(tm);
                            break 'work;
                        },
                        Err(e) => panic!("seed {seed}: commit -> {e}"),
                    }
                },
                _ => {
                    let op = gen_op(&mut rng);
                    let (sql, params) = op.sql();
                    let mut tm = model.clone();
                    let ok = op.apply(&mut tm);
                    match c.execute_with(&sql, &params) {
                        Ok(_) => {
                            assert!(ok, "seed {seed}: {op:?} should fail");
                            model = tm;
                            st.commits += 1;
                        },
                        Err(Error::Constraint(_)) => assert!(!ok, "seed {seed}: {op:?} failed"),
                        Err(e) if is_io(&e) => {
                            // The statement executed fully before its commit failed.
                            pending = Some(tm);
                            break 'work;
                        },
                        Err(e) => panic!("seed {seed}: {op:?} -> {e}"),
                    }
                },
            }
        }
        // Crash.
        let image = vfs.crash_image(rng.next());
        drop(c);
        drop(db);
        st.crashes += 1;
        vfs = image;

        // Determine which outcome recovery chose; both are legal.
        let probe = Database::open_with(Arc::new(vfs.clone()) as Arc<dyn Vfs>, opts.clone())
            .unwrap_or_else(|e| panic!("seed {seed} cycle {cycle}: recovery failed: {e}"));
        let got = read_all(&probe);
        drop(probe);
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
    }
}

#[test]
fn crash_recovery_matches_model() {
    let n: u64 = std::env::var("CLANK_CRASH_SEEDS").ok().and_then(|s| s.parse().ok()).unwrap_or(300);
    let mut st = Stats { crashes: 0, pending_won: 0, pending_lost: 0, commits: 0 };
    for seed in 0..n {
        scenario(seed, &mut st);
    }
    eprintln!(
        "crash test: {n} seeds, {} crashes, {} acked commits, in-flight commit survived {} / lost {}",
        st.crashes, st.commits, st.pending_won, st.pending_lost
    );
    assert!(st.crashes > 0);
}
