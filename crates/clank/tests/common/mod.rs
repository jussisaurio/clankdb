//! The model shared by the crash test and the simulator: one table
//! `t (id INTEGER PRIMARY KEY, a INTEGER, b TEXT)` as a map, and a
//! generator of statements on it.
use clank::vfs::SimRng;
use clank::{Database, Error, QueryResult, Value};
use std::collections::BTreeMap;

pub type Row = (Option<i64>, Option<String>);
pub type Model = BTreeMap<i64, Row>;

#[derive(Clone, Debug)]
pub enum Op {
    Insert(i64, Option<i64>, Option<String>),
    Update { lo: i64, hi: i64, d: i64 },
    Delete { lo: i64, hi: i64 },
}

impl Op {
    pub fn sql(&self) -> (String, Vec<Value>) {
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
    pub fn apply(&self, m: &mut Model) -> bool {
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

pub fn gen_op(rng: &mut SimRng) -> Op {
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

/// The table as a model, read through a fresh connection.
pub fn read_all(db: &Database) -> Model {
    let r = db.connect().query(SELECT_ALL, &[]).expect("read after recovery");
    rows_of(r)
}

pub const SELECT_ALL: &str = "SELECT id, a, b FROM t ORDER BY id";

/// The rows of `SELECT_ALL` as a model.
pub fn rows_of(r: QueryResult) -> Model {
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

/// An I/O error from the simulated file system. An "internal" message is
/// a bug, never an I/O error.
pub fn is_io(e: &Error) -> bool {
    if let Error::Io(m) = e {
        assert!(!m.contains("internal"), "{m}");
    }
    matches!(e, Error::Io(_))
}
