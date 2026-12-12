//! The key of every row of a table is the encoding of its primary-key
//! columns: the type invariant `Keyed::inv`. Write batches apply in two places, replay
//! (`state::apply_parts`) and statements (`Txn::apply_batches`), both
//! through the verified `Keyed::apply_checked`. A batch with an upsert row
//! whose key column does not hold the op's key must be refused there with
//! an error, and leave the table as it was.
use clank::pages::PageCache;
use clank::state::{apply_parts, DbState};
use clank::txn::Txn;
use clank::vfs::{SimVfs, Vfs};
use clank::{ColType, Error, MemLimits, TableDef, Value};
use clank_spec::{ColDef, Key, KeyOp};
use clank_wal::{LogOp, RecordPart};
use std::sync::Arc;

const T: u32 = 1;

/// `t (name TEXT, id INTEGER PRIMARY KEY)`: the key is column 1; with `pk`
/// empty, the same columns and no key.
fn def(pk: Vec<u32>) -> TableDef {
    TableDef {
        id: T,
        name: b"t".to_vec(),
        cols: vec![
            ColDef { name: b"name".to_vec(), ty: ColType::Text, not_null: false },
            ColDef { name: b"id".to_vec(), ty: ColType::Int, not_null: false },
        ],
        pk,
        on: 0,
        unique: false,
    }
}

fn state(pk: Vec<u32>) -> DbState {
    let vfs = Arc::new(SimVfs::new()) as Arc<dyn Vfs>;
    let mut s = DbState::new(Arc::new(PageCache::open(&vfs, 16, false).unwrap()));
    apply_parts(&mut s, &[RecordPart::Op(LogOp::CreateTable(def(pk)))]).unwrap();
    s
}

fn row(id: Value) -> Vec<Value> {
    vec![Value::Text(b"x".to_vec()), id]
}

fn put(key: i64, id: Value) -> KeyOp {
    KeyOp { key: Key::int(key), row: Some(row(id)) }
}

/// Key 5 with a key column of 6, and with a NULL key column (which fits
/// the column type, so only the key check refuses it).
fn bad_ids() -> [Value; 2] {
    [Value::Int(6), Value::Null]
}

#[test]
fn replay_refuses_a_row_that_disagrees_with_its_key() {
    for bad in bad_ids() {
        let mut s = state(vec![1]);
        let ops = vec![put(4, Value::Int(4)), put(5, bad.clone())];
        let r = apply_parts(&mut s, &[RecordPart::Writes { table: T, ops }]);
        assert!(matches!(r, Err(Error::Corrupt(_))), "{r:?}");
        let r = apply_parts(&mut s, &[RecordPart::Op(LogOp::Put { table: T, key: Key::int(5), row: row(bad) })]);
        assert!(matches!(r, Err(Error::Corrupt(_))), "{r:?}");
        let t = s.tree(T).unwrap();
        assert_eq!(t.get(&Key::int(4)).unwrap(), None);
        assert_eq!(t.get(&Key::int(5)).unwrap(), None);
    }
}

#[test]
fn a_statement_cannot_write_a_row_that_disagrees_with_its_key() {
    for bad in bad_ids() {
        let mut txn = Txn::begin(Arc::new(state(vec![1])), None, MemLimits::default());
        let r = txn.apply_batches(vec![(T, vec![put(4, Value::Int(4)), put(5, bad)])]);
        assert!(matches!(r, Err(Error::Constraint(_))), "{r:?}");
        assert!(txn.is_read_only());
        assert_eq!(txn.get(T, &Key::int(4)).unwrap(), None);
        assert_eq!(txn.get(T, &Key::int(5)).unwrap(), None);
    }
}

#[test]
fn rows_that_hold_their_keys_apply() {
    let mut s = state(vec![1]);
    let ops = vec![put(4, Value::Int(4)), put(5, Value::Int(5))];
    apply_parts(&mut s, &[RecordPart::Writes { table: T, ops }]).unwrap();
    assert_eq!(s.tree(T).unwrap().get(&Key::int(5)).unwrap(), Some(row(Value::Int(5))));
    let mut txn = Txn::begin(Arc::new(s), None, MemLimits::default());
    txn.apply_batches(vec![(T, vec![KeyOp { key: Key::int(4), row: None }, put(6, Value::Int(6))])]).unwrap();
    assert_eq!(txn.get(T, &Key::int(4)).unwrap(), None);
    assert_eq!(txn.get(T, &Key::int(5)).unwrap(), Some(row(Value::Int(5))));
    assert_eq!(txn.get(T, &Key::int(6)).unwrap(), Some(row(Value::Int(6))));
}

#[test]
fn a_table_without_a_key_takes_any_row() {
    let mut s = state(vec![]);
    let ops = vec![put(5, Value::Int(6))];
    apply_parts(&mut s, &[RecordPart::Writes { table: T, ops }]).unwrap();
    let mut txn = Txn::begin(Arc::new(s), None, MemLimits::default());
    txn.apply_batches(vec![(T, vec![put(7, Value::Null)])]).unwrap();
    assert_eq!(txn.get(T, &Key::int(5)).unwrap(), Some(row(Value::Int(6))));
    assert_eq!(txn.get(T, &Key::int(7)).unwrap(), Some(row(Value::Null)));
}

#[test]
fn duplicate_table_batches_cannot_diverge_from_the_commit_job() {
    for second in [vec![put(6, Value::Int(6))], vec![], vec![KeyOp { key: Key::int(4), row: None }]] {
        let mut txn = Txn::begin(Arc::new(state(vec![1])), None, MemLimits::default());
        txn.apply_batches(vec![(T, vec![put(2, Value::Int(2))])]).unwrap();
        let err = txn.apply_batches(vec![(T, vec![put(4, Value::Int(4))]), (T, second)]).unwrap_err();
        assert!(matches!(err, Error::Constraint(_)));
        assert_eq!(txn.get(T, &Key::int(2)).unwrap(), Some(row(Value::Int(2))));
        assert_eq!(txn.get(T, &Key::int(4)).unwrap(), None);
        assert_eq!(txn.get(T, &Key::int(6)).unwrap(), None);
        #[expect(clippy::disallowed_methods, reason = "test inspects the commit job before submission")]
        let (reply, _) = std::sync::mpsc::sync_channel(1);
        let job = txn.into_job(reply).unwrap();
        assert_eq!(job.ops.len(), 1);
        assert_eq!(job.ops[0].1.len(), 1);
        assert_eq!(job.ops[0].1[0].key, Key::int(2));
    }
}

#[test]
fn public_txn_reads_keep_sparse_probe_order() {
    let mut txn = Txn::begin(Arc::new(state(vec![1])), None, MemLimits::default());
    // Each consecutive pair is disjoint. Repeated, out-of-order probes
    // must stay observable across vector growth on the public API.
    let probes = [17, -40, i64::MAX, 0, i64::MIN];
    for key in probes.into_iter().cycle().take(512) {
        assert_eq!(txn.get(T, &Key::int(key)).unwrap(), None);
    }
    assert_eq!(txn.reads().len(), 512);
    for (range, key) in txn.reads().iter().zip(probes.into_iter().cycle()) {
        let expected = Key::int(key);
        assert_eq!(range.table, T);
        assert_eq!(range.lo, expected);
        assert_eq!(range.hi, expected.point_hi());
    }
}
