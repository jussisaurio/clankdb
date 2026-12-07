//! The tables a log gives: what the logged operations mean.
//!
//! The state is a map from table id to the table's column types, its key
//! definition, its rows and its indexes (`DbV`). An index is its id and its
//! key columns (`index_def`): its content is a function of the rows
//! (`clank_spec::index_map`), so the log does not hold it. One logged
//! operation changes the state (`apply_op`): `CreateTable` adds an empty
//! table under an id that is not in use, or, for an index definition (`on`
//! not 0), adds an index to the table `on`; `DropTable` removes a table
//! with its indexes; and `Put` and `Del` apply a batch of one write
//! (`apply_ops`) on the bytes of its key (`key_bytes`) to a table that
//! exists. An upsert applies only if its row fits the table's columns and,
//! if the table has a primary key, the row's key (`row_key`) is the
//! write's key. An operation that does not apply makes the state `None`,
//! and it stays `None`. `apply_log` applies operations in order, and
//! `replay` applies records, epoch by epoch.
// Used only by specs, which rustc builds erase.
#[cfg(verus_keep_ghost)]
use crate::codec::*;
use clank_spec::*;
use vstd::prelude::*;

verus! {

/// One table: its column types, its key definition (`None`: keyed by a
/// hidden rowid), its rows, and its indexes (id and key columns).
pub type TableV = (Seq<ColType>, Option<KeyDefV>, Seq<Entry>, Seq<(u32, KeyDefV)>);

/// The tables, by id.
pub type DbV = Map<u32, TableV>;

/// The column types of a table definition.
pub open spec fn def_schema(d: TableDefV) -> Seq<ColType> {
    d.2.map_values(|c: ColDefV| c.1)
}

/// The table `t` has an index with the id `id`.
pub open spec fn has_index(t: TableV, id: u32) -> bool {
    exists|j: int| 0 <= j < t.3.len() && (#[trigger] t.3[j]).0 == id
}

/// The write `op` may apply to table `t`: an upsert row fits the columns
/// and, if the table has a key definition, its key is the write's key.
pub open spec fn write_ok(t: TableV, op: OpV) -> bool {
    match op.1 {
        Some(r) => row_fits(r, t.0) && match t.1 {
            Some(d) => row_key(d, r) == Some(op.0),
            None => true,
        },
        None => true,
    }
}

/// The tables after the write `op` to table `id`.
pub open spec fn apply_write(db: DbV, id: u32, op: OpV) -> Option<DbV> {
    if db.contains_key(id) && write_ok(db[id], op) {
        Some(db.insert(id, (db[id].0, db[id].1, apply_ops(db[id].2, seq![op]), db[id].3)))
    } else {
        None
    }
}

/// A logged write applies on the bytes of its key.
pub proof fn lemma_apply_write_op(db: DbV, t: u32, w: WriteV)
    ensures
        apply_op(db, write_op(t, w)) == apply_write(db, t, write_bytes(w)),
{
}

/// The tables after the logged operation `op`, or `None` if it does not
/// apply.
pub open spec fn apply_op(db: DbV, op: LogOpV) -> Option<DbV> {
    match op {
        LogOpV::CreateTable(d) => if db.contains_key(d.0) {
            None
        } else if d.4 == 0 {
            Some(db.insert(d.0, (def_schema(d), table_key(d), Seq::empty(), Seq::empty())))
        } else if db.contains_key(d.4) && !has_index(db[d.4], d.0) {
            let t = db[d.4];
            Some(db.insert(d.4, (t.0, t.1, t.2, t.3.push((d.0, index_def(d))))))
        } else {
            None
        },
        LogOpV::DropTable(id) => if db.contains_key(id) {
            Some(db.remove(id))
        } else {
            None
        },
        LogOpV::Put(id, k, r) => apply_write(db, id, (key_bytes(k), Some(r))),
        LogOpV::Del(id, k) => apply_write(db, id, (key_bytes(k), None)),
    }
}

/// The tables after the operations `ops`, in order.
pub open spec fn apply_log(db: Option<DbV>, ops: Seq<LogOpV>) -> Option<DbV>
    decreases ops.len(),
{
    if ops.len() == 0 {
        db
    } else {
        match apply_log(db, ops.drop_last()) {
            Some(d) => apply_op(d, ops.last()),
            None => None,
        }
    }
}

/// The tables after the records `recs`, epoch by epoch.
pub open spec fn replay(db: Option<DbV>, recs: Seq<RecordV>) -> Option<DbV>
    decreases recs.len(),
{
    if recs.len() == 0 {
        db
    } else {
        apply_log(replay(db, recs.drop_last()), recs.last().1)
    }
}

/// The tables that the records `recs` give, from no tables.
pub open spec fn tables_of(recs: Seq<RecordV>) -> Option<DbV> {
    replay(Some(Map::empty()), recs)
}

/// Once an operation does not apply, the state stays `None`.
pub proof fn lemma_apply_log_none(ops: Seq<LogOpV>)
    ensures
        apply_log(None, ops) is None,
    decreases ops.len(),
{
    if ops.len() > 0 {
        lemma_apply_log_none(ops.drop_last());
    }
}

/// Operations apply in order: `a` then `b`.
pub proof fn lemma_apply_log_cat(db: Option<DbV>, a: Seq<LogOpV>, b: Seq<LogOpV>)
    ensures
        apply_log(db, a + b) == apply_log(apply_log(db, a), b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        lemma_apply_log_cat(db, a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
    }
}

/// Records apply in order: `a` then `b`.
pub proof fn lemma_replay_cat(db: Option<DbV>, a: Seq<RecordV>, b: Seq<RecordV>)
    ensures
        replay(db, a + b) == replay(replay(db, a), b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        lemma_replay_cat(db, a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
    }
}

} // verus!
