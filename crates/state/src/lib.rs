//! The tables of the database, built by verified replay or page loading.
//!
//! [`Tables`] maps each table id to a table version with its indexes
//! ([`Indexed`]). Its view is the table state of `clank_wal::tables`
//! (`DbV`): for each table, its column types, its key definition, its rows
//! and the id and key columns of each of its indexes. The type invariant
//! of `Indexed` is that each index holds exactly the index of the rows
//! (`index_holds`), so a reader of an index reads what the rows say. Two
//! functions change the tables, and their `ensures` say what they do in
//! terms of that spec:
//!
//! * [`Tables::apply_parts`] applies the parts of one epoch record. If it
//!   succeeds, the new state is `apply_log` of the old state and the
//!   operations of the parts (`parts_ops`). If `apply_log` is `None`, it
//!   fails; it fails with `Invalid` only then, and otherwise only with a
//!   storage error.
//! * [`Tables::replay`] applies one epoch record, whose operations it
//!   groups into parts with `into_parts`. If it succeeds, the new state is
//!   `replay` of the old state and the record, and it returns the parts.
//!
//! [`TableLoader`] binds an ordered leaf stream to a base definition
//! and inserts a fresh id. Index definitions then use ordinary replay.
//! The type invariant of `Tables` is that its map is well formed.
//!
//! A `Writes` part applies as batches: each maximal run of strictly
//! increasing keys is one batch, through `Indexed::apply`, which applies it
//! to the rows and its index changes to each index. `lemma_writes` shows
//! that a sorted batch has the effect of its writes one by one. A
//! `CreateTable` of an index definition builds the index from the rows of
//! its table (`Indexed::add_index`).
mod assemble;
pub mod constraints;
#[cfg(verus_keep_ghost)]
use assemble::assembled;
mod rebuild;
pub use rebuild::ReplayTables;
mod index;
mod restore;
pub use restore::TableLoader;

pub use index::*;

use clank_spec::*;
use clank_store::*;
use clank_wal::*;
use std::alloc::Allocator;
use std::collections::HashMap;
use std::sync::Arc;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::hash::{hash_map_inv, hash_map_wf};

verus! {

broadcast use {vstd::std_specs::hash::group_hash_axioms, vstd::laws_eq::group_laws_eq, group_bytes_lt};

/// Why replay stopped.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReplayError {
    /// An operation does not apply: `apply_log` is `None`.
    Invalid,
    /// The storage failed.
    Storage(StorageError),
}

/// The state of a map of table versions.
pub open spec fn map_view<S: Storage>(m: Map<u32, Indexed<S>>) -> DbV {
    m.map_values(|t: Indexed<S>| t.table())
}

/// The logged operations of the writes `s` to table `t`.
pub open spec fn writes(t: u32, s: Seq<WriteV>) -> Seq<LogOpV> {
    s.map_values(|o: WriteV| write_op(t, o))
}

/// Every write of `s` may apply to the table `tv`.
pub open spec fn writes_ok(tv: TableV, s: Seq<OpV>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> write_ok(tv, #[trigger] s[i])
}

/// The map is well formed.
spec fn map_ok<S: Storage>(m: &HashMap<u32, Indexed<S>>) -> bool {
    hash_map_wf(m)
}

/// The tables: a table version for each table id.
pub struct Tables<S: Storage> {
    map: HashMap<u32, Indexed<S>>,
}

impl<S: Storage> View for Tables<S> {
    type V = DbV;

    closed spec fn view(&self) -> DbV {
        map_view(self.map@)
    }
}

impl<S: Storage> Tables<S> {
    /// The map is well formed, so its operations do what its view says.
    #[verifier::type_invariant]
    spec fn wf(&self) -> bool {
        map_ok(&self.map)
    }

    /// No tables.
    pub fn empty() -> (r: Self)
        ensures
            r@ == Map::<u32, TableV>::empty(),
    {
        let r = Tables { map: HashMap::new() };
        assert(r@ =~= Map::<u32, TableV>::empty());
        r
    }

    /// The rows of table `id`.
    pub fn get(&self, id: u32) -> (r: Option<&Arc<Keyed<S>>>)
        ensures
            r is Some <==> self@.contains_key(id),
            r matches Some(t) ==> {
                &&& (**t).schema() == self@[id].0
                &&& (**t).key_view() == self@[id].1
                &&& (**t).entries() == self@[id].2
                &&& (**t).inv()
            },
    {
        match self.indexed(id) {
            None => None,
            Some(t) => Some(t.rows()),
        }
    }

    /// Table `id` with its indexes.
    pub fn indexed(&self, id: u32) -> (r: Option<&Indexed<S>>)
        ensures
            r is Some <==> self@.contains_key(id),
            r matches Some(t) ==> t.table() == self@[id] && t.ok(),
    {
        proof {
            use_type_invariant(self);
            lemma_inv(&self.map);
        }
        let r = self.map.get(&id);
        if let Some(t) = r {
            t.prove_ok();
        }
        r
    }

    /// Apply the parts of one epoch record, in order. `alloc` holds the
    /// scans that build new indexes.
    pub fn apply_parts<A: Allocator + Copy>(&mut self, ctx: &S::Ctx, parts: &[RecordPart], alloc: A) -> (r: Result<
        (),
        ReplayError,
    >)
        ensures
            r is Ok ==> apply_log(Some(old(self)@), parts_ops(parts@)) == Some(final(self)@),
            apply_log(Some(old(self)@), parts_ops(parts@)) is None ==> r is Err,
            r matches Err(ReplayError::Invalid) ==> apply_log(Some(old(self)@), parts_ops(parts@)) is None,
    {
        let mut me = Tables::empty();
        core::mem::swap(&mut me, self);
        proof {
            use_type_invariant(&me);
        }
        let mut map = me.map;
        let r = apply_parts_map(&mut map, ctx, parts, alloc);
        *self = Tables { map };
        r
    }

    /// Apply one epoch record: its operations, which the verified
    /// `into_parts` groups into parts. It returns the parts, so that the
    /// caller can read the record's table definitions without another pass
    /// over its operations. `alloc` is as for `apply_parts`.
    pub fn replay<A: Allocator + Copy>(&mut self, ctx: &S::Ctx, rec: EpochRecord, alloc: A) -> (r: Result<
        Vec<RecordPart>,
        ReplayError,
    >)
        ensures
            r is Ok ==> replay(Some(old(self)@), seq![rec@]) == Some(final(self)@),
            r matches Ok(ps) ==> parts_ops(ps@) == rec@.1,
            r matches Ok(ps) ==> parts_view(ps@) == into_parts_spec(rec@.1),
            replay(Some(old(self)@), seq![rec@]) is None ==> r is Err,
            r matches Err(ReplayError::Invalid) ==> replay(Some(old(self)@), seq![rec@]) is None,
    {
        proof {
            let s = seq![rec@];
            assert(s.drop_last() =~= Seq::<RecordV>::empty());
            assert(replay(Some(self@), s.drop_last()) == Some(self@));
            assert(replay(Some(self@), s) == apply_log(Some(self@), rec@.1));
        }
        let parts = into_parts(rec.ops);
        match self.apply_parts(ctx, parts.as_slice(), alloc) {
            Ok(()) => Ok(parts),
            Err(e) => Err(e),
        }
    }
}

impl<S: Storage> Clone for Tables<S> {
    /// Another map of the same table versions.
    fn clone(&self) -> (r: Self)
        ensures
            r@ == self@,
    {
        proof {
            use_type_invariant(self);
            lemma_u32_clone_eq();
        }
        let map = self.map.clone();
        proof {
            assert forall|k: u32| #[trigger] map@.contains_key(k) implies map@[k] == self.map@[k] by {
                lemma_indexed_clone_eq::<S>(self.map@[k], map@[k]);
            }
            assert(map_view(map@) =~= map_view(self.map@));
        }
        Tables { map }
    }
}

/// A `u32` clones to itself.
proof fn lemma_u32_clone_eq()
    ensures
        vstd::pervasive::obeys_clone_eq::<u32>(),
{
    assert forall|a: u32, b: u32| #[trigger] vstd::pervasive::cloned(a, b) implies a == b by {
        if vstd::pervasive::strictly_cloned(a, b) {
        }
    }
}

/// A table version clones to itself.
proof fn lemma_indexed_clone_eq<S: Storage>(a: Indexed<S>, b: Indexed<S>)
    requires
        vstd::pervasive::cloned(a, b),
    ensures
        a == b,
{
    if vstd::pervasive::strictly_cloned(a, b) {
    }
}

/// A well-formed map with `u32` keys holds no two equal keys.
proof fn lemma_inv<V>(m: &HashMap<u32, V>)
    requires
        hash_map_wf(m),
    ensures
        hash_map_inv(m),
{
    assert(vstd::laws_eq::obeys_concrete_eq::<u32>());
    reveal(vstd::laws_eq::obeys_concrete_eq);
}

/// One operation applies as `apply_op`.
proof fn lemma_one(db: DbV, x: LogOpV)
    ensures
        apply_log(Some(db), seq![x]) == apply_op(db, x),
{
    assert(seq![x].drop_last() =~= Seq::<LogOpV>::empty());
    assert(apply_log(Some(db), Seq::<LogOpV>::empty()) == Some(db));
    assert(seq![x].last() == x);
}

/// The operations of parts `a` then `b`.
proof fn lemma_parts_ops_cat(a: Seq<RecordPart>, b: Seq<RecordPart>)
    ensures
        parts_ops(a + b) == parts_ops(a) + parts_ops(b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(parts_ops(a) + parts_ops(b) =~= parts_ops(a));
    } else {
        lemma_parts_ops_cat(a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
        assert(parts_ops(a) + parts_ops(b.drop_last()) + part_ops(b.last()) =~= parts_ops(a) + (parts_ops(
            b.drop_last(),
        ) + part_ops(b.last())));
    }
}

/// Writes to a table that does not exist do not apply.
proof fn lemma_missing(db: DbV, t: u32, s: Seq<WriteV>)
    requires
        !db.contains_key(t),
        s.len() > 0,
    ensures
        apply_log(Some(db), writes(t, s)) is None,
{
    let w = writes(t, s);
    lemma_apply_log_cat(Some(db), w.take(1), w.skip(1));
    assert(w.take(1) + w.skip(1) =~= w);
    assert(w.take(1) =~= seq![write_op(t, s[0])]);
    lemma_one(db, write_op(t, s[0]));
    lemma_apply_write_op(db, t, s[0]);
    lemma_apply_log_none(w.skip(1));
}

/// `writes_ok` is what `Keyed::apply_checked` checks besides sortedness.
proof fn lemma_writes_ok(tv: TableV, s: Seq<OpV>)
    ensures
        writes_ok(tv, s) == (ops_fit(s, tv.0) && (tv.1 matches Some(d) ==> ops_pk_consistent(s, d))),
{
    if writes_ok(tv, s) {
        assert forall|i: int| 0 <= i < s.len() implies match (#[trigger] s[i]).1 {
            Some(r) => row_fits(r, tv.0),
            None => true,
        } by {
            assert(write_ok(tv, s[i]));
        }
        if let Some(d) = tv.1 {
            assert forall|i: int| 0 <= i < s.len() implies match (#[trigger] s[i]).1 {
                Some(r) => row_key(d, r) == Some(s[i].0),
                None => true,
            } by {
                assert(write_ok(tv, s[i]));
            }
        }
    }
    if ops_fit(s, tv.0) && (tv.1 matches Some(d) ==> ops_pk_consistent(s, d)) {
        assert forall|i: int| 0 <= i < s.len() implies write_ok(tv, #[trigger] s[i]) by {
            if let Some(d) = tv.1 {
                assert(ops_pk_consistent(s, d));
            }
        }
    }
}

/// Rows below the key of `o` stay in front of the write `o`.
proof fn lemma_apply_front(x: Seq<Entry>, y: Seq<Entry>, o: OpV)
    requires
        x.len() <= 1,
        x.len() == 1 ==> bytes_lt(x[0].0, o.0),
    ensures
        apply_ops(x + y, seq![o]) == x + apply_ops(y, seq![o]),
{
    if x.len() == 0 {
        assert(x + y =~= y);
        assert(x + apply_ops(y, seq![o]) =~= apply_ops(y, seq![o]));
    } else {
        let b = x + y;
        assert(b[0] == x[0]);
        assert(b.drop_first() =~= y);
        assert(x =~= seq![b[0]]);
    }
}

/// A write above every key of `s` applies after `s` as it does at the end
/// of the batch.
proof fn lemma_apply_push(base: Seq<Entry>, s: Seq<OpV>, o: OpV)
    requires
        forall|i: int| 0 <= i < s.len() ==> bytes_lt((#[trigger] s[i]).0, o.0),
    ensures
        apply_ops(apply_ops(base, s), seq![o]) == apply_ops(base, s.push(o)),
    decreases base.len() + s.len(),
{
    let so = s.push(o);
    if s.len() == 0 {
        assert(so =~= seq![o]);
    } else {
        let s2 = s.drop_first();
        assert(so[0] == s[0]);
        assert(so.drop_first() =~= s2.push(o));
        assert forall|i: int| 0 <= i < s2.len() implies bytes_lt((#[trigger] s2[i]).0, o.0) by {
            assert(s2[i] == s[i + 1]);
        }
        assert(bytes_lt(s[0].0, o.0));
        if base.len() == 0 {
            lemma_apply_push(base, s2, o);
            lemma_apply_front(op_entries(s[0]), apply_ops(base, s2), o);
        } else if bytes_lt(base[0].0, s[0].0) {
            lemma_apply_push(base.drop_first(), s, o);
            lemma_apply_front(seq![base[0]], apply_ops(base.drop_first(), s), o);
        } else if bytes_lt(s[0].0, base[0].0) {
            lemma_apply_push(base, s2, o);
            lemma_apply_front(op_entries(s[0]), apply_ops(base, s2), o);
        } else {
            lemma_apply_push(base.drop_first(), s2, o);
            lemma_apply_front(op_entries(s[0]), apply_ops(base.drop_first(), s2), o);
        }
    }
}

/// A sorted batch of writes to an existing table applies as `apply_ops`
/// if every write may apply, and otherwise does not apply.
proof fn lemma_writes(db: DbV, t: u32, s: Seq<WriteV>)
    requires
        db.contains_key(t),
        ops_sorted(writes_bytes(s)),
    ensures
        apply_log(Some(db), writes(t, s)) == (if writes_ok(db[t], writes_bytes(s)) {
            Some(db.insert(t, (db[t].0, db[t].1, apply_ops(db[t].2, writes_bytes(s)), db[t].3)))
        } else {
            None::<DbV>
        }),
    decreases s.len(),
{
    let tv = db[t];
    let b = writes_bytes(s);
    if s.len() == 0 {
        assert(writes(t, s) =~= Seq::<LogOpV>::empty());
        assert(b =~= Seq::<OpV>::empty());
        assert(db.insert(t, (tv.0, tv.1, apply_ops(tv.2, b), tv.3)) =~= db);
    } else {
        let s1 = s.drop_last();
        let b1 = writes_bytes(s1);
        let w = s.last();
        let o = write_bytes(w);
        assert(b.drop_last() =~= b1);
        assert(b.last() == o);
        assert forall|i: int, j: int| 0 <= i < j < b1.len() implies bytes_lt(
            (#[trigger] b1[i]).0,
            (#[trigger] b1[j]).0,
        ) by {
            assert(b1[i] == b[i] && b1[j] == b[j]);
        }
        lemma_writes(db, t, s1);
        assert(writes(t, s).drop_last() =~= writes(t, s1));
        assert(writes(t, s).last() == write_op(t, w));
        if writes_ok(tv, b) {
            assert forall|i: int| 0 <= i < b1.len() implies write_ok(tv, #[trigger] b1[i]) by {
                assert(b1[i] == b[i]);
            }
            assert(write_ok(tv, b[b.len() - 1]));
        }
        if writes_ok(tv, b1) {
            if write_ok(tv, o) {
                assert forall|i: int| 0 <= i < b.len() implies write_ok(tv, #[trigger] b[i]) by {
                    if i < b1.len() {
                        assert(b1[i] == b[i]);
                    }
                }
            }
            let db1 = db.insert(t, (tv.0, tv.1, apply_ops(tv.2, b1), tv.3));
            assert(o == (o.0, o.1));
            lemma_apply_write_op(db1, t, w);
            assert forall|i: int| 0 <= i < b1.len() implies bytes_lt((#[trigger] b1[i]).0, o.0) by {
                assert(b1[i] == b[i]);
            }
            lemma_apply_push(tv.2, b1, o);
            assert(b1.push(o) =~= b);
            assert(db1.insert(t, (tv.0, tv.1, apply_ops(apply_ops(tv.2, b1), seq![o]), tv.3)) =~= db.insert(
                t,
                (tv.0, tv.1, apply_ops(tv.2, b), tv.3),
            ));
        }
    }
}

/// Apply the parts `parts`, in order, to the map `m`.
#[verifier::loop_isolation(false)]
fn apply_parts_map<S: Storage, A: Allocator + Copy>(
    m: &mut HashMap<u32, Indexed<S>>,
    ctx: &S::Ctx,
    parts: &[RecordPart],
    alloc: A,
) -> (r: Result<(), ReplayError>)
    requires
        map_ok(old(m)),
    ensures
        map_ok(final(m)),
        r is Ok ==> apply_log(Some(map_view(old(m)@)), parts_ops(parts@)) == Some(map_view(final(m)@)),
        apply_log(Some(map_view(old(m)@)), parts_ops(parts@)) is None ==> r is Err,
        r matches Err(ReplayError::Invalid) ==> apply_log(Some(map_view(old(m)@)), parts_ops(parts@)) is None,
{
    let ghost db0 = map_view(m@);
    let n = parts.len();
    let mut i: usize = 0;
    assert(parts@.take(0) =~= Seq::<RecordPart>::empty());
    while i < n
        invariant
            map_ok(m),
            n == parts@.len(),
            i <= n,
            apply_log(Some(db0), parts_ops(parts@.take(i as int))) == Some(map_view(m@)),
        decreases n - i,
    {
        let r = apply_part(m, ctx, &parts[i], alloc);
        proof {
            let a = parts_ops(parts@.take(i as int));
            let b = part_ops(parts@[i as int]);
            assert(parts@.take(i + 1).drop_last() =~= parts@.take(i as int));
            assert(parts@.take(i + 1).last() == parts@[i as int]);
            assert(parts_ops(parts@.take(i + 1)) == a + b);
            lemma_apply_log_cat(Some(db0), a, b);
        }
        if let Err(e) = r {
            proof {
                if e is Invalid {
                    let rest = parts@.skip(i + 1);
                    lemma_parts_ops_cat(parts@.take(i + 1), rest);
                    assert(parts@.take(i + 1) + rest =~= parts@);
                    lemma_apply_log_cat(Some(db0), parts_ops(parts@.take(i + 1)), parts_ops(rest));
                    lemma_apply_log_none(parts_ops(rest));
                }
            }
            return Err(e);
        }
        i += 1;
    }
    assert(parts@.take(n as int) =~= parts@);
    Ok(())
}

/// Apply the part `p` to the map `m`.
fn apply_part<S: Storage, A: Allocator>(m: &mut HashMap<u32, Indexed<S>>, ctx: &S::Ctx, p: &RecordPart, alloc: A) -> (r: Result<
    (),
    ReplayError,
>)
    requires
        map_ok(old(m)),
    ensures
        map_ok(final(m)),
        r is Ok ==> apply_log(Some(map_view(old(m)@)), part_ops(*p)) == Some(map_view(final(m)@)),
        apply_log(Some(map_view(old(m)@)), part_ops(*p)) is None ==> r is Err,
        r matches Err(ReplayError::Invalid) ==> apply_log(Some(map_view(old(m)@)), part_ops(*p)) is None,
{
    match p {
        RecordPart::Writes { table, ops } => {
            assert(part_ops(*p) =~= writes(*table, kops_view(ops@)));
            apply_writes(m, *table, ops.as_slice())
        },
        RecordPart::Op(op) => {
            proof {
                lemma_one(map_view(m@), op@);
            }
            apply_op_exec(m, ctx, op, alloc)
        },
    }
}

/// The column types of a table definition.
fn schema_of(def: &TableDef) -> (r: Vec<ColType>)
    ensures
        r@ == def_schema(def@),
{
    let mut r: Vec<ColType> = Vec::with_capacity(def.cols.len());
    let mut i: usize = 0;
    while i < def.cols.len()
        invariant
            i <= def.cols@.len(),
            r@.len() == i,
            forall|j: int| 0 <= j < i ==> r@[j] == (#[trigger] def.cols@[j]).ty,
        decreases def.cols@.len() - i,
    {
        r.push(def.cols[i].ty);
        i += 1;
    }
    proof {
        assert forall|j: int| 0 <= j < r@.len() implies r@[j] == #[trigger] def_schema(def@)[j] by {
            assert(def@.2[j] == def.cols@[j]@);
        }
        assert(r@ =~= def_schema(def@));
    }
    r
}

/// Apply the logged operation `op` to the map `m`.
fn apply_op_exec<S: Storage, A: Allocator>(m: &mut HashMap<u32, Indexed<S>>, ctx: &S::Ctx, op: &LogOp, alloc: A) -> (r: Result<
    (),
    ReplayError,
>)
    requires
        map_ok(old(m)),
    ensures
        map_ok(final(m)),
        r is Ok ==> apply_op(map_view(old(m)@), op@) == Some(map_view(final(m)@)),
        apply_op(map_view(old(m)@), op@) is None ==> r is Err,
        r matches Err(ReplayError::Invalid) ==> apply_op(map_view(old(m)@), op@) is None,
{
    let ghost db = map_view(m@);
    proof {
        lemma_inv(m);
    }
    match op {
        LogOp::CreateTable(def) => {
            if m.contains_key(&def.id) {
                return Err(ReplayError::Invalid);
            }
            if def.on == 0 {
                let t = match Indexed::<S>::empty(ctx, schema_of(def), def.key_def()) {
                    Ok(t) => t,
                    Err(e) => return Err(ReplayError::Storage(e)),
                };
                m.insert(def.id, t);
                assert(map_view(m@) =~= db.insert(
                    def.id,
                    (def_schema(def@), table_key(def@), Seq::<Entry>::empty(), Seq::<(u32, KeyDefV)>::empty()),
                ));
                return Ok(());
            }
            let next = match m.get(&def.on) {
                None => return Err(ReplayError::Invalid),
                Some(base) => {
                    if base.has_index(def.id) {
                        return Err(ReplayError::Invalid);
                    }
                    match base.add_index(ctx, def.id, def.index_def(), alloc) {
                        Ok(n) => n,
                        Err(e) => return Err(ReplayError::Storage(e)),
                    }
                },
            };
            let ghost tv = db[def.on];
            m.insert(def.on, next);
            assert(map_view(m@) =~= db.insert(def.on, (tv.0, tv.1, tv.2, tv.3.push((def.id, index_def(def@))))));
            Ok(())
        },
        LogOp::DropTable { table } => {
            if m.remove(table).is_none() {
                return Err(ReplayError::Invalid);
            }
            assert(map_view(m@) =~= db.remove(*table));
            Ok(())
        },
        LogOp::Put { table, key, row } => {
            let mut run: Vec<KeyOp> = Vec::with_capacity(1);
            let w = KeyOp { key: key.clone_key(), row: Some(clone_row(row)) };
            run.push(w);
            assert(writes(*table, kops_view(run@)) =~= seq![op@]);
            proof {
                lemma_one(db, op@);
            }
            apply_run(m, *table, run.as_slice())
        },
        LogOp::Del { table, key } => {
            let mut run: Vec<KeyOp> = Vec::with_capacity(1);
            let w = KeyOp { key: key.clone_key(), row: None };
            run.push(w);
            assert(writes(*table, kops_view(run@)) =~= seq![op@]);
            proof {
                lemma_one(db, op@);
            }
            apply_run(m, *table, run.as_slice())
        },
    }
}

/// Apply the writes `ops` to table `t`: each maximal run of strictly
/// increasing keys is one batch.
#[verifier::loop_isolation(false)]
fn apply_writes<S: Storage>(m: &mut HashMap<u32, Indexed<S>>, t: u32, ops: &[KeyOp]) -> (r: Result<
    (),
    ReplayError,
>)
    requires
        map_ok(old(m)),
    ensures
        map_ok(final(m)),
        r is Ok ==> apply_log(Some(map_view(old(m)@)), writes(t, kops_view(ops@))) == Some(map_view(final(m)@)),
        apply_log(Some(map_view(old(m)@)), writes(t, kops_view(ops@))) is None ==> r is Err,
        r matches Err(ReplayError::Invalid) ==> apply_log(Some(map_view(old(m)@)), writes(t, kops_view(ops@))) is None,
{
    let ghost db0 = map_view(m@);
    let ghost w = writes(t, kops_view(ops@));
    let n = ops.len();
    let mut i: usize = 0;
    assert(w.take(0) =~= Seq::<LogOpV>::empty());
    while i < n
        invariant
            map_ok(m),
            n == ops@.len(),
            w == writes(t, kops_view(ops@)),
            i <= n,
            apply_log(Some(db0), w.take(i as int)) == Some(map_view(m@)),
        decreases n - i,
    {
        let mut j = i + 1;
        while j < n && key_less(&ops[j - 1].key, &ops[j].key)
            invariant
                i < j <= n,
                n == ops@.len(),
                forall|a: int, b: int| i <= a < b < j ==> bytes_lt((#[trigger] ops@[a]).key@, (#[trigger] ops@[b]).key@),
            decreases n - j,
        {
            assert forall|a: int, b: int| i <= a < b < j + 1 implies bytes_lt(
                (#[trigger] ops@[a]).key@,
                (#[trigger] ops@[b]).key@,
            ) by {
                if b == j && a < j - 1 {
                    assert(bytes_lt(ops@[a].key@, ops@[j - 1].key@));
                }
            }
            j += 1;
        }
        let run = vstd::slice::slice_subrange(ops, i, j);
        let ghost sv = ops_view(run@);
        proof {
            assert forall|a: int, b: int| 0 <= a < b < sv.len() implies bytes_lt(
                (#[trigger] sv[a]).0,
                (#[trigger] sv[b]).0,
            ) by {
                assert(sv[a] == ops@[i + a]@);
                assert(sv[b] == ops@[i + b]@);
            }
            assert(writes(t, kops_view(run@)) =~= w.subrange(i as int, j as int));
            assert(w.take(i as int) + w.subrange(i as int, j as int) =~= w.take(j as int));
            lemma_apply_log_cat(Some(db0), w.take(i as int), w.subrange(i as int, j as int));
        }
        if let Err(e) = apply_run(m, t, run) {
            proof {
                if e is Invalid {
                    assert(w.take(j as int) + w.skip(j as int) =~= w);
                    lemma_apply_log_cat(Some(db0), w.take(j as int), w.skip(j as int));
                    lemma_apply_log_none(w.skip(j as int));
                }
            }
            return Err(e);
        }
        i = j;
    }
    assert(w.take(n as int) =~= w);
    Ok(())
}

/// Apply the sorted, nonempty batch `run` to table `t`.
fn apply_run<S: Storage>(m: &mut HashMap<u32, Indexed<S>>, t: u32, run: &[KeyOp]) -> (r: Result<
    (),
    ReplayError,
>)
    requires
        map_ok(old(m)),
        ops_sorted(ops_view(run@)),
        run@.len() > 0,
    ensures
        map_ok(final(m)),
        r is Ok ==> apply_log(Some(map_view(old(m)@)), writes(t, kops_view(run@))) == Some(map_view(final(m)@)),
        apply_log(Some(map_view(old(m)@)), writes(t, kops_view(run@))) is None ==> r is Err,
        r matches Err(ReplayError::Invalid) ==> apply_log(Some(map_view(old(m)@)), writes(t, kops_view(run@))) is None,
{
    let ghost db = map_view(m@);
    let ghost k = kops_view(run@);
    let ghost s = ops_view(run@);
    proof {
        lemma_inv(m);
        lemma_kops_bytes(run@);
    }
    let next = match m.get(&t) {
        None => {
            proof {
                lemma_missing(db, t, k);
            }
            return Err(ReplayError::Invalid);
        },
        Some(tree) => {
            proof {
                lemma_writes(db, t, k);
                lemma_writes_ok(db[t], s);
            }
            match tree.apply(run) {
                None => return Err(ReplayError::Invalid),
                Some(Err(e)) => return Err(ReplayError::Storage(e)),
                Some(Ok((n, _))) => n,
            }
        },
    };
    m.insert(t, next);
    assert(map_view(m@) =~= db.insert(t, (db[t].0, db[t].1, apply_ops(db[t].2, s), db[t].3)));
    Ok(())
}

} // verus!
