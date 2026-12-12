//! Rebuild base rows without maintaining secondary trees for every WAL
//! batch. A second, empty copy of the schema executes all DDL in order.
//! Its index definitions are materialized over the final rows just once.
use super::*;

verus! {

pub struct ReplayTables<S: Storage> {
    rows: Tables<S>,
    schema: Tables<S>,
}

impl<S: Storage> View for ReplayTables<S> {
    type V = DbV;
    closed spec fn view(&self) -> DbV {
        assembled(self.rows@, self.schema@)
    }
}

spec fn data(x: LogOpV) -> bool {
    x is Put || x is Del
}

// Writes depend only on the base table. They preserve the domain and
// leave every index definition in the shadow schema unchanged.
proof fn project_write(r: DbV, s: DbV, op: LogOpV)
    requires data(op),
    ensures
        apply_op(r, op) is None ==> apply_op(assembled(r, s), op) is None,
        apply_op(r, op) matches Some(n) ==> n.dom() == r.dom()
            && apply_op(assembled(r, s), op) == Some(assembled(n, s)),
{
    if let Some(n) = apply_op(r, op) {
        assert(n.dom() =~= r.dom());
        assert(apply_op(assembled(r, s), op)->Some_0 =~= assembled(n, s));
    }
}

proof fn project_run(r: DbV, s: DbV, ops: Seq<LogOpV>)
    requires forall|i: int| 0 <= i < ops.len() ==> data(#[trigger] ops[i]),
    ensures
        apply_log(Some(r), ops) is None ==> apply_log(Some(assembled(r, s)), ops) is None,
        apply_log(Some(r), ops) matches Some(n) ==> n.dom() == r.dom()
            && apply_log(Some(assembled(r, s)), ops) == Some(assembled(n, s)),
    decreases ops.len(),
{
    if ops.len() > 0 {
        assert forall|i: int| 0 <= i < ops.drop_last().len() implies data(#[trigger] ops.drop_last()[i]) by {
            assert(ops.drop_last()[i] == ops[i]);
        }
        project_run(r, s, ops.drop_last());
        if let Some(a) = apply_log(Some(r), ops.drop_last()) {
            project_write(a, s, ops.last());
        }
    }
}

spec fn index_create(op: LogOpV) -> bool {
    op matches LogOpV::CreateTable(d) && d.4 != 0
}

proof fn project_ddl(r: DbV, s: DbV, op: LogOpV)
    requires !data(op), r.dom() == s.dom(),
    ensures
        apply_op(s, op) is None ==> apply_op(assembled(r, s), op) is None,
        apply_op(s, op) matches Some(t) ==> {
            let b = if index_create(op) { Some(r) } else { apply_op(r, op) };
            &&& b is Some
            &&& b->Some_0.dom() == t.dom()
            &&& apply_op(assembled(r, s), op) == Some(assembled(b->Some_0, t))
        },
{
    if let LogOpV::CreateTable(d) = op {
        if d.4 != 0 && s.contains_key(d.4) {
            assert(has_index(assembled(r, s)[d.4], d.0) == has_index(s[d.4], d.0));
        }
    }
    if let Some(t) = apply_op(s, op) {
        let b = if index_create(op) { Some(r) } else { apply_op(r, op) };
        assert(b->Some_0.dom() =~= t.dom());
        assert(apply_op(assembled(r, s), op)->Some_0 =~= assembled(b->Some_0, t));
    }
}

fn one<S: Storage, A: Allocator>(table: Tables<S>, ctx: &S::Ctx, p: &RecordPart, alloc: A)
    -> (r: Result<Tables<S>, ReplayError>)
    ensures
        r matches Ok(n) ==> apply_log(Some(table@), part_ops(*p)) == Some(n@),
        r matches Err(ReplayError::Invalid) ==> apply_log(Some(table@), part_ops(*p)) is None,
{
    proof { use_type_invariant(&table); }
    let mut map = table.map;
    apply_part(&mut map, ctx, p, alloc)?;
    Ok(Tables { map })
}

impl<S: Storage> ReplayTables<S> {
    #[verifier::type_invariant]
    spec fn wf(&self) -> bool {
        self.rows@.dom() == self.schema@.dom()
    }

    pub fn empty() -> (t: Self)
        ensures t@ == Map::<u32, TableV>::empty(),
    {
        let t = Self { rows: Tables::empty(), schema: Tables::empty() };
        assert(t@ =~= Map::<u32, TableV>::empty());
        t
    }

    fn step<A: Allocator + Copy>(self, ctx: &S::Ctx, p: &RecordPart, alloc: A)
        -> (r: Result<Self, ReplayError>)
        ensures
            r matches Ok(n) ==> apply_log(Some(self@), part_ops(*p)) == Some(n@),
            r matches Err(ReplayError::Invalid) ==> apply_log(Some(self@), part_ops(*p)) is None,
    {
        proof { use_type_invariant(&self); }
        let rows = self.rows;
        let schema = self.schema;
        let index = match p {
            RecordPart::Op(LogOp::CreateTable(d)) => Some(d.on != 0),
            RecordPart::Op(LogOp::DropTable { .. }) => Some(false),
            _ => None,
        };
        if let Some(ix) = index {
            proof {
                let op = part_ops(*p)[0];
                assert(part_ops(*p) =~= seq![op]);
                lemma_one(rows@, op);
                lemma_one(schema@, op);
                lemma_one(self@, op);
                project_ddl(rows@, schema@, op);
            }
            let schema = one(schema, ctx, p, alloc)?;
            let rows = if ix { rows } else { one(rows, ctx, p, alloc)? };
            Ok(Self { rows, schema })
        } else {
            proof {
                assert forall|i: int| 0 <= i < part_ops(*p).len() implies data(#[trigger] part_ops(*p)[i]) by {
                    if let RecordPart::Writes { table, ops } = p {
                        assert(part_ops(*p)[i] == write_op(*table, kop_view(ops@[i])));
                    } else { assert(i == 0); }
                }
                project_run(rows@, schema@, part_ops(*p));
            }
            Ok(Self { rows: one(rows, ctx, p, alloc)?, schema })
        }
    }

    #[verifier::loop_isolation(false)]
    pub fn replay<A: Allocator + Copy>(self, ctx: &S::Ctx, ops: Vec<LogOp>, alloc: A)
        -> (r: Result<(Self, Vec<RecordPart>), ReplayError>)
        ensures
            r matches Ok((n, ps)) ==> apply_log(Some(self@), ops.deep_view()) == Some(n@)
                && parts_ops(ps@) == ops.deep_view() && parts_view(ps@) == into_parts_spec(ops.deep_view()),
            r matches Err(ReplayError::Invalid) ==> apply_log(Some(self@), ops.deep_view()) is None,
    {
        let parts = into_parts(ops);
        let mut current = self;
        let ghost db0 = current@;
        let n = parts.len();
        let mut i: usize = 0;
        assert(parts@.take(0) =~= Seq::<RecordPart>::empty());
        while i < n
            invariant
                n == parts@.len(),
                i <= n,
                apply_log(Some(db0), parts_ops(parts@.take(i as int))) == Some(current@),
            decreases n - i,
        {
            let r = current.step(ctx, &parts[i], alloc);
            proof {
                let a = parts_ops(parts@.take(i as int));
                let b = part_ops(parts@[i as int]);
                assert(parts@.take(i + 1).drop_last() =~= parts@.take(i as int));
                assert(parts@.take(i + 1).last() == parts@[i as int]);
                assert(parts_ops(parts@.take(i + 1)) == a + b);
                lemma_apply_log_cat(Some(db0), a, b);
            }
            current = match r {
                Ok(n) => n,
                Err(e) => {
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
                },
            };
            i += 1;
        }
        assert(parts@.take(n as int) =~= parts@);
        Ok((current, parts))
    }

    pub fn finish<A: Allocator + Copy>(self, ctx: &S::Ctx, alloc: A)
        -> (r: Result<Tables<S>, StorageError>)
        ensures r matches Ok(t) ==> t@ == self@,
    {
        self.rows.assemble(ctx, &self.schema, alloc)
    }
}

impl<S: Storage> Clone for ReplayTables<S> {
    fn clone(&self) -> (r: Self)
        ensures r@ == self@,
    {
        proof { use_type_invariant(self); }
        Self { rows: self.rows.clone(), schema: self.schema.clone() }
    }
}

}
