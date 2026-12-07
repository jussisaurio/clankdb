//! The tables that recovery rebuilds (Theorem 1, to the tables).
//!
//! `restart::theorem_durable` says which records a recovery after a crash
//! hands out for replay (`got`). This module says which tables those
//! records give, in the terms of `clank_wal::tables`: `tables_of` replays
//! records, epoch by epoch, from no tables.
//!
//! THEOREM 1, TO THE TABLES (`theorem_durable_tables`): under the
//! hypotheses of `theorem_durable`, when recovery `t2` recovers to epoch
//! `e`, everything `theorem_durable` says holds, and the tables of what
//! `t2` handed out are either the tables of what recovery `t1` handed out
//! with the records `hr` through `e` applied, or the tables of the image
//! of a checkpoint the engine requested with `hr` from the checkpoint's
//! epoch through `e` applied. If each such image gives the tables at its
//! epoch (`images_hold`), the first holds in both cases.
use vstd::prelude::*;
// Used only by proofs, which rustc builds erase: import them only when
// Verus keeps the ghost code.
#[cfg(verus_keep_ghost)]
use {
    crate::ckpt::*, crate::compose::*, crate::engine::*, crate::model::*, crate::recovery::*, crate::restart::*,
    crate::writer::*, clank_wal::*,
};

verus! {

/// The records of the image of the checkpoint request `f`.
pub open spec fn image_recs(f: Fact) -> Seq<RecordV> {
    scan(f->Request_0, disk_blocks(f->Request_3), 0, Seq::empty()).0
}

/// Each checkpoint request in `ct` at an epoch `b` from `e0` through the
/// end of `hr` has an image whose records give the tables at `b`: the
/// tables `db` with the records of `hr` through `b` applied.
pub open spec fn images_hold(ct: Seq<Fact>, db: Option<DbV>, hr: Seq<RecordV>, e0: u64) -> bool {
    forall|i: int|
        0 <= i < ct.len() && (#[trigger] ct[i]) is Request && e0 <= ct[i]->Request_1 <= e0 + hr.len() ==> tables_of(
            image_recs(ct[i]),
        ) == replay(db, hr.take(ct[i]->Request_1 - e0))
}

/// THE DURABILITY THEOREM, TO THE TABLES (Theorem 1). Under the
/// hypotheses of `theorem_durable`, it says what that theorem says, and
/// that the tables of the records `t2` handed out for replay are those of
/// the records `t1` handed out, then of `hr` through `e`; or those of the
/// image of a checkpoint `en` requested, then of `hr` from its epoch
/// through `e`. If every requested image gives the tables at its epoch
/// (`images_hold`), the first holds.
pub proof fn theorem_durable_tables(
    a: DiskM,
    t1: Seq<Fact>,
    en: Engine,
    it: Seq<(bool, Fact)>,
    rw: ResV,
    rc: ResV,
    c: DiskM,
    t2: Seq<Fact>,
)
    requires
        every(t1, rq(a)),
        every(t1, tq(a)),
        t1.len() > 0,
        t1.last() == Fact::Recovered(en.checkpointer().sb0(), en.writer().g0(), en.writer().e0()),
        en.writer().d0() == disk_of(a, t1),
        en.checkpointer().d0() == disk_of(a, t1),
        en.inv(),
        side(it, true).is_prefix_of(with_owed(en.writer().trace(), en.writer().owed(), rw)),
        side(it, false).is_prefix_of(with_owed(en.checkpointer().trace(), en.checkpointer().owed(), rc)),
        crash_disk(disk_of(disk_of(a, t1), crate::compose::real(it)), c),
        every(t2, rq(c)),
        every(t2, tq(c)),
    ensures
        forall|why: RFail| #[trigger] why_ok(c, t2, why) ==> env_fail(why),
        t2.len() > 0 ==> (t2.last() matches Fact::Recovered(p, _, e) ==> {
            let e0 = en.writer().e0();
            let ct = en.checkpointer().trace();
            let hr = en.recs();
            let db1 = tables_of(got(t1));
            &&& e0 <= e <= e0 + hr.len()
            &&& forall|k: int| 0 <= k < side(it, true).len() ==> ack_le(#[trigger] side(it, true)[k], e as int)
            &&& {
                ||| {
                    &&& p == en.checkpointer().sb0()
                    &&& got(t2) == got(t1) + hr.take(e - e0)
                    &&& tables_of(got(t2)) == replay(db1, hr.take(e - e0))
                }
                ||| exists|i: int|
                    {
                        &&& #[trigger] from_req(ct, i, p)
                        &&& e0 <= p.ckpt_epoch <= e
                        &&& got(t2) == image_recs(ct[i]) + hr.subrange(p.ckpt_epoch - e0, e - e0)
                        &&& tables_of(got(t2)) == replay(
                            tables_of(image_recs(ct[i])),
                            hr.subrange(p.ckpt_epoch - e0, e - e0),
                        )
                    }
            }
            &&& images_hold(ct, db1, hr, e0) ==> tables_of(got(t2)) == replay(db1, hr.take(e - e0))
        }),
{
    theorem_durable(a, t1, en, it, rw, rc, c, t2);
    if t2.len() > 0 {
        if let Fact::Recovered(p, _g, e) = t2.last() {
            let e0 = en.writer().e0();
            let ct = en.checkpointer().trace();
            let hr = en.recs();
            let db1 = tables_of(got(t1));
            let n = e - e0;
            if p == en.checkpointer().sb0() && got(t2) == got(t1) + hr.take(n) {
                lemma_replay_cat(Some(Map::empty()), got(t1), hr.take(n));
            } else {
                let i = choose|i: int|
                    #[trigger] from_req(ct, i, p) && e0 <= p.ckpt_epoch <= e && got(t2) == scan(
                        p.ckpt_id,
                        disk_blocks(ct[i]->Request_3),
                        0,
                        Seq::empty(),
                    ).0 + hr.subrange(p.ckpt_epoch - e0, n);
                let b = p.ckpt_epoch - e0;
                assert(got(t2) == image_recs(ct[i]) + hr.subrange(b, n));
                lemma_replay_cat(Some(Map::empty()), image_recs(ct[i]), hr.subrange(b, n));
                if images_hold(ct, db1, hr, e0) {
                    assert(tables_of(image_recs(ct[i])) == replay(db1, hr.take(b)));
                    lemma_replay_cat(db1, hr.take(b), hr.subrange(b, n));
                    assert(hr.take(b) + hr.subrange(b, n) =~= hr.take(n));
                }
            }
        }
    }
}

} // verus!
