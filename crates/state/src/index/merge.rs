//! Merge private index trees in key order. All rows here are empty.
//! Reuse the older tree, visiting it with increasing batches from the
//! newer one. Each input scan releases its page before fetching another.
use super::*;

verus! {

#[cfg(verus_keep_ghost)]
type Rows = Map<Seq<u8>, Seq<Val>>;

spec fn valid<S: Storage>(t: Keyed<S>) -> bool {
    &&& t.inv()
    &&& t.schema() == Seq::<ColType>::empty()
    &&& t.key_view() is None
}

proof fn map_cat(a: Seq<Entry>, b: Seq<Entry>)
    ensures entries_map(a + b) == entries_map(a).union_prefer_right(entries_map(b)),
    decreases b.len(),
{
    if b.len() > 0 {
        map_cat(a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
    } else {
        assert(a + b =~= a);
    }
    assert(entries_map(a + b) =~= entries_map(a).union_prefer_right(entries_map(b)));
}

proof fn put_map(m: Rows, s: Seq<Entry>)
    ensures
        apply_ops_map(m, ops_map(puts(s))) == m.union_prefer_right(entries_map(s)),
        forall|k: Seq<u8>| #[trigger] ops_map(puts(s)).contains_key(k) ==> ops_map(puts(s))[k] is Some,
    decreases s.len(),
{
    if s.len() > 0 {
        put_map(m, s.drop_last());
        assert(puts(s).drop_last() =~= puts(s.drop_last()));
        assert(puts(s).last() == (s.last().0, Some(s.last().1)));
    }
    lemma_puts(s);
    let o = ops_map(puts(s));
    assert forall|k: Seq<u8>| #[trigger] o.contains_key(k) implies o[k] is Some by {
        if s.len() > 0 && k != s.last().0 { assert(ops_map(puts(s.drop_last())).contains_key(k)); }
    }
    assert(apply_ops_map(m, ops_map(puts(s))) =~= m.union_prefer_right(entries_map(s)));
}

proof fn assoc(a: Rows, b: Rows, c: Rows)
    ensures a.union_prefer_right(b).union_prefer_right(c) == a.union_prefer_right(b.union_prefer_right(c)),
{
    assert(a.union_prefer_right(b).union_prefer_right(c) =~= a.union_prefer_right(b.union_prefer_right(c)));
}

/// Copy keys without re-sorting, projecting a base row or allocating
/// empty row data. Charge encoded bytes including the primary suffix.
fn gather(sl: &LeafSlice, ops: &mut Vec<KeyOp>, mut room: usize, Ghost(pre): Ghost<Seq<Entry>>) -> (r: usize)
    requires
        sl.wf(), sl.leaf.schema().len() == 0,
        ops_view(old(ops)@) == puts(pre),
    ensures
        ops_view(final(ops)@) == puts(pre + sl.entries()),
{
    let ghost e = sl.leaf.entries();
    proof { sl.leaf.lemma_wf(); }
    let mut i = sl.start;
    assert(pre + e.subrange(sl.start as int, i as int) =~= pre);
    while i < sl.end
        invariant
            sl.start <= i <= sl.end <= e.len(),
            sl.leaf.entries() == e,
            sl.leaf.schema().len() == 0,
            entries_fit(e, sl.leaf.schema()),
            ops_view(ops@) == puts(pre + e.subrange(sl.start as int, i as int)),
        decreases sl.end - i,
    {
        let ghost prior = pre + e.subrange(sl.start as int, i as int);
        let ghost before = ops@;
        let key = sl.leaf.key(i);
        room = room.saturating_sub(match &key { Key::W(_) => 8, Key::B(v) => v.len() });
        let row: Vec<Value> = Vec::new();
        assert(row.deep_view() =~= Seq::<Val>::empty());
        ops.push(KeyOp { key, row: Some(row) });
        proof {
            assert(row_fits(e[i as int].1, sl.leaf.schema()));
            assert(e[i as int].1 =~= Seq::<Val>::empty());
            assert(pre + e.subrange(sl.start as int, i + 1) =~= prior.push(e[i as int]));
            assert(ops_view(ops@).drop_last() =~= ops_view(before));
            assert(puts(prior.push(e[i as int])).drop_last() =~= puts(prior));
            assert(ops_view(ops@).last() == puts(prior.push(e[i as int])).last());
            let a = ops_view(ops@);
            let b = puts(prior.push(e[i as int]));
            assert forall|j: int| 0 <= j < a.len() implies #[trigger] a[j] == b[j] by {
                if j < a.len() - 1 {
                    assert(a[j] == a.drop_last()[j]);
                    assert(b[j] == b.drop_last()[j]);
                } else {
                    assert(a[j] == a.last());
                    assert(b[j] == b.last());
                }
            }
            assert(a =~= b);
        }
        i += 1;
    }
    room
}

fn merge<S: Storage, A: Allocator>(
    base: Keyed<S>, src: Keyed<S>, alloc: &A,
) -> (r: Result<Keyed<S>, StorageError>)
    requires valid(base), valid(src),
    ensures r matches Ok(t) ==> valid(t) && entries_map(t.entries()) ==
        entries_map(base.entries()).union_prefer_right(entries_map(src.entries())),
{
    hide(entries_in_range);
    let ghost original = entries_map(base.entries());
    let mut dst = base;
    let ghost all = src.entries();
    let ghost mut done = Seq::<Entry>::empty();
    let ghost mut pending = Seq::<Entry>::empty();
    let mut ops = Vec::new();
    let mut room = RUN_BYTES;
    let mut lo = Key::empty();
    let mut left = usize::MAX;
    proof {
        src.lemma_wf();
        lemma_range_everything(all);
        assert(original.union_prefer_right(entries_map(done)) =~= original);
        assert((done + pending) + all =~= all);
        assert(ops_view(ops@) =~= puts(pending));
    }
    loop
        invariant
            original == entries_map(base.entries()),
            valid(dst), valid(src), all == src.entries(), keys_sorted(all),
            entries_fit(all, src.schema()),
            (done + pending) + entries_in_range(all, lo@, None) == all,
            ops_view(ops@) == puts(pending),
            entries_map(dst.entries()) == original.union_prefer_right(entries_map(done)),
        decreases left,
    {
        if left == 0 { return Err(StorageError::Corrupt); }
        left -= 1;
        let ghost prior = done + pending;
        let (next, Ghost(rows)) = {
            let (slices, next) = src.scan_window(&lo, &None, 1, alloc)?;
            let ghost rows = slices_entries(slices@);
            if slices.len() == 1 {
                let sl = &slices[0];
                assert(sl.wf());
                assert(sl.leaf.schema() == src.schema());
                assert(slices@.drop_last() =~= Seq::<LeafSlice>::empty());
                assert(slices@.last() == *sl);
                assert(slices_entries(slices@.drop_last()) =~= Seq::<Entry>::empty());
                assert(rows =~= sl.entries());
                room = gather(sl, &mut ops, room, Ghost(pending));
            } else {
                assert(slices@ =~= Seq::<LeafSlice>::empty());
                assert(pending + rows =~= pending);
            }
            (next, Ghost(rows))
        };
        proof {
            pending = pending + rows;
            assert(done + pending =~= prior + rows);
            match &next {
                Some(k) => { lemma_suffix(prior, rows, entries_in_range(all, k@, None)); },
                None => { assert(done + pending == all); },
            }
        }
        if room == 0 || ops.len() >= RUN_ROWS || next.is_none() {
            proof {
                assert forall|i: int, j: int| 0 <= i < j < pending.len() implies
                    bytes_lt((#[trigger] pending[i]).0, (#[trigger] pending[j]).0) by {
                    assert(pending[i] == all[done.len() + i]);
                    assert(pending[j] == all[done.len() + j]);
                }
                assert forall|i: int| 0 <= i < pending.len() implies
                    row_fits((#[trigger] puts(pending)[i]).1->Some_0, dst.schema()) by {
                    assert(pending[i] == all[done.len() + i]);
                    assert(row_fits(all[done.len() + i].1, src.schema()));
                }
                assert(ops_fit(puts(pending), dst.schema()));
                dst.lemma_wf();
                lemma_puts(pending);
                lemma_apply_ops_map(dst.entries(), ops_view(ops@));
                put_map(entries_map(dst.entries()), pending);
                assoc(original, entries_map(done), entries_map(pending));
                map_cat(done, pending);
            }
            dst = match dst.apply_checked(ops.as_slice()) {
                Some(Ok(t)) => t,
                Some(Err(e)) => return Err(e),
                None => { assert(false); return Err(StorageError::Corrupt); },
            };
            ops = Vec::new();
            room = RUN_BYTES;
            proof {
                done = done + pending;
                pending = Seq::empty();
                assert(done + pending =~= done);
                assert(ops_view(ops@) =~= puts(pending));
            }
        }
        match next {
            Some(k) => { lo = k; },
            None => {
                assert(done == all);
                assert(valid(dst));
                assert(entries_map(dst.entries()) == original.union_prefer_right(entries_map(all)));
                return Ok(dst);
            },
        }
    }
}


struct Part<S: Storage> {
    tree: Keyed<S>,
    batches: usize,
}

spec fn union<S: Storage>(parts: Seq<Part<S>>) -> Rows
    decreases parts.len(),
{
    if parts.len() == 0 { Map::empty() }
    else { union(parts.drop_last()).union_prefer_right(entries_map(parts.last().tree.entries())) }
}

spec fn ready<S: Storage>(parts: Seq<Part<S>>) -> bool {
    forall|i: int| 0 <= i < parts.len() ==> valid((#[trigger] parts[i]).tree)
}

/// Older runs sit below newer runs. A run carries into the next level
/// when it reaches the size of its predecessor, as in OpRuns.
pub(super) struct Forest<S: Storage> {
    older: Vec<Part<S>>,
    current: Part<S>,
}

impl<S: Storage> Forest<S> {
    pub(super) closed spec fn map(&self) -> Rows {
        union(self.older@).union_prefer_right(entries_map(self.current.tree.entries()))
    }

    pub(super) closed spec fn ok(&self) -> bool {
        ready(self.older@) && valid(self.current.tree)
    }

    pub(super) fn new(ctx: &S::Ctx) -> (r: Result<Self, StorageError>)
        ensures r matches Ok(s) ==> s.ok() && s.map() == Map::<Seq<u8>, Seq<Val>>::empty(),
    {
        let tree = Keyed::<S>::new(ctx, Vec::new(), None)?;
        let s = Self { older: Vec::new(), current: Part { tree, batches: 0 } };
        assert(s.map() =~= Map::<Seq<u8>, Seq<Val>>::empty());
        Ok(s)
    }

    pub(super) closed spec fn single(&self) -> bool { self.older@.len() == 0 }

    pub(super) fn collapse<A: Allocator>(self, finish: bool, alloc: &A) -> (r: Result<Self, StorageError>)
        requires self.ok(),
        ensures r matches Ok(s) ==> s.ok() && s.map() == self.map() && (finish ==> s.single()),
    {
        let mut stack = self.older;
        let mut run = self.current;
        while !stack.is_empty()
            invariant
                ready(stack@), valid(run.tree),
                union(stack@).union_prefer_right(entries_map(run.tree.entries())) == self.map(),
            decreases stack.len(),
        {
            // Ordered appends can grow a run one batch at a time.
            // Geometric spacing prevents a staircase of decreasing sizes
            // from leaving a long chain for the final collapse.
            if !finish && stack[stack.len() - 1].batches / 2 >= run.batches {
                return Ok(Self { older: stack, current: run });
            }
            let ghost before = stack@;
            let prev = stack.pop().unwrap();
            proof {
                assert(before.last() == before[before.len() - 1]);
                assert(before.last() == prev);
                assert(stack@ =~= before.drop_last());
                assert forall|i: int| 0 <= i < stack@.len() implies valid((#[trigger] stack@[i]).tree) by {
                    assert(stack@[i] == before[i]);
                }
                assoc(union(stack@), entries_map(prev.tree.entries()), entries_map(run.tree.entries()));
            }
            let tree = merge(prev.tree, run.tree, alloc)?;
            run = Part { tree, batches: prev.batches.saturating_add(run.batches) };
        }
        Ok(Self { older: stack, current: run })
    }

    pub(super) fn finish<A: Allocator>(self, alloc: &A) -> (r: Result<Keyed<S>, StorageError>)
        requires self.ok(),
        ensures r matches Ok(t) ==> t.inv() && t.schema() == Seq::<ColType>::empty()
            && t.key_view() is None && entries_map(t.entries()) == self.map(),
    {
        let s = self.collapse(true, alloc)?;
        assert(entries_map(s.current.tree.entries()) =~= s.map());
        Ok(s.current.tree)
    }

    pub(super) fn push(
        self, ctx: &S::Ctx, ops: Vec<KeyOp>, last: bool,
    ) -> (r: Result<Self, StorageError>)
        requires
            self.ok(), ops_sorted(ops_view(ops@)), ops_fit(ops_view(ops@), Seq::<ColType>::empty()),
            forall|k: Seq<u8>| #[trigger] ops_map(ops_view(ops@)).contains_key(k)
                ==> ops_map(ops_view(ops@))[k] is Some,
        ensures
            r matches Ok(s) ==> s.ok() && s.map() == apply_ops_map(self.map(), ops_map(ops_view(ops@))),
    {
        let mut stack = self.older;
        let mut run = self.current;
        // A single overlapping batch can merge directly without spilling
        // another tree. Already ordered input keeps its append path.
        if run.batches >= 2 && !last && !ops.is_empty() {
            if let Some(max) = run.tree.max_key()? {
                if !key_less(&max, &ops[0].key) {
                    let ghost before = stack@;
                    stack.push(run);
                    let empty = Keyed::<S>::new(ctx, Vec::new(), None)?;
                    run = Part { tree: empty, batches: 0 };
                    proof {
                        assert(stack@.drop_last() =~= before);
                        assert(stack@.last() == self.current);
                        assert(union(stack@) == self.map());
                        assert(union(stack@).union_prefer_right(entries_map(run.tree.entries())) =~= self.map());
                        assert forall|i: int| 0 <= i < stack@.len() implies valid((#[trigger] stack@[i]).tree) by {
                            if i < before.len() { assert(stack@[i] == before[i]); }
                        }
                    }
                }
            }
        }
        let ghost changes = ops_map(ops_view(ops@));
        proof {
            run.tree.lemma_wf();
            lemma_apply_ops_map(run.tree.entries(), ops_view(ops@));
            let m = union(stack@);
            let n = entries_map(run.tree.entries());
            assert(m.union_prefer_right(n) == self.map());
            assert(m.union_prefer_right(apply_ops_map(n, changes)) =~= apply_ops_map(self.map(), changes));
        }
        let tree = match run.tree.apply_checked(ops.as_slice()) {
            Some(Ok(t)) => t,
            Some(Err(e)) => return Err(e),
            None => { assert(false); return Err(StorageError::Corrupt); },
        };
        let current = Part { tree, batches: run.batches.saturating_add(1) };
        let s = Self { older: stack, current };
        Ok(s)
    }
}

/// A build starts from no previous rows. Its batches cannot delete a
/// key belonging to an older run.
pub(super) proof fn only_puts(d: KeyDefV, s: Seq<OpV>)
    ensures ({
        let m = index_ops(Map::empty(), d, s);
        forall|k: Seq<u8>| #[trigger] m.contains_key(k) ==> m[k] is Some
    }),
    decreases s.len(),
{
    if s.len() > 0 {
        only_puts(d, s.drop_last());
        let e = Map::<Seq<u8>, Seq<Val>>::empty();
        let m = index_ops(e, d, s);
        let x = index_step(e, d, s.last().0, s.last().1);
        assert forall|k: Seq<u8>| #[trigger] m.contains_key(k) implies m[k] is Some by {
            if !x.contains_key(k) { assert(index_ops(e, d, s.drop_last()).contains_key(k)); }
        }
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use std::alloc::Global;
    use std::sync::atomic::{AtomicUsize, Ordering};

    #[derive(Default)]
    struct Io {
        reads: AtomicUsize,
        writes: AtomicUsize,
        rows_written: AtomicUsize,
        fail_at: AtomicUsize,
    }

    impl Io {
        fn visit(&self, counter: &AtomicUsize) -> Result<(), StorageError> {
            counter.fetch_add(1, Ordering::Relaxed);
            if self.reads.load(Ordering::Relaxed) + self.writes.load(Ordering::Relaxed)
                == self.fail_at.load(Ordering::Relaxed)
            {
                return Err(StorageError::Io);
            }
            Ok(())
        }
    }

    impl Pages for Io {
        type Page = Leaf;
        fn store(&self, leaf: Arc<Leaf>) -> Result<Arc<Leaf>, StorageError> {
            self.visit(&self.writes)?;
            self.rows_written.fetch_add(leaf.len(), Ordering::Relaxed);
            Ok(leaf)
        }
        fn load(&self, r: &LeafRef<Leaf>) -> Result<Arc<Leaf>, StorageError> {
            self.visit(&self.reads)?;
            Ok(r.page().clone())
        }
    }

    fn put(k: i64) -> KeyOp {
        KeyOp { key: Key::int(k), row: Some(vec![]) }
    }

    #[test]
    fn descending_runs_keep_geometric_spacing() {
        let pages = Arc::new(Io::default());
        let mut f = Forest::<Tree<Io>>::new(&pages).unwrap();
        let mut expected = Vec::new();
        // Ordered within a run, descending between runs. Comparing only
        // for equal weights leaves almost every run on the stack.
        for n in (2..=64).rev() {
            for i in 0..n {
                let k = 100 * n + i;
                expected.push(k);
                f = f.push(&pages, vec![put(k)], n == 2 && i == 1).unwrap();
                f = f.collapse(false, &Global).unwrap();
                let mut weight = f.current.batches;
                for part in f.older.iter().rev() {
                    assert!(part.batches >= 2 * weight);
                    weight = part.batches;
                }
            }
        }
        let tree = f.finish(&Global).unwrap();
        let mut got = Vec::new();
        for sl in tree.scan(&Key::empty(), &None, Global).unwrap() {
            for i in sl.start..sl.end {
                got.push(sl.leaf.key(i).as_int().unwrap());
            }
        }
        expected.sort_unstable();
        assert_eq!(got, expected);
    }

    #[test]
    fn interleaved_batches_rewrite_by_level() {
        for batches in [16usize, 32, 64] {
            let pages = Arc::new(Io::default());
            let mut f = Forest::<Tree<Io>>::new(&pages).unwrap();
            let rows = batches * LEAF_MAX;
            // Each batch spans the entire key range and interleaves with
            // every earlier batch. Applying directly to one growing tree
            // rewrites roughly half the batch count times the input.
            for i in 0..batches {
                let ops = (i..rows).step_by(batches).map(|k| put(k as i64)).collect();
                f = f.push(&pages, ops, i + 1 == batches).unwrap();
                f = f.collapse(false, &Global).unwrap();
            }
            let t = f.finish(&Global).unwrap();
            let written = pages.rows_written.load(Ordering::Relaxed);
            // Allow two input volumes per level for boundary rewrites.
            let levels = batches.ilog2() as usize;
            eprintln!("{batches} batches: {written} rows written for {rows} keys");
            assert!(written <= 2 * levels * rows);
            assert_eq!(t.row_count(), rows);
            let mut count = 0;
            for sl in t.scan(&Key::empty(), &None, Global).unwrap() {
                for j in sl.start..sl.end {
                    assert_eq!(sl.leaf.key(j).as_int(), Some(count));
                    count += 1;
                }
            }
            assert_eq!(count as usize, rows);
        }
    }

    #[test]
    fn each_merge_io_failure_keeps_both_inputs() {
        let pages = Arc::new(Io::default());
        let empty = Keyed::<Tree<Io>>::new(&pages, vec![], None).unwrap();
        let make = |parity: i64| {
            empty.apply_checked(&(0..5000).map(|i: i64| put(i * 2 + parity)).collect::<Vec<_>>()).unwrap().unwrap()
        };
        let a = make(0);
        let b = make(1);
        let attempt = |fail_at| {
            pages.reads.store(0, Ordering::Relaxed);
            pages.writes.store(0, Ordering::Relaxed);
            pages.fail_at.store(fail_at, Ordering::Relaxed);
            merge(a.snapshot(), b.snapshot(), &Global)
        };
        let merged = attempt(0).unwrap();
        assert_eq!(merged.row_count(), 10000);
        let count = pages.reads.load(Ordering::Relaxed) + pages.writes.load(Ordering::Relaxed);
        assert!(pages.reads.load(Ordering::Relaxed) > 1 && pages.writes.load(Ordering::Relaxed) > 1);
        for fail in 1..=count {
            assert!(matches!(attempt(fail), Err(StorageError::Io)));
            assert_eq!(a.row_count(), 5000);
            assert_eq!(b.row_count(), 5000);
            assert_eq!(a.get(&Key::int(9999)).unwrap(), None);
            assert_eq!(b.get(&Key::int(9999)).unwrap(), Some(vec![]));
        }
        assert_eq!(attempt(0).unwrap().row_count(), 10000);
    }
}
