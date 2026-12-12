//! Check a finished secondary tree in order. Within a leaf both keys
//! are borrowed. Only the last key survives a window boundary.
use super::*;
use clank_spec::key_split::*;

verus! {

fn starts(data: &[u8], prefix: &[u8]) -> (r: bool)
    ensures r == has_prefix(data@, prefix@),
{
    if data.len() < prefix.len() {
        return false;
    }
    let head = vstd::slice::slice_subrange(data, 0, prefix.len());
    assert(head@ =~= data@.take(prefix@.len() as int));
    bytes_same(head, prefix)
}

fn conflict(cols: &[KeyCol], prev: KeyRef<'_>, data: &[u8]) -> (r: Result<bool, StorageError>)
    ensures r matches Ok(b) ==> b == unique_conflict(cols@, prev@, data@),
{
    let (n, nulls) = match split_key(cols, data) {
        Some(pair) => pair,
        None => return Err(StorageError::Corrupt),
    };
    if nulls { return Ok(false); }
    let head = vstd::slice::slice_subrange(data, 0, n);
    assert(head@ =~= data@.take(n as int));
    match prev {
        KeyRef::B(bytes) => Ok(starts(bytes, head)),
        KeyRef::W(w) => Ok(starts(Key::W(w).to_bytes().as_slice(), head)),
    }
}

fn check_leaf(
    cols: &[KeyCol], sl: &LeafSlice, prev: &mut Key, seen: bool,
    Ghost(all): Ghost<Seq<Entry>>, Ghost(start): Ghost<int>,
) -> (r: Result<bool, StorageError>)
    requires
        sl.wf(),
        0 <= start <= all.len(),
        start + sl.end - sl.start <= all.len(),
        all.subrange(start, start + sl.end - sl.start) ==
            sl.leaf.entries().subrange(sl.start as int, sl.end as int),
        seen == (start > 0),
        seen ==> old(prev)@ == all[start - 1].0,
        adjacent_unique(cols@, all, start),
    ensures
        r matches Ok(false) ==> !adjacent_unique(cols@, all, all.len() as int),
        r matches Ok(true) ==> {
            let end = start + sl.end - sl.start;
            &&& adjacent_unique(cols@, all, end)
            &&& end > 0 ==> final(prev)@ == all[end - 1].0
        },
{
    let keys = sl.leaf.keys();
    let mut i = sl.start;
    while i < sl.end
        invariant
            sl.wf(),
            sl.start <= i <= sl.end,
            0 <= start <= all.len(),
            start + sl.end - sl.start <= all.len(),
            all.subrange(start, start + sl.end - sl.start) ==
                sl.leaf.entries().subrange(sl.start as int, sl.end as int),
            seen == (start > 0),
            seen ==> prev@ == all[start - 1].0,
            keys@.len() == sl.leaf.entries().len(),
            forall|k: int| 0 <= k < keys@.len() ==> #[trigger] keys@[k] == sl.leaf.entries()[k].0,
            adjacent_unique(cols@, all, start + i - sl.start),
        decreases sl.end - i,
    {
        let ghost pos = start + i - sl.start;
        let prior = if i == sl.start {
            KeyRef::of(prev)
        } else {
            keys.at_ref(i - 1)
        };
        let current = keys.at_ref(i);
        proof {
            let rows = all.subrange(start, start + sl.end - sl.start);
            assert(rows[pos - start] == sl.leaf.entries()[i as int]);
            if i > sl.start {
                assert(rows[pos - start - 1] == sl.leaf.entries()[i - 1]);
            }
            assert(current@ == all[pos].0);
            assert(pos > 0 ==> prior@ == all[pos - 1].0);
        }
        let same = match current {
            KeyRef::B(bytes) => conflict(cols, prior, bytes)?,
            KeyRef::W(w) => conflict(cols, prior, Key::W(w).to_bytes().as_slice())?,
        };
        if same && (seen || i > sl.start) {
            assert(unique_conflict(cols@, all[pos - 1].0, all[pos].0));
            return Ok(false);
        }
        assert(adjacent_unique(cols@, all, pos + 1));
        i += 1;
    }
    if i > sl.start {
        *prev = sl.leaf.key(i - 1);
        let ghost rows = all.subrange(start, start + sl.end - sl.start);
        assert(rows[i - sl.start - 1] == sl.leaf.entries()[i - 1]);
    }
    Ok(true)
}

proof fn window_position(all: Seq<Entry>, done: Seq<Entry>, rows: Seq<Entry>, rest: Seq<Entry>)
    requires all == done + (rows + rest),
    ensures
        all == (done + rows) + rest,
        done.len() + rows.len() <= all.len(),
        all.subrange(done.len() as int, done.len() as int + rows.len()) == rows,
{
    lemma_suffix(done, rows, rest);
    assert(all.subrange(done.len() as int, done.len() as int + rows.len()) =~= rows);
}

impl<S: Storage> IndexTree<S> {
    /// Success decides all pairs, including entries on different pages.
    pub fn unique<A: Allocator>(&self, alloc: A) -> (r: Result<bool, StorageError>)
        ensures
            r matches Ok(b) ==> b == unique_entries(self.def.cols@, self.tree.entries()),
            r matches Ok(b) ==> forall|base: Seq<Entry>|
                #[trigger] index_holds(self.tree.entries(), base, self.def@) ==>
                b == unique_projected(entries_map(base), self.def@),
    {
        let result = self.scan_unique(alloc)?;
        proof {
            self.tree.lemma_wf();
            assert forall|base: Seq<Entry>| #[trigger] index_holds(self.tree.entries(), base, self.def@)
                implies result == unique_projected(entries_map(base), self.def@) by {
                lemma_unique_index(self.tree.entries(), base, self.def@);
            }
        }
        Ok(result)
    }

    fn scan_unique<A: Allocator>(&self, alloc: A) -> (r: Result<bool, StorageError>)
        ensures r matches Ok(b) ==> b == unique_entries(self.def.cols@, self.tree.entries()),
    {
        hide(entries_in_range);
        hide(unique_entries);
        hide(adjacent_unique);
        assert(adjacent_unique(self.def.cols@, self.tree.entries(), 0)) by { reveal(adjacent_unique); }
        let ghost all = self.tree.entries();
        let cols = self.def.cols.as_slice();
        proof {
            self.tree.lemma_wf();
            lemma_range_everything(all);
            lemma_unique_neighbors(cols@, all);
        }
        let ghost mut done = Seq::<Entry>::empty();
        assert(done + all =~= all);
        let mut lo = Key::empty();
        let mut prev = Key::empty();
        let mut seen = false;
        let mut left = usize::MAX;
        loop
            invariant
                all == self.tree.entries(),
                cols@ == self.def.cols@,
                done + entries_in_range(all, lo@, None) == all,
                adjacent_unique(cols@, all, done.len() as int),
                adjacent_unique(cols@, all, all.len() as int) == unique_entries(cols@, all),
                seen == (done.len() > 0),
                seen ==> prev@ == all[done.len() - 1].0,
            decreases left,
        {
            if left == 0 { return Err(StorageError::Corrupt); }
            left -= 1;
            let (slices, next) = self.tree.scan_window(&lo, &None, 1, &alloc)?;
            let ghost rows = slices_entries(slices@);
            proof {
                match &next {
                    Some(k) => window_position(all, done, rows, entries_in_range(all, k@, None)),
                    None => {
                        assert(rows + Seq::<Entry>::empty() =~= rows);
                        window_position(all, done, rows, Seq::empty());
                    },
                }
            }
            if slices.len() == 1 {
                let sl = &slices[0];
                assert(sl.wf());
                assert(slices@.drop_last() =~= Seq::<LeafSlice>::empty());
                assert(slices@.last() == *sl);
                assert(slices_entries(slices@.drop_last()) =~= Seq::<Entry>::empty());
                assert(rows =~= sl.leaf.entries().subrange(sl.start as int, sl.end as int));
                if !check_leaf(cols, sl, &mut prev, seen, Ghost(all), Ghost(done.len() as int))? {
                    return Ok(false);
                }
                seen = seen || sl.end > sl.start;
            } else {
                assert(slices@ =~= Seq::<LeafSlice>::empty());
                assert(rows =~= Seq::<Entry>::empty());
            }
            proof { done = done + rows; }
            match next {
                Some(k) => lo = k,
                None => return Ok(true),
            }
        }
    }
}

} // verus!
