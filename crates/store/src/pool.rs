//! The buffer pool: a bounded set of frames that cache decoded leaf pages.
//!
//! The pool is sans-I/O. It decides what to cache and what to evict; the
//! driver (`clank::pages`) reads and writes the page file and reports each
//! write back to the pool. The pool's meaning is an abstract map from page
//! number to page bytes, [`Pool::view`]: the bytes of the last write of each
//! page, whether that write is still only in a frame (dirty) or also in the
//! file. The proofs show:
//!
//! * the pool never holds more than `capacity` frames;
//! * a hit returns a leaf whose bytes are the view's bytes for the page;
//! * [`Pool::put`] and [`Pool::wrote`] change the view as a write;
//!   [`Pool::remove`] as a delete; no other operation changes it;
//! * [`Pool::evict`] removes only a clean frame for which the caller's
//!   `pinned` test returned `false`.
//!
//! The driver's obligations (trusted, in the DESIGN.md trust ledger): it calls
//! [`Pool::fill`] only with a leaf decoded from the bytes it last wrote for the
//! page, and [`Pool::cleaned`] and [`Pool::wrote`] only after the bytes are in
//! the file.
use crate::leaf::*;
use std::sync::Arc;
use vstd::hash_map::HashMapWithView;
use vstd::prelude::*;

verus! {

broadcast use {vstd::std_specs::hash::group_hash_axioms, vstd::laws_eq::group_laws_eq};

/// One cached page.
struct Frame {
    pno: u64,
    leaf: Arc<Leaf>,
    /// The leaf is not yet in the page file.
    dirty: bool,
    /// Hit since the clock hand last passed.
    used: bool,
}

/// A buffer pool of at most `capacity` frames.
// The ghost field is erased (never read) in plain rustc builds.
#[allow(dead_code)]
pub struct Pool {
    frames: Vec<Frame>,
    /// Page number -> index in `frames`.
    map: HashMapWithView<u64, usize>,
    cap: usize,
    /// The clock hand (an index in `frames`, or past the end).
    hand: usize,
    /// The bytes of each page in the page file.
    disk: Ghost<Map<u64, Seq<u8>>>,
}

impl Pool {
    /// The bytes of each cached page.
    spec fn cached(&self) -> Map<u64, Seq<u8>> {
        self.map@.map_values(|i: usize| self.frames@[i as int].leaf.bytes())
    }

    /// Page number -> the bytes of the page's last write.
    pub closed spec fn view(&self) -> Map<u64, Seq<u8>> {
        self.disk@.union_prefer_right(self.cached())
    }

    /// The page has a frame.
    pub closed spec fn holds(&self, p: u64) -> bool {
        self.map@.contains_key(p)
    }

    /// The number of frames in use.
    pub closed spec fn size(&self) -> nat {
        self.frames@.len()
    }

    /// The maximum number of frames.
    pub closed spec fn capacity(&self) -> nat {
        self.cap as nat
    }

    /// Established by `new` and kept by every operation; the fields are
    /// private, so every `Pool` value satisfies it.
    pub closed spec fn wf(&self) -> bool {
        &&& self.map.well_formed()
        &&& self.frames@.len() <= self.cap
        &&& forall|p: u64| #[trigger]
            self.map@.contains_key(p) ==> self.map@[p] < self.frames@.len()
                && self.frames@[self.map@[p] as int].pno == p
        &&& forall|i: int|
            0 <= i < self.frames@.len() ==> self.map@.contains_key(#[trigger] self.frames@[i].pno)
                && self.map@[self.frames@[i].pno] == i
        &&& forall|i: int|
            0 <= i < self.frames@.len() && !(#[trigger] self.frames@[i]).dirty
                ==> self.disk@.contains_key(self.frames@[i].pno) && self.disk@[self.frames@[i].pno]
                == self.frames@[i].leaf.bytes()
    }

    /// An empty pool of `cap` frames over an empty page file.
    pub fn new(cap: usize) -> (r: Pool)
        ensures
            r.wf(),
            r.view() == Map::<u64, Seq<u8>>::empty(),
            r.size() == 0,
            r.capacity() == cap,
    {
        let r = Pool {
            frames: Vec::new(),
            map: HashMapWithView::new(),
            cap,
            hand: 0,
            disk: Ghost(Map::empty()),
        };
        proof {
            assert(r.view() =~= Map::<u64, Seq<u8>>::empty());
        }
        r
    }

    /// The number of frames in use.
    pub fn len(&self) -> (n: usize)
        requires
            self.wf(),
        ensures
            n == self.size(),
            n <= self.capacity(),
    {
        self.frames.len()
    }

    /// Every frame is in use.
    pub fn is_full(&self) -> (r: bool)
        requires
            self.wf(),
        ensures
            r == (self.size() == self.capacity()),
    {
        self.frames.len() >= self.cap
    }

    /// The cached leaf of page `p`, if any. A hit marks the frame used.
    pub fn get(&mut self, p: u64) -> (r: Option<Arc<Leaf>>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).view() == old(self).view(),
            final(self).size() == old(self).size(),
            final(self).capacity() == old(self).capacity(),
            r is Some <==> old(self).holds(p),
            r matches Some(l) ==> old(self).view().contains_key(p) && l.bytes() == old(
                self,
            ).view()[p],
    {
        let i = *self.map.get(&p)?;
        let ghost f0 = self.frames@;
        // Set only when clear: a hit then writes nothing that other threads
        // read.
        if !self.frames[i].used {
            self.frames[i].used = true;
        }
        proof {
            assert(self.frames@[i as int].pno == f0[i as int].pno);
            assert forall|j: int| 0 <= j < self.frames@.len() implies #[trigger] self.frames@[j].pno
                == f0[j].pno && self.frames@[j].leaf == f0[j].leaf && self.frames@[j].dirty
                == f0[j].dirty by {}
            assert(self.cached() =~= old(self).cached());
        }
        Some(self.frames[i].leaf.clone())
    }

    /// Cache `leaf` as the new contents of page `p`, not yet in the file.
    /// Fails, returning `leaf`, when `p` has no frame and the pool is full.
    pub fn put(&mut self, p: u64, leaf: Arc<Leaf>) -> (r: Result<(), Arc<Leaf>>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).capacity() == old(self).capacity(),
            r is Ok ==> final(self).view() == old(self).view().insert(p, leaf.bytes()),
            r matches Err(l) ==> l == leaf && final(self).view() == old(self).view() && !old(
                self,
            ).holds(p) && old(self).size() == old(self).capacity() && final(self).size() == old(
                self,
            ).size(),
    {
        match self.map.get(&p) {
            Some(i) => {
                let i = *i;
                let ghost f0 = self.frames@;
                self.frames.set(i, Frame { pno: p, leaf, dirty: true, used: true });
                proof {
                    assert(self.cached() =~= old(self).cached().insert(p, leaf.bytes()));
                    assert(self.view() =~= old(self).view().insert(p, leaf.bytes()));
                }
                Ok(())
            },
            None => {
                if self.frames.len() >= self.cap {
                    return Err(leaf);
                }
                let n = self.frames.len();
                self.frames.push(Frame { pno: p, leaf, dirty: true, used: true });
                self.map.insert(p, n);
                proof {
                    assert forall|q: u64| #[trigger]
                        self.map@.contains_key(q) implies self.map@[q] < self.frames@.len()
                        && self.frames@[self.map@[q] as int].pno == q by {
                        if q != p {
                            assert(old(self).map@.contains_key(q));
                        }
                    }
                    assert forall|j: int|
                        0 <= j < self.frames@.len() && !(#[trigger] self.frames@[j]).dirty
                            implies self.disk@.contains_key(self.frames@[j].pno)
                            && self.disk@[self.frames@[j].pno] == self.frames@[j].leaf.bytes() by {
                        assert(j < n);
                        assert(self.frames@[j] == old(self).frames@[j]);
                    }
                    assert forall|j: int| 0 <= j < self.frames@.len() implies self.map@.contains_key(
                        #[trigger] self.frames@[j].pno,
                    ) && self.map@[self.frames@[j].pno] == j by {
                        if j < n {
                            assert(self.frames@[j] == old(self).frames@[j]);
                            assert(old(self).map@.contains_key(old(self).frames@[j].pno));
                        }
                    }
                    assert(self.cached() =~= old(self).cached().insert(p, leaf.bytes())) by {
                        assert forall|q: u64| #[trigger]
                            self.cached().contains_key(q) && q != p implies self.cached()[q]
                            == old(self).cached()[q] by {
                            assert(old(self).map@.contains_key(q));
                            assert(self.frames@[self.map@[q] as int] == old(
                                self,
                            ).frames@[old(self).map@[q] as int]);
                        }
                    }
                    assert(self.view() =~= old(self).view().insert(p, leaf.bytes()));
                }
                Ok(())
            },
        }
    }

    /// Cache `leaf`, read from the page file, as page `p`. Does nothing when
    /// `p` already has a frame or the pool is full; returns whether it cached.
    pub fn fill(&mut self, p: u64, leaf: Arc<Leaf>) -> (r: bool)
        requires
            old(self).wf(),
            // Driver obligation: `leaf` was decoded from the bytes last written
            // for `p`.
            old(self).view().contains_key(p),
            old(self).view()[p] == leaf.bytes(),
        ensures
            final(self).wf(),
            final(self).capacity() == old(self).capacity(),
            final(self).view() == old(self).view(),
            r ==> final(self).holds(p),
    {
        if self.map.contains_key(&p) || self.frames.len() >= self.cap {
            return false;
        }
        let n = self.frames.len();
        proof {
            assert(!old(self).cached().contains_key(p));
            assert(self.disk@.contains_key(p) && self.disk@[p] == leaf.bytes());
        }
        self.frames.push(Frame { pno: p, leaf, dirty: false, used: false });
        self.map.insert(p, n);
        proof {
            assert forall|q: u64| #[trigger]
                self.map@.contains_key(q) implies self.map@[q] < self.frames@.len()
                && self.frames@[self.map@[q] as int].pno == q by {
                if q != p {
                    assert(old(self).map@.contains_key(q));
                }
            }
            assert forall|j: int|
                0 <= j < self.frames@.len() && !(#[trigger] self.frames@[j]).dirty
                    implies self.disk@.contains_key(self.frames@[j].pno)
                    && self.disk@[self.frames@[j].pno] == self.frames@[j].leaf.bytes() by {
                if j < n {
                    assert(self.frames@[j] == old(self).frames@[j]);
                }
            }
            assert forall|j: int| 0 <= j < self.frames@.len() implies self.map@.contains_key(
                #[trigger] self.frames@[j].pno,
            ) && self.map@[self.frames@[j].pno] == j by {
                if j < n {
                    assert(self.frames@[j] == old(self).frames@[j]);
                    assert(old(self).map@.contains_key(old(self).frames@[j].pno));
                }
            }
            assert(self.cached() =~= old(self).cached().insert(p, leaf.bytes())) by {
                assert forall|q: u64| #[trigger]
                    self.cached().contains_key(q) && q != p implies self.cached()[q] == old(
                    self,
                ).cached()[q] by {
                    assert(old(self).map@.contains_key(q));
                    assert(self.frames@[self.map@[q] as int] == old(self).frames@[old(
                        self,
                    ).map@[q] as int]);
                }
            }
            assert(self.view() =~= old(self).view());
        }
        true
    }

    /// Record that `leaf`'s bytes were written to the page file as page `p`
    /// (write-through, used when [`Pool::put`] fails). A frame of `p`, if
    /// any, then holds `leaf`, clean.
    pub fn wrote(&mut self, p: u64, leaf: &Arc<Leaf>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).capacity() == old(self).capacity(),
            final(self).size() == old(self).size(),
            final(self).view() == old(self).view().insert(p, leaf.bytes()),
    {
        let found = match self.map.get(&p) {
            Some(i) => Some(*i),
            None => None,
        };
        proof {
            self.disk@ = self.disk@.insert(p, leaf.bytes());
        }
        match found {
            Some(i) => {
                self.frames.set(i, Frame { pno: p, leaf: leaf.clone(), dirty: false, used: true });
                proof {
                    assert forall|j: int|
                        0 <= j < self.frames@.len() && !(#[trigger] self.frames@[j]).dirty
                            implies self.disk@.contains_key(self.frames@[j].pno)
                            && self.disk@[self.frames@[j].pno] == self.frames@[j].leaf.bytes() by {
                        if j != i {
                            assert(self.frames@[j] == old(self).frames@[j]);
                            assert(self.frames@[j].pno != p);
                        }
                    }
                    assert(self.cached() =~= old(self).cached().insert(p, leaf.bytes()));
                }
            },
            None => {
                proof {
                    assert forall|j: int|
                        0 <= j < self.frames@.len() && !(#[trigger] self.frames@[j]).dirty
                            implies self.disk@.contains_key(self.frames@[j].pno)
                            && self.disk@[self.frames@[j].pno] == self.frames@[j].leaf.bytes() by {
                        assert(self.frames@[j].pno != p);
                    }
                    assert(self.cached() =~= old(self).cached());
                }
            },
        }
        proof {
            assert(self.view() =~= old(self).view().insert(p, leaf.bytes()));
        }
    }

    /// Pick a frame to evict with the clock algorithm, skipping frames that
    /// were used since the hand last passed and frames that are `pinned`.
    pub fn victim<F: Fn(&Arc<Leaf>) -> bool>(&mut self, pinned: &F) -> (r: Option<usize>)
        requires
            old(self).wf(),
            forall|l: &Arc<Leaf>| #[trigger] pinned.requires((l,)),
        ensures
            final(self).wf(),
            final(self).view() == old(self).view(),
            final(self).size() == old(self).size(),
            final(self).capacity() == old(self).capacity(),
            r matches Some(i) ==> i < final(self).size(),
    {
        let n = self.frames.len();
        if n == 0 {
            return None;
        }
        if self.hand >= n {
            self.hand = 0;
        }
        let limit = if n <= usize::MAX / 2 {
            2 * n
        } else {
            n
        };
        let mut k: usize = 0;
        while k < limit
            invariant
                self.wf(),
                self.view() == old(self).view(),
                self.frames@.len() == n,
                n == old(self).frames@.len(),
                self.cap == old(self).cap,
                self.hand < n,
                forall|l: &Arc<Leaf>| #[trigger] pinned.requires((l,)),
            decreases limit - k,
        {
            let h = self.hand;
            if self.frames[h].used {
                let ghost f0 = self.frames@;
                let ghost s0 = *self;
                self.frames[h].used = false;
                proof {
                    assert forall|j: int| 0 <= j < self.frames@.len() implies #[trigger] self.frames@[j].pno
                        == f0[j].pno && self.frames@[j].leaf == f0[j].leaf && self.frames@[j].dirty
                        == f0[j].dirty by {}
                    assert(self.cached() =~= s0.cached());
                }
            } else if !pinned(&self.frames[h].leaf) {
                return Some(h);
            }
            self.hand = if h + 1 < n {
                h + 1
            } else {
                0
            };
            k += 1;
        }
        None
    }

    /// The page number and leaf of frame `i`, if it is dirty: the bytes the
    /// driver must write before [`Pool::cleaned`].
    pub fn dirty(&self, i: usize) -> (r: Option<(u64, &Arc<Leaf>)>)
        requires
            self.wf(),
        ensures
            r matches Some((p, l)) ==> self.view().contains_key(p) && self.view()[p] == l.bytes(),
    {
        if i >= self.frames.len() || !self.frames[i].dirty {
            return None;
        }
        proof {
            let p = self.frames@[i as int].pno;
            assert(self.cached().contains_key(p));
        }
        Some((self.frames[i].pno, &self.frames[i].leaf))
    }

    /// Record that frame `i`'s leaf was written to the page file.
    pub fn cleaned(&mut self, i: usize)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).view() == old(self).view(),
            final(self).size() == old(self).size(),
            final(self).capacity() == old(self).capacity(),
    {
        if i >= self.frames.len() {
            return;
        }
        let ghost f0 = self.frames@;
        let ghost p = f0[i as int].pno;
        let ghost b = f0[i as int].leaf.bytes();
        self.frames[i].dirty = false;
        proof {
            assert(self.map@.contains_key(p) && self.map@[p] == i);
            self.disk@ = self.disk@.insert(p, b);
            assert forall|j: int| 0 <= j < self.frames@.len() implies #[trigger] self.frames@[j].pno
                == f0[j].pno && self.frames@[j].leaf == f0[j].leaf && (j != i ==> self.frames@[j].dirty
                == f0[j].dirty) by {}
            assert forall|j: int|
                0 <= j < self.frames@.len() && !(#[trigger] self.frames@[j]).dirty
                    implies self.disk@.contains_key(self.frames@[j].pno)
                    && self.disk@[self.frames@[j].pno] == self.frames@[j].leaf.bytes() by {
                if j != i {
                    assert(self.frames@[j].pno != p);
                }
            }
            assert(self.cached() =~= old(self).cached());
            assert(self.view() =~= old(self).view());
        }
    }

    /// Evict frame `i` if it is clean and `pinned` returns `false` for its
    /// leaf; returns the leaf.
    pub fn evict<F: Fn(&Arc<Leaf>) -> bool>(&mut self, i: usize, pinned: &F) -> (r: Option<
        Arc<Leaf>,
    >)
        requires
            old(self).wf(),
            forall|l: &Arc<Leaf>| #[trigger] pinned.requires((l,)),
        ensures
            final(self).wf(),
            final(self).view() == old(self).view(),
            final(self).capacity() == old(self).capacity(),
            r is Some ==> final(self).size() + 1 == old(self).size(),
            r is None ==> final(self).size() == old(self).size(),
            r matches Some(l) ==> pinned.ensures((&l,), false),
    {
        if i >= self.frames.len() || self.frames[i].dirty || pinned(&self.frames[i].leaf) {
            return None;
        }
        let f = self.take(i);
        proof {
            assert(old(self).disk@.contains_key(f.pno));
            assert(self.view() =~= old(self).view());
        }
        Some(f.leaf)
    }

    /// Delete page `p`: it no longer exists in the frames or the file.
    pub fn remove(&mut self, p: u64) -> (r: Option<Arc<Leaf>>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).capacity() == old(self).capacity(),
            final(self).size() <= old(self).size(),
            final(self).view() == old(self).view().remove(p),
    {
        let found = match self.map.get(&p) {
            Some(i) => Some(*i),
            None => None,
        };
        let r = match found {
            Some(i) => Some(self.take(i).leaf),
            None => None,
        };
        let ghost mid = *self;
        proof {
            assert(!self.map@.contains_key(p));
            self.disk@ = self.disk@.remove(p);
            assert forall|j: int|
                0 <= j < self.frames@.len() && !(#[trigger] self.frames@[j]).dirty
                    implies self.disk@.contains_key(self.frames@[j].pno)
                    && self.disk@[self.frames@[j].pno] == self.frames@[j].leaf.bytes() by {
                assert(mid.frames@[j] == self.frames@[j]);
                assert(self.frames@[j].pno != p);
            }
            assert(self.cached() == mid.cached());
            assert(self.view() =~= old(self).view().remove(p));
        }
        r
    }

    /// Remove frame `i`, moving the last frame into its slot.
    fn take(&mut self, i: usize) -> (f: Frame)
        requires
            old(self).wf(),
            i < old(self).frames@.len(),
        ensures
            final(self).wf(),
            f == old(self).frames@[i as int],
            final(self).disk == old(self).disk,
            final(self).cap == old(self).cap,
            final(self).cached() == old(self).cached().remove(f.pno),
            final(self).frames@.len() + 1 == old(self).frames@.len(),
    {
        let ghost f0 = self.frames@;
        let ghost last = f0.len() - 1;
        let f = self.frames.swap_remove(i);
        self.map.remove(&f.pno);
        if i < self.frames.len() {
            let q = self.frames[i].pno;
            self.map.insert(q, i);
        }
        proof {
            let m0 = old(self).map@;
            assert(f0[last].pno != f.pno ==> i < last);
            assert forall|j: int| 0 <= j < self.frames@.len() implies #[trigger] self.frames@[j]
                == (if j == i {
                f0[last]
            } else {
                f0[j]
            }) by {}
            assert forall|q: u64| #[trigger]
                self.map@.contains_key(q) implies self.map@[q] < self.frames@.len()
                && self.frames@[self.map@[q] as int].pno == q by {
                assert(m0.contains_key(q));
                if q != f0[last].pno {
                    assert(m0[q] != i);
                    assert(m0[q] != last);
                }
            }
            assert forall|j: int| 0 <= j < self.frames@.len() implies self.map@.contains_key(
                #[trigger] self.frames@[j].pno,
            ) && self.map@[self.frames@[j].pno] == j by {
                if j != i {
                    assert(m0.contains_key(f0[j].pno));
                    assert(f0[j].pno != f.pno);
                    assert(f0[j].pno != f0[last].pno);
                } else {
                    assert(f0[last].pno != f.pno);
                }
            }
            assert forall|j: int|
                0 <= j < self.frames@.len() && !(#[trigger] self.frames@[j]).dirty
                    implies self.disk@.contains_key(self.frames@[j].pno)
                    && self.disk@[self.frames@[j].pno] == self.frames@[j].leaf.bytes() by {
                if j == i {
                    assert(old(self).frames@[last] == f0[last]);
                } else {
                    assert(old(self).frames@[j] == f0[j]);
                }
            }
            assert(self.cached() =~= old(self).cached().remove(f.pno)) by {
                assert forall|q: u64| #[trigger]
                    self.cached().contains_key(q) implies old(self).cached().contains_key(q) && q
                    != f.pno && self.cached()[q] == old(self).cached()[q] by {
                    assert(m0.contains_key(q));
                    if q == f0[last].pno {
                        assert(m0[q] == last);
                    } else {
                        assert(m0[q] != i);
                        assert(m0[q] != last);
                    }
                }
                assert forall|q: u64| #[trigger]
                    old(self).cached().contains_key(q) && q != f.pno implies self.cached().contains_key(
                    q,
                ) by {
                    assert(m0.contains_key(q));
                    assert(m0[q] != i);
                    if q != f0[last].pno {
                        assert(m0[q] != last);
                        assert(self.frames@[m0[q] as int] == f0[m0[q] as int]);
                    }
                }
            }
        }
        f
    }
}

/// A fresh shard stores its first dirty page inline. The enum reuses the
/// space of the as-yet unallocated clock and page directory. Discarding
/// that page leaves a fresh shard again. On a second simultaneous page
/// the ordinary pool takes over permanently, before any file operations.
enum Contents {
    First(usize, Option<(u64, Arc<Leaf>)>),
    Many(Pool),
}

pub struct ShardPool {
    state: Contents,
}

impl ShardPool {
    pub closed spec fn view(&self) -> Map<u64, Seq<u8>> {
        match self.state {
            Contents::First(_, Some((p,l))) => Map::empty().insert(p,l.bytes()),
            Contents::First(_, None) => Map::empty(),
            Contents::Many(pool) => pool.view(),
        }
    }

    pub closed spec fn wf(&self) -> bool {
        match self.state {
            Contents::First(cap, slot) => slot is Some ==> cap > 0,
            Contents::Many(pool) => pool.wf(),
        }
    }

    pub closed spec fn capacity(&self) -> nat {
        match self.state {
            Contents::First(cap, _) => cap as nat,
            Contents::Many(pool) => pool.capacity(),
        }
    }

    pub closed spec fn holds(&self, p: u64) -> bool {
        match self.state {
            Contents::First(_, slot) => slot matches Some((q, _)) && p == q,
            Contents::Many(pool) => pool.holds(p),
        }
    }

    pub fn new(cap: usize) -> (r: Self)
        ensures r.wf(), r.capacity() == cap, r.view() == Map::<u64,Seq<u8>>::empty(),
    {
        ShardPool { state: Contents::First(cap, None) }
    }

    pub fn get(&mut self, p: u64) -> (r: Option<Arc<Leaf>>)
        requires old(self).wf(),
        ensures
            final(self).wf(),
            final(self).capacity() == old(self).capacity(),
            final(self).view() == old(self).view(),
            r is Some <==> old(self).holds(p),
            r matches Some(l) ==> old(self).view().contains_key(p)
                && old(self).view()[p] == l.bytes(),
    {
        match &mut self.state {
            Contents::First(_, Some((q, leaf))) => if *q == p { Some(leaf.clone()) } else { None },
            Contents::First(_, _) => None,
            Contents::Many(pool) => pool.get(p),
        }
    }

    pub fn remove(&mut self, p: u64) -> (r: Option<Arc<Leaf>>)
        requires old(self).wf(),
        ensures
            final(self).wf(),
            final(self).capacity() == old(self).capacity(),
            final(self).view() == old(self).view().remove(p),
    {
        let r = match &mut self.state {
            Contents::First(_, slot) => {
                if match slot { Some((n, _)) => *n == p, None => false } {
                    let mut prev = None;
                    core::mem::swap(&mut prev,slot);
                    match prev {
                        Some((_,l)) => Some(l),
                        None => None,
                    }
                } else {
                    None
                }
            },
            Contents::Many(pool) => pool.remove(p),
        };
        proof { assert(self.view() =~= old(self).view().remove(p)); }
        r
    }

    /// Refusal leaves the page and pool unchanged for the full clock path.
    pub fn put_first(&mut self, p: u64, leaf: Arc<Leaf>) -> (r: Result<(),Arc<Leaf>>)
        requires old(self).wf(),
        ensures
            final(self).wf(),
            final(self).capacity() == old(self).capacity(),
            r is Ok ==> final(self).view() == old(self).view().insert(p,leaf.bytes()),
            r matches Err(l) ==> l == leaf && *final(self) == *old(self),
    {
        match &self.state {
            Contents::First(cap,None) if *cap > 0 => {
                self.state = Contents::First(*cap, Some((p,leaf)));
                Ok(())
            },
            _ => Err(leaf),
        }
    }

    /// Promotion transfers the only page, still dirty and used. Return
    /// the ordinary verified clock pool for all subsequent mutations.
    pub fn clock(&mut self) -> (r: &mut Pool)
        requires old(self).wf(),
        ensures
            r.wf(),
            r.capacity() == old(self).capacity(),
            r.view() == old(self).view(),
            final(self).wf() == final(r).wf(),
            final(self).capacity() == final(r).capacity(),
            final(self).view() == final(r).view(),
    {
        if let Contents::First(cap, slot) = &mut self.state {
            let mut pool = Pool::new(*cap);
            let mut first = None;
            core::mem::swap(&mut first,slot);
            if let Some((p,leaf)) = first {
                let _ = pool.put(p,leaf);
            }
            self.state = Contents::Many(pool);
        }
        match &mut self.state {
            Contents::Many(pool) => pool,
            Contents::First(_,_) => unreachable!(),
        }
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use clank_spec::*;

    fn leaf(k: i64) -> Arc<Leaf> {
        Arc::new(Leaf::from_rows(&[ColType::Int], &[Key::int(k)], &[vec![Value::Int(k)]]))
    }

    fn key(l: &Arc<Leaf>) -> i64 {
        l.key(0).as_int().unwrap()
    }

    fn never(_: &Arc<Leaf>) -> bool {
        false
    }

    #[test]
    fn inline_frame_hands_off_to_clock_without_changing_pins_or_capacity() {
        assert!(size_of::<ShardPool>() <= size_of::<Pool>());
        for cap in [0, 1, 7] {
            let mut s = ShardPool::new(cap);
            assert!(s.get(5).is_none());
            let first = leaf(5);
            if cap == 0 {
                assert!(s.put_first(5, first).is_err());
                assert!(s.clock().is_full());
                continue;
            }
            assert!(s.put_first(5, first.clone()).is_ok());
            assert!(Arc::ptr_eq(&s.get(5).unwrap(), &first));
            assert!(s.remove(4).is_none());
            assert!(Arc::ptr_eq(&s.remove(5).unwrap(), &first));
            assert!(s.put_first(5, first.clone()).is_ok());
            let second = s.put_first(6, leaf(6)).unwrap_err();
            let clock = s.clock();
            assert_eq!(clock.len(), 1);
            assert_eq!(clock.is_full(), cap == 1);
            assert!(Arc::ptr_eq(&clock.get(5).unwrap(), &first));
            let (page, dirty) = clock.dirty(0).unwrap();
            assert_eq!(page, 5);
            assert!(Arc::ptr_eq(dirty, &first));
            assert_eq!(clock.put(6, second).is_ok(), cap > 1);
            assert_eq!(Arc::strong_count(&first), 2);
            assert!(s.remove(5).is_some());
            assert_eq!(Arc::strong_count(&first), 1);
        }
    }

    #[test]
    fn caches_up_to_capacity() {
        let mut p = Pool::new(2);
        assert!(p.put(1, leaf(1)).is_ok());
        assert!(p.put(2, leaf(2)).is_ok());
        assert!(p.is_full());
        let back = p.put(3, leaf(3)).unwrap_err();
        assert_eq!(key(&back), 3);
        assert_eq!(p.len(), 2);
        assert_eq!(p.get(1).map(|l| key(&l)), Some(1));
        assert!(p.get(3).is_none());
        // Overwriting a cached page needs no room.
        assert!(p.put(2, leaf(20)).is_ok());
        assert_eq!(p.get(2).map(|l| key(&l)), Some(20));
    }

    #[test]
    fn evicts_only_clean_unpinned_frames() {
        let mut p = Pool::new(2);
        assert!(p.put(1, leaf(1)).is_ok());
        assert!(p.put(2, leaf(2)).is_ok());
        let i = p.victim(&never).unwrap();
        // Dirty: the driver must write it back first.
        assert!(p.evict(i, &never).is_none());
        let (pno, l) = p.dirty(i).unwrap();
        let pno_key = (pno, key(l));
        p.cleaned(i);
        assert!(p.dirty(i).is_none());
        assert!(p.evict(i, &|_: &Arc<Leaf>| true).is_none());
        let out = p.evict(i, &never).unwrap();
        assert_eq!((pno_key.0, key(&out)), pno_key);
        assert_eq!(p.len(), 1);
        assert!(p.get(pno).is_none());
        // A page read back from the file fills a free frame.
        assert!(p.fill(pno, out));
        assert!(p.get(pno).is_some());
    }

    #[test]
    fn clock_skips_used_and_pinned_frames() {
        let mut p = Pool::new(3);
        for k in 1..=3 {
            assert!(p.put(k, leaf(k as i64)).is_ok());
        }
        for i in 0..3 {
            p.cleaned(i);
        }
        // All frames are used: the first sweep clears the bits.
        let pin2 = |l: &Arc<Leaf>| key(l) == 2;
        let v = p.victim(&pin2).unwrap();
        assert_ne!(key(p.evict(v, &pin2).as_ref().unwrap()), 2);
        // Everything pinned: no victim.
        assert!(p.victim(&|_: &Arc<Leaf>| true).is_none());
        // A held Arc pins its frame.
        let held = p.get(2).unwrap();
        let pinned = |l: &Arc<Leaf>| Arc::strong_count(l) > 1;
        while let Some(v) = p.victim(&pinned) {
            assert!(p.evict(v, &pinned).is_some());
        }
        assert_eq!(p.len(), 1);
        assert!(p.get(2).is_some());
        drop(held);
    }

    #[test]
    fn write_through_and_remove() {
        let mut p = Pool::new(0);
        let back = p.put(7, leaf(7)).unwrap_err();
        p.wrote(7, &back);
        assert!(p.get(7).is_none());
        assert!(!p.fill(7, back));
        let mut p = Pool::new(1);
        assert!(p.put(7, leaf(7)).is_ok());
        assert!(p.remove(7).is_some());
        assert!(p.remove(7).is_none());
        assert_eq!(p.len(), 0);
    }
}
