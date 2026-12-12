//! Persistent copy-on-write B+tree of columnar leaves, with the leaves in a
//! page store.
//!
//! Layout: a tree of `Node`s.  A `Node` is either a leaf reference
//! (`LeafRef`: a page of the store, at most `LEAF_MAX` rows, never empty) or
//! a shared inner node (`Arc<Inner>`) holding its children and, for each
//! child, the child's smallest key (`mins`, used as separator keys for binary
//! search).  All leaves are at the same depth.  Each inner node carries ghost
//! copies of its contents, schema and height so that specs never have to
//! recurse through the tree.  Inner nodes stay in memory; leaf contents are
//! read through `Pages::load` and written through `Pages::store`.
//!
//! `apply` rebuilds only the root-to-leaf paths touched by the batch and shares
//! every other subtree (and every untouched leaf page) with the old version.
use crate::leaf::*;
// Used only by ghost code, which rustc builds erase.
#[cfg(verus_keep_ghost)]
use crate::lemmas::*;
use crate::pages::*;
use crate::storage::*;
use clank_spec::*;
use std::alloc::Allocator;
use std::sync::Arc;
use vstd::prelude::*;

mod restore;
pub use restore::TreeLoader;

verus! {

broadcast use {group_bytes_lt, lemma_lt_succ};

/// Below this row count try to combine neighbours if the payload fits.
const LEAF_MIN: usize = 128;

/// Maximum children per inner node produced by grouping.
const NODE_MAX: usize = 64;

/// Children per inner node when a level is split into several nodes.
const NODE_TARGET: usize = 32;

/// A touched inner node with fewer children than this is merged with a
/// neighbour.
const NODE_MIN: usize = 8;

// ---------------------------------------------------------------------------
// Nodes
// ---------------------------------------------------------------------------
enum Node<R> {
    Leaf(LeafRef<R>),
    Inner(Arc<Inner<R>>),
}

// The ghost fields are erased (never read) in plain rustc builds.
#[allow(dead_code)]
struct Inner<R> {
    /// `mins[i]` is the smallest key of `kids[i]`.
    mins: Mins,
    kids: Vec<Node<R>>,
    /// Number of rows under this immutable node, saturated at usize::MAX.
    rows: usize,
    /// Physical scan cost follows occupancy, including byte-driven splits.
    leaves: usize,
    /// Ghost: the rows of this subtree (the concatenation of the children).
    ents: Ghost<Seq<Entry>>,
    /// Ghost: the schema of every row in this subtree.
    sch: Ghost<Seq<ColType>>,
    /// Ghost: the height of this node (leaves have height 0).
    ht: Ghost<nat>,
}

/// Oversized directories borrow the same immutable endpoints as the
/// children, so copying a path never copies a fanout of long keys.
enum Mins {
    Packed(Keys),
    Shared(Vec<Ends>),
}

impl View for Mins {
    type V = Seq<Seq<u8>>;
    closed spec fn view(&self) -> Seq<Seq<u8>> {
        match self {
            Self::Packed(k) => k@,
            Self::Shared(v) => v@.map_values(|e: Ends| e.first()),
        }
    }
}

impl Mins {
    fn len(&self) -> (n: usize)
        ensures n == self@.len(),
    {
        match self {
            Self::Packed(k) => k.len(),
            Self::Shared(v) => v.len(),
        }
    }

    fn at_ref(&self, i: usize) -> (k: KeyRef<'_>)
        requires i < self@.len(),
        ensures k@ == self@[i as int],
    {
        match self {
            Self::Packed(k) => k.at_ref(i),
            Self::Shared(v) => match &v[i] {
                Ends::W(a, _) => KeyRef::W(*a),
                Ends::B(pair) => KeyRef::of(&pair.0),
            },
        }
    }

    fn get(&self, i: usize) -> (k: Key)
        requires i < self@.len(),
        ensures k@ == self@[i as int],
    {
        match self {
            Self::Packed(k) => k.get(i),
            Self::Shared(v) => match &v[i] {
                Ends::W(a, _) => Key::W(*a),
                Ends::B(pair) => pair.0.clone_key(),
            },
        }
    }

    fn before_at(&self, k: &Key, i: usize) -> (r: bool)
        requires i < self@.len(),
        ensures r == bytes_lt(k@, self@[i as int]),
    {
        match self {
            Self::Packed(keys) => keys.before_at(k, i),
            Self::Shared(v) => match &v[i] {
                Ends::W(a, _) => key_less(k, &Key::W(*a)),
                Ends::B(pair) => key_less(k, &pair.0),
            },
        }
    }

    /// The upper bound when upper, otherwise the lower bound.
    fn partition(&self, lo: usize, hi: usize, k: &Key, upper: bool) -> (r: usize)
        requires lo <= hi <= self@.len(), keys_strict_in(self@, lo as int, hi as int),
        ensures
            lo <= r <= hi,
            forall|i: int| lo <= i < r ==> (if upper { !bytes_lt(k@, #[trigger] self@[i]) }
                else { bytes_lt(#[trigger] self@[i], k@) }),
            forall|i: int| r <= i < hi ==> (if upper { bytes_lt(k@, #[trigger] self@[i]) }
                else { !bytes_lt(#[trigger] self@[i], k@) }),
    {
        let v = match self {
            Self::Packed(keys) => return if upper { keys.upper_bound(lo, hi, k) } else { span_end(keys, lo, hi, k) },
            Self::Shared(v) => v,
        };
        let mut a = lo;
        let mut b = hi;
        while a < b
            invariant
                lo <= a <= b <= hi <= self@.len(),
                self@ == v@.map_values(|e: Ends| e.first()),
                keys_strict_in(self@, lo as int, hi as int),
                forall|i: int| lo <= i < a ==> (if upper { !bytes_lt(k@, #[trigger] self@[i]) }
                    else { bytes_lt(#[trigger] self@[i], k@) }),
                forall|i: int| b <= i < hi ==> (if upper { bytes_lt(k@, #[trigger] self@[i]) }
                    else { !bytes_lt(#[trigger] self@[i], k@) }),
            decreases b - a,
        {
            // As in span_end, try the next child first for narrow
            // ranges. Probe the midpoint on every subsequent step.
            let m = if !upper && a == lo && b == hi && b - a > 1 {
                a + 1
            } else {
                a + (b - a) / 2
            };
            let left = if upper { !self.before_at(k, m) } else {
                match &v[m] {
                    Ends::W(x, _) => key_less(&Key::W(*x), k),
                    Ends::B(pair) => key_less(&pair.0, k),
                }
            };
            assert(self@[m as int] == v@[m as int].first());
            if left {
                assert forall|i: int| lo <= i < m + 1 implies (if upper { !bytes_lt(k@, #[trigger] self@[i]) }
                    else { bytes_lt(#[trigger] self@[i], k@) }) by {
                    if i < m { assert(bytes_lt(self@[i], self@[m as int])); }
                }
                a = m + 1;
            } else {
                assert forall|i: int| m <= i < hi implies (if upper { bytes_lt(k@, #[trigger] self@[i]) }
                    else { !bytes_lt(#[trigger] self@[i], k@) }) by {
                    if m < i { assert(bytes_lt(self@[m as int], self@[i])); }
                }
                b = m;
            }
        }
        a
    }

    fn pushed<R>(self, n: &Node<R>, Ghost(sch): Ghost<Seq<ColType>>, Ghost(h): Ghost<nat>) -> (m: Self)
        requires node_good(*n, sch, h),
        ensures m@ == self@.push(node_first(*n)),
    {
        match self {
            Self::Packed(k) => Self::Packed(k.pushed_ref(first_ref(n, Ghost(sch), Ghost(h)))),
            Self::Shared(mut v) => {
                let e = first_ends(n, Ghost(sch), Ghost(h));
                v.push(e);
                let m = Self::Shared(v);
                assert(m@ =~= self@.push(node_first(*n)));
                m
            },
        }
    }
}

/// Follow the resident left spine. No page fetch or byte copies.
fn first_ends<R>(n: &Node<R>, Ghost(sch): Ghost<Seq<ColType>>, Ghost(h): Ghost<nat>) -> (e: Ends)
    requires node_good(*n, sch, h),
    ensures e.first() == node_first(*n),
    decreases h,
{
    match n {
        Node::Leaf(l) => l.shared_ends(),
        Node::Inner(x) => {
            proof {
                use_type_invariant(&**x);
                lemma_kids(x.kids@, x.sch@, (x.ht@ - 1) as nat);
            }
            first_ends(&x.kids[0], Ghost(sch), Ghost((h - 1) as nat))
        },
    }
}

spec fn page_count<R>(n: Node<R>) -> usize {
    match n {
        Node::Leaf(_) => 1,
        Node::Inner(x) => x.leaves,
    }
}

spec fn page_sum<R>(kids: Seq<Node<R>>) -> usize
    decreases kids.len(),
{
    if kids.len() == 0 { 0 }
    else { page_sum(kids.drop_last()).saturating_add(page_count(kids.last())) }
}

fn node_pages<R>(n: &Node<R>) -> (count: usize)
    ensures count == page_count(*n),
{
    match n {
        Node::Leaf(_) => 1,
        Node::Inner(x) => x.leaves,
    }
}

spec fn node_ents<R>(n: Node<R>) -> Seq<Entry> {
    match n {
        Node::Leaf(l) => l.entries(),
        Node::Inner(x) => x.ents@,
    }
}

pub open spec fn capped_rows(n: nat) -> usize {
    if n <= usize::MAX { n as usize } else { usize::MAX }
}

fn node_rows<R>(n: &Node<R>) -> (rows: usize)
    ensures
        rows == capped_rows(node_ents(*n).len()),
{
    match n {
        Node::Leaf(l) => l.len(),
        Node::Inner(x) => {
            proof { use_type_invariant(&**x); }
            x.rows
        },
    }
}

spec fn node_schema<R>(n: Node<R>) -> Seq<ColType> {
    match n {
        Node::Leaf(l) => l.schema(),
        Node::Inner(x) => x.sch@,
    }
}

spec fn node_height<R>(n: Node<R>) -> nat {
    match n {
        Node::Leaf(_) => 0,
        Node::Inner(x) => x.ht@,
    }
}

spec fn node_first<R>(n: Node<R>) -> Seq<u8> {
    node_ents(n)[0].0
}

spec fn node_last<R>(n: Node<R>) -> Seq<u8> {
    node_ents(n).last().0
}

/// A non-empty, sorted, schema-conforming subtree of height `h`.
spec fn node_good<R>(n: Node<R>, sch: Seq<ColType>, h: nat) -> bool {
    &&& node_ents(n).len() > 0
    &&& keys_sorted(node_ents(n))
    &&& entries_fit(node_ents(n), sch)
    &&& node_schema(n) == sch
    &&& node_height(n) == h
    &&& (n is Leaf <==> h == 0)
}

/// A key-ordered run of good sibling subtrees of height `h`.
spec fn kids_ok<R>(s: Seq<Node<R>>, sch: Seq<ColType>, h: nat) -> bool {
    &&& forall|i: int| 0 <= i < s.len() ==> node_good(#[trigger] s[i], sch, h)
    &&& forall|i: int|
        #![trigger node_last(s[i])]
        0 <= i < s.len() - 1 ==> bytes_lt(node_last(s[i]), node_first(s[i + 1]))
}

spec fn node_fn<R>() -> spec_fn(Node<R>) -> Seq<Entry> {
    |n: Node<R>| node_ents(n)
}

/// The rows of a run of subtrees.
spec fn nodes_cat<R>(s: Seq<Node<R>>) -> Seq<Entry> {
    cat(s, node_fn::<R>())
}

impl<R> Inner<R> {
    spec fn inv(&self) -> bool {
        &&& self.kids@.len() >= 1
        &&& self.mins@.len() == self.kids@.len()
        &&& self.ht@ >= 1
        &&& kids_ok(self.kids@, self.sch@, (self.ht@ - 1) as nat)
        &&& forall|i: int|
            0 <= i < self.kids@.len() ==> #[trigger] self.mins@[i] == node_first(self.kids@[i])
        &&& self.ents@ == nodes_cat(self.kids@)
        &&& self.rows == capped_rows(self.ents@.len())
        &&& self.leaves == page_sum(self.kids@)
    }

    #[verifier::type_invariant]
    spec fn type_inv(&self) -> bool {
        self.inv()
    }

    /// The separators are strictly increasing.
    proof fn lemma_mins(&self)
        requires
            self.inv(),
        ensures
            keys_strict_in(self.mins@, 0, self.mins@.len() as int),
    {
        let kids = self.kids@;
        let hk = (self.ht@ - 1) as nat;
        assert forall|i: int, j: int| 0 <= i < j < self.mins@.len() implies bytes_lt(
            #[trigger] self.mins@[i],
            #[trigger] self.mins@[j],
        ) by {
            lemma_kids_order(kids, self.sch@, hk, i, j);
            lemma_node(kids[i], self.sch@, hk);
        }
    }
}

// ---------------------------------------------------------------------------
// Node lemmas
// ---------------------------------------------------------------------------
proof fn lemma_node<R>(n: Node<R>, sch: Seq<ColType>, h: nat)
    requires
        node_good(n, sch, h),
    ensures
        !bytes_lt(node_last(n), node_first(n)),
        keys_in(node_ents(n), node_first(n), Some(node_last(n).push(0))),
{
    let e = node_ents(n);
    lemma_sorted_keys_in(e);
    if e.len() > 1 {
        assert(bytes_lt(e[0].0, e[e.len() - 1].0));
    }
}

proof fn lemma_kids_sub<R>(s: Seq<Node<R>>, sch: Seq<ColType>, h: nat, a: int, b: int)
    requires
        kids_ok(s, sch, h),
        0 <= a <= b <= s.len(),
    ensures
        kids_ok(s.subrange(a, b), sch, h),
{
    let t = s.subrange(a, b);
    assert forall|i: int| 0 <= i < t.len() implies node_good(#[trigger] t[i], sch, h) by {
        assert(t[i] == s[a + i]);
    }
    assert forall|i: int|
        #![trigger node_last(t[i])]
        0 <= i < t.len() - 1 implies bytes_lt(node_last(t[i]), node_first(t[i + 1])) by {
        assert(t[i] == s[a + i]);
        assert(t[i + 1] == s[a + i + 1]);
        assert(bytes_lt(node_last(s[a + i]), node_first(s[a + i + 1])));
    }
}

/// Basic facts about the rows of a run of subtrees.
proof fn lemma_kids<R>(s: Seq<Node<R>>, sch: Seq<ColType>, h: nat)
    requires
        kids_ok(s, sch, h),
    ensures
        keys_sorted(nodes_cat(s)),
        entries_fit(nodes_cat(s), sch),
        s.len() == 0 ==> nodes_cat(s) == Seq::<Entry>::empty(),
        s.len() > 0 ==> nodes_cat(s).len() > 0,
        s.len() > 0 ==> nodes_cat(s)[0].0 == node_first(s[0]),
        s.len() > 0 ==> nodes_cat(s).last().0 == node_last(s.last()),
        s.len() > 0 ==> keys_in(
            nodes_cat(s),
            node_first(s[0]),
            Some(node_last(s.last()).push(0)),
        ),
    decreases s.len(),
{
    if s.len() > 0 {
        let p = s.drop_last();
        assert(p =~= s.subrange(0, s.len() - 1));
        lemma_kids_sub(s, sch, h, 0, s.len() - 1);
        lemma_kids(p, sch, h);
        let a = nodes_cat(p);
        let x = s.last();
        let b = node_ents(x);
        assert(nodes_cat(s) == a + b);
        assert(node_good(s[s.len() - 1], sch, h));
        lemma_node(x, sch, h);
        if p.len() > 0 {
            assert(p.last() == s[s.len() - 2]);
            assert(p[0] == s[0]);
            assert(bytes_lt(node_last(s[s.len() - 2]), node_first(s[s.len() - 2 + 1])));
            let lo = node_first(s[0]);
            let hi = Some(node_last(x).push(0));
            assert(a[0].0 == node_first(s[0]));
            lemma_node(s[0], sch, h);
            lemma_kids_order(s, sch, h, 0, s.len() - 1);
            assert(bytes_lt(node_first(s[0]), node_first(x)));
            assert(bytes_lt(node_last(p.last()), node_last(x)));
            lemma_keys_in_weaken(
                a,
                node_first(p[0]),
                Some(node_last(p.last()).push(0)),
                kmin(),
                Some(node_first(x)),
            );
            lemma_keys_in_weaken(b, node_first(x), hi, node_first(x), kmax());
            lemma_sorted_add(a, b, node_first(x));
            lemma_fit_add(a, b, sch);
            lemma_keys_in_weaken(a, node_first(p[0]), Some(node_last(p.last()).push(0)), lo, hi);
            lemma_keys_in_weaken(b, node_first(x), hi, lo, hi);
            lemma_keys_in_add(a, b, lo, hi);
            assert((a + b)[0] == a[0]);
            assert((a + b).last() == b.last());
        } else {
            assert(a + b =~= b);
        }
    } else {
        lemma_cat_empty(node_fn::<R>());
    }
}

/// Siblings are ordered: every key of `s[i]` is below every key of `s[j]`.
proof fn lemma_kids_order<R>(s: Seq<Node<R>>, sch: Seq<ColType>, h: nat, i: int, j: int)
    requires
        kids_ok(s, sch, h),
        0 <= i < j < s.len(),
    ensures
        bytes_lt(node_last(s[i]), node_first(s[j])),
    decreases j - i,
{
    assert(bytes_lt(node_last(s[j - 1]), node_first(s[j - 1 + 1])));
    if i < j - 1 {
        lemma_kids_order(s, sch, h, i, j - 1);
        lemma_node(s[j - 1], sch, h);
    }
}

/// Concatenating two ordered runs.
proof fn lemma_kids_append<R>(a: Seq<Node<R>>, b: Seq<Node<R>>, sch: Seq<ColType>, h: nat)
    requires
        kids_ok(a, sch, h),
        kids_ok(b, sch, h),
        a.len() > 0 && b.len() > 0 ==> bytes_lt(node_last(a.last()), node_first(b[0])),
    ensures
        kids_ok(a + b, sch, h),
        nodes_cat(a + b) == nodes_cat(a) + nodes_cat(b),
{
    let s = a + b;
    assert forall|i: int| 0 <= i < s.len() implies node_good(#[trigger] s[i], sch, h) by {
        if i < a.len() {
            assert(s[i] == a[i]);
        } else {
            assert(s[i] == b[i - a.len()]);
        }
    }
    assert forall|i: int|
        #![trigger node_last(s[i])]
        0 <= i < s.len() - 1 implies bytes_lt(node_last(s[i]), node_first(s[i + 1])) by {
        if i < a.len() - 1 {
            assert(s[i] == a[i]);
            assert(s[i + 1] == a[i + 1]);
            assert(bytes_lt(node_last(a[i]), node_first(a[i + 1])));
        } else if i == a.len() - 1 {
            assert(s[i] == a.last());
            assert(s[i + 1] == b[0]);
        } else {
            assert(s[i] == b[i - a.len()]);
            assert(s[i + 1] == b[i - a.len() + 1]);
            assert(bytes_lt(node_last(b[i - a.len()]), node_first(b[i - a.len() + 1])));
        }
    }
    lemma_cat_add(a, b, node_fn::<R>());
}

/// The rows of `s[a..b]` lie in `[lo, hi)` when its end subtrees do.
proof fn lemma_kids_range_in<R>(
    s: Seq<Node<R>>,
    sch: Seq<ColType>,
    h: nat,
    a: int,
    b: int,
    lo: Seq<u8>,
    hi: Option<Seq<u8>>,
)
    requires
        kids_ok(s, sch, h),
        0 <= a <= b <= s.len(),
        a < b ==> !bytes_lt(node_first(s[a]), lo),
        a < b ==> below(node_last(s[b - 1]), hi),
    ensures
        keys_in(nodes_cat(s.subrange(a, b)), lo, hi),
{
    let t = s.subrange(a, b);
    lemma_kids_sub(s, sch, h, a, b);
    lemma_kids(t, sch, h);
    if a < b {
        assert(t[0] == s[a]);
        assert(t.last() == s[b - 1]);
        lemma_keys_in_weaken(
            nodes_cat(t),
            node_first(t[0]),
            Some(node_last(t.last()).push(0)),
            lo,
            hi,
        );
    }
}

/// A one-element run.
proof fn lemma_kids_one<R>(n: Node<R>, sch: Seq<ColType>, h: nat)
    requires
        node_good(n, sch, h),
    ensures
        kids_ok(seq![n], sch, h),
        nodes_cat(seq![n]) == node_ents(n),
{
    lemma_cat_one(n, node_fn::<R>());
}

/// Splitting the rows of an inner node around child `c`.
proof fn lemma_kids_around<R>(s: Seq<Node<R>>, sch: Seq<ColType>, h: nat, c: int)
    requires
        kids_ok(s, sch, h),
        0 <= c < s.len(),
    ensures
        nodes_cat(s) == nodes_cat(s.subrange(0, c)) + node_ents(s[c]) + nodes_cat(
            s.subrange(c + 1, s.len() as int),
        ),
        keys_in(nodes_cat(s.subrange(0, c)), kmin(), Some(node_first(s[c]))),
        keys_in(nodes_cat(s.subrange(c + 1, s.len() as int)), node_last(s[c]).push(0), kmax()),
{
    lemma_cat_split3(s, c, c + 1, node_fn::<R>());
    assert(s.subrange(c, c + 1) =~= seq![s[c]]);
    lemma_cat_one(s[c], node_fn::<R>());
    if c > 0 {
        lemma_kids_order(s, sch, h, c - 1, c);
    }
    lemma_kids_range_in(s, sch, h, 0, c, kmin(), Some(node_first(s[c])));
    if c + 1 < s.len() {
        lemma_kids_order(s, sch, h, c, c + 1);
        lemma_node(s[s.len() - 1], sch, h);
    }
    lemma_kids_range_in(s, sch, h, c + 1, s.len() as int, node_last(s[c]).push(0), kmax());
}

// ---------------------------------------------------------------------------
// Small node helpers
// ---------------------------------------------------------------------------
fn clone_node<R>(n: &Node<R>) -> (r: Node<R>)
    ensures
        r == *n,
{
    match n {
        Node::Leaf(l) => Node::Leaf(l.share()),
        Node::Inner(x) => Node::Inner(x.clone()),
    }
}

/// O(1): the smallest key of a subtree, borrowed.
fn first_ref<'a, R>(n: &'a Node<R>, Ghost(sch): Ghost<Seq<ColType>>, Ghost(h): Ghost<nat>) -> (k: KeyRef<'a>)
    requires
        node_good(*n, sch, h),
    ensures
        k@ == node_first(*n),
{
    match n {
        Node::Leaf(l) => l.first_ref(),
        Node::Inner(x) => {
            proof {
                use_type_invariant(&**x);
                lemma_kids(x.kids@, x.sch@, (x.ht@ - 1) as nat);
            }
            x.mins.at_ref(0)
        },
    }
}

/// O(height): the largest key of a subtree.
fn last_key<R>(n: &Node<R>, Ghost(sch): Ghost<Seq<ColType>>, Ghost(h): Ghost<nat>) -> (k: KeyHandle<'_>)
    requires
        node_good(*n, sch, h),
    ensures
        k.value()@ == node_last(*n),
    decreases h,
{
    match n {
        Node::Leaf(l) => l.last_handle(),
        Node::Inner(x) => {
            proof {
                use_type_invariant(&**x);
                lemma_kids(x.kids@, x.sch@, (x.ht@ - 1) as nat);
            }
            let m = x.kids.len();
            last_key(&x.kids[m - 1], Ghost(sch), Ghost((h - 1) as nat))
        },
    }
}

/// Merging a short leaf with a byte-full neighbour would only split
/// it again. Decide before either page has to be loaded.
fn should_combine<R>(left: &Node<R>, right: &Node<R>) -> bool {
    match (left, right) {
        (Node::Leaf(a), Node::Leaf(b)) =>
            (a.len() < LEAF_MIN || b.len() < LEAF_MIN)
                && a.payload().saturating_add(b.payload()) <= LEAF_PAYLOAD,
        (Node::Inner(a), Node::Inner(b)) =>
            a.kids.len() < NODE_MIN || b.kids.len() < NODE_MIN,
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// Point lookup and range scan
// ---------------------------------------------------------------------------
fn node_get<R, P: Pages<Page = R>>(
    pages: &P,
    n: &Node<R>,
    key: &Key,
    Ghost(sch): Ghost<Seq<ColType>>,
    Ghost(h): Ghost<nat>,
) -> (r: Result<Option<Vec<Value>>, StorageError>)
    requires
        node_good(*n, sch, h),
    ensures
        r matches Ok(v) ==> opt_row_view(v) == lookup(node_ents(*n), key@),
    decreases h,
{
    match n {
        Node::Leaf(lr) => {
            // The resident upper bound proves a miss even for an evicted
            // page. This is common while deriving index changes for appends.
            if lr.last_below(Some(key)) {
                proof {
                    let e = lr.entries();
                    assert(bytes_lt(e.last().0, key@));
                    assert forall|i: int| 0 <= i < e.len() implies (#[trigger] e[i]).0 != key@ by {
                        if i < e.len() - 1 {
                            assert(bytes_lt(e[i].0, e.last().0));
                        }
                    }
                    lemma_lookup_none(e, key@);
                }
                return Ok(None);
            }
            let l = pages.load(lr)?;
            let ks = l.keys();
            proof {
                l.lemma_wf();
            }
            let ghost e = l.entries();
            assert forall|i: int, j: int| 0 <= i < j < ks@.len() implies bytes_lt(
                #[trigger] ks@[i],
                #[trigger] ks@[j],
            ) by {
                assert(bytes_lt(e[i].0, e[j].0));
            }
            let i = ks.lower_bound(0, ks.len(), key);
            if i < ks.len() && ks.same_at(i, key) {
                proof {
                    lemma_lookup_sorted(e, i as int);
                }
                match l.row(i) {
                    Ok(row) => Ok(Some(row)),
                    Err(_) => Err(StorageError::OutOfMemory),
                }
            } else {
                proof {
                    assert forall|t: int| 0 <= t < e.len() implies (#[trigger] e[t]).0 != key@ by {
                        assert(e[t].0 == ks@[t]);
                        if t >= i {
                            assert(!bytes_lt(ks@[t], key@));
                            if t > i {
                                assert(bytes_lt(ks@[i as int], ks@[t]));
                            }
                            assert(!bytes_lt(ks@[i as int], key@));
                            assert(ks@[i as int] != key@);
                            assert(bytes_lt(key@, ks@[i as int]));
                        }
                    }
                    lemma_lookup_none(e, key@);
                }
                Ok(None)
            }
        },
        Node::Inner(x) => {
            proof {
                use_type_invariant(&**x);
            }
            let ghost kids = x.kids@;
            let ghost hk = (h - 1) as nat;
            let mins = &x.mins;
            proof {
                x.lemma_mins();
            }
            let u = mins.partition(0, mins.len(), key, true);
            if u == 0 {
                proof {
                    lemma_kids(kids, sch, hk);
                    assert(bytes_lt(key@, mins@[0]));
                    assert forall|t: int| 0 <= t < x.ents@.len() implies (#[trigger] x.ents@[t]).0
                        != key@ by {
                        assert(key_in(x.ents@[t].0, node_first(kids[0]), Some(node_last(kids.last()).push(0))));
                    }
                    lemma_lookup_none(x.ents@, key@);
                }
                return Ok(None);
            }
            let c = u - 1;
            proof {
                lemma_kids_around(kids, sch, hk, c as int);
                assert(x.mins@[c as int] == node_first(kids[c as int]));
                assert(!bytes_lt(key@, mins@[c as int]));
                lemma_keys_in_weaken(
                    nodes_cat(kids.subrange(0, c as int)),
                    kmin(),
                    Some(node_first(kids[c as int])),
                    kmin(),
                    Some(key@),
                );
                if c + 1 < kids.len() {
                    assert(x.mins@[c + 1] == node_first(kids[c + 1]));
                    assert(bytes_lt(key@, mins@[c + 1]));
                    lemma_kids_range_in(
                        kids,
                        sch,
                        hk,
                        c + 1,
                        kids.len() as int,
                        key@.push(0),
                        kmax(),
                    );
                } else {
                    assert(kids.subrange(c + 1, kids.len() as int) =~= Seq::<Node<R>>::empty());
                    lemma_cat_empty(node_fn::<R>());
                }
                lemma_lookup_mid(
                    nodes_cat(kids.subrange(0, c as int)),
                    node_ents(kids[c as int]),
                    nodes_cat(kids.subrange(c + 1, kids.len() as int)),
                    key@,
                );
            }
            node_get(pages, &x.kids[c], key, Ghost(sch), Ghost(hk))
        },
    }
}

/// The view of an optional borrowed upper bound.
pub open spec fn hi_view(hi: Option<&Key>) -> Option<Seq<u8>> {
    match hi {
        Some(h) => Some(h@),
        None => None,
    }
}

/// Find the exclusive end of a span, given its first candidate. Probe the
/// next key first. For a point lookup at most one candidate then remains,
/// including when the searched key is absent. Longer spans skip both
/// candidates and continue with the usual binary search.
#[inline]
fn span_end(keys: &Keys, start: usize, end: usize, hi: &Key) -> (r: usize)
    requires
        start <= end <= keys@.len(),
        keys_strict_in(keys@, start as int, end as int),
    ensures
        start <= r <= end,
        forall|i: int| start <= i < r ==> bytes_lt(#[trigger] keys@[i], hi@),
        forall|i: int| r <= i < end ==> !bytes_lt(#[trigger] keys@[i], hi@),
{
    if end - start < 2 {
        return keys.lower_bound(start, end, hi);
    }
    let m = start + 1;
    let before = match (keys.at_ref(m), hi) {
        (KeyRef::W(w), Key::W(h)) => {
            proof {
                lemma_word_order(w, *h);
            }
            w < *h
        },
        (KeyRef::B(b), Key::B(h)) => bytes_less(b, h.as_slice()),
        // Avoid allocating a converted key for a speculative comparison.
        _ => return keys.lower_bound(start, end, hi),
    };
    assert(before == bytes_lt(keys@[m as int], hi@));
    if before {
        assert forall|i: int| start <= i < m + 1 implies bytes_lt(#[trigger] keys@[i], hi@) by {
            if i < m {
                assert(bytes_lt(keys@[i], keys@[m as int]));
            }
        }
        keys.lower_bound(m + 1, end, hi)
    } else {
        assert forall|i: int| m <= i < end implies !bytes_lt(#[trigger] keys@[i], hi@) by {
            if i > m {
                assert(bytes_lt(keys@[m as int], keys@[i]));
            }
        }
        keys.lower_bound(start, m, hi)
    }
}

/// The rows of leaf `l` in `[lo, hi)`: `l.entries()[s..t]`. A side of the
/// leaf already in range (by the first and last keys `lr` holds) needs no
/// search, so a scan reads the keys of at most the two leaves at the ends of
/// its range.
fn leaf_span<R>(lr: &LeafRef<R>, l: &Leaf, lo: &Key, hi: Option<&Key>) -> (r: (usize, usize))
    requires
        l.entries() == lr.entries(),
    ensures
        r.0 <= r.1 <= l.entries().len(),
        entries_in_range(l.entries(), lo@, hi_view(hi)) == l.entries().subrange(
            r.0 as int,
            r.1 as int,
        ),
{
    let ks = l.keys();
    proof {
        l.lemma_wf();
    }
    let ghost e = l.entries();
    let nk = lr.len();
    let first_in = !lr.first_less(lo);
    let last_in = lr.last_below(hi);
    let s = if first_in {
        0
    } else {
        ks.lower_bound(0, nk, lo)
    };
    let t = if last_in {
        nk
    } else {
        match hi {
            Some(hk) => span_end(ks, s, nk, hk),
            None => nk,
        }
    };
    proof {
        assert(hi_view(hi) == (match hi {
            Some(hk) => Some(hk@),
            None => None::<Seq<u8>>,
        }));
        assert forall|i: int| 0 <= i < s implies bytes_lt((#[trigger] e[i]).0, lo@) by {
            assert(e[i].0 == ks@[i]);
        }
        assert forall|i: int| s <= i < t implies in_range(#[trigger] e[i], lo@, hi_view(hi)) by {
            assert(e[i].0 == ks@[i]);
            if first_in && i > 0 {
                assert(bytes_lt(e[0].0, e[i].0));
            }
            if last_in && i < nk - 1 {
                assert(bytes_lt(e[i].0, e[nk - 1].0));
            }
        }
        assert forall|i: int| t <= i < e.len() implies !below((#[trigger] e[i]).0, hi_view(hi)) by {
            assert(e[i].0 == ks@[i]);
        }
        lemma_range_sorted(e, s as int, t as int, lo@, hi_view(hi));
    }
    (s, t)
}

/// The children `c0..c1` of `x` that can hold keys in `[lo, hi)`: `c0` is
/// the last child starting at or before `lo`, `c1` the first starting at or
/// after `hi`.
fn kid_span<R>(x: &Inner<R>, lo: &Key, hi: Option<&Key>) -> (r: (usize, usize))
    ensures
        r.0 <= r.1 <= x.kids@.len(),
        forall|j: int| r.0 < j < r.1 ==> bytes_lt(lo@, #[trigger] x.mins@[j]),
        entries_in_range(x.ents@, lo@, hi_view(hi)) == entries_in_range(
            nodes_cat(x.kids@.subrange(r.0 as int, r.1 as int)),
            lo@,
            hi_view(hi),
        ),
{
    proof {
        use_type_invariant(x);
        x.lemma_mins();
    }
    let ghost kids = x.kids@;
    let ghost sch = x.sch@;
    let ghost hk = (x.ht@ - 1) as nat;
    let mins = &x.mins;
    let m = x.kids.len();
    let u = mins.partition(0, m, lo, true);
    let c0 = if u == 0 {
        0
    } else {
        u - 1
    };
    let c1 = match hi {
        Some(hb) => mins.partition(c0, m, hb, false),
        None => m,
    };
    proof {
        lemma_cat_split3(kids, c0 as int, c1 as int, node_fn::<R>());
        lemma_cat_empty(node_fn::<R>());
        if c0 > 0 {
            lemma_kids_order(kids, sch, hk, c0 - 1, c0 as int);
            assert(x.mins@[c0 as int] == node_first(kids[c0 as int]));
            assert(!bytes_lt(lo@, mins@[c0 as int]));
        }
        lemma_kids_range_in(kids, sch, hk, 0, c0 as int, kmin(), Some(lo@));
        let q = nodes_cat(kids.subrange(c1 as int, m as int));
        match hi {
            Some(hb) => {
                if c1 < m {
                    assert(x.mins@[c1 as int] == node_first(kids[c1 as int]));
                    assert(!bytes_lt(mins@[c1 as int], hb@));
                }
                lemma_kids_range_in(kids, sch, hk, c1 as int, m as int, hb@, kmax());
                assert forall|i: int| 0 <= i < q.len() implies !below(
                    (#[trigger] q[i]).0,
                    hi_view(hi),
                ) by {
                    assert(key_in(q[i].0, hb@, kmax()));
                }
            },
            None => {
                assert(kids.subrange(c1 as int, m as int) =~= Seq::<Node<R>>::empty());
            },
        }
        lemma_range_mid(
            nodes_cat(kids.subrange(0, c0 as int)),
            nodes_cat(kids.subrange(c0 as int, c1 as int)),
            q,
            lo@,
            hi_view(hi),
        );
    }
    (c0, c1)
}

fn scan_node<R, P: Pages<Page = R>, A: Allocator>(
    pages: &P,
    n: &Node<R>,
    lo: &Key,
    hi: Option<&Key>,
    out: &mut Vec<LeafSlice, A>,
    Ghost(sch): Ghost<Seq<ColType>>,
    Ghost(h): Ghost<nat>,
) -> (r: Result<(), StorageError>)
    requires
        node_good(*n, sch, h),
        forall|i: int| 0 <= i < old(out)@.len() ==> (#[trigger] old(out)@[i]).wf(),
        forall|i: int| 0 <= i < old(out)@.len() ==> (#[trigger] old(out)@[i]).leaf.schema() == sch,
    ensures
        r is Ok ==> {
            &&& forall|i: int| 0 <= i < final(out)@.len() ==> (#[trigger] final(out)@[i]).wf()
            &&& forall|i: int|
                0 <= i < final(out)@.len() ==> (#[trigger] final(out)@[i]).leaf.schema() == sch
            &&& slices_entries(final(out)@) == slices_entries(old(out)@) + entries_in_range(
                node_ents(*n),
                lo@,
                hi_view(hi),
            )
        },
    decreases h,
{
    match n {
        Node::Leaf(lr) => {
            let l = pages.load(lr)?;
            let ghost e = l.entries();
            let (s, t) = leaf_span(lr, &l, lo, hi);
            if s < t {
                let ghost old_out = out@;
                if try_push(out, LeafSlice { leaf: l, start: s, end: t }).is_err() {
                    return Err(StorageError::OutOfMemory);
                }
                proof {
                    assert(out@.drop_last() =~= old_out);
                }
            } else {
                assert(e.subrange(s as int, t as int) =~= Seq::<Entry>::empty());
                assert(slices_entries(out@) + Seq::<Entry>::empty() =~= slices_entries(out@));
            }
        },
        Node::Inner(x) => {
            proof {
                use_type_invariant(&**x);
            }
            let ghost kids = x.kids@;
            let ghost hk = (h - 1) as nat;
            let ghost old_out = out@;
            let ghost m = kids.len();
            let (c0, c1) = kid_span(x, lo, hi);
            proof {
                lemma_cat_empty(node_fn::<R>());
                assert(kids.subrange(c0 as int, c0 as int) =~= Seq::<Node<R>>::empty());
                lemma_range_none(Seq::<Entry>::empty(), lo@, hi_view(hi));
                assert(slices_entries(old_out) + Seq::<Entry>::empty() =~= slices_entries(old_out));
            }
            let mut c = c0;
            while c < c1
                invariant
                    c0 <= c <= c1 <= m,
                    m == kids.len(),
                    kids == x.kids@,
                    kids_ok(kids, sch, hk),
                    hk + 1 == h,
                    forall|i: int| 0 <= i < out@.len() ==> (#[trigger] out@[i]).wf(),
                    forall|i: int| 0 <= i < out@.len() ==> (#[trigger] out@[i]).leaf.schema() == sch,
                    slices_entries(out@) == slices_entries(old_out) + entries_in_range(
                        nodes_cat(kids.subrange(c0 as int, c as int)),
                        lo@,
                        hi_view(hi),
                    ),
                decreases c1 - c,
            {
                let ghost before = out@;
                match scan_node(pages, &x.kids[c], lo, hi, out, Ghost(sch), Ghost(hk)) {
                    Ok(()) => {},
                    Err(e) => return Err(e),
                }
                proof {
                    lemma_cat_range_step(kids, c0 as int, c as int, node_fn::<R>());
                    lemma_range_add(
                        nodes_cat(kids.subrange(c0 as int, c as int)),
                        node_ents(kids[c as int]),
                        lo@,
                        hi_view(hi),
                    );
                    assert(slices_entries(out@) =~= slices_entries(old_out) + entries_in_range(
                        nodes_cat(kids.subrange(c0 as int, c + 1)),
                        lo@,
                        hi_view(hi),
                    ));
                }
                c += 1;
            }
        },
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Leaf building
// ---------------------------------------------------------------------------
/// The rows of piece `p` from relative offset `off` on.
spec fn piece_rest(p: Piece, off: int) -> Seq<Entry> {
    match p {
        Piece::Run(l, s, e) => l.entries().subrange(s + off, e as int),
        Piece::Put(k, r) => seq![(k@, r.deep_view())],
    }
}

spec fn piece_off_ok(p: Piece, off: int) -> bool {
    match p {
        Piece::Run(l, s, e) => 0 <= off && s + off <= e,
        Piece::Put(k, r) => off == 0,
    }
}

proof fn lemma_plan_unfold<'a>(ps: Seq<Piece<'a>>, i: int)
    requires
        0 <= i <= ps.len(),
    ensures
        i < ps.len() ==> plan_ents(ps.subrange(i, ps.len() as int)) == piece_rest(ps[i], 0)
            + plan_ents(ps.subrange(i + 1, ps.len() as int)),
        i == ps.len() ==> plan_ents(ps.subrange(i, ps.len() as int)) == Seq::<Entry>::empty(),
{
    if i < ps.len() {
        let t = ps.subrange(i + 1, ps.len() as int);
        assert(ps.subrange(i, ps.len() as int) =~= seq![ps[i]] + t);
        lemma_cat_add(seq![ps[i]], t, piece_fn());
        lemma_cat_one(ps[i], piece_fn());
        match ps[i] {
            Piece::Run(l, s, e) => {
                assert(piece_rest(ps[i], 0) == piece_ents(ps[i]));
            },
            Piece::Put(k, r) => {},
        }
    } else {
        assert(ps.subrange(i, ps.len() as int) =~= Seq::<Piece<'a>>::empty());
        lemma_cat_empty(piece_fn::<'a>());
    }
}

fn chunk_target(rem: usize) -> (t: usize)
    ensures
        1 <= t <= LEAF_MAX,
{
    if rem == 0 {
        1
    } else if rem <= LEAF_MAX {
        rem
    } else {
        LEAF_TARGET
    }
}

/// Keep the unit of copy-on-write small for wide rows. This accounts
/// for key and column payload, not allocator or frame overhead. A single
/// row can exceed the target and must always make progress.
const LEAF_PAYLOAD: usize = 256 * 1024;

/// Inner nodes currently retain complete first keys and the handle
/// retains both endpoints. Extra cuts may promote at most one page
/// target worth of new minima per full inner node.
const ROUTING_KEY: usize = LEAF_PAYLOAD / NODE_MAX;

spec fn giant(rows: Seq<Entry>) -> bool {
    exists|j: int| 0 <= j < rows.len() && (#[trigger] rows[j]).0.len() > ROUTING_KEY
}

fn routing_key_fits(leaf: &Leaf, i: usize) -> (r: bool)
    requires i < leaf.entries().len(),
    ensures r == (leaf.entries()[i as int].0.len() <= ROUTING_KEY),
{
    let keys = leaf.keys();
    assert(keys@[i as int] == leaf.entries()[i as int].0);
    match keys.at_ref(i) {
        KeyRef::W(_w) => { proof { lemma_be_len(8, _w as nat); } true },
        KeyRef::B(s) => s.len() <= ROUTING_KEY,
    }
}

/// Guard the entire row-count candidate. Checking just the two
/// proposed endpoints is insufficient: deletes can expose interior
/// keys later and make them permanent routing data.
fn contains_giant(leaf: &Leaf) -> (r: bool)
    ensures r == giant(leaf.entries()),
{
    let n = leaf.len();
    let mut i = 0;
    while i < n
        invariant
            i <= n == leaf.entries().len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] leaf.entries()[j]).0.len() <= ROUTING_KEY,
        decreases n - i,
    {
        if !routing_key_fits(leaf, i) {
            assert(giant(leaf.entries()));
            return true;
        }
        i += 1;
    }
    false
}

fn store_leaf<R, P: Pages<Page = R>>(
    pages: &P, out: &mut Vec<Node<R>>, Ghost(sch): Ghost<Seq<ColType>>, leaf: Leaf, bytes: usize,
) -> (r: Result<(), StorageError>)
    requires
        kids_ok(old(out)@, sch, 0),
        leaf.schema() == sch,
        leaf.entries().len() > 0,
        bytes <= LEAF_PAYLOAD || leaf.entries().len() == 1 || giant(leaf.entries()),
        keys_sorted(nodes_cat(old(out)@) + leaf.entries()),
    ensures
        r is Ok ==> kids_ok(final(out)@, sch, 0),
        r is Ok ==> nodes_cat(final(out)@) == nodes_cat(old(out)@) + leaf.entries(),
{
    let ghost cc = leaf.entries();
    let ghost dd = nodes_cat(out@);
    proof { leaf.lemma_wf(); lemma_sorted_add_rev(dd, cc); }
    let n = leaf.len();
    let first = leaf.key(0);
    let last = leaf.key(n - 1);
    let ghost le = leaf.entries();
    let page = pages.store(Arc::new(leaf))?;
    let node = Node::Leaf(LeafRef::new(page, first, last, n, bytes, Ghost(le), Ghost(sch)));
    proof {
        lemma_kids(out@, sch, 0);
        lemma_kids_one(node, sch, 0);
        if out@.len() > 0 {
            assert(key_in(dd[dd.len() - 1].0, kmin(), Some(cc[0].0)));
        }
        lemma_kids_append(out@, seq![node], sch, 0);
        assert(out@.push(node) =~= out@ + seq![node]);
    }
    out.push(node);
    Ok(())
}

/// Split a wide candidate before publishing any handle. Only this
/// slow path searches offsets. The first row always fits by itself.
#[inline(never)]
fn split_wide<R, P: Pages<Page = R>>(
    pages: &P, out: &mut Vec<Node<R>>, sch: &[ColType], leaf: &Leaf,
) -> (r: Result<(), StorageError>)
    requires
        kids_ok(old(out)@, sch@, 0),
        leaf.schema() == sch@,
        keys_sorted(nodes_cat(old(out)@) + leaf.entries()),
    ensures
        r is Ok ==> kids_ok(final(out)@, sch@, 0),
        r is Ok ==> nodes_cat(final(out)@) == nodes_cat(old(out)@) + leaf.entries(),
{
    let ghost dd = nodes_cat(out@);
    let ghost le = leaf.entries();
    let n = leaf.len();
    let mut start = 0usize;
    let mut run = Vec::new();
    assert(dd + le.take(0) =~= dd);
    while start < n
        invariant
            start <= n == le.len(), le == leaf.entries(), leaf.schema() == sch@,
            dd == nodes_cat(old(out)@),
            keys_sorted(dd + le),
            kids_ok(out@, sch@, 0),
            nodes_cat(out@) == dd + le.take(start as int),
        decreases n - start,
    {
        let mut end = start + 1;
        let mut hi = n;
        while end < hi
            invariant start < end <= hi <= n == leaf.entries().len(),
                end == start + 1 || leaf.range_payload(start, end) <= LEAF_PAYLOAD,
            decreases hi - end,
        {
            let mid = hi - (hi - end) / 2;
            if leaf.payload(start, mid) <= LEAF_PAYLOAD { end = mid; }
            else { hi = mid - 1; }
        }
        run.clear();
        let piece = Piece::Run(leaf, start, end);
        run.push(piece);
        proof {
            assert(run@ =~= seq![piece]);
            lemma_cat_one(piece, piece_fn());
            assert(plan_ents(run@) == le.subrange(start as int, end as int));
            assert forall|i: int| 0 <= i < run@.len() implies
                piece_ok(#[trigger] run@[i], sch@) by { assert(i == 0); }
            assert(dd + le.take(end as int) + le.skip(end as int) =~= dd + le);
            lemma_sorted_add_rev(dd + le.take(end as int), le.skip(end as int));
            assert(nodes_cat(out@) + plan_ents(run@) =~= dd + le.take(end as int));
            lemma_sorted_add_rev(nodes_cat(out@), plan_ents(run@));
        }
        let part = Leaf::from_pieces(sch, run.as_slice());
        let bytes = leaf.payload(start, end);
        store_leaf(pages, out, Ghost(sch@), part, bytes)?;
        start = end;
    }
    assert(le.take(n as int) =~= le);
    Ok(())
}

fn publish<R, P: Pages<Page = R>>(
    pages: &P, out: &mut Vec<Node<R>>, sch: &[ColType], leaf: Leaf,
) -> (r: Result<(), StorageError>)
    requires
        kids_ok(old(out)@, sch@, 0),
        leaf.schema() == sch@,
        leaf.entries().len() > 0,
        keys_sorted(nodes_cat(old(out)@) + leaf.entries()),
    ensures
        r is Ok ==> kids_ok(final(out)@, sch@, 0),
        r is Ok ==> nodes_cat(final(out)@) == nodes_cat(old(out)@) + leaf.entries(),
{
    let n = leaf.len();
    let bytes = leaf.payload(0, n);
    if bytes > LEAF_PAYLOAD && n > 1 && !contains_giant(&leaf) {
        split_wide(pages, out, sch, &leaf)
    } else {
        store_leaf(pages, out, Ghost(sch@), leaf, bytes)
    }
}

fn put_payload(k: &Key, row: &[Value]) -> (r: usize)
{
    let key = match k { Key::W(_) => 8, Key::B(b) => b.len() };
    let mut bytes = key.saturating_add(row.len().saturating_mul(9));
    let mut c = 0;
    while c < row.len()
        invariant c <= row.len(),
        decreases row.len() - c,
    {
        if let Value::Text(t) = &row[c] {
            bytes = bytes.saturating_add(t.len());
        }
        c += 1;
    }
    bytes
}

#[inline(never)]
fn split_puts<R, P: Pages<Page = R>>(
    pages: &P, out: &mut Vec<Node<R>>, sch: &[ColType], ps: &[Piece],
) -> (r: Result<(), StorageError>)
    requires
        kids_ok(old(out)@, sch@, 0),
        forall|j: int| 0 <= j < ps@.len() ==> piece_ok(#[trigger] ps@[j], sch@)
            && ps@[j] is Put && piece_ents(ps@[j])[0].0.len() <= ROUTING_KEY,
        keys_sorted(nodes_cat(old(out)@) + plan_ents(ps@)),
    ensures
        r is Ok ==> kids_ok(final(out)@, sch@, 0),
        r is Ok ==> nodes_cat(final(out)@) == nodes_cat(old(out)@) + plan_ents(ps@),
{
    let ghost dd = nodes_cat(out@);
    let ghost f = piece_fn();
    let mut i = 0;
    assert(ps@.skip(0) =~= ps@);
    while i < ps.len()
        invariant
            i <= ps.len(),
            kids_ok(out@, sch@, 0),
            forall|j: int| 0 <= j < ps@.len() ==> piece_ok(#[trigger] ps@[j], sch@) && ps@[j] is Put,
            keys_sorted(dd + plan_ents(ps@)),
            dd == nodes_cat(old(out)@),
            nodes_cat(out@) + plan_ents(ps@.skip(i as int)) == dd + plan_ents(ps@),
            f == piece_fn(),
        decreases ps.len() - i,
    {
        let mut end = i + 1;
        let mut bytes = match &ps[i] {
            Piece::Put(k, row) => put_payload(k, row.as_slice()),
            Piece::Run(..) => 0,
        };
        while end < ps.len()
            invariant i < end <= ps.len(),
            decreases ps.len() - end,
        {
            let add = match &ps[end] {
                Piece::Put(k, row) => put_payload(k, row.as_slice()),
                Piece::Run(..) => 0,
            };
            bytes = bytes.saturating_add(add);
            if bytes > LEAF_PAYLOAD { break; }
            end += 1;
        }
        let part = vstd::slice::slice_subrange(ps, i, end);
        proof {
            let rest = ps@.skip(end as int);
            let d = nodes_cat(out@);
            assert(ps@.skip(i as int) =~= part@ + rest);
            lemma_cat_add(part@, rest, f);
            assert(d + plan_ents(part@) + plan_ents(rest) =~= dd + plan_ents(ps@));
            lemma_sorted_add_rev(d + plan_ents(part@), plan_ents(rest));
            lemma_sorted_add_rev(d, plan_ents(part@));
            assert forall|j:int| 0 <= j < part@.len() implies piece_ok(#[trigger] part@[j], sch@) by {
                assert(part@[j] == ps@[i+j]);
            }
            assert(part@[0] == ps@[i as int]);
            assert(part@[0] is Put);
            assert(part@.subrange(0, part@.len() as int) =~= part@);
            lemma_plan_unfold(part@, 0);
        }
        publish(pages, out, sch, Leaf::from_pieces(sch, part))?;
        i = end;
    }
    proof {
        assert(ps@.skip(i as int) =~= Seq::empty());
        lemma_cat_empty(f);
        assert(nodes_cat(out@) + plan_ents(ps@.skip(i as int)) =~= nodes_cat(out@));
    }
    Ok(())
}

/// Materialize a candidate and append its pages to `out`.
fn flush<'a, R, P: Pages<Page = R>>(
    pages: &P,
    out: &mut Vec<Node<R>>,
    sch: &[ColType],
    cur: &Vec<Piece<'a>>,
    source: Option<&Leaf>,
    Ghost(rest): Ghost<Seq<Entry>>,
) -> (r: Result<(), StorageError>)
    requires
        kids_ok(old(out)@, sch@, 0),
        forall|t: int| 0 <= t < cur@.len() ==> piece_ok(#[trigger] cur@[t], sch@),
        source matches Some(old) ==> old.schema() == sch@,
        forall|t: int| 0 <= t < cur@.len() ==> piece_from(#[trigger] cur@[t], source),
        plan_ents(cur@).len() > 0,
        keys_sorted(nodes_cat(old(out)@) + plan_ents(cur@) + rest),
    ensures
        r is Ok ==> kids_ok(final(out)@, sch@, 0),
        r is Ok ==> nodes_cat(final(out)@) == nodes_cat(old(out)@) + plan_ents(cur@),
{
    let ghost cc = plan_ents(cur@);
    let ghost dd = nodes_cat(out@);
    proof {
        lemma_sorted_add_rev(dd + cc, rest);
        lemma_sorted_add_rev(dd, cc);
        lemma_plan_fit(cur@, sch@);
    }
    let limit = if source.is_none() && cur.len() > 1 { LEAF_PAYLOAD } else { usize::MAX };
    match Leaf::try_from_source(sch, cur.as_slice(), source, limit, ROUTING_KEY) {
        Some(leaf) => publish(pages, out, sch, leaf),
        None => split_puts(pages, out, sch, cur.as_slice()),
    }
}

/// Moving the next prefix from the unread plan to the current leaf
/// preserves the concatenation of completed, pending and unread rows.
proof fn lemma_move_rows(done: Seq<Entry>, cur: Seq<Entry>, taken: Seq<Entry>, rest: Seq<Entry>)
    ensures done + (cur + taken) + rest == done + cur + (taken + rest),
{
    assert(done + (cur + taken) + rest =~= done + cur + (taken + rest));
}

/// Cut a plan into non-empty leaves of at most `LEAF_MAX` rows (about
/// `LEAF_TARGET` rows each when the plan is larger than `LEAF_MAX`).
fn build_leaves<'a, R, P: Pages<Page = R>>(pages: &P, sch: &[ColType], ps: &[Piece<'a>], source: Option<&Leaf>) -> (r: Result<
    Vec<Node<R>>,
    StorageError,
>)
    requires
        forall|i: int| 0 <= i < ps@.len() ==> piece_ok(#[trigger] ps@[i], sch@),
        source matches Some(old) ==> old.schema() == sch@,
        forall|i: int| 0 <= i < ps@.len() ==> piece_from(#[trigger] ps@[i], source),
        keys_sorted(plan_ents(ps@)),
    ensures
        r matches Ok(r) ==> kids_ok(r@, sch@, 0),
        r matches Ok(r) ==> nodes_cat(r@) == plan_ents(ps@),
{
    let ghost pe = plan_ents(ps@);
    let np = ps.len();
    // Total row count (saturating; only used to size the chunks).
    let mut total: usize = 0;
    let mut q: usize = 0;
    while q < np
        invariant
            q <= np,
            np == ps@.len(),
        decreases np - q,
    {
        let len: usize = match &ps[q] {
            Piece::Run(_, s, e) => if *s <= *e {
                *e - *s
            } else {
                0
            },
            Piece::Put(_, _) => 1,
        };
        total = total.saturating_add(len);
        q += 1;
    }
    let mut out: Vec<Node<R>> = Vec::new();
    let mut cur: Vec<Piece<'a>> = Vec::new();
    let mut cur_n: usize = 0;
    let mut rem: usize = total;
    let mut target = chunk_target(rem);
    let mut i: usize = 0;
    let mut off: usize = 0;
    let ghost mut rest: Seq<Entry> = pe;
    proof {
        lemma_cat_empty(node_fn::<R>());
        lemma_cat_empty(piece_fn::<'a>());
        assert(ps@.subrange(0, np as int) =~= ps@);
        lemma_plan_unfold(ps@, 0);
        assert(Seq::<Entry>::empty() + Seq::<Entry>::empty() + pe =~= pe);
    }
    while i < np
        invariant
            np == ps@.len(),
            i <= np,
            forall|t: int| 0 <= t < ps@.len() ==> piece_ok(#[trigger] ps@[t], sch@),
            source matches Some(old) ==> old.schema() == sch@,
            forall|t: int| 0 <= t < ps@.len() ==> piece_from(#[trigger] ps@[t], source),
            forall|t: int| 0 <= t < cur@.len() ==> piece_from(#[trigger] cur@[t], source),
            keys_sorted(pe),
            pe == plan_ents(ps@),
            1 <= target <= LEAF_MAX,
            cur_n < target,
            cur_n == plan_ents(cur@).len(),
            forall|t: int| 0 <= t < cur@.len() ==> piece_ok(#[trigger] cur@[t], sch@),
            kids_ok(out@, sch@, 0),
            nodes_cat(out@) + plan_ents(cur@) + rest == pe,
            i < np ==> piece_off_ok(ps@[i as int], off as int),
            i < np ==> rest == piece_rest(ps@[i as int], off as int) + plan_ents(
                ps@.subrange(i + 1, np as int),
            ),
            i == np ==> rest == Seq::<Entry>::empty(),
        decreases rest.len() + (np - i),
    {
        let ghost c0 = plan_ents(cur@);
        let ghost cur0 = cur@;
        let ghost d0 = nodes_cat(out@);
        let ghost r0 = rest;
        let ghost i0 = i as int;
        let ghost tail = plan_ents(ps@.subrange(i + 1, np as int));
        match &ps[i] {
            Piece::Put(k, r) => {
                let ghost x = seq![((*k)@, r.deep_view())];
                cur.push(Piece::Put(*k, *r));
                cur_n += 1;
                i += 1;
                off = 0;
                proof {
                    lemma_cat_push(cur0, Piece::Put(*k, *r), piece_fn());
                    lemma_plan_unfold(ps@, i as int);
                    rest = tail;
                    lemma_move_rows(d0, c0, x, rest);
                }
            },
            Piece::Run(l, s, e) => {
                let st = *s + off;
                let avail = *e - st;
                let room = target - cur_n;
                let take = if avail < room {
                    avail
                } else {
                    room
                };
                let ghost le = l.entries();
                let ghost xs = le.subrange(st as int, st + take);
                let ghost ys = le.subrange(st + take, *e as int);
                proof {
                    assert(le.subrange(st as int, *e as int) =~= xs + ys);
                }
                if take > 0 {
                    let en = st + take;
                    cur.push(Piece::Run(*l, st, en));
                    cur_n += take;
                    proof {
                        lemma_cat_push(cur0, Piece::Run(*l, st, en), piece_fn());
                    }
                } else {
                    assert(xs =~= Seq::<Entry>::empty());
                    assert(c0 + xs =~= c0);
                }
                if take == avail {
                    i += 1;
                    off = 0;
                    proof {
                        lemma_plan_unfold(ps@, i as int);
                        rest = tail;
                        assert(ys =~= Seq::<Entry>::empty());
                    }
                } else {
                    off += take;
                    proof {
                        rest = ys + tail;
                    }
                }
                proof {
                    assert(plan_ents(cur@) == c0 + xs);
                    assert(r0 =~= xs + rest);
                    lemma_move_rows(d0, c0, xs, rest);
                }
            },
        }
        if cur_n == target {
            match flush(pages, &mut out, sch, &cur, source, Ghost(rest)) {
                Ok(()) => {},
                Err(e) => return Err(e),
            }
            cur.clear();
            cur_n = 0;
            rem = rem.saturating_sub(target);
            target = chunk_target(rem);
            proof {
                lemma_cat_empty(piece_fn::<'a>());
                assert(nodes_cat(out@) + plan_ents(cur@) + rest =~= pe);
            }
        }
    }
    if cur_n > 0 {
        match flush(pages, &mut out, sch, &cur, source, Ghost(rest)) {
            Ok(()) => {},
            Err(e) => return Err(e),
        }
        assert(nodes_cat(out@) =~= pe);
    } else {
        assert(plan_ents(cur@) =~= Seq::<Entry>::empty());
        assert(nodes_cat(out@) =~= pe);
    }
    Ok(out)
}

/// The plan that merges `ops[a..b]` into the rows of leaf `l`.
fn merge_plan<'a>(l: &'a Leaf, ops: &'a [KeyOp], a: usize, b: usize) -> (ps: Vec<Piece<'a>>)
    requires
        a <= b <= ops@.len(),
        ops_sorted(ops_view(ops@)),
        ops_fit(ops_view(ops@), l.schema()),
    ensures
        forall|i: int| 0 <= i < ps@.len() ==> piece_ok(#[trigger] ps@[i], l.schema()),
        forall|i: int| 0 <= i < ps@.len() ==> piece_from(#[trigger] ps@[i], Some(l)),
        plan_ents(ps@) == apply_ops(l.entries(), ops_view(ops@).subrange(a as int, b as int)),
{
    let ghost le = l.entries();
    let ghost o = ops_view(ops@);
    let ghost total = apply_ops(le, o.subrange(a as int, b as int));
    let ks = l.keys();
    let n = ks.len();
    proof {
        l.lemma_wf();
    }
    assert forall|x: int, y: int| 0 <= x < y < ks@.len() implies bytes_lt(
        #[trigger] ks@[x],
        #[trigger] ks@[y],
    ) by {
        assert(bytes_lt(le[x].0, le[y].0));
    }
    let mut ps: Vec<Piece<'a>> = Vec::new();
    let mut i: usize = 0;
    let mut j: usize = a;
    proof {
        lemma_cat_empty(piece_fn::<'a>());
        assert(le.subrange(0, n as int) =~= le);
        assert(Seq::<Entry>::empty() + total =~= total);
    }
    while j < b
        invariant
            a <= j <= b <= ops@.len(),
            i <= n,
            n == le.len(),
            ks@.len() == n,
            forall|t: int| 0 <= t < n ==> #[trigger] ks@[t] == le[t].0,
            forall|x: int, y: int|
                0 <= x < y < ks@.len() ==> bytes_lt(#[trigger] ks@[x], #[trigger] ks@[y]),
            o == ops_view(ops@),
            ops_sorted(o),
            ops_fit(o, l.schema()),
            le == l.entries(),
            total == apply_ops(le, o.subrange(a as int, b as int)),
            forall|t: int| 0 <= t < ps@.len() ==> piece_ok(#[trigger] ps@[t], l.schema()),
            forall|t: int| 0 <= t < ps@.len() ==> piece_from(#[trigger] ps@[t], Some(l)),
            plan_ents(ps@) + apply_ops(le.subrange(i as int, n as int), o.subrange(j as int, b as int))
                == total,
        decreases b - j,
    {
        let k = &ops[j].key;
        let i2 = ks.lower_bound(i, n, k);
        let ghost base = le.subrange(i as int, n as int);
        let ghost base2 = le.subrange(i2 as int, n as int);
        let ghost oo = o.subrange(j as int, b as int);
        let ghost oo2 = o.subrange(j + 1, b as int);
        let ghost ps0 = ps@;
        let ghost run = le.subrange(i as int, i2 as int);
        proof {
            assert(oo[0] == o[j as int]);
            assert(oo[0].0 == k@);
            assert forall|t: int| 0 <= t < i2 - i implies bytes_lt((#[trigger] base[t]).0, oo[0].0) by {
                assert(base[t] == le[i + t]);
                assert(bytes_lt(ks@[i + t], k@));
            }
            lemma_apply_run(base, oo, (i2 - i) as int);
            assert(base.subrange(0, (i2 - i) as int) =~= run);
            assert(base.subrange((i2 - i) as int, base.len() as int) =~= base2);
        }
        if i < i2 {
            ps.push(Piece::Run(l, i, i2));
            proof {
                lemma_cat_push(ps0, Piece::Run(l, i, i2), piece_fn());
            }
        } else {
            assert(run =~= Seq::<Entry>::empty());
            assert(plan_ents(ps0) + run =~= plan_ents(ps0));
        }
        proof {
            assert(plan_ents(ps@) == plan_ents(ps0) + run);
            assert(plan_ents(ps@) + apply_ops(base2, oo) =~= total);
        }
        let eq = i2 < n && ks.same_at(i2, k);
        let ghost ps1 = ps@;
        let ghost nb = if eq {
            le.subrange(i2 + 1, n as int)
        } else {
            base2
        };
        proof {
            assert(oo.drop_first() =~= oo2);
            if eq {
                assert(base2[0] == le[i2 as int]);
                lemma_apply_step_eq(base2, oo);
                assert(base2.drop_first() =~= nb);
            } else {
                if base2.len() > 0 {
                    assert(base2[0] == le[i2 as int]);
                    assert(!bytes_lt(ks@[i2 as int], k@));
                    assert(ks@[i2 as int] != k@);
                    assert(bytes_lt(k@, ks@[i2 as int]));
                }
                lemma_apply_step_op(base2, oo);
            }
            assert(apply_ops(base2, oo) == op_entries(oo[0]) + apply_ops(nb, oo2));
        }
        match &ops[j].row {
            Some(r) => {
                proof {
                    assert(o[j as int] == ops@[j as int]@);
                    assert(op_entries(oo[0]) == seq![(k@, r.deep_view())]);
                }
                ps.push(Piece::Put(k, r));
                proof {
                    lemma_cat_push(ps1, Piece::Put(k, r), piece_fn());
                    assert(row_fits(r.deep_view(), l.schema()));
                }
            },
            None => {
                proof {
                    assert(o[j as int] == ops@[j as int]@);
                    assert(op_entries(oo[0]) == Seq::<Entry>::empty());
                    assert(plan_ents(ps1) + Seq::<Entry>::empty() =~= plan_ents(ps1));
                }
            },
        }
        proof {
            assert(plan_ents(ps@) == plan_ents(ps1) + op_entries(oo[0]));
            assert(plan_ents(ps@) + apply_ops(nb, oo2) =~= total);
        }
        i = if eq {
            i2 + 1
        } else {
            i2
        };
        j += 1;
    }
    let ghost ps2 = ps@;
    let ghost tailr = le.subrange(i as int, n as int);
    proof {
        assert(o.subrange(j as int, b as int) =~= Seq::<OpV>::empty());
        assert(apply_ops(tailr, o.subrange(j as int, b as int)) == tailr);
    }
    if i < n {
        ps.push(Piece::Run(l, i, n));
        proof {
            lemma_cat_push(ps2, Piece::Run(l, i, n), piece_fn());
        }
    } else {
        assert(tailr =~= Seq::<Entry>::empty());
        assert(plan_ents(ps2) + tailr =~= plan_ents(ps2));
    }
    ps
}

// ---------------------------------------------------------------------------
// Grouping and rebalancing
// ---------------------------------------------------------------------------
/// A new inner node over clones of `kids[a..b]`.
fn make_inner<R>(
    kids: &Vec<Node<R>>,
    a: usize,
    b: usize,
    Ghost(sch): Ghost<Seq<ColType>>,
    Ghost(h): Ghost<nat>,
) -> (r: Node<R>)
    requires
        kids_ok(kids@, sch, h),
        a < b <= kids@.len(),
    ensures
        node_good(r, sch, h + 1),
        node_ents(r) == nodes_cat(kids@.subrange(a as int, b as int)),
{
    // Pack word and short byte directories. Share the endpoints when
    // the total key length exceeds the packed directory target.
    let mut w = true;
    let mut nb: usize = 0;
    let mut i = a;
    while i < b
        invariant
            a <= i <= b <= kids@.len(),
            kids_ok(kids@, sch, h),
        decreases b - i,
    {
        match first_ref(&kids[i], Ghost(sch), Ghost(h)) {
            KeyRef::W(_) => {
                nb = nb.saturating_add(8);
            },
            KeyRef::B(s) => {
                w = false;
                nb = nb.saturating_add(s.len());
            },
        }
        i += 1;
    }
    let mut mins = if nb > ROUTING_KEY && !w {
        Mins::Shared(Vec::with_capacity(b - a))
    } else {
        Mins::Packed(Keys::with_room(b - a, w, nb))
    };
    let mut ks: Vec<Node<R>> = Vec::with_capacity(b - a);
    let mut rows: usize = 0;
    let mut leaves: usize = 0;
    i = a;
    while i < b
        invariant
            a <= i <= b <= kids@.len(),
            kids_ok(kids@, sch, h),
            ks@ == kids@.subrange(a as int, i as int),
            mins@.len() == ks@.len(),
            rows == capped_rows(nodes_cat(ks@).len()),
            leaves == page_sum(ks@),
            forall|t: int| 0 <= t < ks@.len() ==> #[trigger] mins@[t] == node_first(ks@[t]),
        decreases b - i,
    {
        mins = mins.pushed(&kids[i], Ghost(sch), Ghost(h));
        let ghost prev = ks@;
        rows = rows.saturating_add(node_rows(&kids[i]));
        leaves = leaves.saturating_add(node_pages(&kids[i]));
        ks.push(clone_node(&kids[i]));
        proof {
            assert(ks@.drop_last() =~= prev);
            assert(ks@.last() == kids@[i as int]);
            lemma_cat_push(prev, kids@[i as int], node_fn::<R>());
            assert(ks@ =~= kids@.subrange(a as int, i + 1));
        }
        i += 1;
    }
    proof {
        lemma_kids_sub(kids@, sch, h, a as int, b as int);
        lemma_kids(ks@, sch, h);
        assert((h + 1 - 1) as nat == h);
    }
    let ghost e = nodes_cat(ks@);
    Node::Inner(
        Arc::new(Inner { mins, kids: ks, rows, leaves, ents: Ghost(e), sch: Ghost(sch), ht: Ghost(h + 1) }),
    )
}

/// Group a run of height-`h` subtrees into inner nodes of height `h + 1`
/// with at most `NODE_MAX` children each.
fn group<R>(kids: &Vec<Node<R>>, Ghost(sch): Ghost<Seq<ColType>>, Ghost(h): Ghost<nat>) -> (r: Vec<Node<R>>)
    requires
        kids_ok(kids@, sch, h),
    ensures
        kids_ok(r@, sch, h + 1),
        nodes_cat(r@) == nodes_cat(kids@),
        kids@.len() >= 2 ==> r@.len() < kids@.len(),
        kids@.len() >= 1 ==> r@.len() >= 1,
{
    let m = kids.len();
    let mut out: Vec<Node<R>> = Vec::new();
    let mut i: usize = 0;
    proof {
        lemma_cat_empty(node_fn::<R>());
        assert(kids@.subrange(0, 0) =~= Seq::<Node<R>>::empty());
    }
    while i < m
        invariant
            i <= m == kids@.len(),
            kids_ok(kids@, sch, h),
            kids_ok(out@, sch, h + 1),
            nodes_cat(out@) == nodes_cat(kids@.subrange(0, i as int)),
            i == 0 || i == m || m - i > NODE_TARGET,
            i == 0 ==> out@.len() == 0,
            i > 0 ==> out@.len() >= 1,
            m >= 2 && i > 0 ==> out@.len() < i,
            i > 0 ==> node_last(out@.last()) == node_last(kids@[i - 1]),
        decreases m - i,
    {
        let rem = m - i;
        let take = if rem <= NODE_MAX {
            rem
        } else {
            NODE_TARGET
        };
        let node = make_inner(kids, i, i + take, Ghost(sch), Ghost(h));
        proof {
            let sub = kids@.subrange(i as int, i + take);
            lemma_kids_sub(kids@, sch, h, i as int, i + take);
            lemma_kids(sub, sch, h);
            assert(sub[0] == kids@[i as int]);
            assert(sub.last() == kids@[i + take - 1]);
            if i > 0 {
                lemma_kids_order(kids@, sch, h, i - 1, i as int);
            }
            lemma_kids_one(node, sch, h + 1);
            lemma_kids_append(out@, seq![node], sch, h + 1);
            assert(out@.push(node) =~= out@ + seq![node]);
            lemma_cat_range_split(kids@, 0, i as int, i + take, node_fn::<R>());
        }
        out.push(node);
        i += take;
    }
    proof {
        assert(kids@.subrange(0, m as int) =~= kids@);
    }
    out
}

fn extend_nodes<R>(dst: &mut Vec<Node<R>>, src: &Vec<Node<R>>)
    ensures
        final(dst)@ == old(dst)@ + src@,
{
    let ghost d0 = dst@;
    let mut i: usize = 0;
    while i < src.len()
        invariant
            i <= src@.len(),
            dst@ == d0 + src@.subrange(0, i as int),
        decreases src@.len() - i,
    {
        dst.push(clone_node(&src[i]));
        proof {
            assert(dst@ =~= d0 + src@.subrange(0, i + 1));
        }
        i += 1;
    }
    proof {
        assert(src@.subrange(0, src@.len() as int) =~= src@);
    }
}

/// Merge two adjacent subtrees of the same height into a new run.
fn combine<R, P: Pages<Page = R>>(
    pages: &P,
    sch: &[ColType],
    p: &Node<R>,
    q: &Node<R>,
    Ghost(h): Ghost<nat>,
) -> (r: Result<Vec<Node<R>>, StorageError>)
    requires
        node_good(*p, sch@, h),
        node_good(*q, sch@, h),
        bytes_lt(node_last(*p), node_first(*q)),
    ensures
        r matches Ok(r) ==> kids_ok(r@, sch@, h),
        r matches Ok(r) ==> nodes_cat(r@) == node_ents(*p) + node_ents(*q),
        r matches Ok(r) ==> r@.len() >= 1,
    decreases h, 1int,
{
    let ghost ep = node_ents(*p);
    let ghost eq = node_ents(*q);
    proof {
        lemma_node(*p, sch@, h);
        lemma_node(*q, sch@, h);
        lemma_keys_in_weaken(
            ep,
            node_first(*p),
            Some(node_last(*p).push(0)),
            kmin(),
            Some(node_first(*q)),
        );
        lemma_keys_in_weaken(
            eq,
            node_first(*q),
            Some(node_last(*q).push(0)),
            node_first(*q),
            kmax(),
        );
        lemma_sorted_add(ep, eq, node_first(*q));
    }
    match p {
        Node::Leaf(rp) => match q {
            Node::Leaf(rq) => {
                let lp = pages.load(rp)?;
                let lq = pages.load(rq)?;
                let mut ps: Vec<Piece> = Vec::new();
                let p1 = Piece::Run(&*lp, 0, lp.len());
                let p2 = Piece::Run(&*lq, 0, lq.len());
                ps.push(p1);
                ps.push(p2);
                proof {
                    lemma_cat_empty(piece_fn());
                    lemma_cat_push(Seq::<Piece>::empty(), p1, piece_fn());
                    lemma_cat_push(seq![p1], p2, piece_fn());
                    assert(Seq::<Piece>::empty().push(p1) =~= seq![p1]);
                    assert(ps@ =~= seq![p1].push(p2));
                    assert(lp.entries().subrange(0, lp.entries().len() as int) =~= ep);
                    assert(lq.entries().subrange(0, lq.entries().len() as int) =~= eq);
                    assert(plan_ents(ps@) =~= ep + eq);
                }
                let r = build_leaves(pages, sch, ps.as_slice(), None)?;
                proof {
                    lemma_kids(r@, sch@, h);
                }
                Ok(r)
            },
            Node::Inner(_) => {
                proof {
                    assert(false);
                }
                Ok(Vec::new())
            },
        },
        Node::Inner(xp) => match q {
            Node::Inner(xq) => {
                proof {
                    use_type_invariant(&**xp);
                    use_type_invariant(&**xq);
                }
                let ghost hk = (h - 1) as nat;
                let mut ks: Vec<Node<R>> = Vec::new();
                extend_nodes(&mut ks, &xp.kids);
                proof {
                    assert(ks@ =~= xp.kids@);
                    lemma_kids(xp.kids@, sch@, hk);
                    lemma_kids(xq.kids@, sch@, hk);
                    assert(hk + 1 == h);
                }
                // Merging (rather than concatenating) the kid runs also fixes
                // a small kid at the seam, one level down.
                match append_nodes(pages, &mut ks, sch, &xq.kids, false, Ghost(hk)) {
                    Ok(()) => {},
                    Err(e) => return Err(e),
                }
                proof {
                    lemma_kids(ks@, sch@, hk);
                    assert(nodes_cat(ks@).len() > 0);
                }
                Ok(group(&ks, Ghost(sch@), Ghost(hk)))
            },
            Node::Leaf(_) => {
                proof {
                    assert(false);
                }
                Ok(Vec::new())
            },
        },
    }
}

/// Append `n` to a run, merging it with the last element when either is
/// small (so runs never accumulate tiny leaves or nodes).
fn push_combine<R, P: Pages<Page = R>>(
    pages: &P,
    kids: &mut Vec<Node<R>>,
    sch: &[ColType],
    n: Node<R>,
    balance: bool,
    Ghost(h): Ghost<nat>,
) -> (r: Result<(), StorageError>)
    requires
        kids_ok(old(kids)@, sch@, h),
        node_good(n, sch@, h),
        old(kids)@.len() > 0 ==> bytes_lt(node_last(old(kids)@.last()), node_first(n)),
    ensures
        r is Ok ==> kids_ok(final(kids)@, sch@, h),
        r is Ok ==> nodes_cat(final(kids)@) == nodes_cat(old(kids)@) + node_ents(n),
        r is Ok ==> final(kids)@.len() > 0,
        r is Ok ==> node_last(final(kids)@.last()) == node_last(n),
    decreases h, 2int,
{
    let ghost k0 = kids@;
    let len = kids.len();
    if balance && len > 0 && should_combine(&kids[len - 1], &n) {
        let p = match kids.pop() {
            Some(p) => p,
            None => {
                proof {
                    assert(false);
                }
                return Ok(());
            },
        };
        let ghost k1 = kids@;
        proof {
            assert(k1 =~= k0.subrange(0, len - 1));
            assert(p == k0[len - 1]);
            assert(node_good(k0[len - 1], sch@, h));
            lemma_kids_sub(k0, sch@, h, 0, len - 1);
            assert(k0.drop_last() =~= k1);
        }
        let mut r = combine(pages, sch, &p, &n, Ghost(h))?;
        let ghost r0 = r@;
        proof {
            lemma_kids(r0, sch@, h);
            lemma_node(p, sch@, h);
            assert((node_ents(p) + node_ents(n))[0] == node_ents(p)[0]);
            if len > 1 {
                assert(k1.last() == k0[len - 2]);
                assert(bytes_lt(node_last(k0[len - 2]), node_first(k0[len - 2 + 1])));
            }
            lemma_kids_append(k1, r0, sch@, h);
        }
        kids.append(&mut r);
        proof {
            lemma_kids(kids@, sch@, h);
            assert(nodes_cat(kids@) =~= nodes_cat(k0) + node_ents(n));
            assert(kids@.last() == r0.last());
            assert((node_ents(p) + node_ents(n)).last() == node_ents(n).last());
        }
    } else {
        proof {
            lemma_kids_one(n, sch@, h);
            lemma_kids_append(k0, seq![n], sch@, h);
            assert(k0.push(n) =~= k0 + seq![n]);
        }
        kids.push(n);
    }
    Ok(())
}

/// Append the run `r` to the run `kids` (via `push_combine`).
fn append_nodes<R, P: Pages<Page = R>>(
    pages: &P,
    kids: &mut Vec<Node<R>>,
    sch: &[ColType],
    r: &Vec<Node<R>>,
    rebuilt: bool,
    Ghost(h): Ghost<nat>,
) -> (res: Result<(), StorageError>)
    requires
        kids_ok(old(kids)@, sch@, h),
        kids_ok(r@, sch@, h),
        old(kids)@.len() > 0 && r@.len() > 0 ==> bytes_lt(node_last(old(kids)@.last()), node_first(r@[0])),
    ensures
        res is Ok ==> kids_ok(final(kids)@, sch@, h),
        res is Ok ==> nodes_cat(final(kids)@) == nodes_cat(old(kids)@) + nodes_cat(r@),
    decreases h, 3int,
{
    let ghost k0 = kids@;
    let mut i: usize = 0;
    proof {
        lemma_cat_empty(node_fn::<R>());
        assert(r@.subrange(0, 0) =~= Seq::<Node<R>>::empty());
        assert(nodes_cat(k0) + Seq::<Entry>::empty() =~= nodes_cat(k0));
    }
    while i < r.len()
        invariant
            i <= r@.len(),
            kids_ok(r@, sch@, h),
            kids_ok(kids@, sch@, h),
            nodes_cat(kids@) == nodes_cat(k0) + nodes_cat(r@.subrange(0, i as int)),
            kids@.len() > 0 && i < r@.len() ==> bytes_lt(node_last(kids@.last()), node_first(r@[i as int])),
        decreases r@.len() - i,
    {
        let ghost kb = kids@;
        proof {
            assert(node_good(r@[i as int], sch@, h));
        }
        match push_combine(pages, kids, sch, clone_node(&r[i]), rebuilt || i == 0, Ghost(h)) {
            Ok(()) => {},
            Err(e) => return Err(e),
        }
        proof {
            lemma_cat_prefix_step(r@, i as int, node_fn::<R>());
            if i + 1 < r@.len() {
                assert(bytes_lt(node_last(r@[i as int]), node_first(r@[i + 1])));
            }
            assert(nodes_cat(kids@) =~= nodes_cat(k0) + nodes_cat(r@.subrange(0, i + 1)));
        }
        i += 1;
    }
    proof {
        assert(r@.subrange(0, r@.len() as int) =~= r@);
    }
    Ok(())
}

/// First index in `[j, b)` whose op key is not below `bound`.
fn ops_lower_bound(ops: &[KeyOp], j: usize, b: usize, mins: &Mins, i: usize) -> (r: usize)
    requires
        j <= b <= ops@.len(),
        ops_sorted(ops_view(ops@)),
        i < mins@.len(),
    ensures
        j <= r <= b,
        forall|t: int| j <= t < r ==> bytes_lt((#[trigger] ops_view(ops@)[t]).0, mins@[i as int]),
        forall|t: int| r <= t < b ==> !bytes_lt((#[trigger] ops_view(ops@)[t]).0, mins@[i as int]),
{
    let ghost o = ops_view(ops@);
    let ghost bound = mins@[i as int];
    let mut lo = j;
    let mut hi = b;
    while lo < hi
        invariant
            j <= lo <= hi <= b <= ops@.len(),
            o == ops_view(ops@),
            ops_sorted(o),
            i < mins@.len(),
            bound == mins@[i as int],
            forall|t: int| j <= t < lo ==> bytes_lt((#[trigger] o[t]).0, bound),
            forall|t: int| hi <= t < b ==> !bytes_lt((#[trigger] o[t]).0, bound),
        decreases hi - lo,
    {
        let mid = lo + (hi - lo) / 2;
        proof {
            assert(o[mid as int] == ops@[mid as int]@);
        }
        if mins.before_at(&ops[mid].key, i) {
            proof {
                assert forall|t: int| j <= t < mid + 1 implies bytes_lt((#[trigger] o[t]).0, bound) by {
                    if t < mid {
                        assert(bytes_lt(o[t].0, o[mid as int].0));
                    }
                }
            }
            lo = mid + 1;
        } else {
            proof {
                assert forall|t: int| mid <= t < b implies !bytes_lt((#[trigger] o[t]).0, bound) by {
                    if t > mid {
                        assert(bytes_lt(o[mid as int].0, o[t].0));
                    }
                }
            }
            hi = mid;
        }
    }
    lo
}

/// The lower bound of the keys that belong to child `c`.
spec fn lower_of<R>(kids: Seq<Node<R>>, c: int) -> Seq<u8> {
    if c == 0 {
        kmin()
    } else {
        node_first(kids[c])
    }
}

/// The (exclusive) upper bound of the keys that belong to child `c`.
spec fn upper_of<R>(kids: Seq<Node<R>>, c: int) -> Option<Seq<u8>> {
    if c + 1 < kids.len() {
        Some(node_first(kids[c + 1]))
    } else {
        kmax()
    }
}

/// One step of the child loop in `apply_node`: the result for children
/// `[0, c]` is the result for `[0, c)` followed by the result for child `c`.
proof fn lemma_inner_step<R>(
    kids: Seq<Node<R>>,
    sch: Seq<ColType>,
    hk: nat,
    c: int,
    o: Seq<OpV>,
    a: int,
    j: int,
    j2: int,
    b: int,
    prev: Seq<Entry>,
)
    requires
        kids_ok(kids, sch, hk),
        0 <= c < kids.len(),
        0 <= a <= j <= j2 <= b <= o.len(),
        prev == apply_ops(nodes_cat(kids.subrange(0, c)), o.subrange(a, j)),
        keys_in(prev, kmin(), Some(lower_of(kids, c))),
        ops_keys_in(o.subrange(j, b), lower_of(kids, c), kmax()),
        ops_keys_in(o.subrange(a, j), kmin(), Some(lower_of(kids, c))),
        forall|t: int| j <= t < j2 ==> below((#[trigger] o[t]).0, upper_of(kids, c)),
        forall|t: int| j2 <= t < b ==> !below((#[trigger] o[t]).0, upper_of(kids, c)),
    ensures
        !bytes_lt(node_first(kids[c]), lower_of(kids, c)),
        apply_ops(nodes_cat(kids.subrange(0, c + 1)), o.subrange(a, j2)) == prev + apply_ops(
            node_ents(kids[c]),
            o.subrange(j, j2),
        ),
        keys_in(
            apply_ops(node_ents(kids[c]), o.subrange(j, j2)),
            lower_of(kids, c),
            upper_of(kids, c),
        ),
        c + 1 < kids.len() ==> keys_in(
            prev + apply_ops(node_ents(kids[c]), o.subrange(j, j2)),
            kmin(),
            Some(lower_of(kids, c + 1)),
        ),
        c + 1 < kids.len() ==> ops_keys_in(o.subrange(j2, b), lower_of(kids, c + 1), kmax()),
        c + 1 < kids.len() ==> ops_keys_in(o.subrange(a, j2), kmin(), Some(lower_of(kids, c + 1))),
{
    let child = kids[c];
    let ec = node_ents(child);
    let oc = o.subrange(j, j2);
    let pa = o.subrange(a, j);
    let t = lower_of(kids, c);
    let u = upper_of(kids, c);
    let base = nodes_cat(kids.subrange(0, c));
    let res = apply_ops(ec, oc);
    assert(node_good(child, sch, hk));
    lemma_node(child, sch, hk);
    lemma_kids_around(kids, sch, hk, c);
    if c + 1 < kids.len() {
        lemma_kids_order(kids, sch, hk, c, c + 1);
    }
    if c == 0 {
        lemma_cat_empty(node_fn::<R>());
        assert(kids.subrange(0, 0) =~= Seq::<Node<R>>::empty());
    }
    assert(!bytes_lt(node_first(child), t));
    assert(keys_in(base, kmin(), Some(t)));
    lemma_keys_in_weaken(ec, node_first(child), Some(node_last(child).push(0)), t, kmax());
    lemma_keys_in_weaken(ec, node_first(child), Some(node_last(child).push(0)), t, u);
    assert forall|i: int| 0 <= i < oc.len() implies key_in((#[trigger] oc[i]).0, t, u) by {
        assert(oc[i] == o[j + i]);
        assert(o.subrange(j, b)[i] == o[j + i]);
    }
    assert(ops_keys_in(oc, t, kmax()));
    lemma_apply_split(base, ec, pa, oc, t);
    lemma_cat_prefix_step(kids, c, node_fn::<R>());
    assert(pa + oc =~= o.subrange(a, j2));
    lemma_apply_keys_in(ec, oc, t, u);
    if c + 1 < kids.len() {
        let u2 = node_first(kids[c + 1]);
        assert(lower_of(kids, c + 1) == u2);
        assert(u == Some(u2));
        assert(bytes_lt(node_first(child), u2));
        assert(bytes_lt(t, u2));
        lemma_keys_in_weaken(prev, kmin(), Some(t), kmin(), u);
        lemma_keys_in_weaken(res, t, u, kmin(), u);
        lemma_keys_in_add(prev, res, kmin(), u);
        assert forall|i: int| 0 <= i < o.subrange(j2, b).len() implies key_in(
            (#[trigger] o.subrange(j2, b)[i]).0,
            u2,
            kmax(),
        ) by {
            assert(o.subrange(j2, b)[i] == o[j2 + i]);
        }
        assert forall|i: int| 0 <= i < o.subrange(a, j2).len() implies key_in(
            (#[trigger] o.subrange(a, j2)[i]).0,
            kmin(),
            u,
        ) by {
            assert(o.subrange(a, j2)[i] == o[a + i]);
            if a + i < j {
                assert(pa[i] == o[a + i]);
                assert(bytes_lt(pa[i].0, t));
            } else {
                assert(oc[a + i - j] == o[a + i]);
            }
        }
    }
}

/// A byte split must not strand giant keys in the old leaf or expose
/// any on later deletes. A word leaf certifies *all* its keys via the
/// leaf reference, even with no cache frames. Check every suffix key too.
fn crosses_target<R>(lr: &LeafRef<R>, ops: &[KeyOp], a: usize, b: usize) -> (yes: bool)
    requires a < b <= ops.len(),
    ensures
        yes ==> !giant(lr.entries()),
        yes ==> forall|i: int| a <= i < b ==> (#[trigger] ops@[i]).key@.len() <= ROUTING_KEY,
{
    if !lr.word_keys() { return false; }
    let mut bytes = lr.payload();
    let mut i = a;
    while i < b
        invariant
            a <= i <= b <= ops.len(),
            forall|k: int| a <= k < i ==> (#[trigger] ops@[k]).key@.len() <= ROUTING_KEY,
        decreases b - i,
    {
        let op = &ops[i];
        match &op.key {
            Key::W(_w) => { proof { lemma_be_len(8, *_w as nat); } },
            Key::B(_) => return false,
        }
        if bytes <= LEAF_PAYLOAD {
            if let Some(row) = &op.row {
                bytes = bytes.saturating_add(put_payload(&op.key, row.as_slice()));
            }
        }
        i += 1;
    }
    bytes > LEAF_PAYLOAD
}

/// Apply `ops[a..b]` to subtree `n`, producing a run of subtrees of the same
/// height.  Only children that receive ops are rebuilt; the others are shared.
fn apply_node<R, P: Pages<Page = R>>(
    pages: &P,
    n: &Node<R>,
    sch: &[ColType],
    ops: &[KeyOp],
    a: usize,
    b: usize,
    Ghost(h): Ghost<nat>,
) -> (r: Result<Vec<Node<R>>, StorageError>)
    requires
        node_good(*n, sch@, h),
        a < b <= ops@.len(),
        ops_sorted(ops_view(ops@)),
        ops_fit(ops_view(ops@), sch@),
    ensures
        r matches Ok(r) ==> kids_ok(r@, sch@, h),
        r matches Ok(r) ==> nodes_cat(r@) == apply_ops(
            node_ents(*n),
            ops_view(ops@).subrange(a as int, b as int),
        ),
    decreases h,
{
    let ghost o = ops_view(ops@);
    match n {
        Node::Leaf(lr) => {
            // A full row-count page can stay sealed for a later batch.
            // When a wide tail is already half full by bytes and the rows
            // would fit by count, avoid constructing a combined leaf only
            // to split it back into two pages. Preserve the existing split
            // policy for single writes and large row-count batches.
            let bytes = lr.payload();
            let full = bytes >= LEAF_PAYLOAD && lr.len() >= LEAF_TARGET;
            let wide = bytes >= LEAF_PAYLOAD / 2 && bytes < LEAF_PAYLOAD
                && b - a > 1 && b - a <= LEAF_MAX.saturating_sub(lr.len());
            if (full || wide) && lr.last_below(Some(&ops[a].key)) && (full || crosses_target(lr, ops, a, b)) {
                let empty = Leaf::from_rows(sch, &[], &[]);
                let ghost batch = o.subrange(a as int, b as int);
                let ghost none = Seq::<Entry>::empty();
                proof {
                    assert(empty.entries() =~= none);
                    lemma_ops_sorted_sub(o, a as int, b as int);
                    lemma_apply_sorted(none, batch);
                }
                let ps = merge_plan(&empty, ops, a, b);
                let mut extra = build_leaves(pages, sch, ps.as_slice(), None)?;
                let mut out = Vec::new();
                out.push(Node::Leaf(lr.share()));
                proof {
                    let t = o[a as int].0;
                    let old_rows = node_ents(*n);
                    let no_ops = Seq::<OpV>::empty();
                    lemma_node(*n, sch@, h);
                    assert(h == 0);
                    assert(t == ops@[a as int].key@);
                    assert(bytes_lt(node_last(*n), t));
                    lemma_keys_in_weaken(old_rows, node_first(*n), Some(node_last(*n).push(0)), kmin(), Some(t));
                    assert forall|i: int| 0 <= i < batch.len() implies key_in((#[trigger] batch[i]).0, t, kmax()) by {
                        assert(batch[i] == o[a + i]);
                        if i > 0 { assert(bytes_lt(o[a as int].0, o[a + i].0)); }
                    }
                    lemma_apply_split(old_rows, none, no_ops, batch, t);
                    assert(no_ops + batch =~= batch);
                    assert(old_rows + none =~= old_rows);
                    lemma_apply_keys_in(none, batch, t, kmax());
                    lemma_kids(extra@, sch@, 0);
                    if extra.len() > 0 {
                        assert(key_in(nodes_cat(extra@)[0].0, t, kmax()));
                    }
                    lemma_kids_one(*n, sch@, 0);
                    assert(out@ =~= seq![*n]);
                    lemma_kids_append(out@, extra@, sch@, 0);
                }
                out.append(&mut extra);
                return Ok(out);
            }
            let l = pages.load(lr)?;
            let ps = merge_plan(&*l, ops, a, b);
            proof {
                lemma_ops_sorted_sub(o, a as int, b as int);
                l.lemma_wf();
                lemma_apply_sorted(l.entries(), o.subrange(a as int, b as int));
            }
            build_leaves(pages, sch, ps.as_slice(), Some(&*l))
        },
        Node::Inner(x) => {
            proof {
                use_type_invariant(&**x);
            }
            let ghost kids = x.kids@;
            let ghost hk = (h - 1) as nat;
            let m = x.kids.len();
            let mut out: Vec<Node<R>> = Vec::new();
            let mut c: usize = 0;
            // Only balance across a boundary touched by this batch.
            // Two unchanged short pages can legitimately meet at the
            // boundary between two independently split candidates.
            let mut previous_changed = false;
            let mut j: usize = a;
            proof {
                lemma_cat_empty(node_fn::<R>());
                assert(kids.subrange(0, 0) =~= Seq::<Node<R>>::empty());
                assert(o.subrange(a as int, a as int) =~= Seq::<OpV>::empty());
                assert forall|t: int| 0 <= t < o.subrange(a as int, b as int).len() implies key_in(
                    (#[trigger] o.subrange(a as int, b as int)[t]).0,
                    kmin(),
                    kmax(),
                ) by {
                    assert(o.subrange(a as int, b as int)[t] == o[a + t]);
                }
            }
            while c < m
                invariant
                    m == kids.len(),
                    kids == x.kids@,
                    kids_ok(kids, sch@, hk),
                    hk + 1 == h,
                    x.mins@.len() == m,
                    forall|i: int| 0 <= i < m ==> #[trigger] x.mins@[i] == node_first(kids[i]),
                    nodes_cat(kids) == node_ents(*n),
                    o == ops_view(ops@),
                    ops_sorted(o),
                    ops_fit(o, sch@),
                    c <= m,
                    a <= j <= b <= ops@.len(),
                    kids_ok(out@, sch@, hk),
                    nodes_cat(out@) == apply_ops(
                        nodes_cat(kids.subrange(0, c as int)),
                        o.subrange(a as int, j as int),
                    ),
                    c < m ==> keys_in(nodes_cat(out@), kmin(), Some(lower_of(kids, c as int))),
                    c < m ==> ops_keys_in(
                        o.subrange(j as int, b as int),
                        lower_of(kids, c as int),
                        kmax(),
                    ),
                    c < m ==> ops_keys_in(
                        o.subrange(a as int, j as int),
                        kmin(),
                        Some(lower_of(kids, c as int)),
                    ),
                    c == m ==> j == b,
                decreases m - c,
            {
                let j2 = if c + 1 < m {
                    ops_lower_bound(ops, j, b, &x.mins, c + 1)
                } else {
                    b
                };
                let ghost out0 = out@;
                let ghost prev = nodes_cat(out0);
                let ghost res = apply_ops(
                    node_ents(kids[c as int]),
                    o.subrange(j as int, j2 as int),
                );
                proof {
                    if c + 1 < m {
                        assert(x.mins@[c + 1] == node_first(kids[c + 1]));
                    }
                    lemma_inner_step(
                        kids,
                        sch@,
                        hk,
                        c as int,
                        o,
                        a as int,
                        j as int,
                        j2 as int,
                        b as int,
                        prev,
                    );
                    assert(node_good(kids[c as int], sch@, hk));
                    lemma_kids(out0, sch@, hk);
                    if out0.len() > 0 {
                        assert(bytes_lt(prev[prev.len() - 1].0, lower_of(kids, c as int)));
                    }
                }
                if j2 == j {
                    proof {
                        assert(o.subrange(j as int, j2 as int) =~= Seq::<OpV>::empty());
                    }
                    match push_combine(pages, &mut out, sch, clone_node(&x.kids[c]), previous_changed, Ghost(hk)) {
                        Ok(()) => {},
                        Err(e) => return Err(e),
                    }
                } else {
                    proof {
                        lemma_ops_sorted_sub(o, j as int, j2 as int);
                    }
                    let r = apply_node(pages, &x.kids[c], sch, ops, j, j2, Ghost(hk))?;
                    proof {
                        lemma_kids(r@, sch@, hk);
                        if r@.len() > 0 {
                            assert(key_in(res[0].0, lower_of(kids, c as int), upper_of(kids, c as int)));
                            if out0.len() > 0 {
                                assert(bytes_lt(prev[prev.len() - 1].0, res[0].0));
                            }
                        }
                    }
                    match append_nodes(pages, &mut out, sch, &r, true, Ghost(hk)) {
                        Ok(()) => {},
                        Err(e) => return Err(e),
                    }
                }
                proof {
                    assert(nodes_cat(out@) == prev + res);
                }
                previous_changed = j2 != j;
                j = j2;
                c += 1;
            }
            proof {
                assert(kids.subrange(0, m as int) =~= kids);
            }
            Ok(group(&out, Ghost(sch@), Ghost(hk)))
        },
    }
}

/// Strip single-child inner nodes off the top of a root.
fn collapse<R>(n: Node<R>, Ghost(sch): Ghost<Seq<ColType>>, Ghost(h): Ghost<nat>) -> (r: Node<R>)
    requires
        node_good(n, sch, h),
    ensures
        node_good(r, sch, node_height(r)),
        node_ents(r) == node_ents(n),
    decreases h,
{
    match &n {
        Node::Inner(x) => {
            proof {
                use_type_invariant(&**x);
            }
            if x.kids.len() == 1 {
                let c = clone_node(&x.kids[0]);
                proof {
                    assert(x.kids@ =~= seq![c]);
                    lemma_cat_one(c, node_fn::<R>());
                    assert(node_good(x.kids@[0], sch, (h - 1) as nat));
                }
                return collapse(c, Ghost(sch), Ghost((h - 1) as nat));
            }
        },
        Node::Leaf(_) => {},
    }
    n
}

/// Build a tree from a run of subtrees, adding levels until one root remains.
fn make_root<P: Pages>(
    schema: Arc<Vec<ColType>>,
    pages: Arc<P>,
    level: Vec<Node<P::Page>>,
    Ghost(h): Ghost<nat>,
) -> (t: Tree<P>)
    requires
        kids_ok(level@, schema@, h),
    ensures
        t.entries() == nodes_cat(level@),
        t.schema() == schema@,
{
    let ghost sch = schema@;
    let mut lv = level;
    let ghost mut hh = h;
    while lv.len() > 1
        invariant
            sch == schema@,
            kids_ok(lv@, sch, hh),
            nodes_cat(lv@) == nodes_cat(level@),
        decreases lv@.len(),
    {
        let next = group(&lv, Ghost(sch), Ghost(hh));
        lv = next;
        proof {
            hh = hh + 1;
        }
    }
    proof {
        lemma_kids(lv@, sch, hh);
    }
    let ghost lv0 = lv@;
    match lv.pop() {
        None => Tree { schema, pages, root: None },
        Some(n) => {
            proof {
                assert(lv0 =~= seq![n]);
                lemma_cat_one(n, node_fn::<P::Page>());
                assert(node_good(lv0[0], sch, hh));
            }
            let r = collapse(n, Ghost(sch), Ghost(hh));
            Tree { schema, pages, root: Some(r) }
        },
    }
}
// ---------------------------------------------------------------------------
// Tree
// ---------------------------------------------------------------------------
/// A persistent (immutable, structurally shared) ordered table whose leaves
/// live in the page store `P`.
///
/// Every operation that "modifies" a tree returns a new tree and leaves the
/// old one intact; unchanged subtrees and leaf pages are shared. Snapshots
/// are therefore just tree values. Its only exec interface is [`Storage`].
pub struct Tree<P: Pages> {
    schema: Arc<Vec<ColType>>,
    pages: Arc<P>,
    /// `None` for the empty table.
    root: Option<Node<P::Page>>,
}

impl<P: Pages> Tree<P> {
    spec fn raw(&self) -> Seq<Entry> {
        match self.root {
            Some(n) => node_ents(n),
            None => Seq::empty(),
        }
    }

    spec fn inv(&self) -> bool {
        match self.root {
            Some(n) => node_good(n, self.schema@, node_height(n)),
            None => true,
        }
    }

    #[verifier::type_invariant]
    spec fn type_inv(&self) -> bool {
        self.inv()
    }
}

/// A consumer can interpret its state as the entries it has accepted.
/// The interpretation need not be materialized (e.g. references to pages).
#[verifier::prophetic]
pub open spec fn appends_pages<R, A, E, F: Fn(A, &LeafRef<R>) -> Result<A, E>>(
    f: F, view: spec_fn(A) -> Seq<Entry>, sch: Seq<ColType>,
) -> bool {
    forall|a: A, l: &LeafRef<R>, b: A|
        l.schema() == sch && #[trigger] f.ensures((a, l), Ok(b)) ==>
            view(b) == view(a) + l.entries()
}

/// A successful walk appends the exact table in order for every such
/// interpretation. Errors must satisfy the consumer contract for the schema.
#[verifier::prophetic]
pub open spec fn page_fold<R, A, E, F: Fn(A, &LeafRef<R>) -> Result<A, E>>(
    f: F, start: A, result: Result<A, E>, sch: Seq<ColType>, rows: Seq<Entry>,
) -> bool {
    match result {
        Ok(b) => forall|v: spec_fn(A) -> Seq<Entry>| #[trigger] appends_pages(f, v, sch) ==>
            v(b) == v(start) + rows,
        Err(e) => exists|a: A, l: &LeafRef<R>| l.schema() == sch && #[trigger] f.ensures((a, l), Err(e)),
    }
}

fn fold_node<R, A, E, F: Fn(A, &LeafRef<R>) -> Result<A, E>>(
    n: &Node<R>, start: A, f: &F, Ghost(sch): Ghost<Seq<ColType>>, Ghost(h): Ghost<nat>,
) -> (r: Result<A, E>)
    requires
        node_good(*n, sch, h),
        forall|a: A, l: &LeafRef<R>| l.schema() == sch ==> #[trigger] f.requires((a, l)),
    ensures
        page_fold(*f, start, r, sch, node_ents(*n)),
    decreases h,
{
    match n {
        Node::Leaf(l) => {
            let r = f(start, l);
            proof {
                let ghost res = r;
                match res {
                    Ok(b) => {
                        assert forall|v: spec_fn(A) -> Seq<Entry>| #[trigger] appends_pages(*f, v, sch)
                            implies v(b) == v(start) + l.entries() by {
                            assert(f.ensures((start, l), Ok(b)));
                        }
                    },
                    Err(e) => {
                        assert(f.ensures((start, l), Err(e)));
                    },
                }
            }
            r
        },
        Node::Inner(x) => {
            let ghost kids = x.kids@;
            let ghost hk = (h - 1) as nat;
            proof {
                use_type_invariant(&**x);
                lemma_cat_empty(node_fn::<R>());
                assert(kids.subrange(0, 0) =~= Seq::<Node<R>>::empty());
            }
            let mut a = start;
            let mut i = 0;
            while i < x.kids.len()
                invariant
                    i <= kids.len(),
                    kids == x.kids@,
                    kids_ok(kids, sch, hk),
                    hk + 1 == h,
                    forall|acc: A, l: &LeafRef<R>| l.schema() == sch ==> #[trigger] f.requires((acc, l)),
                    forall|v: spec_fn(A) -> Seq<Entry>| #[trigger] appends_pages(*f, v, sch) ==>
                        v(a) == v(start) + nodes_cat(kids.subrange(0, i as int)),
                decreases kids.len() - i,
            {
                let ghost prev = a;
                a = fold_node(&x.kids[i], a, f, Ghost(sch), Ghost(hk))?;
                proof {
                    lemma_cat_range_step(kids, 0, i as int, node_fn::<R>());
                    assert forall|v: spec_fn(A) -> Seq<Entry>| #[trigger] appends_pages(*f, v, sch)
                        implies v(a) == v(start) + nodes_cat(kids.subrange(0, i + 1)) by {
                        assert(v(a) == v(prev) + node_ents(kids[i as int]));
                        assert(v(a) =~= v(start) + nodes_cat(kids.subrange(0, i + 1)));
                    }
                }
                i += 1;
            }
            assert(kids.subrange(0, i as int) =~= kids);
            Ok(a)
        },
    }
}

impl<P: Pages> Tree<P> {
    pub closed spec fn leaf_pages(&self) -> usize {
        match self.root { Some(n) => page_count(n), None => 0 }
    }

    /// Cached number of leaves a full scan will visit.
    pub fn page_count(&self) -> (r: usize)
        ensures r == self.leaf_pages(),
    {
        match &self.root { Some(n) => node_pages(n), None => 0 }
    }

    /// Optional resident lower endpoint for pricing signed integer
    /// spans. Byte keys need no conversion or allocation.
    pub fn first_word(&self) -> (r: Option<i64>)
        ensures r matches Some(x) ==> self.entries().len() > 0 && self.entries()[0].0 == enc_int(x),
    {
        proof { use_type_invariant(self); }
        match &self.root {
            Some(n) => match first_ref(n, Ghost(self.schema@), Ghost(node_height(*n))) {
                KeyRef::W(w) => Key::W(w).as_int(),
                KeyRef::B(_) => None,
            },
            None => None,
        }
    }

    /// Estimated candidate rows and leaf visits for a half-open range.
    pub fn range_cost(&self, lo: &Key, hi: Option<&Key>) -> (r: (usize, usize))
        ensures capped_rows(entries_in_range(self.entries(), lo@, hi_view(hi)).len()) <= r.0,
    {
        proof { use_type_invariant(self); }
        match &self.root {
            None => {
                proof { lemma_range_none(Seq::<Entry>::empty(), lo@, hi_view(hi)); }
                (0, 0)
            },
            Some(n) => range_cost(n, lo, hi, true, hi.is_some(), Ghost(node_height(*n))),
        }
    }

    /// Snapshot cardinality in constant time without fetching a page.
    /// Counts beyond the addressable range saturate at `usize::MAX`.
    pub fn row_count(&self) -> (rows: usize)
        ensures
            rows == capped_rows(self.entries().len()),
    {
        proof { use_type_invariant(self); }
        match &self.root {
            Some(n) => node_rows(n),
            None => 0,
        }
    }

    /// Walk immutable handles in key order. The consumer alone decides
    /// which pages to fetch. Traversal keeps only the root-to-leaf stack.
    pub fn fold_pages<A, E, F: Fn(A, &LeafRef<P::Page>) -> Result<A, E>>(
        &self, start: A, f: &F,
    ) -> (r: Result<A, E>)
        requires
            forall|a: A, l: &LeafRef<P::Page>| l.schema() == self.schema() ==> #[trigger] f.requires((a, l)),
        ensures
            page_fold(*f, start, r, self.schema(), self.entries()),
    {
        proof { use_type_invariant(self); }
        match &self.root {
            Some(n) => fold_node(n, start, f, Ghost(self.schema()), Ghost(node_height(*n))),
            None => Ok(start),
        }
    }
}

impl<P: Pages> Storage for Tree<P> {
    /// The page store that holds the leaves.
    type Ctx = Arc<P>;

    /// The table contents, strictly key-sorted.
    ///
    /// (Guarded so that `lemma_wf` holds without the type invariant; under
    /// the invariant the guard is always true.)
    closed spec fn entries(&self) -> Seq<Entry> {
        if keys_sorted(self.raw()) && entries_fit(self.raw(), self.schema@) {
            self.raw()
        } else {
            Seq::empty()
        }
    }

    closed spec fn schema(&self) -> Seq<ColType> {
        self.schema@
    }

    proof fn lemma_wf(&self) {
    }

    fn new(ctx: &Arc<P>, schema: Vec<ColType>) -> (r: Result<Tree<P>, StorageError>)
        ensures
            r is Ok,
    {
        Ok(Tree { schema: Arc::new(schema), pages: ctx.clone(), root: None })
    }

    /// O(1) (structural sharing).
    fn snapshot(&self) -> (t: Tree<P>) {
        proof {
            use_type_invariant(self);
        }
        let root = match &self.root {
            Some(n) => Some(clone_node(n)),
            None => None,
        };
        Tree { schema: self.schema.clone(), pages: self.pages.clone(), root }
    }

    fn schema_exec(&self) -> (r: &[ColType]) {
        (*self.schema).as_slice()
    }

    /// Point lookup.
    fn get(&self, key: &Key) -> (r: Result<Option<Vec<Value>>, StorageError>) {
        proof {
            use_type_invariant(self);
        }
        match &self.root {
            Some(n) => node_get(&*self.pages, n, key, Ghost(self.schema@), Ghost(node_height(*n))),
            None => Ok(None),
        }
    }

    /// Largest key, if any.
    fn max_key(&self) -> (r: Result<Option<Key>, StorageError>)
        ensures
            r is Ok,
    {
        match self.max_key_handle()? {
            Some(k) => Ok(Some(k.key().clone_key())),
            None => Ok(None),
        }
    }

    fn max_key_handle(&self) -> (r: Result<Option<KeyHandle<'_>>, StorageError>)
        ensures
            r is Ok,
    {
        proof {
            use_type_invariant(self);
        }
        match &self.root {
            Some(n) => Ok(Some(last_key(n, Ghost(self.schema@), Ghost(node_height(*n))))),
            None => Ok(None),
        }
    }

    /// Apply a sorted batch of upserts/deletes, producing a new version.
    ///
    /// Copy-on-write: only the root-to-leaf paths that receive ops are
    /// rebuilt; all other subtrees are shared with `self`.
    fn apply(&self, ops: &[KeyOp]) -> (r: Result<Tree<P>, StorageError>) {
        proof {
            use_type_invariant(self);
        }
        let ghost o = ops_view(ops@);
        if ops.len() == 0 {
            return Ok(self.snapshot());
        }
        let sch = (*self.schema).as_slice();
        proof {
            assert(o.subrange(0, ops@.len() as int) =~= o);
        }
        match &self.root {
            None => {
                let no_keys: Vec<Key> = Vec::new();
                let no_rows: Vec<Vec<Value>> = Vec::new();
                let empty = Leaf::from_rows(sch, no_keys.as_slice(), no_rows.as_slice());
                proof {
                    assert(empty.entries() =~= Seq::<Entry>::empty());
                }
                let ps = merge_plan(&empty, ops, 0, ops.len());
                proof {
                    lemma_apply_sorted(Seq::<Entry>::empty(), o);
                }
                let lv = build_leaves(&*self.pages, sch, ps.as_slice(), None)?;
                Ok(make_root(self.schema.clone(), self.pages.clone(), lv, Ghost(0)))
            },
            Some(n) => {
                let ghost h = node_height(*n);
                let lv = apply_node(&*self.pages, n, sch, ops, 0, ops.len(), Ghost(h))?;
                Ok(make_root(self.schema.clone(), self.pages.clone(), lv, Ghost(h)))
            },
        }
    }

    /// Range scan over the half-open key range `[lo, hi)` (`hi` `None`: no
    /// upper bound).
    fn scan<A: Allocator>(&self, lo: &Key, hi: &Option<Key>, alloc: A) -> (r: Result<
        Vec<LeafSlice, A>,
        StorageError,
    >) {
        proof {
            use_type_invariant(self);
        }
        let mut out: Vec<LeafSlice, A> = Vec::new_in(alloc);
        let hb: Option<&Key> = match hi {
            Some(h) => Some(h),
            None => None,
        };
        proof {
            assert(hi_view(hb) == opt_key_view(*hi));
        }
        match &self.root {
            Some(n) => {
                proof {
                    assert(slices_entries(out@) == Seq::<Entry>::empty());
                    assert(Seq::<Entry>::empty() + entries_in_range(node_ents(*n), lo@, hi_view(hb))
                        =~= entries_in_range(node_ents(*n), lo@, hi_view(hb)));
                }
                let ghost h = node_height(*n);
                match scan_node(&*self.pages, n, lo, hb, &mut out, Ghost(self.schema@), Ghost(h)) {
                    Ok(()) => {},
                    Err(e) => return Err(e),
                }
            },
            None => {
                proof {
                    lemma_range_none(Seq::<Entry>::empty(), lo@, opt_key_view(*hi));
                }
            },
        }
        Ok(out)
    }

    #[inline]
    fn split_scan(&self, lo: &Key, hi: &Option<Key>, pages: usize) -> (r: Option<Key>)
    {
        let mut left = if pages == 0 { 1 } else { pages };
        if let Some(n) = &self.root {
            // A shallow tree fitting the window needs no separator search.
            match n {
                Node::Leaf(_) => return None,
                Node::Inner(x) => {
                    proof { use_type_invariant(&**x); }
                    if x.kids.len() <= left {
                        if let Node::Leaf(_) = &x.kids[0] {
                            return None;
                        }
                    }
                },
            }
            if let Some(k) = window_end(n, lo, hi.as_ref(), &mut left, Ghost(node_height(*n))) {
                if let Some(b) = hi {
                    if !key_less(&k, b) {
                        return None;
                    }
                }
                proof {
                    self.lemma_wf();
                    lemma_window(self.entries(), lo@, k@, opt_key_view(*hi));
                }
                return Some(k);
            }
        }
        None
    }
}

/// Only the two boundary paths can be partially covered. Sum cached
/// counters for interior children, charging each boundary leaf in full.
/// Used only for pricing, never to skip a read or report a SQL result.
fn range_cost<R>(
    node: &Node<R>, lo: &Key, hi: Option<&Key>, left: bool, right: bool, Ghost(h): Ghost<nat>,
) -> (res: (usize, usize))
    requires node_height(*node) == h,
    ensures capped_rows(entries_in_range(node_ents(*node), lo@, hi_view(hi)).len()) <= res.0,
    decreases h,
{
    proof { node_ents(*node).lemma_filter_len(|e: Entry| in_range(e, lo@, hi_view(hi))); }
    match node {
        Node::Leaf(_) => (node_rows(node), 1),
        Node::Inner(x) => {
            proof { use_type_invariant(&**x); }
            let (start, end) = kid_span(x, lo, hi);
            let ghost kids = x.kids@;
            proof {
                lemma_cat_empty(node_fn::<R>());
                assert(kids.subrange(start as int, start as int) =~= Seq::<Node<R>>::empty());
                lemma_range_none(Seq::<Entry>::empty(), lo@, hi_view(hi));
            }
            let mut rows = 0usize;
            let mut pages = 0usize;
            let mut i = start;
            while i < end
                invariant
                    start <= i <= end <= x.kids@.len(),
                    kids == x.kids@,
                    capped_rows(entries_in_range(nodes_cat(kids.subrange(start as int, i as int)), lo@, hi_view(hi)).len()) <= rows,
                    x.inv(),
                    x.ht@ == h,
                decreases end - i,
            {
                let child = &x.kids[i];
                let l = left && i == start;
                let r = right && i + 1 == end;
                let (n, p) = if l || r {
                    range_cost(child, lo, hi, l, r, Ghost((h - 1) as nat))
                } else {
                    proof { node_ents(*child).lemma_filter_len(|e: Entry| in_range(e, lo@, hi_view(hi))); }
                    (node_rows(child), node_pages(child))
                };
                proof {
                    lemma_cat_range_step(kids, start as int, i as int, node_fn::<R>());
                    lemma_range_add(nodes_cat(kids.subrange(start as int, i as int)), node_ents(*child), lo@, hi_view(hi));
                }
                rows = rows.saturating_add(n);
                pages = pages.saturating_add(p);
                i += 1;
            }
            (rows, pages)
        },
    }
}

/// Walk separators, without fetching a page. Consume up to 'left' leaf
/// slots starting at the child containing lo. A gap may cost one slot.
/// Stop at the first unconsumed child, even across a parent boundary.
fn window_end<R>(n: &Node<R>, lo: &Key, hi: Option<&Key>, left: &mut usize, Ghost(h): Ghost<nat>) -> (r: Option<Key>)
    requires
        node_height(*n) == h,
        *old(left) > 0,
    ensures
        r matches Some(k) ==> bytes_lt(lo@, k@),
    decreases h,
{
    match n {
        Node::Leaf(_) => {
            *left -= 1;
            None
        },
        Node::Inner(x) => {
            proof {
                use_type_invariant(&**x);
                x.lemma_mins();
            }
            let (start, m) = kid_span(x, lo, hi);
            // All children have the same height. At the bottom level
            // count the whole run at once instead of visiting each leaf.
            if let Node::Leaf(_) = &x.kids[0] {
                if m - start > *left {
                    return Some(x.mins.get(start + *left));
                }
                *left -= m - start;
                return None;
            }
            let mut i = start;
            while i < m
                invariant
                    start <= i <= m <= x.kids@.len(),
                    *left == 0 ==> i > start,
                    forall|j: int| start < j < m ==> bytes_lt(lo@, #[trigger] x.mins@[j]),
                    x.inv(),
                    x.ht@ == h,
                decreases m - i,
            {
                if *left == 0 {
                    return Some(x.mins.get(i));
                }
                let k = window_end(&x.kids[i], lo, hi, left, Ghost((h - 1) as nat));
                if k.is_some() {
                    return k;
                }
                i += 1;
            }
            None
        },
    }
}

/// Splitting at a separator preserves both membership and scan order.
proof fn lemma_window(s: Seq<Entry>, lo: Seq<u8>, mid: Seq<u8>, hi: Option<Seq<u8>>)
    requires
        keys_sorted(s),
        bytes_lt(lo, mid),
        below(mid, hi),
    ensures
        entries_in_range(s, lo, hi) == entries_in_range(s, lo, Some(mid)) + entries_in_range(s, mid, hi),
    decreases s.len(),
{
    reveal(Seq::filter);
    if s.len() > 0 {
        let p = s.drop_last();
        let e = s.last();
        assert(keys_sorted(p)) by {
            assert forall|i: int, j: int| 0 <= i < j < p.len()
                implies bytes_lt((#[trigger] p[i]).0, (#[trigger] p[j]).0) by {
                assert(p[i] == s[i] && p[j] == s[j]);
            }
        }
        lemma_window(p, lo, mid, hi);
        if bytes_lt(e.0, mid) {
            assert forall|i: int| 0 <= i < p.len() implies !in_range(#[trigger] p[i], mid, hi) by {
                assert(p[i] == s[i]);
                assert(bytes_lt(s[i].0, e.0));
            }
            lemma_range_none(p, mid, hi);
        }
        assert(entries_in_range(s, lo, hi) =~= entries_in_range(s, lo, Some(mid)) + entries_in_range(s, mid, hi));
    }
}



} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeMap;
    use std::sync::atomic::{AtomicUsize, Ordering};

    type Model = BTreeMap<i64, Vec<Value>>;
    type Batch = BTreeMap<i64, Option<Vec<Value>>>;

    #[test]
    fn span_end_matches_binary_search() {
        let words = [Key::W(0), Key::W(1), Key::W(3), Key::W(u64::MAX)];
        let bytes = [Key::empty(), Key::B(vec![0]), Key::B(vec![0, 0]), Key::B(vec![255])];
        for source in [&words, &bytes] {
            let mut keys = Keys::with_capacity(source.len());
            for k in source {
                keys = keys.pushed(k);
            }
            let mins = Mins::Shared(
                source
                    .iter()
                    .map(|k| match k {
                        Key::W(w) => Ends::W(*w, *w),
                        Key::B(_) => Ends::B(Arc::new((k.clone_key(), k.clone_key()))),
                    })
                    .collect(),
            );
            for hi in words.iter().chain(&bytes).chain([&Key::W(2), &Key::B(vec![0, 1])]) {
                for end in 0..=source.len() {
                    for start in 0..=end {
                        assert_eq!(span_end(&keys, start, end, hi), keys.lower_bound(start, end, hi));
                        assert_eq!(mins.partition(start, end, hi, false), keys.lower_bound(start, end, hi));
                        assert_eq!(mins.partition(start, end, hi, true), keys.upper_bound(start, end, hi));
                    }
                }
            }
        }
    }

    /// Keeps each leaf in memory: the page is the leaf itself.
    struct MemPages;

    impl Pages for MemPages {
        type Page = Leaf;

        fn store(&self, leaf: Arc<Leaf>) -> Result<Arc<Leaf>, StorageError> {
            Ok(leaf)
        }

        fn load(&self, r: &LeafRef<Leaf>) -> Result<Arc<Leaf>, StorageError> {
            Ok(r.page().clone())
        }
    }

    type MemTree = Tree<MemPages>;

    fn new_tree() -> MemTree {
        MemTree::new(&Arc::new(MemPages), schema()).unwrap()
    }

    struct Rng(u64);

    impl Rng {
        fn next(&mut self) -> u64 {
            let mut x = self.0;
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            self.0 = x;
            x
        }

        fn below(&mut self, n: u64) -> u64 {
            self.next() % n
        }
    }

    fn count_leaves(n: &Node<Leaf>) -> usize {
        match n {
            Node::Leaf(_) => 1,
            Node::Inner(x) => x.kids.iter().map(count_leaves).sum(),
        }
    }

    fn leaf_count(t: &MemTree) -> usize {
        t.root.as_ref().map_or(0, count_leaves)
    }

    fn schema() -> Vec<ColType> {
        vec![ColType::Int, ColType::Text]
    }

    fn row_for(k: i64, salt: u64) -> Vec<Value> {
        let a = if salt % 5 == 0 { Value::Null } else { Value::Int(k.wrapping_mul(3) ^ salt as i64) };
        let b = if salt % 7 == 0 { Value::Null } else { Value::Text(format!("v{}-{}", k, salt % 1000).into_bytes()) };
        vec![a, b]
    }

    fn random_batch(rng: &mut Rng, n: usize, lo: i64, span: u64, del_pct: u64) -> Batch {
        let mut b = Batch::new();
        for _ in 0..n {
            let k = lo + rng.below(span) as i64;
            let salt = rng.next();
            if rng.below(100) < del_pct {
                b.insert(k, None);
            } else {
                b.insert(k, Some(row_for(k, salt)));
            }
        }
        b
    }

    fn to_ops(b: &Batch) -> Vec<KeyOp> {
        b.iter().map(|(k, r)| KeyOp { key: Key::int(*k), row: r.clone() }).collect()
    }

    fn apply_model(m: &mut Model, b: &Batch) {
        for (k, r) in b {
            match r {
                Some(r) => {
                    m.insert(*k, r.clone());
                },
                None => {
                    m.remove(k);
                },
            }
        }
    }

    fn apply_both(t: &MemTree, m: &mut Model, b: &Batch) -> MemTree {
        apply_model(m, b);
        t.apply(&to_ops(b)).unwrap()
    }

    /// Structural walk: returns (first key, last key) of the subtree.
    fn walk(
        n: &Node<Leaf>,
        depth: usize,
        root: bool,
        leaf_depth: &mut Option<usize>,
        leaves: &mut usize,
        rows: &mut usize,
        prev: &mut Option<i64>,
    ) -> (i64, i64) {
        match n {
            Node::Leaf(l) => {
                let len = l.len();
                assert!(len >= 1 && len <= LEAF_MAX, "leaf size {}", len);
                if !root {
                    assert!(len >= LEAF_MIN, "non-root leaf of {} rows", len);
                }
                match leaf_depth {
                    Some(d) => assert_eq!(*d, depth, "leaves at different depths"),
                    None => *leaf_depth = Some(depth),
                }
                let page = l.page();
                for i in 0..page.len() {
                    let k = page.key(i).as_int().unwrap();
                    if let Some(p) = prev {
                        assert!(*p < k, "keys out of order");
                    }
                    *prev = Some(k);
                }
                *leaves += 1;
                *rows += len;
                let (a, b) = (page.key(0), page.key(len - 1));
                assert_eq!(l.first(), a);
                assert_eq!(l.last(), b);
                (a.as_int().unwrap(), b.as_int().unwrap())
            },
            Node::Inner(x) => {
                let m = x.kids.len();
                assert!(m >= 1 && m <= NODE_MAX, "inner fanout {}", m);
                assert_eq!(x.mins.len(), m);
                if root {
                    assert!(m >= 2, "root with a single child");
                } else {
                    assert!(m >= NODE_MIN, "non-root inner node with {} kids", m);
                }
                let mut first = None;
                let mut last = 0;
                for (i, c) in x.kids.iter().enumerate() {
                    let (f, l) = walk(c, depth + 1, false, leaf_depth, leaves, rows, prev);
                    assert_eq!(x.mins.get(i).as_int(), Some(f), "separator mismatch");
                    if first.is_none() {
                        first = Some(f);
                    }
                    last = l;
                }
                (first.unwrap(), last)
            },
        }
    }

    /// Returns (height, leaves).
    fn check_shape(t: &MemTree, m: &Model) -> (usize, usize) {
        assert_eq!(t.row_count(), m.len());
        match &t.root {
            None => {
                assert!(m.is_empty());
                assert_eq!(leaf_count(t), 0);
                (0, 0)
            },
            Some(n) => {
                let mut ld = None;
                let mut leaves = 0;
                let mut rows = 0;
                let mut prev = None;
                walk(n, 0, true, &mut ld, &mut leaves, &mut rows, &mut prev);
                assert_eq!(rows, m.len());
                assert_eq!(leaves, leaf_count(t));
                let h = ld.unwrap();
                // Non-root leaves hold >= LEAF_MIN rows and non-root inner
                // nodes have >= NODE_MIN kids, so the height is logarithmic.
                let mut cap = 1usize; // leaves reachable at height h (lower bound)
                for lvl in 0..h {
                    cap = cap.saturating_mul(if lvl == 0 { 2 } else { NODE_MIN });
                }
                assert!(h == 0 || cap <= leaves, "height {} too large for {} leaves", h, leaves);
                (h, leaves)
            },
        }
    }

    /// The rows of the half-open key range `[lo, hi)` (`hi` `None`: no upper
    /// bound).
    fn scan_keys(t: &MemTree, lo: &Key, hi: &Option<Key>) -> Vec<(i64, Vec<Value>)> {
        let mut out = Vec::new();
        for s in t.scan(lo, hi, std::alloc::Global).unwrap() {
            assert!(s.start < s.end && s.end <= s.leaf.len(), "empty or bad slice");
            for i in s.start..s.end {
                out.push((s.leaf.key(i).as_int().unwrap(), s.leaf.row(i).unwrap()));
            }
        }
        out
    }

    /// The rows with keys in the inclusive integer range `[lo, hi]`.
    fn scan_rows(t: &MemTree, lo: i64, hi: i64) -> Vec<(i64, Vec<Value>)> {
        let h = if hi == i64::MAX { None } else { Some(Key::int(hi + 1)) };
        scan_keys(t, &Key::int(lo), &h)
    }

    fn scan_all(t: &MemTree) -> Vec<LeafSlice> {
        t.scan(&Key::empty(), &None, std::alloc::Global).unwrap()
    }

    fn check(t: &MemTree, m: &Model) {
        check_shape(t, m);
        assert_eq!(t.page_count(), leaf_count(t));
        let all = scan_rows(t, i64::MIN, i64::MAX);
        let want: Vec<(i64, Vec<Value>)> = m.iter().map(|(k, v)| (*k, v.clone())).collect();
        assert_eq!(all, want);
        assert_eq!(scan_keys(t, &Key::empty(), &None), want);
        assert_eq!(t.max_key().unwrap().map(|k| k.as_int().unwrap()), m.keys().next_back().copied());
        assert_eq!(t.schema_exec(), schema().as_slice());
    }

    fn check_gets(t: &MemTree, m: &Model, rng: &mut Rng, lo: i64, span: u64, n: usize) {
        for _ in 0..n {
            let k = lo + rng.below(span) as i64;
            assert_eq!(t.get(&Key::int(k)).unwrap(), m.get(&k).cloned(), "get({})", k);
        }
    }

    /// Recompute payload from the model, independent of the page's
    /// offsets and of the splitter. Keep an older version live while
    /// editing, splitting and deleting across the page boundaries.
    #[test]
    fn wide_edits_bound_page_payload() {
        let mut rng = Rng(0xbeef_ffff_0123_5678);
        let mut model = Model::new();
        let mut tree = new_tree();
        for round in 0..32 {
            let mut batch = Batch::new();
            for i in 0..if round == 0 { 1800 } else { 23 } {
                let k = if round == 0 { i } else { rng.below(2000) as i64 };
                let width = match rng.below(100) {
                    0 if round != 0 => LEAF_PAYLOAD + 37,
                    1..=4 => 17000,
                    _ => rng.below(4096) as usize,
                };
                let row = if round != 0 && rng.below(4) == 0 {
                    None
                } else {
                    let v = if rng.below(7) == 0 { Value::Null } else { Value::Text(vec![round; width]) };
                    Some(vec![Value::Int(k), v])
                };
                batch.insert(k, row);
            }
            let old = tree.snapshot();
            let previous = model.clone();
            tree = apply_both(&tree, &mut model, &batch);
            for (version, expected) in [(&old, &previous), (&tree, &model)] {
                assert_eq!(version.page_count(), leaf_count(version));
                let mut rows = expected.iter();
                for slice in scan_all(version) {
                    let leaf = &slice.leaf;
                    let mut size = 0;
                    for i in 0..leaf.len() {
                        let (key, row) = rows.next().unwrap();
                        assert_eq!(leaf.key(i), Key::int(*key));
                        assert_eq!(&leaf.row(i).unwrap(), row);
                        size += 8
                            + 2 * 9
                            + match &row[1] {
                                Value::Text(t) => t.len(),
                                _ => 0,
                            };
                    }
                    assert!(size <= LEAF_PAYLOAD || leaf.len() == 1, "{size} bytes, {} rows", leaf.len());
                }
                assert!(rows.next().is_none());
            }
        }
    }

    /// Compare the actual page boundaries against the same ranges of
    /// the independent row model. A replacement must have exactly the
    /// bytes of a fresh page, including null masks and text offsets.
    fn check_replacement(tree: &MemTree, model: &Model, key: &impl Fn(i64) -> Key) {
        let mut expected = model.iter();
        for slice in scan_all(tree) {
            let leaf = &slice.leaf;
            assert_eq!((slice.start, slice.end), (0, leaf.len()));
            let mut keys = Vec::new();
            let mut rows = Vec::new();
            for i in 0..leaf.len() {
                let (&k, row) = expected.next().unwrap();
                keys.push(key(k));
                rows.push(row.clone());
                assert_eq!(leaf.key(i), keys[i]);
                assert_eq!(&leaf.row(i).unwrap(), row, "key {k}, slot {i}");
            }
            let fresh = Leaf::from_rows(tree.schema_exec(), &keys, &rows);
            let mut want = Vec::new();
            let mut got = Vec::new();
            fresh.encode(&mut want);
            leaf.encode(&mut got);
            assert_eq!(got.len(), want.len());
            assert_eq!(got.iter().zip(want).position(|(&a, b)| a != b), None, "first unequal byte");
        }
        assert!(expected.next().is_none());
    }

    #[test]
    fn replacement_pages_match_fresh_rows_across_versions() {
        for bytes in [false, true] {
            let key = |k: i64| {
                let word = Key::int(k);
                if !bytes {
                    return word;
                }
                let mut b = word.to_bytes();
                b.extend_from_slice(&[0, 0xff, 0][..k as usize % 4]);
                Key::B(b)
            };
            let schema = vec![ColType::Int, ColType::Text, ColType::Int, ColType::Text];
            let mut tree = MemTree::new(&Arc::new(MemPages), schema).unwrap();
            let mut model = Model::new();
            let mut snapshots = Vec::new();
            let mut apply = |tree: &MemTree, model: &mut Model, batch: Batch| {
                let ops: Vec<_> = batch.iter().map(|(&k, row)| KeyOp { key: key(k), row: row.clone() }).collect();
                let next = tree.apply(&ops).unwrap();
                apply_model(model, &batch);
                check_replacement(&next, model, &key);
                snapshots.push((next.snapshot(), model.clone()));
                next
            };
            let initial = (0..LEAF_MAX as i64)
                .map(|i| {
                    let mut row = row_for(i, i as u64);
                    row.extend([Value::Int(i), Value::Text(i.to_le_bytes().to_vec())]);
                    (i * 2, Some(row))
                })
                .collect();
            tree = apply(&tree, &mut model, initial);
            assert_eq!(tree.page_count(), 1);
            let mut rng = Rng(0x4567_1d3b);
            // Change just one column per batch. Leave long runs and
            // untouched columns through multiple intermediate versions.
            for round in 0..20 {
                let mut edits = Batch::new();
                let col = round % 4;
                let n = if round < 8 { 0 } else { 1 + rng.below(25) };
                for _ in 0..n {
                    let k = 2 * rng.below(LEAF_MAX as u64) as i64;
                    let mut row = model[&k].clone();
                    row[col] = match (col % 2, rng.below(5)) {
                        (_, 0) => Value::Null,
                        (0, 1) => Value::Int(0),
                        (0, _) => Value::Int(rng.next() as i64),
                        (_, 1) => Value::Text(Vec::new()),
                        _ => Value::Text(vec![round as u8; rng.below(100) as usize]),
                    };
                    edits.insert(k, Some(row));
                }
                // Null and zero (or empty text) can have identical stored
                // payloads. The validity bit alone distinguishes them.
                let mut first = model[&0].clone();
                first[col] = match (round / 4 % 2, col % 2) {
                    (1, _) => Value::Null,
                    (_, 0) => Value::Int(0),
                    _ => Value::Text(Vec::new()),
                };
                edits.insert(0, Some(first));
                tree = apply(&tree, &mut model, edits);
            }
            // Same cardinality, and the put agrees with the row at its
            // output slot. A retained run moves right and then left.
            let right = Batch::from([(1, Some(model[&2].clone())), (6, None)]);
            tree = apply(&tree, &mut model, right);
            let left = Batch::from([(1, None), (6, Some(model[&4].clone()))]);
            tree = apply(&tree, &mut model, left);
            let swapped = Batch::from([(2, Some(model[&8].clone())), (8, Some(model[&2].clone()))]);
            tree = apply(&tree, &mut model, swapped);
            // Overflow the leaf, then shrink its left child to one row.
            // Rebalancing has to preserve rows from both siblings.
            let extra = Batch::from([(1, Some(model[&2].clone()))]);
            tree = apply(&tree, &mut model, extra);
            assert_eq!(tree.page_count(), 2);
            let left = scan_all(&tree)[0].leaf.len();
            let shrink = model.keys().skip(1).take(left - 1).map(|&k| (k, None)).collect();
            tree = apply(&tree, &mut model, shrink);
            assert_eq!(tree.page_count(), 1);
            drop(tree);
            for (old, expected) in snapshots.into_iter().rev() {
                check_replacement(&old, &expected, &key);
            }
        }
    }

    #[test]
    fn random_batches_match_model() {
        for seed in [1u64, 7, 42, 2024] {
            let mut rng = Rng(0x9E37_79B9_7F4A_7C15 ^ seed);
            let mut t = new_tree();
            let mut m = Model::new();
            let mut snaps: Vec<(MemTree, Model)> = Vec::new();
            let span = 6000;
            for round in 0..120 {
                let n = match rng.below(10) {
                    0 => 3000,
                    1..=3 => 1 + rng.below(5) as usize,
                    _ => 1 + rng.below(700) as usize,
                };
                let del = if round % 3 == 0 { 60 } else { 25 };
                let b = random_batch(&mut rng, n, -3000, span, del);
                t = apply_both(&t, &mut m, &b);
                check(&t, &m);
                check_gets(&t, &m, &mut rng, -3100, span + 200, 200);
                if round % 15 == 0 {
                    snaps.push((t.snapshot(), m.clone()));
                }
            }
            // Old versions are unaffected by later applies.
            for (st, sm) in &snaps {
                check(st, sm);
            }
        }
    }

    #[test]
    fn bulk_insert_splits_and_point_ops() {
        let mut t = new_tree();
        let mut m = Model::new();
        let mut b = Batch::new();
        for k in 0..100_000i64 {
            b.insert(k * 2, Some(row_for(k * 2, k as u64)));
        }
        t = apply_both(&t, &mut m, &b);
        let (h, leaves) = check_shape(&t, &m);
        assert!(leaves >= 100_000 / LEAF_MAX && leaves <= 100_000 / LEAF_TARGET + 1);
        assert!(h >= 1 && h <= 3, "height {}", h);
        check(&t, &m);
        // Fill the odd keys of one dense region: forces repeated leaf splits.
        let mut rng = Rng(99);
        for step in 0..20 {
            let mut b = Batch::new();
            for k in 0..300i64 {
                let key = 2 * (10_000 + step * 300 + k) + 1;
                b.insert(key, Some(row_for(key, rng.next())));
            }
            t = apply_both(&t, &mut m, &b);
            check_shape(&t, &m);
        }
        check(&t, &m);
        check_gets(&t, &m, &mut rng, -10, 200_020, 5000);
        assert_eq!(t.get(&Key::int(-1)).unwrap(), None);
        assert_eq!(t.get(&Key::int(200_001)).unwrap(), None);
        assert_eq!(t.get(&Key::empty()).unwrap(), None);
    }

    #[test]
    fn delete_to_empty_and_refill() {
        let mut rng = Rng(5);
        let mut t = new_tree();
        let mut m = Model::new();
        for c in 0..20i64 {
            let mut b = Batch::new();
            for k in 0..1000i64 {
                let key = c * 1000 + k;
                b.insert(key, Some(row_for(key, rng.next())));
            }
            t = apply_both(&t, &mut m, &b);
        }
        check(&t, &m);
        let full = t.snapshot();
        let full_m = m.clone();
        // Random deletes until empty.
        while !m.is_empty() {
            let mut b = Batch::new();
            let n = 1 + rng.below(1500);
            for _ in 0..n {
                b.insert(rng.below(20_000) as i64, None);
            }
            // Make sure we make progress with some existing key too.
            let k = *m.keys().nth(rng.below(m.len() as u64) as usize).unwrap();
            b.insert(k, None);
            t = apply_both(&t, &mut m, &b);
            check(&t, &m);
        }
        assert!(t.root.is_none());
        assert_eq!(leaf_count(&t), 0);
        assert_eq!(t.max_key().unwrap(), None);
        assert!(scan_all(&t).is_empty());
        assert_eq!(t.get(&Key::int(5)).unwrap(), None);
        // Delete everything in one batch.
        let mut b = Batch::new();
        for k in 0..20_000i64 {
            b.insert(k, None);
        }
        let mut m2 = full_m.clone();
        let t2 = apply_both(&full, &mut m2, &b);
        assert!(m2.is_empty());
        check(&t2, &m2);
        assert!(t2.root.is_none());
        // The snapshot is untouched.
        check(&full, &full_m);
        // Deleting from an empty tree is a no-op; refill works.
        let t3 = apply_both(&t2, &mut m2, &b);
        check(&t3, &m2);
        let mut b = Batch::new();
        b.insert(7, Some(row_for(7, 1)));
        let t4 = apply_both(&t3, &mut m2, &b);
        check(&t4, &m2);
        assert_eq!(t4.get(&Key::int(7)).unwrap(), Some(row_for(7, 1)));
    }

    fn leaf_ptrs(n: &Node<Leaf>, out: &mut Vec<*const Leaf>) {
        match n {
            Node::Leaf(l) => out.push(Arc::as_ptr(l.page())),
            Node::Inner(x) => {
                for c in x.kids.iter() {
                    leaf_ptrs(c, out);
                }
            },
        }
    }

    #[test]
    fn copy_on_write_shares_untouched_leaves() {
        let mut t = new_tree();
        let mut m = Model::new();
        let mut b = Batch::new();
        for k in 0..200_000i64 {
            b.insert(k, Some(row_for(k, k as u64)));
        }
        t = apply_both(&t, &mut m, &b);
        let old = t.snapshot();
        let old_m = m.clone();
        let mut before = Vec::new();
        leaf_ptrs(old.root.as_ref().unwrap(), &mut before);
        // One update, one insert and one delete in three different leaves.
        let mut b = Batch::new();
        b.insert(10, Some(row_for(10, 777)));
        b.insert(100_000, None);
        b.insert(250_000, Some(row_for(250_000, 3)));
        let t2 = apply_both(&old, &mut m, &b);
        check(&t2, &m);
        check(&old, &old_m);
        let mut after = Vec::new();
        leaf_ptrs(t2.root.as_ref().unwrap(), &mut after);
        let shared = after.iter().filter(|p| before.contains(p)).count();
        assert!(shared + 3 >= before.len(), "only {} of {} leaves shared", shared, before.len());
        assert!(after.len() <= before.len() + 1);
        // An empty batch shares the whole tree.
        let t3 = old.apply(&[]).unwrap();
        let mut same = Vec::new();
        leaf_ptrs(t3.root.as_ref().unwrap(), &mut same);
        assert_eq!(same, before);
    }

    #[test]
    fn windows_cross_parents_without_skips_or_duplicate_pins() {
        let ops: Vec<_> =
            (0..100_000i64).map(|i| KeyOp { key: Key::int(i * 3), row: Some(row_for(i * 3, 7)) }).collect();
        let tree = new_tree().apply(&ops).unwrap();
        assert!(scan_all(&tree).len() > NODE_MAX);
        let mut rng = Rng(8844);
        for pages in [0, 1, 2, 7, 32, 63, 64, 101, 1024] {
            for j in 0..24 {
                let mut lo = if j == 0 { Key::empty() } else { Key::int(rng.below(310_000) as i64) };
                let hi = (j % 4 != 0).then(|| Key::int(rng.below(310_000) as i64));
                let expected = tree.scan(&lo, &hi, std::alloc::Global).unwrap();
                let mut seen = 0;
                loop {
                    let split = tree.split_scan(&lo, &hi, pages);
                    let end = split.clone().or_else(|| hi.clone());
                    let slices = tree.scan(&lo, &end, std::alloc::Global).unwrap();
                    assert!(slices.len() <= pages.max(1));
                    for s in slices {
                        let e = &expected[seen];
                        assert!(Arc::ptr_eq(&s.leaf, &e.leaf));
                        assert_eq!((s.start, s.end), (e.start, e.end));
                        seen += 1;
                    }
                    let Some(k) = split else { break };
                    assert!(key_less(&lo, &k));
                    lo = k;
                }
                assert_eq!(seen, expected.len());
            }
        }
    }

    #[test]
    fn scans_match_model() {
        let mut rng = Rng(31337);
        let mut t = new_tree();
        let mut m = Model::new();
        for _ in 0..10 {
            let b = random_batch(&mut rng, 4000, -50_000, 100_000, 10);
            t = apply_both(&t, &mut m, &b);
        }
        let mut b = Batch::new();
        for k in [i64::MIN, i64::MIN + 1, i64::MAX - 1, i64::MAX] {
            b.insert(k, Some(row_for(k, 9)));
        }
        t = apply_both(&t, &mut m, &b);
        check(&t, &m);
        assert_eq!(t.max_key().unwrap(), Some(Key::int(i64::MAX)));
        assert_eq!(t.get(&Key::int(i64::MIN)).unwrap(), Some(row_for(i64::MIN, 9)));
        let mut cases: Vec<(i64, i64)> = vec![
            (i64::MIN, i64::MAX),
            (i64::MIN, i64::MIN),
            (i64::MAX, i64::MAX),
            (0, 0),
            (10, -10),
            (i64::MAX, i64::MIN),
            (-60_000, 60_000),
        ];
        for _ in 0..500 {
            let a = -60_000 + rng.below(120_000) as i64;
            let wide = rng.below(4) == 0;
            let w = rng.below(if wide { 50_000 } else { 2_000 }) as i64;
            cases.push((a, a + w));
            cases.push((a + w, a));
        }
        // Ranges that start or end on a leaf's first or last key, or one
        // past it: a scan searches a leaf's keys only on a side where the
        // range cuts it.
        let bounds: Vec<(i64, i64)> = scan_all(&t)
            .iter()
            .map(|s| (s.leaf.key(s.start).as_int().unwrap(), s.leaf.key(s.end - 1).as_int().unwrap()))
            .collect();
        assert!(bounds.len() > 8, "too few leaves: {}", bounds.len());
        for (i, &(f, l)) in bounds.iter().enumerate() {
            let (pf, pl) = bounds[i.saturating_sub(1)];
            let (nf, nl) = bounds[(i + 1).min(bounds.len() - 1)];
            for lo in [f, f.saturating_add(1), f.saturating_sub(1), pl, pf] {
                for hi in [l, l.saturating_sub(1), l.saturating_add(1), nf, nl] {
                    cases.push((lo, hi));
                }
            }
        }
        for (lo, hi) in cases {
            let got = scan_rows(&t, lo, hi);
            let want: Vec<(i64, Vec<Value>)> =
                if lo <= hi { m.range(lo..=hi).map(|(k, v)| (*k, v.clone())).collect() } else { Vec::new() };
            assert_eq!(got, want, "scan({}, {})", lo, hi);
        }
        // Byte-key bounds against a word tree: the empty key is before
        // every key, and a key one byte longer than a word sorts right
        // after that word.
        let all: Vec<(i64, Vec<Value>)> = m.iter().map(|(k, v)| (*k, v.clone())).collect();
        assert_eq!(scan_keys(&t, &Key::empty(), &Some(Key::empty())), Vec::new());
        let mut b5 = Key::int(0).to_bytes();
        b5.push(0);
        let want: Vec<(i64, Vec<Value>)> = m.range(1..).map(|(k, v)| (*k, v.clone())).collect();
        assert_eq!(scan_keys(&t, &Key::B(b5.clone()), &None), want);
        let want: Vec<(i64, Vec<Value>)> = m.range(..=0).map(|(k, v)| (*k, v.clone())).collect();
        assert_eq!(scan_keys(&t, &Key::empty(), &Some(Key::B(b5))), want);
        assert_eq!(scan_keys(&t, &Key::B(Key::int(0).to_bytes()), &None).len(), m.range(0..).count());
        assert_eq!(scan_keys(&t, &Key::empty(), &None), all);
    }

    #[test]
    fn sequential_appends_keep_leaves_full() {
        let mut rng = Rng(8);
        let mut t = new_tree();
        let mut m = Model::new();
        let mut next = 0i64;
        for _ in 0..400 {
            let mut b = Batch::new();
            for _ in 0..(1 + rng.below(100)) {
                b.insert(next, Some(row_for(next, rng.next())));
                next += 1;
            }
            t = apply_both(&t, &mut m, &b);
        }
        check(&t, &m);
        let (_, leaves) = check_shape(&t, &m);
        assert!(leaves <= m.len() / LEAF_TARGET + 1, "{} leaves for {} rows", leaves, m.len());
    }

    /// A page store that fails once a budget of stores or loads runs out.
    struct FlakyPages {
        stores: AtomicUsize,
        loads: AtomicUsize,
    }

    fn take(n: &AtomicUsize) -> bool {
        let v = n.load(Ordering::SeqCst);
        if v > 0 {
            n.store(v - 1, Ordering::SeqCst);
        }
        v > 0
    }

    impl Pages for FlakyPages {
        type Page = Leaf;

        fn store(&self, leaf: Arc<Leaf>) -> Result<Arc<Leaf>, StorageError> {
            if take(&self.stores) {
                Ok(leaf)
            } else {
                Err(StorageError::Io)
            }
        }

        fn load(&self, r: &LeafRef<Leaf>) -> Result<Arc<Leaf>, StorageError> {
            if take(&self.loads) {
                Ok(r.page().clone())
            } else {
                Err(StorageError::Corrupt)
            }
        }
    }

    #[test]
    fn misses_above_a_leaf_require_no_page_read() {
        for n in [1, LEAF_TARGET, LEAF_MAX + 1] {
            for bytes in [false, true] {
                let pages = Arc::new(FlakyPages { stores: AtomicUsize::new(usize::MAX), loads: AtomicUsize::new(0) });
                let empty = Tree::new(&pages, vec![]).unwrap();
                let key = |i: usize| {
                    let k = Key::int(i as i64);
                    if bytes {
                        Key::B(k.to_bytes())
                    } else {
                        k
                    }
                };
                let put = |i| KeyOp { key: key(i), row: Some(vec![]) };
                let base = empty.apply(&(0..n).map(put).collect::<Vec<_>>()).unwrap();
                assert!(empty.max_key_handle().unwrap().is_none());
                let max = base.max_key_handle().unwrap().unwrap();
                // Identical byte views must not turn a byte key into an
                // integer floor. Neither shape may fault in the page.
                assert_eq!(max.key(), &key(n - 1));
                assert_eq!(max.key().as_int().is_none(), bytes);
                assert_eq!(matches!(max, KeyHandle::Borrowed(_)), bytes);
                for i in n..n + LEAF_TARGET {
                    assert_eq!(base.get(&key(i)).unwrap(), None);
                }
                // Equality cannot be skipped. An unreadable page must fail.
                assert!(matches!(base.get(&key(n - 1)), Err(StorageError::Corrupt)));
                pages.loads.store(1, Ordering::SeqCst);
                assert_eq!(base.get(&key(n - 1)).unwrap(), Some(vec![]));
            }
        }
    }

    #[test]
    fn short_narrow_suffix_does_not_create_a_tiny_leaf() {
        for n in [LEAF_TARGET, LEAF_MAX + 1] {
            let pages = Arc::new(FlakyPages { stores: AtomicUsize::new(usize::MAX), loads: AtomicUsize::new(0) });
            let empty = Tree::new(&pages, vec![]).unwrap();
            let put = |i: usize| KeyOp { key: Key::int(i as i64), row: Some(vec![]) };
            let base = empty.apply(&(0..n).map(put).collect::<Vec<_>>()).unwrap();
            pages.loads.store(1, Ordering::SeqCst);
            pages.stores.store(1, Ordering::SeqCst);
            let next = base.apply(&[put(n)]).unwrap();
            assert_eq!(next.page_count(), base.page_count());
            assert_eq!(next.row_count(), n + 1);
        }
    }

    #[test]
    fn disjoint_suffix_crossing_the_byte_target_preserves_the_tail() {
        for (n, extra, width) in [(400, 96, 512), (48, 16, 4096)] {
            for bytes in [false, true] {
                let pages = Arc::new(FlakyPages { stores: AtomicUsize::new(2), loads: AtomicUsize::new(0) });
                let empty = Tree::new(&pages, schema()).unwrap();
                let put = |i: usize| {
                    let k = Key::int(i as i64);
                    let key = if bytes { Key::B(k.to_bytes()) } else { k };
                    KeyOp { key, row: Some(vec![Value::Int(i as i64), Value::Text(vec![i as u8; width])]) }
                };
                let ops: Vec<_> = (0..n + extra).map(put).collect();
                let base = empty.apply(&ops[..n]).unwrap();
                // The largest fitting prefix still needs the old page.
                // Replacing its last key needs it, regardless of bytes.
                let fit = LEAF_PAYLOAD / (width + 26);
                assert!(n + 1 < fit && fit < n + extra);
                assert!(matches!(base.apply(&ops[n..fit]), Err(StorageError::Corrupt)));
                assert!(matches!(base.apply(&ops[n - 1..]), Err(StorageError::Corrupt)));
                if bytes {
                    assert!(matches!(base.apply(&ops[n..]), Err(StorageError::Corrupt)));
                    continue;
                }
                // A late byte key must disqualify even a prefix already over budget.
                let mut mixed: Vec<_> = (n..n + extra).map(put).collect();
                mixed.push(KeyOp {
                    key: Key::B(vec![0xff; ROUTING_KEY + 1]),
                    row: Some(vec![Value::Int(i64::MAX), Value::Text(vec![])]),
                });
                assert!(matches!(base.apply(&mixed), Err(StorageError::Corrupt)));
                let next = base.apply(&ops[n..]).unwrap();
                assert_eq!(next.page_count(), 2);
                assert_eq!(next.row_count(), ops.len());
                pages.loads.store(usize::MAX, Ordering::SeqCst);
                for (i, op) in ops.iter().enumerate() {
                    assert_eq!(next.get(&op.key).unwrap(), op.row);
                    assert_eq!(base.get(&op.key).unwrap().is_some(), i < n);
                }
            }
        }
    }

    #[test]
    fn short_suffix_cannot_pin_one_giant_endpoint_per_batch() {
        let mut tree = MemTree::new(&Arc::new(MemPages), vec![ColType::Text]).unwrap();
        for group in 0..8u8 {
            if group > 0 {
                let mut key = vec![group, 0];
                key.resize(190 * 1024, 0);
                tree = tree.apply(&[KeyOp { key: Key::B(key), row: Some(vec![Value::Text(vec![])]) }]).unwrap();
            }
            // The first suffix plus a giant fits in one page, but the
            // next suffix would cross the byte target with a giant last.
            let suffix: Vec<_> = (1..=16)
                .map(|j| KeyOp { key: Key::B(vec![group, j]), row: Some(vec![Value::Text(vec![j; 4096])]) })
                .collect();
            tree = tree.apply(&suffix).unwrap();
            assert_eq!(tree.page_count(), 1);
            assert_eq!(tree.row_count(), 17 * (group as usize + 1) - 1);
        }
    }

    #[test]
    fn disjoint_suffix_preserves_the_full_leaf_without_io() {
        for width in [LEAF_PAYLOAD / LEAF_TARGET - 8, 4097] {
            let pages = Arc::new(FlakyPages { stores: AtomicUsize::new(1), loads: AtomicUsize::new(0) });
            let empty = Tree::new(&pages, vec![]).unwrap();
            let key = |i: usize| {
                let mut bytes = vec![3; width];
                bytes.extend_from_slice(&i.to_be_bytes());
                Key::B(bytes)
            };
            let put = |i| KeyOp { key: key(i), row: Some(vec![]) };
            let delete = |i| KeyOp { key: key(i), row: None };
            let base = empty.apply(&(0..LEAF_TARGET).map(put).collect::<Vec<_>>()).unwrap();
            // The first missing key is strictly beyond the stored range.
            let n = LEAF_TARGET;
            let same = base.apply(&[delete(n)]).unwrap();
            assert_eq!(same.page_count(), 1);
            // Equality at the boundary still needs the old page.
            assert!(matches!(base.apply(&[delete(n - 1)]), Err(StorageError::Corrupt)));
            pages.stores.store(1, Ordering::SeqCst);
            let next = same.apply(&[delete(n), put(n + 1), put(n + 2)]).unwrap();
            assert_eq!(next.page_count(), 2);
            assert_eq!(next.row_count(), n + 2);
            pages.loads.store(usize::MAX, Ordering::SeqCst);
            assert_eq!(base.get(&key(n + 1)).unwrap(), None);
            assert_eq!(next.get(&key(n - 1)).unwrap(), Some(vec![]));
            assert_eq!(next.get(&key(n)).unwrap(), None);
            assert_eq!(next.get(&key(n + 1)).unwrap(), Some(vec![]));
        }
    }

    #[test]
    fn unrelated_small_siblings_keep_their_handles() {
        let pages = Arc::new(FlakyPages { stores: AtomicUsize::new(usize::MAX), loads: AtomicUsize::new(0) });
        let empty = Tree::new(&pages, schema()).unwrap();
        let op = |k, v| {
            let width = if k == 510 || k == 513 { LEAF_PAYLOAD - 26 } else { 1 };
            KeyOp { key: Key::int(k), row: Some(vec![Value::Int(v), Value::Text(vec![42; width])]) }
        };
        let base = empty.apply(&(0..1025).map(|k| op(k, 0)).collect::<Vec<_>>()).unwrap();
        pages.stores.store(1, Ordering::SeqCst);
        pages.loads.store(1, Ordering::SeqCst);
        let changed = base.apply(&[op(0, 1)]).unwrap();
        assert_eq!(changed.row_count(), 1025);
    }

    #[test]
    fn collapsing_inner_keeps_unrelated_short_pages() {
        let pages = Arc::new(FlakyPages { stores: AtomicUsize::new(usize::MAX), loads: AtomicUsize::new(0) });
        let empty = Tree::new(&pages, schema()).unwrap();
        let ops: Vec<_> = (0..1025)
            .map(|k| {
                let width = if matches!(k, 0..=39 | 510 | 513..=537) { LEAF_PAYLOAD - 26 } else { 1 };
                KeyOp { key: Key::int(k), row: Some(vec![Value::Int(k), Value::Text(vec![42; width])]) }
            })
            .collect();
        let base = empty.apply(&ops).unwrap();
        assert_eq!(base.page_count(), 70);
        // Only the 31 deleted pages may be read. The adjacent 511
        // and 512 singletons in the unchanged sibling stay untouched.
        pages.loads.store(31, Ordering::SeqCst);
        pages.stores.store(0, Ordering::SeqCst);
        let deletes: Vec<_> = (0..31).map(|k| KeyOp { key: Key::int(k), row: None }).collect();
        let next = base.apply(&deletes).unwrap();
        assert_eq!(next.page_count(), 39);
        assert_eq!(next.row_count(), 994);
    }

    #[test]
    fn deletes_cannot_expose_an_entire_level_of_giant_keys() {
        let empty = MemTree::new(&Arc::new(MemPages), vec![]).unwrap();
        let ops: Vec<_> = (0u32..192)
            .map(|i| {
                let mut k = i.to_be_bytes().to_vec();
                if i % 3 == 1 {
                    k.resize(LEAF_PAYLOAD + 1, 255);
                }
                KeyOp { key: Key::B(k), row: Some(vec![]) }
            })
            .collect();
        let tree = empty.apply(&ops).unwrap();
        let deletes: Vec<_> = ops
            .iter()
            .enumerate()
            .filter(|(i, _)| i % 3 != 1)
            .map(|(_, op)| KeyOp { key: op.key.clone_key(), row: None })
            .collect();
        let changed = tree.apply(&deletes).unwrap();
        assert_eq!(changed.row_count(), 64);
        assert_eq!(changed.page_count(), 1);
    }

    #[test]
    fn oversized_minima_share_endpoints_across_pinned_versions() {
        // Only the first key of each candidate is wide. This makes the
        // directory much larger than the rest of the narrow keys.
        let key = |i: usize| {
            let mut k = i.to_be_bytes().to_vec();
            if i % LEAF_TARGET == 0 {
                k.resize(ROUTING_KEY + 1, 255);
            }
            Key::B(k)
        };
        let empty = MemTree::new(&Arc::new(MemPages), vec![]).unwrap();
        let put = |i| KeyOp { key: key(i), row: Some(vec![]) };
        let n = (NODE_MAX + 2) * LEAF_TARGET;
        let base = empty.apply(&(0..n).map(put).collect::<Vec<_>>()).unwrap();
        assert_eq!(base.page_count(), NODE_MAX + 1);
        let k = LEAF_TARGET * 5;
        let next = base.apply(&[KeyOp { key: key(k + 1), row: None }]).unwrap();
        assert_eq!(next.get(&key(k + 1)).unwrap(), None);
        assert_eq!(base.get(&key(k + 1)).unwrap(), Some(vec![]));
        for tree in [&base, &next] {
            let Some(Node::Inner(root)) = &tree.root else { panic!("expected multiple levels") };
            let Mins::Shared(mins) = &root.mins else { panic!("copied wide routing keys") };
            for (i, child) in root.kids.iter().enumerate() {
                let Node::Inner(x) = child else { panic!("expected inner child") };
                let Mins::Shared(kids) = &x.mins else { panic!("copied wide child keys") };
                let (Ends::B(a), Ends::B(b)) = (&mins[i], &kids[0]) else { panic!("expected bytes") };
                assert!(Arc::ptr_eq(a, b));
                for (j, leaf) in x.kids.iter().enumerate() {
                    let Node::Leaf(l) = leaf else { panic!("expected leaf") };
                    let (Ends::B(a), Ends::B(b)) = (&kids[j], l.shared_ends()) else { panic!("expected bytes") };
                    assert!(Arc::ptr_eq(a, &b));
                }
            }
            let mut lo = Key::empty();
            let mut seen = 0;
            loop {
                let hi = tree.split_scan(&lo, &None, 1);
                let pages = tree.scan(&lo, &hi, std::alloc::Global).unwrap();
                assert_eq!(pages.len(), 1);
                seen += pages[0].end - pages[0].start;
                let Some(end) = hi else { break };
                lo = end;
            }
            assert_eq!(seen, tree.row_count());
        }
    }

    #[test]
    fn giant_common_prefix_does_not_multiply_routing_keys() {
        for count in [32u32, 64, 65] {
            let empty = MemTree::new(&Arc::new(MemPages), vec![]).unwrap();
            let ops: Vec<_> = (0..count)
                .map(|i| {
                    let mut k = vec![255; 160 * 1024 - 4];
                    k.extend(i.to_be_bytes());
                    KeyOp { key: Key::B(k), row: Some(vec![]) }
                })
                .collect();
            let tree = empty.apply(&ops).unwrap();
            assert_eq!(leaf_count(&tree), 1, "promoted {count} giant keys");
            let max = tree.max_key_handle().unwrap().unwrap();
            assert!(matches!(max, KeyHandle::Borrowed(_)));
            assert_eq!(max.key(), &ops.last().unwrap().key);
            let delete = KeyOp { key: ops[7].key.clone_key(), row: None };
            let next = tree.apply(&[delete]).unwrap();
            assert_eq!(leaf_count(&next), 1);
            assert_eq!(tree.get(&ops[7].key).unwrap(), Some(vec![]));
            assert_eq!(next.get(&ops[7].key).unwrap(), None);
        }
    }

    #[test]
    fn wide_bulk_text_budget_is_shared_across_columns() {
        let schema = [ColType::Text, ColType::Text];
        let keys = [Key::int(0), Key::int(1)];
        let row = vec![Value::Text(vec![0; 3]), Value::Text(vec![1; 2])];
        let ps = [Piece::Put(&keys[0], &row), Piece::Put(&keys[1], &row)];
        // Six bytes in one column, four in the other. Neither alone
        // exceeds the smaller budget.
        assert!(Leaf::try_from_source(&schema, &ps, None, 10, ROUTING_KEY).is_some());
        assert!(Leaf::try_from_source(&schema, &ps, None, 9, ROUTING_KEY).is_none());
    }

    /// Compare the bulk path with the actual materialized payload, including
    /// exact fits, NULLs, a single oversized value and a late giant key.
    #[test]
    fn wide_bulk_puts_match_materialized_ranges() {
        let schema = [ColType::Int, ColType::Text, ColType::Text];
        for giant in [None, Some(15)] {
            let keys: Vec<_> =
                (0..20u8).map(|i| Key::B(vec![i; if giant == Some(i) { ROUTING_KEY + 1 } else { 5 }])).collect();
            let rows: Vec<_> = (0..20u8)
                .map(|i| {
                    let width = if i == 7 { LEAF_PAYLOAD + 1 } else { LEAF_PAYLOAD / 4 - 32 };
                    let extra = if i < 4 { Value::Null } else { Value::Text(vec![i; 1]) };
                    vec![Value::Int(i as i64), Value::Text(vec![i; width]), extra]
                })
                .collect();
            let src = Leaf::from_rows(&schema, &keys, &rows);
            let ps: Vec<_> = keys.iter().zip(&rows).map(|(k, r)| Piece::Put(k, r)).collect();
            assert!(Leaf::try_from_source(&schema, &ps[..4], None, LEAF_PAYLOAD, ROUTING_KEY).is_some());
            assert_eq!(Leaf::try_from_source(&schema, &ps, None, LEAF_PAYLOAD, ROUTING_KEY).is_none(), giant.is_none());
            let mixed = [Piece::Put(&keys[0], &rows[0]), Piece::Run(&src, 1, 20)];
            assert!(Leaf::try_from_source(&schema, &mixed, None, LEAF_PAYLOAD, ROUTING_KEY).is_some());
            let pages = build_leaves(&MemPages, &schema, &ps, None).unwrap();
            let mut seen = 0;
            for p in &pages {
                let Node::Leaf(page) = p else { panic!("expected leaf") };
                let mut end = seen + 1;
                while end < keys.len() && (giant.is_some() || src.payload(seen, end + 1) <= LEAF_PAYLOAD) {
                    end += 1;
                }
                assert_eq!(page.len(), end - seen);
                for i in 0..page.len() {
                    assert_eq!(page.page().key(i), keys[seen]);
                    assert_eq!(page.page().row(i).unwrap(), rows[seen]);
                    seen += 1;
                }
            }
            assert_eq!(seen, keys.len());
        }
    }

    #[test]
    fn wide_point_edit_only_loads_and_stores_one_page() {
        let pages = Arc::new(FlakyPages { stores: AtomicUsize::new(usize::MAX), loads: AtomicUsize::new(0) });
        let empty = Tree::new(&pages, schema()).unwrap();
        let op = |k, v| KeyOp { key: Key::int(k), row: Some(vec![Value::Int(v), Value::Text(vec![42; 4096])]) };
        let base = empty.apply(&(0..1024).map(|k| op(k, 0)).collect::<Vec<_>>()).unwrap();
        let inspect = |count, r: &LeafRef<Leaf>| {
            assert_eq!(r.payload(), r.len() * (8 + 18 + 4096));
            assert!(r.payload() <= LEAF_PAYLOAD);
            Ok::<_, StorageError>(count + 1)
        };
        let count = base.fold_pages(0, &inspect).unwrap();
        assert!(count > 1);
        for id in [0, 62, 63, 512, 1023] {
            pages.stores.store(1, Ordering::SeqCst);
            pages.loads.store(1, Ordering::SeqCst);
            let changed = base.apply(&[op(id, 1)]).unwrap();
            assert_eq!(changed.fold_pages(0, &inspect).unwrap(), count);
            pages.loads.store(2, Ordering::SeqCst);
            assert_eq!(base.get(&Key::int(id)).unwrap(), op(id, 0).row);
            assert_eq!(changed.get(&Key::int(id)).unwrap(), op(id, 1).row);
        }
    }

    #[test]
    fn wide_index_keys_split_even_without_columns() {
        let empty = MemTree::new(&Arc::new(MemPages), vec![]).unwrap();
        let ops: Vec<_> = (0u32..400)
            .map(|i| {
                let mut k = i.to_be_bytes().to_vec();
                k.resize(3500, 255);
                KeyOp { key: Key::B(k), row: Some(vec![]) }
            })
            .collect();
        let tree = empty.apply(&ops).unwrap();
        let mut keys = ops.iter();
        assert!(leaf_count(&tree) > 1);
        for slice in scan_all(&tree) {
            let leaf = slice.leaf;
            let mut size = 0;
            for i in 0..leaf.len() {
                let key = leaf.key(i);
                assert_eq!(key, keys.next().unwrap().key);
                let len = key.to_bytes().len();
                if i == 0 || i + 1 == leaf.len() {
                    assert!(len <= ROUTING_KEY);
                }
                size += len;
            }
            assert!(size <= LEAF_PAYLOAD);
        }
        assert!(keys.next().is_none());
    }

    #[test]
    fn snapshot_row_counts_survive_splits_and_merges_without_page_reads() {
        use crate::keyed::Keyed;
        let pages = Arc::new(FlakyPages { stores: AtomicUsize::new(usize::MAX), loads: AtomicUsize::new(usize::MAX) });
        let empty = Keyed::<Tree<FlakyPages>>::new(&pages, schema(), None).unwrap();
        let write = |tree: &Keyed<Tree<FlakyPages>>, b: Batch| tree.apply_checked(&to_ops(&b)).unwrap().unwrap();
        let n = LEAF_MAX as i64;
        let first = write(&empty, (0..n).map(|k| (k, Some(row_for(k, 1)))).collect());
        let split = write(&first, (n..2 * n).map(|k| (k, Some(row_for(k, 1)))).collect());
        let snapshot = split.snapshot();
        let changed = write(&split, Batch::from([(0, Some(row_for(0, 2))), (-1, None)]));
        let merged = write(&changed, (1..2 * n).map(|k| (k, None)).collect());
        let drained = write(&merged, Batch::from([(0, None)]));
        pages.loads.store(0, Ordering::SeqCst);
        assert_eq!(empty.row_count(), 0);
        assert_eq!(first.row_count(), LEAF_MAX);
        assert_eq!(snapshot.row_count(), 2 * LEAF_MAX);
        assert_eq!(changed.row_count(), snapshot.row_count());
        assert_eq!(merged.row_count(), 1);
        assert_eq!(drained.row_count(), 0);
        assert_eq!(empty.range_cost(&Key::int(0), None), (0, 0));
        let lengths = snapshot
            .fold_pages(Vec::new(), &|mut lengths, leaf| {
                lengths.push(leaf.len());
                Ok::<_, StorageError>(lengths)
            })
            .unwrap();
        let mut start = 0;
        for (i, &len) in lengths.iter().enumerate() {
            let lo = Key::int(start);
            start += len as i64;
            let hi = Key::int(start);
            assert_eq!(snapshot.range_cost(&lo, Some(&hi)), (len, 1));
            assert_eq!(snapshot.range_cost(&lo, None), (lengths[i..].iter().sum(), lengths.len() - i));
        }
    }

    #[test]
    fn page_fold_reuses_unchanged_handles_without_reading_them() {
        let pages = Arc::new(FlakyPages { stores: AtomicUsize::new(usize::MAX), loads: AtomicUsize::new(1) });
        let empty = Tree::new(&pages, schema()).unwrap();
        let handles = |mut out: Vec<Arc<Leaf>>, r: &LeafRef<Leaf>| {
            out.push(r.page().clone());
            Ok::<_, StorageError>(out)
        };
        assert!(empty.fold_pages(vec![], &handles).unwrap().is_empty());
        let batch: Batch = (0..100_000).map(|k| (k, Some(row_for(k, 1)))).collect();
        let old = empty.apply(&to_ops(&batch)).unwrap();
        let base = old.fold_pages(vec![], &handles).unwrap();
        assert!(base.len() > NODE_MAX);
        // Price every aligned range against a linear walk of the leaf
        // handles, including ranges spanning several internal nodes.
        pages.loads.store(0, Ordering::SeqCst);
        for (i, first) in base.iter().enumerate() {
            let lo = first.key(0);
            let mut rows = 0;
            for (j, leaf) in base.iter().enumerate().skip(i) {
                rows += leaf.len();
                let hi = base.get(j + 1).map(|next| next.key(0));
                assert_eq!(old.range_cost(&lo, hi.as_ref()), (rows, j - i + 1));
            }
        }
        pages.loads.store(1, Ordering::SeqCst);
        let change = Batch::from([(50_000, Some(row_for(50_000, 2)))]);
        let new = old.apply(&to_ops(&change)).unwrap();
        let delta = |(i, rows, changed): (usize, i64, usize), r: &LeafRef<Leaf>| {
            let same = Arc::ptr_eq(&base[i], r.page());
            let leaf = if same { base[i].clone() } else { pages.load(r)? };
            assert_eq!(leaf.key(0), Key::int(rows));
            for j in 0..leaf.len() {
                let k = rows + j as i64;
                assert_eq!(leaf.row(j).unwrap(), row_for(k, if k == 50_000 { 2 } else { 1 }));
            }
            Ok::<_, StorageError>((i + 1, rows + leaf.len() as i64, changed + usize::from(!same)))
        };
        pages.loads.store(0, Ordering::SeqCst);
        assert_eq!(new.fold_pages((0, 0, 0), &delta), Err(StorageError::Corrupt));
        pages.loads.store(1, Ordering::SeqCst);
        assert_eq!(new.fold_pages((0, 0, 0), &delta), Ok((base.len(), 100_000, 1)));
        assert_eq!(pages.loads.load(Ordering::SeqCst), 0);
        let again = old.fold_pages(vec![], &handles).unwrap();
        assert_eq!(again.len(), base.len());
        assert!(again.iter().zip(&base).all(|(a, b)| Arc::ptr_eq(a, b)));
    }

    #[test]
    fn page_errors_propagate() {
        let pages = Arc::new(FlakyPages { stores: AtomicUsize::new(usize::MAX), loads: AtomicUsize::new(usize::MAX) });
        let t = Tree::new(&pages, schema()).unwrap();
        let mut b = Batch::new();
        for k in 0..50_000i64 {
            b.insert(k, Some(row_for(k, k as u64)));
        }
        let ops = to_ops(&b);
        let t = t.apply(&ops).unwrap();
        let mut rng = Rng(3);
        for budget in [0usize, 1, 5] {
            pages.stores.store(budget, Ordering::SeqCst);
            let mut b = Batch::new();
            for _ in 0..2000 {
                let k = rng.below(60_000) as i64;
                b.insert(k, Some(row_for(k, 1)));
            }
            assert_eq!(t.apply(&to_ops(&b)).err(), Some(StorageError::Io));
            pages.loads.store(budget, Ordering::SeqCst);
            pages.stores.store(usize::MAX, Ordering::SeqCst);
            assert_eq!(t.apply(&to_ops(&b)).err(), Some(StorageError::Corrupt));
            assert_eq!(t.scan(&Key::empty(), &None, std::alloc::Global).err(), Some(StorageError::Corrupt));
            pages.loads.store(0, Ordering::SeqCst);
            assert_eq!(t.get(&Key::int(17)).err(), Some(StorageError::Corrupt));
            pages.loads.store(usize::MAX, Ordering::SeqCst);
        }
        // The tree is unchanged by the failed calls.
        assert_eq!(t.get(&Key::int(17)).unwrap(), Some(row_for(17, 17)));
        let all = t.scan(&Key::empty(), &None, std::alloc::Global).unwrap();
        assert_eq!(all.iter().map(|s| s.end - s.start).sum::<usize>(), 50_000);
    }
}
