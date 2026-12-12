//! Secondary indexes (DESIGN.md, S6). An index on the columns c of a table
//! is a tree keyed by the encoding of c followed by the row's table key,
//! with an empty row (`index_key`). Its content is a function of the
//! table's rows (`index_map`; `index_holds` says that a tree has it), and a
//! write changes it by at most a delete of the old index key and a put of
//! the new one (`index_step`): `lemma_index_ops` proves that applying the
//! changes of a sorted batch to the index gives the index of the changed
//! table.
#[cfg(verus_keep_ghost)]
use crate::entries::*;
use crate::key::*;
#[cfg(verus_keep_ghost)]
use crate::keyenc::*;
use crate::value::*;
use vstd::prelude::*;

verus! {

broadcast use group_bytes_lt;

/// The index key of the row `r` with table key `k`, in an index whose
/// columns `d` encodes; `None` if the values do not fit the columns.
pub open spec fn index_key(d: KeyDefV, k: Seq<u8>, r: Seq<Val>) -> Option<Seq<u8>> {
    match row_key(d, r) {
        Some(p) => Some(p + k),
        None => None,
    }
}

/// The index keys of the rows of the table `m`.
pub open spec fn index_keys(m: Map<Seq<u8>, Seq<Val>>, d: KeyDefV) -> Set<Seq<u8>> {
    m.dom().filter(|k: Seq<u8>| index_key(d, k, m[k]) is Some).map(
        |k: Seq<u8>| index_key(d, k, m[k])->Some_0,
    )
}

/// The index of the table `m`: the index key of each row, with an empty
/// row.
pub open spec fn index_map(m: Map<Seq<u8>, Seq<Val>>, d: KeyDefV) -> Map<Seq<u8>, Seq<Val>> {
    Map::new(index_keys(m, d), |b: Seq<u8>| Seq::<Val>::empty())
}

/// The tree entries `ix` are the index keyed by `d` of the table entries
/// `base`.
pub open spec fn index_holds(ix: Seq<Entry>, base: Seq<Entry>, d: KeyDefV) -> bool {
    entries_map(ix) == index_map(entries_map(base), d)
}

/// What is in an index: the index key of some row, with an empty row.
pub broadcast proof fn lemma_index_map(m: Map<Seq<u8>, Seq<Val>>, d: KeyDefV, b: Seq<u8>)
    ensures
        #[trigger] index_map(m, d).dom().contains(b) <==> exists|k: Seq<u8>|
            #[trigger] m.contains_key(k) && index_key(d, k, m[k]) == Some(b),
        index_map(m, d).dom().contains(b) ==> index_map(m, d)[b] == Seq::<Val>::empty(),
{
    let f = |k: Seq<u8>| index_key(d, k, m[k]) is Some;
    let g = |k: Seq<u8>| index_key(d, k, m[k])->Some_0;
    let s = m.dom().filter(f);
    if index_map(m, d).dom().contains(b) {
        assert(s.map(g).contains(b));
        let k = choose|k: Seq<u8>| s.contains(k) && b == g(k);
        assert(m.contains_key(k) && index_key(d, k, m[k]) == Some(b));
    }
    if exists|k: Seq<u8>| #[trigger] m.contains_key(k) && index_key(d, k, m[k]) == Some(b) {
        let k = choose|k: Seq<u8>| #[trigger] m.contains_key(k) && index_key(d, k, m[k]) == Some(b);
        assert(s.contains(k) && b == g(k));
        assert(s.map(g).contains(b));
    }
}

/// The index changes of a row whose index key goes from `o` to `n`: delete
/// `o` and put `n`, or nothing when they are the same.
pub open spec fn step_ops(o: Option<Seq<u8>>, n: Option<Seq<u8>>) -> Map<
    Seq<u8>,
    Option<Seq<Val>>,
> {
    if o == n {
        Map::empty()
    } else {
        let del = match o {
            Some(b) => Map::empty().insert(b, None),
            None => Map::empty(),
        };
        match n {
            Some(b) => del.insert(b, Some(Seq::<Val>::empty())),
            None => del,
        }
    }
}

/// The index key of the row at `k` in the table `m`, if any.
pub open spec fn old_index_key(m: Map<Seq<u8>, Seq<Val>>, d: KeyDefV, k: Seq<u8>) -> Option<Seq<u8>> {
    if m.contains_key(k) {
        index_key(d, k, m[k])
    } else {
        None
    }
}

/// The index key of the row that the write `(k, row)` leaves, if any.
pub open spec fn new_index_key(d: KeyDefV, k: Seq<u8>, row: Option<Seq<Val>>) -> Option<Seq<u8>> {
    match row {
        Some(r) => index_key(d, k, r),
        None => None,
    }
}

/// The index changes of the write `(k, row)` to the table `m`.
pub open spec fn index_step(m: Map<Seq<u8>, Seq<Val>>, d: KeyDefV, k: Seq<u8>, row: Option<Seq<Val>>) -> Map<
    Seq<u8>,
    Option<Seq<Val>>,
> {
    step_ops(old_index_key(m, d, k), new_index_key(d, k, row))
}

/// The index changes of the writes `s`, in order, to the table `m`. Each
/// step reads the old row from `m`, which is right when the keys of `s`
/// are distinct.
pub open spec fn index_ops(m: Map<Seq<u8>, Seq<Val>>, d: KeyDefV, s: Seq<OpV>) -> Map<
    Seq<u8>,
    Option<Seq<Val>>,
>
    decreases s.len(),
{
    if s.len() == 0 {
        Map::empty()
    } else {
        index_ops(m, d, s.drop_last()).union_prefer_right(index_step(m, d, s.last().0, s.last().1))
    }
}

/// Two rows have the same index key only if they have the same table key:
/// the encoding of the index columns is never a proper prefix of another.
pub proof fn lemma_index_key_injective(d: KeyDefV, k1: Seq<u8>, r1: Seq<Val>, k2: Seq<u8>, r2: Seq<Val>)
    requires
        index_key(d, k1, r1) is Some,
        index_key(d, k1, r1) == index_key(d, k2, r2),
    ensures
        k1 == k2,
{
    let a = project(r1, d.idx);
    let b = project(r2, d.idx);
    let p1 = enc_key(d.cols, a);
    let p2 = enc_key(d.cols, b);
    if a != b {
        lemma_enc_key_order(d.cols, a, b);
        lemma_diverge_cat(p1, p2, k1, k2);
        lemma_diverge_lt(p1 + k1, p2 + k2);
    } else {
        assert(k1 =~= (p1 + k1).subrange(p1.len() as int, (p1 + k1).len() as int));
        assert(k2 =~= (p2 + k2).subrange(p2.len() as int, (p2 + k2).len() as int));
    }
}

/// An exact secondary equality interval contains exactly the primary
/// suffixes for that prefix. No primary key encoding is assumed.
pub proof fn lemma_index_suffix(d: KeyDefV, probe: Seq<Val>, p: Seq<u8>, pk: Seq<u8>, row: Seq<Val>, b: Seq<u8>)
    requires row_key(d, probe) == Some(p), index_key(d, pk, row) == Some(b),
    ensures
        key_in(b, p, prefix_end(p)) <==> row_key(d, row) == Some(p),
        key_in(b, p, prefix_end(p)) ==> b.skip(p.len() as int) == pk,
{
    let n = p.len() as int;
    if row_key(d, row) == Some(p) {
        assert(b.take(n) =~= p);
        lemma_prefix_range(p, b);
    }
    if key_in(b, p, prefix_end(p)) {
        lemma_range_prefix(p, b);
        assert(b =~= p + b.skip(n));
        lemma_index_key_injective(d, pk, row, b.skip(n), probe);
        let q = row_key(d, row)->Some_0;
        assert(b.len() == q.len() + pk.len());
        assert(b.take(n) =~= q);
    }
}

/// `apply_ops_map` of two maps of ops is that of their union.
pub proof fn lemma_apply_ops_map_compose(
    m: Map<Seq<u8>, Seq<Val>>,
    a: Map<Seq<u8>, Option<Seq<Val>>>,
    b: Map<Seq<u8>, Option<Seq<Val>>>,
)
    ensures
        apply_ops_map(apply_ops_map(m, a), b) == apply_ops_map(m, a.union_prefer_right(b)),
{
    assert(apply_ops_map(apply_ops_map(m, a), b) =~= apply_ops_map(m, a.union_prefer_right(b)));
}

/// One write: the index of the written table is the old index with the
/// write's index changes applied.
pub proof fn lemma_index_step(m: Map<Seq<u8>, Seq<Val>>, d: KeyDefV, k: Seq<u8>, row: Option<Seq<Val>>)
    ensures
        index_map(apply_ops_map(m, map![k => row]), d) == apply_ops_map(
            index_map(m, d),
            index_step(m, d, k, row),
        ),
{
    broadcast use lemma_index_map;

    let w = map![k => row];
    let m2 = apply_ops_map(m, w);
    let im = index_map(m, d);
    let s = index_step(m, d, k, row);
    let r = apply_ops_map(im, s);
    let lhs = index_map(m2, d);
    let o = old_index_key(m, d, k);
    let n = new_index_key(d, k, row);
    assert forall|b: Seq<u8>| #[trigger] lhs.contains_key(b) implies r.contains_key(b) by {
        let k2 = choose|k2: Seq<u8>| #[trigger] m2.contains_key(k2) && index_key(d, k2, m2[k2]) == Some(b);
        if k2 == k {
            if o == n {
                assert(m.contains_key(k) && index_key(d, k, m[k]) == Some(b));
                assert(im.contains_key(b));
            } else {
                assert(s.contains_key(b) && s[b] is Some);
            }
        } else {
            assert(m.contains_key(k2) && m[k2] == m2[k2]);
            assert(im.contains_key(b));
            if s.contains_key(b) {
                if o == Some(b) {
                    lemma_index_key_injective(d, k, m[k], k2, m[k2]);
                } else {
                    lemma_index_key_injective(d, k, row->Some_0, k2, m[k2]);
                }
            }
        }
    }
    assert forall|b: Seq<u8>| #[trigger] r.contains_key(b) implies lhs.contains_key(b) by {
        if s.contains_key(b) && s[b] is Some {
            assert(m2.contains_key(k) && index_key(d, k, m2[k]) == Some(b));
        } else {
            let k2 = choose|k2: Seq<u8>| #[trigger] m.contains_key(k2) && index_key(d, k2, m[k2]) == Some(b);
            if k2 == k {
                assert(m2.contains_key(k) && index_key(d, k, m2[k]) == Some(b));
            } else {
                assert(m2.contains_key(k2) && m2[k2] == m[k2]);
            }
        }
    }
    assert(lhs =~= r);
}

/// The keys of an ops map are the keys of its batch.
proof fn lemma_ops_map_key(s: Seq<OpV>, k: Seq<u8>)
    requires
        ops_map(s).contains_key(k),
    ensures
        exists|i: int| 0 <= i < s.len() && (#[trigger] s[i]).0 == k,
    decreases s.len(),
{
    if s.len() == 0 {
        assert(ops_map(s) == Map::<Seq<u8>, Option<Seq<Val>>>::empty());
    } else if s.last().0 != k {
        lemma_ops_map_key(s.drop_last(), k);
        let i = choose|i: int| 0 <= i < s.drop_last().len() && (#[trigger] s.drop_last()[i]).0 == k;
        assert(s[i] == s.drop_last()[i]);
    } else {
        assert(s[s.len() - 1].0 == k);
    }
}

/// A sorted batch: the index of the written table is the old index with
/// the batch's index changes (`index_ops`) applied.
pub proof fn lemma_index_ops(m: Map<Seq<u8>, Seq<Val>>, d: KeyDefV, s: Seq<OpV>)
    requires
        ops_sorted(s),
    ensures
        index_map(apply_ops_map(m, ops_map(s)), d) == apply_ops_map(index_map(m, d), index_ops(m, d, s)),
    decreases s.len(),
{
    if s.len() == 0 {
        assert(apply_ops_map(m, ops_map(s)) =~= m);
        assert(apply_ops_map(index_map(m, d), index_ops(m, d, s)) =~= index_map(m, d));
    } else {
        let p = s.drop_last();
        let (k, row) = s.last();
        assert(ops_sorted(p));
        lemma_index_ops(m, d, p);
        let m1 = apply_ops_map(m, ops_map(p));
        if ops_map(p).contains_key(k) {
            lemma_ops_map_key(p, k);
            let i = choose|i: int| 0 <= i < p.len() && (#[trigger] p[i]).0 == k;
            assert(s[i] == p[i]);
            assert(bytes_lt(s[i].0, s[s.len() - 1].0));
        }
        assert(ops_map(p).union_prefer_right(map![k => row]) =~= ops_map(s));
        lemma_apply_ops_map_compose(m, ops_map(p), map![k => row]);
        lemma_index_step(m1, d, k, row);
        assert(old_index_key(m1, d, k) == old_index_key(m, d, k));
        assert(index_step(m1, d, k, row) == index_step(m, d, k, row));
        lemma_apply_ops_map_compose(index_map(m, d), index_ops(m, d, p), index_step(m, d, k, row));
    }
}

/// The index of no rows is empty.
pub proof fn lemma_index_empty(d: KeyDefV)
    ensures
        index_map(Map::<Seq<u8>, Seq<Val>>::empty(), d) == Map::<Seq<u8>, Seq<Val>>::empty(),
{
    broadcast use lemma_index_map;

    assert(index_map(Map::<Seq<u8>, Seq<Val>>::empty(), d) =~= Map::<Seq<u8>, Seq<Val>>::empty());
}

/// The index key of the row `row` with table key `k` (`index_key`).
pub fn index_key_of(d: &KeyDef, k: &Key, row: &[Value]) -> (r: Option<Key>)
    ensures
        opt_key_view(r) == index_key(d@, k@, row@.map_values(|v: Value| v@)),
{
    match d.key_of(row) {
        None => None,
        Some(p) => {
            let mut b = p.to_bytes();
            let mut t = k.to_bytes();
            b.append(&mut t);
            Some(Key::B(b))
        },
    }
}

/// Every put of `o` has an empty row, as every change to an index does
/// (`lemma_index_ops_empty`).
pub open spec fn empty_puts(o: Map<Seq<u8>, Option<Seq<Val>>>) -> bool {
    forall|b: Seq<u8>| #[trigger] o.contains_key(b) ==> (o[b] is None || o[b] == Some(Seq::<Val>::empty()))
}

/// The changes to an index put only empty rows.
pub proof fn lemma_index_ops_empty(m: Map<Seq<u8>, Seq<Val>>, d: KeyDefV, s: Seq<OpV>)
    ensures
        empty_puts(index_ops(m, d, s)),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_index_ops_empty(m, d, s.drop_last());
    }
}

/// The op at a key of a sorted batch is the batch's op there.
pub proof fn lemma_ops_map_index(s: Seq<OpV>, i: int)
    requires
        ops_sorted(s),
        0 <= i < s.len(),
    ensures
        ops_map(s).contains_key(s[i].0),
        ops_map(s)[s[i].0] == s[i].1,
    decreases s.len(),
{
    if i < s.len() - 1 {
        let p = s.drop_last();
        assert(p[i] == s[i]);
        assert(bytes_lt(s[i].0, s[s.len() - 1].0));
        lemma_ops_map_index(p, i);
    }
}

/// A sorted batch that puts only empty rows fits a table of no columns.
pub proof fn lemma_empty_puts_fit(s: Seq<OpV>)
    requires
        ops_sorted(s),
        empty_puts(ops_map(s)),
    ensures
        ops_fit(s, Seq::<ColType>::empty()),
{
    assert forall|i: int| 0 <= i < s.len() implies match (#[trigger] s[i]).1 {
        Some(r) => row_fits(r, Seq::<ColType>::empty()),
        None => true,
    } by {
        lemma_ops_map_index(s, i);
    }
}

/// The puts of the rows `s`: the batch that writes them into an empty
/// table.
pub open spec fn puts(s: Seq<Entry>) -> Seq<OpV> {
    s.map_values(|e: Entry| (e.0, Some(e.1)))
}

/// The puts of the rows `s` make the table `s` from an empty one.
pub proof fn lemma_puts(s: Seq<Entry>)
    ensures
        apply_ops_map(Map::empty(), ops_map(puts(s))) == entries_map(s),
        keys_sorted(s) ==> ops_sorted(puts(s)),
    decreases s.len(),
{
    let e = Map::<Seq<u8>, Seq<Val>>::empty();
    if s.len() > 0 {
        lemma_puts(s.drop_last());
        assert(puts(s).drop_last() =~= puts(s.drop_last()));
        assert(puts(s).last() == (s.last().0, Some(s.last().1)));
    }
    assert(apply_ops_map(e, ops_map(puts(s))) =~= entries_map(s));
    if keys_sorted(s) {
        assert forall|i: int, j: int| 0 <= i < j < puts(s).len() implies bytes_lt(
            (#[trigger] puts(s)[i]).0,
            (#[trigger] puts(s)[j]).0,
        ) by {
            assert(puts(s)[i].0 == s[i].0 && puts(s)[j].0 == s[j].0);
        }
    }
}

/// The keys of `entries_map(s)` are keys of `s`.
proof fn lemma_entries_map_key(s: Seq<Entry>, k: Seq<u8>)
    requires
        entries_map(s).contains_key(k),
    ensures
        exists|i: int| 0 <= i < s.len() && (#[trigger] s[i]).0 == k,
    decreases s.len(),
{
    if s.len() == 0 {
        assert(entries_map(s) == Map::<Seq<u8>, Seq<Val>>::empty());
    } else if s.last().0 != k {
        lemma_entries_map_key(s.drop_last(), k);
        let i = choose|i: int| 0 <= i < s.drop_last().len() && (#[trigger] s.drop_last()[i]).0 == k;
        assert(s[i] == s.drop_last()[i]);
    } else {
        assert(s[s.len() - 1].0 == k);
    }
}

/// Only rows with a well-typed projection participate in index_map.
/// A NULL in any indexed position exempts the pair from uniqueness.
pub open spec fn unique_projected(m: Map<Seq<u8>, Seq<Val>>, d: KeyDefV) -> bool {
    forall|p: Seq<u8>, q: Seq<u8>| #[trigger] m.contains_key(p) && #[trigger] m.contains_key(q)
        && p != q && row_key(d, m[p]) is Some && row_key(d, m[q]) is Some ==>
        project(m[p], d.idx) != project(m[q], d.idx) || project(m[q], d.idx).contains(Val::Null)
}

proof fn key_at(s: Seq<Entry>, i: int)
    requires 0 <= i < s.len(),
    ensures entries_map(s).contains_key(s[i].0),
    decreases s.len(),
{
    if i < s.len() - 1 {
        key_at(s.drop_last(), i);
        assert(s.drop_last()[i] == s[i]);
    }
}

/// Relate the physical all-pairs check to values in the base table.
pub proof fn lemma_unique_index(ix: Seq<Entry>, base: Seq<Entry>, d: KeyDefV)
    requires keys_sorted(ix), index_holds(ix, base, d),
    ensures crate::key_split::unique_entries(d.cols, ix) == unique_projected(entries_map(base), d),
{
    let m = entries_map(base);
    if crate::key_split::unique_entries(d.cols, ix) {
        assert forall|p: Seq<u8>, q: Seq<u8>| #[trigger] m.contains_key(p) && #[trigger] m.contains_key(q)
            && p != q && row_key(d, m[p]) is Some && row_key(d, m[q]) is Some implies
            project(m[p], d.idx) != project(m[q], d.idx) || project(m[q], d.idx).contains(Val::Null) by {
            let a = index_key(d, p, m[p])->Some_0;
            let b = index_key(d, q, m[q])->Some_0;
            if a == b { lemma_index_key_injective(d, p, m[p], q, m[q]); }
            lemma_index_map(m, d, a);
            lemma_index_map(m, d, b);
            lemma_entries_map_key(ix, a);
            lemma_entries_map_key(ix, b);
            let i = choose|i: int| 0 <= i < ix.len() && (#[trigger] ix[i]).0 == a;
            let j = choose|j: int| 0 <= j < ix.len() && (#[trigger] ix[j]).0 == b;
            let x = project(m[p], d.idx);
            let y = project(m[q], d.idx);
            if i < j {
                crate::key_split::lemma_unique_conflict(d.cols, x, y, p, q);
            } else {
                crate::key_split::lemma_unique_conflict(d.cols, y, x, q, p);
            }
        }
    } else if unique_projected(m, d) {
        assert forall|i: int, j: int| 0 <= i < j < ix.len() implies
            !crate::key_split::unique_conflict(d.cols, (#[trigger] ix[i]).0, (#[trigger] ix[j]).0) by {
            key_at(ix, i);
            key_at(ix, j);
            lemma_index_map(m, d, ix[i].0);
            lemma_index_map(m, d, ix[j].0);
            let p = choose|p: Seq<u8>| #[trigger] m.contains_key(p) && index_key(d, p, m[p]) == Some(ix[i].0);
            let q = choose|q: Seq<u8>| #[trigger] m.contains_key(q) && index_key(d, q, m[q]) == Some(ix[j].0);
            assert(p != q);
            crate::key_split::lemma_unique_conflict(d.cols, project(m[p], d.idx), project(m[q], d.idx), p, q);
        }
    }
}


/// Lookup in rows `a` then rows `b`.
proof fn lemma_lookup_cat(a: Seq<Entry>, b: Seq<Entry>, k: Seq<u8>)
    ensures
        lookup(a + b, k) == (match lookup(a, k) {
            Some(v) => Some(v),
            None => lookup(b, k),
        }),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(a + b =~= b);
    } else {
        assert((a + b)[0] == a[0]);
        assert((a + b).drop_first() =~= a.drop_first() + b);
        lemma_lookup_cat(a.drop_first(), b, k);
    }
}

/// A point lookup in sorted rows reads their map view.
pub proof fn lemma_lookup_map(s: Seq<Entry>, k: Seq<u8>)
    requires
        keys_sorted(s),
    ensures
        lookup(s, k) == (if entries_map(s).contains_key(k) {
            Some(entries_map(s)[k])
        } else {
            None::<Seq<Val>>
        }),
    decreases s.len(),
{
    if s.len() == 0 {
        assert(entries_map(s) == Map::<Seq<u8>, Seq<Val>>::empty());
    } else {
        let p = s.drop_last();
        let e = s.last();
        assert forall|i: int, j: int| 0 <= i < j < p.len() implies bytes_lt(
            (#[trigger] p[i]).0,
            (#[trigger] p[j]).0,
        ) by {
            assert(p[i] == s[i] && p[j] == s[j]);
        }
        lemma_lookup_map(p, k);
        assert(p + seq![e] =~= s);
        lemma_lookup_cat(p, seq![e], k);
        assert(seq![e].drop_first() =~= Seq::<Entry>::empty());
        assert(seq![e][0] == e);
        assert(lookup(Seq::<Entry>::empty(), k) is None);
        assert(lookup(seq![e], k) == (if e.0 == k {
            Some(e.1)
        } else {
            None::<Seq<Val>>
        }));
        assert(entries_map(s) == entries_map(p).insert(e.0, e.1));
        if k == e.0 && entries_map(p).contains_key(k) {
            lemma_entries_map_key(p, k);
            let i = choose|i: int| 0 <= i < p.len() && (#[trigger] p[i]).0 == k;
            assert(p[i] == s[i]);
            assert(bytes_lt(s[i].0, s[s.len() - 1].0));
        }
    }
}

/// The range from the empty key with no upper bound holds every row.
pub proof fn lemma_range_everything(s: Seq<Entry>)
    ensures
        entries_in_range(s, Seq::empty(), None) == s,
    decreases s.len(),
{
    reveal(Seq::filter);
    if s.len() > 0 {
        lemma_range_everything(s.drop_last());
        lemma_bytes_lt_empty(s.last().0);
        assert(in_range(s.last(), Seq::empty(), None));
        assert(s.drop_last().push(s.last()) =~= s);
        assert(s.drop_last() + seq![s.last()] =~= s);
    }
}

} // verus!
