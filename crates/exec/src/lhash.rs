//! The hash join of a plan's hash node (DESIGN.md, Q2).
//!
//! * `hash_rows` pairs each probe row with each build row whose key does
//!   not make the key equality drop the pair (`kpass`), in build order: its
//!   rows are `probe_out` of each probe row.
//! * `lemma_hash_rows`: those rows are, as a bag, the rows of the mark of
//!   the key equality over the cross product, on whichever side builds
//!   (`lemma_hash_join_rows`, `lemma_build_side`).
//!
//! A pair passes when a key fails, or when both keys are non-NULL and are
//! equal or of different types (`lemma_key_out`). The build counts its
//! failing keys and the types of its non-NULL keys. When no key fails and
//! every non-NULL key has the probe key's type, the probe finds its build
//! rows by the key's hash; a NULL probe key then finds none. Any other
//! probe row is checked against each build row.
use crate::expr::*;
use crate::join::*;
#[cfg(verus_keep_ghost)]
use crate::lplan::*;
use crate::morsel::*;
use crate::par::*;
#[cfg(verus_keep_ghost)]
use crate::refine::*;
use crate::scalar::*;
#[cfg(verus_keep_ghost)]
use crate::select::*;
#[cfg(verus_keep_ghost)]
use clank_spec::bag::*;
use clank_spec::plan as sp;
#[cfg(verus_keep_ghost)]
use clank_spec::rewrite::*;
use clank_spec::*;
use std::alloc::Global;
use vstd::prelude::*;

verus! {

/// The equality of two keys does not drop their pair.
pub open spec fn kpass(x: sp::Ev, y: sp::Ev) -> bool {
    !(key_out(x, y) is Drop)
}

/// A probe row and a build row as one row, the left side's columns first
/// (`bl`: the build row is the left side's).
pub open spec fn glue(p: sp::Row, b: sp::Row, bl: bool) -> sp::Row {
    if bl {
        b + p
    } else {
        p + b
    }
}

/// The row of the probe row `p` and a build row, when their keys pass.
pub open spec fn emit(kp: sp::Expr, kb: sp::Expr, p: sp::Row, bl: bool) -> spec_fn(sp::Row) -> Seq<
    sp::Row,
> {
    |b: sp::Row|
        if kpass(sp::ev(kp, p), sp::ev(kb, b)) {
            seq![glue(p, b, bl)]
        } else {
            Seq::<sp::Row>::empty()
        }
}

/// A probe row's rows: one with each build row of `bs` it passes with.
pub open spec fn probe_out(kp: sp::Expr, kb: sp::Expr, bs: Seq<sp::Row>, bl: bool) -> spec_fn(
    sp::Row,
) -> Seq<sp::Row> {
    |p: sp::Row| bs.flat_map(emit(kp, kb, p, bl))
}

proof fn lemma_kpass_sym(x: sp::Ev, y: sp::Ev)
    ensures
        kpass(x, y) == kpass(y, x),
{
    lemma_key_out(x, y);
    lemma_key_out(y, x);
}

/// The rows of `hash_rows` over the left rows `l` and the right rows `r`,
/// built on the right (`bl` false: `l` probes) or on the left, are as a
/// bag the rows of the mark of the key equality over their cross product.
pub proof fn lemma_hash_rows(kl: sp::Expr, kr: sp::Expr, l: Seq<sp::Row>, r: Seq<sp::Row>, n: nat, bl: bool)
    requires
        all_len(l, n),
        cols_lt(kl, n),
    ensures
        bag_eq(
            if bl {
                r.flat_map(probe_out(kr, kl, l, true))
            } else {
                l.flat_map(probe_out(kl, kr, r, false))
            },
            l.flat_map(sp::pairs(r)).filter(sp::passes(eq_keys(kl, kr, n))),
        ),
{
    lemma_hash_join_rows(kl, kr, l, r, n);
    let hp = hash_pairs(kl, kr, r);
    assert forall|i: int| 0 <= i < l.len() implies #[trigger] probe_out(kl, kr, r, false)(l[i]) == hp(
        l[i],
    ) by {
        let a = l[i];
        lemma_filter_map_flat_map(r, passing(kl, kr, a), sp::after(a), emit(kl, kr, a, false));
    }
    lemma_flat_map_ext(l, probe_out(kl, kr, r, false), hp);
    if bl {
        let hl = hash_pairs_left(kl, kr, l);
        assert forall|j: int| 0 <= j < r.len() implies #[trigger] probe_out(kr, kl, l, true)(r[j]) == hl(
            r[j],
        ) by {
            let b = r[j];
            let h = |a: sp::Row| a + b;
            assert forall|i: int| 0 <= i < l.len() implies #[trigger] emit(kr, kl, b, true)(l[i]) == if passing_left(
                kl,
                kr,
                b,
            )(l[i]) {
                seq![h(l[i])]
            } else {
                Seq::<sp::Row>::empty()
            } by {
                lemma_kpass_sym(sp::ev(kr, b), sp::ev(kl, l[i]));
            }
            lemma_filter_map_flat_map(l, passing_left(kl, kr, b), h, emit(kr, kl, b, true));
            assert(l.filter(passing_left(kl, kr, b)).map_values(h) =~= hl(b));
        }
        lemma_flat_map_ext(r, probe_out(kr, kl, l, true), hl);
        lemma_build_side(kl, kr, l, r);
    }
}

/// Pushing build rows that give nothing leaves the rows as they were.
proof fn lemma_skip(s: Seq<sp::Row>, f: spec_fn(sp::Row) -> Seq<sp::Row>, k: int, j: int)
    requires
        0 <= k <= j <= s.len(),
        forall|q: int| k <= q < j ==> #[trigger] f(s[q]) == Seq::<sp::Row>::empty(),
    ensures
        s.take(j).flat_map(f) == s.take(k).flat_map(f),
    decreases j - k,
{
    if j > k {
        lemma_skip(s, f, k, j - 1);
        assert(s.take(j) =~= s.take(j - 1).push(s[j - 1]));
        lemma_flat_map_push(s.take(j - 1), s[j - 1], f);
        assert(s.take(j - 1).flat_map(f) + f(s[j - 1]) =~= s.take(j - 1).flat_map(f));
    }
}

/// The type of a non-NULL value as a number, 0 for NULL: two non-NULL
/// values are of one type when their numbers are equal.
pub open spec fn tag(v: Val) -> u8 {
    match v {
        Val::Null => 0,
        Val::Int(_) => 1,
        Val::Text(_) => 2,
        Val::Bool(_) => 3,
    }
}

proof fn lemma_tag(u: Val, v: Val)
    requires
        !(u is Null),
        !(v is Null),
    ensures
        same_type(u, v) == (tag(u) == tag(v)),
        tag(u) != 0,
{
}

fn tag_of(v: &Value) -> (t: u8)
    ensures
        t == tag(v@),
{
    match v {
        Value::Null => 0,
        Value::Int(_) => 1,
        Value::Text(_) => 2,
        Value::Bool(_) => 3,
    }
}

fn tag_ref(v: &ValRef<'_>) -> (t: u8)
    ensures
        t == tag(v@),
{
    match v {
        ValRef::Null => 0,
        ValRef::Int(_) => 1,
        ValRef::Bytes(_) => 2,
        ValRef::Owned(_) => 2,
        ValRef::Bool(_) => 3,
    }
}

/// `kpass` of two key values.
fn pass_vals(u: &ValRef<'_>, w: &Value) -> (b: bool)
    ensures
        b == kpass(sp::Ev::Val(u@), sp::Ev::Val(w@)),
{
    proof {
        lemma_key_out(sp::Ev::Val(u@), sp::Ev::Val(w@));
    }
    let tu = tag_ref(u);
    let tw = tag_of(w);
    if tu == 0 || tw == 0 {
        false
    } else {
        proof {
            lemma_tag(u@, w@);
        }
        if tu != tw {
            true
        } else {
            value_eq_ref(w, u)
        }
    }
}

/// A build row's key: its value, or `None` when it fails.
pub open spec fn key_is(k: Option<Value>, e: sp::Ev) -> bool {
    match k {
        Some(v) => e == sp::Ev::Val(v@),
        None => e is Fail,
    }
}

/// `ks` are the keys `kb` gives on the rows `bs`.
pub open spec fn keys_of(ks: Seq<Option<Value>>, kb: sp::Expr, bs: Seq<sp::Row>) -> bool {
    &&& ks.len() == bs.len()
    &&& forall|j: int| 0 <= j < ks.len() ==> #[trigger] key_is(ks[j], sp::ev(kb, bs[j]))
}

/// No key of `ks` fails when `nf` is 0, and every non-NULL key has the
/// type `t` unless `t` is 4.
pub open spec fn kinds(ks: Seq<Option<Value>>, nf: usize, t: u8) -> bool {
    &&& nf == 0 ==> forall|j: int| 0 <= j < ks.len() ==> (#[trigger] ks[j]) is Some
    &&& t <= 4
    &&& t < 4 ==> forall|j: int|
        0 <= j < ks.len() && (#[trigger] ks[j]) is Some && !(ks[j]->Some_0@ is Null) ==> tag(
            ks[j]->Some_0@,
        ) == t
}

const KEY_SEED: u64 = 0x2545_f491_4f6c_dd1d;

/// The bucket of a build key: by its hash when it is a non-NULL value,
/// else `mask + 1`, which is in no chain.
spec fn kbucket(k: Option<Value>, mask: usize) -> usize {
    match k {
        Some(v) => if v@ is Null {
            (mask + 1) as usize
        } else {
            bucket_of(hash_val_spec(v@, KEY_SEED), mask)
        },
        None => (mask + 1) as usize,
    }
}

spec fn kbks(ks: Seq<Option<Value>>, mask: usize) -> Seq<usize> {
    Seq::new(ks.len(), |j: int| kbucket(ks[j], mask))
}

/// The key of each build row, how many fail, and the one type of the
/// non-NULL ones (0: there are none, 4: more than one).
fn build_keys(kb: &Expr, bs: &Vec<Vec<Value>>) -> (r: Result<(Vec<Option<Value>>, usize, u8), EvalError>)
    ensures
        match r {
            Ok((ks, nf, t)) => keys_of(ks@, lower(*kb), bs.deep_view()) && kinds(ks@, nf, t),
            Err(e) => e == EvalError::OutOfMemory,
        },
{
    let ghost bd = bs.deep_view();
    let ghost k = lower(*kb);
    let mut ks: Vec<Option<Value>> = Vec::new();
    if ks.try_reserve_exact(bs.len()).is_err() {
        return Err(EvalError::OutOfMemory);
    }
    let mut nf: usize = 0;
    let mut t: u8 = 0;
    let mut j: usize = 0;
    while j < bs.len()
        invariant
            0 <= j <= bs@.len(),
            bd == bs.deep_view(),
            k == lower(*kb),
            ks@.len() == j,
            forall|q: int| 0 <= q < j ==> #[trigger] key_is(ks@[q], sp::ev(k, bd[q])),
            nf <= j,
            kinds(ks@, nf, t),
        decreases bs@.len() - j,
    {
        let row = bs[j].as_slice();
        let res = eval_row(kb, row);
        proof {
            lemma_vv_deep(bs@[j as int]);
            assert(row@.map_values(|v: Value| v@) =~= bd[j as int]);
            lemma_eval_refines(*kb, bd[j as int]);
        }
        let ghost (ks0, nf0, t0) = (ks@, nf, t);
        let key = match res {
            Ok(v) => {
                let g = tag_of(&v);
                if g != 0 {
                    if t == 0 {
                        t = g;
                    } else if t != g {
                        t = 4;
                    }
                }
                Some(v)
            },
            Err(_) => {
                nf = nf + 1;
                None
            },
        };
        if try_push(&mut ks, key).is_err() {
            return Err(EvalError::OutOfMemory);
        }
        proof {
            assert(ks@ == ks0.push(key));
            assert(key_is(ks@[j as int], sp::ev(k, bd[j as int])));
            assert forall|q: int| 0 <= q < j + 1 implies #[trigger] key_is(ks@[q], sp::ev(k, bd[q])) by {
                if q < j {
                    assert(ks@[q] == ks0[q]);
                }
            }
            if nf == 0 {
                assert(nf0 == 0);
                assert forall|q: int| 0 <= q < ks@.len() implies (#[trigger] ks@[q]) is Some by {
                    if q < j {
                        assert(ks@[q] == ks0[q]);
                    }
                }
            }
            if t < 4 {
                assert forall|q: int|
                    0 <= q < ks@.len() && (#[trigger] ks@[q]) is Some && !(ks@[q]->Some_0@ is Null) implies tag(
                    ks@[q]->Some_0@,
                ) == t by {
                    if q < j {
                        assert(ks@[q] == ks0[q]);
                        if t0 == 0 {
                            lemma_tag(ks0[q]->Some_0@, ks0[q]->Some_0@);
                        }
                    }
                }
            }
        }
        j += 1;
    }
    Ok((ks, nf, t))
}

/// The bucket chains of the non-NULL keys of `ks`.
fn build_chains(ks: &Vec<Option<Value>>, g: Global) -> (r: Result<(Vec<usize>, Vec<usize>, usize), EvalError>)
    ensures
        match r {
            Ok((heads, next, mask)) => mask < usize::MAX / 2 && chain_wf(
                kbks(ks@, mask),
                mask + 1,
                heads@,
                next@,
            ),
            Err(e) => e == EvalError::OutOfMemory,
        },
{
    let n = ks.len();
    let nb = buckets_for(n);
    let mask = nb - 1;
    let ghost bk = kbks(ks@, mask);
    let mut heads: Vec<usize> = match try_filled(nb, n, g) {
        Ok(v) => v,
        Err(_) => return Err(EvalError::OutOfMemory),
    };
    let mut next: Vec<usize> = match try_filled(n, n, g) {
        Ok(v) => v,
        Err(_) => return Err(EvalError::OutOfMemory),
    };
    // Back to front, so that every chain is ascending.
    let mut i: usize = n;
    while i > 0
        invariant
            n == ks@.len(),
            bk == kbks(ks@, mask),
            bk.len() == n,
            nb == mask + 1,
            nb <= usize::MAX / 2,
            0 <= i <= n,
            heads@.len() == nb,
            next@.len() == n,
            forall|b: int| 0 <= b < nb ==> #[trigger] heads@[b] as int == fst(bk, b, i as int),
            forall|j: int|
                i <= j < n && (bk[j] as int) < nb ==> #[trigger] next@[j] as int == fst(
                    bk,
                    bk[j] as int,
                    j + 1,
                ),
        decreases i,
    {
        i -= 1;
        let ghost h0 = heads@;
        let ghost n0 = next@;
        let hashed = match &ks[i] {
            Some(v) => match v {
                Value::Null => None,
                _ => Some(hash_value(v, KEY_SEED)),
            },
            None => None,
        };
        if let Some(h) = hashed {
            let b = bucket(h, mask);
            proof {
                assert(bk[i as int] == b);
            }
            let hb = heads[b];
            next[i] = hb;
            heads[b] = i;
        } else {
            proof {
                assert(bk[i as int] == nb);
            }
        }
        proof {
            assert forall|b: int| 0 <= b < nb implies #[trigger] heads@[b] as int == fst(
                bk,
                b,
                i as int,
            ) by {
                assert(h0[b] as int == fst(bk, b, i + 1));
            }
            assert forall|j: int| i <= j < n && (bk[j] as int) < nb implies #[trigger] next@[j] as int
                == fst(bk, bk[j] as int, j + 1) by {
                if j > i {
                    assert(n0[j] as int == fst(bk, bk[j] as int, j + 1));
                }
            }
        }
    }
    Ok((heads, next, mask))
}

/// The build side of a hash join: its rows, their keys, how many of the
/// keys fail, the one type of the non-NULL ones (`kinds`), and the chains
/// of the keys' buckets.
pub(crate) struct Build<'a> {
    pub(crate) rows: &'a Vec<Vec<Value>>,
    pub(crate) ks: Vec<Option<Value>>,
    pub(crate) nf: usize,
    pub(crate) t: u8,
    pub(crate) heads: Vec<usize>,
    pub(crate) next: Vec<usize>,
    pub(crate) mask: usize,
}

impl<'a> Build<'a> {
    /// The keys are those `kb` gives on the rows, and the chains are theirs.
    pub(crate) closed spec fn wf(&self, kb: sp::Expr) -> bool {
        &&& keys_of(self.ks@, kb, self.rows.deep_view())
        &&& kinds(self.ks@, self.nf, self.t)
        &&& self.mask < usize::MAX / 2
        &&& chain_wf(kbks(self.ks@, self.mask), self.mask + 1, self.heads@, self.next@)
    }
}

/// The build of the rows `bs` on the key `kb`.
pub(crate) fn build<'a>(kb: &Expr, bs: &'a Vec<Vec<Value>>, g: Global) -> (r: Result<Build<'a>, EvalError>)
    ensures
        match r {
            Ok(b) => b.wf(lower(*kb)) && b.rows.deep_view() == bs.deep_view(),
            Err(e) => e == EvalError::OutOfMemory,
        },
{
    let (ks, nf, t) = build_keys(kb, bs)?;
    let (heads, next, mask) = build_chains(&ks, g)?;
    Ok(Build { rows: bs, ks, nf, t, heads, next, mask })
}

/// `probe_out` of the probe key expression `kp` and the build key `kb`.
spec fn pout(kp: &Expr, kb: sp::Expr, bs: Seq<sp::Row>, bl: bool) -> spec_fn(sp::Row) -> Seq<sp::Row> {
    probe_out(lower(*kp), kb, bs, bl)
}

/// Add the rows of the probe row `p`, whose key is `kv` (`None`: it
/// fails), checking each build row.
fn scan_row(
    p: &[Value],
    kv: Option<&ValRef<'_>>,
    side: &Build,
    bl: bool,
    out: &mut Vec<Vec<Value>>,
    Ghost(kp): Ghost<sp::Expr>,
    Ghost(kb): Ghost<sp::Expr>,
) -> (r: Result<(), EvalError>)
    requires
        side.wf(kb),
        match kv {
            Some(u) => sp::ev(kp, values_view(p@)) == sp::Ev::Val(u@),
            None => sp::ev(kp, values_view(p@)) is Fail,
        },
    ensures
        match r {
            Ok(()) => final(out).deep_view() == old(out).deep_view() + side.rows.deep_view().flat_map(
                emit(kp, kb, values_view(p@), bl),
            ),
            Err(e) => e == EvalError::OutOfMemory,
        },
{
    let ghost pv = values_view(p@);
    let ghost bd = side.rows.deep_view();
    let ghost f = emit(kp, kb, pv, bl);
    let ghost out0 = out.deep_view();
    proof {
        lemma_flat_map_empty(bd.take(0), f);
        assert(out0 + Seq::<sp::Row>::empty() =~= out0);
    }
    let mut j: usize = 0;
    while j < side.rows.len()
        invariant
            0 <= j <= side.rows@.len(),
            pv == values_view(p@),
            bd == side.rows.deep_view(),
            f == emit(kp, kb, pv, bl),
            side.wf(kb),
            bd == side.rows.deep_view(),
            match kv {
                Some(u) => sp::ev(kp, pv) == sp::Ev::Val(u@),
                None => sp::ev(kp, pv) is Fail,
            },
            out.deep_view() == out0 + bd.take(j as int).flat_map(f),
        decreases side.rows@.len() - j,
    {
        let ghost b = bd[j as int];
        let pass = match kv {
            None => true,
            Some(u) => match &side.ks[j] {
                None => true,
                Some(w) => pass_vals(u, w),
            },
        };
        proof {
            lemma_key_out(sp::ev(kp, pv), sp::ev(kb, b));
            assert(key_is(side.ks@[j as int], sp::ev(kb, b)));
            assert(pass == kpass(sp::ev(kp, pv), sp::ev(kb, b)));
        }
        let ghost before = out.deep_view();
        if pass {
            proof {
                lemma_vv_deep(side.rows@[j as int]);
            }
            let row = if bl {
                concat_row(side.rows[j].as_slice(), p)?
            } else {
                concat_row(p, side.rows[j].as_slice())?
            };
            if try_push(out, row).is_err() {
                return Err(EvalError::OutOfMemory);
            }
            proof {
                assert(out.deep_view() =~= before + seq![glue(pv, b, bl)]);
            }
        } else {
            assert(before + f(b) =~= before);
        }
        proof {
            assert(bd.take(j + 1) =~= bd.take(j as int).push(b));
            lemma_flat_map_push(bd.take(j as int), b, f);
            assert(out0 + bd.take(j + 1).flat_map(f) =~= out0 + bd.take(j as int).flat_map(f) + f(b));
        }
        j += 1;
    }
    proof {
        assert(bd.take(j as int) =~= bd);
    }
    Ok(())
}

/// Add the rows of the probe row `p`, whose key is the non-NULL value `u`
/// of the one type of the non-NULL build keys, none of which fails: the
/// build rows with the key `u`, found by its hash.
fn chain_row(
    p: &[Value],
    u: &ValRef<'_>,
    side: &Build,
    bl: bool,
    out: &mut Vec<Vec<Value>>,
    Ghost(kp): Ghost<sp::Expr>,
    Ghost(kb): Ghost<sp::Expr>,
) -> (r: Result<(), EvalError>)
    requires
        side.wf(kb),
        side.nf == 0,
        side.t == tag(u@),
        !(u@ is Null),
        sp::ev(kp, values_view(p@)) == sp::Ev::Val(u@),
    ensures
        match r {
            Ok(()) => final(out).deep_view() == old(out).deep_view() + side.rows.deep_view().flat_map(
                emit(kp, kb, values_view(p@), bl),
            ),
            Err(e) => e == EvalError::OutOfMemory,
        },
{
    let ghost pv = values_view(p@);
    let ghost bd = side.rows.deep_view();
    let ghost f = emit(kp, kb, pv, bl);
    let ghost out0 = out.deep_view();
    let ghost bk = kbks(side.ks@, side.mask);
    let ghost n = bd.len() as int;
    let ghost nb = side.mask + 1;
    let h = hash_ref(u, KEY_SEED);
    let b = bucket(h, side.mask);
    proof {
        // A build row outside bucket `b` has a NULL key or another value.
        assert forall|q: int| 0 <= q < n && bk[q] != b implies #[trigger] f(bd[q]) == Seq::<
            sp::Row,
        >::empty() by {
            assert(key_is(side.ks@[q], sp::ev(kb, bd[q])));
            let w = side.ks@[q]->Some_0;
            lemma_key_out(sp::Ev::Val(u@), sp::Ev::Val(w@));
            if !(w@ is Null) {
                lemma_tag(u@, w@);
                assert(w@ != u@);
            }
        }
        assert(side.heads@[b as int] as int == fst(bk, b as int, 0));
        lemma_fst(bk, b as int, 0);
    }
    let mut j = side.heads[b];
    proof {
        lemma_skip(bd, f, 0, j as int);
        lemma_flat_map_empty(bd.take(0), f);
        assert(out0 + Seq::<sp::Row>::empty() =~= out0);
    }
    let nr = side.next.len();
    while j < nr
        invariant
            pv == values_view(p@),
            bd == side.rows.deep_view(),
            f == emit(kp, kb, pv, bl),
            side.wf(kb),
            side.nf == 0,
            side.t == tag(u@),
            !(u@ is Null),
            sp::ev(kp, pv) == sp::Ev::Val(u@),
            bk == kbks(side.ks@, side.mask),
            chain_wf(bk, nb, side.heads@, side.next@),
            n == bd.len(),
            nr == n,
            nb == side.mask + 1,
            b < nb,
            b == bucket_of(hash_val_spec(u@, KEY_SEED), side.mask),
            0 <= j <= n,
            j < n ==> bk[j as int] == b,
            forall|q: int| 0 <= q < n && bk[q] != b ==> #[trigger] f(bd[q]) == Seq::<sp::Row>::empty(),
            out.deep_view() == out0 + bd.take(j as int).flat_map(f),
        decreases n - j,
    {
        let ghost bj = bd[j as int];
        let hit = match &side.ks[j] {
            Some(w) => value_eq_ref(w, u),
            None => false,
        };
        proof {
            assert(key_is(side.ks@[j as int], sp::ev(kb, bj)));
            let w = side.ks@[j as int]->Some_0;
            lemma_key_out(sp::Ev::Val(u@), sp::Ev::Val(w@));
            if !(w@ is Null) {
                lemma_tag(u@, w@);
            }
            assert(f(bj) == if hit {
                seq![glue(pv, bj, bl)]
            } else {
                Seq::<sp::Row>::empty()
            });
        }
        let ghost before = out.deep_view();
        if hit {
            proof {
                lemma_vv_deep(side.rows@[j as int]);
            }
            let row = if bl {
                concat_row(side.rows[j].as_slice(), p)?
            } else {
                concat_row(p, side.rows[j].as_slice())?
            };
            if try_push(out, row).is_err() {
                return Err(EvalError::OutOfMemory);
            }
            proof {
                assert(out.deep_view() =~= before + seq![glue(pv, bj, bl)]);
            }
        } else {
            assert(before + f(bj) =~= before);
        }
        proof {
            assert(bd.take(j + 1) =~= bd.take(j as int).push(bj));
            lemma_flat_map_push(bd.take(j as int), bj, f);
            assert(out0 + bd.take(j + 1).flat_map(f) =~= out0 + bd.take(j as int).flat_map(f) + f(bj));
            assert(side.next@[j as int] as int == fst(bk, b as int, j + 1));
            lemma_fst(bk, b as int, j + 1);
        }
        let j2 = side.next[j];
        proof {
            lemma_skip(bd, f, j + 1, j2 as int);
        }
        j = j2;
    }
    proof {
        assert(bd.take(n) =~= bd);
    }
    Ok(())
}

/// Add the rows of the probe row `p` (key `kp`) against the build `side`.
pub(crate) fn probe_row(
    kp: &Expr,
    Ghost(lb): Ghost<sp::Expr>,
    p: &[Value],
    side: &Build,
    bl: bool,
    out: &mut Vec<Vec<Value>>,
) -> (r: Result<(), EvalError>)
    requires
        side.wf(lb),
    ensures
        match r {
            Ok(()) => final(out).deep_view() == old(out).deep_view() + probe_out(
                lower(*kp),
                lb,
                side.rows.deep_view(),
                bl,
            )(values_view(p@)),
            Err(e) => e == EvalError::OutOfMemory,
        },
{
    let ghost pv = values_view(p@);
    let ghost bd = side.rows.deep_view();
    let ghost lp = lower(*kp);
    let ghost before = out.deep_view();
    let rv = ValuesRow { vals: p };
    let kv = eval_in(kp, &rv);
    proof {
        lemma_eval_refines(*kp, pv);
    }
    match kv {
        Err(_) => scan_row(p, None, side, bl, out, Ghost(lp), Ghost(lb))?,
        Ok(u) => {
            let tu = tag_ref(&u);
            if side.nf == 0 && (tu == 0 || side.t == 0) {
                proof {
                    let f = emit(lp, lb, pv, bl);
                    assert forall|q: int| 0 <= q < bd.len() implies #[trigger] f(bd[q]).len()
                        == 0 by {
                        assert(key_is(side.ks@[q], sp::ev(lb, bd[q])));
                        let w = side.ks@[q]->Some_0;
                        lemma_key_out(sp::Ev::Val(u@), sp::Ev::Val(w@));
                        if !(w@ is Null) {
                            lemma_tag(w@, w@);
                        }
                    }
                    lemma_flat_map_nothing(bd, f);
                    assert(before + Seq::<sp::Row>::empty() =~= before);
                }
            } else if side.nf == 0 && side.t == tu {
                chain_row(p, &u, side, bl, out, Ghost(lp), Ghost(lb))?
            } else {
                scan_row(p, Some(&u), side, bl, out, Ghost(lp), Ghost(lb))?
            }
        },
    }
    assert(probe_out(lp, lb, bd, bl)(pv) == bd.flat_map(emit(lp, lb, pv, bl)));
    Ok(())
}

/// The probe rows of one morsel of a hash node.
const PROBE_MORSEL: usize = 4096;

/// The rows of each probe row of `ps` (key `kp`) against the build `side`,
/// in probe order.
fn probe_rows(
    kp: &Expr,
    Ghost(lb): Ghost<sp::Expr>,
    ps: &[Vec<Value>],
    side: &Build,
    bl: bool,
) -> (r: Result<Vec<Vec<Value>>, EvalError>)
    requires
        side.wf(lb),
    ensures
        match r {
            Ok(v) => v.deep_view() == rows_of(ps@).flat_map(pout(kp, lb, side.rows.deep_view(), bl)),
            Err(e) => e == EvalError::OutOfMemory,
        },
{
    let ghost pd = rows_of(ps@);
    let ghost bd = side.rows.deep_view();
    let ghost lp = lower(*kp);
    let ghost big = probe_out(lp, lb, bd, bl);
    let mut out: Vec<Vec<Value>> = Vec::new();
    proof {
        lemma_flat_map_empty(pd.take(0), big);
        assert(out.deep_view() =~= Seq::<sp::Row>::empty());
    }
    let mut i: usize = 0;
    while i < ps.len()
        invariant
            0 <= i <= ps@.len(),
            pd == rows_of(ps@),
            bd == side.rows.deep_view(),
            lp == lower(*kp),
            big == probe_out(lp, lb, bd, bl),
            side.wf(lb),
            out.deep_view() == pd.take(i as int).flat_map(big),
        decreases ps@.len() - i,
    {
        let p = ps[i].as_slice();
        let ghost pv = pd[i as int];
        proof {
            lemma_vv_deep(ps@[i as int]);
            assert(values_view(p@) == pv);
        }
        probe_row(kp, Ghost(lb), p, side, bl, &mut out)?;
        proof {
            assert(big(pv) == bd.flat_map(emit(lp, lb, pv, bl)));
            assert(pd.take(i + 1) =~= pd.take(i as int).push(pv));
            lemma_flat_map_push(pd.take(i as int), pv, big);
        }
        i += 1;
    }
    proof {
        assert(pd.take(i as int) =~= pd);
    }
    Ok(out)
}

/// The hash join of the probe rows `ps` (key `kp`) and the build rows `bs`
/// (key `kb`): each probe row with each build row it passes with, in build
/// order (`bl`: the build rows are the left side's). The build is made
/// once; morsels of probe rows probe it through `par_map`, and their rows
/// are concatenated in probe order.
pub(crate) fn hash_rows(
    kp: &Expr,
    kb: &Expr,
    ps: &Vec<Vec<Value>>,
    bs: &Vec<Vec<Value>>,
    bl: bool,
    g: Global,
) -> (r:
    Result<Vec<Vec<Value>>, EvalError>)
    ensures
        match r {
            Ok(v) => v.deep_view() == ps.deep_view().flat_map(
                probe_out(lower(*kp), lower(*kb), bs.deep_view(), bl),
            ),
            Err(e) => e == EvalError::OutOfMemory,
        },
{
    let ghost lb = lower(*kb);
    let ghost big = probe_out(lower(*kp), lb, bs.deep_view(), bl);
    let side = build(kb, bs, g)?;
    let pr = ps.as_slice();
    proof {
        assert(rows_of(pr@) =~= ps.deep_view());
    }
    if pr.len() <= PROBE_MORSEL {
        return probe_rows(kp, Ghost(lb), pr, &side, bl);
    }
    let bounds = morsel_bounds_in(pr.len(), PROBE_MORSEL, g)?;
    let sr = &side;
    let gk = Ghost(lb);
    let run = |b: (usize, usize)| -> (p: Result<Vec<Vec<Value>>, EvalError>)
        requires
            b.0 <= b.1 <= pr@.len(),
            sr.wf(gk@),
        ensures
            match p {
                Ok(v) => v.deep_view() == rows_of(pr@.subrange(b.0 as int, b.1 as int)).flat_map(
                    pout(kp, gk@, sr.rows.deep_view(), bl),
                ),
                Err(e) => e == EvalError::OutOfMemory,
            },
        { probe_rows(kp, gk, vstd::slice::slice_subrange(pr, b.0, b.1), sr, bl) };
    assert forall|i: int| 0 <= i < bounds@.len() implies #[trigger] run.requires((bounds@[i],)) by {
        assert(bounds@[i].0 <= bounds@[i].1 <= pr@.len());
    }
    let parts = par_map(bounds.as_slice(), run);
    let ghost f = |rs: Seq<Seq<Val>>| Ok::<Seq<Seq<Val>>, EvalError>(rs.flat_map(big));
    let ghost chunks = Seq::new(
        bounds@.len(),
        |i: int| vals_rows(pr@.subrange(bounds@[i].0 as int, bounds@[i].1 as int)),
    );
    let ghost specs = Seq::new(bounds@.len(), |i: int| f(chunks[i]));
    proof {
        lemma_vals_chunks(pr@, bounds@, chunks, bounds@.len() as int);
        assert(chunks.take(chunks.len() as int) =~= chunks);
        assert(specs.take(specs.len() as int) =~= specs);
        assert(pr@.subrange(0, pr@.len() as int) =~= pr@);
        lemma_rows_of_vals(pr@);
        lemma_flat_map_empty(Seq::<Seq<Val>>::empty(), big);
        assert forall|a: Seq<Seq<Val>>, b: Seq<Seq<Val>>| #[trigger] f(a + b) == cat_res(f(a), f(b)) by {
            lemma_flat_map_add(a, b, big);
        }
        lemma_chunks(f, chunks, specs, chunks.len() as int);
        assert forall|i: int| 0 <= i < specs.len() implies or_oom(rows_view(#[trigger] parts@[i]), specs[i]) by {
            assert(run.ensures((bounds@[i],), parts@[i]));
            lemma_rows_of_vals(pr@.subrange(bounds@[i].0 as int, bounds@[i].1 as int));
        }
    }
    concat_rows(parts, Ghost(specs), g)
}

/// Every row of `xs` has `n` columns.
pub(crate) fn rows_len(xs: &Vec<Vec<Value>>, n: usize) -> (b: bool)
    ensures
        b ==> all_len(xs.deep_view(), n as nat),
{
    let mut i: usize = 0;
    while i < xs.len()
        invariant
            0 <= i <= xs@.len(),
            forall|q: int| 0 <= q < i ==> (#[trigger] xs.deep_view()[q]).len() == n,
        decreases xs@.len() - i,
    {
        if xs[i].len() != n {
            return false;
        }
        i += 1;
    }
    true
}

} // verus!
