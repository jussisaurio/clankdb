// Used only by ghost code, which rustc builds erase.
#[cfg(verus_keep_ghost)]
use crate::lemmas::*;
use clank_spec::*;
use std::sync::Arc;
use vstd::prelude::*;

mod codec;
pub use codec::*;

verus! {

/// Maximum rows per leaf; leaves produced by `Tree::apply` never exceed it.
pub const LEAF_MAX: usize = 1024;

/// Target rows per leaf when splitting.
pub const LEAF_TARGET: usize = 512;

/// An immutable columnar leaf block: a sorted key vector plus one typed
/// column vector per table column (PAX layout).
pub struct Leaf {
    keys: Vec<i64>,
    cols: Vec<Column>,
}

/// Strictly increasing key vector.
pub open spec fn keys_strict(k: Seq<i64>) -> bool {
    forall|i: int, j: int| 0 <= i < j < k.len() ==> #[trigger] k[i] < #[trigger] k[j]
}

/// Row `i` of a set of column vectors.
pub open spec fn row_at(cols: Seq<Column>, i: int) -> Seq<Val> {
    Seq::new(cols.len(), |c: int| cols[c].val(i))
}

/// The rows described by a key vector and column vectors.
pub open spec fn raw_entries(keys: Seq<i64>, cols: Seq<Column>) -> Seq<Entry> {
    Seq::new(keys.len(), |i: int| (keys[i], row_at(cols, i)))
}

/// Every column is well formed and has one value per key.
pub open spec fn cols_ok(cols: Seq<Column>, n: nat) -> bool {
    forall|c: int|
        #![trigger cols[c]]
        0 <= c < cols.len() ==> cols[c].wf() && cols[c].spec_len() == n
}

impl Leaf {
    /// The column types of this leaf.
    pub closed spec fn schema(&self) -> Seq<ColType> {
        self.cols@.map_values(|c: Column| c.ty())
    }

    /// The rows of this leaf in key order.
    ///
    /// (Guarded by key order so that `lemma_wf` holds without appealing to
    /// the type invariant; under the invariant the guard is always true.)
    pub closed spec fn entries(&self) -> Seq<Entry> {
        if keys_strict(self.keys@) {
            raw_entries(self.keys@, self.cols@)
        } else {
            Seq::empty()
        }
    }

    pub closed spec fn inv(&self) -> bool {
        &&& cols_ok(self.cols@, self.keys@.len())
        &&& keys_strict(self.keys@)
    }

    #[verifier::type_invariant]
    spec fn type_inv(&self) -> bool {
        self.inv()
    }

    /// Leaves are sorted and every row conforms to the schema.
    pub proof fn lemma_wf(&self)
        ensures
            keys_sorted(self.entries()),
            entries_fit(self.entries(), self.schema()),
    {
        if keys_strict(self.keys@) {
            let e = raw_entries(self.keys@, self.cols@);
            assert forall|i: int, j: int| 0 <= i < j < e.len() implies (#[trigger] e[i]).0 < (
            #[trigger] e[j]).0 by {
                assert(self.keys@[i] < self.keys@[j]);
            }
            assert forall|i: int| 0 <= i < e.len() implies #[trigger] row_fits(
                e[i].1,
                self.schema(),
            ) by {
                let r = e[i].1;
                assert(r == row_at(self.cols@, i));
                assert forall|c: int| 0 <= c < r.len() implies #[trigger] val_fits(
                    r[c],
                    self.schema()[c],
                ) by {
                    assert(r[c] == self.cols@[c].val(i));
                    assert(self.schema()[c] == self.cols@[c].ty());
                    match self.cols@[c] {
                        Column::Int { .. } => {},
                        Column::Text { .. } => {},
                    }
                }
            }
        }
    }

    pub fn len(&self) -> (n: usize)
        ensures
            n == self.entries().len(),
    {
        proof {
            use_type_invariant(self);
        }
        self.keys.len()
    }

    pub fn ncols(&self) -> (n: usize)
        ensures
            n == self.schema().len(),
    {
        self.cols.len()
    }

    pub fn key(&self, i: usize) -> (k: i64)
        requires
            i < self.entries().len(),
        ensures
            k == self.entries()[i as int].0,
    {
        proof {
            use_type_invariant(self);
        }
        self.keys[i]
    }

    /// The key vector (for vectorized range location).
    pub fn keys(&self) -> (r: &[i64])
        ensures
            r@.len() == self.entries().len(),
            forall|i: int| 0 <= i < r@.len() ==> #[trigger] r@[i] == self.entries()[i].0,
    {
        proof {
            use_type_invariant(self);
        }
        self.keys.as_slice()
    }

    /// Raw access to column `c`, for vectorized kernels.
    pub fn column(&self, c: usize) -> (r: &Column)
        requires
            c < self.schema().len(),
        ensures
            r.wf(),
            r.ty() == self.schema()[c as int],
            r.spec_len() == self.entries().len(),
            forall|i: int|
                0 <= i < self.entries().len() ==> #[trigger] r.val(i) == self.entries()[i].1[c as int],
    {
        proof {
            use_type_invariant(self);
        }
        &self.cols[c]
    }

    /// Materialize row `i`; `Err` if the row cannot be allocated.
    pub fn row(&self, i: usize) -> (res: Result<Vec<Value>, OutOfMemory>)
        requires
            i < self.entries().len(),
        ensures
            res matches Ok(r) ==> r.deep_view() == self.entries()[i as int].1,
    {
        proof {
            use_type_invariant(self);
        }
        let mut r: Vec<Value> = Vec::new();
        if r.try_reserve_exact(self.cols.len()).is_err() {
            return Err(OutOfMemory);
        }
        let mut c: usize = 0;
        while c < self.cols.len()
            invariant
                0 <= c <= self.cols@.len(),
                r@.len() == c,
                self.inv(),
                i < self.keys@.len(),
                forall|k: int| 0 <= k < c ==> #[trigger] r@[k]@ == self.cols@[k].val(i as int),
            decreases self.cols@.len() - c,
        {
            assert(self.cols@[c as int].wf());
            if try_push(&mut r, self.cols[c].get(i)).is_err() {
                return Err(OutOfMemory);
            }
            c += 1;
        }
        assert(r.deep_view() =~= self.entries()[i as int].1);
        Ok(r)
    }

    /// Build a leaf from sorted keys and conforming rows.
    pub fn from_rows(schema: &[ColType], keys: &[i64], rows: &[Vec<Value>]) -> (l: Leaf)
        requires
            keys.len() == rows.len(),
            forall|i: int, j: int| 0 <= i < j < keys@.len() ==> #[trigger] keys@[i] < #[trigger] keys@[j],
            forall|i: int| 0 <= i < rows@.len() ==> row_fits(#[trigger] rows@[i].deep_view(), schema@),
        ensures
            l.schema() == schema@,
            l.entries() == Seq::new(keys@.len(), |i: int| (keys@[i], rows@[i].deep_view())),
    {
        let n = keys.len();
        let mut kv: Vec<i64> = Vec::with_capacity(n);
        kv.extend_from_slice(keys);
        assert(kv@ =~= keys@);
        let mut cols: Vec<Column> = Vec::with_capacity(schema.len());
        let mut c: usize = 0;
        while c < schema.len()
            invariant
                0 <= c <= schema@.len(),
                n == rows@.len(),
                cols@.len() == c,
                cols_ok(cols@, n as nat),
                forall|i: int| 0 <= i < rows@.len() ==> row_fits(#[trigger] rows@[i].deep_view(), schema@),
                forall|c2: int| 0 <= c2 < c ==> (#[trigger] cols@[c2]).ty() == schema@[c2],
                forall|c2: int, i: int|
                    0 <= c2 < c && 0 <= i < n ==> #[trigger] cols@[c2].val(i)
                        == rows@[i].deep_view()[c2],
            decreases schema@.len() - c,
        {
            let mut col = col_new(schema[c], n);
            let mut i: usize = 0;
            while i < n
                invariant
                    0 <= i <= n,
                    c < schema@.len(),
                    n == rows@.len(),
                    col.wf(),
                    col.ty() == schema@[c as int],
                    col.spec_len() == i,
                    forall|i: int| 0 <= i < rows@.len() ==> row_fits(#[trigger] rows@[i].deep_view(), schema@),
                    forall|i2: int| 0 <= i2 < i ==> #[trigger] col.val(i2) == rows@[i2].deep_view()[c as int],
                decreases n - i,
            {
                assert(row_fits(rows@[i as int].deep_view(), schema@));
                assert(rows@[i as int].deep_view()[c as int] == rows@[i as int]@[c as int]@);
                assert(val_fits(rows@[i as int].deep_view()[c as int], schema@[c as int]));
                col = col_push(col, &rows[i][c]);
                i += 1;
            }
            cols.push(col);
            c += 1;
        }
        let l = Leaf { keys: kv, cols };
        proof {
            assert(l.schema() =~= schema@);
            let want = Seq::new(keys@.len(), |i: int| (keys@[i], rows@[i].deep_view()));
            assert forall|i: int| 0 <= i < n implies #[trigger] raw_entries(kv@, cols@)[i] == want[i] by {
                assert(row_fits(rows@[i].deep_view(), schema@));
                assert(row_at(cols@, i) =~= rows@[i].deep_view());
            }
            assert(raw_entries(kv@, cols@) =~= want);
        }
        l
    }

    /// Build a leaf from a plan: runs of existing leaves and new rows.
    pub fn from_pieces(schema: &[ColType], ps: &[Piece]) -> (l: Leaf)
        requires
            forall|i: int| 0 <= i < ps@.len() ==> piece_ok(#[trigger] ps@[i], schema@),
            keys_sorted(plan_ents(ps@)),
        ensures
            l.schema() == schema@,
            l.entries() == plan_ents(ps@),
    {
        let ghost f = piece_fn();
        let ghost pe = plan_ents(ps@);
        let mut kv: Vec<i64> = Vec::with_capacity(ps.len());
        let mut j: usize = 0;
        while j < ps.len()
            invariant
                0 <= j <= ps@.len(),
                f == piece_fn(),
                forall|i: int| 0 <= i < ps@.len() ==> piece_ok(#[trigger] ps@[i], schema@),
                kv@.len() == cat(ps@.subrange(0, j as int), f).len(),
                forall|i: int|
                    0 <= i < kv@.len() ==> #[trigger] kv@[i] == cat(ps@.subrange(0, j as int), f)[i].0,
            decreases ps@.len() - j,
        {
            let ghost before = cat(ps@.subrange(0, j as int), f);
            proof {
                lemma_cat_prefix_step(ps@, j as int, f);
            }
            match &ps[j] {
                Piece::Run(l, s, e) => {
                    proof {
                        use_type_invariant(*l);
                    }
                    let ghost old_kv = kv@;
                    kv.extend_from_slice(&l.keys.as_slice()[*s..*e]);
                    proof {
                        assert forall|i: int| 0 <= i < kv@.len() implies #[trigger] kv@[i] == cat(
                            ps@.subrange(0, j + 1),
                            f,
                        )[i].0 by {
                            if i >= old_kv.len() {
                                assert(kv@[i] == l.keys@[*s + i - old_kv.len()]);
                            }
                        }
                    }
                },
                Piece::Put(k, _r) => {
                    kv.push(*k);
                },
            }
            j += 1;
        }
        assert(ps@.subrange(0, ps@.len() as int) =~= ps@);
        proof {
            lemma_plan_fit(ps@, schema@);
        }
        let mut cols: Vec<Column> = Vec::with_capacity(schema.len());
        let mut c: usize = 0;
        while c < schema.len()
            invariant
                0 <= c <= schema@.len(),
                f == piece_fn(),
                pe == plan_ents(ps@),
                entries_fit(pe, schema@),
                forall|i: int| 0 <= i < ps@.len() ==> piece_ok(#[trigger] ps@[i], schema@),
                cols@.len() == c,
                cols_ok(cols@, pe.len()),
                forall|c2: int| 0 <= c2 < c ==> (#[trigger] cols@[c2]).ty() == schema@[c2],
                forall|c2: int, i: int|
                    0 <= c2 < c && 0 <= i < pe.len() ==> #[trigger] cols@[c2].val(i) == pe[i].1[c2],
            decreases schema@.len() - c,
        {
            // One pass over the plan per column, with the column's arrays
            // in locals of their own type.
            let col = match schema[c] {
                ColType::Int => build_int(Ghost(schema@), ps, c, kv.len()),
                ColType::Text => build_text(Ghost(schema@), ps, c, kv.len()),
            };
            cols.push(col);
            c += 1;
        }
        let l = Leaf { keys: kv, cols };
        proof {
            assert(l.schema() =~= schema@);
            assert forall|i: int| 0 <= i < pe.len() implies #[trigger] raw_entries(kv@, cols@)[i]
                == pe[i] by {
                assert(row_fits(pe[i].1, schema@));
                assert(row_at(cols@, i) =~= pe[i].1);
            }
            assert(raw_entries(kv@, cols@) =~= pe);
            assert forall|i: int, j: int| 0 <= i < j < kv@.len() implies #[trigger] kv@[i]
                < #[trigger] kv@[j] by {
                assert(pe[i].0 < pe[j].0);
            }
        }
        l
    }
}

// ---------------------------------------------------------------------------
// Leaf-building plans
// ---------------------------------------------------------------------------
/// One piece of a leaf-building plan: a run `[s, e)` of an existing leaf, or
/// one new row.
pub enum Piece<'a> {
    Run(&'a Leaf, usize, usize),
    Put(i64, &'a Vec<Value>),
}

pub open spec fn piece_ents(p: Piece) -> Seq<Entry> {
    match p {
        Piece::Run(l, s, e) => l.entries().subrange(s as int, e as int),
        Piece::Put(k, r) => seq![(k, r.deep_view())],
    }
}

pub open spec fn piece_fn<'a>() -> spec_fn(Piece<'a>) -> Seq<Entry> {
    |p: Piece<'a>| piece_ents(p)
}

pub open spec fn piece_ok(p: Piece, sch: Seq<ColType>) -> bool {
    match p {
        Piece::Run(l, s, e) => s <= e <= l.entries().len() && l.schema() == sch,
        Piece::Put(k, r) => row_fits(r.deep_view(), sch),
    }
}

/// The rows a plan produces.
pub open spec fn plan_ents<'a>(ps: Seq<Piece<'a>>) -> Seq<Entry> {
    cat(ps, piece_fn())
}

pub proof fn lemma_piece_fit(p: Piece, sch: Seq<ColType>)
    requires
        piece_ok(p, sch),
    ensures
        entries_fit(piece_ents(p), sch),
{
    match p {
        Piece::Run(l, s, e) => {
            l.lemma_wf();
            lemma_fit_sub(l.entries(), s as int, e as int, sch);
        },
        Piece::Put(k, r) => {},
    }
}

pub proof fn lemma_plan_fit(ps: Seq<Piece>, sch: Seq<ColType>)
    requires
        forall|i: int| 0 <= i < ps.len() ==> piece_ok(#[trigger] ps[i], sch),
    ensures
        entries_fit(plan_ents(ps), sch),
{
    assert forall|i: int| 0 <= i < ps.len() implies entries_fit(#[trigger] piece_fn()(ps[i]), sch) by {
        lemma_piece_fit(ps[i], sch);
    }
    lemma_cat_fit(ps, piece_fn(), sch);
}

// ---------------------------------------------------------------------------
// Column builders
// ---------------------------------------------------------------------------
/// An empty column with room for `n` rows.
fn col_new(ty: ColType, n: usize) -> (r: Column)
    ensures
        r.wf(),
        r.ty() == ty,
        r.spec_len() == 0,
{
    match ty {
        ColType::Int => Column::Int { vals: Vec::with_capacity(n), valid: Vec::with_capacity(n) },
        ColType::Text => {
            let mut offsets: Vec<usize> = Vec::with_capacity(if n < usize::MAX {
                n + 1
            } else {
                n
            });
            offsets.push(0);
            Column::Text { offsets, data: Vec::new(), valid: Vec::with_capacity(n) }
        },
    }
}

/// Append one value.
fn col_push(col: Column, v: &Value) -> (r: Column)
    requires
        col.wf(),
        val_fits(v@, col.ty()),
    ensures
        r.wf(),
        r.ty() == col.ty(),
        r.spec_len() == col.spec_len() + 1,
        forall|i: int| 0 <= i < col.spec_len() ==> #[trigger] r.val(i) == col.val(i),
        r.val(col.spec_len() as int) == v@,
{
    match col {
        Column::Int { mut vals, mut valid } => {
            int_push(&mut vals, &mut valid, v);
            Column::Int { vals, valid }
        },
        Column::Text { mut offsets, mut data, mut valid } => {
            text_push(&mut offsets, &mut data, &mut valid, v);
            Column::Text { offsets, data, valid }
        },
    }
}

/// The integer column of these arrays.
spec fn int_col(vals: Vec<i64>, valid: Vec<bool>) -> Column {
    Column::Int { vals, valid }
}

/// The text column of these arrays.
spec fn text_col(offsets: Vec<usize>, data: Vec<u8>, valid: Vec<bool>) -> Column {
    Column::Text { offsets, data, valid }
}

/// Append one value to the arrays of an integer column.
#[inline(always)]
fn int_push(vals: &mut Vec<i64>, valid: &mut Vec<bool>, v: &Value)
    requires
        int_col(*old(vals), *old(valid)).wf(),
        val_fits(v@, ColType::Int),
    ensures
        int_col(*final(vals), *final(valid)).wf(),
        final(valid)@.len() == old(valid)@.len() + 1,
        forall|i: int|
            0 <= i < old(valid)@.len() ==> #[trigger] int_col(*final(vals), *final(valid)).val(i)
                == int_col(*old(vals), *old(valid)).val(i),
        int_col(*final(vals), *final(valid)).val(old(valid)@.len() as int) == v@,
{
    let ghost ov = vals@;
    let ghost ob = valid@;
    match v {
        Value::Int(x) => {
            vals.push(*x);
            valid.push(true);
        },
        _ => {
            vals.push(0);
            valid.push(false);
        },
    }
    assert(vals@.drop_last() =~= ov);
    assert(valid@.drop_last() =~= ob);
}

/// Append rows `[s, e)` of the integer column `src` to the arrays of an
/// integer column.
#[inline(always)]
fn int_push_run(vals: &mut Vec<i64>, valid: &mut Vec<bool>, src: &Column, s: usize, e: usize)
    requires
        int_col(*old(vals), *old(valid)).wf(),
        src.wf(),
        src.ty() == ColType::Int,
        s <= e <= src.spec_len(),
    ensures
        int_col(*final(vals), *final(valid)).wf(),
        final(valid)@.len() == old(valid)@.len() + (e - s),
        forall|i: int|
            0 <= i < old(valid)@.len() ==> #[trigger] int_col(*final(vals), *final(valid)).val(i)
                == int_col(*old(vals), *old(valid)).val(i),
        forall|k: int|
            0 <= k < e - s ==> #[trigger] int_col(*final(vals), *final(valid)).val(
                old(valid)@.len() + k,
            ) == src.val(s + k),
{
    match src {
        Column::Int { vals: sv, valid: sb } => {
            let ghost ov = vals@;
            let ghost ob = valid@;
            vals.extend_from_slice(&sv.as_slice()[s..e]);
            valid.extend_from_slice(&sb.as_slice()[s..e]);
            assert(vals@ =~= ov + sv@.subrange(s as int, e as int));
            assert(valid@ =~= ob + sb@.subrange(s as int, e as int));
        },
        Column::Text { .. } => {
            proof {
                assert(false);
            }
        },
    }
}

/// Append one value to the arrays of a text column.
#[inline(always)]
fn text_push(offsets: &mut Vec<usize>, data: &mut Vec<u8>, valid: &mut Vec<bool>, v: &Value)
    requires
        text_col(*old(offsets), *old(data), *old(valid)).wf(),
        val_fits(v@, ColType::Text),
    ensures
        text_col(*final(offsets), *final(data), *final(valid)).wf(),
        final(valid)@.len() == old(valid)@.len() + 1,
        forall|i: int|
            0 <= i < old(valid)@.len() ==> #[trigger] text_col(*final(offsets), *final(data), *final(valid)).val(i)
                == text_col(*old(offsets), *old(data), *old(valid)).val(i),
        text_col(*final(offsets), *final(data), *final(valid)).val(old(valid)@.len() as int) == v@,
{
    let ghost n = valid@.len();
    let ghost od = data@;
    let ghost oo = offsets@;
    let ghost old_col = text_col(*offsets, *data, *valid);
    match v {
        Value::Text(t) => {
            data.extend_from_slice(t.as_slice());
            assert(data@ =~= od + t@);
            valid.push(true);
        },
        _ => {
            valid.push(false);
        },
    }
    offsets.push(data.len());
    proof {
        let r = text_col(*offsets, *data, *valid);
        assert forall|i: int, j: int|
            0 <= i <= j < offsets@.len() implies #[trigger] offsets@[i] <= #[trigger] offsets@[j] by {
            if j == n + 1 {
                if i < n + 1 {
                    assert(oo[i] <= oo[n as int]);
                }
            } else {
                assert(oo[i] <= oo[j]);
            }
        }
        assert forall|i: int| 0 <= i < n implies #[trigger] r.val(i) == old_col.val(i) by {
            assert(oo[i] <= oo[i + 1]);
            assert(oo[i + 1] <= oo[n as int]);
            assert(data@.subrange(oo[i] as int, oo[i + 1] as int) =~= od.subrange(
                oo[i] as int,
                oo[i + 1] as int,
            ));
        }
        match v {
            Value::Text(t) => {
                assert(data@.subrange(od.len() as int, data@.len() as int) =~= t@);
            },
            _ => {},
        }
    }
}

/// Append rows `[s, e)` of the text column `src` to the arrays of a text
/// column.
#[inline(always)]
fn text_push_run(
    offsets: &mut Vec<usize>,
    data: &mut Vec<u8>,
    valid: &mut Vec<bool>,
    src: &Column,
    s: usize,
    e: usize,
)
    requires
        text_col(*old(offsets), *old(data), *old(valid)).wf(),
        src.wf(),
        src.ty() == ColType::Text,
        s <= e <= src.spec_len(),
    ensures
        text_col(*final(offsets), *final(data), *final(valid)).wf(),
        final(valid)@.len() == old(valid)@.len() + (e - s),
        forall|i: int|
            0 <= i < old(valid)@.len() ==> #[trigger] text_col(*final(offsets), *final(data), *final(valid)).val(i)
                == text_col(*old(offsets), *old(data), *old(valid)).val(i),
        forall|k: int|
            0 <= k < e - s ==> #[trigger] text_col(*final(offsets), *final(data), *final(valid)).val(
                old(valid)@.len() + k,
            ) == src.val(s + k),
{
    let ghost old_col = text_col(*offsets, *data, *valid);
    match src {
        Column::Text { offsets: so, data: sd, valid: sb } => {
            let ghost n = valid@.len();
            let ghost od = data@;
            let ghost oo = offsets@;
            let ghost ob = valid@;
            let base = data.len();
            let ds = so[s];
            let de = so[e];
            assert(so@[s as int] <= so@[e as int]);
            assert(so@[e as int] <= so@[sb@.len() as int]);
            data.extend_from_slice(&sd.as_slice()[ds..de]);
            assert(data@ =~= od + sd@.subrange(ds as int, de as int));
            valid.extend_from_slice(&sb.as_slice()[s..e]);
            assert(valid@ =~= ob + sb@.subrange(s as int, e as int));
            // Exec copy of the length: bounds `base + (de - ds)` by usize::MAX.
            let _total = data.len();
            let mut r = s;
            while r < e
                invariant
                    s <= r <= e,
                    _total as int == base + (de - ds),
                    e < so@.len(),
                    src.wf(),
                    *src == (Column::Text { offsets: *so, data: *sd, valid: *sb }),
                    ds == so@[s as int],
                    de == so@[e as int],
                    ds <= de,
                    data@.len() == base + (de - ds),
                    offsets@.len() == n + 1 + (r - s),
                    forall|i: int| 0 <= i <= n ==> #[trigger] offsets@[i] == oo[i],
                    forall|k: int|
                        0 <= k <= r - s ==> #[trigger] offsets@[n + k] == base + (so@[s + k] - ds),
                    oo.len() == n + 1,
                    oo[n as int] == base,
                decreases e - r,
            {
                assert(so@[s as int] <= so@[r + 1]);
                assert(so@[r + 1] <= so@[e as int]);
                offsets.push(base + (so[r + 1] - ds));
                r += 1;
            }
            proof {
                let res = text_col(*offsets, *data, *valid);
                let m = e - s;
                assert forall|i: int, j: int|
                    0 <= i <= j < offsets@.len() implies #[trigger] offsets@[i]
                    <= #[trigger] offsets@[j] by {
                    if j <= n {
                        assert(oo[i] <= oo[j]);
                    } else if i <= n {
                        assert(oo[i] <= oo[n as int]);
                        assert(offsets@[n + (j - n)] == base + (so@[s + (j - n)] - ds));
                        assert(so@[s as int] <= so@[s + (j - n)]);
                    } else {
                        assert(offsets@[n + (i - n)] == base + (so@[s + (i - n)] - ds));
                        assert(offsets@[n + (j - n)] == base + (so@[s + (j - n)] - ds));
                        assert(so@[s + (i - n)] <= so@[s + (j - n)]);
                    }
                }
                assert(offsets@[n + m] == base + (so@[s + m] - ds));
                assert forall|i: int| 0 <= i < n implies #[trigger] res.val(i) == old_col.val(i) by {
                    assert(oo[i] <= oo[i + 1]);
                    assert(oo[i + 1] <= oo[n as int]);
                    assert(data@.subrange(oo[i] as int, oo[i + 1] as int) =~= od.subrange(
                        oo[i] as int,
                        oo[i + 1] as int,
                    ));
                }
                assert forall|k: int| 0 <= k < m implies #[trigger] res.val(n + k) == src.val(
                    s + k,
                ) by {
                    assert(offsets@[n + k] == base + (so@[s + k] - ds));
                    assert(offsets@[n + (k + 1)] == base + (so@[s + (k + 1)] - ds));
                    assert(so@[s as int] <= so@[s + k]);
                    assert(so@[s + k] <= so@[s + k + 1]);
                    assert(so@[s + k + 1] <= so@[e as int]);
                    assert(valid@[n + k] == sb@[s + k]);
                    let a = so@[s + k] as int;
                    let b = so@[s + k + 1] as int;
                    assert(data@.subrange(base + (a - ds), base + (b - ds)) =~= sd@.subrange(a, b));
                }
            }
        },
        Column::Int { .. } => {
            proof {
                assert(false);
            }
        },
    }
}

/// Column `c`, of integers, of the leaf that the plan `ps` builds, with
/// room for `n` rows.
fn build_int(Ghost(sch): Ghost<Seq<ColType>>, ps: &[Piece], c: usize, n: usize) -> (col: Column)
    requires
        c < sch.len(),
        sch[c as int] == ColType::Int,
        forall|i: int| 0 <= i < ps@.len() ==> piece_ok(#[trigger] ps@[i], sch),
    ensures
        col.wf(),
        col.ty() == ColType::Int,
        col.spec_len() == plan_ents(ps@).len(),
        forall|i: int|
            0 <= i < col.spec_len() ==> #[trigger] col.val(i) == plan_ents(ps@)[i].1[c as int],
{
    let ghost f = piece_fn();
    let mut vals: Vec<i64> = Vec::with_capacity(n);
    let mut valid: Vec<bool> = Vec::with_capacity(n);
    let mut j: usize = 0;
    while j < ps.len()
        invariant
            0 <= j <= ps@.len(),
            c < sch.len(),
            sch[c as int] == ColType::Int,
            f == piece_fn(),
            forall|i: int| 0 <= i < ps@.len() ==> piece_ok(#[trigger] ps@[i], sch),
            int_col(vals, valid).wf(),
            valid@.len() == cat(ps@.subrange(0, j as int), f).len(),
            forall|i: int|
                0 <= i < valid@.len() ==> #[trigger] int_col(vals, valid).val(i) == cat(
                    ps@.subrange(0, j as int),
                    f,
                )[i].1[c as int],
        decreases ps@.len() - j,
    {
        let ghost before = cat(ps@.subrange(0, j as int), f);
        proof {
            lemma_cat_prefix_step(ps@, j as int, f);
        }
        match &ps[j] {
            Piece::Run(l, s, e) => {
                proof {
                    use_type_invariant(*l);
                    assert(l.cols@[c as int].ty() == l.schema()[c as int]);
                }
                int_push_run(&mut vals, &mut valid, &l.cols[c], *s, *e);
                proof {
                    let after = cat(ps@.subrange(0, j + 1), f);
                    assert forall|i: int| 0 <= i < valid@.len() implies #[trigger] int_col(
                        vals,
                        valid,
                    ).val(i) == after[i].1[c as int] by {
                        if i >= before.len() {
                            let k = i - before.len();
                            assert(int_col(vals, valid).val(before.len() + k) == l.cols@[c as int].val(
                                *s + k,
                            ));
                        }
                    }
                }
            },
            Piece::Put(_, r) => {
                proof {
                    assert(row_fits(r.deep_view(), sch));
                    assert(r.deep_view()[c as int] == r@[c as int]@);
                    assert(val_fits(r.deep_view()[c as int], sch[c as int]));
                }
                int_push(&mut vals, &mut valid, &r[c]);
            },
        }
        j += 1;
    }
    assert(ps@.subrange(0, ps@.len() as int) =~= ps@);
    Column::Int { vals, valid }
}

/// Column `c`, of text, of the leaf that the plan `ps` builds, with room
/// for `n` rows.
fn build_text(Ghost(sch): Ghost<Seq<ColType>>, ps: &[Piece], c: usize, n: usize) -> (col: Column)
    requires
        c < sch.len(),
        sch[c as int] == ColType::Text,
        forall|i: int| 0 <= i < ps@.len() ==> piece_ok(#[trigger] ps@[i], sch),
    ensures
        col.wf(),
        col.ty() == ColType::Text,
        col.spec_len() == plan_ents(ps@).len(),
        forall|i: int|
            0 <= i < col.spec_len() ==> #[trigger] col.val(i) == plan_ents(ps@)[i].1[c as int],
{
    let ghost f = piece_fn();
    let mut offsets: Vec<usize> = Vec::with_capacity(if n < usize::MAX {
        n + 1
    } else {
        n
    });
    offsets.push(0);
    let mut data: Vec<u8> = Vec::new();
    let mut valid: Vec<bool> = Vec::with_capacity(n);
    let mut j: usize = 0;
    while j < ps.len()
        invariant
            0 <= j <= ps@.len(),
            c < sch.len(),
            sch[c as int] == ColType::Text,
            f == piece_fn(),
            forall|i: int| 0 <= i < ps@.len() ==> piece_ok(#[trigger] ps@[i], sch),
            text_col(offsets, data, valid).wf(),
            valid@.len() == cat(ps@.subrange(0, j as int), f).len(),
            forall|i: int|
                0 <= i < valid@.len() ==> #[trigger] text_col(offsets, data, valid).val(i) == cat(
                    ps@.subrange(0, j as int),
                    f,
                )[i].1[c as int],
        decreases ps@.len() - j,
    {
        let ghost before = cat(ps@.subrange(0, j as int), f);
        proof {
            lemma_cat_prefix_step(ps@, j as int, f);
        }
        match &ps[j] {
            Piece::Run(l, s, e) => {
                proof {
                    use_type_invariant(*l);
                    assert(l.cols@[c as int].ty() == l.schema()[c as int]);
                }
                text_push_run(&mut offsets, &mut data, &mut valid, &l.cols[c], *s, *e);
                proof {
                    let after = cat(ps@.subrange(0, j + 1), f);
                    assert forall|i: int| 0 <= i < valid@.len() implies #[trigger] text_col(
                        offsets,
                        data,
                        valid,
                    ).val(i) == after[i].1[c as int] by {
                        if i >= before.len() {
                            let k = i - before.len();
                            assert(text_col(offsets, data, valid).val(before.len() + k)
                                == l.cols@[c as int].val(*s + k));
                        }
                    }
                }
            },
            Piece::Put(_, r) => {
                proof {
                    assert(row_fits(r.deep_view(), sch));
                    assert(r.deep_view()[c as int] == r@[c as int]@);
                    assert(val_fits(r.deep_view()[c as int], sch[c as int]));
                }
                text_push(&mut offsets, &mut data, &mut valid, &r[c]);
            },
        }
        j += 1;
    }
    assert(ps@.subrange(0, ps@.len() as int) =~= ps@);
    Column::Text { offsets, data, valid }
}

// ---------------------------------------------------------------------------
// Binary search on strictly sorted key slices
// ---------------------------------------------------------------------------
/// First index in `[lo, hi)` whose key is `>= k` (or `hi`).
pub fn lower_bound(v: &[i64], lo: usize, hi: usize, k: i64) -> (r: usize)
    requires
        lo <= hi <= v@.len(),
        forall|i: int, j: int| lo <= i < j < hi ==> #[trigger] v@[i] < #[trigger] v@[j],
    ensures
        lo <= r <= hi,
        forall|i: int| lo <= i < r ==> #[trigger] v@[i] < k,
        forall|i: int| r <= i < hi ==> #[trigger] v@[i] >= k,
{
    let mut a = lo;
    let mut b = hi;
    while a < b
        invariant
            lo <= a <= b <= hi <= v@.len(),
            forall|i: int, j: int| lo <= i < j < hi ==> #[trigger] v@[i] < #[trigger] v@[j],
            forall|i: int| lo <= i < a ==> #[trigger] v@[i] < k,
            forall|i: int| b <= i < hi ==> #[trigger] v@[i] >= k,
        decreases b - a,
    {
        let m = a + (b - a) / 2;
        if v[m] < k {
            assert forall|i: int| lo <= i < m + 1 implies #[trigger] v@[i] < k by {
                if i < m {
                    assert(v@[i] < v@[m as int]);
                }
            }
            a = m + 1;
        } else {
            assert forall|i: int| m <= i < hi implies #[trigger] v@[i] >= k by {
                if i > m {
                    assert(v@[m as int] < v@[i]);
                }
            }
            b = m;
        }
    }
    a
}

/// First index in `[lo, hi)` whose key is `> k` (or `hi`).
pub fn upper_bound(v: &[i64], lo: usize, hi: usize, k: i64) -> (r: usize)
    requires
        lo <= hi <= v@.len(),
        forall|i: int, j: int| lo <= i < j < hi ==> #[trigger] v@[i] < #[trigger] v@[j],
    ensures
        lo <= r <= hi,
        forall|i: int| lo <= i < r ==> #[trigger] v@[i] <= k,
        forall|i: int| r <= i < hi ==> #[trigger] v@[i] > k,
{
    let mut a = lo;
    let mut b = hi;
    while a < b
        invariant
            lo <= a <= b <= hi <= v@.len(),
            forall|i: int, j: int| lo <= i < j < hi ==> #[trigger] v@[i] < #[trigger] v@[j],
            forall|i: int| lo <= i < a ==> #[trigger] v@[i] <= k,
            forall|i: int| b <= i < hi ==> #[trigger] v@[i] > k,
        decreases b - a,
    {
        let m = a + (b - a) / 2;
        if v[m] <= k {
            assert forall|i: int| lo <= i < m + 1 implies #[trigger] v@[i] <= k by {
                if i < m {
                    assert(v@[i] < v@[m as int]);
                }
            }
            a = m + 1;
        } else {
            assert forall|i: int| m <= i < hi implies #[trigger] v@[i] > k by {
                if i > m {
                    assert(v@[m as int] < v@[i]);
                }
            }
            b = m;
        }
    }
    a
}

/// A contiguous run `[start, end)` of rows of a shared leaf.
pub struct LeafSlice {
    pub leaf: Arc<Leaf>,
    pub start: usize,
    pub end: usize,
}

impl LeafSlice {
    pub open spec fn wf(&self) -> bool {
        self.start <= self.end <= self.leaf.entries().len()
    }

    pub open spec fn entries(&self) -> Seq<Entry> {
        self.leaf.entries().subrange(self.start as int, self.end as int)
    }
}

/// Concatenation of the rows of a sequence of slices.
pub open spec fn slices_entries(s: Seq<LeafSlice>) -> Seq<Entry>
    decreases s.len(),
{
    if s.len() == 0 {
        Seq::empty()
    } else {
        slices_entries(s.drop_last()) + s.last().entries()
    }
}

} // verus!

impl Clone for LeafSlice {
    fn clone(&self) -> Self {
        LeafSlice { leaf: self.leaf.clone(), start: self.start, end: self.end }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn rows(n: i64) -> (Vec<i64>, Vec<Vec<Value>>) {
        let keys: Vec<i64> = (0..n).map(|k| k * 10 - 5).collect();
        let rows = keys
            .iter()
            .map(|k| {
                vec![
                    if k % 3 == 0 { Value::Null } else { Value::Int(*k) },
                    if k % 4 == 0 { Value::Null } else { Value::Text(format!("t{}", k).into_bytes()) },
                ]
            })
            .collect();
        (keys, rows)
    }

    #[test]
    fn from_rows_round_trip() {
        let schema = vec![ColType::Int, ColType::Text];
        let (keys, rs) = rows(300);
        let l = Leaf::from_rows(&schema, &keys, &rs);
        assert_eq!(l.len(), 300);
        assert_eq!(l.ncols(), 2);
        assert_eq!(l.keys(), keys.as_slice());
        for i in 0..300 {
            assert_eq!(l.key(i), keys[i]);
            assert_eq!(l.row(i).unwrap(), rs[i]);
            for c in 0..2 {
                assert_eq!(l.column(c).get(i), rs[i][c]);
            }
        }
        let e = Leaf::from_rows(&schema, &[], &[]);
        assert_eq!(e.len(), 0);
    }

    #[test]
    fn from_pieces_merges_runs_and_puts() {
        let schema = vec![ColType::Int, ColType::Text];
        let (keys, rs) = rows(100);
        let l = Leaf::from_rows(&schema, &keys, &rs);
        let put_row = vec![Value::Int(1), Value::Text(b"new".to_vec())];
        // rows [0, 40), a new key between rows 40 and 41, rows [41, 100)
        let ps = vec![Piece::Run(&l, 0, 40), Piece::Put(keys[40] + 1, &put_row), Piece::Run(&l, 41, 100)];
        let m = Leaf::from_pieces(&schema, &ps);
        assert_eq!(m.len(), 100);
        for i in 0..40 {
            assert_eq!(m.key(i), keys[i]);
            assert_eq!(m.row(i).unwrap(), rs[i]);
        }
        assert_eq!(m.key(40), keys[40] + 1);
        assert_eq!(m.row(40).unwrap(), put_row);
        for i in 41..100 {
            assert_eq!(m.key(i), keys[i]);
            assert_eq!(m.row(i).unwrap(), rs[i]);
        }
    }

    #[test]
    fn binary_searches() {
        let v: Vec<i64> = vec![-7, -3, 0, 4, 9, 20];
        for k in -10..25 {
            let lb = lower_bound(&v, 0, v.len(), k);
            let ub = upper_bound(&v, 0, v.len(), k);
            assert_eq!(lb, v.iter().filter(|x| **x < k).count());
            assert_eq!(ub, v.iter().filter(|x| **x <= k).count());
        }
        assert_eq!(lower_bound(&v, 2, 4, 100), 4);
        assert_eq!(upper_bound(&v, 2, 4, -100), 2);
    }
}
