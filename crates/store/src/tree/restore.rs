//! Rebuild routing nodes from an ordered stream of columnar pages.
//! Input bytes and even the key definition may be malformed. No assumed
//! ordering between pages, schema agreement or primary-key correspondence.
use super::*;

verus! {

fn check_schema(leaf: &Leaf, schema: &[ColType]) -> (ok: bool)
    ensures ok == (leaf.schema() == schema@),
{
    if leaf.ncols() != schema.len() { return false; }
    let mut i = 0;
    while i < schema.len()
        invariant
            leaf.schema().len() == schema.len(),
            i <= schema.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] leaf.schema()[j] == schema@[j],
        decreases schema.len() - i,
    {
        match (leaf.column(i), schema[i]) {
            (Column::Int { .. }, ColType::Int) | (Column::Text { .. }, ColType::Text) => {},
            _ => { assert(leaf.schema()[i as int] != schema@[i as int]); return false; },
        }
        i += 1;
    }
    assert(leaf.schema() =~= schema@);
    true
}

/// Materialize only the columns in the key. A wide non-key text value
/// need never be copied when validating a restored page.
fn check_keys(leaf: &Leaf, d: &KeyDef) -> (ok: bool)
    ensures ok ==> pk_consistent(leaf.entries(), d@),
{
    let mut row: Vec<Value> = Vec::new();
    let mut buf = Vec::new();
    let width = leaf.ncols();
    while row.len() < width
        invariant row.len() <= width,
        decreases width - row.len(),
    {
        row.push(Value::Null);
    }
    let n = leaf.len();
    let mut i = 0;
    while i < n
        invariant
            i <= n == leaf.entries().len(),
            row.len() == width == leaf.schema().len(),
            forall|j: int| 0 <= j < i ==> row_key(d@, (#[trigger] leaf.entries()[j]).1)
                == Some(leaf.entries()[j].0),
        decreases n - i,
    {
        let ghost actual = leaf.entries()[i as int].1;
        let mut k = 0;
        while k < d.idx.len()
            invariant
                i < leaf.entries().len(),
                row.len() == width == leaf.schema().len(),
                k <= d.idx.len(),
                actual == leaf.entries()[i as int].1,
                forall|j: int| 0 <= j < k ==> #[trigger] d@.idx[j] < width
                    && row@[d@.idx[j] as int]@ == actual[d@.idx[j] as int],
            decreases d.idx.len() - k,
        {
            let c = d.idx[k];
            if c >= width { return false; }
            let v = leaf.column(c).get(i);
            assert(v@ == actual[c as int]);
            assert(d@.idx[k as int] == c);
            row.set(c, v);
            k += 1;
        }
        let key = leaf.key(i);
        if !d.row_has_key(row.as_slice(), &key, &mut buf) { return false; }
        proof {
            leaf.lemma_wf();
            assert(row_fits(actual, leaf.schema()));
            let rv = row@.map_values(|v: Value| v@);
            assert forall|j: int| 0 <= j < d@.idx.len() implies
                #[trigger] project(rv, d@.idx)[j] == project(actual, d@.idx)[j] by {
                assert(rv[d@.idx[j] as int] == row@[d@.idx[j] as int]@);
            }
            assert(project(rv, d@.idx) =~= project(actual, d@.idx));
            assert(row_key(d@, actual) == Some(key@));
        }
        i += 1;
    }
    true
}

/// A failed append consumes the builder. Only handles and routing
/// metadata survive each step, even with a zero-frame page store.
pub struct TreeLoader<P: Pages> {
    pages: Arc<P>,
    schema: Arc<Vec<ColType>>,
    key: Option<Arc<KeyDef>>,
    level: Vec<Node<P::Page>>,
}

impl<P: Pages> TreeLoader<P> {
    pub closed spec fn entries(&self) -> Seq<Entry> { nodes_cat(self.level@) }
    pub closed spec fn schema(&self) -> Seq<ColType> { self.schema@ }
    pub closed spec fn key_view(&self) -> Option<KeyDefV> {
        match self.key { Some(d) => Some(d@), None => None }
    }

    #[verifier::type_invariant]
    spec fn wf(&self) -> bool {
        &&& kids_ok(self.level@, self.schema(), 0)
        &&& (self.key_view() matches Some(d) ==> pk_consistent(self.entries(), d))
    }

    pub fn new(pages: Arc<P>, schema: Vec<ColType>, key: Option<KeyDef>) -> (s: Self)
        ensures
            s.entries().len() == 0,
            s.schema() == schema@,
            s.key_view() == match key { Some(d) => Some(d@), None => None },
    {
        let key = match key { Some(d) => Some(Arc::new(d)), None => None };
        proof { lemma_cat_empty(node_fn::<P::Page>()); }
        Self { pages, schema: Arc::new(schema), key, level: Vec::new() }
    }

    pub fn push(self, leaf: Arc<Leaf>) -> (r: Result<Self, StorageError>)
        ensures
            r matches Ok(s) ==> {
                &&& s.entries() == self.entries() + leaf.entries()
                &&& s.schema() == self.schema() && self.schema() == leaf.schema()
                &&& s.key_view() == self.key_view()
            },
    {
        proof { use_type_invariant(&self); leaf.lemma_wf(); }
        let ghost old_level = self.level@;
        let ghost prior = self.entries();
        let ghost rows = leaf.entries();
        let ghost sch = self.schema();
        let n = leaf.len();
        if n > LEAF_MAX || !check_schema(&leaf, self.schema.as_slice()) {
            return Err(StorageError::Corrupt);
        }
        let (first, last) = match leaf.ends() {
            Some(pair) => pair,
            None => return Err(StorageError::Corrupt),
        };
        let mut level = self.level;
        let count = level.len();
        if count > 0 {
            assert(old_level.last() == old_level[count - 1]);
            assert(node_good(old_level[count - 1], sch, 0));
            let prev = last_key(&level[count - 1], Ghost(sch), Ghost(0));
            if !key_less(prev.key(), &first) { return Err(StorageError::Corrupt); }
        }
        if let Some(d) = &self.key {
            if !check_keys(&leaf, d) { return Err(StorageError::Corrupt); }
            proof {
                assert forall|i: int| 0 <= i < (prior + rows).len() implies
                    row_key(d@, (#[trigger] (prior + rows)[i]).1) == Some((prior + rows)[i].0) by {
                    if i < prior.len() { assert((prior + rows)[i] == prior[i]); }
                    else { assert((prior + rows)[i] == rows[i - prior.len()]); }
                }
            }
        }
        let bytes = leaf.payload(0, n);
        let page = self.pages.store(leaf)?;
        let node = Node::Leaf(LeafRef::new(page, first, last, n, bytes, Ghost(rows), Ghost(sch)));
        proof {
            lemma_kids_one(node, sch, 0);
            lemma_kids_append(old_level, seq![node], sch, 0);
            assert(old_level.push(node) =~= old_level + seq![node]);
        }
        level.push(node);
        Ok(Self { pages: self.pages, schema: self.schema, key: self.key, level })
    }

    pub(crate) fn finish(self) -> (r: (Tree<P>, Option<Arc<KeyDef>>))
        ensures
            r.0.entries() == self.entries(),
            r.0.schema() == self.schema(),
            self.key_view() == match r.1 { Some(d) => Some(d@), None => None },
            self.key_view() matches Some(d) ==> pk_consistent(self.entries(), d),
    {
        proof { use_type_invariant(&self); }
        (make_root(self.schema, self.pages, self.level, Ghost(0)), self.key)
    }
}

}
