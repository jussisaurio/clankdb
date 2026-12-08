# Byte keys in a leaf as one buffer

A leaf holds byte keys as a `Vec<Key>` (`Keys::B`): one heap allocation
a key. A write copies its whole leaf, into the transaction's tree and
again at commit (`backlog/writes-cost-the-change.md`), so it allocates
every byte key of the leaf again, and the drop of the old leaf frees
each one. The perf gate's `tpcc` shows the cost. With TPC-C's composite
primary keys, its 100 transactions take 448.5M instructions and 907,643
allocations. With the same transactions on keys packed in one integer
(word keys, the workload before composite keys), they took 68.9M and
113,334. Of the instructions, 74% are in malloc and free, and 768K of
the frees are in `Arc<Leaf>::drop_slow`. The index `customer_last` and
the lookups by last name add only 2.1M instructions and 3,903
allocations.

Keep the byte keys of a leaf as a text column keeps its values: one byte
buffer and the end of each key. The search in a leaf compares slices,
and a run of a leaf copies as one slice of the buffer. A key leaves the
leaf as a borrowed slice; only a key that is kept (in a read set, or as
the result of an index lookup) is copied.

The cost of byte keys on tables keyed by one INTEGER (load, reopen,
range, ycsb_a and ycsb_b) is `backlog/word-keys-cost.md`.

Built: a leaf keeps its byte keys in one buffer and an array of ends
(`BKeys`), a key leaves it as a `KeyRef`, and `bytes_less` compares
eight bytes at a time. `tpcc` now counts 99,055,306 instructions and
163,941 allocations. Of the 30.1M instructions over word keys, 14.1M
are malloc and free, 3.2M memcpy, 2.8M `push_be` and 2.4M
`BKeys::lower`. Of the 50,607 allocations over word keys, about 10K
are in the store: the first and last key of each flushed leaf and the
`Arc` that holds them (5,943, a decision of
`backlog/pages-are-the-truth.md`), `plan_bkeys` (3,966), the inner
nodes' `mins` (1,318) and `row_has_key` (1,618). About 40K are outside
it, one or more a statement: `build_int` (7,202), the binder (about
12K), the key ranges of `keyrange` (about 7.6K), `TableDef::key_def`
(2,536), `coalesce` (1,502), `validate` (2,536), `Indexed::apply`
(about 1.9K) and `note_key` (1,218). The store alone cannot reach the
line below.

Area: storage
Done when: the perf gate's `tpcc` counts at most 1.25 times the
instructions with word keys (68,906,034, so at most 86,132,542) and at
most 10% more allocations (113,334, so at most 124,667).
