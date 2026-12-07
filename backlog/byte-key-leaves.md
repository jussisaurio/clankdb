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

Area: storage
Done when: the perf gate's `tpcc` counts at most 1.25 times the
instructions with word keys (68,906,034, so at most 86,132,542) and at
most 10% more allocations (113,334, so at most 124,667).
