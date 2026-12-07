# Design the storage and query cores

An outside review (REVIEW2, 2026-12-07) found six choices that fix the
types the store, spec and exec proofs are written against. No tuning
fixes them, and each proof added to these shapes is one more proof to
redo:

- Storage works only while the database fits in memory, and the
  durability proofs are proofs of a replay design (`backlog/pages-are-the-truth.md`).
- A write of one row copies its whole leaf, twice
  (`backlog/writes-cost-the-change.md`).
- A key is one `i64` in every verified layer: no secondary index, no
  composite or text key (`backlog/keys-and-indexes.md`).
- The query spec fixes the physical plan: nested-loop order and the
  first error in (l, r) order (`backlog/logical-plan.md`).
- No plan exists for a query-results theorem to describe (`backlog/logical-plan.md`).
- Every intermediate result after the leaf scan is rows of boxed values
  (`backlog/column-batches.md`).

These are two designs, one for storage (the first three) and one for
queries (the last three), and each must be made as one piece. Write
both down first, as DESIGN.md sections and spec types, then build them
in parallel tracks against that. Until then, no new proofs on the old
shapes.

Storage: a copy-on-write tree in pages with a superblock root swap, as
LMDB does; byte-string keys with an order-preserving encoding of tuples;
a delta of changed rows for each leaf, with the epoch of each change,
merged in the background (DuckDB's update segments, SAP HANA's main and
delta); a transaction's writes in an overlay; scans as cursors; a
secondary index as another keyed tree, written in the same epoch; read
sets as ranges over any index; Theorem 1 over page images plus a log
suffix. Read first: LMDB, LeanStore and Umbra (variable-size pages,
pointer swizzling), VeriBetrKV (a verified key-value store with a page
cache), DuckDB's row groups.

Queries: bag semantics (only ORDER BY orders a result); an error that is
some error of a row that has one; a logical plan of relational
operators, each with a spec meaning; rewrites, each proven to keep the
meaning; an executor proven to refine it; column batches as the one
format between operators, with a spec function from a batch to its rows;
the semantics of floating point (`backlog/real-and-avg.md`).

Area: spec
Done when: DESIGN.md has a storage section (page format, key encoding,
write path, cursor, index, Theorem 1 restated) and a query section
(semantics, plan operators, rewrite obligations, batch format, float
semantics); the spec types of keys, the plan and its meaning verify in a
verified crate; and each storage and query item names the parts of the
design it builds.
