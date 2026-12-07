# Glue invariants in the types

Replace the `expect`/`unreachable!` invariants left in the glue
(`"catalog and trees agree"` and `"table exists"` in `txn.rs`,
`"scan_source yields leaves"` in `sql/dml.rs`, `"two or more tables"` in
`sql/join.rs`) with constructions that cannot fail. Make
`LeafSlice::leaf` private, with accessors bounded by `start..end`: the
glue reads rows through the public `Arc<Leaf>` (`durability.rs`,
`sql/dml.rs`), and nothing stops a read outside the slice, which the
read set does not record.

Area: checks
Done when: none of the four `expect` invariants is left in the glue, and
the glue cannot read a row of a leaf outside the slice it was handed.
