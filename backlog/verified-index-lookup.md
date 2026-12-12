# A verified lookup through an index

The content of an index is proven: each index holds exactly the index
keys of its table's rows (`Indexed::ok`). The lookup that uses it is
glue (`pick_access` and `index_lookup` in `crates/clank/src/txn.rs`, a
line of the trust ledger). `pick_access` builds the looked-up prefix from
the conjuncts `column = literal` of the predicate. `index_lookup` scans
the range of the prefix in the index and takes the rest of each index
key as the key of a row. That the rest is the row's key follows from
`lemma_enc_key_order`, but no verified function states it. The rows
found are filtered by the whole predicate, so a wrong row is dropped,
but a row that the lookup misses is not found, and only the tests catch
it.

Move the lookup, with the choice of the values from the predicate,
into a verified crate, as `scan_where` does for a key range: a function
that takes a table, an index and the predicate, and ensures that its
rows include every row of the table that the predicate selects, in key
order. The proof uses `ix_ok`, the range of a prefix and
`lemma_enc_key_order`.

Area: storage
Done when: the lookup through an index is a verified function with
that `ensures`, the glue calls it, and the trust-ledger line on the
lookup through an index is gone.
