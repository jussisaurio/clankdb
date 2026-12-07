# Keys of any type, and secondary indexes

A key is one `i64` in every verified layer: `Entry = (i64, Seq<Val>)`
(`crates/spec/src/entries.rs`), `KeyRange { lo: i64, hi: i64 }`,
`Storage::get` takes an `i64`, and read sets are ranges of the primary
key. So there are no secondary indexes and no composite or text keys.
The TPC-C bench packs composite keys into one integer and leaves out the
customer lookup by last name. A predicate on a non-key column records
the table's whole key range as read, so it conflicts with every
concurrent writer of the table.

Make a key a byte string, with an order-preserving encoding of tuples,
proven to keep the order of the tuples. An index is another keyed tree,
written in the same epoch as its table, and proven to hold exactly the
rows of the table. A read set is a set of ranges over any index.

Builds: DESIGN.md, The storage and query cores, S1 (keys) and S6 (secondary indexes).
Area: storage
Done when: CREATE INDEX on any list of columns works; composite and text
primary keys work; the TPC-C bench uses composite keys and the customer
lookup by last name; a test shows that two writers of different rows
found through a secondary index do not conflict; the order of the
encoding and the content of an index are proven.
