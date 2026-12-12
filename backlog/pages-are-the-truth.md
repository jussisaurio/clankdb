# Pages are the source of truth

SQL scans and secondary index builds now use `Keyed::scan_window`.
Checkpoint input uses `Keyed::fold_pages` and resolves one handle at a time. The eager `Storage::scan` still loads an entire
range when used directly. Inner nodes and extent metadata remain
resident. Checkpoint reads and writes stream records. WAL replay
streams provisional operation batches within a record. Recovery still
rebuilds every tree. Wide operations, malformed fields and checkpoint
groups can still require large buffers.
Once checkpoints write
pages (`backlog/pages-checkpoint.md`), the pages on disk hold the data,
but open still loads every page it reaches.

Make the pages the truth: the buffer pool holds a bounded number of
pages, a node not in the pool is read from its page when a descent or a
scan reaches it, and an unchanged page leaves the pool without a write.
Scans are cursors over pages: a cursor holds one leaf, so a scan of any
size holds a bounded number of pages. The meaning of a tree is a
function of the pages it reaches (`interp(pages, root)`), with no ghost
copy of the rows beside them.

The leaf keys are already in the layout of a page: `BKeys` is one byte
buffer and an array of ends, with no pointer into another allocation,
and its view is the `Seq<Seq<u8>>` that the theorems use. A key leaves a
leaf as a `KeyRef` (a word, or a slice of the buffer). These decisions
are left for this item, so that they are made once:

* The width of an end. `BKeys` keeps `usize` offsets; a page fixes u16
  or u32 and proves that every end fits.
* The format on disk. `Leaf::encode` still writes each byte key as its
  length (u64) and its bytes, and `Leaf::decode` builds the buffer from
  them. A page that is the leaf writes the buffer and the ends as they
  are.
* The first and last key of a leaf. `LeafRef` keeps them in `Ends`: two
  words, or an `Arc` of two owned keys (three allocations for each
  flushed leaf of byte keys). A page header can hold them as two slices
  of the page, or the tree can read them from the page.
* The keys of an inner node. `make_inner` builds its `mins` as one
  `BKeys` from the first key of each child; a page of an inner node uses
  the same layout.

Before fixing the durable routing format, replace full resident endpoint
and minimum keys with bounded separators and a fallible overflow lookup.
Prefix truncation alone fails on keys sharing a long prefix. The current
splitter keeps the row-count layout for a candidate containing a giant
key. This avoids creating 64 singleton pages for 64 common-prefix keys
of 160 KiB each, but later inserts into separate pages can still grow
the routing data. Test 32, 64 and 65 such keys with zero cache frames,
pinned roots, mixed deletes and point edits. Measure resident and copied
routing bytes separately from leaf I/O. See
`giant_common_prefix_does_not_multiply_routing_keys` and
`deletes_cannot_expose_an_entire_level_of_giant_keys`.

Builds: DESIGN.md, The storage and query cores, S2 (pages) and S4 (the cursor).
Area: storage
After: pages-checkpoint
Done when: reopen time does not grow with the data (a test); a scan of a
table four times the buffer pool holds a bounded number of leaves (a
test counts them); the crash tests pass with a buffer pool smaller than
the data.
