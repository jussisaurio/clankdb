# Pages are the source of truth

Storage works only while the database fits in memory. `Storage::scan`
returns every leaf of the range, loaded (`crates/store/src/storage.rs`),
and every node of every table stays in memory. Once checkpoints write
pages (`backlog/pages-checkpoint.md`), the pages on disk hold the data,
but open still loads every page it reaches.

Make the pages the truth: the buffer pool holds a bounded number of
pages, a node not in the pool is read from its page when a descent or a
scan reaches it, and an unchanged page leaves the pool without a write.
Scans are cursors over pages: a cursor holds one leaf, so a scan of any
size holds a bounded number of pages. The meaning of a tree is a
function of the pages it reaches (`interp(pages, root)`), with no ghost
copy of the rows beside them.

Builds: DESIGN.md, The storage and query cores, S2 (pages) and S4 (the cursor).
Area: storage
After: pages-checkpoint, byte-key-leaves
Done when: reopen time does not grow with the data (a test); a scan of a
table four times the buffer pool holds a bounded number of leaves (a
test counts them); the crash tests pass with a buffer pool smaller than
the data.
