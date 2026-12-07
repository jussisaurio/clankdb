# Pool budget in bytes

The buffer pool counts leaves (`Options::pool_pages`), not bytes, and
its frames and decoded leaves come from the global allocator. Size the
pool in bytes and charge its frames to the database budget.

Area: memory
After: pages-are-the-truth
Done when: `Options` sizes the pool in bytes, the pool's frames count
against the database budget, and a test with leaves of very different
sizes stays within it.
