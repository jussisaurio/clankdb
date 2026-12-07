# Model-check the thread driver

The simulator steps the lanes in one thread, so the threaded driver's
condition variables (lost or missed wakeups) are tested only by the
threaded tests. Run the commit driver under a model checker for Rust
concurrency (shuttle or loom).

Area: durability
Done when: the commit driver runs under shuttle or loom in `cargo xtask
test`, and a lost wakeup put into it on purpose fails that run.
