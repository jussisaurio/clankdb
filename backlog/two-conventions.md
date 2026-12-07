# Two conventions as checks

`checks/` rules that (a) the engine names `clank_store::Tree` only in
the alias `state::Backend` (the type system already keeps every table
operation on the `Storage` trait), and (b) verified crates grow vectors
on query paths only through `try_push`/`try_reserve`, so a new kernel
cannot bring back an aborting `push`. The group path still calls the
aborting `morsel_bounds` (`group.rs`); switch it to `morsel_bounds_in`
first.

Area: checks
Done when: both rules run in `cargo xtask lint`, and the group path
calls `morsel_bounds_in`.
