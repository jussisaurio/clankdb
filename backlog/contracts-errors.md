# Contracts that say which errors occur

Most exec contracts hold only on success (`r matches Ok(..) ==> ..`), so
a backend that fails every call meets them. Give `Storage`, `Pages` and
the durability machines error contracts: an error names its source (the
allocator, a page read, an I/O call), and a call whose sources all
succeed succeeds. `checks/partial.txt` lists these functions with the
errors each can return; each one fixed is a line removed. The lint finds
these contracts by their text, so a failure clause that says only that
the state is unchanged (`r is None ==> out unchanged`, about eight
today, such as `pool.rs` and `committer.rs`) passes it, yet a body that
always fails meets it. Check by mutation instead: replace each body that
returns a `Result` or `Option` with one that always fails, and list each
function whose contract still verifies.

Area: checks
After: pages-are-the-truth
Done when: every exec method of `Storage` and `Pages` ensures which
errors it can return, `Tree` proves it, and their lines are gone from
`checks/partial.txt`.
