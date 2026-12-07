# Refuse a second open of the same files

Nothing stops two opens of one database directory, in one process or in
two. `StdVfs::new` only creates the directory. `PageCache::open`
truncates the page file under the first open, and both opens then
recover the same log and append to it. SQLite and DuckDB lock the
database file, and a second writer gets an error.

Take an exclusive lock on a file in the directory at open (the standard
library's `try_lock` on a file) and keep it until the database closes. Give `Vfs` a
lock operation, so that `SimVfs` and the simulator follow the same rule.

Area: durability
Done when: a second open of the same directory, from the same process
and from another process, fails with a clear error and changes no file
(tests); an open after the first database closes succeeds.
