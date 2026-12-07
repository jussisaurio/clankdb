# Lower the glue ratchet

Drive the counts in `checks/ratchet.txt` (`unwrap`, indexing, unchecked
arithmetic, `as` casts) toward zero, mostly by moving logic into
verified kernels.

Area: checks
Done when: every count in `checks/ratchet.txt` is at most half of what
it is on 2026-12-07.
