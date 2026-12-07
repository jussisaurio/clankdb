# A perf rise under the tolerance goes unrecorded

`cargo xtask perf` fails when an instruction count rises more than 1%
(`TOLERANCE_PERMILLE`) above its line in `checks/perf.txt`. In one image
the counts repeat exactly, so the 1% is not noise: it is slack for a
host CPU that differs from the one that recorded the counts. But it
applies on the recording host too, so a commit can add up to 1% to any
workload with no hand edit and no item. The AND/OR absorb commit
(b0440e2) raised tpch_q6 0.83% and ycsb_c 0.70%; after the byte-key
merge (f8788b2), group is at +0.80% and tpch_q6 at +0.90%. Commit
messages say so, but no line or item does, and the next commit that
touches those workloads fails the gate for a rise of 0.1%.

Record with the counts a fingerprint of the host that measured them
(what Valgrind passes through: the CPU model and the cache sizes
Callgrind reports). On a host with the same fingerprint the tolerance is
zero, so any rise is a hand edit of its line with a reason; only another
host (CI's runner) gets the 1%. `--bless` writes the fingerprint with
the counts.

Area: checks
Done when: on the host that recorded `checks/perf.txt`, a rise of one
instruction fails `cargo xtask perf`, and another host keeps the 1%; the
rises in group and tpch_q6 are won back or are hand edits with a reason.
