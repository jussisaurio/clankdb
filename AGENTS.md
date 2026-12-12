# ClankDB architecture reviews

After each substantial architecture change, have an independent **Astra**
subagent review the implemented change before building further on it.
Use a fresh context and a read-only brief. Give the reviewer the base
revision, scope and intended workloads. Let it form its own judgment
from the diff, production call paths, proof contracts and measurements.
Run the review alongside validation. Select `gpt-6.3-astra` explicitly
with a fresh context. A reviewer name alone cannot establish the model.
Record the model, scope, base revision and outcome in an `Astra-Review`
commit trailer so the review history is searchable with
`git log --grep='^Astra-Review:'`. Include the reviewed tip for a
retrospective review.

Trigger a review when a change establishes or alters a durable format,
page or snapshot lifetime, recovery protocol, transaction model, query
semantics, optimizer or execution interface, resource accounting, or
another decision that would be expensive to reverse. Routine local
fixes can be covered by the next relevant review.

Ask what would fail at scale or force a redesign. For each serious
concern request code references, a concrete counterexample or workload,
a cheap test that could disprove it, and the decision that would lock
it in. Check proof assumptions against actual I/O, indexing, bounded
memory and concurrency where relevant. Distinguish production paths
from experiments.

Reproduce high-impact claims where possible. Resolve blockers before
depending on the design. Record material findings, evidence and remaining
risks in the relevant tests, design notes or backlog entry. If Astra is
unavailable, explicitly flag the outstanding review and continue
independent work.

## Parallel work

The lead owns dispatch, integration and the decision to ship. For ongoing
development, use available subagents for independent, high-value work.
Keep a next assignment ready for each active line of investigation.
Check for completed work when results arrive and before starting or
waiting on long builds, proof runs and pushes. Reassign free slots
promptly when useful work is available. Reserve capacity for independent
Astra review as changes become ready.

Give each assignment a concrete result and a stopping point, such as a
reproducer, a measured comparison, a verified patch or a review decision.
Keep experiments separate from the checkout being validated. Avoid
duplicate builds, overlapping edits and competing wall-clock benchmarks.
Drop work that measurements show has little value.

### Performance work and delivery

During active development dedicate one agent to CPU and memory work.
The agent works from a recorded revision in isolated scratch space,
measures a baseline, changes one thing, checks identical results and
remeasures with the same inputs and build settings. Prefer the pinned
Callgrind workloads and allocation counters. Distinguish cumulative
allocation bytes from peak live memory. For scaling problems vary the
input size or skew. Check a neighboring workload for regressions.

Report each result to the lead with the revision, reproduction command,
workload, before/after counts, correctness oracle, proof and test status,
tradeoffs, and a patch path or reason to drop it. Continue to the next
independent target. The lead reviews, reproduces against the integration
candidate, requests Astra review where needed, and owns commits and
pushes. Keep meaningful wins measurable in the performance gate. Never
relax an existing limit to make an experiment pass.

Batch ready, independently reviewed commits for one full push gate.
Keep the candidate unchanged during validation. Use
`cargo xtask focus clank-exec group` (substitute crate and modules)
for local proof feedback. On a report failure use
`cargo xtask verify-replay target/verify/last-failure/stdout.json`
to diagnose the saved output. Neither command replaces full verification.
