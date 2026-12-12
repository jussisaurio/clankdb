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
