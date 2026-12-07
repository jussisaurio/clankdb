# Barrier sync as a lemma

Prove over `DiskM` the argument in DESIGN.md that a power loss under
`SyncMode::Barrier` leaves a disk that a crash under `Full` could leave.

Area: durability
Done when: the lemma is proven, and the `SyncMode::Barrier` hypothesis
of Theorem 1 names it.
