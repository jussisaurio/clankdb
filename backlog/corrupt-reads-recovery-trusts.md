# Corrupt reads that recovery still trusts

Recovery now refuses a bad block in the synced part of the log when a
later block's mark shows it was synced (`tail_witness`,
`lemma_tail_crash`), and a manifest rollback no longer leaves a database
that cannot be opened. The driver confirms an otherwise accepted Stop with a second read.
The simulator now injects transient corruption without excluding final
records. Two cases remain. A consistently bad block in the last write
of the last log generation with records has no later block to witness
it, so recovery takes it for a torn tail and its acknowledged commits
are lost without an error (an environment assumption in the trust
ledger). And a bad read that turns both manifest slots into valid
superblocks at once is not covered.

For the first: a seal block written at shutdown, or a mark written after
each sync, so that every synced block has a later witness. For the
second: a checksum over both slots, or a third copy.

Area: durability
Done when: a durable witness detects persistent final-write damage or
the format explicitly bounds when damage can look like a tear; the environment assumption in the trust ledger names only
what no format can detect.
