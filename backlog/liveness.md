# Liveness of the engine

Move the protocol bookkeeping of `commit.rs` (pending epoch states and
replies, the published head, which checkpoint run serves a request) into
`engine::Engine` as tickets. Prove that every open ticket has an owner
(a lane whose queue holds it, or the list of answers a failed engine
hands out), and that while a ticket is open, its owner's next call is
not `Idle` and a ranking measure decreases with each call. With fair
lanes, every caller is answered. The glue only delivers the answers the
engine returns. Also prove that a recovery run ends (a ranking measure
on the recovery machine). Then the two replay loops of the trust ledger
can follow: with ghost tables in the engine and the recovery machine,
check each call to `Tables::apply_parts` and `Tables::replay` against
the records the machine handles, so that Theorem 1 reaches the commit
lane's tables at the recovered epoch.

Area: durability
Done when: the two lemmas and the recovery measure are proven, each line
of `checks/waits.txt` names the ticket and lemma that answer it, and the
trust ledger's liveness entry lists only scheduling fairness, I/O calls
that return, and the wait loops in `commit.rs`.
