# Capabilities a database must have

The guardrails check the code against its own claims. Nothing checks the
claims against what a database needs, so a missing secondary index or a
table larger than memory went unnoticed until an outside review
(REVIEW2).

Add `checks/capabilities.txt`: one line for each basic capability of an
in-process SQL database, with the test that shows it, or `missing` and
the item in `backlog/` that adds it. The lint fails when a named test or
item does not exist, and when the count of `missing` lines goes up. The
scoreboard shows a workload that ClankDB cannot run as a row marked
unsupported, not as an absent row.

A first list: a table larger than memory; reopen without a full replay;
a write that costs the size of its change; secondary indexes; composite
and text keys; REAL and AVG; outer joins; subqueries; ORDER BY with
LIMIT under a small budget; a query whose state is larger than memory;
concurrent writers of different rows of one table, found through an
index, that do not conflict.

Area: checks
Done when: `checks/capabilities.txt` holds the list, the lint enforces
it, every `missing` line names an item, and the scoreboard marks
unsupported rows.
