# ClickBench SQL

The 15 ClickBench queries that ClankDB rejects need AVG (Q3, Q4, Q10,
Q28, Q31 to Q33), LIKE with a substring kernel (Q21 to Q24), `length`
(Q28, see `backlog/scalar-functions.md`), `strftime` (Q19, Q43), CASE
(Q40), GROUP BY on an output alias (Q19, Q29, Q40) and REGEXP_REPLACE
(Q29, which Turso also skips).

Area: query
After: real-and-avg, scalar-functions
Done when: all queries but Q29 run on the scoreboard, and their results
equal SQLite's.
