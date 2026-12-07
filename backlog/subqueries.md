# Subqueries, WITH, set operations and views

`query::body` rejects WITH, UNION, INTERSECT and EXCEPT;
`join::parse_from` rejects a subquery in FROM, and `Binder::bind`
rejects one in WHERE or in the select list (IN, EXISTS and scalar
subqueries); `sql::exec_stmt` has no CREATE VIEW. 14 of the 22 TPC-H
queries have a subquery (Q2, Q4, Q7, Q8, Q9, Q11, Q13, Q15, Q16, Q17,
Q18, Q20, Q21, Q22), and so does ClickBench Q29. The bench runs three
TPC-H-style queries, none of them with a subquery.

A correlated subquery must become a join (decorrelation), or it runs
once for each outer row. The rewrite belongs in the logical plan, with a
proof that it keeps the meaning.

Area: query
After: logical-plan
Done when: subqueries in FROM, IN, EXISTS and scalar subqueries
(correlated or not), WITH (not recursive), UNION [ALL], INTERSECT,
EXCEPT and CREATE VIEW work; the differential test generates them; the
bench runs the TPC-H queries with a subquery.
