# Top-k for ORDER BY with LIMIT

Keep the best `LIMIT + OFFSET` rows in a bounded heap instead of sorting
all rows. Today such a query sorts every row and can exceed a small
statement budget.

Area: query
After: logical-plan
Done when: ORDER BY with LIMIT keeps at most `LIMIT + OFFSET` rows (a
test with a small statement budget), and the kernel is proven to return
the first rows of the sorted input.
