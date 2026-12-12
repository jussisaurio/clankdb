# Top-k for ORDER BY with LIMIT

Keep the best `LIMIT + OFFSET` rows in a bounded heap instead of sorting
all rows. Grouped rank selection skips sorting and projecting discarded
groups in some queries. It still builds all groups. Ordinary sorts still
materialize all rows and can exceed a small statement budget.

Area: query
After: plan-in-glue
Done when: ORDER BY with LIMIT keeps at most `LIMIT + OFFSET` rows (a
test with a small statement budget), and the kernel is proven to return
the first rows of the sorted input.
