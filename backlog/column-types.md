# DECIMAL, DATE, TIMESTAMP and BLOB

A value is NULL, an integer, text or a boolean (`Val` in
`crates/spec/src/value.rs`), and `bind::col_type` accepts only INTEGER
and TEXT columns. So the ClickBench table keeps its times as text, and
the TPC-H bench keeps money as integer cents and dates as day numbers.
A user of SQLite or DuckDB expects exact decimals, dates and timestamps
with their arithmetic and comparison, and binary values.

Add the types to `Val`, with their order and their comparison with the
other types (see `backlog/one-value-order.md`), to the key encoding
(DESIGN.md, The storage and query cores, S1) and to the storage format.

Area: query
After: keys-and-indexes, plan-in-glue
Done when: DECIMAL(p, s), DATE, TIMESTAMP and BLOB columns work in
CREATE TABLE, INSERT, WHERE, ORDER BY and GROUP BY; DECIMAL arithmetic
is exact and its overflow is an error; the differential test generates
the types; the TPC-H bench uses DECIMAL and DATE.
