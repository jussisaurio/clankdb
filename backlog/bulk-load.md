# Load a CSV file

There is no COPY and no appender: data comes in by INSERT statements
only. The bench loads ClickBench with its own CSV reader and INSERTs of
100 rows (`clickbench::load`). DuckDB loads a CSV file with `read_csv`
and COPY, and the SQLite shell has `.import`.

Area: query
Done when: COPY t FROM 'file.csv' (with header and delimiter options)
loads a file in one transaction at least as fast as the bench's
INSERTs; a malformed row fails the statement with its line number and
changes nothing; the ClickBench load uses it.
