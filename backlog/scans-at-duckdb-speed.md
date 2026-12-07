# Scans at DuckDB's speed

Scan + filter + aggregate is not reliably within 2× of DuckDB. Callgrind
on its workers: the hardware divide in `arith_ls` for `% 7` takes 31%
(divide by a constant with a multiply, with a proof that the quotient is
the same), memmove and memset 30% (kernels zero-fill and return 2.5 KB
lane arrays by value: write into arrays the scan reuses), and the fold
20% (fold one aggregate at a time when there is no GROUP BY key). Then
compress the PAX columns, as DuckDB does: bit-packing and
frame-of-reference for integers, dictionaries and FSST for text, ALP for
floats. The vector kernels read the compressed form, so scans move fewer
bytes.

Area: query
After: column-batches
Done when: scan + filter + aggregate is within 1.2 times of DuckDB on
the scoreboard, and the integer and text columns of the scan are
compressed.
