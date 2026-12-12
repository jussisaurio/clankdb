# Morsel parallelism

Any LIMIT makes the scan sequential: run ordered morsels in parallel and
stop early. Price serial and parallel alternatives using the scan work,
the expected number and width of keys in each partial table, and
the serial merge work. Compare clustered and shuffled keys on
multiple machines. Count keys in partials even if the prefix
already contains them. The
morsel tables of an aggregation merge one after another on one thread,
which bounds GROUP BY over many groups: merge them in parallel, one hash
partition of the keys per thread (`lemma_group_merge` per partition).

Area: query
After: column-batches
Done when: a scan with LIMIT runs on all threads and stops early (a
test), and GROUP BY over many groups merges its morsel tables on all
threads, with `lemma_group_merge` per partition.
