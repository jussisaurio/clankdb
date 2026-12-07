# Floating point and AVG

REAL, DOUBLE and AVG are not supported. SUM over `i64` is exact and
checked, so the order of the morsels does not change its result;
parallel aggregation and `lemma_fold_merge` depend on that. A float sum
does not have this property. Decide the semantics before the analytics
work needs them: a fixed reduction order, or exact accumulation in a
wide accumulator. Then add the types.

Builds: DESIGN.md, The storage and query cores, Q4 (floating point).
Area: query
After: column-batches
Done when: REAL columns and AVG work; a float aggregate gives the same
result for any split into morsels, proven; ClickBench's AVG queries run.
