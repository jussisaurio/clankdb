# Proof headroom

In the gate image, `filter_morsels` uses 85% of Z3's default resource
limit, `lemma_apply_split` 57%, `merge_plan` 43% and `build_leaves` 35%
(`target/verify/rlimit.txt`). A new definition in a module moved one
count there 2.2x, so an unrelated change to these modules can push them
over the limit. Split them into lemmas, as `lemma_tinv` was split (21.2M
to at most 6.5M).

Area: checks
Done when: no function uses more than a third of the limit.
