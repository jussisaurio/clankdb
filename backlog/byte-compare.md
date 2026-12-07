# Byte compare as fast as memcmp

With the verified `bytes_cmp_exec`, `sort_unstable_by` on 100k distinct
text keys takes 1.6 to 2.1 times as long as with `memcmp`. Inlined, the
last compare is a branch that mispredicts; the result of the opaque
`memcmp` call stays data. ORDER BY on 1M rows is within noise, because
memory traffic bounds that sort.

Area: query
Done when: a sort of 100k distinct text keys with the verified compare
takes at most 1.1 times as long as with `memcmp`.
