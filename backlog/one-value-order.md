# One value order

Prove that `val_cmp` and `val_lt` define the same order (today they are
linked only for equality), and that it is `val_asc_lt`, the order of the
new core (DESIGN.md, The storage and query cores, S1 and Q2).

Area: spec
Done when: a lemma proves that `val_lt` holds exactly when `val_cmp`
returns less, and exactly when `val_asc_lt` holds.
