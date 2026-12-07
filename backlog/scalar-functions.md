# Scalar functions and CAST

An expression is a column, a literal, or a unary or binary operator
(`expr::eval_row`), and `Binder::bind` rejects a function call and CAST.
So `length`, `substr`, `instr`, `lower`, `upper`, `trim`, `abs`,
`round`, `coalesce`, `nullif` and CAST are not supported. ClickBench Q28
needs `length`, and Q29 needs `substr` and `instr`.

Add a function node to the expression of the plan (DESIGN.md, The
storage and query cores, Q1), with a spec for each function,
its NULL rule and its errors, and a CAST between each pair of types.

Area: query
After: logical-plan
Done when: the functions above and CAST work, each with a spec and a
proof that its kernel meets it; the differential test generates them.
