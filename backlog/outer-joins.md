# RIGHT and FULL OUTER JOIN

`join::parse_from` accepts inner, cross and LEFT joins only, and the
join kernel's spec knows only a left outer join (`left_outer`). A user
can swap the tables of a RIGHT join by hand, but a FULL join has no
workaround except a UNION, which is not supported either.

Area: query
After: logical-plan
Done when: RIGHT and FULL OUTER JOIN work; the differential test
generates them; the FULL join kernel is proven against its spec.
