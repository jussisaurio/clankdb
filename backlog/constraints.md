# UNIQUE, CHECK, DEFAULT, foreign keys and upsert

`dml::create_table` accepts NOT NULL and a PRIMARY KEY (of a column or
of several), and rejects every other column or table constraint. `dml::insert` rejects
`OR`, `ON CONFLICT` and `RETURNING`. So a schema with UNIQUE, CHECK,
DEFAULT or REFERENCES does not load, and an upsert must be a SELECT and
then an INSERT or an UPDATE in a transaction.

A UNIQUE constraint is a unique secondary index that the table owns:
CREATE UNIQUE INDEX already checks it (DESIGN.md S6). A foreign key
needs an index on the referencing columns for its check on DELETE.

Area: storage
Done when: UNIQUE, CHECK, DEFAULT, REFERENCES (checked on INSERT,
UPDATE and DELETE) and INSERT with ON CONFLICT DO NOTHING and DO UPDATE
work; a statement that breaks a constraint fails and changes nothing;
the differential test generates them.
