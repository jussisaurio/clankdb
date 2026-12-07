# ALTER TABLE and CREATE TABLE AS

`sql::exec_stmt` runs queries, INSERT, UPDATE, DELETE, CREATE TABLE,
CREATE INDEX and DROP TABLE, and nothing else, so a schema cannot change after its table
has rows. `dml::create_table` rejects CREATE TABLE AS SELECT.

ADD COLUMN must not rewrite the rows: an old row reads the new column as
its default. That needs a row format with a schema version, so it comes
after the page format.

Area: storage
After: pages-are-the-truth
Done when: ALTER TABLE ADD COLUMN, DROP COLUMN, RENAME COLUMN and RENAME
TO work, also in a transaction and through a crash (the crash test
generates them); ADD COLUMN does not rewrite the rows (a test); CREATE
TABLE AS SELECT works.
