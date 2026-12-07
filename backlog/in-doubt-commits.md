# In-doubt commits

An epoch whose log write is durable but whose acknowledgment fails (a
lane dies after the publish) returns an error, although the commit
survives a restart. A caller that retries it commits twice. Return a
distinct error for this case, so the caller knows the outcome is
unknown.

Area: durability
Done when: the simulator counts the case and checks that each such epoch
is either applied once after recovery or reported as in doubt, never as
failed.
