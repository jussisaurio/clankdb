# Machine size bounds

The engine machine buffers at most a configured number of bytes (the
writer applies backpressure to commits), and recovery replays a log of
any size in bounded memory (a chunked `recover`).

Area: durability
Done when: both bounds are proven, and a test recovers a log larger than
the bound.
