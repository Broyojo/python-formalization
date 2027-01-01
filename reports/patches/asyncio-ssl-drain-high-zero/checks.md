# Checks for drain() over TLS with high=0

Date: 2027-01-01. Found while modelling `Lib/asyncio/sslproto.py` (bugs/textlibs-asyncio-ssl-high-zero-drain.yaml). `fix.diff` is against main cdf26c47fc.

## Tests (Linux x86_64)

- 3.15.2 with its own `asyncio`: the new test fails without the fix and passes with it. `test_asyncio.test_sslproto` passes with it, and so do
  `test_ssl`, `test_streams` and `test_buffered_proto` of `test_asyncio`. The program of the bug record hangs without the fix and not with it.
- Main build of 2026-10-29 with today's `sslproto.py` and `test_sslproto.py`: the same for the new test. Two other tests
  (`test_start_tls_streams_handshake_reset` and `_timeout`) fail there with and without the fix, since the rest of that `asyncio` is older.
  So **run the whole of `test_asyncio` in a fresh checkout before filing.**

## To know

- 3.10 is right; 3.12 to 3.15 and main are not. It came with the new `sslproto.py` of 3.11 (3.11 itself was not run).
- The change also shows for a buffer that is exactly as large as the high mark: the plain transports do not pause then either. The documentation
  of `set_write_buffer_limits()` says in one place "greater than or equal to the *high* value", which no plain transport does. Not part of this.
- With TLS 1.3 the session tickets that a server sends end the first wait, which hides the fault once.

## Duplicate search (python/cpython, `--include-prs`, open and closed, unquoted words)

set_write_buffer_limits ssl drain; set_write_buffer_limits high zero; asyncio tls drain hang; _control_app_writing; pause_writing empty buffer ssl;
sslproto flow control high water; asyncio start_tls drain never returns; drain hangs ssl StreamWriter; and the searches of the bug record.
**No duplicate found.** gh-102792 (closed) is another wait in `drain()`. Open PRs that name sslproto: 109571, 155028, not this.
