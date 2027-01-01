# Review SB: 28 rows (proactor_events.py 26, sslproto.py 1, tools.py 1), branch mend31land
FAITHFUL 28, HOLLOW 0. Read only: no lake, lean or difftest was run.
Each law is an "iff" with log, state and result of the mirror, so mirror and body were compared line by line, and the English with both.

## The two mended rows
- SSLProtocol.__init__: "the four flags" are now named, and they are the right ones. The new sentences were run: '5' is the TypeError given, nan is kept,
  the three class attributes are not set by the constructor. Nothing false came in.
- build_async_tree: None, 0, False, 1.5, b'x', () and an IntEnum as emojis were run; the law and the text give the same lines.

## The author's lead: cancellation at _make_empty_waiter()
True, and the entry says it. Run on 3.15.2 with a write under way: after the cancellation is_reading() is False, _empty_waiter is a cancelled
future, and write() raises 'unable to write; sendfile is in progress'. Further, when the write under way ends, _loop_writing() calls set_result()
on the cancelled waiter, and the loop reports an exception of the callback. This last is a matter of _loop_writing (another reviewer's row).
Known: gh-157025, closed as completed 2026-09-07; main of today has the await inside the try. No new report.

## Sentences that could be added (no verdict depends on them)
1. aioProFrame: _accept_futures is a plain dict in each real loop. The list of "objects of the outside" names _extra but not it, and the next clause
   calls a method of a plain dict "outside". The Lean law does cover it (values, pop, clear and []= are asked of the outside). Name it beside _extra.
2. _sendfile_native: an exception of the call _make_empty_waiter() itself ('Empty waiter is already set') also leaves reading paused; the text speaks
   of the await only. The law has both.
3. _start_serving: when the transport or protocol_factory() fails, the accepted connection conn is not closed. The law has no such call; not said.
4. _sock_sendfile_native: offset and count are Lean Ints, so False as an offset is logged as 0. bool is an int in Python; one word would do.
5. sock_recvfrom_into: len() of a memoryview counts items, not bytes (see below).

## Possible CPython bugs
- sock_recvfrom_into(sock, memoryview of 8 bytes cast to 'I') asks for 2 bytes: len(buf) is 2 items. Run on 3.15.2 with a stand-in for the proactor.
  Low value; not searched on the tracker, and not looked up on main.
- protocol_factory() that raises an OSError stops the whole server ('Accept failed on a socket', listening socket closed). Run on 3.15.2. The entry says
  it. Another exception leaves the socket open but accepts no more. Not searched.

## Run on 3.15.2 (t1.py, t2.py; a stand-in for the proactor on Linux)
Constructor, close (running, once, twice), sock_recvfrom_into, sock_sendto, sock_connect with 4 timeouts, _sock_sendfile_native with 15 cases
(2**33 bytes by a stand-in for fstat, failure, cancellation), _loop_self_reading with 6 cases and a stale future, _write_to_self with 4,
the function of _start_serving with 8, _sendfile_native cancelled.

## Least sure
- _start_serving: its function is known in the log by what it holds on to; that it is the function of the second law is said in the text only.
- _stop_accept_futures, _stop_serving: see sentence 1.

## Not checked
Build, axioms, agreement of the difftests; the proofs; the _wrong theorems (statements only); the real proactor of Windows; the laws of
BaseEventLoop.__init__/close were taken from their entries; the shared base only where used; the other entries of the three files;
the rest of build_async_tree (cycles, order of sets) was not reviewed anew beyond the changed lines and the runs.
