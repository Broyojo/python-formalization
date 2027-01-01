# Review LA: 59 rows (staggered 1, trsock 18, subprocess 21, selector_events 19), branch mend28land
FAITHFUL 58, HOLLOW 1. Read only: no lake, lean or difftest was run.
Each law is an "iff" with the log, state and result of the mirror, so mirror and body were compared line by line.

## HOLLOW
- BaseSelectorEventLoop._write_to_self (aioselect-selfpipe): the law is right (bytesV [0]), the English is not.
  The Lean string has `b'\\\\0'`, so the statement reads `_csock.send(b'\\0')`: two bytes, a backslash and a 0.
  3.15.2 sends b'\x00', one byte. Mend: `b'\\0'` in SelectEntries.lean:36. No model or proof changes.

## To correct (no verdict depends on them)
1. aiosubp-create, source: streams.py:19 is an import; _DEFAULT_LIMIT is at :23. subprocess.py:13 is STDOUT, which the entry does not use.
2. slRemove: for a mask that is no number the model's text has "for &:", 3.15.2 says "for &=:" (key.events = None, run).
   A real selector never gives such a key. Mend: the operator "&=" in the text, or NOT THE SHAPE.

## Limits, judged allowed
- A tuple and a list are one value (whFrame): that staggered_race() and communicate() give tuples is in the English only.
- IntEnum members count as numbers: `int(self._sock.family)` would pass for family and type. Named.
- Exceptions of one class and text are not told apart in the list `exceptions`. Named.
- running_tasks changed during a loop with its number unchanged; coro_fns changed while the race runs; a group out of the wait. Named.
- What gather(), wait_for() and the transport do is outside: the laws fix the calls, not how a real race or process goes on.

## CPython
- SubprocessStreamProtocol.pipe_connection_lost: a cancelled stdin.wait_closed() cancels _stdin_closed, and then set_result() raises
  InvalidStateError in a callback. Seen on 3.15.2 with `sleep 0.3` and wait_for(..., .05). Known: gh-162217, closed as completed;
  main of today tests done() first. The law admits it. No yaml in bugs/ names it. No new report.
- Changed on main, so these rows will need new models at a later version: staggered_race (task group, timeouts), pipe_connection_lost,
  Process.__init__, _feed_stdin, _read_stream, communicate. The entries rightly describe 3.15.2.
- Nothing new found in the bodies.

## Run on 3.15.2 (t.py, u.py; local socketpairs and sleep, cat, true only)
- staggered_race: no functions, None, all failing, a winner, CancelledError as a failure, members that are no functions, delay, a generator
  that raises, cancellation from outside with a message.
- TransportSocket: repr of AF_UNIX, AF_INET, abstract and closed sockets; settimeout and setblocking with seven values; getsockbyname.
- Loop: add_reader, remove_reader, remove_writer with -1, 3.5, None, 'a', 10**9, a closed socket, a TransportSocket; both events on one fd;
  a transport in use; a closed loop; _write_to_self after close().
- Process: communicate(b''), communicate twice, 1 MB to `true` (broken pipe ignored), repr, kill after the end.

## Least sure
- staggered_race: SystemExit inside a race and a winner followed by a second winner were read, not run.
- BaseEventLoop.__init__ and close (beMake, beClose) were taken from their own entries.

## Not checked
- The build, the axioms, the agreement of the difftests. The _wrong theorems of these files were only skimmed.
- The shared base (Cp/Base, Ut, Wh, Sy/Cond) only where used. Debug log lines and eager tasks were not run.
