# Review CN: asyncio timeouts (11), taskgroups (10), runners (10), streams feed_data, transports _set_write_buffer_limits: 33 FAITHFUL, 0 HOLLOW

Every law is an iff between the logged steps and the mirror, so a function that asks, sets, raises or answers otherwise fails.
What could still pass is only what the model cannot tell apart; those cases are the limits below.

## The repairs in streams.py and transports.py
- feed_data: buffer objects, containers, iterators, __index__ members and the errors agree with Objects/bytearrayobject.c:2258-2343 and with 3.15.2.
- _set_write_buffer_limits(low=X alone): (1,), (), [1], b'x', bytearray(), {}, 'a', 0, -1, nan, 1.5, True, None run on 3.15.2; all as the law says.
- read() and readexactly() (count already) still hold: min(len, n) is `n < len`; an object is asked for __index__() behind the comparison.

## The changed test stand-ins
- isinstance() is truthful for real exceptions: allowed. A lie would ask a ValueError for .exceptions. Objects still get random answers. Named only in part
  ("an exception that is given by class and text ... is outside where they are read").
- uncancel: the repair is one of the harness (a bare None was no maker of a value); the attribute None is still made and the law has it. Allowed.
- no tuple as future: allowed, loop.create_future() never gives one. The frame says that a future is an object, not that a tuple was taken out of the test.

## Missing limits (notes, no verdict hangs on them)
- An operator or bool() asked of an object inside an except clause (uncancel() == 0, _interrupt_count > 0, bool(_aborting)) has no sys.exception()
  in the model; the frame says "a call that is made in an except clause has it" and exempts attribute reads only.
- Setting an attribute in a finally (TaskGroup.__aexit__, Runner.close) has no handled exception in the log either; say "read or changed", as aioStreamsFrame does.
- aiotg-with: a raised exception is known by class and text, so raising an equal copy passes; named in the notes, better in the statement.
- aiotm-with: whFrame says that __context__ is not modelled; the entry corrects this in its notes. Keep that sentence.
- _aexit() leaves the parent's cancel count raised when _base_error is raised (no uncancel()); the law has it, the English does not say it.

## Possible CPython behaviour worth a look (3.15.2; by reading, both are still so in main of 2026-12-30)
- A child that raises SystemExit or KeyboardInterrupt: the group cancels the parent, but _aexit() raises _base_error before uncancel(). A parent
  that catches it keeps cancelling() == 1 (run and seen). Related: gh-95571 (open). Not filed, one search only.
- _aexit() left by GeneratorExit while a child lives (the coroutine is closed): _errors is None, and a later error of the child ends as
  AttributeError "'NoneType' object has no attribute 'append'" in the loop's handler instead of its own message (run and seen). Low.
- main differs from 3.15.2: Timeout refuses nan, takes BaseExceptionGroup, drops _task; TaskGroup tells suppressed errors to the handler;
  Runner has eager_tasks and clears _context in close(). The rows are right for 3.15.2.

## Not checked
- lake build, axioms, Audit.lean and the difftests (by order); that the wrong-function theorems compile was taken from the build.
- Shared helpers (RepW, FmtA, PlusV, LeIs, Source, Truth) only read in part, taken as reviewed before.
- Embedded interpreters without signals (the ValueError of signal.signal()) and threads: by reading only.
- set_write_buffer_limits and the other rows of streams.py and transports.py that the repair did not touch.
