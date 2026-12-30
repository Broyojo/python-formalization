# asyncio/events.py (105) and _force_start_method (1): 106 FAITHFUL, 0 HOLLOW

## HOLLOW
None.

## Checked
- The stub table (65 rows) against the source with ast: names, async or not, parameters by place and by name, how many have no
  default, *args, **kwargs, and that the body is only `raise NotImplementedError`: all equal. pyFns and the ids of the tsv agree too.
- Run on 3.15.2: Handle in debug mode (repr, _run, the dict, _args of None), TimerHandle (nan, mixed kinds, 10**5000, unhashable times,
  cancel twice), __aexit__ with no awaitable and with StopIteration, the texts of the policy, _force_start_method with 17 methods.
  All agree with the laws.
- _force_start_method: anyObj covers exactly the values for which repA would call or raise; the old fault is gone.

## Limits that the author narrowed: each is in writing and allowed
- loop_pid is no custom iterable: in aioEventsFrame ("no iterable of a class of its own"). Only _set_running_loop writes it, a tuple.
- _args is a list on one side only: in the frame, two lists or dicts by value are NOT THE SHAPE; as objects they are asked for ==.
  Loops always give a tuple. A list inside of the tuple on both sides falls under the same sentence.
- The await stand-in raises no StopIteration: in the frame. If __await__() raises one, Python gives RuntimeError('coroutine raised
  StopIteration'), which is what InCoro says as well, so the law does not depend on the limit.

## Missing or loose sentences (notes, no HOLLOW)
- Handle.__repr__: when self._repr_info() of a subclass gives a list with an object in it, Python has TypeError('sequence item 1: expected
  str instance, object found'); the law has NOT THE SHAPE (Texts, Cp/Base.lean:279). The entry says "one that is no text is a TypeError".
  Add "an object is NOT THE SHAPE". The difftest never makes it: `known(["a", X(w)][:1])` cuts the object off.
- _init_event_loop_policy: the import is logged as "unix_events" without its level, so `from unix_events import ...` would pass;
  the English has the dot and the difftest asserts level == 1. One word in the frame would do.
- aioev-stubs cites 259-687; the last body ends at 689.
- The values of the defaults of the stubs (AF_UNSPEC, PIPE, ...) are not in the law; the body does not look at them.
- Attribute reads in the except clause of _run have no handled exception in the log: named in the frame.
- self is an object of the outside, so a value that was stored need not be the one read next: named in the frame.
- The C versions of the four functions of _asyncio are not covered; the entry says so.

## CPython bugs
None found. An idea that failed: _ThreadSafeHandle.__init__ leaves its own frame in _source_traceback, unlike TimerHandle, but
call_soon_threadsafe() deletes two frames, so the repr() names the caller (run on 3.15.2; the same on main).
main (read today) has no policy any more: its set_event_loop(), new_event_loop() and on_fork() use a module-level _local, and
create_unix_server() has a new parameter mode. The laws describe 3.15.2.

## Not checked
No lake, lean or difftest run: proofs, `decide` and the 100% are taken from the build. Shared helpers (Cp, Ut, Wh, Mq, Pdb) read only where
these laws use them, IterB, UnpackN, Str and the float comparison not to the bottom. Not run: on_fork, threads, Windows. GitHub issues not searched.
