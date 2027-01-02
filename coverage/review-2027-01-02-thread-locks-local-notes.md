# Review 48B: thread.c, lock, RLock, _local (54 rows: 53 FAITHFUL, 1 HOLLOW)

## HOLLOW
- `_thread_RLock__acquire_restore_impl` (thread-rlock-condition). The statement: "state has to be a tuple of two ints ...; else
  there is the exception of PyArg_Parse() and the lock is not touched." Run on 3.15.2, without a warning:
  `RLock()._acquire_restore([2, get_ident()])` gives None, count 2, locked; `_acquire_restore(range(0, 2))` gives None, owner 1.
  Cause: converttuple(), Python/getargs.c:501-592, takes any sequence of the right length that is not str, bytes or bytearray
  when the format has only `n` and `K`. The Lean law is right (PyArg_Parse is opaque). The difftest list OBJECTS and the check
  have no list, which is why it was not seen.
  Mend: "a tuple, or another sequence that is not a str, bytes or bytearray, of two ints"; add a list and a range to
  OBJECTS/state() and to corelibs_tlk_check.py.

## Exclusion
- local_traverse `no-behaviour:` is right: visits for the collector only, lines 1567-1576 are right.

## Missing limits and words (notes, not HOLLOW)
- _acquire_restore: the ident is taken modulo 2**64 (-1 gives owner 2**64-1; 2**64+ident gives ident, with a DeprecationWarning
  "integer value out of range"). "As they are given" is not exact for these.
- thread-lock-object: "Just -1 second counts as no timeout" is meant after the rounding: -0.9999999999 also waits without limit.
- thread-local-*: the frame says that each field can be NULL. The key of a thread is not NULL again once it is made, and
  create_sentinel_wr() is called only with a key (Py_NewRef(NULL) would crash). The generator obeys this (functions other() and
  gen_case()), which is right, but only its docstring says so; the frame should. Same for the sentinel.
- thread-local-*: the weak reference target in the shim is now `sentinel`, as in the source (:1496). Right.
- thread-wait: the hypothesis Real (a try without waiting is never interrupted) is in the notes, true by Python/lock.c:54-64.
- Waiting threads: _PyMutex_LockTimed() is outside, its deadline and its signal handling are not in any law here. The frame says so.

## Possible CPython oddity, no report suggested
- lock.acquire(timeout=-0.9999999999) blocks for ever instead of a ValueError, by rounding to the sentinel -1 s. Not checked on main.

## Checked on python3 3.15.2
- Timeouts of lock.acquire (15 pairs), constructor arguments, _acquire_restore with 14 states, reprs, __dict__ set and delete,
  arguments of _local, sys.thread_info. t1.py in this directory.

## Not checked
- No Lean build, no difftest run; proofs read only in outline. Argument Clinic wrappers (the frame leaves them out).
- Free-threaded and non-Linux builds. Behaviour with real signals and dying threads: only the author's check files were read.
- Duplicate search on GitHub and today's main.
