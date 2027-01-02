# Review 48A: _queuemodule.c, suggestions.c, pathconfig.c, six mended rows: 49 rows, 49 FAITHFUL, 0 HOLLOW
(verdicts.tsv has 9 more lines: counted pytime wrappers whose law changed, all still FAITHFUL.)

## The six withdrawn rows
- _PyLong_AsTime_t: mended. Run: os.utime(f, ns=(1.5, 2)) is TypeError "'float' object cannot be interpreted as an integer".
- py_get_system_clock, py_get_monotonic_clock, _PyTime_localtime, _PyTime_gmtime: mended. fromErrno takes the class, the laws say "OSError",
  the shim tells tp_name instead of abort(), and ValueError is refuted for each (for clock_getres() of the monotonic clock too).
- _abc__abc_register_impl: mended. Agrees with set_flags_recursive() (typeobject.c). Run: register(int) leaves no flag; a plain class and its subclass get it.
- Wrappers whose law changed: PyTime_Time, _TimeRaw, _TimeWithInfo, _Monotonic, _MonotonicRaw, _MonotonicWithInfo, _PerfCounter, ..Raw, ..WithInfo.
  The laws of _PyDeadline_Init() and _PyDeadline_Get() did not change.

## Questions of the task
- Order law: about the real functions. `order` runs the mirrored put, put_nowait, get_nowait and tp_clear on the ring; `view` reads the array.
  `Threads` runs put_ and pass_, the same pass_ that loop_ of get() uses; only the line of waiters is a model of parking_lot.c, which the notes say.
- "The harness resized the ring to exactly its item count, which no caller does": right. RingBuf_Get() asks for cap/2 with num < cap/4,
  RingBuf_Put() for 2*cap with num == cap (8 for cap 0). Only a direct call leaves put_idx == cap; frame and law name it.
- Growth has no overflow check in C; PyMem_Calloc() refuses above 2**63 - 1 bytes, so 2*cap fits. The frame says so.
- No str among the candidates: the function does not check; _suggestions.c does, other callers pass str. Named in the frame.

## Exclusions of _queuemodule.c: all four right
- simplequeue_traverse, queue_traverse, queue_clear, queue_free only visit or drop references (the policy for the collector).

## Words to mend (not HOLLOW)
- pytime-object (_PyTime_ObjectToTime_t, a counted row, text not new): "else the same OverflowError; then *sec is as it was" is true for a float only.
  For an int such as 2**64 *sec is -1, as for the other two functions; the law has it. Say "for a float *sec is then as it was, for an int -1".
- simplequeue-get: SimpleQueue(1), get(1, 2, 3) and the like are TypeErrors of Argument Clinic, and __class_getitem__ is Py_GenericAlias in the
  method table; the frame leaves the wrappers out, and no row stands for them.
- csuggest-closest: "a third of the bytes of both and 3 more" can be read two ways; "(bytes of both + 3) // 3" is clear.
- pathconfig-path0: -m without a current directory is in the difftest only; the check program runs -c there, although its comment says -m.

## CPython
- No new bug found. Py_SetPath(Py_GetPath()) would read a string that was freed first; the frame names it as the duty of the caller. Main not looked at.

## Not checked
- No build, audit or difftest. Of the proofs only the laws, models and wrong functions were read; Diff.lean files were not.
- Not run: no memory, failing clocks, fatal errors, PyConfig_SetString() failures, an extension that calls the stable ABI before the start.
- Other entries of _abc.c and pytime.c were read only where the mend changed them.
