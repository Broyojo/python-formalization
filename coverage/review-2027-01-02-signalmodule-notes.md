# Review 50A: signalmodule.c (Sgh, Sgt), _Py_Sigset_Converter, clock_settime (Tmc): 40 rows, 40 FAITHFUL, 0 HOLLOW

## The six rows that were HOLLOW are mended
- pause, raise_signal, pthread_kill, pthread_sigmask: the frame of Sgt.lean says what "the signals are checked" means in the main thread and in
  any other. Run on 3.15.2 from a worker with a handler that raises: each call gives its result, the exception comes out in MainThread.
- clock_settime, clock_settime_ns: "a wrong number of arguments names clock_settime()". (1,) and (1, 2, 3) do for both;
  ("x", 5), (None, 1), (2**31, 5) name no function.

## Exclusion
- _signal_module_traverse: right by the policy for tp_traverse. "gives 0" holds unless the visitor stops it (Py_VISIT); one word.

## Sentences that could be closer (notes, not counted)
- signal-wait-info, statement: "EINTR leads to PyErr_CheckSignals() as before, and then to the next wait". Not when the time is over by then. Only the
  notes of the entry say so, in plain words ("does not give None: ... need not have stored anything"). Move it into the statement: a slow
  handler is enough. Input: SIGALRM handler with time.sleep(.2), setitimer(ITIMER_REAL, .05), sigtimedwait([12], .1) gives a
  struct_siginfo(si_signo=2, ..., si_pid=1414788800, ...) of no signal.
- The stand-ins of sigwaitinfo() and sigtimedwait() in corelibs_sgh_shim.c store a siginfo also when they answer -1, so the
  difftest never shows a struct that was not written. The text of the test should name this.
- signal-check-pending, _PySignal_AfterFork(): "so that a signal that came before the fork is handled by the parent only" does not hold for
  a fork inside a handler: is_tripped is 0 there while later marks are still set. Run: 1 and 12 pending, the handler of 1 calls
  os.fork(): the handler of 12 runs in the child too. "unless is_tripped is 0" covers it, the consequence should say so.
- signal-arrival: _PyEval_AddPendingCall() can refuse when its queue is full, and trip_signal() does not look; no sentence says so.
- The base OSError of ItimerError, RuntimeWarning with level 1, _Py_PENDING_MAINTHREADONLY and the one byte of the write are in the
  comments of Call and checked by the shim, not arguments in the law.
- The default True of warn_on_full_buffer is in the clinic wrapper, which the frame leaves out with all parsing.

## Possible CPython bugs (nothing was written on GitHub)
- signal_sigtimedwait_impl(), signalmodule.c:1248-1255: when the deadline has passed after EINTR it makes the result of a siginfo_t that
  was never written, so memory of the stack comes out, instead of None. Seen on 3.15.2; main has the same lines today. No bugs/*.yaml has it.
- _clear_pending_signals() does not clear when the fork happens inside a handler (see above). Minor.

## Not checked
- Lean proofs and builds were not run; the difftests were read, not run. Failures of allocations, the remote debugger, the GC bit,
  _PySignal_Fini(), and the lines for Windows, NetBSD and VxWorks were read only.
- Least sure: signal_sigtimedwait_impl (the exception stands in the notes, not in the statement), _PySignal_AfterFork.
- Easy bodies: 10 (get_handler, set_handler, _PyErr_CheckSignals, PyErr_SetInterrupt, PyOS_InterruptOccurred, _PySignal_AfterFork,
  _PyOS_IsMainThread, _signal_module_free, PyInit__signal, _Py_RestoreSignals).
