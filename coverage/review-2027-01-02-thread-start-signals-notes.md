# Review 49B: starts and names of threads, module _thread, _acquire_restore; timers, sets and sending of signals (34 rows: 30 FAITHFUL, 4 HOLLOW)

## HOLLOW: one cause, the English only; the Lean law (an opaque PyErr_CheckSignals()) is right
- signal_pause_impl, signal_raise_signal_impl, signal_pthread_kill_impl (signal-send), signal_pthread_sigmask_impl (signal-mask-sets).
  The statements say without a condition that "the handlers of the signals that came run, an exception of one comes out".
  PyErr_CheckSignals(), signalmodule.c:1789, runs them only when _Py_ThreadCanHandleSignals(): main thread of the main interpreter.
  Input: a handler of SIGUSR1 that raises KeyError, and in a worker thread `signal.raise_signal(SIGUSR1)`,
  `signal.pthread_kill(threading.main_thread().ident, SIGUSR1)`, `signal.pause()` with the signal sent to the worker, or
  `pthread_sigmask(SIG_UNBLOCK, [SIGUSR1])` with the signal pending in the worker: on 3.15.2 each one gives its normal result,
  and the handler runs in MainThread, where the KeyError comes out. A worker that signals the main thread is the usual use of pthread_kill().
  Mend: "PyErr_CheckSignals() is called: in the main thread of the main interpreter it runs the handlers ..., in any other thread it
  runs none, and they run later in the main thread". Add these four calls from a worker to corelibs_sgt_check.py (it has only the main thread).

## _acquire_restore
- Mended. 19 states run: list, range, deque, memoryview, idents -1, -2**63, -2**63-1 and 2**64 (the last two warn), bools; str, bytes,
  bytearray, set, dict, None, a short tuple, a float and 2**63 as count raise and leave the lock free. All as the English says.

## Exclusion
- thread_module_traverse `no-behaviour:` is right: six Py_VISIT() and 0, lines 2822-2832.

## Missing limits and words (notes, not HOLLOW)
- thread-module-itself: when exec fails before llist_init(), the list for the shutdown is not initialized, and the clear function does not
  "empty" it. The shim initializes it after such a failure, so the test does not show it. Only after a failed allocation. To be named.
- thread-start: "marked as done" in thread_run() is the event only; the state stays running until a join. force_done() sets both. One word.
- thread-start: the keyword names and the format of start_joinable_thread() are in a comment of World.parse, not in the law; the English
  names them and the check runs them. A repr() of the function that raises while the exception is reported is not named.
- signal-mask-sets: signal.sigwait(), pthread_sigmask(), sigpending() and valid_signals() of Lib/signal.py make Signals of the ints;
  the entry speaks of the C functions and could say so.
- signal-send: PyErr_CheckSignals() can also run the GC, a pending asynchronous exception of the thread comes out too.
- The converter of a sigset_t, _Py_Sigset_Converter() (posixmodule.c:1739), is `todo` and named as outside. sigtimedwait(), sigwaitinfo()
  and fill_siginfo() are not among these rows.

## Leads, not developed
- A private second start with daemon=False of a listed handle puts one node into a list twice; the frame names it. Not run.
- The clear function after an early failure of exec walks a list that was never initialized (see above). Not run.
- Today's main has the same order of llist_init() and the same add_to_shutdown_handles() (read with gh api).

## Not checked
- No Lean build and no difftest run; proofs not read, Wrong.lean only in part. Free-threaded builds and other systems.
- The state at finalization (the GIL wait without an end), failed allocations and thread starts that fail: read only, with the author's check.
- Duplicates on GitHub.
