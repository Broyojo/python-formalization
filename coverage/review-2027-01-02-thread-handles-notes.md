# rev48C: thread handles, small functions and excepthook of Modules/_threadmodule.c (39 rows)

HOLLOW: none.

Notes (none decides a row)
- PyThreadHandleObject_new: the model has one handle for the object, so the store `self->handle = handle`
  is not in the law; only the English ("gets a new handle") and a check in the shim (the.handle == s) have it.
- repr and join: tp_name of PyUnicode_FromFormat() and the rounding mode of _PyTime_FromSecondsObject() are
  not in the Call/World arguments, only in the doc comments and the English; the shim checks both.
- thread-handle-join-ends and its bug record: "ends only with the thread" is too strong. A further signal ends
  the wait as well: the time left is then below 0, so join() returns, or the handler raises.
- thread-handle-join: "A time of 0 ends the function with 0, and the thread is not done" means that the state
  is not changed; the thread can have ended between the wait and the return.
- thread-handle-fields: "are read while the mutex is held" is about the getters. detach_thread(),
  ThreadHandle_decref() and _PyThread_AfterFork() read the fields without it, as the model has it.
- thread-excepthook: an AttributeError that a `name` property raises counts as a missing name
  (PyObject_GetOptionalAttr); the English could say so.
- The refuted entry thread-handle-join-ends names ThreadHandle_join but is not in the ids column of that row.

The two points of the task
- Double clock read: the law `left` takes the second answer as it is when the first is above 0. WaitsEnd is
  refuted with 20 ns left over as 5 and then -5, which is what the record says (Py_MAX, line 574).
- sys.stderr None: seen on 3.15.2: the head went to thread._stderr, "KeyError: 1" to sys.__stderr__.
  Law and note are in step: the law hands the file to _PyErr_Display(), which does not pass it on.

Run on 3.15.2: join() with 1e300, 10**30, True, 0, 1e-10, "1", 1j, two arguments, -1e-9, -1e-10 (both wait
without a limit), -5 (ends at the first signal); is_done of a new handle; subclassing refused; excepthook with a
subclass of SystemExit; interrupt_main and stack_size with wrong types, two arguments, 2**63, 2**62, 53249.

Possible CPython bugs: none new.

Not checked: Lean build, difftests and check files were read, not run; the proof scripts were not read line by
line; the reproducer of the bug record was not run; main and the issue number were not looked up; Windows, macOS,
debug and free-threaded builds (outside of the frame).
