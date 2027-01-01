# Review MB: Python/sysmodule.c, sysaudit-*, systrace-*, sysframes-* (26 rows: 26 FAITHFUL, 0 HOLLOW)

## HOLLOW
None.

## Notes, no change of verdict
- sysframes-tables: "the same for the exception that each thread handles" can be read as "each thread that has a complete frame". That is false: _PyThread_CurrentExceptions() (Python/pystate.c:2850-2905) skips no thread for want of a frame. Run: with a thread started by _thread.start_new_thread(time.sleep, (1,)), _current_frames() has 1 item and _current_exceptions() has 2. Mend: say "each thread, also one without a frame".
- sysframes-tables: the audit events sys._current_frames and sys._current_exceptions, which can refuse, are in the callees; one sentence would help.
- sysframes-getframe: each thread state begins with a base_frame that is not complete (Python/pystate.c:1575-1598), so current_frame is not NULL in a thread that runs only C. The law takes the head as it is, which is right; the English "that of the function that calls it" does not fit there, and the limit "a thread without any frame" stands only under the difftest. Name it in the frame text.
- sysaudit-call: a str with a lone surrogate gives UnicodeEncodeError before the body; "a str without a null character" could say so too.
- sysaudit-add, sysaudit-add-c: a hook of C that gives a negative number and sets no exception breaks its contract; the law then gives NULL or -1 without an exception, as C does. Not named.
- sysaudit-add-c: the mutex around the append is not told.
- systrace-set: the setters of World get no thread state, so "for the thread that calls" is only in the English.
- systrace-asyncgen-set: with three names the text is 'function takes at most 2 keyword arguments (3 given)'; the English lists only the positional form.

## Easy bodies (7)
_PySys_Audit, PySys_Audit, sys_gettrace_impl, sys_getprofile_impl, sys__current_frames_impl, sys__current_exceptions_impl, sys_call_tracing_impl.

## Checked by runs on 3.15.2
- Audit: no hook, no argument, int, NUL, surrogate; order, a hook added meanwhile, __cantrace__ true / AttributeError / KeyError, StopIteration, ValueError and KeyboardInterrupt refusing a new hook, a hook that cannot be called, the -v line.
- settrace, setprofile: None, 5, an answer 7 for f_trace, a raising callback, an audit hook that raises while the function is taken away (it stays, the second exception comes out), refusals for all threads.
- asyncgen hooks: each given or not, None, both wrong, the cut at 50, keywords, a refusal of either event and of the restoration.
- _getframe, _getframemodulename: 0, negative, True, too deep, 2**31, -2**31, float, None, keyword, through map(), a class body, a generator, no __name__, __name__ 5, __module__ changed and deleted.
- call_tracing: list, missing and extra argument, a func that cannot be called.

## Possible CPython bugs
- sys_set_asyncgen_hooks keeps cur_finalizer as a borrowed reference while it sets another finalizer, and uses it again at the label error; this looks like a memory-safety problem. Today's main has the same lines (:1483, :1506). Read only, not developed.
- _getframemodulename(-2**31): depth-- overflows a C int, which is undefined in C; the answer here was right. Main has the same line (:2600).

## Not checked
No lake, lean or difftest run; proofs and wrong functions were read as statements, not compiled. Read only, not run: hooks of C, PySys_AddAuditHook before initialization, PySys_AuditTuple, an exception set before the call, lack of memory, DTrace, the free-threaded build, the model of getargs.c behind Stf/Parse.lean. _getframe() in a thread without a Python frame was called once and raised nothing visible; not followed.
