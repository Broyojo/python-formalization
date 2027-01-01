# Review KB: Python/sysmodule.c, syssettings-*, syswrite-*, sysoptions-* (42 rows: 40 FAITHFUL, 2 HOLLOW)

## HOLLOW
1. sys_getsizeof (:1983). The mirror starts behind PyArg_ParseTupleAndKeywords(args, kwds, "O|O:getsizeof", {"object", "default"}), which is in this body, not in a clinic wrapper.
   - Inputs: getsizeof(x, default=0) is ordinary; getsizeof() -> TypeError "getsizeof() missing required argument 'object' (pos 1)"; getsizeof(1, dflt=3) -> "getsizeof() got an unexpected keyword argument 'dflt'"; three arguments -> "getsizeof() takes at most 2 arguments (3 given)".
   - Passing wrong function: the same body with the keyword named dflt. The frame names the limit, but the scope rule does not allow it. The entry never names the keywords.
   - Mend: the parse as a step of World that gets format and names, with its failure; or the two names and refusals over the getargs-kw-format model.
2. sys_write (:4643). Passing wrong function: the body without _PyErr_Clear() at :4654.
   - Input: sys.stdout whose first write() raises and whose second works, text of 1001 bytes. CPython: the 1000 bytes on the C stream, "... truncated" in the file only (run). Without the clear, the second write() runs with an exception set and _Py_CheckFunctionResult() (Objects/call.c:49-67) makes a SystemError of it, so the mark goes to the C stream as well (read, not run).
   - Cause: attr, write, str, format, utf8 of World get only S, not the exception that is set. So "is not set in between" in the English has no conjunct, in syswrite-format neither.
   - Mend: give these operations the St (or the Option Err) instead of S; add the wrong function without the clear. sys_format should get the same mend; I left it FAITHFUL because dropping its clear at :4698 changes nothing visible.

## Notes, no change of verdict
- syswrite-printf: NO ANSWER for an error of PyOS_vsnprintf() covers more than C leaves open: '... truncated' still follows then (:4657), only the text in front of it is open.
- syssettings-sizeof: the English could say what the pre-header is (16 bytes for a type with GC, 16 more with Py_TPFLAGS_PREHEADER, pycore_object.h:853-861); list +16, instance of a str subclass with a dict +32, int +0 (run).
- syssettings-switch-interval: 2^64 assumes a 64-bit unsigned long; on Windows it is 2^32. Not named.
- syssettings-flags: "fewer items" does not name an object that is no tuple (a list of 30 items); a tuple of 30 works and gives a proper sys.flags (run).
- syssettings-flags: the law assumes new != old, which the English calls "a new object"; fine.
- sysoptions-*: "As the source asserts, no exception is set" is asserted only in PySys_AddWarnOptionUnicode() (:3230), not in each function.
- sysoptions-x and -warn: for a subclass, PyDict_SetItem() and PyList_Append() pass by its own __setitem__ and append; "dict[name] = value" could say so.
- sysoptions-reset: PyList_SetSlice() can fail for lack of memory; its answer is ignored and the exception stays. The model cannot fail there.
- The six clinic conversions (None, 'a', 2**31, 10**400 as arguments) are outside by the frame; accepted because they are not in the _impl bodies.

## Checked by runs on 3.15.2
All sentences of Syw and Syo about Python-visible results, except those listed below: 999/1000/1001 bytes, cut inside a character, None, missing, failing first or second write, \xff, 5000 characters, lone surrogate, NUL, failing __str__; list, tuple, None, nothing for -W; a, a=1, b=, =x, =, '', c=d=e, duplicates, non-ASCII names, 0x110000 for -X and -W. All agree.

## Possible CPython bugs (today's main has the same lines)
- sys.setswitchinterval(nan), (inf) and (1e300) pass the check and convert out of range, which is undefined in C; here they gave 9223372036854.775, 0.0 and 0.0.
- PySys_AddWarnOption() returns with an exception set when the str cannot be made, PySys_AddXOption() clears it.
- _PySys_SetFlagObj() reads sys.flags without a check of its type or length, so a replaced sys.flags may be read past its end; not developed.

## Not checked
No lake, lean or difftest run. Not run: the functions without a thread state, an exception set before the call, sys.stderr, a raising lookup, setdlopenflags, the recursion limit with several threads, lack of memory, Windows. These were read only. The wrong functions were judged by reading, not proved in Lean.
