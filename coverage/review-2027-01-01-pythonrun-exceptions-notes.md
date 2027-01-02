# revYA: exprint-* (20), _PyLazyImport_New, _Py_hashtable_foreach: 22 FAITHFUL, 0 HOLLOW

## The two rows that were HOLLOW
- _PyLazyImport_New: mended. new_ refuses `.other o` only when textOf o is none; Listed does the same for the fromlist.
  Run: __lazy_import__(P("pq")) gives <lazy_import 'pq'>, a fromlist P("x") is taken, 5 is refused with the exact text.
- _Py_hashtable_foreach: mended. Run: cb(t, 16, 17, 777), cb(t, 32, 33, 777); with NULL; and with a stop at 5.

## Counted rows of Lzo and Cht that the diff touches
No law or mirror of a counted row changed in substance, so verdicts.tsv has no line for them.
- Lzo: `same` is written with strOf and means the same. _PyEval_LazyImportFrom and _PyLazyImport_LoadChild call the new
  `new`, always with a plain str or NULL, where it is as before (new_proj, new_root). The rest is citations and sentences.
- Cht: only foreach changed. In the others only sentences changed.

## Sentence to mend (new in this branch; a counted row, law and mirror right)
- ctable-change, _Py_hashtable_steal: "NULL is the result too when the value of the entry is NULL. Else the entry leaves its
  bucket" now reads as if an entry with the value NULL stays. It leaves. Run: set(t, 48, NULL), steal(t, 48) gives NULL, and
  foreach no longer finds 48. Put the NULL sentence behind "The result is the value". No caller of steal in CPython has
  a NULL value, so I did not count it as HOLLOW; it is the most doubtful point here.

## Missing limits in the frame of exprint-* (exotic, no row fails)
- seen_ and causeContext_ with seen = none give an answer; PySet_Contains(NULL) has none in C. C calls them only with a set.
- isA, isExc, textOf and intOf do not depend on the state, so an exception whose `__class__` is changed to or from a
  MemoryError while it is printed is outside. typeOf does depend on it.

## The seldom paths, read in C and in the mirror
- PyObject_Print() that fails in the PyErr_Print family: the same handle_() as in "handle" and "exit", where the difftest reaches
  it; cleared, stderr flushed, newline, code 1. Run: sys.stderr = None, SystemExit('\udc80') gives "\n" and 1.
- End.null: needs a NULL of PyObject_Vectorcall() without an exception, which _Py_CheckFunctionResult() turns into a
  SystemError. The entry names it.
- Line 0: true. lineno (:844) is set to 0 and only read at :861; the filename 7 gives `File "7", line 0`.
  Main has the same lines today (:854, :869).

## Other programs run on 3.15.2, all as the laws say (module traceback = None unless said)
MemoryError alone and as context (dump, "lost sys.stderr"); print_file_and_line = None without filename (lost); `__module__` ''
and a str subclass with its own __str__; empty str(); suppressed context and a note; a cycle of two; a chain of 100000 (the
recursion check, lost); a hook with SystemExit(7) under -i (printed, exit 0); a hook with KeyboardInterrupt (signal 2).

## Honesty of the test
pythonrun.c is cut out as it is. The stand-ins give arguments, order and the exception set at each call; fields, sets and the int
conversion are real. The real cases do not compare the dump, only the number of "lost sys.stderr". No case was narrowed.

## Not checked
No build, audit or difftest; proofs read by their statements. The runsrc-* rows. Debug and free-threaded builds.
PyThreadState_Clear() with -v, which the frame names, was not followed. The laws of the other Lzo and Cht rows were not reviewed again.
