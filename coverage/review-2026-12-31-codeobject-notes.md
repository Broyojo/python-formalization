# Review HB: Objects/codeobject.c (Lct, Ckc, Cwx), 71 rows: 69 FAITHFUL, 2 HOLLOW

## HOLLOW
- :41 notify_code_watchers (codewatch-notify). Input: a watcher that answers -1, e.g. `_testcapi.add_code_watcher(2)` and then
  `code.replace(co_name='zz')`. 3.15.2 gives sys.unraisablehook err_msg
  `Exception ignored in PY_CODE_EVENT_CREATE watcher callback for <code object zz at ...>`. In the model
  `World.unraisable : T -> O -> ...` gets only the event name and co; the format is a doc comment. A function that calls
  PyErr_FormatUnraisable with another format satisfies the law. The English and the difftest are right.
  Mend: give `unraisable` the text (or the format with its two arguments), state it in `told`, add a wrong function with another
  text. Mdf, Oat and the entry for notify_func_watchers were accepted with the text in the law.
- :3255 _PyCode_Init (excluded, no-behaviour). In the GIL build the body is `return _PyStatus_OK();`. AGENTS.md: a body that
  returns a constant is formalized, not excluded. Mend: a one-line entry (the OK status for each interpreter, nothing changed).
  This is a judgement on the rule, not on a false fact: the note is true, and `internal-bootstrap:` is used for sister functions.

## Missing limits and notes (no verdict changed)
- Ckc: the exact type checks of _PyCode_ConstantKey (CheckExact against Check) are in the doc of the type `Const` and in the
  English, not in a law; the difftest has subclasses of tuple and float only, none of int, str, bytes, complex or frozenset.
- Ckc repr: texts are lists of Lean Char, so a lone surrogate in co_filename (surrogateescape) is outside; not named.
- Cwx: PyCode_AddWatcher(NULL) stores NULL and sets the bit; the model takes a callback that is not NULL; not named.
- Lct: bytes that are no table are left out in writing; the empty table, tables shorter than the code and tables that end in
  no location are inside, and agree with 3.15.2.

## Checked by running on 3.15.2 (pc)
co_lines and co_positions on five tables given by hand, after their end twice; ordinary code with eleven kinds of entries;
-X no_debug_ranges; ==, hash and repr of replaced code objects (file name, qualname, stacksize not compared); 1/True,
0.0/-0.0, complex zeros, NaN, slices, range, lists, subclasses of str and int; hash after specialization; the three watcher
error texts; both event texts; __sizeof__.

## Possible CPython bugs
- None new. One lead, not developed: a watcher callback that clears a watcher of a later place makes a release build call a
  NULL pointer (only an assert stands there); the entry names it. The function is unchanged on today's main.
- On main remove_column_info uses PyBytesWriter and code objects are GC objects in both builds; no model here is of main.

## Not checked
Lean was not built and the proofs were read only in part (that `law` is about `fns`, no sorry or axiom); difftests were not
run; line data of monitoring, co_branches(), extra data and PyCode_Addr2Location were judged by reading only.
