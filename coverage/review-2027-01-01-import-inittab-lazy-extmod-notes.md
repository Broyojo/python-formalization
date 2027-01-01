# revTA: inittab-table (6), lazysub-* (9), extmod-* (14) of Python/import.c: 29 FAITHFUL, 0 HOLLOW

## The two inittab rows that were HOLLOW
Mended. Entry.name is an address, St.text has the characters, extend and init keep the address, and functions that copy
are refuted (extend_wrong7, append_wrong4, init_wrong4). reused_use is the input of the last review. The other four laws
changed only in reading names through the text; nothing is weaker.

## Sentences to mend (no change of verdict)
1. lazysub-declare: "A list as fromlist is not looked into" reads as if a list works. python3 3.15.2:
   __lazy_import__('zzp', globals(), None, ['a']) is TypeError('lazy_import: fromlist must be None, a string, or a tuple'),
   from _PyLazyImport_New() (Objects/lazyimportobject.c:45-52), and nothing is registered. [5] gives the same text. So
   "for any other fromlist" is None and () only. With a filter that refuses, a list works. The law is right (the outside
   call gives NULL), and "when a step fails" covers it, but a list is an ordinary argument: say it.
2. lazysub-register: "when `_initializing` can be read from the object `__spec__` itself, without a call of Python code" is
   true only for a type with Py_TPFLAGS_INLINE_VALUES (the notes have it, the statement does not). A
   types.SimpleNamespace() as __spec__ is counted as not ready, and the name goes into sys.lazy_modules (run).
3. lazysub-clear: a failure of PyUnicode_Substring() gives -1 too; the last sentence names only the dicts. Memory only.
4. extmod-exec, notes: "Python/import.c has PyInit__imp in PyImport_Inittab" is false. The table is in
   Modules/config.c.in:34 (PC/config.c:181).
5. extmod-exec: the law has the names of the 20 methods, not their C functions, flags or docs, and the exec slot without
   its function. Say so. Also say which bodies are constant or one call (PyInit__imp, exec_dynamic, exec_builtin).
6. extmod-*: Info has four of the fields (name, path, filename, newcontext); name_encoded, filename_encoded, origin and
   hook_prefixes are not told. One sentence in the frame.

## The two exclusions
True for both. _PyImport_CheckGILForModule (1644) and _PyImport_EnableGILAndWarn (1670) stand between #ifdef Py_GIL_DISABLED
(1642) and #endif (1690); the declarations (pycore_import.h:152-170) and the callers (import.c, moduleobject.c:533-547) are
under the same #ifdef. There is no variant or macro for the ordinary build.

## Honesty of the tests
The texts say what is cut out and what is a stand-in, and the files do that. No stand-in hides a branch of these bodies.
ibx: info, cache, hooks and import_run_* are stand-ins, real only in check().

## Run on python3 3.15.2 (a.py to d.py here)
Lazy names with empty parts, fromlists, levels, filters, class body, two dicts; slots, None and no module in sys.modules;
_initializing that raises or is true, for child and parent; a subclass as parent; _imp.create_*/exec_* with wrong arguments
and the audit events; PyImport_CreateModuleFromInitfunc() by ctypes.

## CPython
Nothing to report. When the second look for name in _PyImport_ClearLazySubmodule() fails, 3.15.2 can give 0 with an exception
set; main today has fixed this (the entry names it). create_builtin() and its callers are rewritten in main (name from spec).
The other 24 bodies are the same in main.

## Not checked
Lean build, axioms, difftests: not run; of the proofs only the statements were read. Inittab before Py_Initialize(), second
interpreters, failures of memory, an active declaration with `__getattr__`, single-phase modules: read only here.
