# revPC: impcall-*, imphook-*, impstate-*, impfrozen-* of Python/import.c (40 rows): 40 FAITHFUL, 0 HOLLOW

## English to mend (no HOLLOW: the inputs are exotic, and the Lean laws are right)
1. imphook-path: "When a hook has made the list shorter, the IndexError of PyList_GetItem() comes out." Too broad.
   It comes out only when a later turn has no item any more. python3 3.15.2:
   - path_hooks = [h0, h1, h2], h0 removes itself and raises ImportError, h2 answers: the answer of h2, no IndexError.
   - path_hooks = [h0], h0 empties the list and raises ImportError: None.
   - path_hooks = [h0, h2], h0 pops the last and raises ImportError: IndexError('list index out of range').
   Mend: "When the list has no item any more at the turn of a hook, ...". Also say that a hook that is added is not asked.
2. impfrozen-find, impfrozen-imp: when the text cannot be made, PyErr_SetImportError(NULL, ...) sets
   TypeError('expected a message argument') (Python/errors.c:1101-1105), no ImportError. The entry says only that the
   message is NULL, after "sets an ImportError", and impfrozen-imp says "the ImportError of set_frozen_error()".
   Input: class S(str) whose __repr__ raises; _imp.get_frozen_object(S("q")) and _imp.is_frozen_package(S("q")).
   Mend: one sentence with this TypeError.
3. impstate-imp: "stores n ..., each int" means a C int; 2**31 is an OverflowError of the wrapper.
4. impstate-imp does not say which bodies are constant or one call (AGENTS.md asks for it): acquire_lock,
   _override_frozen_modules_for_tests.
5. The Difftest text of impcall/imphook/impstate says "the PyImport functions with the module json": check() does not
   call PyImport_ImportModuleLevel(), nor any of the five functions of impstate-default.
6. The default withdata=False stands in the notes of impfrozen-imp only, not in the statement (the wrapper has it).

## Honesty of the tests
Both entries' texts say that the C text is cut out and compiled with stand-ins, and that only the start of the test
calls python3. That is what the files do. The opaque _Py_KeyedHash() follows the accepted precedent of
Lib/importlib/util.py source_hash.

## Run against python3 3.15.2 (scripts a.py, b.py, c.py here)
All PyImport_* of the rows by ctypes, also from a thread without a Python frame (fresh globals, only __builtins__);
globals without __builtins__; dict, dict subclass and module as builtins; hooks; lazy filter and mode; the lock from
two threads; _imp functions with odd names and data; a custom PyImport_FrozenModules table with excluded, invalid,
zero-size, negative-size and doubled entries; overrides 1, 0, -1; -X frozen_modules=off; a second interpreter;
source_hash against an own siphash13.

## Possible CPython bugs
- The buffer that get_frozen_object() keeps for empty data: reproduced; the branch is the same in main today.
- Low: set_frozen_error() gives "expected a message argument" in place of the error when the text fails (see 2);
  not looked for in main.
- Lead, not developed: get_path_importer() calls a hook through a borrowed reference from PyList_GetItem().

## Not checked
Lean build, axioms and difftests were not run. Py_GIL_DISABLED, big-endian and builds without dlopen: read only.
_PyImport_InitDefaultImportFunc() and the two IsDefault functions: read only (no way from Python code).
Failures of memory: read only. Sources of the callees in other files: read where a law names their answer.
