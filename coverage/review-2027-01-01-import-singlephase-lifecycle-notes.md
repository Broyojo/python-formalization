# revUA: extrun-* (11), implife-* (13), _extensions_cache_clear_all, of Python/import.c: 25 FAITHFUL, 0 HOLLOW

## The row that was HOLLOW
_extensions_cache_clear_all: mended. Only get, set and delete are said to lock; "It neither locks the mutex nor unlocks it" agrees
with import.c:1600-1606, and the law has u.locked = s.locked for each state, so also for one where the mutex is held.

## Sentences to add (no change of verdict)
1. extrun-*: "sys.modules" is interp->imports.modules, the dict of the start. Run: after `sys.modules = dict(sys.modules)` a reload of
   _testsinglephase_with_reinit puts the module into the old dict, not into the new sys.modules. The Lean law is right (W.modules is
   get_modules_dict()). The frame of impmod-* has this sentence; the frame of extrun-* needs it too.
2. extrun-*: get_modules_dict(tstate, true) ends the process with a fatal error when the field is NULL (import.c:225). Not told.
3. extrun-switch, extrun-run: when no thread state can be made, NULL comes without an exception of this file; the text says "NULL".
4. extrun-cache: for m_size -1 a module that is in sys.modules already, of whatever origin, is filled and given back (run: a ModuleType
   "zz" stored there is the result). It follows from import_add_module(); one sentence would help a reader.
5. extrun-run: a module that an interpreter refuses is in the cache all the same, and its init function has run. It follows from the order.
6. implife-*: has_lazy_submodules, lazy_imports_mode and the overrides are not reset by _PyImport_ClearCore(). The law says so
   (only the eight fields change), the English does not.
7. implife frame: "by their addresses; The functions": a full stop is missing.
8. implife-end, notes: PyInterpreterState_Clear() and _PyInterpreterState_Clear() (Python/pystate.c:983, 991) call _PyImport_ClearCore() too.

## Honesty of the tests
The cut takes whole functions; I saw no dropped line. NDEBUG is set by build(). Py_CLEAR, Py_XDECREF(tempobj), PyBytes_AS_STRING and the
thread states are stand-ins and keep the order of the real ones. PyObject_SetItem() with a NULL module is a raised signal in the shim;
the real one sets an error, and Py_DECREF(NULL) of the caller reads from NULL then: the same end.
- difftest/corelibs_irx.py, docstring: it says that check() uses "a module with PyModExport_*(), and the entries of sys and builtins".
  CHECK has neither. The registry entry says it correctly (stand-ins only). Mend the docstring.
- CHECK, comment "a path without UTF-8 in the other interpreter is no matter": no line tests this.

## Run on python3 3.15.2 (a.py, b.py here)
Reload with a rebound sys.modules, a non-module and a foreign module in it; clear_extension() and what stays; a lone surrogate as name;
an init function that raises, in the main, a legacy and an isolated interpreter; the three kinds of m_size in both other kinds;
a multi-phase module in an isolated interpreter; the lines of -v at the start, at a reload and at the end. All as the entries say.

## Possible CPython bugs
None new. The two bad ends that extrun-run names (no copy of the filename; a NULL from the cache) are already mended in today's main:
import_run_extension() has a flag main_error there, switches back and raises the ImportError. The notes of extrun-run can say so.
The other 24 bodies are the same in main. They are leads about memory only; not developed.

## Not checked
Lean build, axioms and difftests were not run; of the proofs only the statements and the refutations were read. Read only: refused memory,
_PyImport_FixupBuiltin() and the implife functions with failures, import_run_modexport() in python3, Py_GIL_DISABLED, debug builds.
