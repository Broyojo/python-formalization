import PyLean.Registry
import PyLean.ImportSys.CImport
import PyLean.ImportSys.Cache
import PyLean.ImportSys.Resolve
import PyLean.ImportSys.TwinsMain
import PyLean.ImportSys.Refute
import PyLean.ImportSys.Fromlist
import PyLean.ImportSys.InitAttrs
import PyLean.ImportSys.Deadlock

/-!
The import system, CPython 3.15.2: `Lib/importlib/_bootstrap.py` (name resolution, `_find_spec`,
`_load_unlocked`, `_find_and_load` with 3.15's `lazy_submodule`, `_gcd_import`,
`_handle_fromlist`, `__import__`, the deadlock detector `_has_deadlocked`) and its C twin in
`Python/import.c` (`PyImport_ImportModuleLevelObject`, `resolve_name`, the `sys.modules` lookups,
`_imp._set_lazy_attributes`). Scope: `ImportSys/Base.lean`.
-/

namespace PyLean.ImportSys

open PyLean.Registry

def entries : List Entry := [
  { id := "importsys-resolve-name-twins", pyFile := "Lib/importlib/_bootstrap.py"
    pyFns := ["_resolve_name", "resolve_name"]
    statement := "For 1 <= level <= INT_MAX and a non-empty package, importlib's _resolve_name and the tail of C's resolve_name (walking level-1 dots back, then joining the name) give the same absolute name, or both raise ImportError('attempted relative import beyond top-level package')."
    source := "twin agreement; Lib/importlib/_bootstrap.py:1131-1137, Python/import.c:3872-3898"
    status := .proven, prop := ``ResolveNameTwins, thm := some ``resolveNameTwins_proven },
  { id := "importsys-import-twins-except-tail", pyFile := "Lib/importlib/_bootstrap.py"
    pyFns := ["__import__", "_calc___package__", "_sanity_check", "_resolve_name", "_gcd_import",
      "builtin___import___impl", "PyImport_ImportModuleLevelObject", "resolve_name",
      "_PyImport_GetAbsName", "import_get_module"]
    statement := "For a str name, 0 <= level <= INT_MAX and globals whose __package__ is a str or None and whose __name__ is a str where present (any globals at level 0), builtins.__import__ and importlib.__import__ given the same import callback leave the same sys.modules and module state, warn with the same categories, and return the same module or raise the same exception class with the same name; except when there is no fromlist and C's answer from the absolute name differs from importlib's second lookup (TailDiffers), which the relative and absolute refutations show can happen."
    source := "twin agreement; Python/bltinmodule.c:282-288, Python/import.c:3761-4155, Lib/importlib/_bootstrap.py:1131-1490"
    status := .proven, prop := ``ImportTwinsAgreeExceptTail, thm := some ``importTwinsAgreeExceptTail_proven
    notes := "One thread: locks, audit hooks, -X importtime and pending lazy submodules are out of scope. _find_and_load is shared by both sides (C calls it)." },
  { id := "importsys-import-twins", pyFile := "Python/import.c"
    pyFns := ["_calc___package__", "resolve_name", "PyImport_ImportModuleLevelObject"]
    statement := "builtins.__import__ and importlib.__import__ agree for every name, globals, fromlist and level."
    source := "importlib.__import__ docs: an implementation of the built-in __import__()"
    status := .refuted, prop := ``ImportTwinsAgree, thm := some ``importTwinsAgree_refuted
    bug := some "importsys-twin-argument-checks"
    notes := "globals {'__name__': 5}, level 1: C TypeError, importlib AttributeError." },
  { id := "importsys-import-twins-valid-args", pyFile := "Python/bltinmodule.c"
    pyFns := ["builtin___import___impl", "_resolve_name", "_sanity_check"]
    statement := "builtins.__import__ and importlib.__import__ agree for a str name, level >= 0 and globals both can read."
    source := "importlib.__import__ docs: an implementation of the built-in __import__()"
    status := .refuted, prop := ``ImportTwinsAgreeValidArgs, thm := some ``importTwinsAgreeValidArgs_refuted
    bug := some "importsys-level-c-int-overflow"
    notes := "level 2**31: C OverflowError (int converter), importlib ImportError." },
  { id := "importsys-import-twins-absolute", pyFile := "Lib/importlib/_bootstrap.py"
    pyFns := ["__import__", "PyImport_ImportModuleLevelObject"]
    statement := "builtins.__import__ and importlib.__import__ agree on absolute imports (level 0)."
    source := "importlib.__import__ docs: an implementation of the built-in __import__()"
    status := .refuted, prop := ``ImportTwinsAgreeAbsolute, thm := some ``importTwinsAgreeAbsolute_refuted
    bug := some "importsys-exec-sets-none-entry"
    notes := "exec_module stores None in sys.modules: C returns None, importlib's second _gcd_import raises ModuleNotFoundError. _find_and_load is not listed: its row is changed-in-3.15 (lazy_submodule) and not credited here." },
  { id := "importsys-import-twins-relative", pyFile := "Lib/importlib/_bootstrap.py"
    pyFns := ["__import__", "PyImport_ImportModuleLevelObject"]
    statement := "builtins.__import__ and importlib.__import__ agree on relative imports with 1 <= level <= INT_MAX and globals both can read."
    source := "importlib.__import__ docs: an implementation of the built-in __import__()"
    status := .refuted, prop := ``ImportTwinsAgreeRelative, thm := some ``importTwinsAgreeRelative_refuted
    bug := some "importsys-relative-no-fromlist-renamed-module"
    notes := "sys.modules['p.a'] with __name__ 'q': C returns it, importlib raises KeyError." },
  { id := "importsys-module-cache", pyFile := "Lib/importlib/_bootstrap.py"
    pyFns := []
    statement := "_find_and_load returns a module present in sys.modules (not initializing) without change, and raises ModuleNotFoundError('import of {name} halted; None in sys.modules') for a None entry; C's get-or-load equals _find_and_load in every state."
    source := "Lib/importlib/_bootstrap.py:1302-1370; Python/import.c:4030-4073"
    status := .proven, prop := ``ModuleCache, thm := some ``moduleCache_proven
    notes := "Credits no row: _find_and_load is credited by importsys-find-and-load-rules, import_ensure_initialized by importsys-ensure-initialized-twin; PyImport_GetModule's conjunct is a lookup." },
  { id := "importsys-find-spec-order", pyFile := "Lib/importlib/_bootstrap.py"
    pyFns := ["_find_spec"]
    statement := "For any meta path of fallible finders: sys.meta_path None raises ImportError and changes nothing; an empty meta path warns ImportWarning; if the finders before f decline (no find_spec, or None), f's spec is returned (or the __spec__ of a module that appeared in sys.modules meanwhile, unless it was a reload) and later finders are never asked; f's exception propagates unchanged; if all decline, None."
    source := "reference 5.3.3 The meta path; Lib/importlib/_bootstrap.py:1140-1184"
    status := .proven, prop := ``FindSpecOrder, thm := some ``findSpecOrder_proven },
  { id := "importsys-handle-fromlist", pyFile := "Lib/importlib/_bootstrap.py"
    pyFns := ["_handle_fromlist"]
    statement := "For any fallible import_ callback, _handle_fromlist returns the module; passes over an attribute the module has; imports a missing one as module.__name__ + '.' + x, propagating its exception except a ModuleNotFoundError named exactly that submodule while sys.modules holds no None for it; raises TypeError for a non-str item (naming the from list, or NAME.__all__ when recursive) before importing anything; and handles '*' through __all__ (recursively) only when not recursive."
    source := "Lib/importlib/_bootstrap.py:1392-1426; reference 5.4.2 (from package import *)"
    status := .proven, prop := ``HandleFromlistImports, thm := some ``handleFromlistImports_proven },
  { id := "importsys-load-unlocked-cleanup", pyFile := "Lib/importlib/_bootstrap.py"
    pyFns := ["_load_unlocked"]
    statement := "Once module_from_spec has made the module, for any fallible loader: afterwards spec._initializing is False; after an exception sys.modules has no entry for spec.name; after success sys.modules[spec.name] is the value returned, as the last entry; exec_module runs with sys.modules[spec.name] = module and _initializing set, and its exception (or ImportError('missing loader') for a spec with neither loader nor search locations) is the one raised."
    source := "reference 5.4.1 Loading; Lib/importlib/_bootstrap.py:841-874"
    status := .proven, prop := ``LoadUnlockedCleanup, thm := some ``loadUnlockedCleanup_proven },
  { id := "importsys-find-and-load-rules", pyFile := "Lib/importlib/_bootstrap.py"
    pyFns := ["_find_and_load", "_find_and_load_unlocked", "_resolve_parents",
      "_find_and_load_lazy_submodule"]
    statement := "For any import_ and meta path, lazy or not: a None entry raises ModuleNotFoundError('import of NAME halted; None in sys.modules') and changes nothing; a submodule of a parent in sys.modules that is not initializing and is None or has no __path__ raises ModuleNotFoundError(\"No module named 'P.C'; 'P' is not a package\") (lazy: returns None) without calling anything; a missing parent is imported first and its exception propagates; a top-level name every finder declines raises ModuleNotFoundError(\"No module named 'N'\") (lazy: None); _find_and_load_lazy_submodule returns None for a submodule of a non-package."
    source := "reference 5.3.1, 5.4.5; Lib/importlib/_bootstrap.py:1205-1374"
    status := .proven, prop := ``FindAndLoadRules, thm := some ``findAndLoadRules_proven
    notes := "One thread (locks never raise _DeadlockError), no audit hook, no lazy submodule pending." },
  { id := "importsys-parent-binding", pyFile := "Lib/importlib/_bootstrap.py"
    pyFns := ["_find_and_load_unlocked", "_imp__set_lazy_attributes_impl",
      "_PyImport_DiscardLazyModule"]
    statement := "After _find_and_load_unlocked (from _find_spec on) returns a value for a submodule, for any finders and loaders: that value is bound as attribute child of the parent module in sys.modules (a valid module reference), or the parent entry is None and ImportWarning('Cannot set an attribute on ...') was given; and the name is no longer in sys.lazy_modules."
    source := "reference 5.4.2 Submodules; Lib/importlib/_bootstrap.py:1253-1267; Python/import.c:290-296, 5592-5604"
    status := .proven, prop := ``ParentBinding, thm := some ``parentBinding_proven
    notes := "No lazy submodule pending: _PyImport_ClearLazySubmodule returns at Python/import.c:4307-4310." },
  { id := "importsys-ensure-initialized-twin", pyFile := "Python/import.c"
    pyFns := ["import_ensure_initialized", "_is_initializing"]
    statement := "C's import_ensure_initialized and importlib's _is_initializing agree on every module in every state: both report whether __spec__._initializing is true (absent or None __spec__: false), and the C function changes nothing."
    source := "twin agreement; Python/import.c:313-358, Lib/importlib/_bootstrap.py:1274-1275"
    status := .proven, prop := ``EnsureInitializedTwin, thm := some ``ensureInitializedTwin_proven
    notes := "One thread: _lock_unlock_module returns at once; no -X importtime." },
  { id := "importsys-deadlock-detection", pyFile := "Lib/importlib/_bootstrap.py"
    pyFns := ["_has_deadlocked"]
    statement := "For every blocking_on graph, seen_ids and candidate list, a True answer of _has_deadlocked is right (target_id is reachable from a candidate), and when every thread on a simple path from x to target_id (avoiding seen_ids) waits for exactly one lock, _has_deadlocked(target, seen_ids, [x]) answers True given recursion depth beyond the path length."
    source := "_has_deadlocked docstring; Lib/importlib/_bootstrap.py:183-223"
    status := .proven, prop := ``Deadlock.DeadlockDetection, thm := some ``Deadlock.deadlockDetection_proven
    notes := "The recursion limit is not modelled." },
  { id := "importsys-deadlock-complete", pyFile := "Lib/importlib/_bootstrap.py"
    pyFns := ["_has_deadlocked"]
    statement := "_has_deadlocked(target, seen_ids=set(), candidate_ids=[owner]) is True whenever target is reachable from owner in blocking_on."
    source := "_has_deadlocked docstring: Check if 'target_id' is holding the same lock as another thread(s)"
    status := .refuted, prop := ``Deadlock.DeadlockComplete, thm := some ``Deadlock.deadlockComplete_refuted
    bug := some "importsys-deadlock-detector-misses-cycle"
    notes := "blocking_on {1: [owner 1, owner 2], 2: [owner 0]}, target 0, candidates [1]: False, though 1 -> 2 -> 0." },
  { id := "importsys-init-module-attrs", pyFile := "Lib/importlib/_bootstrap.py"
    pyFns := ["_init_module_attrs"]
    statement := "For a valid module and spec, _init_module_attrs (override=False) sets __spec__ and fills each of __name__ (spec.name), __loader__, __package__ (spec.parent), __path__ (packages only) and __file__ (spec.origin, when spec.has_location) only where it is missing or None; a package spec without loader gets a NamespaceLoader on spec and module and __file__ = None; nothing else changes, no warning, no exception."
    source := "reference 5.4.4; Lib/importlib/_bootstrap.py:713-776"
    status := .proven, prop := ``InitModuleAttrs, thm := some ``initModuleAttrs_proven
    notes := "Setting a module attribute never raises (create_module returns module objects); __cached__ is gone in 3.15." },
  { id := "importsys-module-from-spec", pyFile := "Lib/importlib/_bootstrap.py"
    pyFns := ["module_from_spec"]
    statement := "module_from_spec refuses a loader with exec_module but no create_module with ImportError before changing anything; without create_module it makes a fresh module with __name__, __spec__, __package__, __path__ (packages), __loader__ and __file__ from the spec; a module create_module returns gets _init_module_attrs on top of what the callback did."
    source := "importlib.util.module_from_spec docs; Lib/importlib/_bootstrap.py:779-793"
    status := .proven, prop := ``ModuleFromSpec, thm := some ``moduleFromSpec_proven }
]

end PyLean.ImportSys
