import PyLean.Registry
import PyLean.ImportSys.CImport
import PyLean.ImportSys.Cache
import PyLean.ImportSys.Resolve
import PyLean.ImportSys.TwinsMain
import PyLean.ImportSys.Refute

/-!
The import system, CPython 3.15.2: `Lib/importlib/_bootstrap.py` (name resolution, `_find_spec`,
`_load_unlocked`, `_find_and_load`, `_gcd_import`, `_handle_fromlist`, `__import__`) and its C
twin in `Python/import.c` (`PyImport_ImportModuleLevelObject`, `resolve_name`, the
`sys.modules` lookups). Scope: `ImportSys/Base.lean`.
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
    notes := "Credits no row: _find_and_load and import_ensure_initialized are changed-in-3.15 rows whose lazy-submodule paths are out of scope; PyImport_GetModule's conjunct is a lookup." },
  { id := "importsys-find-spec-order", pyFile := "Lib/importlib/_bootstrap.py"
    pyFns := []
    statement := "_find_spec asks the meta_path finders in order; the first non-None spec wins, an exception propagates, sys.meta_path None raises ImportError and an empty meta_path warns ImportWarning."
    source := "Lib/importlib/_bootstrap.py:1140-1184"
    status := .open, prop := `PyLean.ImportSys.FindSpecOrder
    notes := "Modelled (Bootstrap.findSpec, mirrors :1140-1184) and difftested; the property is not yet stated in Lean." },
  { id := "importsys-handle-fromlist", pyFile := "Lib/importlib/_bootstrap.py"
    pyFns := []
    statement := "_handle_fromlist imports a missing attribute as a submodule, swallows ModuleNotFoundError only for exactly that submodule when sys.modules has no None entry for it, and raises TypeError for a non-str item."
    source := "Lib/importlib/_bootstrap.py:1392-1426"
    status := .open, prop := `PyLean.ImportSys.HandleFromlistImports
    notes := "Modelled (Bootstrap.handleFromlist, mirrors :1392-1426) and difftested; the property is not yet stated in Lean." }
]

end PyLean.ImportSys
