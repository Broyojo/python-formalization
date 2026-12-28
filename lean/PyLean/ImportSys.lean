import PyLean.Registry
import PyLean.ImportSys.CImport
import PyLean.ImportSys.Cache
import PyLean.ImportSys.Resolve
import PyLean.ImportSys.TwinsMain
import PyLean.ImportSys.Refute
import PyLean.ImportSys.Fromlist
import PyLean.ImportSys.InitAttrs
import PyLean.ImportSys.Deadlock
import PyLean.ImportSys.SpecProps
import PyLean.ImportSys.SpecEq
import PyLean.ImportSys.SpecMore
import PyLean.ImportSys.InitAttrsGen
import PyLean.ImportSys.InitAttrsSteps
import PyLean.ImportSys.ExecGen
import PyLean.ImportSys.BootRestProps
import PyLean.ImportSys.BootRestFix
import PyLean.ImportSys.BootRestFixSteps
import PyLean.ImportSys.PycProps
import PyLean.ImportSys.CachePathProps
import PyLean.ImportSys.LocksProps
import PyLean.ImportSys.LocksPins
import PyLean.ImportSys.LocksExit
import PyLean.ImportSys.ExtEntries
import PyLean.ImportSys.UtilEntries
import PyLean.ImportSys.ZipEntries
import PyLean.ImportSys.RunpyEntries
import PyLean.ImportSys.PkgutilEntries
import PyLean.ImportSys.ResEntries
import PyLean.ImportSys.MetaEntries
import PyLean.ImportSys.MetaEntries2
import PyLean.ImportSys.MetaEntries3
import PyLean.ImportSys.BootMend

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
    pyFns := []
    statement := "For any fallible import_ callback, _handle_fromlist returns the module; passes over an attribute the module has; imports a missing one as module.__name__ + '.' + x, propagating its exception except a ModuleNotFoundError named exactly that submodule while sys.modules holds no None for it; raises TypeError for a non-str item (naming the from list, or NAME.__all__ when recursive) before importing anything; and handles '*' through __all__ (recursively) only when not recursive."
    source := "Lib/importlib/_bootstrap.py:1392-1426; reference 5.4.2 (from package import *)"
    status := .proven, prop := ``HandleFromlistImports, thm := some ``handleFromlistImports_proven
    notes := "Over the heap model, whose __all__ and from-list are plain lists; the row is credited through importsys-handle-fromlist-gen (fallible iteration)." },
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
    pyFns := ["import_ensure_initialized"]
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
  { id := "importsys-init-module-attrs-gen", pyFile := "Lib/importlib/_bootstrap.py"
    pyFns := ["_init_module_attrs"]
    statement := "For any spec object (attribute reads may raise) and both override values: with override=True a plain module gets __name__, __loader__, __package__, __spec__, then __path__ (unless smsl is None) and __file__ (when bool(has_location)) from the spec, in that order, whatever it held; a namespace spec (loader None, smsl not None) raises NotImplementedError without _bootstrap_external, else stores a NamespaceLoader on the spec and the module with __file__ = None set before __loader__; with override=False a module whose five attributes are present and not None only gets __spec__, and on a plain module with __name__ and __loader__ set each of __package__, __path__ (smsl not None) and __file__ (bool(has_location)) is stored exactly when the module lacks it or holds None, and kept when it holds anything else; a module refusing every store with AttributeError is left unchanged with no exception, except that the namespace path's unguarded module.__file__ = None raises it; another exception from a store propagates; spec.loader, spec.has_location and bool() of it propagate whatever they raise (AttributeError included), and the getattr(module, k, None) probe reads only an AttributeError as None (then the store is attempted) and propagates any other exception. In addition (InitModuleAttrsSteps), for any module (reads and stores fallible), any spec and both override values, every statement of the body in source order has its outcome fixed, raising paths included: each of the five probes (override: no lookup; AttributeError or a None value: store attempted; another value: no store; another exception: propagates), each try-store (value or store raising AttributeError: module unchanged and on; anything else: propagates; done: its module), spec.loader, spec.submodule_search_locations (both reads), the NotImplementedError, NamespaceLoader construction, spec.loader = ..., the unguarded module.__file__ = None, spec.has_location and its bool() (false: no __file__ probe), and the final (module, spec loader) result."
    source := "Lib/importlib/_bootstrap.py:713-776"
    status := .proven, prop := ``Spec.InitModuleAttrsAll, thm := some ``Spec.initModuleAttrsAll_proven
    notes := "Exhaustive walk (ImportSys/InitAttrsSteps.lean): the docstring of InitModuleAttrsSteps lists 14 statements/branch groups and 25 outcome clauses (N1-2, L1-10, P1-2, S1, Q1-3, F1-7) plus the per-block completion relations NameOk/LoaderOk/PackageOk/StoreOk/PathOk, one disjunct per branch, which every later clause takes as hypothesis. Wrong-function test per branch (run by hand against the statement): getattr(module, '__loader__', 0) is None leaves an absent __loader__ unset, but LoaderOk with an AttributeError probe only admits the store, so F3/F5/F7 fail for a store that changes the module; hasattr(module, '__name__') keeps a None __name__, failing NameOk's store disjunct likewise; catching a probe's ValueError fails N1/L1/P1/Q1/F4; probing __file__ when has_location is false fails F3 (a raising probe: smoke-tested, 3.15.2 returns the module); swallowing spec.loader's AttributeError fails L2; guarding module.__file__ = None fails L9; storing __loader__ before spec.loader = ... fails L8/L9 order; skipping the __spec__ store fails S1/StoreOk; reading spec.origin outside the try fails F7's AttributeError disjunct. Smoke-tested on 3.15.2: N1, N2 (AttributeError swallowed, ValueError propagates), L1-L4, L9 (AttributeError escapes, NamespaceLoader already on the spec), P1, S1, Q2, F1-F7. Generic model Spec.initModuleAttrsG over a fallible module (ModOps: get and set may raise) and any spec; value expressions inside a try (spec.name, spec.parent, spec.submodule_search_locations for __path__, spec.origin) have their AttributeError swallowed, the reads outside (spec.loader, the smsl tests, spec.has_location) propagate. Wrong-function test: `if override:` in place of a `getattr(module, k, None) is None` probe for __package__, __path__ or __file__ fails the override=False plain-module clause for a module lacking that attribute (smoke-tested on 3.15.2: absent and None get P, ['/s'], O; 'keep' stays), storing unconditionally fails it for one holding a value; ignoring override fails the first clause for a module with existing attributes, guarding the __file__ = None store fails the read-only namespace clause, getattr(spec, 'loader', None) or getattr(spec, 'has_location', False) fails the read-propagation clauses for an AttributeError, a probe catching every exception (or none) fails the probe clauses, catching every exception fails the last, storing __loader__ before __file__ fails the namespace order. Smoke-tested and difftest initattrs on 3.15.2: plain modules, modules with a raising __getattr__, a ModuleType subclass whose __setattr__ raises AttributeError / ValueError / AttributeError for __spec__ only, SimpleNamespace specs with missing attributes, _bootstrap_external patched to None." },
  { id := "importsys-exec", pyFile := "Lib/importlib/_bootstrap.py"
    pyFns := ["_exec"]
    statement := "For any spec object, any sys.modules behaviour and any _init_module_attrs and exec_module callbacks (which may change sys.modules and raise): an exception reading spec.name, from the module-lock lookup of it or from sys.modules.get propagates with nothing changed; when sys.modules.get(name) is not the module, ImportError(f'module {name!r} not in sys.modules', name=name) with nothing changed; otherwise the body (ImportError('missing loader', name=spec.name) when loader and submodule_search_locations are both None, else _init_module_attrs(spec, module, override=True) and, after it succeeds and with a loader, spec.loader.exec_module(module)) is always followed by the finally (pop spec.name and re-insert it): an exception of the finally replaces the outcome, otherwise the body's exception propagates or the popped object is returned."
    source := "Lib/importlib/_bootstrap.py:817-839; Lib/importlib/__init__.py:129"
    status := .proven, prop := ``Spec.ExecRules, thm := some ``Spec.execRules_proven
    notes := "Scope: one thread; the module lock is modelled only by the fallible lookup of name in _module_locks (lockKey), acquire/release of a lock no other thread holds change nothing (ImportSys/Locks*.lean). Wrong-function test: no finally fails the error clauses (the entry is not moved to the end), returning the module argument instead of the popped object fails for an exec_module that replaces the entry, running exec_module after a failed _init_module_attrs fails the body clause. Difftest exec on 3.15.2: exec_module deleting the entry (KeyError replaces success and ValueError), replacing it, raising; None or other objects in sys.modules; int and None names." },
  { id := "importsys-init-module-attrs", pyFile := "Lib/importlib/_bootstrap.py"
    pyFns := []
    statement := "For a valid module and spec, _init_module_attrs (override=False) sets __spec__ and fills each of __name__ (spec.name), __loader__, __package__ (spec.parent), __path__ (packages only) and __file__ (spec.origin, when spec.has_location) only where it is missing or None; a package spec without loader gets a NamespaceLoader on spec and module and __file__ = None; nothing else changes, no warning, no exception."
    source := "reference 5.4.4; Lib/importlib/_bootstrap.py:713-776"
    status := .proven, prop := ``InitModuleAttrs, thm := some ``initModuleAttrs_proven
    notes := "Credits no row: the heap model used by module_from_spec and _load_unlocked, for override=False and module objects that accept every store; _init_module_attrs is credited by importsys-init-module-attrs-gen. __cached__ is gone in 3.15." },
  { id := "importsys-module-from-spec", pyFile := "Lib/importlib/_bootstrap.py"
    pyFns := ["module_from_spec"]
    statement := "module_from_spec refuses a loader with exec_module but no create_module with ImportError before changing anything; without create_module it makes a fresh module with __name__, __spec__, __package__, __path__ (packages), __loader__ and __file__ from the spec; a module create_module returns gets _init_module_attrs on top of what the callback did."
    source := "importlib.util.module_from_spec docs; Lib/importlib/_bootstrap.py:779-793"
    status := .proven, prop := ``ModuleFromSpec, thm := some ``moduleFromSpec_proven },
  { id := "importsys-module-spec-repr", pyFile := "Lib/importlib/_bootstrap.py"
    pyFns := ["ModuleSpec.__repr__"]
    statement := "For every ModuleSpec state (any name, loader, origin, class name, and submodule_search_locations None, a list or another object): repr(spec) takes repr(name), repr(loader), repr(origin) unless origin is None, then for a list '[' + ', '.join(map(repr, items)) + ']' (items left to right) or format(x, '') for any other object, the first exception being the result, and is cls(name=N, loader=L[, origin=O][, submodule_search_locations=S])."
    source := "Lib/importlib/_bootstrap.py:596-602"
    status := .proven, prop := ``Spec.SpecReprAny, thm := some ``Spec.specReprAny_proven
    notes := "Wrong-function test: a repr that drops the search locations, prints a list with str() of its items, or skips origin=None checks fails. Checked on 3.15.2: ['p', \"q'\"] prints with repr of each item, a tuple and an object with __format__ print through format(), an item whose __repr__ raises propagates. Scope: a list subclass overriding __format__/__str__ is out of scope (Smsl.list is an exact list)." },
  { id := "importsys-module-spec", pyFile := "Lib/importlib/_bootstrap.py"
    pyFns := ["ModuleSpec.__init__", "ModuleSpec.__repr__", "ModuleSpec.has_location"]
    statement := "For any objects name, loader, origin, loader_state, is_package: ModuleSpec(...) propagates bool(is_package)'s exception; otherwise the spec stores name, loader, origin and loader_state as given, submodule_search_locations is [] iff bool(is_package) (else None), _uninitialized_submodules is a fresh [], _cached is None, has_location is False, parent is the name for a package and name.rpartition('.')[0] otherwise (str.rpartition for a str name; for any other object whatever that expression gives, its exception included), the has_location setter stores bool(value) (its exception propagates), and repr is cls(name=N, loader=L[, origin=O][, submodule_search_locations=[]]) with reprs taken in that order."
    source := "ModuleSpec docstring; Lib/importlib/_bootstrap.py:583-643"
    status := .proven, prop := ``Spec.ModuleSpecBasics, thm := some ``Spec.moduleSpecBasics_proven
    notes := "Generic over an abstract object type with fallible repr/bool/getattr; a non-str name's rpartition('.')[0] is a fallible callback (checked on 3.15.2: bytes gives TypeError 'a bytes-like object is required, not 'str'', an object with rpartition gives its [0], an int AttributeError). ModuleSpec.__eq__ is importsys-spec-eq." },
  { id := "importsys-spec-parent", pyFile := "Lib/importlib/_bootstrap.py"
    pyFns := ["ModuleSpec.parent"]
    statement := "For every ModuleSpec state: a spec whose submodule_search_locations is not None (an empty or non-empty list or any other object) has parent == its name (the same object); with None, a str name gives the text before its last '.' ('' when there is none), and any other name gives whatever name.rpartition('.')[0] gives, its exception included."
    source := "Lib/importlib/_bootstrap.py:630-635"
    status := .proven, prop := ``Spec.SpecParentAny, thm := some ``Spec.specParentAny_proven
    notes := "Wrong-function test: `name if smsl == [] else name.rpartition('.')[0]` fails the first clause for a non-empty list; partitioning at the first '.' fails the last-dot clause ('.' not in q); always returning the name fails it for 'a.b'. Checked on 3.15.2: parent of a spec with submodule_search_locations ['x'] or a tuple is its name; 'a.b.c' gives 'a.b', 'abc' gives ''." },
  { id := "importsys-object-name", pyFile := "Lib/importlib/_bootstrap.py"
    pyFns := ["_object_name"]
    statement := "For any object and attribute behaviour: _object_name(obj) is obj.__qualname__ when it can be read, type(obj).__qualname__ when reading it raises AttributeError, and any other exception propagates."
    source := "Lib/importlib/_bootstrap.py:23-27"
    status := .proven, prop := ``Spec.ObjectNameRules, thm := some ``Spec.objectNameRules_proven
    notes := "Wrong-function test: always returning type(obj).__qualname__ fails the first clause; catching every exception fails the third. Difftest objname on 3.15.2 (None, ints, strs, lists, Boom, WEq, SimpleNamespace with a __qualname__ attribute)." },
  { id := "importsys-verbose-message", pyFile := "Lib/importlib/_bootstrap.py"
    pyFns := ["_verbose_message"]
    statement := "For a str message, any verbose/verbosity ints, any str.format outcome and any sys.stderr.write: below the level nothing is formatted or written; otherwise the template (the message, with '# ' in front unless it starts with '#' or 'import ') is formatted, a format error propagating with nothing written, then the text and '\\n' are written by two write calls, a failing write ending it."
    source := "Lib/importlib/_bootstrap.py:494-499"
    status := .proven, prop := ``Spec.VerboseMessageRules, thm := some ``Spec.verboseMessageRules_proven
    notes := "Scope: message is a str (every caller passes a literal). Wrong-function test: formatting before the prefix check (template '{}' with argument '#a' must print '# #a'), '>' for '>=', or one write of text + '\\n' fails. Difftest verbose on 3.15.2 with a fake sys (flags.verbose, a stderr whose write can raise) and templates with '{}' (IndexError when arguments run out)." },
  { id := "importsys-spec-eq", pyFile := "Lib/importlib/_bootstrap.py"
    pyFns := ["ModuleSpec.__eq__"]
    statement := "For any object type, ==, bool(), attributes of other and outcome of the cached property, at each of the six comparisons (name, loader, origin, submodule_search_locations, cached, has_location, in that order) once the earlier ones are true: other's attribute raising, == raising, or bool() of a non-last result raising gives NotImplemented for an AttributeError and propagates otherwise; a false result is returned as is (later attributes, self.cached included, never read); the last comparison's value is returned as is; self.cached raising after four true comparisons ends it the same way."
    source := "Lib/importlib/_bootstrap.py:604-623"
    status := .proven, prop := ``Spec.SpecEqRules, thm := some ``Spec.specEqRules_proven
    notes := "Wrong-function test: `return True`, a version comparing only names, one comparing only name, cached and has_location (a false loader/origin/smsl comparison must be the result), one comparing the fields in another order, one reading has_location first, or one turning every exception into NotImplemented fails. Smoke-tested on 3.15.2; difftest speceq (WEq operands returning Boom/1/0/[] or raising AttributeError/ValueError, SimpleNamespace others with missing attributes, non-str origins whose cached property raises)." },
  { id := "importsys-module-repr", pyFile := "Lib/importlib/_bootstrap.py"
    pyFns := ["_module_repr", "_module_repr_from_spec"]
    statement := "For any module once __loader__ and __spec__ read: a truthy __spec__ gives _module_repr_from_spec(spec); otherwise <module NAME from FILE>, <module NAME (LOADER)> or <module NAME>, with '?' for a missing name; _module_repr_from_spec gives <module N>, <module N (namespace) from [PATHS]>, <module N (LOADER)>, <module N from ORIGIN> or <module NAME (ORIGIN)> by origin, loader and has_location."
    source := "reference 5.6 Module reprs; Lib/importlib/_bootstrap.py:526-544, 796-814"
    status := .proven, prop := ``Spec.ModuleReprRules, thm := some ``Spec.moduleReprRules_proven },
  { id := "importsys-module-repr-fallback", pyFile := "Lib/importlib/_bootstrap.py"
    pyFns := ["_module_repr", "_module_repr_from_spec"]
    statement := "When generating a module repr from its __spec__ fails, _module_repr still returns a default repr built from the module's attributes."
    source := "reference 5.6: If that fails or there is no spec, the import system will craft a default repr"
    status := .refuted, prop := ``Spec.ModuleReprFallback, thm := some ``Spec.moduleReprFallback_refuted
    bug := some "importsys-module-repr-no-fallback"
    notes := "m.__spec__ = object(): repr(m) raises AttributeError: 'object' object has no attribute 'name'." },
  { id := "importsys-builtin-importer", pyFile := "Lib/importlib/_bootstrap.py"
    pyFns := ["BuiltinImporter.find_spec", "BuiltinImporter.create_module", "BuiltinImporter.get_code", "BuiltinImporter.get_source", "BuiltinImporter.is_package", "_requires_builtin"]
    statement := "For any object x and any reflected __eq__: x in sys.builtin_module_names compares a str by value and any other object item by item through item == x (str.__eq__ gives NotImplemented, so x.__eq__(item) and bool() of its result decide), the first true item answering True, an exception before it propagating, all false giving False. BuiltinImporter.find_spec raises TypeError from _imp.is_builtin for a non-str, gives None for a non-built-in name and ModuleSpec(x, BuiltinImporter, origin='built-in') for a built-in (through spec_from_loader); get_code/get_source/is_package (through _requires_builtin) give None/None/False for a member, ImportError(repr(x) + ' is not a built-in module', name=x) for a non-member, whose name attribute is the object x itself (a non-str x included), and the membership test's exception; create_module does the same with spec.name and calls _imp.create_builtin only for a member."
    source := "Lib/importlib/_bootstrap.py:502-510, 892-939; Objects/tupleobject.c (tuplecontains); Objects/exceptions.c:1804-1827 (ImportError_init stores name as given)"
    status := .proven, prop := ``Spec.BuiltinImporterRules, thm := some ``Spec.builtinImporterRules_proven
    notes := "The ImportError these methods raise is Spec.Raised.importError msg obj, carrying the name object of any type (Exc.name is an Option String). Hypotheses: bool(False) is False, bool('built-in') is True, 'built-in' and None are what isNone says, BuiltinImporter.is_package exists; a str subclass overriding __eq__ is out of scope; getattr is a function of the object, so create_module's three reads of spec.name agree (smoke-tested on 3.15.2: a property counting reads sees 3). Wrong-function test: name=x if isinstance(x, str) else None fails the non-str clause; treating every non-str as absent fails the reflected-true clause; checking only the first item fails the prefix clause. Smoke-tested on 3.15.2: get_code/get_source/is_package of an object whose __eq__ is False raise ImportError with e.name is the object. Difftest builtin compares e.name. BuiltinImporter.exec_module (a call to _imp.exec_builtin) is not modelled." },
  { id := "importsys-spec-from-loader", pyFile := "Lib/importlib/_bootstrap.py"
    pyFns := ["spec_from_loader"]
    statement := "For any name, loader, origin and is_package objects, any spec_from_file_location and any loader.is_package: origin None is replaced by getattr(loader, '_ORIGIN', None) (another exception propagates); a false origin with a get_filename attribute gives NotImplementedError without _bootstrap_external, else spec_from_file_location(name, loader=loader) for is_package None or with submodule_search_locations [] / None by bool(is_package); otherwise ModuleSpec(name, loader, origin=o, is_package=p) with p = is_package unless None, else False without loader.is_package, else loader.is_package(name), None when that raises ImportError, other exceptions propagating; bool() and hasattr exceptions propagate at each step."
    source := "Lib/importlib/_bootstrap.py:646-672"
    status := .proven, prop := ``Spec.SpecFromLoaderRules, thm := some ``Spec.specFromLoaderRules_proven
    notes := "except ImportError catches ImportError, ModuleNotFoundError and ImportCycleError (built-in subclasses); a user subclass is out of scope. Wrong-function test: `origin is None` for `not origin` fails the get_filename clause with origin '', catching every exception of is_package fails the last clause, skipping the _ORIGIN lookup fails the sflOrigin clauses for a loader with _ORIGIN. Difftest sfl on 3.15.2 with a fake _bootstrap_external (or None) and loaders with _ORIGIN, get_filename, is_package returning or raising (ImportError, ModuleNotFoundError, ValueError) and a raising __getattr__." },
  { id := "importsys-is-initializing", pyFile := "Lib/importlib/_bootstrap.py"
    pyFns := ["_is_initializing", "_PyModuleSpec_IsInitializing"]
    statement := "For any module object and attribute behaviour: _is_initializing(m) returns m.__spec__._initializing as is (any object, not converted to bool), False when __spec__ is missing or _initializing raises AttributeError, and propagates any other exception of either lookup; bool() of that result equals C's _PyModuleSpec_IsInitializing on the module's __spec__ (GetOptionalAttr then PyObject_IsTrue), exceptions included."
    source := "twin agreement; Lib/importlib/_bootstrap.py:1274-1275, 1290-1299; Objects/moduleobject.c:1178-1190; Python/import.c:322-326"
    status := .proven, prop := ``Spec.IsInitializingRules, thm := some ``Spec.isInitializingRules_proven
    notes := "Twin hypotheses: None._initializing is an AttributeError, bool(False) is False. Wrong-function test: returning bool(v) fails the as-is clause for a non-bool _initializing (smoke-tested on 3.15.2: _initializing='yes' gives 'yes'); catching every exception fails the propagation clauses. Difftest isinit on 3.15.2 (modules with a raising __getattr__, SimpleNamespace and module specs with any _initializing)." },
  { id := "importsys-new-module", pyFile := "Lib/importlib/_bootstrap.py"
    pyFns := ["_new_module", "FrozenImporter.create_module"]
    statement := "For any object: _new_module(name) raises TypeError('module() argument 'name' must be str, not T') for a non-str and otherwise gives a module whose __dict__ is __name__, __doc__, __package__, __loader__, __spec__ in that order (name, then None); FrozenImporter.create_module(spec) builds _new_module(spec.name), then reads spec.loader_state.filename: an AttributeError from either lookup gives the bare module, another exception propagates, and a filename sets __file__ (added last) exactly when bool() of it is true, bool()'s exception propagating."
    source := "Lib/importlib/_bootstrap.py:48-49, 1077-1088; Objects/clinic/moduleobject.c.h:46-47; Objects/moduleobject.c:147-169"
    status := .proven, prop := ``Spec.NewModuleRules, thm := some ``Spec.newModuleRules_proven
    notes := "Wrong-function test: setting __file__ for a false filename, catching every exception of the loader_state lookup, or a dict without __doc__ fails. Smoke-tested and difftest newmod on 3.15.2 (non-str names, missing or raising loader_state, false filenames)." },
  { id := "importsys-resolve-filename", pyFile := "Lib/importlib/_bootstrap.py"
    pyFns := ["FrozenImporter._resolve_filename"]
    statement := "For every fullname (str or None), alias (str or None), ispkg, sys._stdlib_dir (str, None or missing), platform and cached _SEP: (None, None) with _SEP untouched when fullname or _stdlib_dir is empty or None; otherwise _SEP is the cached one or '\\' on win32 and '/' elsewhere and is cached; with fullname == alias a package gives (stdlib/rel/__init__.py, stdlib/rel) and a module (stdlib/rel.py, None), rel being fullname with '.' replaced by _SEP; for another alias a '<'-prefixed name drops the '<' and resolves to an __init__.py file (a non-package gets '.__init__' appended, no pkgdir), any other name resolves as a module."
    source := "Lib/importlib/_bootstrap.py:1022-1045"
    status := .proven, prop := ``Spec.ResolveFilenameRules, thm := some ``Spec.resolveFilenameRules_proven
    notes := "Scope: the argument types its callers pass (fullname is _imp.find_frozen's origname, a str or None; alias a str or None; ispkg a bool). Wrong-function test: ignoring the '<' prefix, keeping ispkg for a different alias, or not caching _SEP fails. Difftest resolvefn on 3.15.2 with a fake sys (_stdlib_dir, platform) and _SEP set or deleted." },
  { id := "importsys-frozen-methods", pyFile := "Lib/importlib/_bootstrap.py"
    pyFns := ["FrozenImporter.get_code", "FrozenImporter.is_package"]
    statement := "For any object x and any _imp.is_frozen answer: FrozenImporter.get_code and is_package raise _imp.is_frozen's TypeError for a non-str, ImportError(repr(x) + ' is not a frozen module', name=x) for a str that is not frozen, both without calling _imp, and otherwise give the outcome of _imp.get_frozen_object(x) / _imp.is_frozen_package(x)."
    source := "Lib/importlib/_bootstrap.py:513-521, 1097-1113"
    status := .proven, prop := ``Spec.FrozenMethodsRules, thm := some ``Spec.frozenMethodsRules_proven
    notes := "The _imp calls are callbacks (C functions). Wrong-function test: calling _imp before the frozen check fails the not-frozen clause. Difftest frozmeth on 3.15.2." },
  { id := "importsys-lock-repr", pyFile := "Lib/importlib/_bootstrap.py"
    pyFns := ["_ModuleLock.__repr__", "_DummyModuleLock.__repr__"]
    statement := "For any name object and id: repr(_ModuleLock(name)) is '_ModuleLock(' + repr(name) + ') at ' + str(id(lock)), and likewise _DummyModuleLock; repr(name)'s exception propagates."
    source := "Lib/importlib/_bootstrap.py:388-389, 409-410"
    status := .proven, prop := ``Spec.LockReprRules, thm := some ``Spec.lockReprRules_proven
    notes := "id(self) is a parameter. Wrong-function test: str(name) for repr(name) fails for a str name. Difftest lockrepr on 3.15.2 (the id replaced by 0 on both sides; Boom names raise)." },
  { id := "importsys-requires-frozen", pyFile := "Lib/importlib/_bootstrap.py"
    pyFns := ["_requires_frozen", "FrozenImporter.get_source"]
    statement := "For any object x: FrozenImporter.get_source raises TypeError from _imp.is_frozen for a non-str (unlike _requires_builtin), ImportError(repr(x) + ' is not a frozen module', name=x) for a str that is not frozen, and returns None for a frozen name."
    source := "Lib/importlib/_bootstrap.py:513-521, 1103-1107"
    notes := "The ImportError carries name as the object (Spec.Raised.importError)."
    status := .proven, prop := ``Spec.RequiresFrozenRules, thm := some ``Spec.requiresFrozenRules_proven },
  { id := "importsys-pyc-uint", pyFile := "Lib/importlib/_bootstrap_external.py"
    pyFns := ["_pack_uint32", "_unpack_uint32", "_unpack_uint64", "_unpack_uint16"]
    statement := "For every int n, _unpack_uint32(_pack_uint32(n)) == n & 0xFFFFFFFF and int()'s exception propagates; for every 4-byte d, _pack_uint32(_unpack_uint32(d)) == d; each unpacker raises AssertionError for a wrong length and reads little-endian (64 = 32 + 2**32*32, 32 = 16 + 2**16*16), below 2**(8k)."
    source := "round trip; Lib/importlib/_bootstrap_external.py:79-97"
    status := .proven, prop := ``Pyc.PycUint, thm := some ``Pyc.pycUint_proven },
  { id := "importsys-pyc-timestamp", pyFile := "Lib/importlib/_bootstrap_external.py"
    pyFns := ["_code_to_timestamp_pyc", "_classify_pyc", "_validate_timestamp_pyc"]
    statement := "For every int mtime, source_size and body, _code_to_timestamp_pyc writes MAGIC, zero flags, mtime and source_size mod 2**32 and the body; _classify_pyc gives flags 0 for it; _validate_timestamp_pyc accepts exactly matching mtime and (None or matching) size mod 2**32, else ImportError('bytecode is stale for NAME'); fewer than 12 bytes is AssertionError, non-int mtime TypeError; _classify_pyc checks magic, then length (EOFError below 16), then flags."
    source := "PEP 552 round trip; Lib/importlib/_bootstrap_external.py:413-471, 511-518"
    status := .proven, prop := ``Pyc.PycTimestamp, thm := some ``Pyc.pycTimestamp_proven },
  { id := "importsys-pyc-hash", pyFile := "Lib/importlib/_bootstrap_external.py"
    pyFns := ["_code_to_hash_pyc", "_validate_hash_pyc", "_classify_pyc"]
    statement := "For every int checked, 8-byte hash and body, _code_to_hash_pyc writes MAGIC, flags (1 | checked << 1) & 0xFFFFFFFF, the hash and body; _classify_pyc returns those flags when they fit in two bits and raises ImportError('invalid flags F in NAME') otherwise; _validate_hash_pyc accepts exactly the recorded hash; a non-8-byte hash is AssertionError and a non-int checked TypeError before anything is written."
    source := "PEP 552 round trip; Lib/importlib/_bootstrap_external.py:474-495, 521-529"
    status := .proven, prop := ``Pyc.PycHash, thm := some ``Pyc.pycHash_proven },
  { id := "importsys-compile-bytecode", pyFile := "Lib/importlib/_bootstrap_external.py"
    pyFns := ["_compile_bytecode"]
    statement := "For every outcome of marshal.loads(data): its exception propagates; a code object is returned with co_filename replaced by source_path when given; any other object raises ImportError('Non-code object in BYTECODE_PATH', name=name)."
    source := "Lib/importlib/_bootstrap_external.py:498-508"
    status := .proven, prop := ``Pyc.CompileBytecode, thm := some ``Pyc.compileBytecode_proven
    notes := "_imp._fix_co_filename is modelled as replacing co_filename." },
  { id := "importsys-cache-from-source", pyFile := "Lib/importlib/_bootstrap_external.py"
    pyFns := ["cache_from_source"]
    statement := "For every interpreter state (cache_tag, sys.flags.optimize, sys.pycache_prefix, cwd), path and optimization: bytes and non-path arguments fail first (the TypeError has the type's name, cut after the last whole character within 200 bytes), then NotImplementedError for a None cache_tag, then str(optimization)'s exception, then ValueError('O is not alphanumeric'); otherwise the name is (base or rest) + sep + tag [+ '.opt-' + O] + '.pyc' joined to head/__pycache__, or under the prefix with abspath(head) stripped of its drive and leading '/'."
    source := "PEP 3147, PEP 488; Lib/importlib/_bootstrap_external.py:239-296"
    status := .proven, prop := ``CachePath.CacheFromSourceRules, thm := some ``CachePath.cacheFromSourceRules_proven
    notes := "POSIX (path_separators '/'). _path_split, _path_join and _path_abspath are mirrored but stated through, not characterized." },
  { id := "importsys-source-from-cache", pyFile := "Lib/importlib/_bootstrap_external.py"
    pyFns := ["source_from_cache"]
    statement := "For every interpreter state and path: NotImplementedError for a None cache_tag before the path is read, then bytes/non-path errors; a head under the pycache prefix loses the prefix, else it must end in __pycache__ (ValueError '__pycache__ not bottom-level directory in PATH'); then the dot count must be 2 or 3, a 3-dot name needs 'opt-' then an alnum level, each with its own ValueError, and the result is directory + name.partition('.')[0] + '.py'."
    source := "Lib/importlib/_bootstrap_external.py:299-336"
    status := .proven, prop := ``CachePath.SourceFromCacheRules, thm := some ``CachePath.sourceFromCacheRules_proven
    notes := "POSIX." },
  { id := "importsys-cache-fspath-pathlike", pyFile := "Lib/importlib/_bootstrap_external.py"
    pyFns := ["cache_from_source", "source_from_cache"]
    statement := "For a path argument that is an os.PathLike of class P: cache_from_source calls __fspath__ first and propagates its exception, raises TypeError('expected P.__fspath__() to return str or bytes, not T') for any other result type, P and T the names of the types after their last dot (a class can be named 'a.b'), cut after the last whole character within 200 bytes, and otherwise behaves exactly as if the str or bytes result had been passed; source_from_cache does the same after its cache_tag is None check (NotImplementedError before __fspath__ is called)."
    source := "Lib/importlib/_bootstrap_external.py:253-254, 308-310; Modules/posixmodule.c:17371-17406"
    status := .proven, prop := ``CachePath.FspathPathlike, thm := some ``CachePath.fspathPathlike_proven
    notes := "Difftest generates PathLike objects whose __fspath__ returns a str path, bytes, an int or raises ValueError. Wrong-function test: treating P as an unconvertible object, swallowing the __fspath__ exception, or calling __fspath__ before the tag check fails." },
  { id := "importsys-get-sourcefile", pyFile := "Lib/importlib/_bootstrap_external.py"
    pyFns := ["_get_sourcefile"]
    statement := "For every interpreter state, _path_isfile oracle and str path: '' gives None; no stem or an extension whose lowered [-3:-1] is not 'py' returns the path; otherwise source_from_cache(path), or path[:-1] when it raises NotImplementedError or ValueError (other exceptions propagate), is returned if _path_isfile says so, else the bytecode path."
    source := "Lib/importlib/_bootstrap_external.py:339-355"
    status := .proven, prop := ``CachePath.GetSourcefileRules, thm := some ``CachePath.getSourcefileRules_proven },
  { id := "importsys-get-cached", pyFile := "Lib/importlib/_bootstrap_external.py"
    pyFns := ["_get_cached", "ModuleSpec.cached"]
    statement := "_get_cached: a .py name gives cache_from_source(name) with NotImplementedError mapped to None and other exceptions propagating, a .pyc name is returned, anything else gives None. The ModuleSpec.cached getter returns a set _cached (any object but None) unchanged; else with _set_fileattr and an origin that is not None it computes, stores and returns _get_cached(origin): for a non-str origin, origin.endswith(('.py',)) then origin.endswith(('.pyc',)) run on the object (their exception, or that of bool() of their result, propagates; bytes raises TypeError, an object without the method AttributeError), a source suffix gives cache_from_source(origin) (NotImplementedError giving None), a bytecode suffix gives the origin object itself; otherwise None, not stored."
    source := "Lib/importlib/_bootstrap_external.py:358-367, Lib/importlib/_bootstrap.py:616-627"
    status := .proven, prop := ``CachePath.GetCachedRules, thm := some ``CachePath.getCachedRules_proven
    notes := "POSIX suffix lists; the cached setter is the plain store at :626-627; a str subclass origin is out of scope. Wrong-function test: making every non-str origin an AttributeError fails the endswith-true clauses; returning None for a bytecode-suffixed object fails the .origin clause; recomputing when _cached is set fails the first getter clause. Checked on 3.15.2: bytes origin gives TypeError 'a bytes-like object is required, not 'str'', an object whose endswith answers only ('.pyc',) is returned as cached and stored. Difftest speccached covers bytes, int, endswith objects (with and without __fspath__, raising, returning Boom()) and non-str cached values." },
  { id := "importsys-cache-roundtrip", pyFile := "Lib/importlib/_bootstrap_external.py"
    pyFns := ["cache_from_source", "source_from_cache", "_path_split", "_path_join"]
    statement := "With the default tag, no pycache_prefix and -O0, source_from_cache(cache_from_source(D + '/' + S + '.py')) == D + '/' + S + '.py' for every directory D and non-empty dot-free stem S."
    source := "PEP 3147; importlib.util.source_from_cache docs"
    status := .refuted, prop := ``CachePath.CacheRoundtrip, thm := some ``CachePath.cacheRoundtrip_refuted
    bug := some "importsys-cache-from-source-root-dir"
    notes := "/b.py: cache_from_source gives '__pycache__/b.cpython-315.pyc' (relative), source_from_cache gives 'b.py'." },
  { id := "importsys-cache-roundtrip-dotted", pyFile := "Lib/importlib/_bootstrap_external.py"
    pyFns := ["cache_from_source", "source_from_cache"]
    statement := "With the default tag, no pycache_prefix and -O0, the round trip holds for a non-empty directory and any non-empty stem without '/', dotted stems included (cache_from_source accepts them since bpo-22966)."
    source := "PEP 3147; importlib.util.source_from_cache docs"
    status := .refuted, prop := ``CachePath.CacheRoundtripDotted, thm := some ``CachePath.cacheRoundtripDotted_refuted
    bug := some "importsys-source-from-cache-dotted-stem"
    notes := "d/a.b.py: source_from_cache raises ValueError(\"optimization portion of filename does not start with 'opt-'\")." },
  { id := "importsys-weak-value-dict", pyFile := "Lib/importlib/_bootstrap.py"
    pyFns := ["_WeakValueDictionary.__init__", "_WeakValueDictionary.clear",
      "_WeakValueDictionary._commit_removals", "_WeakValueDictionary.get",
      "_WeakValueDictionary.setdefault"]
    statement := "For any key type and any liveness of the values: __init__ and clear leave an empty dictionary; _commit_removals empties _pending_removals and removes exactly the pending keys whose weak reference is dead; get(k) returns the live referent of k's weak reference or the default; setdefault returns a live referent without any change, otherwise commits pending removals and stores a weak reference to the default (TypeError for one without weak references, after the commit); and every dead entry's key is pending, an invariant that every method, the KeyedRef.remove callback of a dying value and changes of _iterating/_pending_removals preserve, so no dead entry survives get or _commit_removals."
    source := "weakref.WeakValueDictionary semantics; Lib/importlib/_bootstrap.py:61-135, Modules/_weakref.c:55-63"
    status := .proven, prop := ``Locks.WeakValueDictRules, thm := some ``Locks.weakValueDictRules_proven
    notes := "Scope: a live object is the value of at most one key (true of _blocking_on), so the order of weakref callbacks of one object does not show. Wrong-function test: a get that does not commit leaves dead entries, a remove callback that neither queues nor deletes breaks the invariant, a setdefault that overwrites a live value fails the third clause. Difftest wvd: scripts of mk/del/setdefault/get/clear/commit/_iterating/_pending_removals on a real _WeakValueDictionary." },
  { id := "importsys-module-lock-acquire", pyFile := "Lib/importlib/_bootstrap.py"
    pyFns := ["_ModuleLock.acquire", "_ModuleLock.has_deadlock", "_BlockingOnManager.__init__",
      "_BlockingOnManager.__enter__"]
    statement := "One thread, any state whose _blocking_on values are existing lists: acquire() takes a lock with an empty count or owned by this thread (owner = me, one more level, returns True, no other lock changed); for a lock another thread holds it first registers this thread as waiting for it (_blocking_on.get(me) is a live list containing the lock), then raises _DeadlockError('deadlock detected by ' + repr(lock)) with every lock unchanged if the search on that graph answers True, in which case this thread is reachable from the lock's owner (never a spurious error), or takes wakeup if free, counts a waiter and blocks if it answers False; has_deadlock() is True for a lock this thread owns."
    source := "_ModuleLock.acquire docstring; Lib/importlib/_bootstrap.py:155-175, 183-223, 288-370"
    status := .proven, prop := ``Locks.ModuleLockAcquire, thm := some ``Locks.moduleLockAcquire_proven
    notes := "A blocking wait is the model outcome `blocked` (the loop's later turns need another thread). The detector's recursion bound is proven sufficient and its answer pinned in importsys-has-deadlock; the _blocking_on cleanup on exit is importsys-module-lock-acquire-exit. Difftest locks: scripts of get/new/acquire/release/drop/fabricated owners and waiting lists/_lock_unlock_module/_ModuleLockManager on the real classes, with a wakeup lock that reports a block instead of hanging." },
  { id := "importsys-module-lock-release", pyFile := "Lib/importlib/_bootstrap.py"
    pyFns := ["_ModuleLock.release", "_ModuleLock.locked"]
    statement := "In every state of the lock: a thread that does not own it gets RuntimeError('cannot release un-acquired lock') and nothing changes; an owner with an empty count fails the assert; otherwise one level is released, and the last level clears owner and wakes one waiter by releasing wakeup, whose RuntimeError('release unlocked lock') propagates with the lock already updated when wakeup was free."
    source := "Lib/importlib/_bootstrap.py:372-386"
    status := .proven, prop := ``Locks.ModuleLockRelease, thm := some ``Locks.moduleLockRelease_proven },
  { id := "importsys-module-lock-registry", pyFile := "Lib/importlib/_bootstrap.py"
    pyFns := ["_get_module_lock", "_lock_unlock_module", "_ModuleLock.__init__",
      "_ModuleLockManager.__init__", "_ModuleLockManager.__enter__", "_ModuleLockManager.__exit__"]
    statement := "_get_module_lock(name) returns the live lock registered under name (only its reference count grows), else registers a new unowned, empty _ModuleLock(name) under name with the other names untouched, leaving the import lock as found; its weakref callback deletes _module_locks[name] only while it is still that lock's reference (bpo-31070); _lock_unlock_module and `with _ModuleLockManager(name): pass` re-entered by the thread holding the lock return normally and leave owner and count; _lock_unlock_module swallows the _DeadlockError of a lock whose owner chain reaches this thread, leaving the lock unchanged."
    source := "Lib/importlib/_bootstrap.py:413-480; _lock_unlock_module docstring"
    status := .proven, prop := ``Locks.ModuleLockRegistry, thm := some ``Locks.moduleLockRegistry_proven
    notes := "Object lifetime follows reference counting (a lock dies with its last reference, running cb); `_thread` is set, so _DummyModuleLock is not made here." },
  { id := "importsys-dummy-import-lock", pyFile := "Lib/importlib/_bootstrap.py"
    pyFns := ["_DummyModuleLock.__init__", "_DummyModuleLock.acquire", "_DummyModuleLock.release",
      "_ImportLockContext.__enter__", "_ImportLockContext.__exit__"]
    statement := "_DummyModuleLock: from a new lock k acquires then k releases succeed and one more release raises RuntimeError('cannot release un-acquired lock'); acquire adds one and returns True, release subtracts one unless the count is 0, for any count (negative ones too). _ImportLockContext: __enter__ takes the import lock one level deeper, __exit__ (any arguments) releases one level or raises RuntimeError('not holding the import lock') when this thread holds none."
    source := "Lib/importlib/_bootstrap.py:392-410, 1116-1128; Python/import.c:5014-5042"
    status := .proven, prop := ``Locks.DummyAndImportLock, thm := some ``Locks.dummyAndImportLock_proven },
  { id := "importsys-keyedref-remove", pyFile := "Lib/importlib/_bootstrap.py"
    pyFns := ["_WeakValueDictionary.__init__"]
    statement := "The KeyedRef.remove callback defined in _WeakValueDictionary.__init__, run when a value dies: while _iterating it appends the keys whose entry was that value to _pending_removals and leaves data alone; otherwise it leaves _pending_removals alone, deletes every key whose entry was the dead value and leaves every other key's entry; __init__ leaves _iterating false."
    source := "Lib/importlib/_bootstrap.py:64-99, Modules/_weakref.c:55-63"
    status := .proven, prop := ``Locks.KeyedRefRemove, thm := some ``Locks.keyedRefRemove_proven
    notes := "Wrong-function test: a callback that always queues leaves the dead key in data (third clause); one that always deletes changes data while iterating (first clause). Smoke-tested on 3.15.2 with _iterating set and empty." },
  { id := "importsys-blocking-on-manager", pyFile := "Lib/importlib/_bootstrap.py"
    pyFns := ["_BlockingOnManager.__init__", "_BlockingOnManager.__enter__", "_BlockingOnManager.__exit__"]
    statement := "__enter__ (setdefault then append): a thread that already has a live waiting list gets that same list back, its earlier locks kept and the lock appended, _blocking_on and the other lists unchanged; otherwise a new list holding just the lock becomes its entry, the other lists are unchanged and every other thread's _blocking_on.get(t) is as it was. __exit__ removes the first occurrence of the lock, or raises ValueError('list.remove(x): x not in list') changing nothing."
    source := "Lib/importlib/_bootstrap.py:155-175"
    status := .proven, prop := ``Locks.BlockingOnManagerRules, thm := some ``Locks.blockingOnManagerRules_proven
    notes := "Wrong-function test: replacing an existing list by _List([lock]) or appending twice fails the first clause; replacing the whole dict by {tid: KeyedRef(new)} when the thread has no live list fails the second (another thread's live entry must stay); a no-op or remove-all __exit__ fails the third." },
  { id := "importsys-has-deadlock", pyFile := "Lib/importlib/_bootstrap.py"
    pyFns := ["_ModuleLock.has_deadlock"]
    statement := "has_deadlock() is True for a lock this thread owns; otherwise it commits _blocking_on's pending removals and always returns (the search needs at most as many levels as _blocking_on has entries + 1, inside the model's bound) the answer of _has_deadlocked(me, seen_ids=set(), candidate_ids=[owner]) on that graph: True only if this thread is reachable from the owner along waits-for-a-lock-owned-by edges, and True whenever it is reachable along a chain of threads each waiting for one lock."
    source := "Lib/importlib/_bootstrap.py:183-223, 288-302"
    status := .proven, prop := ``Locks.HasDeadlockRules, thm := some ``Locks.hasDeadlockRules_proven
    notes := "General completeness is false (bpo-38091 return False on a seen thread): entry importsys-deadlock-complete. Wrong-function test: `owner == me` fails chain completeness (owner waits for one lock that this thread owns), a fuel error fails the termination clause." },
  { id := "importsys-module-lock-acquire-exit", pyFile := "Lib/importlib/_bootstrap.py"
    pyFns := ["_ModuleLock.acquire", "_ModuleLock.locked", "_BlockingOnManager.__exit__"]
    statement := "Whenever acquire() returns or raises, this thread's _blocking_on entry is as before the call: a list it already had is live again with the lock's first occurrence removed, a list made for the call is freed and the thread has no live entry; while it blocks its live entry lists the lock; a lock with an empty count or owned by this thread is taken and locked() is then True."
    source := "Lib/importlib/_bootstrap.py:155-175, 304-370, 385-386"
    status := .proven, prop := ``Locks.ModuleLockAcquireExit, thm := some ``Locks.moduleLockAcquireExit_proven
    notes := "With importsys-module-lock-acquire (owner/count, the exact _DeadlockError, wakeup/waiters) and importsys-module-lock-release (locked() = count != 0 in every state). Wrong-function test: an acquire without the `with` exit leaves the lock in the list. Smoke-tested on 3.15.2 (re-entrant list kept and restored, fresh list gone)." },
  { id := "importsys-module-lock-manager", pyFile := "Lib/importlib/_bootstrap.py"
    pyFns := ["_ModuleLockManager.__init__", "_ModuleLockManager.__enter__", "_ModuleLockManager.__exit__",
      "_lock_unlock_module"]
    statement := "For L the lock _get_module_lock(name) returns: when L is free or this thread's, the body of `with _ModuleLockManager(name)` runs with L owned by this thread one level deeper, and for every body that returns or raises the statement's outcome is the body's (an exception passes through) with L as release() leaves it, or release()'s exception; _lock_unlock_module likewise acquires then releases. When another thread holds L: on a True deadlock search the with statement raises _DeadlockError without running the body, L unchanged; on False both the with statement and _lock_unlock_module wait, having taken wakeup and counted a waiter."
    source := "Lib/importlib/_bootstrap.py:413-424, 466-480; _lock_unlock_module docstring"
    status := .proven, prop := ``Locks.ModuleLockManagerRules, thm := some ``Locks.moduleLockManagerRules_proven
    notes := "Wrong-function test: no-op __enter__ runs the body on an unowned lock, no-op __exit__ leaves the lock owned, a swallowing __exit__ turns the body's exception into a return, `def _lock_unlock_module(name): pass` returns instead of waiting for another thread's lock." },
  { id := "importsys-wrap", pyFile := "Lib/importlib/_bootstrap.py"
    pyFns := ["_wrap"]
    statement := "For any old object (reads may raise) and any new object (stores, __dict__ and update may raise; stores already made stay): for each of __module__, __name__, __qualname__, __doc__ in that order, old.k raising anything but AttributeError propagates, an AttributeError skips the key, otherwise new.k = old.k is stored and a raising store stops with its exception; then new.__dict__, its update and old.__dict__ are read and update(old.__dict__) is called, each exception propagating with the four stores kept; the result is None."
    source := "Lib/importlib/_bootstrap.py:40-45 (docstring: substitute for functools.update_wrapper)"
    status := .proven, prop := ``Spec.WrapRules, thm := some ``Spec.wrapRules_proven
    notes := "Generic model Spec.wrapG over a state S for new and Ops for old; getattr is a function of the object, so hasattr and the getattr that follows agree. Wrong-function test: functools.update_wrapper (also sets __wrapped__ and __type_params__) fails the four-store clause; catching every exception of a read fails the propagation clause; swallowing a store's exception fails the store clause; getattr(old, k, None) stores None for a missing key and fails the skip clause. Difftest wrap on 3.15.2: old with per-key values, AttributeError or ValueError and a raising __dict__; new an instance whose __setattr__ refuses a key, or a class (mappingproxy has no update: the four names are set, then AttributeError)." },
  { id := "importsys-builtin-exec-module", pyFile := "Lib/importlib/_bootstrap.py"
    pyFns := ["BuiltinImporter.exec_module", "_call_with_frames_removed"]
    statement := "For any _imp.exec_builtin callback: BuiltinImporter.exec_module(module) calls it once, through _call_with_frames_removed, with module itself; whatever it returns the result is None, and its exception propagates unchanged with the state it left."
    source := "Lib/importlib/_bootstrap.py:483-491, 918-921"
    status := .proven, prop := ``Spec.BuiltinExecRules, thm := some ``Spec.builtinExecRules_proven
    notes := "_imp.exec_builtin (Python/import.c) is a parameter. _call_with_frames_removed is Spec.callWFR, f(*args, **kwds) unchanged; its traceback effect (remove_importlib_frames cutting importlib frames) is outside the model, which has no tracebacks. Wrong-function test: returning exec_builtin's value (an int) fails the None clause; catching its exception fails the second. Difftest biexec on 3.15.2 with _bootstrap._imp replaced (exec_builtin returning None, 0, -1, 's' or raising)." },
  { id := "importsys-frozen-exec-module", pyFile := "Lib/importlib/_bootstrap.py"
    pyFns := ["FrozenImporter.exec_module", "_call_with_frames_removed"]
    statement := "For any module and spec objects, any _imp.get_frozen_object (the abstract frozen table) and any exec: module.__spec__ or spec.name raising propagates with nothing called; get_frozen_object is called once with spec.name itself and its exception propagates before module.__dict__ is read; then module.__dict__ raising propagates; else exec(code, module.__dict__) runs on the code object returned and its exception propagates; otherwise the result is None."
    source := "Lib/importlib/_bootstrap.py:483-491, 1090-1095"
    status := .proven, prop := ``Spec.FrozenExecRules, thm := some ``Spec.frozenExecRules_proven
    notes := "Wrong-function test: reading module.__dict__ before get_frozen_object fails the clause where both raise; returning exec's or get_frozen_object's value fails the None clause. Difftest fzexec on 3.15.2 with _bootstrap._imp.get_frozen_object replaced by a table (code setting x, code raising ValueError, code importing a missing module, missing names raising ImportError, non-str names going to the real one's TypeError), modules without __spec__ and a ModuleType subclass whose __dict__ raises." },
  { id := "importsys-frozen-find-spec", pyFile := "Lib/importlib/_bootstrap.py"
    pyFns := ["FrozenImporter.find_spec", "_call_with_frames_removed"]
    statement := "For any class cls, any frozen-module table (_imp.find_frozen, abstract) and any cls._resolve_filename: a non-str fullname raises TypeError('find_frozen() argument 1 must be str, not T'); the table's exception propagates and a name it lacks gives None; reading cls._ORIGIN raising propagates; for an entry (ispkg, origname) and a true cls._ORIGIN the result is ModuleSpec(fullname, cls, origin=cls._ORIGIN) with loader_state namespace(filename, origname) from _resolve_filename(origname, fullname, ispkg) (its exception propagating), submodule_search_locations None for a module and [pkgdir] or [] for a package as pkgdir is true or not, has_location False and cached None; bool(pkgdir) raising propagates and a true pkgdir for a module is None.insert's AttributeError."
    source := "Lib/importlib/_bootstrap.py:483-491, 1047-1075; Python/import.c:5193-5232"
    status := .proven, prop := ``Spec.FrozenFindSpecRules, thm := some ``Spec.frozenFindSpecRules_proven
    notes := "spec_from_loader is the model of importsys-spec-from-loader (Spec.specFromLoader), so a subclass with a false _ORIGIN takes its other paths (modelled, not in the theorem). The table is a parameter: assumed to return None or (data, bool, str-or-None) or raise, as Python/import.c:5193-5232 does. Wrong-function test: dropping the pkgdir insert fails the package clause, passing is_package=None fails the module clause (spec_from_loader would ask cls.is_package), catching the table's exception fails the propagation clause. Difftest fzfind on 3.15.2 with _bootstrap._imp.find_frozen and _bootstrap.sys replaced (entries with and without origname, aliases, '<' names, excluded entries, _stdlib_dir missing or empty, the _SEP cache on FrozenImporter and on a subclass with _ORIGIN = None)." },
  { id := "importsys-spec-from-module", pyFile := "Lib/importlib/_bootstrap.py"
    pyFns := ["_spec_from_module"]
    statement := "For any module object (reads may raise), loader, origin, list() and ==: a __spec__ that is not None is returned as is and another exception of its read propagates; otherwise __name__ raising propagates (AttributeError too); with a loader and no origin the spec is ModuleSpec(name, loader, origin=o) with o = loader._ORIGIN when true, else __file__, submodule_search_locations = list(__path__), cached None and _set_fileattr the object o == __file__ returned (not bool); without a loader __loader__ is used (None when missing, another exception propagating), and with no origin either its _ORIGIN is the origin (so _spec_from_module(sys) gets 'built-in'); getattr(loader, '_ORIGIN', None) raising (not AttributeError) or bool() of the origin raising propagates; an origin argument is kept even when false; a missing __file__ gives _set_fileattr False; an AttributeError from __path__ or from list() of it gives None; other exceptions of __file__, __path__, list() and == propagate."
    source := "Lib/importlib/_bootstrap.py:675-710"
    status := .proven, prop := ``Spec.SpecFromModuleRules, thm := some ``Spec.specFromModuleRules_proven
    notes := "The 3.15.2 body: __cached__ is no longer read and spec.cached is None. Hypotheses: bool(None) is False and None is None (type invariants). Wrong-function test: reading _ORIGIN only from the loader argument (ignoring module.__loader__) fails the module.__loader__ clause (origin None instead of o); getattr(loader, '_ORIGIN') without the default, or catching every exception, fails the raising clause; the 3.14.7 body (cached = module.__cached__) fails the cached clause; converting origin == location to bool fails for an __eq__ returning 1; catching only the read's AttributeError (not list()'s) fails the list clause. Smoke-tested on 3.15.2 (a W.__eq__ returning [1] is stored as _set_fileattr; a module with __spec__ None and __loader__ BuiltinImporter gets origin 'built-in'; a raising _ORIGIN property and a raising __bool__ propagate). Difftest sfm on 3.15.2: modules with a raising __getattr__, missing or None __spec__ and __name__, loaders with and without _ORIGIN (true, false, Boom), __file__ WEq objects, __path__ a list, a str, None, int, Boom, an iterable whose __iter__ raises AttributeError." },
  { id := "importsys-handle-fromlist-gen", pyFile := "Lib/importlib/_bootstrap.py"
    pyFns := ["_handle_fromlist", "_call_with_frames_removed"]
    statement := "For any module (attributes may change as imports bind submodules), any iterable from-list and __all__ (iter and next may raise and may be changed by an import), any import_ callback and any sys.modules: iter(fromlist) or next() raising propagates with earlier effects kept and an exhausted loop returns module itself; a non-str item raises TypeError naming ``from list'' or, recursive, module.__name__ + '.__all__' (that read and + propagating their exceptions); '*' when not recursive propagates hasattr's non-AttributeError exception, is passed over without __all__, and otherwise reads __all__ again, iterates it (iter's TypeError for None propagates) and handles its items with recursive=True; recursive '*' is passed over; another str x is passed over when hasattr(module, x), its non-AttributeError exception propagates, otherwise import_(f'{module.__name__}.{x}') is called with that exact name through _call_with_frames_removed, and its exception propagates except a ModuleNotFoundError whose name is that submodule while sys.modules.get of it, read after the import, is absent or not None."
    source := "Lib/importlib/_bootstrap.py:483-491, 1392-1426; reference 5.4.2 (from package import *)"
    status := .proven, prop := ``Spec.HandleFromlistRules, thm := some ``Spec.handleFromlistRules_proven
    notes := "Generic model Spec.handleFromlistG over a state with fallible iteration (FlOps.iter and next), replacing the heap model's Option (List Val) __all__ (review: a non-iterable or raising __all__ could not be expressed). Scope: exc.name is a str or None (Exc.name); a str subclass overriding __eq__ and a ModuleNotFoundError subclass are out of scope. Wrong-function test: swallowing every ModuleNotFoundError fails the not-swallowed clause; importing an attribute the module has fails the hasattr clause; reading sys.modules before the import fails for an import that stores None; a plain-list model cannot state the next()-raises clause. Difftest hfl2 on 3.15.2: from-lists and __all__ as lists, iterators raising at any index, None and int; imports binding the attribute, raising ModuleNotFoundError for the name, another name, after storing None in sys.modules, ValueError, and appending to the from-list being iterated; module __name__ int or None; a module __getattr__ raising." },
  { id := "importsys-fix-up-module", pyFile := "Lib/importlib/_bootstrap.py"
    pyFns := ["FrozenImporter._fix_up_module"]
    statement := "For any module and spec (reads, stores, vars(), list methods and == fallible and stateful), any frozen table (_imp.is_frozen_package, abstract) and any cls._resolve_filename: __spec__ or loader_state raising propagates unchanged; a fresh module (loader_state None) has __origname__ popped first, a false one raising AssertionError('see PyImport_ImportFrozenModuleObject()') after the pop, and a table answer differing from hasattr(module, '__path__') raising AssertionError(str(ispkg)); a fresh non-package gets loader_state namespace(filename, origname) from _resolve_filename(origname, spec.name, False) and __file__ = filename when true, an AttributeError from that store passed over, and returns None; a fresh package also gets pkgdir inserted at the front of spec.submodule_search_locations only when pkgdir is true and, when module.__path__ != __path__, module.__path__ extended by it (AssertionError when that list is not []); a fresh spec list that is not [] (package) or not None (module), or a __file__ already present, raises AssertionError; a module already fixed up is only checked: when ==, vars() and _resolve_filename change nothing, no outcome changes the state, and for ops that answer as given each assertion of :992-1020 (vars(state) keys; state.filename None and __path__ [] or None for a false origname; state.filename == _resolve_filename's file and __path__ == [pkgdir] or [] or None for a true one; module.__file__ present and equal for a true file, absent otherwise; module.__path__ present and equal for a package, absent otherwise; not spec.has_location) raises AssertionError with nothing changed when false, and with all true the result is None. In addition (FixUpFreshSteps, FixUpCheckSteps), for stateful fallible ops, every statement of both branches in source order has its outcome and state fixed, raising paths included: vars().pop, bool(origname), hasattr(module, '__path__'), module.__name__, _imp.is_frozen_package (its exception, e.g. ImportError for a name not frozen, propagates and is not taken as an answer), spec.name, cls._resolve_filename (its exception propagates), the loader_state store, every spec.submodule_search_locations read, ==, !=, bool(pkgdir), insert, hasattr/read of __file__ and __path__ (assertion messages re-read), bool(filename), the __file__ store (AttributeError passed over, others propagate), extend, vars(state) check, state.origname/filename reads, and spec.has_location and its bool()."
    source := "Lib/importlib/_bootstrap.py:953-1020, 1514-1525 (_setup)"
    status := .proven, prop := ``Spec.FixUpModuleAll, thm := some ``Spec.fixUpModuleAll_proven
    notes := "Exhaustive walk (ImportSys/BootRestFixSteps.lean): the docstrings of FixUpFreshSteps and FixUpCheckSteps list every statement and branch, 35 outcome clauses for the fresh branch (X1-2, A1-3, B1-4, C1-4, D1-6, E1-4, G1-8, tail 4) and 37 for the checked branch (K1-K33, tail 4), with completion relations SpecPathFixed/FileFixed/ModPathFixed/StateChecked/FileChecked/PathChecked (one disjunct per branch) as hypotheses of later clauses. Wrong-function test per branch (by hand against the statement): catching is_frozen_package's ImportError and treating it as ispkg fails B3; swallowing _resolve_filename's exception fails C2 (fresh) and K7 (checked); reading __name__ before hasattr(__path__) fails B1 when both raise; assert origname is not None fails A3 for ''; dropping assert not hasattr(module, '__file__') fails E2; propagating the __file__ store's AttributeError fails FileFixed's disjunct through the tail clauses; storing when filename is false fails FileFixed (s7 = s6); unconditional insert fails SpecPathFixed (s6 = s5); replacing extend by assignment fails ModPathFixed/G8; dropping the message re-reads fails G5/K10/K23/K30; skipping assert not spec.has_location fails the tail clause. Smoke-tested on 3.15.2 (fake _imp, FrozenImporter subclass): B3 ImportError propagates with loader_state still None, C2/K7 OSError propagates, A2, A3, B1, B4, D2, E2, tail AssertionError, K3, K4 (KeyError from state.origname with vars keys right). Asserts are live in the frozen _bootstrap on 3.15.2 (smoke-tested: a module without __origname__ raises the AssertionError). Assertion messages that str() a formatted object are '~' in the model (difftest compares the class). Wrong-function test: `else: pass` in the already-fixed-up branch fails every FixUpCheckRules failure clause (e.g. state.filename set with a false origname); inserting pkgdir unconditionally fails the fresh-package clause with a false pkgdir (state s6 = s5, no insert0); dropping the insert fails it with a true one; a no-op fails the origname and fresh clauses; an unguarded __file__ store fails the AttributeError disjunct; dropping the insert fails the package clause; a check branch that re-stores __file__ fails the no-change clause. Smoke-tested on 3.15.2: check-branch asserts for filename, __file__, __path__, has_location and extra loader_state keys; fresh package with pkgdir None, '' (no insert) and '/pd' (inserted, module.__path__ extended). Difftest fixup on 3.15.2 with _bootstrap._imp.is_frozen_package and _bootstrap.sys replaced, the real _resolve_filename, fresh and fixed-up modules, package lists aliased and separate, a ModuleType subclass refusing __file__ with AttributeError or ValueError." },
  { id := "importsys-load", pyFile := "Lib/importlib/_bootstrap.py"
    pyFns := ["_load"]
    statement := "For any spec.name read, any lookup of it in _module_locks and any _load_unlocked: spec.name or the lookup (TypeError for an unhashable name) raising propagates with nothing changed and _load_unlocked not called; otherwise _load is with _ModuleLockManager(name): _load_unlocked(spec): a free or own lock is acquired by this thread, _load_unlocked runs holding it and its value or exception is _load's, with the lock as release() leaves it (or release()'s exception); another thread's lock whose wait would deadlock raises _DeadlockError without running _load_unlocked."
    source := "Lib/importlib/_bootstrap.py:413-424, 429-463, 877-887"
    status := .proven, prop := ``Spec.LoadRules, thm := some ``Spec.loadRules_proven
    notes := "The lock is Locks.withModuleLock (importsys-module-lock-manager); _load_unlocked is a parameter (its model, importsys-load-unlocked-cleanup, is over the heap model). Names are compared as their keys. Wrong-function test: calling _load_unlocked without the lock fails the held-lock and deadlock clauses; skipping the spec.name read fails the first clause. Difftest load on 3.15.2 with _bootstrap._load_unlocked replaced by a function that checks the lock is owned once by this thread and returns or raises: str, int, unhashable and missing names; the _module_locks entry is gone afterwards." },
  { id := "importsys-path-join-split", pyFile := "Lib/importlib/_bootstrap_external.py"
    pyFns := ["_path_join", "_path_split"]
    statement := "_path_join leaves empty parts out, takes the slashes off the end of each part and puts one slash between parts; _path_split cuts at the last slash, which is in neither half, and gives ('', path) without one."
    source := "Lib/importlib/_bootstrap_external.py:131-134, :137-142", status := .proven
    prop := ``Mend.Paths, thm := some ``Mend.paths_proven
    notes := "ImportSys/BootMend.lean. Wrong functions refuted there: '' for every list, end slashes kept, empty parts kept; ('', path) for every path, the cut at the first slash. Limit: POSIX (one separator)." },
  { id := "importsys-cache-from-source-prefix", pyFile := "Lib/importlib/_bootstrap_external.py"
    pyFns := ["cache_from_source"]
    statement := "cache_from_source under sys.pycache_prefix: /head/stem.ext goes to prefix/head/stem.tag.pyc; stem.ext alone goes below the working directory, joined to the prefix, of which 'x:' at the start is dropped (x no slash) and nothing else."
    source := "Lib/importlib/_bootstrap_external.py:239-296", status := .proven
    prop := ``Mend.Prefix, thm := some ``Mend.prefix_proven
    notes := "ImportSys/BootMend.lean, beside importsys-cache-from-source. Wrong functions refuted there: a drive never dropped, two characters always dropped, the prefix ignored. Limits: POSIX; optimization level 0; the working directory exists; a relative path with a directory (pkg/m.py) is only in importsys-cache-from-source, through pathAbspath." },
  { id := "importsys-file-loaders-platforms", pyFile := "Lib/importlib/_bootstrap_external.py"
    pyFns := ["_get_supported_file_loaders"]
    statement := "_get_supported_file_loaders gives AppleFrameworkLoader first exactly when sys.platform is ios, tvos or watchos, else ExtensionFileLoader first, then the source and the sourceless loader; without _imp.create_dynamic only the last two. The suffixes of AppleFrameworkLoader are those of _imp.extension_suffixes() with every '.so' replaced by '.fwork' and all else kept, for every text: .abi3.so gives .abi3.fwork, .cpython-315-iphoneos.so gives .cpython-315-iphoneos.fwork."
    source := "Lib/importlib/_bootstrap_external.py:1563-1578", status := .proven
    prop := ``Mend.Loaders, thm := some ``Mend.loaders_proven
    notes := "ImportSys/BootMend.lean, beside importsys-get-supported-file-loaders (failures). Wrong functions refuted there: no Apple platform, darwin among them, tvos forgotten; '.so' replaced only in a suffix with one dot, only at the end, the whole suffix replaced, nothing replaced." },
  { id := "importsys-wrap-names", pyFile := "Lib/importlib/_bootstrap.py"
    pyFns := ["_wrap"]
    statement := "_wrap(new, old) sets on new those of __module__, __name__, __qualname__ and __doc__ that old has, in this order, and no other, then updates new.__dict__ and returns None."
    source := "Lib/importlib/_bootstrap.py:40-45", status := .proven
    prop := ``Mend.Wrap, thm := some ``Mend.wrap_proven
    notes := "ImportSys/BootMend.lean, beside importsys-wrap (failures). Wrong functions refuted there: no attribute, __qualname__ forgotten, one name more, another order. Limit: here setattr, the lookups and update succeed; importsys-wrap has the failures." },
  { id := "importsys-sanity-check", pyFile := "Lib/importlib/_bootstrap.py"
    pyFns := ["_sanity_check"]
    statement := "_sanity_check(name, package, level) for every object as name and package and every int level, in this order: TypeError 'module name must be str, not ...' ; ValueError 'level must be >= 0'; for level > 0 TypeError '__package__ not set to a string' or ImportError 'attempted relative import with no known parent package' for ''; ValueError 'Empty module name' for '' at level 0; else nothing."
    source := "Lib/importlib/_bootstrap.py:1187-1200", status := .proven
    prop := ``Mend.Sanity, thm := some ``Mend.sanity_proven
    notes := "ImportSys/BootMend.lean. Wrong functions refuted there: no check of the type of name, none of the level, '' refused at every level. Limit: name and package are None, str, int or a SimpleNamespace; a level that is no int is not modelled." }
] ++ extEntries ++ utilEntries ++ Zip.zipEntries ++ Run.runpyEntries ++ Run.pkgutilEntries ++
  Rsrc.resEntries ++ Meta.metaEntries ++ Meta.metaEntries2 ++ Meta.metaEntries3

end PyLean.ImportSys
