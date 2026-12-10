import PyLean.Registry
import PyLean.ImportSys.UtilProps

/-!
Registry entries for `Lib/importlib/util.py`, `abc.py`, `_abc.py`, `machinery.py` and
`__init__.py` (`ImportSys/Util*.lean`, `Lazy*.lean`, `Abc*.lean`); appended to
`PyLean.ImportSys.entries`.
-/

namespace PyLean.ImportSys

open PyLean.Registry

def utilEntries : List Entry := [
  { id := "importsys-util-resolve-name", pyFile := "Lib/importlib/util.py"
    pyFns := ["resolve_name"]
    statement := "For every name and package value (str, int, None, SimpleNamespace): a non-str name raises AttributeError (no startswith); a name without a leading dot is returned unchanged; a relative name with a false package raises ImportError('no package specified for ' + repr(name) + ' (required for relative module names)'); a true non-str package raises AttributeError (no rsplit); for a str package and a name of k >= 1 leading dots followed by rest, the result is C's resolve_name tail for (rest, package, k): the same absolute name or the same ImportError('attempted relative import beyond top-level package'); and resolve_name('.' + rest, p) is p + '.' + rest for a non-empty rest."
    source := "Lib/importlib/util.py:23-35; twin Python/import.c:3872-3898; Doc/library/importlib.rst (resolve_name)"
    status := .proven, prop := ``UtilResolveNameRules, thm := some ``utilResolveNameRules_proven
    notes := "The leading-dot loop and _resolve_name (resolveName, the model of importsys-resolve-name-twins) are unfolded; the C comparison reuses ResolveNameTwins, stated for level <= INT_MAX (C's int level). Wrong-function test: counting every dot (not only the leading ones) fails clause 5 for '..a.b'; checking `package is None` instead of `not package` fails clause 3 for ''; returning the name for a non-str package fails clause 4; a message without repr fails clause 3. Difftest uresolve on 3.15.2: names '', '.', '..', '...', '.a', '..a', '..zq.a', '.zq.', 'zq', 5, None and packages 'zq', 'zq.a', 'zq.a.c', '', None, 0, 3, 'zq.', '.zq', 'zq..a', SimpleNamespace." },
  { id := "importsys-util-find-spec-from-path", pyFile := "Lib/importlib/util.py"
    pyFns := ["_find_spec_from_path"]
    statement := "For every heap and finder behaviour and str name: a name not in sys.modules gives exactly _find_spec(name, path); a None entry gives None; a module without __spec__ raises ValueError(name + '.__spec__ is not set'), one whose __spec__ is None raises ValueError(name + '.__spec__ is None'), otherwise its __spec__ is returned, with nothing changed and no finder called."
    source := "Lib/importlib/util.py:38-66 (docstring)"
    status := .proven, prop := ``FindSpecFromPathRules, thm := some ``findSpecFromPathRules_proven
    notes := "_find_spec is the heap model's findSpec (importsys entries for _find_spec); path is the module whose __path__ it is (the difftest's finders ignore it). Scope: a str name. Wrong-function test: returning None for a missing __spec__ fails clause 3; reading __spec__ through getattr with a default fails clause 3; calling _find_spec for a None entry fails clause 2. Difftest ufsfp on 3.15.2 (sys.modules entries None, without __spec__, with __spec__ None or a spec; synthetic finders)." },
  { id := "importsys-util-find-spec", pyFile := "Lib/importlib/util.py"
    pyFns := ["find_spec"]
    statement := "For every heap, finder and loader behaviour and every name and package value: a non-str name raises AttributeError; resolve_name's exception for a relative name propagates; for fullname in sys.modules the result is None for a None entry, ValueError naming the name as given (dots kept) for a missing or None __spec__, else that spec, with nothing called; for fullname not in sys.modules without a dot, exactly _find_spec(fullname, None); with a parent, builtins.__import__(parent, fromlist=['__path__']) runs first, its exception propagating, a result without __path__ raising ModuleNotFoundError('__path__ attribute not found on ' + repr(parent) + ' while trying to find ' + repr(fullname), name=fullname), else _find_spec(fullname, parent.__path__) from the heap the import left; and for an absolute name with no dot or already in sys.modules, find_spec(name) is _find_spec_from_path(name)."
    source := "Lib/importlib/util.py:69-111 (docstring: the parent module is automatically imported)"
    status := .proven, prop := ``UtilFindSpecRules, thm := some ``utilFindSpecRules_proven
    notes := "The parent import is the C front end model (builtinsImport, importsys-import-twins-except-tail) and _find_spec the heap model's findSpec. Smoke-tested on 3.15.2: find_spec('.x', 'zq') with sys.modules['zq.x'] lacking __spec__ raises ValueError('.x.__spec__ is not set') (the relative name, not fullname). Wrong-function test: naming fullname in the ValueError fails clause 4 for a relative name; skipping the parent import fails clause 8; hasattr on the parent's sys.modules entry instead of the import's result fails clause 8 for an import that replaces the entry; passing the parent's name as path fails clause 8. Difftest ufind on 3.15.2: absolute, relative and dotted names, packages of every kind, parents with and without __path__, None entries, finders whose loaders replace or delete sys.modules entries." },
  { id := "importsys-import-module", pyFile := "Lib/importlib/__init__.py"
    pyFns := ["import_module"]
    statement := "For every heap, finder and loader behaviour and every name and package value: a non-str name raises AttributeError; a relative name with a false package raises TypeError(\"the 'package' argument is required to perform a relative import for \" + repr(name)) with nothing changed; '' raises ValueError('Empty module name'); any other absolute name is exactly _find_and_load(name, _gcd_import), whatever the package; a relative name with a true non-str package raises TypeError('__package__ not set to a string'); with a str package the leading dots give the level and the result is _resolve_name(name[level:], package, level) then _find_and_load of it; and whenever util.resolve_name(name, package) gives a non-empty name a without a leading dot, import_module(name, package) behaves exactly as import_module(a) (same heap, warnings, value or exception)."
    source := "Lib/importlib/__init__.py:71-88; Doc/library/importlib.rst (import_module: the package argument as the anchor for a relative name)"
    status := .proven, prop := ``ImportModuleRules, thm := some ``importModuleRules_proven
    notes := "_gcd_import, _sanity_check, _resolve_name and _find_and_load are the heap models (gcdImport, sanityCheck, resolveName, findAndLoad) with importlib's own callback (pyKnot). The twin clause needs a resolved name without a leading dot: import_module('..', '.') resolves to '' and imports the empty name, while import_module('') raises ValueError (packages starting with '.' are not valid packages). Wrong-function test: counting all dots fails clause 6 for '..a.b'; resolving with util.resolve_name's ImportError instead of TypeError fails clause 2; passing the stripped name with level 0 fails clause 6 and the twin. Difftest impmod on 3.15.2 (same names and packages as uresolve, synthetic finders and loaders)." },
  { id := "importsys-machinery-getattr", pyFile := "Lib/importlib/machinery.py"
    pyFns := ["__getattr__"]
    statement := "importlib.machinery.__getattr__(name) for every name value: 'DEBUG_BYTECODE_SUFFIXES' and 'OPTIMIZED_BYTECODE_SUFFIXES' each emit exactly one DeprecationWarning with their own message and return the current value of the module global _DEBUG_BYTECODE_SUFFIXES or _OPTIMIZED_BYTECODE_SUFFIXES respectively; any other value raises AttributeError(\"module 'importlib.machinery' has no attribute \" + repr(name)) without a warning."
    source := "Lib/importlib/machinery.py:35-51"
    status := .proven, prop := ``MachineryGetattrRules, thm := some ``machineryGetattrRules_proven
    notes := "Both globals are bound to the one list BYTECODE_SUFFIXES (Lib/importlib/_bootstrap_external.py:237); the difftest rebinds them to distinct stand-ins for the call to see which is read. Scope: name is a str, int, None or SimpleNamespace (no user __eq__). Wrong-function test: returning BYTECODE_SUFFIXES' global for both names fails the difftest and clause 2; warning for other names fails clause 3; repr-less message fails clause 3 for ''. Difftest machga on 3.15.2 (both names, lowercase, BYTECODE_SUFFIXES, '', 5, None, SimpleNamespace), warnings recorded with the 'always' filter." }
]

end PyLean.ImportSys
