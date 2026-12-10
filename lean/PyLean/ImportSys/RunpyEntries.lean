import PyLean.Registry
import PyLean.ImportSys.ResolveNameProps

/-!
Registry entries for `Lib/runpy.py`, `Lib/pkgutil.py` and `Lib/py_compile.py` (CPython 3.15.2).
Model: `ImportSys/RunBase.lean` (state, effects as callbacks in `Ops`), `Pkgutil.lean`,
`ResolveName.lean`, `Runpy.lean`, `PyCompile.lean`. Difftest: the functions of
`difftest/importsys_runpy.py` (through `difftest/importsys_diff.py`, `IMPORTSYS_ONLY=runpy`):
the real functions run with `importlib`, `__import__`, `exec`, `compile`, `io`, `os`, `marshal`
replaced by fakes driven by a generated world table that also logs every call; the Lean side
answers from the same table, and outcome, log, stderr, warnings, `sys.modules`, `sys.argv`,
`sys.path` and `sys.path_importer_cache` are compared.
-/

namespace PyLean.ImportSys.Run

open PyLean.Registry

def runpyEntries : List Entry := [
  { id := "importsys-runpy-tempmodule", pyFile := "Lib/runpy.py"
    pyFns := ["_TempModule.__init__", "_TempModule.__enter__", "_TempModule.__exit__"]
    statement := "_TempModule(name) makes a new module whose dict holds __name__, __doc__, __package__, __loader__, __spec__ (TypeError of ModuleType for a non-str name, nothing changed); __enter__ saves the current sys.modules[name] when present and installs the module; __exit__ puts back the saved module, or deletes the key (KeyError when absent), and empties the saved list; init/enter/exit with nothing between leaves sys.modules as it was."
    source := "Lib/runpy.py:26-47; Objects/moduleobject.c (module___init___impl)"
    status := .proven, prop := ``TempRules, thm := some ``tempRules_proven
    notes := "Wrong-function test: an __exit__ that always deletes fails clause 5; one that ignores the missing key fails clause 7; an __enter__ that saves None when absent fails clause 4 and the round trip. Difftest rtemp at 100%." },
  { id := "importsys-runpy-modified-argv0", pyFile := "Lib/runpy.py"
    pyFns := ["_ModifiedArgv0.__init__", "_ModifiedArgv0.__enter__", "_ModifiedArgv0.__exit__"]
    statement := "_ModifiedArgv0(v): _saved_value and _sentinel are one new object; __enter__ raises RuntimeError('Already preserving saved value') unless _saved_value is _sentinel, else reads sys.argv[0] (IndexError on an empty list) and replaces it by v; __exit__ sets value (not _saved_value) to the sentinel and writes _saved_value back to sys.argv[0] (IndexError when empty); after init/enter/exit sys.argv is restored and a second __enter__ raises the RuntimeError."
    source := "Lib/runpy.py:49-62"
    status := .proven, prop := ``ArgvRules, thm := some ``argvRules_proven
    notes := "The reset of `value` rather than `_saved_value` (:61) is mirrored and pinned by clause 7: the object cannot be re-entered. Wrong-function test: resetting _saved_value fails clause 7; skipping the RuntimeError check fails clause 2. Difftest rargv at 100%." },
  { id := "importsys-runpy-with-temp-argv", pyFile := "Lib/runpy.py"
    pyFns := ["_TempModule.__enter__", "_TempModule.__exit__", "_ModifiedArgv0.__enter__", "_ModifiedArgv0.__exit__"]
    statement := "with _TempModule(name) as m, _ModifiedArgv0(fname): body, for every body outcome and state change: a non-str name raises before anything runs; an empty sys.argv raises IndexError after the module was installed and removed again; otherwise the body runs with the module installed and argv[0] = fname, then argv[0] and sys.modules[name] are restored in that order, an exception from either exit replacing the body's outcome."
    source := "Lib/runpy.py:95, 306-307 (the with statements), 26-62"
    status := .proven, prop := ``WithRules, thm := some ``withRules_proven
    notes := "Quantified over an arbitrary body (any RM computation), so raising and re-entrant bodies (one that deletes sys.modules[name] or empties sys.argv) are covered. Wrong-function test: restoring modules before argv fails clause 3 when both exits raise; dropping the body's exception fails clause 3." },
  { id := "importsys-runpy-get-module-details", pyFile := "Lib/runpy.py"
    pyFns := ["_get_module_details"]
    statement := "_get_module_details(mod_name, error): relative names refused; the parent import's ImportError ignored only when its name is the parent or an ancestor; RuntimeWarning when the module is already in sys.modules without __path__; find_spec's ImportError/AttributeError/TypeError/ValueError re-raised as error(formatted message) from it, others propagated; None spec, __main__ packages, namespace packages and None code refused with their messages; packages recurse once into mod_name.__main__, the 'is a package' suffix added only when mod_name is in sys.modules; get_code's ImportError wrapped."
    source := "Lib/runpy.py:104-168"
    status := .proven, prop := ``GmdRules, thm := some ``gmdRules_proven
    notes := "GmdParentRules (the branches of :109-129), GmdCoreRules (every later branch, each given the callback outcome at the exact state), gmdCore_main_indep (the recursive call for X.__main__ is never made). Wrong-function test: ignoring every parent ImportError fails GmdParentRules clause 2; wrapping a KeyError from find_spec fails clause 3; adding the package suffix when mod_name is absent fails clause 7; returning a None code fails clause 9. Difftest rgmd, rrunmod, rasmain, rmainmd at 100%." },
  { id := "importsys-runpy-spec-error-wrapped", pyFile := "Lib/runpy.py"
    pyFns := ["_get_module_details"]
    statement := "When find_spec raises ImportError, _get_module_details raises `error` (ImportError) with the 'Error while finding module specification' message, for every module name."
    source := "Lib/runpy.py:131-142 (the code's own intent); run_module docs"
    status := .refuted, prop := ``SpecErrorWrapped, thm := some ``specErrorWrapped_refuted
    bug := some "importsys-runpy-hint-format-braces"
    notes := "The '.py' hint is appended with an f-string before msg.format, so braces in the name are format fields: '{}.py' gives IndexError('Replacement index 3 out of range for positional args tuple'), evaluated through UnicodeObj.doStringFormat." },
  { id := "importsys-pkgutil-resolve-name", pyFile := "Lib/pkgutil.py"
    pyFns := ["resolve_name"]
    statement := "resolve_name(name, strict): no pattern match gives ValueError('invalid format: ...') before any import; the colon form imports pkg and reads the attributes of obj in order; the dotted form imports the first part, then each modname.p while the import succeeds (ImportError stops the loop with that part kept; other exceptions propagate), then reads the remaining parts as attributes; every callback's exception propagates at its state."
    source := "Lib/pkgutil.py:407-492"
    status := .proven, prop := ``ResolveNameRules, thm := some ``resolveNameRules_proven
    notes := "Branches are pinned given the result of pattern.match (rxMatch, a scanner over the \\w/\\d classes, sreR the _sre Unicode classes); the scanner is checked against re by the difftest (pres at 100%: digits, non-ASCII word characters, '²', colons, dots, newlines). A proof that the scanner equals the regex grammar is not attempted. Wrong-function test: continuing the loop after an ImportError, or swallowing a non-ImportError, fails the rnLoop clauses; importing before validating fails clause 1." },
  { id := "importsys-pkgutil-resolve-name-newline", pyFile := "Lib/pkgutil.py"
    pyFns := ["resolve_name"]
    statement := "A name ending in a newline is not in a recognised format: resolve_name raises ValueError for it, strict or not."
    source := "pkgutil.resolve_name docs (accepted formats; ValueError otherwise)"
    status := .refuted, prop := ``ResolveNameRejectsNewline, thm := some ``resolveNameRejectsNewline_refuted
    bug := some "importsys-resolve-name-trailing-newline"
    notes := "Both patterns end in `$`, which matches before a final newline: rxMatch sreR true \"os:path\\n\" = some (\"os\", some (some \"path\")), so the name resolves. Confirmed on 3.15.2 and main." }
]

end PyLean.ImportSys.Run
