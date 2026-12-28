import PyLean.Registry
import PyLean.ImportSys.ResolveNameProps
import PyLean.ImportSys.PyCompileProps
import PyLean.ImportSys.RunpyMore
import PyLean.ImportSys.RunpyPath
import PyLean.CoreLibs.Cli.Files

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
  { id := "importsys-runpy-run-code", pyFile := "Lib/runpy.py"
    pyFns := ["_run_code"]
    statement := "_run_code: init_globals (when given) updates run_globals first; with mod_spec None, __file__ is script_name, __loader__ None and __package__ pkg_name with no attribute read; otherwise spec.loader, spec.origin, spec.cached are read in that order and spec.parent only when pkg_name is None, each exception propagating at its state; then __name__, __file__, __doc__ (None), __loader__, __package__, __spec__ are set in that order (no __cached__ in 3.15), exec(code, run_globals) runs and run_globals is returned, exec's exception propagating with the updates kept."
    source := "Lib/runpy.py:65-88"
    status := .proven, prop := ``RunCodeRules, thm := some ``runCodeRules_proven
    notes := "Wrong-function test: reading parent when pkg_name is given fails clause 2d; skipping the cached read fails clause 2c; setting __cached__ (the 3.14 body) changes the dict in every clause. Difftest rruncode at 100%." },
  { id := "importsys-runpy-run-module", pyFile := "Lib/runpy.py"
    pyFns := ["run_module"]
    statement := "run_module(mod_name, init_globals, run_name, alter_sys): _get_module_details' exception propagates; run_name None means the module name; with alter_sys the code runs through _run_module_code, otherwise through _run_code on a new empty dict."
    source := "Lib/runpy.py:204-232"
    status := .proven, prop := ``RunModuleRules, thm := some ``runModuleRules_proven
    notes := "Composes with GmdRules, RunCodeRules and WithRules. Wrong-function test: reusing an existing dict instead of a new one fails clause 2b; ignoring run_name fails both success clauses. Difftest rrunmod at 100%." },
  { id := "importsys-runpy-get-main-module-details", pyFile := "Lib/runpy.py"
    pyFns := ["_get_main_module_details"]
    statement := "_get_main_module_details(error): KeyError when sys.modules has no __main__; otherwise it is removed, _get_module_details('__main__') runs, an ImportError whose message contains '__main__' becomes error(\"can't find '__main__' module in \" + repr(sys.path[0])) from it (IndexError for an empty sys.path), others propagate, and the saved module is put back in every case."
    source := "Lib/runpy.py:234-252"
    status := .proven, prop := ``GetMainRules, thm := some ``getMainRules_proven
    notes := "Wrong-function test: not restoring __main__ on success fails clause 2; converting every ImportError fails clause 2 (message test). Difftest rmainmd at 100%." },
  { id := "importsys-runpy-run-module-as-main", pyFile := "Lib/runpy.py"
    pyFns := ["_run_module_as_main"]
    statement := "_run_module_as_main(mod_name, alter_argv): _get_module_details(mod_name, _Error) unless alter_argv is false and the name is __main__ (then _get_main_module_details); _Error becomes SystemExit('<sys.executable>: <msg>'), other exceptions propagate; KeyError without sys.modules['__main__']; its __dict__ raising propagates with nothing run; with alter_argv, mod_spec.origin raising propagates with sys.argv untouched and nothing run, else sys.argv[0] = origin (IndexError on an empty argv); then _run_code in __main__'s dict with name '__main__' and no init_globals."
    source := "Lib/runpy.py:177-202"
    status := .proven, prop := ``RunAsMainRules, thm := some ``runAsMainRules_proven
    notes := "Wrong-function test: converting non-_Error exceptions to SystemExit fails clause 1; setting argv[0] without alter_argv fails clause 2c; a getattr(mod_spec, 'origin', None)-style version that skips the argv update and still runs the code when origin raises fails the origin-failure clause, and one that runs anyway when __dict__ raises fails the dict-failure clause. Difftest rasmain at 100%." },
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
    notes := "Both patterns end in `$`, which matches before a final newline: rxMatch sreR true \"os:path\\n\" = some (\"os\", some (some \"path\")), so the name resolves. Confirmed on 3.15.2 and main." },
  { id := "importsys-pycompile-error-init-mode", pyFile := "Lib/py_compile.py"
    pyFns := ["PyCompileError.__init__", "_get_default_invalidation_mode"]
    statement := "PyCompileError(exc_type, exc_value, file, msg): for SyntaxError the text of traceback.format_exception_only with every 'File \"<string>\"' replaced by the file (the formatter's exception propagating); otherwise 'Sorry: <type name>: <value>'; a non-empty msg replaces it. _get_default_invalidation_mode is CHECKED_HASH exactly when SOURCE_DATE_EPOCH is set and non-empty, TIMESTAMP otherwise."
    source := "Lib/py_compile.py:46-60, 72-76"
    status := .proven, prop := ``PceModeRules, thm := some ``pceModeRules_proven
    notes := "Wrong-function test: returning CHECKED_HASH for an empty SOURCE_DATE_EPOCH fails clause 3; formatting non-SyntaxError exceptions with the traceback fails clause 2 (no callback is called there). Difftest ccomp, cmode at 100%." },
  { id := "importsys-pycompile-compile", pyFile := "Lib/py_compile.py"
    pyFns := ["compile"]
    statement := "compile(file, cfile, dfile, doraise, optimize, invalidation_mode, quiet): the default mode and cfile (cache_from_source with optimization=optimize, '' or nothing); FileExistsError for a symlink or an existing non-regular cfile, before the source is read; an Exception from source_to_code becomes PyCompileError(type, err, dfile or file), raised when quiet < 2 and doraise, written to stderr with a newline when quiet < 2 and not doraise, silent when quiet >= 2 (doraise ignored), result None; a BaseException that is not an Exception propagates; on success the parent directory is made (FileExistsError ignored), the timestamp or hash header (checked only for CHECKED_HASH) plus marshal.dumps(code) written atomically with _calc_mode(file), and cfile returned; an exception of makedirs (other than FileExistsError), path_stats, source_hash, the header writer, marshal.dumps, _calc_mode or _write_atomic propagates and stops the later steps. compile itself is the target step then the rest (its exception propagating); the default call compile(file) reads SOURCE_DATE_EPOCH first (TIMESTAMP when unset or empty, CHECKED_HASH otherwise; getenv's exception propagates), then cache_from_source(file) with no optimization argument; with cfile and invalidation_mode both None, for every optimize, SOURCE_DATE_EPOCH is read first (its exception propagates, nothing else called), then cache_from_source(file, optimization=optimize) for optimize >= 1, optimization='' for 0, no argument for optimize < 0 (its exception propagates)."
    source := "Lib/py_compile.py:79-173"
    status := .proven, prop := ``CompileRules, thm := some ``compileRules_proven
    notes := "Every callback is fallible and pinned at its state; the header bytes are Pyc.codeToTimestampPyc / codeToHashPyc (ImportSys/Pyc.lean). Wrong-function test: raising under quiet=2 with doraise fails clause 6; checking isfile before islink fails clause 4; catching BaseException fails clause 6; ignoring every makedirs error fails clause 8; an unchecked header for CHECKED_HASH fails clause 10; swallowing a path_stats, dumps, _calc_mode or _write_atomic error fails clauses 9-11 (stated for every outcome, not only success); a compile(file) that uses TIMESTAMP without reading SOURCE_DATE_EPOCH, or passes optimization='' on the default call, fails clause 13; a compile that skips pcTarget fails clause 12; for compile(file, optimize=0) (or any optimize >= 0), using TIMESTAMP without reading SOURCE_DATE_EPOCH, or dropping optimization='' / passing the integer 0, fails clause 14. Difftest ccomp at 100% (symlinks, directories, missing files, syntax errors, NUL bytes, optimize -5..2, all modes, quiet 0..2)." },
  { id := "importsys-pycompile-main", pyFile := "Lib/py_compile.py"
    pyFns := ["main"]
    statement := "py_compile.main(): ['-'] reads the file names from stdin with the newline stripped; for each name compile(name, cfile, doraise=True) with cfile None when sys.implementation.cache_tag is true and rpartition('.')[0] + '.pyc' otherwise; the first PyCompileError or OSError ends the run with SystemExit(1), its message written to stderr unless --quiet (or empty); other exceptions propagate; parse_args(), sys.stdin.readlines(), sys.implementation.cache_tag and its truth test raising propagate with nothing more compiled."
    source := "Lib/py_compile.py:176-210; Lib/argparse.py (ArgumentParser.exit)"
    status := .proven, prop := ``MainRules, thm := some ``mainRules_proven
    notes := "Wrong-function test: continuing after a failing file fails clause 8; writing the message under --quiet fails clause 8; using rpartition when cache_tag is set fails clause 8; treating a failing readlines() as an empty list fails clause 4; treating a raising cache_tag truth test as false fails clause 7; a main that ignores a parse_args failure fails clause 1. Difftest cmain at 100% (stdin lists, missing files, syntax errors, cache_tag None)." },
  { id := "importsys-pycompile-main-cli", pyFile := "Lib/py_compile.py", pyFns := ["main"]
    statement := "py_compile.main(), whole body from sys.argv[1:] on, for every world: argparse with -h/--help, -q/--quiet and one or more filenames (-h: help and SystemExit(0); an error, among them 'the following arguments are required: filenames': its message and SystemExit(2)). The names are those, or for the single name '-' the lines of sys.stdin.readlines() without their final newlines. For each in order: sys.implementation.cache_tag is read and tested, compile(name, cfile, doraise=True) runs with cfile None for a true tag and else the name up to its last dot (nothing without a dot) plus '.pyc'. A PyCompileError ends the program with SystemExit(1) after its msg, an OSError after str(error), on sys.stderr unless the text is empty or --quiet is given; every other exception is passed on, also from the steps in between; if all compile, the result is None. No other function meets this."
    source := "Lib/py_compile.py:176-210; Lib/argparse.py:2148-2504, :2936-2958", status := .proven
    prop := ``PyLean.CoreLibs.Cli.Files.PycLaw, thm := some ``PyLean.CoreLibs.Cli.Files.pycLaw_proven
    notes := "argparse is the mirror in CoreLibs/Cli/Argparse.lean, with nargs='+' as '*' plus the error for an empty list (Files.lean). Limits: gettext gives the English messages, the texts of usage and help are operations of the world (so the description of the parser and the '+' in its usage line are not in the model), sys.argv holds exact str and error.msg is a str. Wrong functions refuted: pycSilent_wrong (--silent for --quiet), pycNoStdin_wrong, pycGoOn_wrong (goes on after a failure), pycNamed_wrong (a cfile whatever the tag), pycNewline_wrong, pycLoud_wrong. Test: difftest/mend3_files_diff.py." }
]

end PyLean.ImportSys.Run
