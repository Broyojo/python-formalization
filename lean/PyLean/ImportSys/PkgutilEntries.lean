import PyLean.Registry
import PyLean.ImportSys.PkgutilWalk
import PyLean.ImportSys.PkgutilMend

/-!
Registry entries for `pkgutil.read_code`, `get_importer`, `iter_importers`, `iter_modules`,
`iter_importer_modules`, `_iter_file_finder_modules`, `iter_zipimport_modules`,
`walk_packages`, `extend_path`, `get_data` (`Lib/pkgutil.py`) and `runpy._run_module_code`,
`_get_code_from_file`, `run_path` (`Lib/runpy.py`), CPython 3.15.2. Model:
`ImportSys/Pkgutil.lean`, `ImportSys/Runpy.lean`; properties `RunpyPath.lean`,
`PkgutilProps.lean`, `PkgutilWalk.lean`. Difftest: the `p*` and `rpath`/`rcode`/`rrmc` functions
of `difftest/importsys_runpy.py`.
-/

namespace PyLean.ImportSys.Run

open PyLean.Registry

def pkgutilEntries : List Entry := [
  { id := "importsys-pkgutil-read-code", pyFile := "Lib/pkgutil.py"
    pyFns := ["read_code"]
    statement := "read_code(stream): stream.read(4) raising propagates; a value other than MAGIC_NUMBER gives None with nothing more read; otherwise stream.read(12) (its exception propagating, value discarded) and then marshal.load(stream) with its outcome."
    source := "Lib/pkgutil.py:27-37"
    status := .proven, prop := ``ReadCodeRules, thm := some ``readCodeRules_proven
    notes := "Wrong-function test: not skipping the 12 header bytes fails clause 4 (marshal.load runs from the wrong state); reading 12 more bytes before comparing fails clause 2; returning None on a failing read fails clause 1. Difftest pread at 100%." },
  { id := "importsys-runpy-run-module-code", pyFile := "Lib/runpy.py"
    pyFns := ["_run_module_code"]
    statement := "_run_module_code(code, init_globals, mod_name, mod_spec, pkg_name, script_name), for a str mod_name: mod_spec.origin raising propagates; fname is script_name when mod_spec is None and mod_spec.origin otherwise; inside with _TempModule(mod_name), _ModifiedArgv0(fname) (WithRules), _run_code runs on the new module's dict (the next dict of the heap) with all six arguments passed through; the with statement's exception propagates; after both exits a copy of that dict is made and returned."
    source := "Lib/runpy.py:90-101"
    status := .proven, prop := ``RunModuleCodeRules, thm := some ``runModuleCodeRules_proven
    notes := "Scope: mod_name is a str (runpy only passes str names). Wrong-function test: using script_name as fname when a spec is given fails clause 3; running on a fresh dict instead of the module's fails clauses 2-3 (the dict id is pinned); returning the module dict itself rather than a copy fails them (the copy is a new heap entry). Difftest rrmc at 100%." },
  { id := "importsys-runpy-get-code-from-file", pyFile := "Lib/runpy.py"
    pyFns := ["_get_code_from_file"]
    statement := "_get_code_from_file(fname, module): os.path.abspath and io.open_code raising propagate; read_code on the opened file, the file closed afterwards (a close exception replacing the outcome; read_code's exception propagating after the close); a code object other than None is returned; None reopens the path (its exception propagating), reads it and compiles the bytes with fname (not the absolute path) and module=module, closing the file afterwards."
    source := "Lib/runpy.py:255-265"
    status := .proven, prop := ``GetCodeFromFileRules, thm := some ``getCodeFromFileRules_proven
    notes := "Wrong-function test: compiling with the absolute path fails clause 7; not closing on a read_code error fails clause 4; returning None instead of compiling fails clause 7. Difftest rcode at 100%." },
  { id := "importsys-runpy-run-path", pyFile := "Lib/runpy.py"
    pyFns := ["run_path"]
    statement := "run_path(path_name, init_globals, run_name), run_name None or a str: rn = run_name or '<run_path>', pkg = rn.rpartition('.')[0]; get_importer and os.fsdecode raising propagate; with no importer _get_code_from_file(path_name, rn) (its exception propagating) and _run_module_code(code, init_globals, rn, pkg_name=pkg, script_name=path_name); with an importer sys.path.insert(0, path_name), _get_main_module_details() (ImportError), then inside with _TempModule(rn), _ModifiedArgv0(path_name) _run_code on the module's dict with pkg and no script_name, copied inside the with; in the finally the first path_name of sys.path is removed, a ValueError when it is gone ignored, whatever the body did."
    source := "Lib/runpy.py:267-315"
    status := .proven, prop := ``RunPathRules, thm := some ``runPathRules_proven
    notes := "Scope: run_name of another type is not modelled (rpartition on it). Wrong-function test: not removing path_name, or removing every copy, fails clause 5; passing script_name in the importer branch fails clause 5; letting the ValueError out fails clause 5. Difftest rpath at 100% (files, directories, zips, missing paths, hooks that raise)." },
  { id := "importsys-pkgutil-get-importer", pyFile := "Lib/pkgutil.py"
    pyFns := ["get_importer"]
    statement := "get_importer(path_item): os.fsdecode raising propagates; a sys.path_importer_cache entry (even None) is returned with nothing called; otherwise the live sys.path_hooks are tried in order: past the end None; a hook's result is stored with setdefault (a value the hook stored stays) and returned; ImportError goes to the next hook; other exceptions propagate."
    source := "Lib/pkgutil.py:213-235"
    status := .proven, prop := ``GetImporterRules, thm := some ``getImporterRules_proven
    notes := "Also ForSrcRules (the shared for loop, live list iteration). Wrong-function test: overwriting the cache instead of setdefault fails clause 5; returning the cached setdefault value fails it too; catching every exception fails clause 7; skipping a cached None fails clause 2. Difftest pimp at 100%." },
  { id := "importsys-pkgutil-iter-importers", pyFile := "Lib/pkgutil.py"
    pyFns := ["iter_importers"]
    statement := "iter_importers(fullname), with any consumer: a leading dot raises ImportError(\"Relative module name {fullname!r} not supported\") before anything runs; a dotted name imports the parent with import_module (exception propagating), reads __path__ with a None default, returns for None and otherwise yields get_importer(item) per item; an undotted name yields every sys.meta_path entry and then get_importer(item) for each sys.path item, read live."
    source := "Lib/pkgutil.py:238-264"
    status := .proven, prop := ``IterImportersRules, thm := some ``iterImportersRules_proven
    notes := "Wrong-function test: yielding meta_path for a dotted name fails clause 5; importing before the relative-name check fails clause 1; reading __path__ without the None default fails clauses 3-4. Difftest piters at 100%." },
  { id := "importsys-pkgutil-iter-modules", pyFile := "Lib/pkgutil.py"
    pyFns := ["iter_modules", "iter_importer_modules"]
    statement := "iter_modules(path, prefix), with any consumer: None takes iter_importers(); a str raises ValueError('path must be None or list of paths to look for modules in') before anything runs; otherwise get_importer is mapped over path lazily; for each importer iter_importer_modules(i, prefix) runs with a yielded set that starts empty per call: a name already yielded is skipped with nothing called, otherwise ModuleInfo(i, name, ispkg) is yielded and the name recorded after the consumer returns. iter_importer_modules dispatches FileFinder and zipimporter to their implementations; otherwise hasattr(importer, 'iter_modules') (raising propagates; false yields nothing), importer.iter_modules(prefix) and its iteration, each value unpacked into name, ispkg, each exception propagating."
    source := "Lib/pkgutil.py:97-127, 171-172, 207"
    status := .proven, prop := ``IterModulesRules, thm := some ``iterModulesRules_proven
    notes := "Second property IterImporterModulesRules / iterImporterModulesRules_proven. Scope: names an importer yields are str (another is the <scope> marker). Wrong-function test: yielding a duplicate fails clause 5; recording the name before the consumer runs fails clause 6 (the consumer's exception leaves it unrecorded); calling iter_modules without the hasattr check fails IterImporterModulesRules clause 4. Difftest pimods at 100% (generic, FileFinder and zip importers, duplicates across importers)." },
  { id := "importsys-pkgutil-iter-file-finder-modules", pyFile := "Lib/pkgutil.py"
    pyFns := ["_iter_file_finder_modules"]
    statement := "_iter_file_finder_modules(importer, prefix): importer.path None or not a directory yields nothing; os.listdir's OSError is no names, others propagate; sorted names; per name: getmodulename '__init__' or already yielded is skipped; a falsy modname calls os.path.isdir(join(path, fn)) (exception propagating), and a directory without '.' whose listing (OSError as empty) has an __init__ entry yields (prefix + fn, True), one without is skipped; otherwise a non-empty dotless modname yields (prefix + modname, False) and is recorded, anything else skipped."
    source := "Lib/pkgutil.py:131-169"
    status := .proven, prop := ``FileFinderRules, thm := some ``fileFinderRules_proven
    notes := "Clauses 10-13 assume '' is not in yielded, a loop invariant (only non-empty names are recorded). Wrong-function test: calling isdir for a name with a suffix fails clause 14; yielding a directory without __init__ fails clause 13; letting a listdir OSError out fails clause 5 or 11; not recording the name fails clause 14. Difftest pimods over FileFinder worlds at 100%." },
  { id := "importsys-pkgutil-iter-zipimport-modules", pyFile := "Lib/pkgutil.py"
    pyFns := ["iter_zipimport_modules"]
    statement := "iter_zipimport_modules(importer, prefix): importer.archive, zipimport._zip_directory_cache[archive] (KeyError when not cached) and importer.prefix each propagate their exception; the sorted keys starting with the prefix are split at '/': two parts [a, b] with b starting '__init__.py' and a not yet yielded yield (prefix + a, True); one part p with getmodulename(p) a non-empty dotless name other than '__init__' not yet yielded yields (prefix + name, False); everything else is skipped."
    source := "Lib/pkgutil.py:179-205"
    status := .proven, prop := ``ZipModulesRules, thm := some ``zipModulesRules_proven
    notes := "Scope: archive and prefix are str. Wrong-function test: yielding a package twice fails clause 7; accepting a three-part key fails clause 12; yielding '__init__' fails clause 9. Difftest pimods over zip worlds at 100%." },
  { id := "importsys-pkgutil-walk-packages", pyFile := "Lib/pkgutil.py"
    pyFns := ["walk_packages"]
    statement := "walk_packages(path, prefix, onerror), with any consumer: iter_modules(path, prefix) with a seen set that starts empty in each call; per info the yield comes first; a non-package ends the step; for a package __import__(info.name): ImportError calls onerror(name) when given, another Exception calls it when given and propagates otherwise, a BaseException propagates; then sys.modules[name] (KeyError), getattr(module, '__path__', None) and its truth test, the items not yet seen in this call (marked seen), and the recursion with prefix name + '.'; every exception propagates at its state."
    source := "Lib/pkgutil.py:40-94"
    status := .proven, prop := ``WalkRules, thm := some ``walkRules_proven
    notes := "Also WalkImportRules and UnseenRules. The recursion is quantified as an arbitrary callback in the step clauses. Wrong-function test: calling onerror for KeyboardInterrupt fails WalkImportRules clause 6; not re-raising without onerror fails clause 4; importing before the yield fails WalkRules clause 3; walking already-seen items fails UnseenRules clause 4. Difftest pwalk at 100%." },
  { id := "importsys-pkgutil-walk-terminates", pyFile := "Lib/pkgutil.py"
    pyFns := ["walk_packages"]
    statement := "list(walk_packages(top)) finishes on every static world whose package __path__ directories come from a finite list (the comment's 'don't traverse path items we've seen before')."
    source := "Lib/pkgutil.py:91 (comment); gh-127318 (seen as the recursion guard); obvious invariant (no hang)"
    status := .refuted, prop := ``WalkTerminates, thm := some ``walkTerminates_refuted
    bug := some "importsys-walk-packages-seen-per-call"
    notes := "seen's default dict is created per call of walk_packages and the recursion is a new call, so each level starts empty. World W0: R lists package a, A (= R/a) lists package b, every __path__ is ['A']; the walk runs out of depth at every depth with loop fuel >= 2 (walk_step, by induction). Confirmed on 3.15.2 and main: a, a.b, a.b.b, ... until RecursionError after about 990 names." },
  { id := "importsys-pkgutil-extend-path", pyFile := "Lib/pkgutil.py"
    pyFns := ["extend_path"]
    statement := "extend_path(path, name): a non-list is returned as is; for a list, a copy is extended over sys.path (no parent) or sys.modules[parent].__path__ (a missing sys.modules entry, or .__path__ raising KeyError or AttributeError, returns the copy; other exceptions propagate); non-str dirs are skipped; per dir get_importer, then find_spec(final_name).submodule_search_locations when true (or find_loader's second item when only find_loader exists), each new item appended once; then join(dir, name + '.pkg'): isfile false skips, open's OSError writes \"Can't open %s: %s\\n\" to stderr, other exceptions propagate, an open file's lines are appended (rstrip('\\n'), empty and '#' lines skipped) and the file closed."
    source := "Lib/pkgutil.py:267-358"
    status := .proven, prop := ``ExtendPathRules, thm := some ``extendPathRules_proven
    notes := "The model is split into extendPortions (:325-339) and extendPkgFile (:341-356). Wrong-function test: using find_loader when find_spec exists fails clause 14; appending duplicate portions fails clause 17; swallowing a non-OSError of open fails clause 20; letting a KeyError raised by the .__path__ read propagate fails clause 4b; checking .pkg lines for duplicates fails clause 21. Difftest pext at 100%." },
  { id := "importsys-pkgutil-get-data", pyFile := "Lib/pkgutil.py"
    pyFns := ["get_data"]
    statement := "get_data(package, resource): find_spec None, loader None, no get_data, a None module or one without __file__ give None; each lookup's exception propagates; the module is sys.modules[package] when present and true, else importlib._bootstrap._load(spec); the result is loader.get_data(os.path.join(os.path.dirname(mod.__file__), *resource.split('/'))), a non-str __file__ the TypeError of dirname."
    source := "Lib/pkgutil.py:361-401"
    status := .proven, prop := ``GetDataRules, thm := some ``getDataRules_proven
    notes := "Wrong-function test: using a present but falsy sys.modules entry instead of calling _load fails clause 9; using the module's dict instead of loader.get_data fails getDataRest; swallowing an exception of hasattr(loader, 'get_data') fails clause 5. Difftest pdata at 100%." },
  { id := "importsys-pkgutil-walk-whole", pyFile := "Lib/pkgutil.py"
    pyFns := ["walk_packages"]
    statement := "walk_packages(path, prefix, onerror), the whole body: the loop, one step and the recursion as in importsys-pkgutil-walk-packages; the import: __import__(name), after which the package is descended into; ImportError calls onerror(name) when it is not None and is passed over otherwise, another Exception calls onerror(name) when it is not None and propagates otherwise, any other BaseException propagates, and an exception of onerror propagates; and the filter `[p for p in path if not seen(p)]`: the iterator's exception propagates, an item already in seen is dropped, any other is marked and kept, in order."
    source := "Lib/pkgutil.py:40-94"
    status := .proven, prop := ``WalkPackagesWhole, thm := some ``walkPackagesWhole_proven
    notes := "Wrong functions proven to fail (PkgutilMend.lean): never importing, onerror not called for ImportError, every exception passed over without onerror, onerror called for KeyboardInterrupt; no item ever seen, items not marked, the filter ending at the first item seen. Limit: the items of __path__ are compared as str; unhashable items are not modelled. Difftest pwalk." },
  { id := "importsys-pkgutil-iter-importer-modules", pyFile := "Lib/pkgutil.py"
    pyFns := ["iter_importer_modules"]
    statement := "iter_importer_modules(importer, prefix) by the type of importer (singledispatch): a FileFinder goes to _iter_file_finder_modules and a zipimporter to iter_zipimport_modules, both stated whole; any other: hasattr(importer, 'iter_modules'), whose exception propagates and whose False yields nothing; importer.iter_modules(prefix), whose exception propagates; each item of its iteration, in order, unpacked and yielded, each exception propagating where it is raised."
    source := "Lib/pkgutil.py:123-127, 171-172, 207"
    status := .proven, prop := ``IterImporterWhole, thm := some ``iterImporterWhole_proven
    notes := "Wrong functions proven to fail (PkgutilMend.lean): yielding nothing, the prefix not passed on, the zipimporter registration missing. Difftest pimods." }
]

end PyLean.ImportSys.Run
