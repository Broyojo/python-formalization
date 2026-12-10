import PyLean.Registry
import PyLean.ImportSys.ResAdaptersProps
import PyLean.ImportSys.ResCommonProps
import PyLean.ImportSys.ResAbcProps
import PyLean.ImportSys.ResDefaults

/-!
Registry entries for `importlib.resources` (`Lib/importlib/resources/{_adapters,_common,
_functional,abc}.py`, CPython 3.15.2). Model: `ImportSys/Resources.lean` (bodies over any
dispatcher), `ImportSys/ResKnot.lean` (the dispatcher for the classes of `_adapters.py`).
Difftest: `rf` in `difftest/importsys_res.py` (scripted modules, specs, loaders, readers and
files; every attribute read, call, truth test, iteration, `==`, `with` and `TextIOWrapper`
logged and compared in order).
-/

namespace PyLean.ImportSys.Rsrc

open PyLean.Registry

/-! Closed statements: each rule set for every state type `S` and object type `O`. -/

def SlaRulesAll : Prop := ∀ (S O : Type), SlaRules (S := S) (O := O)
theorem slaRulesAll_proven : SlaRulesAll := fun _ _ => slaRules_proven

def IoWrapperRulesAll : Prop := ∀ (S O : Type), IoWrapperRules (S := S) (O := O)
theorem ioWrapperRulesAll_proven : IoWrapperRulesAll := fun _ _ => ioWrapperRules_proven

def SpecPathRulesAll : Prop := ∀ (S O : Type), SpecPathRules (S := S) (O := O)
theorem specPathRulesAll_proven : SpecPathRulesAll := fun _ _ => specPathRules_proven

def ChildPathRulesAll : Prop := ∀ (S O : Type), ChildPathRules (S := S) (O := O)
theorem childPathRulesAll_proven : ChildPathRulesAll := fun _ _ => childPathRules_proven

def OrphanRulesAll : Prop := ∀ (S O : Type), OrphanRules (S := S) (O := O)
theorem orphanRulesAll_proven : OrphanRulesAll := fun _ _ => orphanRules_proven

def CompatRulesAll : Prop := ∀ (S O : Type), CompatRules (S := S) (O := O) ∧ SuppressRules (S := S) (O := O)
theorem compatRulesAll_proven : CompatRulesAll := fun _ _ => ⟨compatRules_proven, suppressRules_proven⟩

def DefaultsRulesAll : Prop := ∀ (S O : Type), DefaultsRules (S := S) (O := O)
theorem defaultsRulesAll_proven : DefaultsRulesAll := fun _ _ => defaultsRules_proven

def GetResourceReaderRulesAll : Prop := ∀ (S O : Type), GetResourceReaderRules (S := S) (O := O)
theorem getResourceReaderRulesAll_proven : GetResourceReaderRulesAll := fun _ _ => getResourceReaderRules_proven

def FromPackageRulesAll : Prop := ∀ (S O : Type), FromPackageRules (S := S) (O := O)
theorem fromPackageRulesAll_proven : FromPackageRulesAll := fun _ _ => fromPackageRules_proven

def ResolveRulesAll : Prop := ∀ (S O : Type), ResolveRules (S := S) (O := O)
theorem resolveRulesAll_proven : ResolveRulesAll := fun _ _ => resolveRules_proven

def GetResourceRulesAll : Prop := ∀ (S O : Type), GetResourceRules (S := S) (O := O)
theorem getResourceRulesAll_proven : GetResourceRulesAll := fun _ _ => getResourceRules_proven

def OpenReadRulesAll : Prop := ∀ (S O : Type), OpenReadRules (S := S) (O := O)
theorem openReadRulesAll_proven : OpenReadRulesAll := fun _ _ => openReadRules_proven

def IsResourceContentsRulesAll : Prop := ∀ (S O : Type), IsResourceContentsRules (S := S) (O := O)
theorem isResourceContentsRulesAll_proven : IsResourceContentsRulesAll := fun _ _ => isResourceContentsRules_proven

def ReadRulesAll : Prop := ∀ (S O : Type), ReadRules (S := S) (O := O)
theorem readRulesAll_proven : ReadRulesAll := fun _ _ => readRules_proven

def JoinpathRulesAll : Prop := ∀ (S O : Type), JoinpathRules (S := S) (O := O)
theorem joinpathRulesAll_proven : JoinpathRulesAll := fun _ _ => joinpathRules_proven

def TrResRulesAll : Prop := ∀ (S O : Type), TrResRules (S := S) (O := O)
theorem trResRulesAll_proven : TrResRulesAll := fun _ _ => trResRules_proven

def JoinpathNoStopIterationAll : Prop := ∀ (S O : Type), JoinpathNoStopIteration (S := S) (O := O)
theorem joinpathNoStopIterationAll_refuted : ¬ JoinpathNoStopIterationAll :=
  fun h => joinpathNoStopIteration_refuted (h Unit Unit)

def resEntries : List Entry := [
  { id := "importsys-res-wrap-spec", pyFile := "Lib/importlib/resources/_adapters.py"
    pyFns := ["SpecLoaderAdapter.__init__", "wrap_spec"]
    statement := "SpecLoaderAdapter(spec, adapter) calls adapter(spec) (its exception propagating) and keeps spec and the result as loader; wrap_spec(package) reads package.__spec__ (exception propagating, nothing called) and builds SpecLoaderAdapter(spec, TraversableResourcesLoader), i.e. loader = TraversableResourcesLoader(spec)."
    source := "Lib/importlib/resources/_adapters.py:12-14, 163-168"
    status := .proven, prop := ``SlaRulesAll, thm := some ``slaRulesAll_proven
    notes := "Wrong-function test: storing adapter instead of adapter(spec) fails clause 1; reading __spec__ lazily (not before the adapter call) fails clause 3. Difftest rf (every files() call goes through wrap_spec)." },
  { id := "importsys-res-io-wrapper", pyFile := "Lib/importlib/resources/_adapters.py"
    pyFns := ["_io_wrapper"]
    statement := "_io_wrapper(file, mode, *args, **kwargs): mode == 'r' (its == and truth test may raise) gives TextIOWrapper(file, *args, **kwargs); else mode == 'rb' gives file; else format(mode) then ValueError(\"Invalid mode value '<mode>', only 'r' and 'rb' are supported\"); every exception propagates."
    source := "Lib/importlib/resources/_adapters.py:32-37"
    status := .proven, prop := ``IoWrapperRulesAll, thm := some ``ioWrapperRulesAll_proven
    notes := "Wrong-function test: testing 'rb' first fails clause 2's state (two == calls); returning file for 'r' fails clause 2; formatting with repr fails clause 5. Difftest rf with TextIOWrapper replaced by a logging function, modes 'r', 'rb', 'w'." },
  { id := "importsys-res-specpath", pyFile := "Lib/importlib/resources/_adapters.py"
    pyFns := ["CompatibilityFiles.SpecPath.iterdir", "CompatibilityFiles.SpecPath.joinpath",
      "CompatibilityFiles.SpecPath.open"]
    statement := "SpecPath: iterdir tests the reader's truth (raising propagates), a false reader is iter(()), a true one calls reader.contents() and iter() at once (each raising propagates) and yields ChildPath(reader, p) per item; joinpath(other) is OrphanPath(other) for a false reader and ChildPath(reader, other) for a true one; open(mode, ...) is _io_wrapper(reader.open_resource(None), mode, ...)."
    source := "Lib/importlib/resources/_adapters.py:56-79"
    status := .proven, prop := ``SpecPathRulesAll, thm := some ``specPathRulesAll_proven
    notes := "Wrong-function test: an iterdir calling contents() lazily fails clause 1 (state); passing other instead of None to open_resource fails clause 4; joinpath ignoring the reader's truth fails clause 2. Difftest rf (files() of a loader without a files() reader, then iterdir/joinpath/open/read_bytes/read_text)." },
  { id := "importsys-res-childpath", pyFile := "Lib/importlib/resources/_adapters.py"
    pyFns := ["CompatibilityFiles.ChildPath.is_file", "CompatibilityFiles.ChildPath.is_dir",
      "CompatibilityFiles.ChildPath.joinpath", "CompatibilityFiles.ChildPath.open"]
    statement := "ChildPath(reader, name): is_file is reader.is_resource(name) (any object); is_dir is not is_file() (exceptions of the call and of its truth test propagate); joinpath(other) is OrphanPath(name, other); open is _io_wrapper(reader.open_resource(name), mode, ...)."
    source := "Lib/importlib/resources/_adapters.py:94-110"
    status := .proven, prop := ``ChildPathRulesAll, thm := some ``childPathRulesAll_proven
    notes := "Wrong-function test: an is_dir returning is_file()'s object unnegated fails clause 2; joinpath with (other, name) order fails clause 3. Difftest rf (iterdir items, joinpath)." },
  { id := "importsys-res-orphan", pyFile := "Lib/importlib/resources/_adapters.py"
    pyFns := ["CompatibilityFiles.OrphanPath.__init__", "CompatibilityFiles.OrphanPath.joinpath",
      "CompatibilityFiles.OrphanPath.name"]
    statement := "OrphanPath(*parts) raises ValueError('Need at least one path part to construct a path') for no parts and keeps the parts otherwise; joinpath(other) appends other and never raises; the name is the last part, so the name of p.joinpath(o) is o."
    source := "Lib/importlib/resources/_adapters.py:118-136"
    status := .proven, prop := ``OrphanRulesAll, thm := some ``orphanRulesAll_proven
    notes := "Wrong-function test: name as the first part fails clause 3; joinpath prepending fails clause 2. Difftest rf (SpecPath.joinpath with a false reader)." },
  { id := "importsys-res-compat", pyFile := "Lib/importlib/resources/_adapters.py"
    pyFns := ["CompatibilityFiles._reader", "CompatibilityFiles._native",
      "CompatibilityFiles.__getattr__", "CompatibilityFiles.files"]
    statement := "CompatibilityFiles(spec)._reader reads spec.loader, looks up get_resource_reader, reads spec.name, calls it, and any exception of the four goes to suppress(AttributeError).__exit__: an AttributeError gives None, an exception group is split (split raising propagates; no rest gives None; a rest is raised), anything else propagates; _native is the reader when hasattr(reader, 'files') (an AttributeError from the lookup means False, other exceptions propagate) and the CompatibilityFiles otherwise; __getattr__(a) is getattr(_reader, a); files() evaluates _reader again and is SpecPath(spec, reader)."
    source := "Lib/importlib/resources/_adapters.py:144-160"
    status := .proven, prop := ``CompatRulesAll, thm := some ``compatRulesAll_proven
    notes := "Review fix: suppress's ExceptionGroup branch (Lib/contextlib.py:528-532) modelled (suppressExit, SuppressRules); a plain except AttributeError fails SuppressRules clause 2. Wrong-function test: catching every exception in _reader fails SuppressRules clause 3 (a ValueError must propagate); reading name before the method lookup fails clause 1's order; caching _reader fails the difftest log (files() calls get_resource_reader twice). Difftest rf." },
  { id := "importsys-res-get-resource-reader", pyFile := "Lib/importlib/resources/_common.py"
    pyFns := ["get_resource_reader"]
    statement := "get_resource_reader(package): package.__spec__ and spec.loader raising propagate; getattr(loader, 'get_resource_reader', None) gives None on AttributeError (other exceptions propagate); a None reader is None with spec.name not read; otherwise reader(spec.name), spec.name's exception propagating."
    source := "Lib/importlib/resources/_common.py:25-38"
    status := .proven, prop := ``GetResourceReaderRulesAll, thm := some ``getResourceReaderRulesAll_proven
    notes := "Wrong-function test: reading spec.name before the lookup fails clauses 3-4; swallowing a ValueError from the lookup fails clause 3. Difftest rf op get_resource_reader." },
  { id := "importsys-res-from-package", pyFile := "Lib/importlib/resources/_common.py"
    pyFns := ["_assert_spec", "from_package"]
    statement := "_assert_spec: a __spec__ of None raises TypeError(\"Cannot access resources for '<format(__name__)>' as it does not appear to correspond to an importable module (its __spec__ is None).\") after reading and formatting __name__; any other spec passes. from_package: _assert_spec, wrap_spec (reading __spec__ again), spec.loader, the get_resource_reader lookup, spec.name, the call and reader.files(), each step's exception propagating with nothing after it run."
    source := "Lib/importlib/resources/_common.py:74-98"
    status := .proven, prop := ``FromPackageRulesAll, thm := some ``fromPackageRulesAll_proven
    notes := "Mirrors the 3.15.2 bodies (_assert_spec is new in 3.15). Wrong-function test: using repr for the name fails clause 3 (format callback); skipping the second __spec__ read fails clause 6. Difftest rf (every op; __spec__ None, missing, raising)." },
  { id := "importsys-res-resolve", pyFile := "Lib/importlib/resources/_common.py"
    pyFns := ["_infer_caller", "resolve", "files"]
    statement := "_infer_caller: inspect.stack() raising propagates; the frame of the first entry whose filename differs from stack[0]'s (== and truth tested, exceptions propagating) and whose function is not 'wrapper' (tested only for entries the first test lets through), else StopIteration. resolve: singledispatch reads cand.__class__ (raising propagates) and dispatches on it over the registry object: default, str: import_module(cand), NoneType: resolve(_infer_caller().f_globals['__name__']) (each step's exception propagating); the default returns cand unchanged. files(anchor) is from_package(resolve(anchor))."
    source := "Lib/importlib/resources/_common.py:18-22, 41-71"
    status := .proven, prop := ``ResolveRulesAll, thm := some ``resolveRulesAll_proven
    notes := "Review fix: the wrapper's args[0].__class__ read (Lib/functools.py:1003) is modelled; dispatching on type(cand) without it fails clause 3. The two registered '_' implementations (cand: str, cand: None) are the str and NoneType branches, credited by hand since '_' also names as_file's registration. Fuel bounds the None recursion (resolve's fuel). Wrong-function test: testing 'wrapper' on every entry fails clause 2's state; a registry without NoneType fails clause 3. Difftest rf with module objects and an unimportable str anchor." },
  { id := "importsys-res-get-resource", pyFile := "Lib/importlib/resources/_functional.py"
    pyFns := ["_get_encoding_arg", "_get_resource"]
    statement := "_get_encoding_arg: a missing encoding with more than one path name is TypeError(\"'encoding' argument required with multiple path names\"), with at most one it is 'utf-8', a given one is returned as is; _get_resource: anchor None is TypeError('anchor must be module or string, got None') with nothing called, else files(anchor).joinpath(*path_names)."
    source := "Lib/importlib/resources/_functional.py:66-84"
    status := .proven, prop := ``GetResourceRulesAll, thm := some ``getResourceRulesAll_proven
    notes := "Wrong-function test: >= 1 instead of > 1 fails clause 2; joining the names one at a time fails clause 6 (one joinpath call with all names). Difftest rf." },
  { id := "importsys-res-open-read", pyFile := "Lib/importlib/resources/_functional.py"
    pyFns := ["open_binary", "open_text", "read_binary", "read_text"]
    statement := "open_binary/read_binary: _get_resource then .open('rb') / .read_bytes(); open_text/read_text: _get_encoding_arg first (its TypeError before the anchor is looked at), then _get_resource, then .open('r', encoding=enc, errors=errors) / .read_text(encoding=enc, errors=errors); every exception propagates."
    source := "Lib/importlib/resources/_functional.py:11-32"
    status := .proven, prop := ``OpenReadRulesAll, thm := some ``openReadRulesAll_proven
    notes := "Wrong-function test: checking the anchor before the encoding fails clause 1 (anchor None with two names and no encoding is the encoding TypeError); passing mode 'r' to read_text fails clause 4. Difftest rf." },
  { id := "importsys-res-is-resource-contents", pyFile := "Lib/importlib/resources/_functional.py"
    pyFns := ["is_resource", "contents"]
    statement := "is_resource: _get_resource(...).is_file(), a TraversalError from either step giving False and other exceptions propagating, the value returned as is; contents: warnings.warn('importlib.resources.contents is deprecated. Use files(anchor).iterdir() instead.', DeprecationWarning) with the default stacklevel 1 first, then _get_resource, iterdir() and iter() at once, giving the generator of .name (a StopIteration from .name becomes RuntimeError)."
    source := "Lib/importlib/resources/_functional.py:40-63"
    status := .proven, prop := ``IsResourceContentsRulesAll, thm := some ``isResourceContentsRulesAll_proven
    notes := "Review fix: the warn callback carries stacklevel; stacklevel=2 fails clause 2. Mirrors the 3.15.2 is_resource (try around _get_resource and is_file). Wrong-function test: catching only around is_file fails clause 1; warning after _get_resource fails clause 2's order. Difftest rf (contents drained with list())." },
  { id := "importsys-res-trav-read", pyFile := "Lib/importlib/resources/abc.py"
    pyFns := ["Traversable.read_bytes", "Traversable.read_text"]
    statement := "read_bytes: with self.open('rb') as strm: return strm.read(); read_text: with self.open(encoding=encoding, errors=errors) as strm: return strm.read(); the open call, __enter__, read, __exit__ and the truth test of __exit__'s result each propagate their exception; an exception from read with a true __exit__ result is suppressed and the method returns None."
    source := "Lib/importlib/resources/abc.py:86-100"
    status := .proven, prop := ``ReadRulesAll, thm := some ``readRulesAll_proven
    notes := "Mirrors the 3.15.2 read_text (keyword-only encoding and errors, no mode). Wrong-function test: passing mode 'r' to open in read_text fails clause 2; ignoring __exit__'s result fails clause 5. Difftest rf (read_bytes/read_text of ChildPath and SpecPath, files with scripted __enter__/__exit__)." },
  { id := "importsys-res-trav-joinpath", pyFile := "Lib/importlib/resources/abc.py"
    pyFns := ["Traversable.joinpath"]
    statement := "Traversable.joinpath(*descendants): none is self; otherwise the first path part of the descendants (converted lazily), then self.iterdir() and iter() at once, the first child whose .name == target (StopIteration inside becomes RuntimeError), TraversalError('Target not found during traversal.', target, rest) when none, else match.joinpath(*rest) with the method looked up before the rest is converted; descendants with no parts let StopIteration escape; a StopIteration from converting a descendant (its __fspath__) ends names there (a fresh StopIteration as target, or the rest truncated)."
    source := "Lib/importlib/resources/abc.py:114-137"
    status := .proven, prop := ``JoinpathRulesAll, thm := some ``joinpathRulesAll_proven
    notes := "Review fix: PurePosixPath runs inside map() in the generator, so its StopIteration ends names (FOR_ITER) instead of propagating (clauses 2 and 7). Smoke-tested on 3.15.2: TraversalError args ('Target not found during traversal.', 'x', ['y', 'z']) for joinpath('x/y', 'z'), RuntimeError for a name raising StopIteration, StopIteration for ''. Wrong-function test: converting every descendant before iterdir fails clause 4 (the state iterdir starts from); a TraversalError without the rest fails clause 4; taking the last match fails clause 5." },
  { id := "importsys-res-trav-resources", pyFile := "Lib/importlib/resources/abc.py"
    pyFns := ["TraversableResources.open_resource", "TraversableResources.is_resource",
      "TraversableResources.contents"]
    statement := "TraversableResources.open_resource(r) is self.files().joinpath(r).open('rb'), is_resource(p) is self.files().joinpath(p).is_file(), contents() is the .name generator over self.files().iterdir() (evaluated and iter()ed at once); each step's exception propagates."
    source := "Lib/importlib/resources/abc.py:179-189"
    status := .proven, prop := ``TrResRulesAll, thm := some ``trResRulesAll_proven
    notes := "Mirrors the 3.15.2 open_resource. Wrong-function test: open() without 'rb' fails clause 3; a contents calling iterdir lazily fails clause 5." },
  { id := "importsys-res-defaults", pyFile := "Lib/importlib/resources/_adapters.py"
    pyFns := ["SpecLoaderAdapter.__init__", "_io_wrapper", "CompatibilityFiles.SpecPath.open",
      "CompatibilityFiles.ChildPath.open", "Traversable.read_text", "open_text", "read_text"]
    statement := "Omitted arguments: SpecLoaderAdapter(spec) reads spec.loader for loader; _io_wrapper, SpecPath.open and ChildPath.open use mode 'r'; Traversable.read_text() opens with encoding=None, errors=None; open_text/read_text use errors='strict' and, with at most one path name and no encoding, call open('r', encoding='utf-8', errors='strict') / read_text(encoding='utf-8', errors='strict')."
    source := "Lib/importlib/resources/_adapters.py:12, 32, 78, 107; abc.py:93-94; _functional.py:16, 28"
    status := .proven, prop := ``DefaultsRulesAll, thm := some ``defaultsRulesAll_proven
    notes := "Review fix for the seven parameter-default rows. Wrong-function test: a default adapter lambda spec: spec gives loader = spec and fails clause 1; a default mode 'rb' fails clauses 2-3; encoding='utf-8' by default fails clause 4; errors='ignore' by default fails clause 5. Difftest rf calls open_text/read_text without errors, and read_text()/open() of ChildPath and SpecPath without arguments." },
  { id := "importsys-res-joinpath-stopiteration", pyFile := "Lib/importlib/resources/abc.py"
    pyFns := ["Traversable.joinpath"]
    statement := "Traversable.joinpath never lets StopIteration escape (pathlib's joinpath('') and joinpath('.') return the path itself)."
    source := "Traversable.joinpath docstring; python/importlib_resources#263 (maintainer: \"you shouldn't get a StopIteration by attempting to join a path\")"
    status := .refuted, prop := ``JoinpathNoStopIterationAll, thm := some ``joinpathNoStopIterationAll_refuted
    bug := some "importsys-resources-joinpath-stopiteration"
    notes := "Duplicate of gh-106614 (closed, unsupported use) and importlib_resources#263. Counterexample joinpath(''); files(namespace package) / '.' reproduces on 3.15.2 and main, and inside map() silently truncates the iteration." }
]

end PyLean.ImportSys.Rsrc
