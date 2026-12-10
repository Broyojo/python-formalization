import PyLean.Registry
import PyLean.ImportSys.ResAdaptersProps
import PyLean.ImportSys.ResCommonProps
import PyLean.ImportSys.ResAbcProps
import PyLean.ImportSys.ResDefaults
import PyLean.ImportSys.ResReadersProps
import PyLean.ImportSys.ResTempProps
import PyLean.ImportSys.ResKnotProps
import PyLean.ImportSys.ResBind
import PyLean.ImportSys.ResBugs
import PyLean.ImportSys.ResMplexProps
import PyLean.ImportSys.ResMplexFix
import PyLean.ImportSys.ResMplexReent

/-!
Registry entries for `importlib.resources` (`Lib/importlib/resources/{_adapters,_common,
_functional,abc}.py`, CPython 3.15.2). Model: `ImportSys/Resources.lean` (bodies over any
dispatcher), `ImportSys/ResKnot.lean` (the dispatcher for the classes of `_adapters.py`), `ImportSys/ResMplex.lean` (`OrderedDict.fromkeys`, `tee`, `groupby`, `only` and the `MultiplexedPath`/`NamespaceReader` bodies; properties in `ResMplexProps.lean`).
Difftest: `rf` in `difftest/importsys_res.py` (scripted modules, specs, loaders, readers and
files; every attribute read, call, truth test, iteration, `==`, `with` and `TextIOWrapper`
logged and compared in order).
-/

namespace PyLean.ImportSys.Rsrc

open PyLean.Registry

/-! Closed statements: each rule set for every state type `S` and object type `O`. -/

def SlaRulesAll : Prop := ∀ (S O : Type), SlaRules (S := S) (O := O)
theorem slaRulesAll_proven : SlaRulesAll := fun _ _ => slaRules_proven

def IoWrapperRulesAll : Prop := ∀ (S O : Type), IoWrapperRules (S := S) (O := O) ∧
  IoWrapperCallRules (S := S) (O := O) ∧ XModeBindRules (O := O)
theorem ioWrapperRulesAll_proven : IoWrapperRulesAll :=
  fun _ _ => ⟨ioWrapperRules_proven, ioWrapperCallRules_proven, xModeBindRules_proven⟩

def SpecPathRulesAll : Prop := ∀ (S O : Type), SpecPathRules (S := S) (O := O) ∧
  KnotOpenRules (S := S) (O := O) ∧ PathInitRules (S := S) (O := O) ∧ Init2BindRules (O := O) ∧
  XModeBindRules (O := O)
theorem specPathRulesAll_proven : SpecPathRulesAll := fun _ _ => ⟨specPathRules_proven,
  knotOpenRules_proven, pathInitRules_proven, init2BindRules_proven, xModeBindRules_proven⟩

def ChildPathRulesAll : Prop := ∀ (S O : Type), ChildPathRules (S := S) (O := O) ∧
  KnotOpenRules (S := S) (O := O) ∧ PathInitRules (S := S) (O := O) ∧ Init2BindRules (O := O) ∧
  XModeBindRules (O := O)
theorem childPathRulesAll_proven : ChildPathRulesAll := fun _ _ => ⟨childPathRules_proven,
  knotOpenRules_proven, pathInitRules_proven, init2BindRules_proven, xModeBindRules_proven⟩

def OrphanRulesAll : Prop := ∀ (S O : Type), OrphanRules (S := S) (O := O)
theorem orphanRulesAll_proven : OrphanRulesAll := fun _ _ => orphanRules_proven

def CompatRulesAll : Prop := ∀ (S O : Type), CompatRules (S := S) (O := O) ∧ SuppressRules (S := S) (O := O) ∧
  AdapterLookupRules (S := S) (O := O)
theorem compatRulesAll_proven : CompatRulesAll :=
  fun _ _ => ⟨compatRules_proven, suppressRules_proven, adapterLookupRules_proven⟩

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

def FileReaderRulesAll : Prop := ∀ (S O : Type), FileReaderRules (S := S) (O := O)
theorem fileReaderRulesAll_proven : FileReaderRulesAll := fun _ _ => fileReaderRules_proven

def ZipReaderRulesAll : Prop :=
  ∀ (S O : Type), Unpack3Rules (S := S) (O := O) ∧ ZipReaderRules (S := S) (O := O)
theorem zipReaderRulesAll_proven : ZipReaderRulesAll :=
  fun _ _ => ⟨unpack3Rules_proven, zipReaderRules_proven⟩

def MplexRulesAll : Prop := ∀ (S O : Type), MplexRules (S := S) (O := O)
theorem mplexRulesAll_proven : MplexRulesAll := fun _ _ => mplexRules_proven

def NsResolveRulesAll : Prop := ZipCandExamples ∧ ∀ (S O : Type), NsResolveRules (S := S) (O := O)
theorem nsResolveRulesAll_proven : NsResolveRulesAll :=
  ⟨zipCandExamples_proven, fun _ _ => nsResolveRules_proven⟩

def EnsureRulesAll : Prop := ∀ (S O : Type), EnsureRules (S := S) (O := O)
theorem ensureRulesAll_proven : EnsureRulesAll := fun _ _ => ensureRules_proven

def OnlyAll : Prop := ∀ (S O : Type), OnlyRules (S := S) (O := O) ∧ OnlyBindRules (S := S) (O := O)
theorem onlyAll_proven : OnlyAll := fun _ _ => ⟨onlyRules_proven, onlyBindRules_proven⟩
def RemoveDupAll : Prop := ∀ (S O : Type), RemoveDupRules (S := S) (O := O) ∧ RemoveDupFix (S := S) (O := O)
theorem removeDupAll_proven : RemoveDupAll := fun _ _ => ⟨removeDupRules_proven, removeDupFix_proven⟩
def MplexInitAll : Prop := ∀ (S O : Type), MplexInitRules (S := S) (O := O)
theorem mplexInitAll_proven : MplexInitAll := fun _ _ => mplexInitRules_proven
def IterdirAll : Prop := ∀ (S O : Type), IterdirRules (S := S) (O := O) ∧ IterdirFix (S := S) (O := O) ∧
  IterdirReentRules (S := S) (O := O) ∧ IterdirLensRules (S := S) (O := O)
theorem iterdirAll_proven : IterdirAll := fun _ _ =>
  ⟨iterdirRules_proven, iterdirFix_proven, iterdirReentRules_proven, iterdirLensRules_proven⟩
def FollowAll : Prop := ∀ (S O : Type), FollowRules (S := S) (O := O)
theorem followAll_proven : FollowAll := fun _ _ => followRules_proven
def MplexJoinAll : Prop := ∀ (S O : Type), MplexJoinRules (S := S) (O := O)
theorem mplexJoinAll_proven : MplexJoinAll := fun _ _ => mplexJoinRules_proven
def NsInitAll : Prop := ∀ (S O : Type), NsInitRules (S := S) (O := O)
theorem nsInitAll_proven : NsInitAll := fun _ _ => nsInitRules_proven

def SimpleRulesAll : Prop := ∀ (S O : Type), SimpleRules (S := S) (O := O) ∧
  RhRules (S := S) (O := O) ∧ Init2BindRules (O := O) ∧ XModeBindRules (O := O)
theorem simpleRulesAll_proven : SimpleRulesAll := fun _ _ =>
  ⟨simpleRules_proven, rhRules_proven, init2BindRules_proven, xModeBindRules_proven⟩

def TempfileRulesAll : Prop := ∀ (S O : Type), TempfileRules (S := S) (O := O) ∧
  TempfileCallRules (S := S) (O := O)
theorem tempfileRulesAll_proven : TempfileRulesAll :=
  fun _ _ => ⟨tempfileRules_proven, tempfileCallRules_proven⟩

def AsFileRulesAll : Prop := ∀ (S O : Type), AsFileRules (S := S) (O := O)
theorem asFileRulesAll_proven : AsFileRulesAll := fun _ _ => asFileRules_proven

def TempDirRulesAll : Prop := ∀ (S O : Type), TempDirRules (S := S) (O := O)
theorem tempDirRulesAll_proven : TempDirRulesAll := fun _ _ => tempDirRules_proven

def KnotAdapterRulesAll : Prop :=
  ∀ (S O : Type), AdapterLookupRules (S := S) (O := O) ∧ TrlRules (S := S) (O := O) ∧
    GrrBindRules (S := S) (O := O)
theorem knotAdapterRulesAll_proven : KnotAdapterRulesAll :=
  fun _ _ => ⟨adapterLookupRules_proven, trlRules_proven, grrBindRules_proven⟩

def TruedivRulesAll : Prop := ∀ (S O : Type), TruedivRules (S := S) (O := O)
theorem truedivRulesAll_proven : TruedivRulesAll := fun _ _ => truedivRules_proven

def resEntries : List Entry := [
  { id := "importsys-res-wrap-spec", pyFile := "Lib/importlib/resources/_adapters.py"
    pyFns := ["SpecLoaderAdapter.__init__", "wrap_spec"]
    statement := "SpecLoaderAdapter(spec, adapter) calls adapter(spec) (its exception propagating) and keeps spec and the result as loader; wrap_spec(package) reads package.__spec__ (exception propagating, nothing called) and builds SpecLoaderAdapter(spec, TraversableResourcesLoader), i.e. loader = TraversableResourcesLoader(spec)."
    source := "Lib/importlib/resources/_adapters.py:12-14, 163-168"
    status := .proven, prop := ``SlaRulesAll, thm := some ``slaRulesAll_proven
    notes := "Wrong-function test: storing adapter instead of adapter(spec) fails clause 1; reading __spec__ lazily (not before the adapter call) fails clause 3. Difftest rf (every files() call goes through wrap_spec)." },
  { id := "importsys-res-io-wrapper", pyFile := "Lib/importlib/resources/_adapters.py"
    pyFns := ["_io_wrapper"]
    statement := "_io_wrapper(file, mode, *args, **kwargs): mode == 'r' (its == and truth test may raise) gives TextIOWrapper(file, *args, **kwargs); else mode == 'rb' gives file; else format(mode) then ValueError(\"Invalid mode value '<mode>', only 'r' and 'rb' are supported\"); every exception propagates. The call _io_wrapper(*args, **kwargs) binds file and mode as CPython does: mode defaults to 'r', a second positional argument or mode= is the mode, extra positional arguments go to *args; 'got multiple values for argument', 'missing 1 required positional argument: 'file'' raise TypeError before the body."
    source := "Lib/importlib/resources/_adapters.py:32-37; Python/ceval.c:1738-1959"
    status := .proven, prop := ``IoWrapperRulesAll, thm := some ``ioWrapperRulesAll_proven
    notes := "Wrong-function test: testing 'rb' first fails clause 2's state (two == calls); returning file for 'r' fails clause 2; formatting with repr fails clause 5. Difftest rf with TextIOWrapper replaced by a logging function, modes 'r', 'rb', 'w'. Review fix (binding): IoWrapperCallRules and XModeBindRules mirror initialize_locals (ceval.c: keyword loop, then too-many-positional, then missing); a binder that lets mode= override a positional mode fails the multiple-values clause; dropping the default fails the [file] clause. Difftest rd op io_wrapper with 0-3 positional arguments and file/mode/other keywords." },
  { id := "importsys-res-specpath", pyFile := "Lib/importlib/resources/_adapters.py"
    pyFns := ["CompatibilityFiles.SpecPath.iterdir", "CompatibilityFiles.SpecPath.joinpath",
      "CompatibilityFiles.SpecPath.open", "CompatibilityFiles.SpecPath.__init__"]
    statement := "SpecPath: iterdir tests the reader's truth (raising propagates), a false reader is iter(()), a true one calls reader.contents() and iter() at once (each raising propagates) and yields ChildPath(reader, p) per item; joinpath(other) is OrphanPath(other) for a false reader and ChildPath(reader, other) for a true one; open(mode, ...) is _io_wrapper(reader.open_resource(None), mode, ...), with open's own arguments bound first (mode='r'; a positional mode plus mode=, or self=, is CPython's TypeError before open_resource is looked up). SpecPath(spec, reader) binds positionally or by keyword and stores _spec and _reader; missing/surplus arguments are CPython's TypeErrors."
    source := "Lib/importlib/resources/_adapters.py:51-79; Python/ceval.c:1738-1959"
    status := .proven, prop := ``SpecPathRulesAll, thm := some ``specPathRulesAll_proven
    notes := "Wrong-function test: an iterdir calling contents() lazily fails clause 1 (state); passing other instead of None to open_resource fails clause 4; joinpath ignoring the reader's truth fails clause 2. Difftest rf (files() of a loader without a files() reader, then iterdir/joinpath/open/read_bytes/read_text). Review fix: open's binding (KnotOpenRules: open(mode, mode=...) must raise 'got multiple values for argument 'mode'' and call nothing; a model forwarding both fails it) and __init__ (PathInitRules: each field read back through attribute lookup; swapping spec and reader fails the _spec clause; a missing argument is the exact message). Difftest rf then-calls with mode=/self= keywords; rd op sp_new." },
  { id := "importsys-res-childpath", pyFile := "Lib/importlib/resources/_adapters.py"
    pyFns := ["CompatibilityFiles.ChildPath.is_file", "CompatibilityFiles.ChildPath.is_dir",
      "CompatibilityFiles.ChildPath.joinpath", "CompatibilityFiles.ChildPath.open",
      "CompatibilityFiles.ChildPath.__init__"]
    statement := "ChildPath(reader, name): is_file is reader.is_resource(name) (any object); is_dir is not is_file() (exceptions of the call and of its truth test propagate); joinpath(other) is OrphanPath(name, other); open is _io_wrapper(reader.open_resource(name), mode, ...) after binding its own arguments (mode='r'; duplicates are CPython's TypeError); ChildPath(reader, name) stores _reader and _name, and name reads _name."
    source := "Lib/importlib/resources/_adapters.py:86-110; Python/ceval.c:1738-1959"
    status := .proven, prop := ``ChildPathRulesAll, thm := some ``childPathRulesAll_proven
    notes := "Wrong-function test: an is_dir returning is_file()'s object unnegated fails clause 2; joinpath with (other, name) order fails clause 3. Review fix: open's binding (KnotOpenRules) and __init__ (PathInitRules: ChildPath(r, n, reader=v) is 'got multiple values for argument 'reader''; storing name in _reader fails the readback clauses). Difftest rf (iterdir items, joinpath, open with keywords); rd op cp_new." },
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
    statement := "CompatibilityFiles(spec)._reader reads spec.loader, looks up get_resource_reader, reads spec.name, calls it, and any exception of the four goes to suppress(AttributeError).__exit__: an AttributeError gives None, an exception group is split (split raising propagates; no rest gives None; a rest is raised), anything else propagates; _native is the reader when hasattr(reader, 'files') (an AttributeError from the lookup means False, other exceptions propagate) and the CompatibilityFiles otherwise; __getattr__(a) is getattr(_reader, a), reached only for names the class does not have (__class__ is CompatibilityFiles, class attributes such as SpecPath or __init__ come from the class, _reader raising AttributeError falls back to __getattr__('_reader')); files() evaluates _reader again and is SpecPath(spec, reader)."
    source := "Lib/importlib/resources/_adapters.py:144-160"
    status := .proven, prop := ``CompatRulesAll, thm := some ``compatRulesAll_proven
    notes := "Review fix: suppress's ExceptionGroup branch (Lib/contextlib.py:528-532) modelled (suppressExit, SuppressRules); a plain except AttributeError fails SuppressRules clause 2. Wrong-function test: catching every exception in _reader fails SuppressRules clause 3 (a ValueError must propagate); reading name before the method lookup fails clause 1's order; caching _reader fails the difftest log (files() calls get_resource_reader twice); delegating every name (including __class__ and SpecPath) to __getattr__ fails CompatRules' class-attribute clauses (AdapterLookupRules). Difftest rf, op adapter_get over class, instance and delegated names." },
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
    statement := "Omitted arguments: SpecLoaderAdapter(spec) reads spec.loader for loader; _io_wrapper, SpecPath.open and ChildPath.open use mode 'r' (bound as CPython binds: with a positional mode and **kwargs free of file/self it is that mode); Traversable.read_text() opens with encoding=None, errors=None; open_text/read_text use errors='strict' and, with at most one path name and no encoding, call open('r', encoding='utf-8', errors='strict') / read_text(encoding='utf-8', errors='strict')."
    source := "Lib/importlib/resources/_adapters.py:12, 32, 78, 107; abc.py:93-94; _functional.py:16, 28"
    status := .proven, prop := ``DefaultsRulesAll, thm := some ``defaultsRulesAll_proven
    notes := "Review fix for the seven parameter-default rows. Wrong-function test: a default adapter lambda spec: spec gives loader = spec and fails clause 1; a default mode 'rb' fails clauses 2-3; encoding='utf-8' by default fails clause 4; errors='ignore' by default fails clause 5. Difftest rf calls open_text/read_text without errors, and read_text()/open() of ChildPath and SpecPath without arguments; rd io_wrapper with one argument. The mode default now goes through the binding model (bindXMode_one), so a binder defaulting to 'rb' fails clause 2." },
  { id := "importsys-res-joinpath-stopiteration", pyFile := "Lib/importlib/resources/abc.py"
    pyFns := ["Traversable.joinpath"]
    statement := "Traversable.joinpath never lets StopIteration escape (pathlib's joinpath('') and joinpath('.') return the path itself)."
    source := "Traversable.joinpath docstring; python/importlib_resources#263 (maintainer: \"you shouldn't get a StopIteration by attempting to join a path\")"
    status := .refuted, prop := ``JoinpathNoStopIterationAll, thm := some ``joinpathNoStopIterationAll_refuted
    bug := some "importsys-resources-joinpath-stopiteration"
    notes := "Duplicate of gh-106614 (closed, unsupported use) and importlib_resources#263. Counterexample joinpath(''); files(namespace package) / '.' reproduces on 3.15.2 and main, and inside map() silently truncates the iteration." },
  { id := "importsys-res-file-reader", pyFile := "Lib/importlib/resources/readers.py"
    pyFns := ["FileReader.__init__", "FileReader.resource_path", "NamespaceReader.resource_path"]
    statement := "FileReader(loader) reads loader.path, calls pathlib.Path on it, reads .parent, each raising step stopping the rest, and stores the parent; resource_path(r) is str(self.path.joinpath(r)), the joinpath and str() exceptions propagating."
    source := "Lib/importlib/resources/readers.py:22-31, 175-181"
    status := .proven, prop := ``FileReaderRulesAll, thm := some ``fileReaderRulesAll_proven
    notes := "Difftest rd (fr_init, fr_rp, ns_rp) with a logging pathlib.Path. Wrong-function test: storing the Path itself (not .parent) fails clause 4; returning the joinpath object without str() fails clause 7; joinpath with extra arguments fails clause 5." },
  { id := "importsys-res-zip-reader", pyFile := "Lib/importlib/resources/readers.py"
    pyFns := ["ZipReader.__init__", "ZipReader.files", "ZipReader.open_resource", "ZipReader.is_resource"]
    statement := "ZipReader.__init__ reads loader.prefix, replaces backslashes, calls is_package(module) and tests it; for a package it unpacks module.rpartition('.') (UNPACK_SEQUENCE 3: tuple/str by length; a non-iterable value is TypeError 'cannot unpack non-iterable X object'; other objects iterated with up to four next() calls, ending early 'not enough values to unpack (expected 3, got i)', a fourth item 'too many values to unpack (expected 3, got n)' for an exact list/tuple/dict of size n and '(expected 3)' otherwise) and does prefix += name + '/'; archive is read last. files() is zipfile.Path(archive, prefix); open_resource turns a KeyError into FileNotFoundError(args[0]) (IndexError without arguments), other exceptions pass; is_resource returns is_file()'s object when it is false, else exists()."
    source := "Lib/importlib/resources/readers.py:37-60; Python/ceval.c UNPACK_SEQUENCE"
    status := .proven, prop := ``ZipReaderRulesAll, thm := some ``zipReaderRulesAll_proven
    notes := "Difftest rd (zr_init with scripted rpartition tuples, strs and objects and __add__/__iadd__; zr_files; zr_open and zr_isres through a ZipReader subclass whose files() is a scripted object). Wrong-function test: reading archive before prefix, or rpartition before the is_package truth test, fails clause 1; zipfile.Path(prefix, archive) fails clause 2; catching every exception fails clause 5; and-ing to a bool fails the is_file-false clause. Review fix: the unpacking messages (Unpack3Rules, smoke-tested on 3.15.2 with a plain object, [1,2,3,4], a 5-tuple, a 4-key dict, a list subclass, an iterator, 'abcd'); a model always printing '(expected 3)' fails the exact-list clause, one printing the count for an iterator fails the last clause. Difftest rd zr_init with rpartition returning tuples of length 0-5, a non-iterable object, exact lists and dicts." },
  { id := "importsys-res-mplex", pyFile := "Lib/importlib/resources/readers.py"
    pyFns := ["MultiplexedPath.__repr__", "MultiplexedPath.read_bytes", "MultiplexedPath.read_text",
      "MultiplexedPath.open", "MultiplexedPath.name"]
    statement := "MultiplexedPath.__repr__ formats every path in order before joining (a StopIteration from __format__ becomes RuntimeError); read_bytes/read_text/open raise FileNotFoundError(repr + ' is not a file') after the repr's own exceptions; name is self._paths[0].name (IndexError when empty)."
    source := "Lib/importlib/resources/readers.py:85-89, 124-133"
    status := .proven, prop := ``MplexRulesAll, thm := some ``mplexRulesAll_proven
    notes := "Difftest rd (mp_repr, mp_nf over all three methods, mp_name) with __format__ returning or raising. Wrong-function test: dropping the quotes or the separator fails clause 2; letting StopIteration through fails clause 1; returning None from read_bytes fails clause 4." },
  { id := "importsys-res-ns-resolve", pyFile := "Lib/importlib/resources/readers.py"
    pyFns := ["NamespaceReader._resolve", "NamespaceReader._candidate_paths",
      "NamespaceReader._resolve_zip_path"]
    statement := "NamespaceReader._resolve(path_str): pathlib.Path(path_str) first and, only if its is_dir() is false, zipfile.Path(root, inner) for each separator from the last, each inside suppress(FileNotFoundError, IsADirectoryError, NotADirectoryError, PermissionError) (others propagate, StopIteration as RuntimeError; an exception group is split by those classes: a raising split propagates, no rest is suppressed, a rest is raised); the first candidate whose is_dir() is true, else None. The candidate split matches the docstring examples."
    source := "Lib/importlib/resources/readers.py:142-173"
    status := .proven, prop := ``NsResolveRulesAll, thm := some ``nsResolveRulesAll_proven
    notes := "Difftest rd (ns_resolve over docstring-like strings with zipfile.Path raising each suppressed class and others). Wrong-function test: separators from the first fails the examples; suppressing every OSError fails clause 9; trying zip candidates before the plain path fails clause 3. Review fix: suppress's ExceptionGroup branch in _resolve_zip_path (the group clause); treating a group of FileNotFoundError as unsuppressed fails it. Difftest rd with ExceptionGroup([FileNotFoundError]) and mixed groups." },
  { id := "importsys-res-ensure", pyFile := "Lib/importlib/resources/readers.py"
    pyFns := ["_ensure_traversable"]
    statement := "_ensure_traversable(path) returns path unchanged unless isinstance(path, str) (exact or subclass str, or a __class__ that is a str subclass; AttributeError from __class__ means false, others propagate); a str warns DeprecationWarning with stacklevel 3 and returns pathlib.Path(path)."
    source := "Lib/importlib/resources/readers.py:187-202; Objects/abstract.c:2603-2622"
    status := .proven, prop := ``EnsureRulesAll, thm := some ``ensureRulesAll_proven
    notes := "Difftest rd (ensure with str, objects, __class__ raising or returning a str subclass). Wrong-function test: an exact type check misses the __class__ clause; stacklevel 2 fails clauses 1-2; converting non-strings fails clause 6." },
  { id := "importsys-res-simple", pyFile := "Lib/importlib/resources/simple.py"
    pyFns := ["SimpleReader.name", "ResourceContainer.iterdir", "ResourceHandle.open",
      "ResourceHandle.__init__"]
    statement := "SimpleReader.name is self.package.split('.')[-1]; ResourceContainer.iterdir reads and iterates self.reader.resources and calls and iterates children() at once, and draining it raises the abstract-class TypeError at the first resource (ResourceHandle) or child (ResourceContainer); TraversableReader.files() always raises that TypeError; ResourceHandle.open reads self.parent, its .reader, looks up .open_binary, then reads self.name (a subclass's property getter runs here), then calls open_binary(name), each step's exception propagating and stopping the rest, and wraps the stream in TextIOWrapper(stream, *args, **kwargs) unless 'b' in mode, its mode defaulting to 'r' through CPython's binding; ResourceHandle.__init__(parent, name) binds its arguments (TypeError for missing/surplus/duplicates before any store), then sets parent and then name through the subclass's slot for each: an instance-dict store, a property without setter (AttributeError \"property 'name' of 'C' object has no setter\"), or a setter whose exception stops __init__."
    source := "Lib/importlib/resources/simple.py:45-47, 64-67, 78-80, 88-92, 105-106; abc.py:80-81, 162-163"
    status := .proven, prop := ``SimpleRulesAll, thm := some ``simpleRulesAll_proven
    notes := "Difftest rd (simple_name, rc_list on the iterdir body, tr_files, rh_open on a concrete subclass). Wrong-function test: a lazy resources read fails the iterdir clause order; yielding handles fails the drain clauses; wrapping when mode has 'b' fails the open clause. Review fix: RhRules (ResBind.lean). Smoke-tested on 3.15.2: a subclass with a getter-only name property raises \"property 'name' of 'RH3' object has no setter\". Wrong-function test: setting name before parent fails the desc/desc clause's order; ignoring the slot (always storing) fails the roProp clause; a default mode 'rb' fails the open clause. Difftest rd ops rh_init (dict, getter-only property, logging setter that may raise) and rh_open with mode= keywords. Review fix (open): rhOpen takes self and reads self.parent and self.name through the dispatcher in bytecode order (parent, reader, open_binary lookup, name, call); smoke-tested on 3.15.2 with logging properties (order self.parent, parent.reader, reader.open_binary, self.name; a KeyError from the name getter propagates). Wrong-function test: reading name before the open_binary lookup fails the open_binary-error clause (its state); swallowing the getter exception fails the name-error clause. Difftest rd rh_open over RH (dict), RHn (logging name property that may raise) and RHnp (logging parent property too)." },
  { id := "importsys-res-tempfile", pyFile := "Lib/importlib/resources/_common.py"
    pyFns := ["_tempfile", "_temp_file"]
    statement := "with _tempfile(reader, suffix) as p: body(p): mkstemp first; reader() then os.write inside try/finally os.close; pathlib.Path(raw_path); after the block, or after any exception from reader, write, close or Path, _os_remove(raw_path) runs (FileNotFoundError ignored, other errors replacing the outcome). _temp_file reads path.read_bytes then path.name. The call _tempfile(*args, **kwargs) binds (reader, suffix='', *, _os_remove=os.remove) as CPython does; a binding TypeError raises before mkstemp."
    source := "Lib/importlib/resources/_common.py:101-129; Lib/contextlib.py:132-176"
    status := .proven, prop := ``TempfileRulesAll, thm := some ``tempfileRulesAll_proven
    notes := "Every exit path after mkstemp removes the file (afterRemove in each clause). Difftest rd (tempfile, temp_file) with fake mkstemp/os.write/os.close and a scripted _os_remove. Wrong-function test: removing only on success fails clauses 2-6; skipping close after a failed write fails clause 3; calling reader before mkstemp fails clause 1. Review fix: TempfileCallRules (suffix default '', _os_remove default os.remove and keyword-only, the five binding errors with CPython's messages); a model with suffix default None fails clause 1. Difftest rd op tempfile with 0-3 positional arguments and suffix/_os_remove/reader/unknown keywords." },
  { id := "importsys-res-as-file", pyFile := "Lib/importlib/resources/_common.py"
    pyFns := ["_is_present_dir", "as_file"]
    statement := "_is_present_dir returns is_dir()'s object, False on FileNotFoundError (exception groups split), other errors propagating; as_file reads path.__class__ and dispatches: a pathlib.Path runs the block on itself (the `_` registration); otherwise _temp_dir(path) if _is_present_dir(path) is true, else _temp_file(path)."
    source := "Lib/importlib/resources/_common.py:132-160"
    status := .proven, prop := ``AsFileRulesAll, thm := some ``asFileRulesAll_proven
    notes := "The pathlib.Path registration `_` (_common.py:154-160) is the dispatch = .path clause (credited by hand). Difftest rd (is_present_dir, as_file with a real PosixPath and scripted objects). Wrong-function test: bool() of is_dir fails clause 1; temp_file for a directory fails the true clause." },
  { id := "importsys-res-functional-path", pyFile := "Lib/importlib/resources/_functional.py"
    pyFns := ["path"]
    statement := "with path(anchor, *names) as p: body(p) is _get_resource(anchor, names) (its exception propagating, no file made) and then as_file of the result."
    source := "Lib/importlib/resources/_functional.py:35-37"
    status := .proven, prop := ``AsFileRulesAll, thm := some ``asFileRulesAll_proven
    notes := "The last two clauses of AsFileRules. Difftest rd (fpath). Wrong-function test: as_file(anchor) ignoring the names fails the last clause." },
  { id := "importsys-res-tempdir", pyFile := "Lib/importlib/resources/_common.py"
    pyFns := ["_temp_path", "_temp_dir", "_write_contents"]
    statement := "_temp_path: with dir as result: yield pathlib.Path(result), with every enter/exit outcome; _write_contents looks up target.joinpath, reads source.name, calls, then mkdir and recurses over iterdir() for a directory, else write_bytes(source.read_bytes()), returning the child; _temp_dir asserts path.is_dir(), then drives _temp_path(TemporaryDirectory()) around _write_contents and the block, with every __exit__ outcome (a suppressed error before the yield giving RuntimeError(\"generator didn't yield\"), a suppressed block error None)."
    source := "Lib/importlib/resources/_common.py:163-191; Lib/contextlib.py:132-176"
    status := .proven, prop := ``TempDirRulesAll, thm := some ``tempDirRulesAll_proven
    notes := "Difftest rd (temp_path, temp_dir) with scripted __enter__/__exit__ and a fake TemporaryDirectory. Wrong-function test: reading read_bytes before looking up write_bytes fails clause 2; not handing the block's exception to dir.__exit__ fails clause 1; treating a suppressed write error as None fails clause 3. Review fix: the truth test of __exit__'s result raising (in _temp_path and _temp_dir, propagated through PEP 479) and _write_contents' every failure point (joinpath lookup, name, the call, is_dir and its truth, write_bytes lookup, read_bytes, the write; mkdir, iterdir, iter, each recursive item), each a clause; a model reading read_bytes before the write_bytes lookup or skipping mkdir's error fails them." },
  { id := "importsys-res-adapter-lookup", pyFile := "Lib/importlib/resources/_adapters.py"
    pyFns := ["SpecLoaderAdapter.__getattr__", "TraversableResourcesLoader.get_resource_reader"]
    statement := "SpecLoaderAdapter attribute lookup: __class__ is SpecLoaderAdapter, spec and loader are its own attributes, the class's attributes (__init__, __getattr__, __dict__, __module__, ...) come from the class, any other name is the spec's lookup (its exception propagating); get_resource_reader binds (self, name) as CPython does (unexpected keyword with the suggestion, multiple values, too many, missing); TraversableResourcesLoader.get_resource_reader(name) ignores name and returns the spec's legacy reader when it has files, else the CompatibilityFiles wrapper, with _reader's and hasattr's exceptions propagating."
    source := "Lib/importlib/resources/_adapters.py:12-29, 149-154"
    status := .proven, prop := ``KnotAdapterRulesAll, thm := some ``knotAdapterRulesAll_proven
    notes := "Review fix: lookup order (object.__getattribute__ first) and get_resource_reader's binding (GrrBindRules). Smoke-tested on 3.15.2: wrap_spec(s).__class__ is SpecLoaderAdapter, get_resource_reader(nme=1) suggests 'name'. Wrong-function test: delegating __class__ or __init__ to the spec fails AdapterLookupRules; accepting name twice fails GrrBindRules. Difftest rf (files()/get_resource_reader, ops adapter_get and trl_grr)." },
  { id := "importsys-res-truediv", pyFile := "Lib/importlib/resources/abc.py"
    pyFns := ["Traversable.__truediv__"]
    statement := "Traversable.__truediv__(child) looks up self.joinpath (exception propagating) and calls it with exactly child; on the adapter paths, ChildPath / c is OrphanPath(name, c) and OrphanPath / c appends c."
    source := "Lib/importlib/resources/abc.py:139-143; _adapters.py:100-101, 131-132"
    status := .proven, prop := ``TruedivRulesAll, thm := some ``truedivRulesAll_proven
    notes := "Difftest rf (then __truediv__). Wrong-function test: joinpath(child, child) or returning self fails clause 2 and the instances." },
  { id := "importsys-res-compat-joinpath-multi", pyFile := "Lib/importlib/resources/_adapters.py"
    pyFns := ["CompatibilityFiles.SpecPath.joinpath"]
    statement := "With a legacy reader, files(anchor).joinpath('pics', 'painting.png') (and so read_binary(anchor, 'pics', 'painting.png'), documented as equivalent to read_binary(anchor, 'pics/painting.png')) does not fail."
    source := "Doc/library/importlib.resources.rst:127-130; Lib/importlib/resources/_functional.py:81-84"
    status := .refuted, prop := ``CompatJoinpathMulti, thm := some ``compatJoinpathMulti_refuted
    bug := some "importsys-resources-compat-joinpath-multi"
    notes := "SpecPath.joinpath(self, other) takes one name: TypeError. Reproduces on 3.15.2 and main. The abc docs warn that some Traversables take one argument, so maybe intended for third-party paths, but the stdlib's functional API passes several to the stdlib's own adapter." },
  { id := "importsys-res-simple-abstract", pyFile := "Lib/importlib/resources/simple.py"
    pyFns := ["TraversableReader.files"]
    statement := "TraversableReader.files() returns the reader's ResourceContainer."
    source := "Lib/importlib/resources/simple.py:98-106"
    status := .refuted, prop := ``TraversableReaderFiles, thm := some ``traversableReaderFiles_refuted
    bug := some "importsys-resources-simple-abstract"
    notes := "ResourceContainer and ResourceHandle leave Traversable.name (and ResourceHandle iterdir) abstract, so both refuse instantiation: every TraversableReader.files() raises TypeError. Duplicate of gh-145260 (open, PR gh-145263). Reproduces on 3.15.2 and main." },
  { id := "importsys-res-only", pyFile := "Lib/importlib/resources/_itertools.py"
    pyFns := ["only"]
    statement := "only(iterable, default=None, too_long=None): iter(iterable); first = next(it, default) (a StopIteration is the end); a second next ending (or raising StopIteration) returns first, any other exception propagates; a second item: repr(first), repr(second), then raise too_long or ValueError('Expected exactly one item in iterable, but got {first!r}, {second!r}, and perhaps more.'), too_long's truth tested (None false), a falsy too_long giving the ValueError, a truthy one raised (TypeError when it is not an exception). The call binds CPython's signature and messages."
    source := "Lib/importlib/resources/_itertools.py:2-38"
    status := .proven, prop := ``OnlyAll, thm := some ``onlyAll_proven
    notes := "Difftest rd (RES_ONLY=mx: scripted objects with logging __hash__, __eq__, __repr__, __bool__, name, is_dir, iterdir, joinpath; str hashes taken from the Python process). Smoke-tested on 3.15.2: a falsy too_long object gives the ValueError; too_long=KeyError('k') raises it; only([], default=7) is 7; a StopIteration from the second next is the end. Wrong-function test: returning default whenever the second next ends fails clause 4 (item case); using `too_long is not None` instead of its truth fails clause 10; repr'ing second before first fails clauses 6-7 (state)." },
  { id := "importsys-res-remove-dups", pyFile := "Lib/importlib/resources/readers.py"
    pyFns := ["remove_duplicates"]
    statement := "remove_duplicates(items) = iter(OrderedDict.fromkeys(items)), modelled down to the C: OrderedDict() then iter(items); per item __hash__, the dict insertion (insert_to_emptydict for the first key; else the lookup along CPython's probe sequence, i = (5i + perturb + 1) mod size with perturb >>= 5, comparing an entry by identity, then equal hash and ==, unicode tables comparing exact str keys by text without user code; unicode-to-general conversion and growth resizes), then the odict node (fast_nodes rebuilt by re-looking-up every node's key when the keys object changed; a failure deleting the entry again, KeyError(key) when that lookup finds nothing). The iterator hashes and re-looks-up the current key on every next (KeyError when the node is gone). Each exception propagates with the state at that point."
    source := "Lib/importlib/resources/readers.py:17-18; Objects/dictobject.c:1082-1173, 1846-1859, 1868-1910, 2001-2090, 2101-2130, 2156-2290, 3417-3575; Objects/odictobject.c:536-615, 682-712, 873-879, 1637-1663, 1740-1790, 1939-1975"
    status := .proven, prop := ``RemoveDupAll, thm := some ``removeDupAll_proven
    notes := "Difftest rd (RES_ONLY=mx: scripted objects with logging __hash__, __eq__, __repr__, __bool__, name, is_dir, iterdir, joinpath; str hashes taken from the Python process). The difftest compares every __hash__ and __eq__ call in order: with colliding hashes CPython re-compares a key once per probe visit (up to 14 times for one slot in a size-8 table), which the probe model reproduces (an earlier model comparing each same-hash entry once disagreed). Smoke-tested on 3.15.2: (p, p) calls __hash__ three times and __eq__ never; (p, q) equal with one hash calls __eq__ twice (the insertion lookup, then _odict_get_index's lookup) and keeps p. Scope: a key's hash is constant (hash called once per use, as CPython does; the model uses the returned value). Wrong-function test: comparing each same-hash entry once fails clause 22 (the probe revisits); == before identity fails clause 26; omitting the odict re-index fails clause 31; a KeyError-free iterator fails clause 34. Second round (RemoveDupFix, ResMplexFix.lean): removeDupsFrom, dictLookup (start slot hash & mask, perturb = (size_t)hash, 2^n + 16 steps), rawIndex, odResize and its node loop, DK.append and DK.resize are unfolded; and the deduplication is stated: after the insertion appends a key (exact str, or any key by identity), the next lookup of it from any state never answers absent (find_empty_slot and do_lookup walk the same probe sequence), the empty dict's first key found at entry 0. A lookup that always answers absent (remove_duplicates keeping every duplicate), a removeDupsFrom ignoring its items, or an iterator not starting at the first node fails it. Scope: that an earlier key survives later insertions and resizes needs the full-period property of the probe sequence, not proved." },
  { id := "importsys-res-mplex-init", pyFile := "Lib/importlib/resources/readers.py"
    pyFns := ["MultiplexedPath.__init__"]
    statement := "MultiplexedPath(*paths): self._paths = list(map(_ensure_traversable, remove_duplicates(paths))) (the tuple iterated without user code; a StopIteration from the iterator or from _ensure_traversable ends the list; other exceptions propagate); empty -> FileNotFoundError('MultiplexedPath must contain at least one path') with no is_dir call; else all(path.is_dir() for path in self._paths): a StopIteration from is_dir is RuntimeError (PEP 479), each result's truth tested, the first false stopping the rest and raising NotADirectoryError('MultiplexedPath only supports directories')."
    source := "Lib/importlib/resources/readers.py:71-77"
    status := .proven, prop := ``MplexInitAll, thm := some ``mplexInitAll_proven
    notes := "Difftest rd (RES_ONLY=mx: scripted objects with logging __hash__, __eq__, __repr__, __bool__, name, is_dir, iterdir, joinpath; str hashes taken from the Python process). Op mp_init with repeated, str (DeprecationWarning path) and scripted paths. Smoke-tested on 3.15.2: MultiplexedPath() raises FileNotFoundError with that message. Wrong-function test: checking is_dir before the empty test fails clause 3; any() instead of all() fails clause 18; letting the StopIteration from is_dir out fails clause 14." },
  { id := "importsys-res-mplex-iterdir", pyFile := "Lib/importlib/resources/readers.py"
    pyFns := ["MultiplexedPath.iterdir"]
    statement := "MultiplexedPath.iterdir(): every path's iterdir() drained in path order (a StopIteration from iterdir() or iter() is RuntimeError), all child .name keys read first, then the sort (fewer than two: unchanged; exact-str names: a stable code-point sort without user code, keeping every child; other names: list.sort's comparisons), then groupby on .name (a key compared with the target by identity then ==, a new group on a difference, a stale _grouper ending) and _follow on each group's _grouper, lazily per next(). Re-entrancy (ResMplexReent, the map's state inside the interpreter state): next() while the generator runs is ValueError('generator already executing'), a finished generator is the end, a name callback calling next() on the same map makes that next() raise ValueError and finishes the generator, an exception out of the groupby finishes it, _follow runs with the generator suspended so its callbacks' next() advances the shared groupby and leaves _follow's _grouper stale. One model of the groupby (IterdirLensRules, every branch at the lens): groupby_step takes the item off the list iterator before its name callback and stores item and key in the groupby as the callback left it; groupby_next clears currgrouper, steps while no current value, breaks without a target, compares tgtkey == currkey and on a difference takes the key read after the comparison; _grouper_next with no current value calls groupby_step (exhausted: the end; raising: propagates; else the stored value compared and, if equal, the value present after the comparison returned and cleared)."
    source := "Lib/importlib/resources/readers.py:79-83; Modules/itertoolsmodule.c:430-720; Python/bltinmodule.c:2745-2775; Objects/listobject.c:3012-3110"
    status := .proven, prop := ``IterdirAll, thm := some ``iterdirAll_proven
    notes := "Difftest rd (RES_ONLY=mx: scripted objects with logging __hash__, __eq__, __repr__, __bool__, name, is_dir, iterdir, joinpath; str hashes taken from the Python process). Op mp_iterdir drains the map (children named from a small pool so groups of 1-3 occur, names sometimes non-str or raising). Smoke-tested on 3.15.2 with two directories sharing 'sub': yields MultiplexedPath('sub'), then x, then y. Scope: sorting non-str names is an external (MX.sortRest), its comparisons not mirrored. Wrong-function test: sorting per path instead of across paths fails clause 6+9; grouping by equality without identity first fails clause 19 for objects whose __eq__ is false; reading names lazily during the sort fails clause 7's state. Second round (IterdirFix, ResMplexFix.lean): the raising paths are pinned: gathering the children raising, a child's name raising, iter() of a path's iterdir() result raising StopIteration (RuntimeError), a child iterator raising mid-way, a later path raising, each out of iterdir() unchanged; swallowing any of them (returning an empty map) fails. Fourth round (grouper re-entrancy): _grouper_next reads currvalue AFTER tgtkey == currkey (itertoolsmodule.c:682-695), IterdirReentRules 11-14; the old model returning the value read before the comparison fails 13 (smoke on 3.15.2: children a1, a2, b, c with names 1, 1, 2, 3 and N(1).__eq__ calling next(M) once gives MultiplexedPath(C(a1), C(c)), where reading before gives (C(a1), C(a2))); an end on a false comparison that still returns the value fails 12. Fifth round (one model): the separate non-lens groupby/map model (gbStep, gbNextLoop, grouperNext, mpIterNext) is deleted; the lens model (ResMplex.lean) is the only one, the difftest drains list(m.iterdir()) through mpIterdirL/mpIterNextL with the map's state in the difftest state (RS.mp), and IterdirLensRules states every groupby branch on it. Wrong-function test: a _grouper_next that returns the end when currvalue is NULL instead of calling groupby_step (every group cut to one child) fails IterdirLensRules 15; a groupby_step writing back the pre-callback state (rest := r over the map as read before the name callback, discarding a re-entrant next(map)) fails 3 and 4; a groupby_next keeping the pre-comparison key as the new target fails 12." },
  { id := "importsys-res-mplex-follow", pyFile := "Lib/importlib/resources/readers.py"
    pyFns := ["MultiplexedPath._follow"]
    statement := "MultiplexedPath._follow(children): tee(children, 3) sharing one buffer; only(one_dir) returns a single child; its ValueError (two or more children) is caught: cls(*subdirs) re-reads the children from the buffer start, and its NotADirectoryError is caught: next(one_file) returns the first child (StopIteration() at the end). Any other exception propagates; a tee iterator reads the source only past the buffer."
    source := "Lib/importlib/resources/readers.py:105-122; Modules/itertoolsmodule.c:740-1060"
    status := .proven, prop := ``FollowAll, thm := some ``followAll_proven
    notes := "Difftest rd (RES_ONLY=mx: scripted objects with logging __hash__, __eq__, __repr__, __bool__, name, is_dir, iterdir, joinpath; str hashes taken from the Python process). Covered through mp_iterdir and mp_join (groups of one child, several directories, and mixed file/directory). Scope: cls is MultiplexedPath (its __init__ model); a subclass overriding __init__ is out of scope. Wrong-function test: re-pulling the source for subdirs instead of the buffer fails clause 8; catching Exception instead of ValueError fails clause 2; returning the last child instead of next(one_file) fails clause 5." },
  { id := "importsys-res-mplex-joinpath", pyFile := "Lib/importlib/resources/readers.py"
    pyFns := ["MultiplexedPath.joinpath"]
    statement := "MultiplexedPath.joinpath(*descendants): super().joinpath (Traversable.joinpath over self, modelled in importsys-res-trav-joinpath); a TraversalError (or subclass) falls back to self._paths[0].joinpath(*descendants) (IndexError with no path), its outcome returned; other exceptions propagate."
    source := "Lib/importlib/resources/readers.py:97-103"
    status := .proven, prop := ``MplexJoinAll, thm := some ``mplexJoinAll_proven
    notes := "Difftest rd (RES_ONLY=mx: scripted objects with logging __hash__, __eq__, __repr__, __bool__, name, is_dir, iterdir, joinpath; str hashes taken from the Python process). Op mp_join with 0-2 paths and a descendant from a, b, a/b, c, x over scripted children (found, missing, nested). Smoke-tested on 3.15.2: a missing name returns paths[0] / name. Wrong-function test: catching every exception fails clause 4; falling back to the last path fails clause 2." },
  { id := "importsys-res-ns-init", pyFile := "Lib/importlib/resources/readers.py"
    pyFns := ["NamespaceReader.__init__"]
    statement := "NamespaceReader(namespace_path): str(namespace_path) must contain 'NamespacePath' (else ValueError('Invalid path'), nothing iterated); then iter(namespace_path), each item resolved by _resolve (str items by the importsys-res-ns-resolve model), filtered by truth, collected into a tuple (a StopIteration ends it, other exceptions propagate) and passed to MultiplexedPath(*...), whose outcome is the reader's path."
    source := "Lib/importlib/resources/readers.py:137-140"
    status := .proven, prop := ``NsInitAll, thm := some ``nsInitAll_proven
    notes := "Difftest rd (RES_ONLY=mx: scripted objects with logging __hash__, __eq__, __repr__, __bool__, name, is_dir, iterdir, joinpath; str hashes taken from the Python process). Op ns_init with _NamespacePath-like and plain objects. Smoke-tested on 3.15.2: NamespaceReader(['/x']) raises ValueError('Invalid path'). Scope: __str__ returns an exact str; non-str items go through MX.resolveOther. Wrong-function test: iterating before the str check fails clause 2; dropping the truth filter fails clause 8; an `in` test on the repr instead of str fails clause 1's state." }
]

end PyLean.ImportSys.Rsrc
