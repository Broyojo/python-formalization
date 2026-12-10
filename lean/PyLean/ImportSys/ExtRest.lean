import PyLean.ImportSys.ExtSffl
import PyLean.ImportSys.ExtPath

/-!
The remaining rows of `Lib/importlib/_bootstrap_external.py` (CPython 3.15.2, POSIX):
`decode_source` (`:532-540`), `FileLoader.get_resource_reader` (`:932-935`),
`NamespaceLoader.__init__` and `get_resource_reader` (`:1151-1152`, `:1169-1171`),
`PathFinder.discover` and `find_distributions` (`:1290-1318`), `FileFinder._find_children`,
`discover` and `__repr__` (`:1456-1488`), `_fix_up_module` (`:1539-1560`) and
`_get_supported_file_loaders` (`:1563-1578`).

Scope:
* Callees in other files (`tokenize.detect_encoding`, the codec behind `io.TextIOWrapper`,
  `importlib.readers.FileReader`/`NamespaceReader`, `MetadataPathFinder.find_distributions`,
  `_os.scandir`) are fallible callbacks of every argument the source passes them; objects are by
  identity (`Nat`).
* A generator consumed to the end is its list of yielded values and how it ended (`PyE Unit`):
  values yielded before an exception are kept.
* The iteration order of a `set` of `str`s depends on string hashing; it is a parameter
  (`setOrd`), the same for equal inputs.
-/

namespace PyLean.ImportSys.Ext

open PyLean.ImportSys PyLean.ImportSys.CachePath

/-! ### `_get_supported_file_loaders` -/

/-- The loader classes `_get_supported_file_loaders` lists. -/
inductive LdCls where
  | apple | ext | source | sourceless
  deriving Repr, DecidableEq

/-- `s.replace(".so", ".fwork")`: every `.so`, left to right, without overlap. -/
def replSo : UStr → UStr
  | [] => []
  | c :: rest =>
    if c = DOT ∧ rest.take 2 = [115, 111] then u ".fwork" ++ replSo (rest.drop 2)
    else c :: replSo rest
termination_by s => s.length
decreasing_by all_goals (simp only [List.length_drop, List.length_cons]; omega)

/-- `sys.platform in {"ios", "tvos", "watchos"}` (`:1570`). -/
def isAppleMobile (plat : String) : Bool := plat == "ios" || plat == "tvos" || plat == "watchos"

/-- `_get_supported_file_loaders()`, `:1563-1578`. `hasCD` is `hasattr(_imp, 'create_dynamic')`;
`extSfx k` is what the `k`-th call of `_imp.extension_suffixes()` returns or raises (it is called
twice on iOS, tvOS and watchOS); `srcSfx` and `bcSfx` are the current `SOURCE_SUFFIXES` and
`BYTECODE_SUFFIXES`. -/
def getSupportedFileLoaders (hasCD : Bool) (plat : String) (extSfx : Nat → PyE (List UStr))
    (srcSfx bcSfx : List UStr) : PyE (List (LdCls × List UStr)) := do
  let el ← if hasCD then do
      let (apple, k) ← if isAppleMobile plat then do
          let s ← extSfx 0
          pure ([(LdCls.apple, s.map replSo)], 1)
        else pure ([], 0)
      let s ← extSfx k
      pure (apple ++ [(LdCls.ext, s)])
    else pure []
  pure (el ++ [(.source, srcSfx), (.sourceless, bcSfx)])

/-! ### `decode_source` -/

/-- Universal newlines on reading (`newline=None`, `IncrementalNewlineDecoder` with
`translate=True` over the whole text at once): `\r\n` and a lone `\r` become `\n`. -/
def univNL : List Nat → List Nat
  | [] => []
  | c :: rest =>
    if c = 13 then 10 :: univNL (if rest.head? = some 10 then rest.drop 1 else rest)
    else c :: univNL rest
termination_by s => s.length
decreasing_by
  all_goals first
    | (simp only [List.length_cons]; omega)
    | (split <;> simp only [List.length_drop, List.length_cons] <;> omega)

/-- `decode_source(source_bytes)`, `:532-540`. `detect b` is
`tokenize.detect_encoding(_io.BytesIO(b).readline)[0]`; `decode enc b` is the text a
`TextIOWrapper(BytesIO(b), encoding=enc)` reads before newline translation (its exceptions:
`LookupError` for a non-text codec, `UnicodeDecodeError`, ...). `read()` decodes everything in one
call with `final=True`, so the translation sees the whole text. -/
def decodeSource (detect : List Nat → PyE String) (decode : String → List Nat → PyE (List Nat))
    (b : List Nat) : PyE (List Nat) := do
  let enc ← detect b
  let s ← decode enc b
  pure (univNL s)

/-! ### `get_resource_reader`, `NamespaceLoader.__init__` -/

/-- `FileLoader.get_resource_reader(module)`, `:932-935`: `@_check_name` (the `module` argument
is the name it checks; `none` for `None` or omitted), then `FileReader(self)`. `fileReader` is
the constructor, applied to the loader `self`. -/
def flGetResourceReader {α : Type} (selfName selfName2 : PyE Val) (fileReader : Nat → PyE α)
    (self : Nat) (module : Option String) : PyE α :=
  checkName selfName selfName2 module fun _ => fileReader self

/-- `NamespaceLoader(name, path, path_finder)`, `:1151-1152`: its `_path` is
`NamespacePath(name, path, path_finder)` (`:1078-1083`); `pf` is the path finder (`none`:
`PathFinder._get_spec`). -/
def nsLoaderInit (E : Env) (name : String) (path : List PEntry) (pf : Option Nat) : M NP := do
  let np ← npInit E name path
  pure { np with finder := pf }

/-- `NamespaceLoader.get_resource_reader(module)`, `:1169-1171`: `NamespaceReader(self._path)`;
`module` is not used. -/
def nsLoaderGetResourceReader {α β : Type} (reader : NP → PyE α) (selfPath : NP) (_module : β) :
    PyE α :=
  reader selfPath

/-- `PathFinder.find_distributions(*args, **kwargs)`, `:1307-1318`: the call
`MetadataPathFinder.find_distributions(*args, **kwargs)` with the same arguments. -/
def pfFindDistributions {α β γ : Type} (mpfFind : α → β → PyE γ) (args : α) (kwargs : β) :
    PyE γ :=
  mpfFind args kwargs

/-! ### Generators -/

/-- A generator run to the end: what it yielded, then how it stopped. -/
structure Strm (α : Type) where
  items : List α
  fin : PyE Unit

/-- One step of `next(scan_iterator)` in `_find_children`: a directory entry (`name`, and what
`is_dir()` and `is_file()` return or raise), or an exception of `next`. -/
inductive ScanStep where
  | ent (name : UStr) (isDir : PyE Bool) (isFile : PyE Bool)
  | err (e : Exc)

/-- What `_find_children` yields for one file entry (`:1467-1472`): the set
`{name.removesuffix(suffix) for suffix, _ in self._loaders if name.endswith(suffix)}` in
iteration order. -/
def fileChildren (setOrd : List UStr → List UStr) (loaders : List (UStr × Nat)) (name : UStr) :
    List UStr :=
  setOrd ((loaders.filter fun l => l.1.isSuffixOf name).map fun l => name.take (name.length - l.1.length))

/-- The body of one `try` (`:1461-1473`) for an entry: `[]`-or-name for the package test, then
the file test; `is_dir()`'s and `is_file()`'s `OSError` end the entry (`except OSError: pass`,
`:1474-1475`), other exceptions propagate. -/
def childEntry (setOrd : List UStr → List UStr) (loaders : List (UStr × Nat)) (name : UStr)
    (isDir isFile : PyE Bool) : Strm UStr :=
  if name = u "__pycache__" then ⟨[], .ok ()⟩
  else
    match isDir with
    | .error e => ⟨[], if isOSError e then .ok () else .error e⟩
    | .ok d =>
      let pkg := if d && !name.contains DOT then [name] else []
      match isFile with
      | .error e => ⟨pkg, if isOSError e then .ok () else .error e⟩
      | .ok f => ⟨pkg ++ (if f then fileChildren setOrd loaders name else []), .ok ()⟩

/-- The `while True` loop of `_find_children`, `:1458-1478`: an `OSError` from `next` is ignored
and the loop goes on; another exception propagates; the end of the iterator stops it. -/
def childLoop (setOrd : List UStr → List UStr) (loaders : List (UStr × Nat)) :
    List ScanStep → Strm UStr
  | [] => ⟨[], .ok ()⟩
  | .err e :: rest =>
    if isOSError e then childLoop setOrd loaders rest else ⟨[], .error e⟩
  | .ent name d f :: rest =>
    let r := childEntry setOrd loaders name d f
    match r.fin with
    | .error e => ⟨r.items, .error e⟩
    | .ok () =>
      let r2 := childLoop setOrd loaders rest
      ⟨r.items ++ r2.items, r2.fin⟩

/-- `FileFinder._find_children()`, `:1456-1476`: `_os.scandir(self.path)` (its exception
propagates before anything is yielded; `steps` is what its iterator produces), then the loop.
The iterator's `__exit__` neither raises nor suppresses (scope). -/
def ffFindChildren (setOrd : List UStr → List UStr) (loaders : List (UStr × Nat))
    (scandir : PyE (List ScanStep)) : Strm UStr :=
  match scandir with
  | .error e => ⟨[], .error e⟩
  | .ok steps => childLoop setOrd loaders steps

/-- The parent spec as `FileFinder.discover` reads it: `bool(parent)` (the `k`-th call),
`parent.submodule_search_locations is None`, `format(parent)` and `format(parent.name)`. -/
structure FFParent where
  truthy : Nat → PyE Bool
  sslIsNone : PyE Bool
  str : PyE String
  nameStr : PyE String

/-- The loop of `FileFinder.discover`, `:1483-1485`: `self.find_spec(module_prefix + child)`
for each child, yielding a result that is true (`None` is false, `bool()` of an object may
raise). -/
def ffDiscLoop (findSpec : String → PyE (Option Nat)) (specTrue : Nat → PyE Bool)
    (pfx : String) : List UStr → Strm Nat
  | [] => ⟨[], .ok ()⟩
  | c :: rest =>
    match findSpec (pfx ++ sOf c) with
    | .error e => ⟨[], .error e⟩
    | .ok none => ffDiscLoop findSpec specTrue pfx rest
    | .ok (some sp) =>
      match specTrue sp with
      | .error e => ⟨[], .error e⟩
      | .ok b =>
        let r := ffDiscLoop findSpec specTrue pfx rest
        ⟨(if b then [sp] else []) ++ r.items, r.fin⟩

/-- `FileFinder.discover(parent=None)`, `:1478-1485`. `parent` is `None` (`none`) or an object;
`kids` is the run of `self._find_children()`; `findSpec` is `self.find_spec` (a method that may
be overridden). -/
def ffDiscover (parent : Option FFParent) (kids : Strm UStr)
    (findSpec : String → PyE (Option Nat)) (specTrue : Nat → PyE Bool) : Strm Nat :=
  let pre : PyE String := match parent with
    | none => pure ""
    | some p => do
      if ← p.truthy 0 then
        if ← p.sslIsNone then
          throw (Exc.valueError s!"{← p.str} is not a package module")
      if ← p.truthy 1 then pure s!"{← p.nameStr}." else pure ""
  match pre with
  | .error e => ⟨[], .error e⟩
  | .ok pfx =>
    let r := ffDiscLoop findSpec specTrue pfx kids.items
    match r.fin with
    | .error e => ⟨r.items, .error e⟩
    | .ok () => ⟨r.items, kids.fin⟩

/-- `FileFinder.__repr__`, `:1487-1488`: `f'FileFinder({self.path!r})'`. -/
def ffReprOf (path : UStr) : UStr := u "FileFinder(" ++ reprU path ++ u ")"

/-! ### `PathFinder.discover` -/

/-- `getattr(finder, 'discover', None)` and its truth value (`:1304`): absent or false, the
attribute read raising, or a method whose call `discover(parent)` (the parent by identity,
`none` for `None`) is a generator run to the end. -/
inductive DiscAttr where
  | skip
  | raises (e : Exc)
  | gen (g : Option Nat → Strm Nat)

/-- The parent spec as `PathFinder.discover` reads it: its identity and the two reads of
`parent.submodule_search_locations` (`:1294`, `:1297`), and `format(parent)`. -/
structure PFParent where
  id : Nat
  ssl : Nat → PyE (Option (List PEntry))
  str : PyE String

/-- The loop of `PathFinder.discover`, `:1299-1305`, over the entries of `set(path)`: non-`str`
entries are skipped; `cls._path_importer_cache(entry)` (its exception propagating with its
effects); `None` is skipped; then the finder's `discover`. -/
def pfDiscLoop (E : Env) (attr : Nat → DiscAttr) (parent : Option Nat) :
    List PEntry → St → Strm Nat × St
  | [], s => (⟨[], .ok ()⟩, s)
  | .int _ :: rest, s => pfDiscLoop E attr parent rest s
  | .str p :: rest, s =>
    match pathImporterCache E p s with
    | (.error e, s') => (⟨[], .error e⟩, s')
    | (.ok none, s') => pfDiscLoop E attr parent rest s'
    | (.ok (some f), s') =>
      match attr f with
      | .skip => pfDiscLoop E attr parent rest s'
      | .raises e => (⟨[], .error e⟩, s')
      | .gen g =>
        let r := g parent
        match r.fin with
        | .error e => (⟨r.items, .error e⟩, s')
        | .ok () =>
          let (r2, s'') := pfDiscLoop E attr parent rest s'
          (⟨r.items ++ r2.items, r2.fin⟩, s'')

/-- `PathFinder.discover(parent=None)`, `:1290-1305`: the path is `sys.path` for `None`; a parent
whose `submodule_search_locations` is `None` raises `ValueError(f'{parent} is not a package
module')`; otherwise it is the second read of that attribute. `setOrd` is the iteration order of
`set(path)` (entries are `str` or `int`, all hashable). -/
def pfDiscover (E : Env) (attr : Nat → DiscAttr) (setOrd : List PEntry → List PEntry)
    (parent : Option PFParent) (s : St) : Strm Nat × St :=
  let path : PyE (List PEntry) := match parent with
    | none => pure s.sysPath
    | some p => do
      match ← p.ssl 0 with
      | none => throw (Exc.valueError s!"{← p.str} is not a package module")
      | some _ =>
        match ← p.ssl 1 with
        | some l => pure l
        | none => throw { cls := "TypeError", msg := "'NoneType' object is not iterable" }
  match path with
  | .error e => (⟨[], .error e⟩, s)
  | .ok l => pfDiscLoop E attr (parent.map (·.id)) (setOrd l) s

/-! ### `_fix_up_module` -/

/-- A loader `_fix_up_module` ends with: one found in `ns` or on the spec (by identity), or a new
`SourcelessFileLoader(name, pathname)` / `SourceFileLoader(name, pathname)`. -/
inductive FixLoader where
  | obj (id : Option Nat)
  | sourceless (name : String) (path : UStr)
  | source (name : String) (path : UStr)
  deriving Repr, DecidableEq

/-- A spec `_fix_up_module` stores: one found (by identity), or what
`spec_from_file_location` returned (`none` when it found no loader class), with `spec.cached`
when set. -/
inductive FixSpec where
  | obj (id : Nat)
  | none
  | built (sp : SfflSpec) (cached : Option UStr)
  deriving Repr, DecidableEq

/-- What `_fix_up_module` reads and calls. `ns` is the module's dict (as
`PyImport_ExecCodeModuleObject` passes it, `Python/import.c:2926-2927`), so `ns.get` and the item
assignments do not raise and the `except Exception: pass` (`:1558-1560`) is unreachable.
`loaderTrue l` is `bool(loader)`; `specTrue sp 0` is `bool(spec)` at `:1544` (evaluated only
when the loader is false) and `specTrue sp 1` at `:1550` (always); `specLoader` reads
`spec.loader`; `ldrId` gives the identity of a new loader, which `spec_from_file_location` then
sees through the callbacks of `sffl`. -/
structure FixEnv where
  sffl : SfflEnv
  loaderTrue : Nat → PyE Bool
  specTrue : Nat → Nat → PyE Bool
  specLoader : Nat → PyE (Option Nat)
  ldrId : FixLoader → Nat

/-- `bool(x)` for a value found in `ns`: `None` (or absent) is false without a call. -/
def fixTruth (t : Nat → PyE Bool) : Option Nat → PyE Bool
  | none => pure false
  | some x => t x

/-- The `loader=` argument `_fix_up_module` passes: the object found (possibly `None`) or the
new loader. -/
def fixLid (F : FixEnv) : FixLoader → Option Nat
  | .obj l => l
  | l => some (F.ldrId l)

def fixSpecOf (r : Option SfflSpec) (cached : Option UStr) : FixSpec :=
  match r with
  | none => .none
  | some sp => .built sp cached

def setCachedOnNone : Exc :=
  { cls := "AttributeError",
    msg := "'NoneType' object has no attribute 'cached' and no __dict__ for setting new attributes" }

/-- `:1550-1553` when `spec` is false: `spec_from_file_location(name, pathname, loader=loader)`,
then, for a nonempty `cpathname`, `spec.cached = _path_abspath(cpathname)` (the right side is
evaluated first). -/
def fixBuild (F : FixEnv) (name : String) (pathname : UStr) (cpathname : Option UStr)
    (loader : FixLoader) : PyE FixSpec := do
  let r ← sffl F.sffl name (some (.str pathname)) (fixLid F loader) .populate
  match cpathname with
  | some c =>
    if c ≠ [] then do
      let a ← pathAbspathFs F.sffl.fs c
      match r with
      | none => throw setCachedOnNone
      | some sp => pure (.built sp (some a))
    else pure (fixSpecOf r none)
  | none => pure (fixSpecOf r none)

/-- `:1541-1549`: the loader. -/
def fixLoader (F : FixEnv) (loader0 spec0 : Option Nat) (name : String) (pathname : UStr)
    (cpathname : Option UStr) : PyE FixLoader := do
  if ← fixTruth F.loaderTrue loader0 then pure (FixLoader.obj loader0)
  else if ← fixTruth (F.specTrue · 0) spec0 then
    match spec0 with
    | some sp => pure (FixLoader.obj (← F.specLoader sp))
    | none => pure (FixLoader.obj none)
  else if some pathname = cpathname then pure (.sourceless name pathname)
  else pure (.source name pathname)

/-- `_fix_up_module(ns, name, pathname, cpathname=None)`, `:1539-1560`: the values it stores in
`ns['__spec__']`, `ns['__loader__']` and `ns['__file__']` (3.15.2 no longer stores
`__cached__`). `loader0`/`spec0` are `ns.get('__loader__')`/`ns.get('__spec__')` (`none`: absent
or `None`); `pathname` is a `str` and `cpathname` `None` or a `str`. -/
def fixUpModule (F : FixEnv) (loader0 spec0 : Option Nat) (name : String) (pathname : UStr)
    (cpathname : Option UStr) : PyE (FixSpec × FixLoader × UStr) := do
  let loader ← fixLoader F loader0 spec0 name pathname cpathname
  let spec ← if ← fixTruth (F.specTrue · 1) spec0 then pure (FixSpec.obj (spec0.getD 0))
    else fixBuild F name pathname cpathname loader
  pure (spec, loader, pathname)

end PyLean.ImportSys.Ext
