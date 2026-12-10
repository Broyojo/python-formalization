import PyLean.ImportSys.Zip

/-!
`zipimporter` and the module helpers of `Lib/zipimport.py` (CPython 3.15.2): `__init__`
(`:62-95`), `find_spec` (`:98-123`), `get_code` (`:125-132`), `get_data` (`:135-154`),
`get_filename` (`:158-168`), `get_source` (`:171-193`), `is_package` (`:197-206`),
`get_resource_reader` (`:209-213`), `_get_files` (`:216-226`), `invalidate_caches` (`:229-231`),
`__repr__` (`:234-235`), `_get_module_path` (`:252-253`), `_is_dir` (`:256-262`),
`_get_module_info` (`:265-271`), `_get_data` (`:650-697`), the decompressor loaders
(`:566-646`), `_eq_mtime` (`:703-705`), `_unmarshal_code` (`:711-749`),
`_normalize_line_endings` (`:756-759`), `_compile_source` (`:763-765`), `_parse_dostime`
(`:769-777`), `_get_mtime_and_size_of_source` (`:782-795`), `_get_pyc_source` (`:801-811`) and
`_get_module_code` (`:816-849`).

The module globals the code reads and writes are `ZState`: `_zip_directory_cache` and the
decompressor caches. Code outside `zipimport` is an abstract fallible callback (`ZImpEnv`): the
`zlib`/`_zstd` imports (which see and may change the state, so they can re-enter), `zlib`'s
`decompress`, `_zstd`'s functions, `marshal.loads`, `_imp.source_hash`, `compile`,
`time.mktime`, `_bootstrap.spec_from_loader` and `ZipReader`. `time.mktime` returns an integral
float; the model gives its value as an `Int` (exact: `|t| < 2**53` for every DOS date), so
`_eq_mtime`'s `abs(t1 - t2) <= 1` is integer arithmetic. `_imp.check_hash_based_pycs` is a `str`.
The scope notes of `ImportSys/Zip.lean` apply.
-/

namespace PyLean.ImportSys.Zip

open PyLean.ImportSys PyLean.ImportSys.CachePath

/-- The module globals of `zipimport`. -/
structure ZState where
  /-- `_zip_directory_cache`, in insertion order. -/
  cache : List (UStr × Files) := []
  /-- `bool(_zlib_decompress)`. -/
  zlibFn : Bool := false
  /-- `_importing_zlib`. -/
  importingZlib : Bool := false
  /-- `bool(_zstd_decompressor_class)` and `bool(_zstd_get_frame_size)`. -/
  zstdCls : Bool := false
  zstdFs : Bool := false
  /-- `_importing_zstd`. -/
  importingZstd : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- Code that reads and writes the globals and may raise; the globals keep their changes when it
raises. -/
def ZM (α : Type) : Type := ZState → ZState × PyE α

instance : Monad ZM where
  pure a s := (s, .ok a)
  bind x f s :=
    match x s with
    | (s', .ok a) => f a s'
    | (s', .error e) => (s', .error e)

def zthrow (e : Exc) : ZM α := fun s => (s, .error e)
def zlift (r : PyE α) : ZM α := fun s => (s, r)
def zget : ZM ZState := fun s => (s, .ok s)
def zset (s : ZState) : ZM Unit := fun _ => (s, .ok ())
/-- `try: x except: k(e)`, the handler starting from the state `x` left. -/
def zcatch (x : ZM α) (k : Exc → ZM α) : ZM α := fun s =>
  match x s with
  | (s', .ok a) => (s', .ok a)
  | (s', .error e) => k e s'

/-- A `zipimporter`: `archive` and `prefix`. -/
structure Zimp where
  archive : UStr
  pfx : UStr
  deriving Repr, DecidableEq, Inhabited

/-- The code object a module's code comes from: one `marshal.loads` gave, or one `compile` made
(by identity). -/
inductive ZCode where
  | pyc (l : Pyc.Loaded)
  | src (c : Nat)
  deriving Repr, DecidableEq

/-- What `find_spec` returns: whatever `spec_from_loader` returned, a namespace-portion spec
`ModuleSpec(name, None, is_package=True)` with `submodule_search_locations == [path]`, or
`None`. -/
inductive ZSpec (S : Type) where
  | loader (s : S)
  | ns (name : UStr) (path : UStr)
  | none

/-- The callbacks. `S` is the type of what `spec_from_loader` returns, `R` of a `ZipReader`. -/
structure ZImpEnv (S R : Type) extends ZEnv where
  /-- `from zlib import decompress as _zlib_decompress` (`:580`), run with `_importing_zlib`
  set; it may re-enter zipimport, and on success it binds `_zlib_decompress`. -/
  importZlib : ZState → ZState × PyE Unit
  /-- `decompress(raw_data, -15)` (`:689`). -/
  inflate : Bytes → PyE Bytes
  /-- `from _zstd import (ZstdDecompressor ..., get_frame_size ...)` (`:611-614`), run with
  `_importing_zstd` set. -/
  importZstd : ZState → ZState × PyE Unit
  /-- `_zstd_get_frame_size(data)`. -/
  frameSize : Bytes → PyE Nat
  /-- `decomp = decomp_class(); decomp.decompress(chunk)` and then `decomp.eof`. -/
  zstdFrame : Bytes → PyE (Bytes × Bool)
  /-- `_imp.check_hash_based_pycs`. -/
  checkHash : String
  /-- `_imp.source_hash(_imp.pyc_magic_number_token, source_bytes)`. -/
  sourceHash : Bytes → PyE Bytes
  /-- `marshal.loads(data)`. -/
  loads : Bytes → PyE Pyc.Loaded
  /-- `compile(source, pathname, 'exec', dont_inherit=True, module=module)`: the code object
  (by identity) or the exception (`SyntaxError`, ...). -/
  compile : Bytes → UStr → UStr → PyE Nat
  /-- `time.mktime((year, month, day, hour, minute, second, -1, -1, -1))`. -/
  mktime : Int × Int × Int × Int × Int × Int → PyE Int
  /-- `_bootstrap.spec_from_loader(fullname, self, is_package=ispkg)`, which calls back into
  `self` (`get_filename`), so it runs in `ZM`. -/
  specFromLoader : Zimp → UStr → Bool → ZM S
  /-- `from importlib.readers import ZipReader` (`:211`). -/
  importReaders : PyE Unit
  /-- `ZipReader(self, fullname)`. -/
  zipReader : Zimp → UStr → PyE R

section
variable {S R : Type} (E : ZImpEnv S R)

/-! ### `_get_files`, `_get_module_path`, `_is_dir`, `_get_module_info` -/

/-- `_zip_directory_cache[k] = v`. -/
def cacheSet (k : UStr) (v : Files) : List (UStr × Files) → List (UStr × Files)
  | [] => [(k, v)]
  | (k', w) :: r => if k' = k then (k', v) :: r else (k', w) :: cacheSet k v r

/-- `zipimporter._get_files()`, `:216-226`: the cached dict, else `_read_directory`'s, stored;
a `ZipImportError` gives a fresh empty dict that is not stored; other exceptions propagate. -/
def getFiles (z : Zimp) : ZM Files := fun s =>
  match s.cache.lookup z.archive with
  | some f => (s, .ok f)
  | none =>
    match readDirectory E.toZEnv z.archive with
    | .ok f => ({ s with cache := cacheSet z.archive f s.cache }, .ok f)
    | .error e => if e.cls = "ZipImportError" then (s, .ok []) else (s, .error e)

/-- `_get_module_path(self, fullname)`, `:252-253`. -/
def getModulePath (z : Zimp) (fullname : UStr) : UStr :=
  z.pfx ++ (rpartitionDot fullname).2.2

/-- `_is_dir(self, path)`, `:256-262`. -/
def isDir (z : Zimp) (path : UStr) : ZM Bool := do
  let files ← getFiles E z
  pure (dget (path ++ [SEP]) files).isSome

/-- `_zip_searchorder`, `:243-248`: suffix, is bytecode, is package. -/
def searchOrder : List (UStr × Bool × Bool) :=
  [(u "/__init__.pyc", true, true), (u "/__init__.py", false, true),
   (u ".pyc", true, false), (u ".py", false, false)]

/-- The loop of `_get_module_info`, `:267-271`. -/
def moduleInfoLoop (z : Zimp) (path : UStr) : List (UStr × Bool × Bool) → ZM (Option Bool)
  | [] => pure none
  | (suffix, _, ispkg) :: rest => do
    let files ← getFiles E z
    if (dget (path ++ suffix) files).isSome then pure (some ispkg)
    else moduleInfoLoop z path rest

/-- `_get_module_info(self, fullname)`, `:265-271`. -/
def getModuleInfo (z : Zimp) (fullname : UStr) : ZM (Option Bool) :=
  moduleInfoLoop E z (getModulePath z fullname) searchOrder

/-! ### Decompression -/

/-- `_get_zlib_decompress_func()`, `:566-588`. -/
def getZlibDecompressFunc : ZM Unit := fun s =>
  if s.zlibFn then (s, .ok ())
  else if s.importingZlib then (s, .error (zie "can't decompress data; zlib not available"))
  else
    match E.importZlib { s with importingZlib := true } with
    | (s1, .ok ()) => ({ s1 with importingZlib := false }, .ok ())
    | (s1, .error e) =>
      if isException e then
        ({ s1 with importingZlib := false }, .error (zie "can't decompress data; zlib not available"))
      else ({ s1 with importingZlib := false }, .error e)

/-- `_get_zstd_decompressor_class()`, `:597-622`. -/
def getZstdDecompressorClass : ZM Unit := fun s =>
  if s.zstdCls && s.zstdFs then (s, .ok ())
  else if s.importingZstd then (s, .error (zie "can't decompress data; zstd not available"))
  else
    match E.importZstd { s with importingZstd := true } with
    | (s1, .ok ()) => ({ s1 with importingZstd := false }, .ok ())
    | (s1, .error e) =>
      if isException e then
        ({ s1 with importingZstd := false }, .error (zie "can't decompress data; zstd not available"))
      else ({ s1 with importingZstd := false }, .error e)

def zstdEnded : Exc :=
  zie "zipimport: zstd compressed data ended before the end-of-stream marker"

/-- The `while data:` loop of `_zstd_decompress`, `:634-645`: the frames decompressed so far are
`acc`. Fuel: one step per frame. -/
def zstdLoop : Nat → Bytes → List Bytes → PyE Bytes
  | _, [], acc => .ok acc.flatten
  | 0, _ :: _, _ => .error Exc.fuel
  | fuel + 1, data@(_ :: _), acc => do
    let fs ← match E.frameSize data with
      | .ok n => .ok n
      | .error e => if isException e then .error zstdEnded else .error e
    let (out, eof) ← E.zstdFrame (data.take fs)
    if !eof then throw zstdEnded
    zstdLoop fuel (data.drop fs) (acc ++ [out])

/-- `_zstd_decompress(data)`, `:625-646`. -/
def zstdDecompress (data : Bytes) : ZM Bytes := do
  getZstdDecompressorClass E
  if data = [] then zthrow zstdEnded
  else zlift (zstdLoop E (data.length + 1) data [])

/-! ### `_get_data` -/

/-- The `with _io.open_code(archive) as fp:` block of `_get_data`, `:655-679`: check the local
file header at `file_offset` and read `data_size` bytes after it. The open, `fp.read(30)` and
`fp.read(data_size)` are outside every `try`; the two seeks are wrapped. -/
def readLocal (archive : UStr) (t : Toc) : PyE Bytes := do
  let fp ← E.openCode archive
  wrapOS archive (fp.seek t.fileOffset)
  let buffer ← fp.read t.fileOffset 30
  if buffer.length ≠ 30 then throw eofErr
  if buffer.take 4 ≠ LOCAL_SIG then
    throw (zie s!"bad local file header: {reprS archive}" (some archive))
  let nameSize ← u16 buffer 26
  let extraSize ← u16 buffer 28
  let off := t.fileOffset + (30 + nameSize + extraSize)
  wrapOS archive (fp.seek off)
  let raw ← fp.read off t.dataSize
  if raw.length ≠ t.dataSize then throw { cls := "OSError", msg := "zipimport: can't read data" }
  pure raw

/-- The `match compress:` of `_get_data`, `:681-697`, on the raw data. -/
def decompressZ (compress : Nat) (raw : Bytes) : ZM Bytes :=
  match compress with
  | 0 => pure raw
  | 8 => do
    zcatch (getZlibDecompressFunc E) (fun e =>
      if isException e then zthrow (zie "can't decompress data; zlib not available")
      else zthrow e)
    zlift (E.inflate raw)
  | 93 =>
    zcatch (zstdDecompress E raw) (fun e =>
      if isException e then zthrow (zie "could not decompress zstd data") else zthrow e)
  | c => zthrow (zie s!"zipimport: unsupported compression {c}")

/-- `_get_data(archive, toc_entry)`, `:650-697`; `toc` `none` is a `None` entry (an implicit
directory), which the tuple unpacking of `:651` rejects. The fields of a toc entry
`_read_directory` built are non-negative, so `data_size < 0` (`:652`) is never true. -/
def getDataZ (archive : UStr) (toc : Option Toc) : ZM Bytes :=
  match toc with
  | none => zthrow (.typeError "cannot unpack non-iterable NoneType object")
  | some t => do
    if (t.dataSize : Int) < 0 then zthrow (zie "negative data size")
    let raw ← zlift (readLocal E archive t)
    decompressZ E t.compress raw

/-! ### Bytecode and source -/

/-- `_eq_mtime(t1, t2)`, `:703-705`. -/
def eqMtime (t1 t2 : Int) : Bool := (t1 - t2).natAbs ≤ 1

/-- The tuple `_parse_dostime(d, t)` passes to `time.mktime`, `:770-777`. -/
def dostimeTuple (d t : Nat) : Int × Int × Int × Int × Int × Int :=
  ((d >>> 9 : Nat) + 1980, ((d >>> 5) &&& 0xF : Nat), (d &&& 0x1F : Nat), (t >>> 11 : Nat),
    ((t >>> 5) &&& 0x3F : Nat), ((t &&& 0x1F) * 2 : Nat))

/-- `_parse_dostime(d, t)`, `:769-777`. -/
def parseDostime (d t : Nat) : PyE Int := E.mktime (dostimeTuple d t)

/-- `path[-1:] in ('c', 'o')`. -/
def endsCO (path : UStr) : Bool := path.getLast? = some 99 || path.getLast? = some 111

/-- `_get_mtime_and_size_of_source(self, path)`, `:782-795`: the whole body is in a `try` that
turns `KeyError`, `IndexError` and `TypeError` into `(0, 0)`; the `assert` is not caught. -/
def getMtimeAndSize (z : Zimp) (path : UStr) : ZM (Int × Nat) :=
  zcatch (do
      if !endsCO path then zthrow assertErr
      let path := path.dropLast
      let files ← getFiles E z
      match dget path files with
      | none => zthrow (.keyError (reprS path))
      | some none => zthrow (.typeError "'NoneType' object is not subscriptable")
      | some (some t) => do
        let m ← zlift (parseDostime E t.date t.time)
        pure (m, t.fileSize))
    (fun e => if e.cls = "KeyError" ∨ e.cls = "IndexError" ∨ e.cls = "TypeError" then pure (0, 0)
      else zthrow e)

/-- `self._get_files()[key]` inside `try: ... except KeyError:` (`:806-808`, `:824-826`,
`:184-186`, `:147-150`): `none` is the caught `KeyError`, from a missing key or from
`_get_files` itself. -/
def lookupKey (z : Zimp) (key : UStr) : ZM (Option (Option Toc)) :=
  zcatch (do
      let files ← getFiles E z
      match dget key files with
      | none => zthrow (.keyError (reprS key))
      | some t => pure (some t))
    (fun e => if e.cls = "KeyError" then pure none else zthrow e)

/-- `_get_pyc_source(self, path)`, `:801-811`. -/
def getPycSource (z : Zimp) (path : UStr) : ZM (Option Bytes) := do
  if !endsCO path then zthrow assertErr
  let path := path.dropLast
  let toc ← lookupKey E z path
  match toc with
  | none => pure none
  | some t => some <$> getDataZ E z.archive t

/-- `_unmarshal_code(self, pathname, fullpath, fullname, data)`, `:711-749`: `none` is the
`return None` of a stale timestamp. `exc_details` carries `name` and `path`; the model's
`ImportError`s record `name` (`Pyc.classifyPyc`, `Pyc.validateHashPyc`). -/
def unmarshalCode (z : Zimp) (pathname fullpath fullname : UStr) (data : Bytes) :
    ZM (Option Pyc.Loaded) := do
  let det := some (toS fullname)
  let flags ← zlift (Pyc.classifyPyc data (toS fullname) det)
  if flags % 2 = 1 then
    let checkSource := (flags / 2) % 2 = 1
    if E.checkHash ≠ "never" ∧ (checkSource ∨ E.checkHash = "always") then
      match ← getPycSource E z fullpath with
      | some sb => do
        let h ← zlift (E.sourceHash sb)
        zlift (Pyc.validateHashPyc data h (toS fullname) det)
      | none => pure ()
  else
    let (mt, sz) ← getMtimeAndSize E z fullpath
    if mt ≠ 0 then
      let a ← zlift (u32 data 8)
      if !eqMtime a mt then return none
      let b ← zlift (u32 data 12)
      if b ≠ sz then return none
  let code ← zlift (E.loads (data.drop 16))
  match code with
  | .code _ => pure (some code)
  | .other _ => zthrow (.typeError s!"compiled module {reprS pathname} is not a code object")

/-- `bytes.replace(old, new)` for a non-empty `old`, left to right. -/
def bytesReplace (old new : Bytes) : Nat → Bytes → Bytes
  | 0, b => b
  | _, [] => []
  | fuel + 1, b@(x :: xs) =>
    if old.isPrefixOf b then new ++ bytesReplace old new fuel (b.drop old.length)
    else x :: bytesReplace old new fuel xs

/-- `_normalize_line_endings(source)`, `:756-759`. -/
def normalizeLineEndings (source : Bytes) : Bytes :=
  let s := bytesReplace [13, 10] [10] (source.length + 1) source
  bytesReplace [13] [10] (s.length + 1) s

/-- `_compile_source(pathname, source, module)`, `:763-765`. -/
def compileSource (pathname : UStr) (source : Bytes) (module : UStr) : PyE Nat :=
  E.compile (normalizeLineEndings source) pathname module

/-- The `for ... else` loop of `_get_module_code`, `:819-849`, with the last caught
`ImportError`. The result is `(code, ispackage, modpath)`; `code` is `none` only for a source
entry when `compile_source` is false. -/
def moduleCodeLoop (z : Zimp) (fullname path : UStr) (compileSrc : Bool) :
    List (UStr × Bool × Bool) → Option Exc → ZM (Option ZCode × Bool × UStr)
  | [], importError =>
    match importError with
    | some e => zthrow (zie s!"module load failed: {e.msg}" (name := some fullname))
    | none => zthrow (zie s!"can't find module {reprS fullname}" (name := some fullname))
  | (suffix, isbc, ispkg) :: rest, importError => do
    let fullpath := path ++ suffix
    let toc ← lookupKey E z fullpath
    match toc with
    | none => moduleCodeLoop z fullname path compileSrc rest importError
    | some toc => do
      let modpath ← match toc with
        | none => zthrow (.typeError "'NoneType' object is not subscriptable")
        | some t => pure t.path
      if !isbc ∧ !compileSrc then return (none, ispkg, modpath)
      let data ← getDataZ E z.archive toc
      if isbc then
        let r ← zcatch ((Sum.inl ·) <$> unmarshalCode E z modpath fullpath fullname data)
          (fun e => if isImportErr e then pure (.inr e) else zthrow e)
        match r with
        | .inl (some c) => pure (some (.pyc c), ispkg, modpath)
        | .inl none => moduleCodeLoop z fullname path compileSrc rest importError
        | .inr e => moduleCodeLoop z fullname path compileSrc rest (some e)
      else
        let c ← zlift (compileSource E modpath data fullname)
        pure (some (.src c), ispkg, modpath)

/-- `_get_module_code(self, fullname, *, compile_source=True)`, `:816-849`. -/
def getModuleCode (z : Zimp) (fullname : UStr) (compileSrc : Bool) :
    ZM (Option ZCode × Bool × UStr) :=
  moduleCodeLoop E z fullname (getModulePath z fullname) compileSrc searchOrder none

/-! ### `zipimporter` methods -/

/-- `zipimporter.get_code(fullname)`, `:125-132`. -/
def getCode (z : Zimp) (fullname : UStr) : ZM (Option ZCode) := do
  let (code, _, _) ← getModuleCode E z fullname true
  pure code

/-- `zipimporter.get_filename(fullname)`, `:158-168`. -/
def getFilename (z : Zimp) (fullname : UStr) : ZM UStr := do
  let (_, _, modpath) ← getModuleCode E z fullname false
  pure modpath

/-- `zipimporter.is_package(fullname)`, `:197-206`. -/
def isPackage (z : Zimp) (fullname : UStr) : ZM Bool := do
  match ← getModuleInfo E z fullname with
  | none => zthrow (zie s!"can't find module {reprS fullname}" (name := some fullname))
  | some b => pure b

/-- What `bytes.decode()` gives: the text, or `UnicodeDecodeError` (its message is not
rendered). -/
def decodeUtf8 (b : Bytes) : PyE UStr :=
  match utf8Decode b with
  | some s => .ok s
  | none => .error { cls := "UnicodeDecodeError", msg := "~'utf-8' codec can't decode" }

/-- `zipimporter.get_source(fullname)`, `:171-193`. -/
def getSource (z : Zimp) (fullname : UStr) : ZM (Option UStr) := do
  let mi ← getModuleInfo E z fullname
  match mi with
  | none => zthrow (zie s!"can't find module {reprS fullname}" (name := some fullname))
  | some isPkg => do
    let path := getModulePath z fullname
    let fullpath := if isPkg then pathJoin [path, u "__init__.py"] else path ++ u ".py"
    let toc ← lookupKey E z fullpath
    match toc with
    | none => pure none
    | some t => do
      let b ← getDataZ E z.archive t
      some <$> zlift (decodeUtf8 b)

/-- `zipimporter.get_data(pathname)`, `:135-154`. -/
def getDataM (z : Zimp) (pathname : UStr) : ZM Bytes := do
  let pre := z.archive ++ [SEP]
  let key := if pre.isPrefixOf pathname then pathname.drop pre.length else pathname
  let toc ← lookupKey E z key
  match toc with
  | none => zthrow { cls := "OSError", msg := "[Errno 0] : " ++ reprS key }
  | some none => pure []
  | some (some t) => getDataZ E z.archive (some t)

/-- `zipimporter.find_spec(fullname, target=None)`, `:98-123`. -/
def findSpec (z : Zimp) (fullname : UStr) : ZM (ZSpec S) := do
  match ← getModuleInfo E z fullname with
  | some ispkg => ZSpec.loader <$> E.specFromLoader z fullname ispkg
  | none => do
    let modpath := getModulePath z fullname
    if ← isDir E z modpath then
      pure (.ns fullname (z.archive ++ [SEP] ++ modpath))
    else pure .none

/-- `zipimporter.get_resource_reader(fullname)`, `:209-213`. -/
def getResourceReader (z : Zimp) (fullname : UStr) : PyE R := do
  E.importReaders
  E.zipReader z fullname

/-- `d.pop(k, None)` on the cache dict: the entry for `k` goes, the others keep their order. -/
def dropKey (k : UStr) : List (UStr × Files) → List (UStr × Files)
  | [] => []
  | (k', v) :: r => if k' = k then dropKey k r else (k', v) :: dropKey k r

/-- `zipimporter.invalidate_caches()`, `:229-231`: `_zip_directory_cache.pop(self.archive,
None)`. -/
def invalidateCaches (z : Zimp) : ZM Unit := fun s =>
  ({ s with cache := dropKey z.archive s.cache }, .ok ())

/-- `zipimporter.__repr__()`, `:234-235`. -/
def zrepr (z : Zimp) : UStr :=
  u "<zipimporter object \"" ++ z.archive ++ [SEP] ++ z.pfx ++ u "\">"

/-- The `path` argument of `zipimporter(path)`: a `str`, or an object whose `repr(type(path))`
is `tp`. -/
inductive PathArg where
  | str (s : UStr)
  | other (tp : String)

/-- The `while True:` of `__init__`, `:71-87`: stat `path`; on `OSError`/`ValueError` back up
one element (`_path_split`), `ZipImportError('not a Zip file')` when that does not shorten it;
a non-regular file is `ZipImportError('not a Zip file')`. The result is the archive path and the
`prefix` list (deepest element last). Fuel: the path gets shorter at each step. -/
def backUp : Nat → UStr → List UStr → PyE (UStr × List UStr)
  | 0, _, _ => .error Exc.fuel
  | fuel + 1, p, pre =>
    match E.stat p with
    | .error e =>
      if Ext.isOSError e ∨ e.cls = "ValueError" then
        let (d, b) := pathSplit p
        if d = p then .error (zie "not a Zip file" (some p))
        else backUp fuel d (pre ++ [b])
      else .error e
    | .ok st =>
      if st.mode &&& 0o170000 ≠ 0o100000 then .error (zie "not a Zip file" (some p))
      else .ok (p, pre)

/-- `zipimporter.__init__(path)`, `:62-95`. -/
def zinit (path : PathArg) : ZM Zimp :=
  match path with
  | .other tp => zthrow (.typeError s!"expected str, not {tp}")
  | .str p => do
    if p = [] then zthrow (zie "archive path is empty" (some []))
    let (p, pre) ← zlift (backUp E (p.length + 1) p [])
    let s ← zget
    if (s.cache.lookup p).isNone then
      let f ← zlift (readDirectory E.toZEnv p)
      zset { s with cache := cacheSet p f s.cache }
    let pf := pathJoin pre.reverse
    pure { archive := p, pfx := if pf ≠ [] then pf ++ [SEP] else pf }

end

end PyLean.ImportSys.Zip
