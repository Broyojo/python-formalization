import PyLean.ImportSys.ExtFs
import PyLean.ImportSys.Pyc

/-!
The loaders of `Lib/importlib/_bootstrap_external.py` (CPython 3.15.2, POSIX): `_check_name`
(`:382-410`), `_LoaderBasics` (`:729-751`), `SourceLoader` (`:754-812`), `FileLoader`
(`:900-935`), `SourceFileLoader` (`:938-980`), `SourcelessFileLoader` (`:983-1005`) and
`ExtensionFileLoader` (`:1008-1058`).

Scope: a loader's methods that a subclass may override (`get_filename`, `get_data`,
`get_code`, `path_mtime`, `set_data`) and attribute reads on `self` and the module are
arbitrary fallible callbacks. Names are `str` where the source formats them; `self.name` is any
`Val`. File contents are `Bytes`. `-v` is off, so `_verbose_message` does nothing.
-/

namespace PyLean.ImportSys.Ext

open PyLean.ImportSys PyLean.ImportSys.CachePath

abbrev Bytes := List Nat

/-! ### `_check_name` -/

/-- `'loader for %s cannot handle %s' % (self.name, name)`. -/
def checkNameMsg (selfName : Val) (name : String) : String :=
  s!"loader for {selfName.fmt} cannot handle {name}"

/-- The wrapper `_check_name(method)` returns, `:388-394`, called with `name` (`none`: omitted
or `None`). `selfName` is the first read of `self.name` (`:390` or `:391`) and `selfName2` the
second read, made only for the message on the raising branch (`:392-393`, `% (self.name, name)`);
the two reads may differ (a property). `method` gets the name the wrapper passes on. -/
def checkName {β : Type} (selfName selfName2 : PyE Val) (name : Option String)
    (method : Val → PyE β) : PyE β :=
  match name with
  | none => do
    let n ← selfName
    method n
  | some n => do
    let sn ← selfName
    if !(sn.pyEq (.str n)) then
      let sn2 ← selfName2
      throw (Exc.importError (checkNameMsg sn2 n) (some n))
    method (.str n)

/-- `FileLoader.get_filename` (`:918-921`) and `ExtensionFileLoader.get_filename`
(`:1055-1058`): `@_check_name`, then `return self.path`. -/
def getFilename {α : Type} (selfName selfName2 : PyE Val) (selfPath : PyE α)
    (name : Option String) : PyE α :=
  checkName selfName selfName2 name fun _ => selfPath

/-! ### `is_package` -/

/-- `s.rsplit('.', 1)[0]`. -/
def rsplit1Head (s : UStr) : UStr :=
  match rfind DOT s with
  | some i => s.take i
  | none => s

/-- `s.rpartition('.')[2]`. -/
def rpartTail (s : UStr) : UStr :=
  match rfind DOT s with
  | some i => s.drop (i + 1)
  | none => s

/-- `_LoaderBasics.is_package(fullname)`, `:734-740`; `getFilename` is
`self.get_filename(fullname)`. -/
def lbIsPackage (getFilename : PyE UStr) (fullname : UStr) : PyE Bool := do
  let filename := (pathSplit (← getFilename)).2
  let filenameBase := rsplit1Head filename
  let tailName := rpartTail fullname
  pure (filenameBase == u "__init__" && tailName != u "__init__")

/-- `ExtensionFileLoader.is_package(fullname)`, `:1041-1045`: `fullname` is not used;
`sfx` is `EXTENSION_SUFFIXES`. -/
def extIsPackage (selfPath : PyE UStr) (sfx : List UStr) : PyE Bool := do
  let fileName := (pathSplit (← selfPath)).2
  pure (sfx.any fun s => fileName == u "__init__" ++ s)

/-! ### `_LoaderBasics.exec_module` -/

/-- `_LoaderBasics.exec_module(module)`, `:745-751`: read `module.__name__`, call
`self.get_code` with it, refuse `None` (reading `module.__name__` a second time, `modName2`, for
the message), read `module.__dict__`, then `exec(code, dict)` (through
`_call_with_frames_removed`). -/
def lbExecModule {C D : Type} (modName modName2 : PyE Val) (getCode : Val → PyE (Option C))
    (modDict : PyE D) (exec : C → D → PyE Unit) : PyE Unit := do
  let n ← modName
  let code ← getCode n
  match code with
  | none =>
    let n2 ← modName2
    throw (Exc.importError s!"cannot load module {n2.repr} when get_code() returns None")
  | some c =>
    let d ← modDict
    exec c d

/-! ### `SourceLoader` defaults -/

/-- `SourceLoader.path_mtime(path)`, `:756-762`: `raise OSError`. -/
def slPathMtime : PyE Int := throw { cls := "OSError", msg := "" }

/-- `SourceLoader.path_stats(path)`, `:764-776`: the dict `{'mtime': self.path_mtime(path)}`
(as its items). -/
def slPathStats {α : Type} (pathMtime : PyE α) : PyE (List (String × α)) := do
  let m ← pathMtime
  pure [("mtime", m)]

/-- `SourceLoader._cache_bytecode(source_path, cache_path, data)`, `:778-786`:
`return self.set_data(cache_path, data)`. -/
def slCacheBytecode {β : Type} (setData : UStr → Bytes → PyE β) (_sourcePath cachePath : UStr)
    (data : Bytes) : PyE β :=
  setData cachePath data

/-- `SourceLoader.get_source(fullname)`, `:795-803`: `decode` is `decode_source`. -/
def slGetSource {β : Type} (getFilename : PyE UStr) (getData : UStr → PyE Bytes)
    (decode : Bytes → PyE β) (fullname : String) : PyE β := do
  let path ← getFilename
  let sb ← match getData path with
    | .ok b => pure b
    | .error e =>
      if isOSError e then
        throw (Exc.importError "source not available through get_data()" (some fullname))
      else throw e
  decode sb

/-! ### `SourceFileLoader` -/

/-- `SourceFileLoader.path_stats(path)`, `:942-945`: the dict
`{'mtime': st.st_mtime, 'size': st.st_size}` of `st = _path_stat(path)`, as the pair of its two
values. -/
def sflPathStats (fs : FS) (p : UStr) : PyE (Int × Nat) := do
  let st ← pathStat fs p
  pure (st.mtime, st.size)

/-- `SourceFileLoader._cache_bytecode(source_path, bytecode_path, data)`, `:947-950`:
`_calc_mode(source_path)`, then `self.set_data(bytecode_path, data, _mode=mode)`. -/
def sflCacheBytecode {β : Type} (fs : FS) (setData : UStr → Bytes → Nat → PyE β)
    (sourcePath bytecodePath : UStr) (data : Bytes) : PyE β := do
  let mode ← calcMode fs sourcePath
  setData bytecodePath data mode

theorem rfind_lt (c : Nat) : ∀ (s : UStr) (i : Nat), rfind c s = some i → i < s.length
  | [], i, h => by simp [rfind] at h
  | x :: xs, i, h => by
    simp only [rfind] at h
    cases hr : rfind c xs with
    | some j =>
      rw [hr] at h; simp at h; have := rfind_lt c xs j hr; simp; omega
    | none =>
      rw [hr] at h; simp at h; simp; omega

theorem pathSplit_fst_lt (p : UStr) (h : p ≠ []) : (pathSplit p).1.length < p.length := by
  unfold pathSplit
  cases hr : rfind SEP p with
  | none => simp; exact List.length_pos_iff.mpr h
  | some i => have := rfind_lt SEP p i hr; simp; omega

/-- The `while` loop of `SourceFileLoader.set_data`, `:955-959`: while `parent` is non-empty and
not `_path_isdir`, split off its last part. Returns the remaining parent and the parts in the
order appended. -/
def missingDirs (fs : FS) (parent : UStr) (parts : List UStr) : PyE (UStr × List UStr) :=
  if h : parent = [] then pure (parent, parts) else
  match pathIsdir fs parent with
  | .error e => throw e
  | .ok true => pure (parent, parts)
  | .ok false =>
    have : (pathSplit parent).1.length < parent.length := pathSplit_fst_lt parent h
    missingDirs fs (pathSplit parent).1 (parts ++ [(pathSplit parent).2])
termination_by parent.length

/-- A call `set_data` makes on `_os` beyond `stat`: `mkdir`, then those of `_write_atomic`. -/
inductive SOp where
  | mkdir (path : UStr)
  | w (op : WOp)
  deriving Repr, DecidableEq

/-- The `for` loop of `set_data`, `:961-972`, over `reversed(path_parts)`: join, `mkdir`;
`FileExistsError` continues, another `OSError` makes `set_data` return `None` without writing
(`.ok false`), anything else propagates. `.ok true`: every directory exists, go on writing. -/
def makeDirs (mkdir : UStr → PyE Unit) : UStr → List UStr → List SOp × PyE (UStr × Bool)
  | parent, [] => ([], .ok (parent, true))
  | parent, part :: rest =>
    let parent := pathJoin [parent, part]
    match mkdir parent with
    | .ok () =>
      let (l, r) := makeDirs mkdir parent rest
      (.mkdir parent :: l, r)
    | .error e =>
      if e.cls = "FileExistsError" then
        let (l, r) := makeDirs mkdir parent rest
        (.mkdir parent :: l, r)
      else if isOSError e then ([.mkdir parent], .ok (parent, false))
      else ([.mkdir parent], .error e)

/-- `SourceFileLoader.set_data(path, data, *, _mode)`, `:952-980`; `idp` is `id(path)` for
`_write_atomic`. Returns the calls made and the outcome (`None`). -/
def sflSetData (fs : FS) (mkdir : UStr → PyE Unit) (w : WFS) (path : UStr) (idp mode : Nat) :
    List SOp × PyE Unit :=
  let (parent, _) := pathSplit path
  match missingDirs fs parent [] with
  | .error e => ([], .error e)
  | .ok (parent, parts) =>
    let (l1, r1) := makeDirs mkdir parent parts.reverse
    match r1 with
    | .error e => (l1, .error e)
    | .ok (_, false) => (l1, .ok ())
    | .ok (_, true) =>
      let (l2, r2) := writeAtomic w path idp mode
      let l := l1 ++ l2.map SOp.w
      match r2 with
      | .ok () => (l, .ok ())
      | .error e => if isOSError e then (l, .ok ()) else (l, .error e)

/-! ### `SourcelessFileLoader.get_code`, `FileLoader.get_data` -/

/-- `SourcelessFileLoader.get_code(fullname)`, `:987-1001`: `get_filename`, `get_data`,
`_classify_pyc` (result ignored), `_compile_bytecode(memoryview(data)[16:], name=fullname,
bytecode_path=path)`; `loads` is `marshal.loads`. -/
def slessGetCode (getFilename : PyE String) (getData : String → PyE Bytes)
    (loads : Bytes → PyE Pyc.Loaded) (fullname : String) : PyE Pyc.Loaded := do
  let path ← getFilename
  let data ← getData path
  let _ ← Pyc.classifyPyc data fullname (some fullname)
  Pyc.compileBytecode (loads (data.drop 16)) (some fullname) (some path) none

/-- `FileLoader.get_data(path)`, `:923-930`: an instance of `SourceLoader`,
`SourcelessFileLoader` or `ExtensionFileLoader` (`known`) reads `_io.open_code(str(path))`,
any other `FileLoader` reads `_io.FileIO(path, 'r')`. Opening, reading and closing are one
fallible step for each. -/
def flGetData {P : Type} (known : Bool) (strOf : P → PyE String)
    (openCode : String → PyE Bytes) (fileIO : P → PyE Bytes) (path : P) : PyE Bytes :=
  if known then do
    let s ← strOf path
    openCode s
  else fileIO path

/-! ### `FileLoader.__init__`, `__eq__`, `__hash__` -/

/-- A `FileLoader` or `ExtensionFileLoader` instance: its class (by identity) and `__dict__`
in insertion order (`vars()` shows the order; `==` ignores it). -/
structure LoaderObj where
  cls : Nat
  dict : List (String × Val)

/-- `d[k] = v` on a dict with distinct keys: the entry for `k` is replaced in place, or
appended. -/
def dictStore : List (String × Val) → String → Val → List (String × Val)
  | [], k, v => [(k, v)]
  | p :: d, k, v => if p.1 = k then (k, v) :: d else p :: dictStore d k v

/-- `d[k]`, `none` for a missing key. -/
def dictLookup : List (String × Val) → String → Option Val
  | [], _ => none
  | p :: d, k => if p.1 = k then some p.2 else dictLookup d k

/-- `self.k = v` on an instance whose class defines no `__setattr__` and no data descriptor
`k`: a store into the instance `__dict__`. -/
def setAttr (o : LoaderObj) (k : String) (v : Val) : LoaderObj :=
  { o with dict := dictStore o.dict k v }

/-- The instance `__dict__` entry `k` (`self.k` when the class has no attribute `k`). -/
def dictGet (o : LoaderObj) (k : String) : Option Val := dictLookup o.dict k

/-- `FileLoader.__init__(self, fullname, path)` (`:905-909`) and `ExtensionFileLoader.__init__
(self, name, path)` (`:1016-1018`) on an instance `o`: `self.name = fullname`, then
`self.path = path`. -/
def flInitOn (o : LoaderObj) (name path : Val) : LoaderObj :=
  setAttr (setAttr o "name" name) "path" path

/-- `__init__` on a fresh instance of class `cls` (empty `__dict__`). -/
def flInit (cls : Nat) (name path : Val) : LoaderObj :=
  flInitOn { cls, dict := [] } name path

/-- `d1 == d2` for two attribute dicts with distinct keys: the same keys, and equal values. -/
def dictEq (d1 d2 : List (String × Val)) : Bool :=
  d1.length == d2.length &&
    d1.all fun (k, v) => match d2.find? (·.1 == k) with
      | some (_, v2) => v.pyEq v2
      | none => false

/-- `FileLoader.__eq__` (`:911-913`) and `ExtensionFileLoader.__eq__` (`:1020-1022`):
`self.__class__ == other.__class__ and self.__dict__ == other.__dict__`. -/
def flEq (a b : LoaderObj) : Bool := a.cls == b.cls && dictEq a.dict b.dict

/-- Python's `a ^ b` on ints (two's complement: `negSucc m` is `~m`). -/
def ixor : Int → Int → Int
  | .ofNat m, .ofNat n => .ofNat (m ^^^ n)
  | .negSucc m, .ofNat n => .negSucc (m ^^^ n)
  | .ofNat m, .negSucc n => .negSucc (m ^^^ n)
  | .negSucc m, .negSucc n => .ofNat (m ^^^ n)

/-- `FileLoader.__hash__` (`:915-916`) and `ExtensionFileLoader.__hash__` (`:1024-1025`):
`hash(self.name) ^ hash(self.path)`, with `hash` an arbitrary fallible function of the value
(`TypeError` for an unhashable one) and attribute reads fallible (`AttributeError`). -/
def flHash (hash : Val → PyE Int) (selfName selfPath : PyE Val) : PyE Int := do
  let a ← hash (← selfName)
  let b ← hash (← selfPath)
  pure (ixor a b)

end PyLean.ImportSys.Ext
