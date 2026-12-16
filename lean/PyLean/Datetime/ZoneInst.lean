import PyLean.Datetime.ZoneTzpath

/-!
# `ZoneInfo` construction, `repr`/`str` and pickling (CPython 3.15.2), both twins

`Lib/zoneinfo/_zoneinfo.py` (`ZoneInfo.no_cache`, `_new_instance`, `from_file`, `__str__`,
`__repr__`, `__reduce__`, `_file_reduce`, `_unpickle`, `_find_tzfile`) and
`Modules/_zoneinfo.c` (`zoneinfo_new_instance`, `zoneinfo_ZoneInfo_from_file_impl`,
`zoneinfo_ZoneInfo_no_cache_impl`, `zoneinfo_repr`, `zoneinfo_str`, `zoneinfo_reduce`,
`zoneinfo_ZoneInfo__unpickle_impl`).

Everything the bodies call is a parameter, an arbitrary function that may raise:

* keys (`KeyOps`): `repr(key)`, `format(key, '')` (an f-string replacement field), whether the
  key is `None` and whether it is a `str` (`PyUnicode_Check`); results of `repr()` and
  `format()` are `str` objects or `str` subclass instances (`SV`, `SO`), which an f-string formats
  again through their `__format__` and C's `%U`/`%R` copies as text;
* classes (`Cls`): `__name__` (Python's repr), `__qualname__` and `__module__` (C's `%T`,
  `PyType_GetFullyQualifiedName`);
* the search (`find`: `_tzpath.find_tzfile` as the module holds it at the call for Python, the
  function C captured at import for C; Python's `_find_tzfile` may be overridden by a subclass),
  `_common.load_tzdata`, `open(path, "rb")`;
* file objects (`FileOps`): the reading of `_common.load_data` (both twins), each twin's
  processing of its result, `repr(file_obj)`, `close()` (C) and the `with` protocol (Python:
  `__enter__`, `__exit__` on the normal and on the exceptional path, and the truth of the latter's
  result). A file object is its state, which reading changes, so a `repr` that shows how far the
  file was read is covered.

Exceptions are `Tzpath.ZExc` (MRO and `args[0]`).

Scope limits, stated: allocation (`tp_alloc`, `object.__new__`) succeeds; `__enter__` returns the
object itself (every `io` object does: `iobase_enter`, Modules/_io/iobase.c), which `open` and
`load_tzdata` return; `self.__class__` is `type(self)`; Python instance attributes the bodies
store are not reassigned by the user; no audit hooks.
-/

namespace PyLean.Datetime.Zone.Inst

open PyLean PyLean.Datetime.Zone.Tzpath

/-! ### Values -/

/-- A `str` object returned by `repr()` or `__format__` (both accept `str` subclass instances,
Objects/object.c:791-795, Objects/abstract.c:898-903): its text, and what an f-string replacement
field makes of it (`FORMAT_SIMPLE`, `PyObject_Format(v, NULL)`, Objects/abstract.c:853-906): `none`
for an exact `str` (the object itself, :868-870), `some r` for a subclass instance (its
`__format__('')`, which may raise). -/
structure SV where
  text : Str
  fmt : Option (ZPy Str)
  deriving DecidableEq

/-- An exact `str`. -/
def SV.exact (s : Str) : SV := ⟨s, none⟩

/-- The text an f-string inserts for `v` (`FORMAT_SIMPLE`). -/
def SV.render (v : SV) : ZPy Str :=
  match v.fmt with
  | none => .ok v.text
  | some r => r

/-- The object `str()` returns: the key object itself, or another `str` (or subclass) object with
this text. -/
inductive SO (K : Type) where
  | key (k : K)
  | other (text : Str)
  deriving DecidableEq

/-- The behaviour of key objects. `fmt k` is `format(k, '')`, what `f"{k}"` returns (for an exact
`str` the key itself, `.key k`; for an exact `int` its decimal text; otherwise `__format__('')`,
whose result `PyObject_Format` checks is a `str`). `repr k` is `PyObject_Repr(k)` (its result
checked to be a `str`, Objects/object.c:791-795). `isStr k` is `PyUnicode_Check(k)`. `tyName k`
is `%T` of `k`. -/
structure KeyOps (K : Type) where
  isNone : K → Bool
  repr : K → ZPy SV
  fmt : K → ZPy (SO K)
  isStr : K → Bool
  tyName : K → Str

/-- `__module__` in a class's dictionary: a `str` (or subclass, by its text) or another object. -/
inductive ModV where
  | str (s : Str)
  | other
  deriving DecidableEq

/-- A class: `__name__` (an `SV`: `type.__name__` may be set to a `str` subclass instance),
`__qualname__`, and `__module__` (`none` when the class dictionary has no `__module__`, as for a
class `type()` built from globals without `__name__`). -/
structure Cls where
  name : SV
  qualname : Str
  module : Option ModV
  deriving DecidableEq

/-- `AttributeError(name)`. -/
def attrErr (m : Str) : ZErr := mkExc ["AttributeError", "Exception", "BaseException"] m

/-- `PyType_GetFullyQualifiedName` of a heap type (both C `ZoneInfo` and its subclasses are heap
types), Objects/typeobject.c:1694-1724: `type_module` raises `AttributeError("__module__")`
when the dictionary has none (:1646-1650); a `str` module other than `builtins` and `__main__`
is joined to `__qualname__` with `.`, anything else gives `__qualname__` alone. -/
def fqnC (c : Cls) : ZPy Str :=
  match c.module with
  | none => .error (attrErr (strOf "__module__"))
  | some (.str m) =>
    if m = strOf "builtins" ∨ m = strOf "__main__" then .ok c.qualname
    else .ok (m ++ [46] ++ c.qualname)
  | some .other => .ok c.qualname

/-! ### `repr` and `str` -/

/-- C `zoneinfo_repr`, Modules/_zoneinfo.c:765-774. `PyUnicode_FromFormat` works left to right:
`%T` (`fqnC`), then `%R` (`PyObject_Repr(key)`, whose text is copied). A key of `None` takes
`file_repr` (`%U`, its text); a `ZoneInfo` with key `None` and no `file_repr` fails the `assert`
of :772 and passes `NULL` to `%U` (`none`: undefined behaviour; only `from_file` makes a key of
`None`, and it sets `file_repr`). -/
def reprC {K : Type} (ko : KeyOps K) (cls : Cls) (key : K) (fileRepr : Option SV) :
    Option (ZPy Str) :=
  if !ko.isNone key then                                                    -- :769
    some (do
      let n ← fqnC cls
      let r ← ko.repr key
      pure (n ++ strOf "(key=" ++ r.text ++ strOf ")"))                    -- :770
  else
    match fileRepr with
    | some s => some (do
        let n ← fqnC cls
        pure (n ++ strOf ".from_file(" ++ s.text ++ strOf ")"))            -- :772-773
    | none => none

/-- `AttributeError` for a missing instance attribute (`'T' object has no attribute 'a'`). -/
def noAttr (cls : Cls) (a : String) : ZErr :=
  attrErr ([39] ++ cls.name.text ++ strOf "' object has no attribute '" ++ strOf a ++ [39])

/-- `ZoneInfo.__repr__`, Lib/zoneinfo/_zoneinfo.py:203-207. The f-string evaluates and formats
`self.__class__.__name__`, then `repr(self._key)` and formats that, then joins. A key of `None`
reads `self._file_repr`, which only `from_file` sets. -/
def reprPy {K : Type} (ko : KeyOps K) (cls : Cls) (key : K) (fileRepr : Option SV) : ZPy Str :=
  if !ko.isNone key then do                                                 -- :204
    let n ← cls.name.render
    let r ← ko.repr key
    let r ← r.render
    pure (n ++ strOf "(key=" ++ r ++ strOf ")")                             -- :205
  else do
    let n ← cls.name.render
    match fileRepr with                                                     -- :207
    | none => .error (noAttr cls "_file_repr")
    | some s =>
      let s ← s.render
      pure (n ++ strOf ".from_file(" ++ s ++ strOf ")")

/-- C `zoneinfo_str`, :776-784: the key object itself, or `zoneinfo_repr` (called directly). -/
def strC {K : Type} (ko : KeyOps K) (cls : Cls) (key : K) (fileRepr : Option SV) :
    Option (ZPy (SO K)) :=
  if !ko.isNone key then some (.ok (.key key))                             -- :780-781
  else (reprC ko cls key fileRepr).map (fun r => r.map .other)              -- :783

/-- `str(z)` on a C `ZoneInfo`: `PyObject_Str` (Objects/object.c:800-841) calls `tp_str` and
requires a `str`: `TypeError("%T.__str__() must return a str, not %T")` (:833-836), whose `%T` of
the zone is `fqnC` (an error there replaces the `TypeError`). -/
def strCallC {K : Type} (ko : KeyOps K) (cls : Cls) (key : K) (fileRepr : Option SV) :
    Option (ZPy (SO K)) :=
  (strC ko cls key fileRepr).map fun r =>
    match r with
    | .ok (.key k) =>
      if ko.isStr k then .ok (.key k)
      else match fqnC cls with
        | .error e => .error e
        | .ok n => .error (typeErr (n ++ strOf ".__str__() must return a str, not " ++ ko.tyName k))
    | r => r

/-- `ZoneInfo.__str__`, :197-201: `f"{self._key}"`, or `repr(self)`, which calls `type(self).__repr__`
(`reprSelf`: `reprPy` unless a subclass overrides `__repr__`). `str()` accepts the result:
`format()` returns a `str`, and so does `repr()`. -/
def strPy {K : Type} (ko : KeyOps K) (key : K) (reprSelf : ZPy Str) : ZPy (SO K) :=
  if !ko.isNone key then ko.fmt key                                         -- :198-199
  else reprSelf.map .other                                                  -- :201

/-! ### Pickling -/

/-- `pickle.PicklingError(m)` (`_pickle.PicklingError`). -/
def picklingErr (m : String) : ZErr :=
  mkExc ["PicklingError", "PickleError", "Exception", "BaseException"] (strOf m)

/-- How a C zone was built: `SOURCE_NOCACHE = 0`, `SOURCE_CACHE = 1`, `SOURCE_FILE = 2`
(Modules/_zoneinfo.c:120-122). `tp_alloc` zeroes the object, so a zone no constructor marks is
`nocache`. -/
inductive Src where
  | nocache
  | cache
  | file
  deriving DecidableEq

/-- C `zoneinfo_reduce`, :798-826. A zone from `from_file` raises `pickle.PicklingError`, after
importing it (`pickleImp`, which may fail); otherwise `getattr(self, "_unpickle")` (`attr`, which
may raise) and `(constructor, (key, from_cache))` with `from_cache` an `int` (`Py_BuildValue` `B`). -/
def reduceC {K U : Type} (pickleImp : ZPy Unit) (attr : ZPy U) (key : K) (src : Src) :
    ZPy (U × K × Nat) :=
  if src = .file then                                                       -- :802
    match pickleImp with                                                    -- :804-808
    | .error e => .error e
    | .ok () => .error (picklingErr "Cannot pickle a ZoneInfo file from a file stream.")  -- :810-811
  else
    let fromCache : Nat := if src = .cache then 1 else 0                    -- :816
    match attr with                                                         -- :817-821
    | .error e => .error e
    | .ok ctor => .ok (ctor, key, fromCache)                                -- :823

/-- `ZoneInfo._file_reduce`, :212-217: `import pickle`, then `PicklingError`. -/
def fileReducePy {α : Type} (pickleImp : ZPy Unit) : ZPy α :=
  match pickleImp with
  | .error e => .error e
  | .ok () => .error (picklingErr "Cannot pickle a ZoneInfo file created from a file stream.")

/-- `z.__reduce__()` on a Python zone. `from_file` stored `obj.__reduce__ = obj._file_reduce`
(:90), an instance attribute found first (`fileBased`); otherwise `ZoneInfo.__reduce__`,
:209-210: `self.__class__._unpickle` (`attr`), `self._key`, then `self._from_cache` (`none`:
the attribute was never set, `AttributeError`). -/
def reducePy {K U : Type} (pickleImp : ZPy Unit) (attr : ZPy U) (cls : Cls) (key : K)
    (fromCache : Option Bool) (fileBased : Bool) : ZPy (U × K × Bool) :=
  if fileBased then fileReducePy pickleImp
  else
    match attr with
    | .error e => .error e
    | .ok ctor =>
      match fromCache with
      | none => .error (noAttr cls "_from_cache")
      | some b => .ok (ctor, key, b)

/-- The `from_cache` argument of `_unpickle`: `bool(v)` (`__bool__`/`__len__`, may raise) and,
for C's converter, `v` as an `int` (`none`: no `__index__`, else its outcome) and its type name. -/
structure FcObj where
  truth : ZPy Bool
  index : Option (ZPy Int)
  tyName : Str

/-- The `int` `n` as an `FcObj`. -/
def FcObj.ofInt (n : Int) : FcObj := ⟨.ok (n != 0), some (.ok n), strOf "int"⟩

/-- The `bool` `b` (an `int` subclass). -/
def FcObj.ofBool (b : Bool) : FcObj := ⟨.ok b, some (.ok (if b then 1 else 0)), strOf "bool"⟩

/-- The `unsigned_char(bitwise=True)` converter of `_unpickle` (Modules/clinic/_zoneinfo.c.h:436-450):
`PyLong_AsNativeBytes(v, &from_cache, 1, ALLOW_INDEX | UNSIGNED_BUFFER)`
(Objects/longobject.c:1282-1440): a non-`int` goes through `__index__` (:1305-1311,
`_PyNumber_Index`: `TypeError("'T' object cannot be interpreted as an integer")`); the byte
stored is the low byte of the two's complement; the bytes needed exceed one exactly outside
`-128..255` (:1358-1369; `_PyLong_NumBits` for non-compact values), and then
`DeprecationWarning("integer value out of range")` is issued (`warn`, which raises under an
`error` filter). -/
def ucharBitwise (v : FcObj) (warn : ZPy Unit) : ZPy Nat :=
  match v.index with
  | none => .error (typeErr ([39] ++ v.tyName ++ strOf "' object cannot be interpreted as an integer"))
  | some (.error e) => .error e
  | some (.ok n) =>
    let b := (n % 256).toNat
    if n < -128 ∨ 255 < n then
      match warn with
      | .error e => .error e
      | .ok () => .ok b
    else .ok b

/-- C `zoneinfo_ZoneInfo__unpickle_impl`, Modules/_zoneinfo.c:840-856, after the converter:
a nonzero byte calls `zoneinfo_ZoneInfo_impl` directly (`impl`, the cached constructor), zero
calls `zoneinfo_new_instance` directly (`newInst`, which leaves `source` at `SOURCE_NOCACHE`). -/
def unpickleC {R : Type} (v : FcObj) (warn : ZPy Unit) (impl newInst : ZPy R) : ZPy R :=
  match ucharBitwise v warn with
  | .error e => .error e
  | .ok b => if b ≠ 0 then impl else newInst                               -- :844-855

/-- `ZoneInfo._unpickle`, Lib/zoneinfo/_zoneinfo.py:219-224: `if from_cache:` (its truth), then
`cls(key)` (`callCls`: `type.__call__`, so a subclass's `__new__` and `__init__` run) or
`cls.no_cache(key)` (`noCache`, looked up on the class). -/
def unpicklePy {R : Type} (v : FcObj) (callCls noCache : ZPy R) : ZPy R :=
  match v.truth with
  | .error e => .error e
  | .ok true => callCls                                                     -- :221-222
  | .ok false => noCache                                                    -- :223-224

/-! ### Construction -/

/-- File objects. `F` is a file object's state. `loadData f` is `_common.load_data(f)`, which both
twins call first (C `load_data`, Modules/_zoneinfo.c:973-978; Python `_load_file`,
_zoneinfo.py:231-233): its outcome and the file's state afterwards. `postC`/`postPy` are what each
twin builds from that outcome (`loadDataC`, `loadFilePy`). `repr f` is `repr(file_obj)`; `close f`
is `file_obj.close()`; `enter f` is the `with` statement's lookup of `__enter__`/`__exit__` and
the `__enter__()` call (returning the object itself, in its state afterwards); `exitN f` is
`__exit__(None, None, None)` and `exitE f e` is `__exit__(type(e), e, tb)` with the truth of its
result. -/
structure FileOps (F D ZC ZP : Type) where
  loadData : F → ZPy D × F
  postC : D → ZPy ZC
  postPy : D → ZPy ZP
  repr : F → ZPy SV
  close : F → ZPy Unit
  enter : F → ZPy F
  exitN : F → ZPy Unit
  exitE : F → ZErr → ZPy Bool

/-- C `load_data` on a file object: `_common.load_data`, then C's processing. -/
def loadC {F D ZC ZP : Type} (fo : FileOps F D ZC ZP) (f : F) : ZPy ZC × F :=
  let (r, f') := fo.loadData f
  (r.bind fo.postC, f')

/-- `ZoneInfo._load_file` (the reviewed `loadFilePy` after `_common.load_data`), or a subclass's
override `ov` of it. -/
def loadPy {F D ZC ZP : Type} (fo : FileOps F D ZC ZP) (ov : Option (F → ZPy ZP × F)) (f : F) :
    ZPy ZP × F :=
  match ov with
  | some g => g f
  | none => let (r, f') := fo.loadData f; (r.bind fo.postPy, f')

/-- The functions `_new_instance` reaches: `find key` (`_tzpath.find_tzfile`), `tzdata key`
(`_common.load_tzdata`, looked up on the module at the call by both twins) and `openRb p`
(`open(p, "rb")`; C calls the `io.open` it captured, the same function). -/
structure NewEnv (K P F : Type) where
  find : K → ZPy (Option P)
  tzdata : K → ZPy F
  openRb : P → ZPy F

/-- A C `PyZoneInfo_ZoneInfo` as these functions leave it: the class, `key`, `source`,
`file_repr` and the loaded data. -/
structure ZIC (K ZC : Type) where
  cls : Cls
  key : K
  source : Src
  fileRepr : Option SV
  zone : ZC

/-- A Python `ZoneInfo` instance: the class, `_key`, `_from_cache` (`none` until set),
`_file_path` (`none` when not set by `_new_instance`), `_file_repr`, whether the instance
attribute `__reduce__` is `_file_reduce`, and the data `_load_file` stored (`none` when a
suppressing `__exit__` let `_new_instance` return without it). -/
structure ZIP (K P ZP : Type) where
  cls : Cls
  key : K
  fromCache : Option Bool
  filePath : Option (Option P)
  fileRepr : Option SV
  fileBased : Bool
  zone : Option ZP

/-- The part of C `zoneinfo_new_instance` after the file object `f` exists, Modules/_zoneinfo.c:258-288:
`load_data`, then the file is closed once: after a successful load by :264-269 (an error there is
the result), after a failed one by the cleanup (:277-288), whose `close` error replaces the load
error (`_PyErr_ChainExceptions1` makes the load error its context). -/
def newBodyC {K F D ZC ZP : Type} (fo : FileOps F D ZC ZP) (cls : Cls) (key : K) (f : F) :
    ZPy (ZIC K ZC) :=
  let (r, f') := loadC fo f                                                 -- :260-262
  match r with
  | .ok z =>
    match fo.close f' with                                                  -- :264-269
    | .error x => .error x
    | .ok () => .ok ⟨cls, key, .nocache, none, z⟩                           -- :271
  | .error x =>
    match fo.close f' with                                                  -- :277-288
    | .error x2 => .error x2
    | .ok () => .error x

/-- C `zoneinfo_new_instance`, Modules/_zoneinfo.c:226-290, with `find` the `_tzpath.find_tzfile`
captured at import (`state->_tzpath_find_tzfile`): `find_tzfile(key)`; on `None`,
`_common.load_tzdata(key)`; then `tp_alloc` and, for a path, `io.open(path, "rb")`; then
`newBodyC`. -/
def newInstanceC {K P F D ZC ZP : Type} (e : NewEnv K P F) (fo : FileOps F D ZC ZP) (cls : Cls)
    (key : K) : ZPy (ZIC K ZC) :=
  match e.find key with                                                     -- :231-235
  | .error x => .error x
  | .ok none =>
    match e.tzdata key with                                                 -- :236-243
    | .error x => .error x
    | .ok f => newBodyC fo cls key f
  | .ok (some p) =>
    match e.openRb p with                                                   -- :246, :251-257
    | .error x => .error x
    | .ok f => newBodyC fo cls key f

/-- `ZoneInfo._find_tzfile(self, key)`, Lib/zoneinfo/_zoneinfo.py:226-227: `_tzpath.find_tzfile(key)`,
with `_tzpath.find_tzfile` read from the module at the call (`modFind`); a subclass may override
the method (`ov`), and `_new_instance` calls it through the instance. -/
def findTzfilePy {K P : Type} (ov : Option (K → ZPy (Option P))) (modFind : K → ZPy (Option P))
    (key : K) : ZPy (Option P) :=
  match ov with
  | some g => g key
  | none => modFind key

/-- The `with file_obj as f: obj._load_file(f)` of `_new_instance`, :76-77: `__enter__`, the body,
then `__exit__`; an exception in the body goes to `__exit__`, and is suppressed when its result is
true (the instance is then returned without the data). -/
def withLoad {F D ZC ZP : Type} (fo : FileOps F D ZC ZP) (ov : Option (F → ZPy ZP × F)) (fobj : F) :
    ZPy (Option ZP) :=
  match fo.enter fobj with
  | .error x => .error x
  | .ok f =>
    let (r, f') := loadPy fo ov f
    match r with
    | .ok z =>
      match fo.exitN f' with
      | .error x => .error x
      | .ok () => .ok (some z)
    | .error x =>
      match fo.exitE f' x with
      | .error x2 => .error x2
      | .ok true => .ok none
      | .ok false => .error x

/-- The part of `_new_instance` after the file object `f` exists, :76-79: the `with` statement,
then the instance (`_file_path` is `path`). -/
def newBodyPy {K P F D ZC ZP : Type} (fo : FileOps F D ZC ZP) (ov : Option (F → ZPy ZP × F))
    (cls : Cls) (key : K) (path : Option P) (f : F) : ZPy (ZIP K P ZP) :=
  match withLoad fo ov f with                                               -- :76-77
  | .error x => .error x
  | .ok z => .ok ⟨cls, key, none, some path, none, false, z⟩                -- :79

/-- Python's hooks: a subclass's `_find_tzfile` and `_load_file`. -/
structure Hooks (K P F ZP : Type) where
  find : Option (K → ZPy (Option P))
  load : Option (F → ZPy ZP × F)

/-- `ZoneInfo._new_instance(cls, key)`, :66-79: `super().__new__(cls)`, `_key`, then
`obj._find_tzfile(key)` (`findTzfilePy`, with `e.find` the module's `find_tzfile`), `open` or
`_common.load_tzdata`, and `newBodyPy`. -/
def newInstancePy {K P F D ZC ZP : Type} (e : NewEnv K P F) (fo : FileOps F D ZC ZP)
    (h : Hooks K P F ZP) (cls : Cls) (key : K) : ZPy (ZIP K P ZP) :=
  match findTzfilePy h.find e.find key with                                 -- :69
  | .error x => .error x
  | .ok path =>
    let fobj := match path with                                             -- :71-74
      | some p => e.openRb p
      | none => e.tzdata key
    match fobj with
    | .error x => .error x
    | .ok f => newBodyPy fo h.load cls key path f

/-- C `zoneinfo_ZoneInfo_no_cache_impl`, :479-491: `zoneinfo_new_instance`, then
`source = SOURCE_NOCACHE`. -/
def noCacheC {K P F D ZC ZP : Type} (e : NewEnv K P F) (fo : FileOps F D ZC ZP) (cls : Cls)
    (key : K) : ZPy (ZIC K ZC) :=
  match newInstanceC e fo cls key with
  | .ok z => .ok { z with source := .nocache }                              -- :485-488
  | .error x => .error x

/-- `ZoneInfo.no_cache`, :58-63: `cls._new_instance(key)` (`newInst`: `newInstancePy` unless a
subclass overrides it), then `obj._from_cache = False`. -/
def noCachePy {K P ZP : Type} (newInst : ZPy (ZIP K P ZP)) : ZPy (ZIP K P ZP) :=
  match newInst with
  | .error x => .error x
  | .ok obj => .ok { obj with fromCache := some false }                     -- :61

/-- C `zoneinfo_ZoneInfo_from_file_impl`, :433-466: `repr(file_obj)` first (:446-449), then
`load_data` (:451-454), then `source`, `file_repr` and `key`. The result carries the file's state. -/
def fromFileC {K F D ZC ZP : Type} (fo : FileOps F D ZC ZP) (cls : Cls) (fileObj : F) (key : K) :
    ZPy (ZIC K ZC) × F :=
  match fo.repr fileObj with
  | .error x => (.error x, fileObj)
  | .ok r =>
    let (res, f') := loadC fo fileObj
    match res with
    | .error x => (.error x, f')
    | .ok z => (.ok ⟨cls, key, .file, some r, z⟩, f')                     -- :456-459

/-- `ZoneInfo.from_file`, Lib/zoneinfo/_zoneinfo.py:81-92: `obj._load_file(file_obj)` first (:86),
then `repr(file_obj)` (:87), on the file as reading left it; then the instance attribute
`__reduce__` (:90). -/
def fromFilePy {K P F D ZC ZP : Type} (fo : FileOps F D ZC ZP) (ov : Option (F → ZPy ZP × F))
    (cls : Cls) (fileObj : F) (key : K) : ZPy (ZIP K P ZP) × F :=
  let (res, f') := loadPy fo ov fileObj
  match res with
  | .error x => (.error x, f')
  | .ok z =>
    match fo.repr f' with
    | .error x => (.error x, f')
    | .ok r => (.ok ⟨cls, key, none, some none, some r, true, some z⟩, f')

end PyLean.Datetime.Zone.Inst
