import PyLean.ImportSys.MetaText

/-!
`importlib.metadata` (CPython 3.15.2): `EntryPoint` (`__init__.py:144-314`), `EntryPoints`
(`:317-370`) and `PackageNotFoundError` (`:59-68`), over the dispatcher `D` of the
`importlib.resources` model (`Resources.lean`): every attribute read, call, `==`, truth test,
`repr`, `format`, `iter` and `next` on an object the caller supplies goes through it, may raise
and may change the state.

An `EntryPoint` is exact (scope: no subclass); it is the Lean record `EP` of its instance
dictionary (`name`, `value`, `group`, and `dist` once `_for` ran) and its cached `_match`
(`functools.cached_property` stores it in the instance dictionary on the first access, which
`__init__` makes). Its other class attributes (`pattern`, `load`, `__class__`, ...) are
`MM.epCls`. The elements of an `EntryPoints` are any objects (`select` calls their `matches`,
`names` reads their `name`).
-/

namespace PyLean.ImportSys.Meta

open PyLean.ImportSys.Rsrc PyLean.ImportSys.CachePath

variable {S O : Type}

/-- The externals of the `importlib.metadata` model. -/
structure MM (S O : Type) where
  /-- `a < b` (`PyObject_RichCompare(a, b, Py_LT)`): its result object, or what it raised. -/
  lt : V O → V O → R S O (V O)
  /-- `a OP b` for the other rich comparisons (`">"`, `"!="`): its result object. -/
  cmp : String → V O → V O → R S O (V O)
  /-- `x in s` for a set holding `xs` (`PyObject_Hash`, then the probe and `==`). -/
  setHas : List (V O) → V O → R S O Bool
  /-- `PyObject_Hash(v)` (`-1` is never a result: `slot_tp_hash` turns it into `-2`). -/
  hash : V O → R S O Int
  /-- `set.add(x)` on a set holding `xs` (`PyObject_Hash`, then the probe and `==`): the members
  after. -/
  setAdd : List (V O) → V O → R S O (List (V O))
  /-- `importlib.import_module(name)`. -/
  importModule : V O → R S O (V O)
  /-- An `EntryPoint` class attribute (`pattern`, the methods, `__class__`, ...) by name;
  `AttributeError` for a name the class does not have. -/
  epCls : String → R S O (V O)
  /-- `_adapters.Message(email.message_from_string(text))` (`_assemble_message`). -/
  assemble : V O → R S O (V O)
  /-- `text.splitlines()` and `str.strip` of each line, for a `text` that is not an exact `str`
  (scope: the documented `read_text` returns `str` or `None`). -/
  linesOther : V O → R S O (List UStr)
  /-- `DistributionFinder.Context(**kwargs)`: a new object whose instance dictionary is
  `kwargs`. -/
  mkContext : List (String × V O) → V O
  /-- `PathDistribution(path)` (`__init__.py:1013-1018`): allocates a new object whose `_path` is
  `path` (no user code). -/
  mkPathDist : V O → R S O (V O)
  /-- The code points of an instance of a `str` subclass (`PyUnicode_Check` without
  `PyUnicode_CheckExact`; reading them runs no user code); `none` for any other object. -/
  strSub : O → Option UStr
  /-- `Py_TYPE(o)->tp_name` of an opaque object. -/
  tpName : O → String
  /-- `PyObject_GetBuffer(o, view, PyBUF_SIMPLE)` for an object that is not a `str`: `none` when
  it fails (its exception is discarded by the caller), `some null` when it succeeds, `null`
  telling whether `view->buf` is `NULL`; a Python `__buffer__`/`__release_buffer__` may run and
  change the state. -/
  getBuffer : O → S → S × Option Bool
  /-- A new `list` object holding the items (allocation, no user code). -/
  mkList : List (V O) → R S O (V O)

/-- `UStr` as the name `getattr` takes. -/
def toStr (s : UStr) : String := String.mk (s.map Char.ofNat)

/-- The exception classes this file defines. -/
def mkPNF (name : V O) : PE O :=
  { mro := ["PackageNotFoundError", "ModuleNotFoundError", "ImportError", "Exception", "BaseException"],
    args := [name] }

def mkMNF (msg : String) : PE O :=
  { mro := ["MetadataNotFound", "FileNotFoundError", "OSError", "Exception", "BaseException"],
    args := [.str (u msg)] }

/-! ### `EntryPoint` -/

/-- An `EntryPoint`: its instance dictionary and its cached `_match`. -/
structure EP (O : Type) where
  name : V O
  value : V O
  group : V O
  dist : V O := .none
  module : UStr
  attr : Option UStr
  extras : Option UStr

/-- `_match` (`__init__.py:239-249`) for an exact or subclass `str` value with code points `s`:
`self.pattern.match(self.value)` (`epParse`); no match raises `ValueError(msg, self.value)`. -/
def epMatchStr (value : V O) (s : UStr) : Except (PE O) (UStr × Option UStr × Option UStr) :=
  match epParse s with
  | some r => .ok r
  | none => .error (mkEA "ValueError" [.str (u epMsg), value])

/-- `getstring`'s buffer path for an object that is not a `str`: it always fails here (see
`reText`), with the state `PyObject_GetBuffer` left. -/
def bufText (M : MM S O) (o : O) : R S O UStr := fun st =>
  match M.getBuffer o st with
  | (st1, none) => (st1, .error (mkE "TypeError"
      ("expected string or bytes-like object, got '" ++ M.tpName o ++ "'")))
  | (st1, some true) => (st1, .error (mkE "ValueError" "Buffer is NULL"))
  | (st1, some false) => (st1, .error (mkE "TypeError" "cannot use a string pattern on a bytes-like object"))

/-- The code points `re` matches a `str` pattern against (`getstring`, `Modules/_sre/sre.c:500-535`,
and `state_init`, `:560-568`): an exact `str` or a `str` subclass gives its code points (no user
code); any other object must export a buffer: when `PyObject_GetBuffer` fails, `TypeError
("expected string or bytes-like object, got '<tp_name>'")`; a `NULL` buffer is `ValueError
('Buffer is NULL')`; any other buffer meets the `str` pattern: `TypeError('cannot use a string
pattern on a bytes-like object')`. The values other than `str` and opaque objects (`None`,
`bool`, `int`, the tuples and instances this code builds) export no buffer. -/
def reText (M : MM S O) (v : V O) : R S O UStr :=
  match v with
  | .str s => pure s
  | .obj o =>
    match M.strSub o with
    | some t => pure t
    | none => bufText M o
  | v => RE.raise (mkE "TypeError" ("expected string or bytes-like object, got '" ++ v.tname ++ "'"))

/-- `_match` on any value (`:239-249`): `self.pattern.match(self.value)` on the value's code points
(`reText`), then `epMatchStr`. -/
def epMatch (M : MM S O) (value : V O) : R S O (UStr × Option UStr × Option UStr) := do
  let s ← reText M value
  match epMatchStr value s with
  | .ok r => pure r
  | .error e => RE.raise e

/-- `EntryPoint(name, value, group)`, `__init__.py:214-216`: `vars(self).update(...)` stores the
three (no user code), then `self.module` computes and caches `_match`. -/
def epInit (M : MM S O) (name value group : V O) : R S O (EP O) := do
  let (m, a, e) ← epMatch M value
  pure { name, value, group, module := m, attr := a, extras := e }

/-- `EntryPoint(name, value, group)` for an exact `str` value (no user code runs). -/
def epInitStr (name : V O) (s : UStr) (group : V O) : Except (PE O) (EP O) := do
  let (m, a, e) ← epMatchStr (.str s) s
  pure { name, value := .str s, group, module := m, attr := a, extras := e }

/-- `EntryPoint.extras`, `:235-237`: `re.findall(r'\w+', self._match.extras or '')`. -/
def epExtras (ep : EP O) : List UStr := findWords (ep.extras.getD [])

/-- `getattr(ep, k)`: the properties `module` (`:227-229`), `attr` (`:231-233`), `extras`, the
instance dictionary (`name`, `value`, `group`, `dist`, whose class default is `None`), else the
class. -/
def epGetattr (M : MM S O) (ep : EP O) (k : String) : R S O (V O) :=
  match k with
  | "module" => pure (.str ep.module)
  | "attr" => pure (match ep.attr with | some a => .str a | none => .none)
  | "extras" => M.mkList ((epExtras ep).map .str)
  | "name" => pure ep.name
  | "value" => pure ep.value
  | "group" => pure ep.group
  | "dist" => pure ep.dist
  | k => M.epCls k

/-- `str.split('.')`. -/
def splitDot : UStr → List UStr
  | [] => [[]]
  | c :: cs => if c = 46 then [] :: splitDot cs else
    match splitDot cs with
    | w :: ws => (c :: w) :: ws
    | [] => [[c]]

/-- `functools.reduce(getattr, parts, obj)`: each `getattr` in order, the first exception
propagating. -/
def getattrChain (d : D S O) : V O → List UStr → R S O (V O)
  | o, [] => pure o
  | o, p :: ps => do
    let o1 ← d.getattr o (toStr p)
    getattrChain d o1 ps

/-- `EntryPoint.load()`, `__init__.py:218-225`: `import_module(self.module)`, then
`functools.reduce(getattr, filter(None, (self.attr or '').split('.')), module)`. -/
def epLoad (d : D S O) (M : MM S O) (ep : EP O) : R S O (V O) := do
  let m ← M.importModule (.str ep.module)
  getattrChain d m ((splitDot (ep.attr.getD [])).filter (· ≠ []))

/-- `EntryPoint._for(dist)`, `:251-253`: `vars(self).update(dist=dist)` (bypassing
`__setattr__`), returning `self`. -/
def epFor (ep : EP O) (dist : V O) : EP O := { ep with dist := dist }

/-- `EntryPoint._for(dist)` on the heap, `:251-253`: `EntryPoint` objects by identity (an id to
its instance dictionary). `vars(self).update(dist=dist)` mutates the object `self` in place
(every reference to it sees `dist`; no user code: `vars` of an exact `EntryPoint` is its
`__dict__`, the key is a `str`), the other objects are untouched, and `return self` gives the
same object back, not a copy. Returns the heap after and the id returned. -/
def epForH (h : Nat → Option (EP O)) (self : Nat) (dist : V O) : (Nat → Option (EP O)) × Nat :=
  (fun i => if i = self then (h i).map (fun ep => epFor ep dist) else h i, self)

/-- The message of `_disallow_dist`, `:287-292`. -/
def distMsg : String :=
  "\"dist\" is not suitable for matching. Instead, use Distribution.entry_points.select() on a located distribution."

/-- `EntryPoint._disallow_dist(params)`, `:280-293`. -/
def disallowDist (params : List (String × V O)) : R S O Unit :=
  if params.any (·.1 == "dist") then RE.raise (mkE "ValueError" distMsg) else pure ()

/-- `all(map(operator.eq, params.values(), attrs))` with `attrs` the generator
`(getattr(self, param) for param in params)` (`builtin_all`, `Python/bltinmodule.c:386-421`;
`map_next`, `:1571-1620`): per parameter, `map_next` reads its value (the `kwargs` dict's
values iterator, no user code), then the generator's `getattr` (in the generator a
`StopIteration` becomes `RuntimeError`, `Objects/genobject.c`), then calls `operator.eq(value,
attr)`. When that call raises, `map_next` returns `NULL`: `all` leaves its loop (`:399-401`) and
a pending `StopIteration` (or subclass) is cleared and `all` returns `True` (`:414-420`), any
other exception propagates. Otherwise `PyObject_IsTrue` of the result (`:402`: its exception,
`StopIteration` included, propagates, `:404-407`); the first false stops with `False`. -/
def matchLoop (d : D S O) (get : String → R S O (V O)) : List (String × V O) → R S O Bool
  | [] => pure true
  | (k, v) :: ps => do
    let a ← genGuard (get k)
    match ← catchC "StopIteration" (do let r ← d.eq v a; pure (some r)) (fun _ => pure none) with
    | none => pure true
    | some r => if ← d.truth r then matchLoop d get ps else pure false

/-- `EntryPoint.matches(**params)`, `:255-277`. -/
def epMatches (d : D S O) (M : MM S O) (ep : EP O) (params : List (String × V O)) : R S O Bool := do
  disallowDist params
  matchLoop d (epGetattr M ep) params

/-- `EntryPoint._key()`, `:295-296`. -/
def epKey (ep : EP O) : V O := .tup [ep.name, ep.value, ep.group]

/-- `self._key() == other._key()` (`__eq__`, `:301-302`): `other._key` read and called, then the
tuple comparison (its result object). -/
def epEq (d : D S O) (ep : EP O) (other : V O) : R S O (V O) := do
  let ok ← callm d other "_key" []
  d.eq (epKey ep) ok

/-- `self._key() < other._key()` (`__lt__`, `:298-299`). -/
def epLt (d : D S O) (M : MM S O) (ep : EP O) (other : V O) : R S O (V O) := do
  let ok ← callm d other "_key" []
  M.lt (epKey ep) ok

/-- `EntryPoint.__setattr__`, `:304-305`. -/
def epSetattr (_name _value : V O) : R S O Unit :=
  RE.raise (mkE "AttributeError" "EntryPoint objects are immutable.")

/-- `EntryPoint.__repr__`, `:307-311`: the `repr` of `name`, `value`, `group` in order. -/
def epRepr (d : D S O) (ep : EP O) : R S O UStr := do
  let a ← d.repr ep.name
  let b ← d.repr ep.value
  let c ← d.repr ep.group
  pure (u "EntryPoint(name=" ++ a ++ u ", value=" ++ b ++ u ", group=" ++ c ++ u ")")

/-! ### `tuple.__hash__` (`Objects/tupleobject.c:371-413`, 64-bit) -/

def xxP1 : Nat := 11400714785074694791
def xxP2 : Nat := 14029467366897019727
def xxP5 : Nat := 2870177450012600261
def w64 (x : Nat) : Nat := x % 2 ^ 64
def rotl31 (x : Nat) : Nat := w64 (x * 2 ^ 31) ||| (x / 2 ^ 33)
/-- One lane: `acc += lane * P2; acc = rotl(acc, 31); acc *= P1`. -/
def xxStep (acc : Nat) (lane : Int) : Nat :=
  w64 (rotl31 (w64 (acc + (lane % (2 ^ 64 : Int)).toNat * xxP2)) * xxP1)
/-- `Py_uhash_t` to `Py_hash_t`. -/
def toSigned (x : Nat) : Int := if x < 2 ^ 63 then x else (x : Int) - 2 ^ 64

/-- `tuple_hash`: each item's `PyObject_Hash` in order (an exception stops it), the lanes
combined, the length added, `-1` replaced by `1546275796`. -/
def hashLanes (M : MM S O) : Nat → List (V O) → R S O Nat
  | acc, [] => pure acc
  | acc, x :: xs => do
    let lane ← M.hash x
    hashLanes M (xxStep acc lane) xs

def tupleHash (M : MM S O) (xs : List (V O)) : R S O Int := do
  let acc ← hashLanes M xxP5 xs
  let acc := w64 (acc + (xs.length ^^^ (xxP5 ^^^ 3527539)))
  pure (toSigned (if acc = 2 ^ 64 - 1 then 1546275796 else acc))

/-- `EntryPoint.__hash__`, `:313-314`: `hash(self._key())`. -/
def epHash (M : MM S O) (ep : EP O) : R S O Int := tupleHash M [ep.name, ep.value, ep.group]

/-! ### `EntryPoints` -/

/-- The generator `(ep for ep in self if ep.matches(**params))` drained by `EntryPoints(...)`
(`select`, `:340-345`): per element `ep.matches(**params)` and its truth, a `StopIteration` from
either becoming `RuntimeError` (PEP 479). -/
def epsSelect (d : D S O) (eps : List (V O)) (params : List (String × V O)) : R S O (List (V O)) :=
  match eps with
  | [] => pure []
  | ep :: rest => do
    let keep ← genGuard (do
      let r ← callm d ep "matches" [] params
      d.truth r)
    let tl ← epsSelect d rest params
    pure (if keep then ep :: tl else tl)

/-- `EntryPoints.__getitem__(name)`, `:324-331`: `next(iter(self.select(name=name)))`, a
`StopIteration` becoming `KeyError(name)`. -/
def epsGetitem (d : D S O) (eps : List (V O)) (name : V O) : R S O (V O) :=
  catchC "StopIteration" (do
    let sel ← epsSelect d eps [("name", name)]
    match sel with
    | x :: _ => pure x
    | [] => RE.raise (mkE0 "StopIteration")) (fun _ => RE.raise (mkEA "KeyError" [name]))

/-- `{getattr(ep, attr) for ep in self}` (`names`, `:348-352`; `groups`, `:355-359`): a set
comprehension (inlined, so a `StopIteration` propagates as it is), each attribute read then
added. -/
def epsAttrSet (d : D S O) (M : MM S O) (attr : String) : List (V O) → List (V O) → R S O (List (V O))
  | [], acc => pure acc
  | ep :: eps, acc => do
    let x ← d.getattr ep attr
    let acc1 ← M.setAdd acc x
    epsAttrSet d M attr eps acc1

def epsNames (d : D S O) (M : MM S O) (eps : List (V O)) : R S O (List (V O)) := epsAttrSet d M "name" eps []
def epsGroups (d : D S O) (M : MM S O) (eps : List (V O)) : R S O (List (V O)) := epsAttrSet d M "group" eps []

/-- `repr` of a tuple (`tuple_repr`, `Objects/tupleobject.c`): `()`, `(r,)`, `(r1, r2, ...)`, the
items' `repr` in order. -/
def reprAll (d : D S O) : List (V O) → R S O (List UStr)
  | [] => pure []
  | x :: xs => do
    let r ← d.repr x
    let rs ← reprAll d xs
    pure (r :: rs)

def tupleRepr (d : D S O) (xs : List (V O)) : R S O UStr := do
  let rs ← reprAll d xs
  match rs with
  | [] => pure (u "()")
  | [r] => pure (u "(" ++ r ++ u ",)")
  | rs => pure (u "(" ++ (u ", ").intercalate rs ++ u ")")

/-- `EntryPoints.__repr__`, `:333-338`: `'%s(%r)' % (self.__class__.__name__, tuple(self))`, with
`cn` the class's `__name__` (`EntryPoints` or a subclass's; scope: classes by identity, no
metaclass overriding `__name__`); `tuple(self)` copies the items (no user code: `EntryPoints`
does not override `__iter__`). -/
def epsRepr (d : D S O) (cn : UStr) (eps : List (V O)) : R S O UStr := do
  let t ← tupleRepr d eps
  pure (cn ++ u "(" ++ t ++ u ")")

/-- The lines `EntryPoints._from_text` reads: `text or ''` (its truth), then
`Sectioned.section_pairs`'s `text.splitlines()`. -/
def textLines (d : D S O) (M : MM S O) (text : V O) : R S O (List UStr) := do
  if !(← d.truth text) then pure []
  else match text with
    | .str t => pure (splitlinesS t)
    | v => M.linesOther v

/-- `section_pairs` and `EntryPoint(...)` per named section, interleaved as the generators run
(`_from_text`, `:366-370`, drained by `_from_text_for`, `:362-363`): per section line,
`Pair.parse`, then `EntryPoint(name=pair.name, value=pair.value, group=section)`, then
`_for(dist)`. -/
def epsFromPairs (dist : V O) : List (UStr × UStr) → Except (PE O) (List (EP O))
  | [] => .ok []
  | (n, v) :: ps => do
    let (a, b) ← pairParse v
    let ep ← epInitStr (.str a) b (.str n)
    let rest ← epsFromPairs dist ps
    pure (epFor ep dist :: rest)

/-- The named sections of `read(text, filter_=valid)`, as `(section, line)`. -/
def namedLines (lines : List UStr) : List (UStr × UStr) :=
  (readValid lines none []).filterMap fun p => p.name.map (·, p.value)

def epsFromTextFor (d : D S O) (M : MM S O) (text dist : V O) : R S O (List (EP O)) := do
  let lines ← textLines d M text
  match epsFromPairs dist (namedLines lines) with
  | .ok eps => pure eps
  | .error e => RE.raise e

/-! ### `PackageNotFoundError` -/

/-- `PackageNotFoundError.name`, `:65-68`: `(name,) = self.args`. -/
def pnfName (args : List (V O)) : R S O (V O) :=
  match args with
  | [n] => pure n
  | [] => RE.raise (mkE "ValueError" "not enough values to unpack (expected 1, got 0)")
  | as => RE.raise (mkE "ValueError" ("too many values to unpack (expected 1, got " ++ toString as.length ++ ")"))

/-- `PackageNotFoundError.__str__`, `:62-63`: `f"No package metadata was found for {self.name}"`. -/
def pnfStr (d : D S O) (args : List (V O)) : R S O UStr := do
  let n ← pnfName args
  let t ← d.fmt n
  pure (u "No package metadata was found for " ++ t)

end PyLean.ImportSys.Meta
