import PyLean.UnicodeObj.CodecsPyBase
import PyLean.CoreLibs.EnumDC.DcHashTab

/-!
The bodies of `Lib/codecs.py` (CPython 3.15.2, unchanged from 3.14.7) that this slice covers:
`CodecInfo` (:83-115), the incremental coders (:183-340), `iterencode`/`iterdecode`
(:1043-1077) and the charmap helpers (:1081-1110). See `CodecsPyBase` for the value model and the
scope limits.
-/

namespace PyLean.UnicodeObj.CodecsPy

open PyLean PyLean.UnicodeObj PyLean.UnicodeObj.Codecs

variable {σ : Type}

/-! ## CodecInfo, codecs.py:83-115 -/

/-- The `tp_new` slot of a type, as `tp_new_wrapper` (Objects/typeobject.c:10554-10560) compares
it: `slot_tp_new` (a class whose `__dict__` or a heap base defines `__new__` in Python), `NULL`,
`tuple_new` (`PyTuple_Type.tp_new`), or any other C function. -/
inductive NewSlot where
  | slotTpNew
  | null
  | tupleNew
  | other
  deriving DecidableEq, Repr

/-- The facts about a type object that `tuple.__new__(cls, ...)` reads (Objects/typeobject.c:10513-10589,
then `tuple_new`, Objects/clinic/tupleobject.c.h:90-112, and `tuple_new_impl`,
Objects/tupleobject.c:808-820). -/
structure TypeFacts where
  /-- `tp_name` (for a heap type, its `__name__`; for a static type, the dotted C name). -/
  name : String
  /-- `PyType_IsSubtype(cls, &PyTuple_Type)`: `tuple` is in `cls.tp_mro`. -/
  subTuple : Bool
  /-- `cls`, `cls->tp_base`, `cls->tp_base->tp_base`, ... until `NULL`: each one's `tp_name` and
  `tp_new`. -/
  bases : List (String × NewSlot)
  /-- `cls == &PyTuple_Type` (Objects/tupleobject.c:811). -/
  isTuple : Bool
  /-- The instances `cls->tp_alloc` makes have a `__dict__` (no `__slots__` all the way up to
  `tuple`). -/
  hasDict : Bool

/-- The `cls` argument of `CodecInfo.__new__`: any object. A non-type is known by the `tp_name`
of its type; a type by its facts. -/
inductive Cls where
  | notType (tp : String)
  | type (T : TypeFacts)

/-- The `staticbase` walk, Objects/typeobject.c:10554-10556:
`while (staticbase && staticbase->tp_new == slot_tp_new) staticbase = staticbase->tp_base;`
`none` is `staticbase == NULL`. -/
def staticBase : List (String × NewSlot) → Option (String × NewSlot)
  | [] => none
  | b :: rest => if b.2 = .slotTpNew then staticBase rest else some b

/-- `tuple.__new__(cls, iterable)` up to the object it returns or the exception, for the exact
4-tuple `iterable` that codecs.py:97 builds: `tp_new_wrapper`'s checks in source order
(Objects/typeobject.c:10532-10571), then `tuple_new_impl` (Objects/tupleobject.c:808-820): for
`tuple` itself `PySequence_Tuple` of an exact tuple, the same object; for a subtype
`tuple_subtype_new` (:844-876), a new instance of `cls` with the same items. Neither runs Python
code. The result is the type the object is an instance of. -/
def tupleNewCheck (cls : Cls) : Py TypeFacts :=
  match cls with
  -- :10532-10538
  | .notType tp => .error (.typeError s!"tuple.__new__(X): X is not a type object ({tp})")
  | .type T =>
    -- :10541-10549
    if !T.subTuple then
      .error (.typeError s!"tuple.__new__({T.name}): {T.name} is not a subtype of tuple")
    else
      -- :10554-10571
      match staticBase T.bases with
      | some (bn, slot) =>
        if slot ≠ .tupleNew then
          if slot = .null then .error (.typeError s!"cannot create '{T.name}' instances")
          else .error (.typeError s!"tuple.__new__({T.name}) is not safe, use {bn}.__new__()")
        else .ok T
      | none => .ok T

/-- `%.100s` of a type's `tp_name` (`unicode_fromformat_write_utf8`,
Objects/unicodeobject.c:2623-2649): the longest prefix of whole characters whose UTF-8 fits in 100
bytes; an incomplete sequence at the cut is dropped (`pconsumed`). `tp_name` has no NUL (`type_new`
refuses one). -/
def cutUtf8 : Nat → List Char → List Char
  | _, [] => []
  | n, c :: cs => if c.utf8Size ≤ n then c :: cutUtf8 (n - c.utf8Size) cs else []

def cut100 (s : String) : String := String.ofList (cutUtf8 100 s.toList)

/-- The `AttributeError` of a store into an object with no `__dict__` and no class attribute of
that name, Objects/object.c:2072-2077 (`tp_setattro == PyObject_GenericSetAttr`). -/
def noDictErr (tp name : String) : PyExc :=
  .named "AttributeError" s!"'{cut100 tp}' object has no attribute '{name}' and no __dict__ for setting new attributes"

/-- The `AttributeError` of a store into an object with no `__dict__` whose class has a non-data
attribute of that name, Objects/object.c:2085-2088. -/
def readOnlyErr (tp name : String) : PyExc :=
  .named "AttributeError" s!"'{cut100 tp}' object attribute '{name}' is read-only"

/-- What `_PyType_LookupStackRefAndVersion(tp, name)` (Objects/object.c:2044-2045) finds in the
MRO of the instance's type, as `_PyObject_GenericSetAttrWithDict` sorts it:
nothing; a data descriptor, whose type's `tp_descr_set` is called as `set(obj, value)`
(:2047-2053; for a Python class `slot_tp_descr_set`, i.e. its `__set__`, Python code that may raise
and change anything, including `obj.__dict__`); or any other attribute (a function, a plain value,
a descriptor with only `__get__`). -/
inductive SetDescr (σ : Type) where
  | absent
  | data (set : Val → Val → PyS (St σ) Unit)
  | plain

/-- How stores into instances of a type behave: its `tp_setattro`, when the class defines
`__setattr__` (`slot_tp_setattro`, called as `f(obj, name, value)`, Python code), and the MRO lookup
of each name. -/
structure SetFacts (σ : Type) where
  setattro : Option (Val → String → Val → PyS (St σ) Unit)
  lookup : String → SetDescr σ

/-- `obj.name = v` (`STORE_ATTR` -> `PyObject_SetAttr` -> `tp_setattro`) on an instance of a type
named `tp` whose instances have a `__dict__` exactly when `hasDict`. With no `__setattr__` this is
`PyObject_GenericSetAttr` = `_PyObject_GenericSetAttrWithDict(obj, name, v, NULL)`,
Objects/object.c:2017-2111: a data descriptor's `tp_descr_set` (:2047-2053); else the instance
dict (:2056-2069, :2090-2092); else the read-only error when a class attribute was found
(:2085-2088) and the no-`__dict__` error when nothing was (:2071-2077). -/
def setAttrG (tp : String) (hasDict : Bool) (F : SetFacts σ) (obj : Val) (name : String) (v : Val) :
    PyS (St σ) Unit :=
  match F.setattro with
  | some f => f obj name v
  | none =>
    match F.lookup name with
    | .data set => set obj v
    | .absent => if hasDict then setA name v else PyS.raise' (noDictErr tp name)
    | .plain => if hasDict then setA name v else PyS.raise' (readOnlyErr tp name)

/-- `CodecInfo.__new__(cls, encode, decode, streamreader, streamwriter, incrementalencoder,
incrementaldecoder, name, *, _is_text_encoding)`, codecs.py:94-107. `fid` is the identity of
the new object and `F` how stores into `cls`'s instances behave. The state's dictionary is the new
object's `__dict__` (empty for a fresh instance). -/
def codecInfoNew (cls : Cls) (F : SetFacts σ) (fid : Nat)
    (encode decode streamreader streamwriter incrementalencoder incrementaldecoder name
      isText : Val) : PyS (St σ) Val :=
  -- :97 self = tuple.__new__(cls, (encode, decode, streamreader, streamwriter))
  match tupleNewCheck cls with
  | .error e => PyS.raise' e
  | .ok T => do
    let self := Val.tuple fid [encode, decode, streamreader, streamwriter] T.isTuple
    let st := setAttrG T.name T.hasDict F self
    st "name" name                                -- :98
    st "encode" encode                            -- :99
    st "decode" decode                            -- :100
    st "incrementalencoder" incrementalencoder    -- :101
    st "incrementaldecoder" incrementaldecoder    -- :102
    st "streamwriter" streamwriter                -- :103
    st "streamreader" streamreader                -- :104
    match isText with                             -- :105 `is not None`
    | .none => pure ()
    | t => st "_is_text_encoding" t               -- :106
    pure self                                     -- :107

/-- The class attribute `CodecInfo._is_text_encoding = True`, codecs.py:92. -/
def codecInfoClsAttr : String → Option Val
  | "_is_text_encoding" => some vTrue
  | _ => none

/-- What `self.__class__` gives `__repr__`: `__module__` and `__qualname__`. -/
structure ReprCls where
  module : Val
  qualname : Val

/-- `%#x` of a non-negative int: `0x` and lower-case hex digits. -/
def hexAlt (n : Nat) : Str := lit "0x" ++ (Nat.toDigits 16 n).map Char.toNat

/-- `CodecInfo.__repr__`, codecs.py:109-112. The tuple `(module, qualname, self.name, id(self))`
is built first (only `self.name` can fail), then `%` converts the `%s` arguments in order.
`selfId` is `id(self)`. -/
def codecInfoRepr (I : Inst) (C : ReprCls) (H : Hooks (St σ)) (selfId : Nat) : PyS (St σ) Str := do
  let name ← getA I "name"
  let m ← strV H C.module
  let q ← strV H C.qualname
  let n ← strV H name
  pure (lit "<" ++ m ++ lit "." ++ q ++ lit " object for encoding " ++ n ++ lit " at " ++
    hexAlt selfId ++ lit ">")

/-- `CodecInfo.__getnewargs__`, codecs.py:114-115: `tuple(self)`, which is `PySequence_Tuple`
(Objects/abstract.c:2005-2070): an exact tuple is returned as is, anything else is iterated into
a new tuple with identity `fid`. -/
def codecInfoGetnewargs (H : Hooks σ) (fid : Nat) (fuel : Nat) (self : Val) : PyS σ Val :=
  match self with
  | .tuple _ _ true => pure self
  | _ => do
    let it ← iterV H self
    let xs ← drainI H fuel it
    pure (.tuple fid xs true)

/-! ## Incremental coders, codecs.py:183-340 -/

/-- `IncrementalEncoder.__init__`, codecs.py:189-198. -/
def incEncInit (errors : Val) : PyS (St σ) Unit := do
  setA "errors" errors
  setA "buffer" (.str [])

/-- `IncrementalEncoder.reset`, codecs.py:206-209: only a docstring. -/
def incEncReset : PyS (St σ) Unit := pure ()

/-- `BufferedIncrementalEncoder.__init__`, codecs.py:229-232. -/
def bufEncInit (errors : Val) : PyS (St σ) Unit := do
  incEncInit errors
  setA "buffer" (.str [])

/-- `BufferedIncrementalEncoder.encode` (codecs.py:239-245) and
`BufferedIncrementalDecoder.decode` (codecs.py:322-328), which have the same body. `cb` is the
bound `self._buffer_encode` / `self._buffer_decode` of the subclass, called with
`(data, self.errors, final)`. -/
def bufCode (I : Inst) (H : Hooks (St σ)) (cb : Val → Val → Val → PyS (St σ) Val)
    (input final : Val) : PyS (St σ) Val := do
  let b ← getA I "buffer"
  let data ← addV H b input
  let errs ← getA I "errors"
  let r ← cb data errs final
  let (result, consumed) ← unpack2 H r
  let rest ← sliceFrom H data consumed
  setA "buffer" rest
  pure result

/-- `BufferedIncrementalEncoder.reset`, codecs.py:247-249. -/
def bufEncReset : PyS (St σ) Unit := do
  incEncReset
  setA "buffer" (.str [])

/-- `BufferedIncrementalEncoder.getstate`, codecs.py:251-252: `self.buffer or 0`. -/
def bufEncGetstate (I : Inst) (H : Hooks (St σ)) : PyS (St σ) Val := do
  let b ← getA I "buffer"
  if ← truthV H b then pure b else pure (.int 0)

/-- `BufferedIncrementalEncoder.setstate`, codecs.py:254-255: `self.buffer = state or ""`. -/
def bufEncSetstate (H : Hooks (St σ)) (state : Val) : PyS (St σ) Unit := do
  if ← truthV H state then setA "buffer" state else setA "buffer" (.str [])

/-- `IncrementalDecoder.__init__`, codecs.py:263-271. -/
def incDecInit (errors : Val) : PyS (St σ) Unit := setA "errors" errors

/-- `IncrementalDecoder.reset`, codecs.py:279-282: only a docstring. -/
def incDecReset : PyS (St σ) Unit := pure ()

/-- `BufferedIncrementalDecoder.__init__`, codecs.py:312-315. -/
def bufDecInit (errors : Val) : PyS (St σ) Unit := do
  incDecInit errors
  setA "buffer" (.bytes [])

/-- `BufferedIncrementalDecoder.reset`, codecs.py:330-332. -/
def bufDecReset : PyS (St σ) Unit := do
  incDecReset
  setA "buffer" (.bytes [])

/-- `BufferedIncrementalDecoder.getstate`, codecs.py:334-336: `(self.buffer, 0)`, a new tuple
with identity `fid`. -/
def bufDecGetstate (I : Inst) (fid : Nat) : PyS (St σ) Val := do
  let b ← getA I "buffer"
  pure (.tuple fid [b, .int 0] true)

/-- `BufferedIncrementalDecoder.setstate`, codecs.py:338-340: `self.buffer = state[0]`. -/
def bufDecSetstate (H : Hooks (St σ)) (state : Val) : PyS (St σ) Unit := do
  let b ← item0 H state
  setA "buffer" b

/-! ## iterencode and iterdecode, codecs.py:1043-1077 -/

/-- What tells the two generators apart. -/
structure IterKind where
  /-- The getter: `getincrementalencoder` / `getincrementaldecoder` reads this attribute. -/
  attr : String
  /-- The method called on the coder. -/
  meth : String
  /-- The input of the final call: `""` / `b""`. -/
  empty : Val

def encKind : IterKind := ⟨"incrementalencoder", "encode", .str []⟩
def decKind : IterKind := ⟨"incrementaldecoder", "decode", .bytes []⟩

/-- Where the generator is suspended. -/
inductive GenState where
  /-- Called, body not started. -/
  | created
  /-- At `yield output` inside the loop (:1056 / :1074). -/
  | inLoop (coder : Val) (it : Itr)
  /-- At the last `yield output` (:1059 / :1077). -/
  | atLast
  /-- Returned or raised: every later `next` raises `StopIteration`. -/
  | finished

/-- The arguments the generator was called with. -/
structure IterArgs where
  iterator : Val
  encoding : Str
  errors : Val
  kwargs : List (String × Val)

/-- The state of an `iterencode` generator's world: the codec registry and everything else. -/
abbrev RSt (σ : Type) := Reg × σ

/-- A hook on the world, with the registry around it. -/
def onW {α : Type} (x : PyS σ α) : PyS (RSt σ) α := fun s =>
  let (w, r) := x s.2
  ((s.1, w), r)

/-- A registry operation, with the rest of the world around it. -/
def onReg {α : Type} (x : Reg → Reg × Py α) : PyS (RSt σ) α := fun s =>
  let (r, v) := x s.1
  ((r, s.2), v)

/-- The loop from `for input in iterator:` (:1053-1056 / :1071-1074) to the end of the body: runs
until the next `yield`. `fuel` bounds the number of items taken in one resumption. -/
def iterLoop (K : IterKind) (H : Hooks σ) (coder : Val) : Nat → Itr → PyS σ (GenState × Option Val)
  | 0, _ => PyS.raise' .modelFuel
  | fuel + 1, it => do
    match ← nextI H it with
    | some (input, it') =>
      let output ← H.method coder K.meth [input]
      if ← truthV H output then pure (.inLoop coder it', some output)
      else iterLoop K H coder fuel it'
    | none =>
      -- :1057-1059 / :1075-1077
      let output ← H.method coder K.meth [K.empty, vTrue]
      if ← truthV H output then pure (.atLast, some output) else pure (.finished, none)

/-- The body from its start to the first `yield`: :1052 / :1070 (the getter, then the call with
`errors` and `kwargs`), then `GET_ITER` of `iterator`, then the loop. -/
def iterStart (W : World) (K : IterKind) (H : Hooks σ) (a : IterArgs) (fuel : Nat) :
    PyS (RSt σ) (GenState × Option Val) := do
  let factory ← onReg (libGetIncremental W · a.encoding K.attr)
  let coder ← onW (H.call factory [a.errors] a.kwargs)
  let it ← onW (iterV H a.iterator)
  onW (iterLoop K H coder fuel it)

/-- `next(gen)` (`gen_send_ex`): `some v` is a yielded value, `none` is `StopIteration`. An
exception finishes the generator. -/
def iterNext (W : World) (K : IterKind) (H : Hooks σ) (a : IterArgs) (fuel : Nat) (g : GenState) :
    RSt σ → (RSt σ × GenState × Py (Option Val)) := fun s =>
  let step : PyS (RSt σ) (GenState × Option Val) :=
    match g with
    | .created => iterStart W K H a fuel
    | .inLoop coder it => onW (iterLoop K H coder fuel it)
    | .atLast | .finished => PyS.pure' (.finished, none)
  match step s with
  | (s', .ok (g', v)) => (s', g', .ok v)
  | (s', .error e) => (s', .finished, .error e)

/-- `list(gen)` for a fresh generator, as a model of repeated `next`: the yielded values, then
`none` for the normal end or the exception. `n` bounds the number of `next` calls. -/
def iterDrain (W : World) (K : IterKind) (H : Hooks σ) (a : IterArgs) (fuel : Nat) :
    Nat → GenState → RSt σ → (List Val × Option PyExc)
  | 0, _, _ => ([], some .modelFuel)
  | n + 1, g, s =>
    match iterNext W K H a fuel g s with
    | (_, _, .error e) => ([], some e)
    | (_, _, .ok none) => ([], none)
    | (s', g', .ok (some v)) =>
      let (vs, e) := iterDrain W K H a fuel n g' s'
      (v :: vs, e)

/-! ## Charmap helpers, codecs.py:1081-1110

The dicts are the reviewed tables of `CoreLibs.EnumDC.DcHashTab`: the index array and the entries
of `Objects/dictobject.c`, probed in CPython's order, each compare `stored == key` Python code over
the state (`HOps.eqB`, fallible) and each hash `HOps.hash` (fallible). Scope (DcHashTab's): the dict
is a local no other code can reach, so the re-checks after `stored == key` (the table and the entry
unchanged) always pass; frame introspection from inside `__eq__`/`__hash__`
(`sys._getframe(1).f_locals['m']`) is out of scope. -/

/-- The objects the dict model runs: `__hash__`, `==`, identity, exact `str`, `%T`. -/
abbrev DOps (σ : Type) := CoreLibs.EnumDC.HOps σ Val

/-- A dict of the model: `none` while it is a new `{}` (`Py_EMPTY_KEYS`). -/
abbrev VDict := CoreLibs.EnumDC.HDict Val

/-- Code of the dict model (`EStateM`), run as this slice's code: the state after the value or the
exception. -/
def ofE {α : Type} (x : CoreLibs.EnumDC.PyS σ α) : PyS σ α := fun s =>
  match x.run s with
  | .ok a s' => (s', .ok a)
  | .error e s' => (s', .error e)

/-- `key in d`: `CONTAINS_OP` (Python/bytecodes.c:3335-3347, `_CONTAINS_OP_DICT` :3399-3412) calls
`dict_contains` (Objects/dictobject.c:5235-5245; `PySequence_Contains`, Objects/abstract.c:2240-2250,
reaches it as `sq_contains`): `_PyObject_HashFast(key)`, `dict_unhashable_type` on failure, then
`_PyDict_Contains_KnownHash` (:5272-5292): `_Py_dict_lookup`, an index found (its value is never
NULL here: nothing is deleted). A new `{}` (`Py_EMPTY_KEYS`) has no index and compares nothing. -/
def dictContainsK (D : DOps σ) (d : VDict) (key : Val) : CoreLibs.EnumDC.PyS σ Bool := do
  let h ← CoreLibs.EnumDC.hashIn D "dict key" key
  match d with
  | none => pure false
  | some t => do
    let ix ← CoreLibs.EnumDC.dictLookup D t key h
    pure ix.isSome

/-- The loop of `{i:i for i in rng}` (codecs.py:1089): `FOR_ITER`, then `MAP_ADD` of the item as
key and value (Python/bytecodes.c:2656-2667: `_PyDict_SetItem_Take2`, DcHashTab's
`dictSetItem`). -/
def identityLoop (H : Hooks σ) (D : DOps σ) : Nat → Itr → VDict → PyS σ VDict
  | 0, _, _ => PyS.raise' .modelFuel
  | fuel + 1, it, m => do
    match ← nextI H it with
    | none => pure m
    | some (i, it') => do
      let m ← ofE (CoreLibs.EnumDC.dictSetItem D m i i)
      identityLoop H D fuel it' m

/-- `make_identity_dict`, codecs.py:1081-1089: `GET_ITER` on `rng`, then the loop from `{}`. -/
def makeIdentityDict (H : Hooks σ) (D : DOps σ) (fuel : Nat) (rng : Val) : PyS σ VDict := do
  let it ← iterV H rng
  identityLoop H D fuel it none

/-- The loop of `make_encoding_map`, codecs.py:1105-1109: `k, v` unpacked from the item; `v in m`
(`dictContainsK`: hash and lookup); then `m[v] = k` when it was absent, `m[v] = None` when present
(`STORE_SUBSCR`, `_STORE_SUBSCR_DICT` Python/bytecodes.c:1458-1471: `_PyDict_SetItem_Take2`, a
second hash and lookup). -/
def encMapLoop (H : Hooks σ) (D : DOps σ) : Nat → Itr → VDict → PyS σ VDict
  | 0, _, _ => PyS.raise' .modelFuel
  | fuel + 1, it, m => do
    match ← nextI H it with
    | none => pure m
    | some (kv, it') => do
      let (k, v) ← unpack2 H kv
      let m ← if !(← ofE (dictContainsK D m v)) then ofE (CoreLibs.EnumDC.dictSetItem D m v k)
        else ofE (CoreLibs.EnumDC.dictSetItem D m v .none)
      encMapLoop H D fuel it' m

/-- `make_encoding_map`, codecs.py:1091-1110: `m = {}`, then `decoding_map.items()`, iterated. -/
def makeEncodingMap (H : Hooks σ) (D : DOps σ) (fuel : Nat) (decodingMap : Val) : PyS σ VDict := do
  let items ← H.method decodingMap "items" []
  let it ← iterV H items
  encMapLoop H D fuel it none

end PyLean.UnicodeObj.CodecsPy
