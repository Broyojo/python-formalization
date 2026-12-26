import PyLean.RangeSlice.SliceIdxTwin
import PyLean.RangeSlice.CApi
import PyLean.RangeSlice.SliceObj
import PyLean.BytesObj.Seq.TupleModel
import PyLean.CoreLibs.Functools.Eff

/-!
`PySlice_GetIndices`, `_PySlice_GetLongIndices`, `slice_indices`, `slice_richcompare` and `slice_hash`,
Objects/sliceobject.c, CPython 3.15.2, on slices whose parts are arbitrary objects.

Objects are identities (`Ref`), so `is` is `=`. `EM σ` (CoreLibs/Functools/Eff.lean) is code that takes the state and
gives a value or an exception, and the state it leaves in both cases. Every `__index__`, `__eq__`, `__lt__`, `__bool__`
and `__hash__` is any such function, so it can raise, and it can change anything but the three parts of a slice, which
have no setter (sliceobject.c:368-373 are `Py_READONLY`).

Out of scope: `MemoryError`, the `RecursionError` of a comparison nested too deeply, and class names of more than 200
characters, which `%.200s` cuts.
-/

namespace PyLean.RangeSlice.SliceEff

open PyLean PyLean.BytesObj.Seq
open PyLean.CoreLibs.Functools.Eff (Ref EM raise Then Stops then_run)

inductive Op where
  | lt | le | eq | ne | gt | ge
  deriving DecidableEq, Repr

/-- `op` holds between equal things. -/
def Op.refl : Op → Bool
  | .eq | .le | .ge => true
  | .ne | .lt | .gt => false

/-- What a call of `nb_index` returns. -/
inductive IdxRet where
  /-- an object whose type is exactly `int` -/
  | exact (v : Int)
  /-- an instance of a proper subclass of `int`, whose name is `tp` -/
  | sub (v : Int) (tp : String)
  /-- an object of the class `tp`, not an `int` -/
  | other (tp : String)
  deriving DecidableEq, Repr

/-- What the operations on objects do. -/
structure World (σ : Type) where
  none : Ref
  tru : Ref
  fls : Ref
  notImplemented : Ref
  /-- The parts of an object that is a `slice`: `PySlice_Check`, and the type has no subclass. -/
  slice? : Ref → Option (SliceOf Ref)
  /-- The value of an object that is an `int`, of a subclass or not: `PyLong_Check`. -/
  int? : Ref → Option Int
  /-- `_PyIndex_Check(o)`: the class has `__index__`. -/
  hasIndex : Ref → σ → Bool
  /-- `Py_TYPE(o)->tp_name`. -/
  typeName : Ref → σ → String
  /-- `o.__index__()`. -/
  index : Ref → EM σ IdxRet
  /-- `PyErr_WarnFormat(PyExc_DeprecationWarning, 1, text)`: the filters may make it an exception. -/
  warn : String → EM σ Unit
  /-- `PyObject_RichCompare(x, y, op)`, which gives any object. -/
  rich : Op → Ref → Ref → EM σ Ref
  /-- `PyObject_IsTrue(o)`. -/
  truth : Ref → EM σ Bool
  /-- `PyObject_Hash(o)`. -/
  hash : Ref → EM σ Int
  int_none : int? none = Option.none
  int_index : ∀ o v s, int? o = some v → hasIndex o s = true
  truth_tru : ∀ s, truth tru s = (.ok true, s)
  truth_fls : ∀ s, truth fls s = (.ok false, s)
  /-- A `Py_hash_t`; -1 is the error return, which `slot_tp_hash` and every C `tp_hash` avoid. -/
  hash_range : ∀ o s v s', hash o s = (.ok v, s') → -(2 ^ 63) ≤ v ∧ v < 2 ^ 63 ∧ v ≠ -1

section
variable {σ : Type}

def World.bool (W : World σ) (b : Bool) : Ref := if b then W.tru else W.fls

/-! ### Conversion of a part -/

def notInteger (tp : String) : PyExc := .typeError ("'" ++ tp ++ "' object cannot be interpreted as an integer")

def badIndex (tp rtp : String) : PyExc := .typeError (tp ++ ".__index__() must return an int, not " ++ rtp)

def subIndexText (tp rtp : String) : String :=
  tp ++ ".__index__() must return an int, not " ++ rtp ++
    ".  The ability to return an instance of a strict subclass of int is deprecated, " ++
    "and may be removed in a future version of Python."

/-- `PyNumber_Index(o)`, Objects/abstract.c:1456-1463 over `_PyNumber_Index`, :1409-1449. The names in the texts are read
after `__index__` has run. -/
def numberIndexE (W : World σ) (o : Ref) : EM σ Int := fun s =>
  match W.int? o with
  | some v => (.ok v, s)
  | none =>
    if !W.hasIndex o s then (.error (notInteger (W.typeName o s)), s)
    else
      match W.index o s with
      | (.error e, s) => (.error e, s)
      | (.ok (.exact v), s) => (.ok v, s)
      | (.ok (.other rtp), s) => (.error (badIndex (W.typeName o s) rtp), s)
      | (.ok (.sub v rtp), s) =>
        match W.warn (subIndexText (W.typeName o s) rtp) s with
        | (.error e, s) => (.error e, s)
        | (.ok _, s) => (.ok v, s)

/-- `evaluate_slice_index(v)`, sliceobject.c:379-390. -/
def evaluateE (W : World σ) (o : Ref) : EM σ Int := fun s =>
  if W.hasIndex o s then numberIndexE W o s else (.error sliceIdxErrLong, s)

/-! ### `_PySlice_GetLongIndices` and `slice_indices` -/

/-- The block that converts and clips a start or a stop that is not `None`, sliceobject.c:447-472 and :480-505. -/
def clipE (W : World σ) (o : Ref) (length lower upper : Int) : EM σ Int := do
  let x ← evaluateE W o
  if x < 0 then
    let x := x + length
    if x < lower then return lower else return x
  else if x > upper then return upper
  else return x

/-- "Compute start" and "Compute stop", sliceobject.c:442-473 and :475-506: `dflt` for `None`. -/
def boundE (W : World σ) (o : Ref) (dflt length lower upper : Int) : EM σ Int :=
  if o = W.none then pure dflt else clipE W o length lower upper

/-- `_PySlice_GetLongIndices(self, length, &start, &stop, &step)`, sliceobject.c:396-523. -/
def getLongE (W : World σ) (r : SliceOf Ref) (length : Int) : EM σ (Int × Int × Int) := do
  let (step, neg) ←
    if r.step = W.none then pure ((1 : Int), false)
    else do
      let step ← evaluateE W r.step
      if step = 0 then raise stepZeroErr
      else pure (step, decide (step < 0))
  let lower : Int := if neg then -1 else 0
  let upper : Int := if neg then length + lower else length
  let start ← boundE W r.start (if neg then upper else lower) length lower upper
  let stop ← boundE W r.stop (if neg then lower else upper) length lower upper
  return (start, stop, step)

def negLenErr : PyExc := .valueError "length should not be negative"

/-- `slice_indices(op, len)`, sliceobject.c:527-553. -/
def indicesE (W : World σ) (r : SliceOf Ref) (len : Ref) : EM σ (Int × Int × Int) := do
  let length ← numberIndexE W len
  if length < 0 then raise negLenErr
  else getLongE W r length

/-! ### `PySlice_GetIndices` -/

/-- What a call of `PySlice_GetIndices` leaves: the return value, the pending exception, and the output parameters, `none`
where the function has not written. -/
structure COut where
  ret : Int
  exc : Option PyExc
  start : Option Int
  stop : Option Int
  step : Option Int
  deriving DecidableEq, Repr

/-- `PySlice_GetIndices(r, length, &start, &stop, &step)`, sliceobject.c:186-216. No code of the user runs: `PyLong_Check`
looks at the type, `PyLong_AsSsize_t` at the digits. A second `OverflowError` replaces the first. -/
def getIndicesC (W : World σ) (r : SliceOf Ref) (length : Int) : COut :=
  let stepOf : Option (Int × Option PyExc) :=
    if r.step = W.none then some (1, none) else (W.int? r.step).map asSsizeC
  match stepOf with
  | none => ⟨-1, none, none, none, none⟩
  | some (step, e) =>
    let startOf : Option (Int × Option PyExc) :=
      if r.start = W.none then some (if step < 0 then length - 1 else 0, none)
      else (W.int? r.start).map fun v =>
        ((if (asSsizeC v).1 < 0 then wrap ((asSsizeC v).1 + length) else (asSsizeC v).1), (asSsizeC v).2)
    match startOf with
    | none => ⟨-1, e, none, none, some step⟩
    | some (start, e1) =>
      let e := e1 <|> e
      let stopOf : Option (Int × Option PyExc) :=
        if r.stop = W.none then some (if step < 0 then -1 else length, none)
        else (W.int? r.stop).map fun v =>
          ((if (asSsizeC v).1 < 0 then wrap ((asSsizeC v).1 + length) else (asSsizeC v).1), (asSsizeC v).2)
      match stopOf with
      | none => ⟨-1, e, some start, none, some step⟩
      | some (stop, e2) =>
        let e := e2 <|> e
        let out (ret : Int) : COut := ⟨ret, e, some start, some stop, some step⟩
        if stop > length then out (-1)
        else if start ≥ length then out (-1)
        else if step = 0 then out (-1)
        else out 0

/-! ### `slice_richcompare` -/

/-- `PyObject_RichCompareBool(x, y, Py_EQ)`, Objects/object.c:1121-1148. -/
def eqBoolE (W : World σ) (x y : Ref) : EM σ Bool := do
  if x = y then return true
  let res ← W.rich .eq x y
  if res = W.tru then return true
  if res = W.fls then return false
  W.truth res

/-- The end of `tuple_richcompare` when an item differs, Objects/tupleobject.c:778-787. -/
def differE (W : World σ) (op : Op) (x y : Ref) : EM σ Ref :=
  match op with
  | .eq => pure W.fls
  | .ne => pure W.tru
  | op => W.rich op x y

/-- `tuple_richcompare` on two tuples of the same length, Objects/tupleobject.c:737-788, from an index on. -/
def tupleCmpE (W : World σ) (op : Op) : List (Ref × Ref) → EM σ Ref
  | [] => return W.bool op.refl
  | (x, y) :: l => do
    if ← eqBoolE W x y then tupleCmpE W op l
    else differE W op x y

/-- `slice_richcompare(v, w, op)`, sliceobject.c:580-625. -/
def richcompareE (W : World σ) (v w : Ref) (op : Op) : EM σ Ref := do
  match W.slice? v, W.slice? w with
  | some a, some b =>
    if v = w then
      match op with
      | .eq | .le | .ge => return W.tru
      | _ => return W.fls
    else tupleCmpE W op [(a.start, b.start), (a.stop, b.stop), (a.step, b.step)]
  | _, _ => return W.notImplemented

/-! ### `slice_hash` -/

/-- `_PyHASH_SLICE_PART(com)`, sliceobject.c:655-663. -/
def hashPartE (W : World σ) (o : Ref) (acc : Nat) : EM σ Nat := do
  let h ← W.hash o
  if toUhash h = U64 - 1 then raise hashNoExc
  else return hashRound acc (toUhash h)

/-- `slice_hash(op)`, sliceobject.c:650-672. -/
def hashE (W : World σ) (r : SliceOf Ref) : EM σ Int := do
  let acc ← hashPartE W r.start XXP5
  let acc ← hashPartE W r.stop acc
  let acc ← hashPartE W r.step acc
  if acc = U64 - 1 then return 1546275796
  return toHash acc

end

end PyLean.RangeSlice.SliceEff
