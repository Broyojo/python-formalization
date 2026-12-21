import PyLean.LongObj.IntNew
import PyLean.LongObj.Methods

/-!
Object identity for the int methods that return "an int equal to self":
`long_long` (`__int__`, `__trunc__`, `real`, `numerator`, ...), `_PyLong_Copy`,
`int.__getnewargs__`, `int.as_integer_ratio`, `int.__sizeof__` per class, the subclass
constructor `long_subtype_new`, and `long_vectorcall`, CPython 3.15.2.

Classes are modelled by identity (AGENTS.md scope limit): `TypeRef.int` is `int` itself,
`.sub n` a strict subclass. A returned object is the receiver itself, the cached small int
of a value, or a new object of a class.
-/

namespace PyLean.LongObj

open PyLean PyLean.MathInt PyLean.Registry

/-- The class of an int object, by identity. -/
inductive TypeRef where
  | int
  | sub (name : String)
  deriving DecidableEq, Repr

/-- An int object received as `self`: its class and value. -/
structure IntRecv where
  cls : TypeRef
  val : Int

/-- An object a method returns, by identity: `self`, the cached small int of a value
(`get_small_int`), or a new object of a class holding a value. -/
inductive IntRef where
  | self
  | small (v : Int)
  | fresh (cls : TypeRef) (v : Int)
  deriving DecidableEq, Repr

/-- `_PyLong_Copy(src)`, longobject.c:222-248: a compact small value gives the cached object
(:227-231; `isSmallInt` is `IS_SMALL_INT`, -5 <= v < 1025,
Include/internal/pycore_runtime_structs.h:97-98); otherwise a new exact `int` with the sign and the `size` digits copied
(:232-247). `long_alloc` failing is a MemoryError, outside the model. -/
def pyLongCopy (src : Long) : IntRef :=
  if src.isCompact then
    if isSmallInt src.medium then .small src.medium
    else .fresh .int (Long.toInt ⟨src.neg, src.ds.take src.ds.length⟩)
  else .fresh .int (Long.toInt ⟨src.neg, src.ds.take src.ds.length⟩)

/-- `long_long(v)`, longobject.c:5735-5743: `PyLong_CheckExact(v)` returns `v` itself,
anything else `_PyLong_Copy(v)`. -/
def longLongR (r : IntRecv) : IntRef :=
  if r.cls = .int then .self else pyLongCopy (.ofInt r.val)

/-- `long_long_meth`, longobject.c:6507-6510 (`__trunc__`, `__floor__`, `__ceil__`, ...). -/
def longLongMethR (r : IntRecv) : IntRef := longLongR r
/-- `long_long_getter`, longobject.c:6513-6516 (`real`, `numerator`). -/
def longLongGetterR (r : IntRecv) : IntRef := longLongR r

/-- `int___getnewargs___impl`, longobject.c:6066-6070: `(_PyLong_Copy(self),)`, a copy even
when `self` is an exact int. -/
def getNewArgsR (r : IntRecv) : List IntRef := [pyLongCopy (.ofInt r.val)]

/-- `int_as_integer_ratio_impl`, longobject.c:6361-6369: `(long_long(self), 1)` with the
cached 1 of `_PyLong_GetOne()`. -/
def asIntegerRatioR (r : IntRecv) : IntRef × IntRef := (longLongR r, .small 1)

/-- The layout of each class: `layout t = (t->tp_basicsize, t->tp_itemsize)`. A class's
layout is any pair: a C subclass of int may declare a larger basic size or another item
size (`PyType_FromSpecWithBases` accepts both). -/
abbrev TypeLayout := TypeRef → Nat × Nat

/-- `int___sizeof___impl`, longobject.c:6274-6281: `ndigits = Py_MAX(_PyLong_DigitCount(self), 1)`
(:6279), then `Py_TYPE(self)->tp_basicsize + Py_TYPE(self)->tp_itemsize * ndigits` (:6280),
both sizes read from the receiver's own class `r.cls`. -/
def sizeofR (layout : TypeLayout) (r : IntRecv) : Nat :=
  let ndigits := max (Long.ofInt r.val).ds.length 1
  (layout r.cls).1 + (layout r.cls).2 * ndigits

/-- `long_subtype_new(type, x, obase)`, longobject.c:6026-6059, for a strict subclass
`type`: `long_new_impl(&PyLong_Type, x, obase)` (:6033-6035, its failure returned), then a
new instance of `type` with `ndigits = size ? size : 1` digits allocated (:6040-6041), the
sign of `tmp` (:6047-6052) and `size` digits (:6054-6056). -/
def longSubtypeNewR {α : Type} (ops : IntOps α) (cls : TypeRef) (x : Option (IntArg α))
    (obase : Option α) : Py IntRef :=
  match longNew ops x obase with
  | .error e => .error e
  | .ok v =>
    let tmp := Long.ofInt v
    let size := tmp.ds.length
    let ndigits := if size = 0 then 1 else size
    let copied : Long := ⟨tmp.neg, ((tmp.ds ++ [0]).take ndigits).take size⟩
    .ok (.fresh cls copied.toInt)

/-- `long_vectorcall(type, args, nargsf, kwnames)`, longobject.c:6533-6553, by value:
keywords go to `_PyObject_MakeTpCall` (:6537-6540), given here as `tpCall`; no argument is
`_PyLong_GetZero()`; one is `PyNumber_Long(args[0])`; two are `long_new_impl`; more raise
TypeError (:6549-6551). -/
def longVectorcallR {α : Type} (ops : IntOps α) (tpCall : Py Int) (kwnames : Bool)
    (args : List (IntArg α)) (base : IntArg α → α) : Py Int :=
  if kwnames then tpCall
  else
    match args with
    | [] => .ok 0
    | [x] => ops.numberLong x
    | [x, b] => longNew ops (some x) (some (base b))
    | _ => .error (.typeError s!"int expected at most 2 arguments, got {args.length}")

/-- The value an `IntRef` holds, given the receiver. -/
def IntRef.value (r : IntRecv) : IntRef → Int
  | .self => r.val
  | .small v => v
  | .fresh _ v => v

/-- The class of an `IntRef`, given the receiver. -/
def IntRef.cls (r : IntRecv) : IntRef → TypeRef
  | .self => r.cls
  | .small _ => .int
  | .fresh c _ => c

theorem pyLongCopy_ofInt (v : Int) :
    pyLongCopy (.ofInt v) = if isSmallInt v then .small v else .fresh .int v := by
  unfold pyLongCopy
  simp only [List.take_length]
  have ht : Long.toInt ⟨(Long.ofInt v).neg, (Long.ofInt v).ds⟩ = v := Long.toInt_ofInt v
  by_cases hc : (Long.ofInt v).isCompact = true
  · have ha := (compact_iff v).1 hc
    rw [if_pos hc, Long.medium_ofInt ha, ht]
  · have hs : isSmallInt v = false := by
      unfold isSmallInt nSmallNeg nSmallPos
      by_cases h : -5 ≤ v ∧ v < 1025
      · exact absurd ((compact_iff v).2 (by omega)) hc
      · by_cases h1 : -5 ≤ v
        · simp [h1]; omega
        · simp [h1]
    rw [if_neg hc, hs, ht]
    rfl

/-- `long_long` and the methods built on it, `__getnewargs__`, `as_integer_ratio` and
`__sizeof__`, for every receiver: `long_long` returns the receiver itself exactly when its
class is `int`; otherwise an exact int of the same value, which is the cached object exactly
for -5 <= v < 1025 and a new object otherwise. `__getnewargs__` always copies, so for an
exact int outside the cache it is not `self`. `as_integer_ratio` is `(long_long(self), 1)`
with the cached 1. `__sizeof__` is the `tp_basicsize` of the receiver's own class plus its
`tp_itemsize` per 30-bit digit, at least one digit, for every layout of every class. -/
def IntIdentityExact : Prop :=
  ∀ r : IntRecv,
    (longLongR r).value r = r.val ∧ (longLongR r).cls r = .int ∧
    (longLongR r = .self ↔ r.cls = .int) ∧
    (r.cls ≠ .int → longLongR r =
      if -5 ≤ r.val ∧ r.val < 1025 then .small r.val else .fresh .int r.val) ∧
    longLongMethR r = longLongR r ∧ longLongGetterR r = longLongR r ∧
    getNewArgsR r = [if -5 ≤ r.val ∧ r.val < 1025 then .small r.val else .fresh .int r.val] ∧
    asIntegerRatioR r = (longLongR r, .small 1) ∧
    (∀ layout : TypeLayout,
      sizeofR layout r = (layout r.cls).1 + (layout r.cls).2 * max (digitCount r.val.natAbs) 1)

theorem intIdentityExact_proven : IntIdentityExact := by
  intro ⟨cls, v⟩
  have hc : pyLongCopy (.ofInt v) =
      if -5 ≤ v ∧ v < 1025 then .small v else .fresh .int v := by
    rw [pyLongCopy_ofInt]
    unfold isSmallInt nSmallNeg nSmallPos
    by_cases h : -5 ≤ v ∧ v < 1025
    · simp [h, show (-5 : Int) ≤ v by omega, show v < 1025 by omega]
    · by_cases h1 : -5 ≤ v
      · simp [h, h1, show ¬ v < 1025 by omega]
      · simp [h, h1]
  refine ⟨?_, ?_, ?_, fun hn => ?_, rfl, rfl, ?_, rfl, fun layout => ?_⟩
  · unfold longLongR
    by_cases h : cls = .int
    · simp [h, IntRef.value]
    · simp only [h, ↓reduceIte, hc]
      split <;> rfl
  · unfold longLongR
    by_cases h : cls = .int
    · simp [h, IntRef.cls]
    · simp only [h, ↓reduceIte, hc]
      split <;> rfl
  · unfold longLongR
    by_cases h : cls = .int
    · simp [h]
    · simp only [h, ↓reduceIte, hc, iff_false]
      split <;> simp
  · unfold longLongR
    simp only at hn
    simp only [hn, ↓reduceIte, hc]
  · simp only [getNewArgsR, hc]
  · simp only [sizeofR, Long.ofInt, length_digitsOf]

/-- `long_subtype_new` for every subclass, conversion behaviour and argument: the failure
of `long_new_impl` is returned unchanged, and otherwise the result is a new instance of
the subclass (never `int`'s cached small int) holding the value `int(x, base)` gives. -/
def SubtypeNewExact : Prop :=
  ∀ (α : Type) (ops : IntOps α) (name : String) (x : Option (IntArg α)) (b : Option α),
    longSubtypeNewR ops (.sub name) x b =
      match longNew ops x b with
      | .error e => .error e
      | .ok v => .ok (.fresh (.sub name) v)

theorem subtypeNewExact_proven : SubtypeNewExact := by
  intro α ops name x b
  unfold longSubtypeNewR
  cases h : longNew ops x b with
  | error e => rfl
  | ok v =>
    simp only
    have hl : (((Long.ofInt v).ds ++ [0]).take
        (if (Long.ofInt v).ds.length = 0 then 1 else (Long.ofInt v).ds.length)).take
        (Long.ofInt v).ds.length = (Long.ofInt v).ds := by
      rw [List.take_take]
      have : min (Long.ofInt v).ds.length
          (if (Long.ofInt v).ds.length = 0 then 1 else (Long.ofInt v).ds.length) =
          (Long.ofInt v).ds.length := by split <;> omega
      rw [this, List.take_append_of_le_length (Nat.le_refl _), List.take_length]
    rw [hl]
    have : Long.toInt ⟨(Long.ofInt v).neg, (Long.ofInt v).ds⟩ = v := Long.toInt_ofInt v
    rw [this]

/-- `long_vectorcall` for every conversion behaviour, `tp_call` result and argument list:
keywords take the `tp_call` route whatever the positional arguments; otherwise zero, one
and two arguments give what `long_new_impl` (the `tp_new` route, `int.__new__(int, ...)`)
gives, its failures included, and three or more raise TypeError
'int expected at most 2 arguments, got N', whose wording differs from the `tp_new` route's
'int() takes at most 2 arguments (N given)'. -/
def VectorcallExact : Prop :=
  ∀ (α : Type) (ops : IntOps α) (tpCall : Py Int) (args : List (IntArg α))
    (base : IntArg α → α),
    longVectorcallR ops tpCall true args base = tpCall ∧
    longVectorcallR ops tpCall false [] base = longNew ops none none ∧
    (∀ x, longVectorcallR ops tpCall false [x] base = longNew ops (some x) none) ∧
    (∀ x b, longVectorcallR ops tpCall false [x, b] base = longNew ops (some x) (some (base b))) ∧
    (3 ≤ args.length → longVectorcallR ops tpCall false args base =
      .error (.typeError s!"int expected at most 2 arguments, got {args.length}"))

theorem vectorcallExact_proven : VectorcallExact := by
  intro α ops tpCall args base
  refine ⟨rfl, rfl, fun _ => rfl, fun _ _ => rfl, fun h => ?_⟩
  match args, h with
  | _ :: _ :: _ :: _, _ => rfl

end PyLean.LongObj
