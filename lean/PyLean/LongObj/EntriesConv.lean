import PyLean.Registry
import PyLean.LongObj.BoolObj

/-! Statements and registry entries for conversions, `hash`, `bit_length`, `bit_count`
and `bool`. -/

namespace PyLean.LongObj

open PyLean PyLean.Registry PyLean.MathInt

/-- Every `PyLong_From*` of a 32 or 64 bit C integer builds the canonical object. -/
def FromCCanonical : Prop :=
  (∀ x : Int, x.natAbs ≤ 2 ^ 64 → fromCInt x = .ofInt x) ∧
  (∀ x : Nat, x ≤ 2 ^ 64 → fromCUInt x = .ofInt x)

theorem fromCCanonical_proven : FromCCanonical :=
  ⟨fun _ h => fromCInt_spec h, fun _ h => fromCUInt_spec h⟩

/-- `PyLong_AsLongAndOverflow`: the value in range, else `-1` and the sign. -/
def AsLongAndOverflowExact : Prop :=
  ∀ a : Int, asLongAndOverflow (.ofInt a) =
    if -(2 ^ 63 : Int) ≤ a ∧ a < 2 ^ 63 then (a, 0) else (-1, if a < 0 then -1 else 1)

theorem asLongAndOverflowExact_proven : AsLongAndOverflowExact := asLongAndOverflow_spec

/-- `PyLong_AsLong`, `PyLong_AsInt` and `PyLong_AsSsize_t` are exact on their type and
raise `OverflowError` outside it, for all ints. -/
def AsSignedExact : Prop :=
  ∀ a : Int,
    asLong (.ofInt a) = (if -(2 ^ 63 : Int) ≤ a ∧ a < 2 ^ 63 then .ok a
      else .error (.overflowError "Python int too large to convert to C long")) ∧
    asCInt (.ofInt a) = (if -(2 ^ 31 : Int) ≤ a ∧ a < 2 ^ 31 then .ok a
      else .error (.overflowError "Python int too large to convert to C int")) ∧
    asSsize (.ofInt a) = (if -(2 ^ 63 : Int) ≤ a ∧ a < 2 ^ 63 then .ok a
      else .error (.overflowError "Python int too large to convert to C ssize_t"))

theorem asSignedExact_proven : AsSignedExact := fun a =>
  ⟨asLong_spec a, asCInt_spec a, asSsize_spec a⟩

/-- `PyLong_AsUnsignedLong` and `PyLong_AsSize_t` reject negative values, are exact below
`2**64`, and raise `OverflowError` above it. -/
def AsUnsignedExact : Prop :=
  ∀ a : Int,
    asUnsignedLong (.ofInt a) =
      (if a < 0 then .error (.overflowError "can't convert negative value to unsigned int")
      else if a < 2 ^ 64 then .ok a.toNat
      else .error (.overflowError "Python int too large to convert to C unsigned long")) ∧
    asSizeT (.ofInt a) =
      (if a < 0 then .error (.overflowError "can't convert negative value to size_t")
      else if a < 2 ^ 64 then .ok a.toNat
      else .error (.overflowError "Python int too large to convert to C size_t"))

theorem asUnsignedExact_proven : AsUnsignedExact := fun a => ⟨asUnsignedLong_spec a, asSizeT_spec a⟩

/-- The `*Mask` conversions are reduction modulo `2**64`, for all ints. -/
def AsMaskExact : Prop := ∀ a : Int, asUnsignedMask (.ofInt a) = (a % 2 ^ 64).toNat

theorem asMaskExact_proven : AsMaskExact := asUnsignedMask_spec

/-- `long_sign` is the sign of the value. -/
def LongSignExact : Prop :=
  ∀ a : Int, longSign (.ofInt a) = if a < 0 then -1 else if a = 0 then 0 else 1

theorem longSignExact_proven : LongSignExact := longSign_spec

/-- `_PyLong_NumBits` and `int.bit_length` are the bit length of the magnitude. -/
def NumBitsExact : Prop := ∀ a : Int, numBits (.ofInt a) = bitLength a.natAbs

theorem numBitsExact_proven : NumBitsExact := numBits_spec

/-- `long_hash` follows the documented numeric hash for all ints, on both paths. -/
def LongHashExact : Prop := ∀ a : Int, longHash (.ofInt a) = pyHash a

theorem longHashExact_proven : LongHashExact := longHash_spec

/-- `int.bit_count` is the number of ones in the magnitude. -/
def BitCountExact : Prop :=
  ∀ a : Int, bitCount (.ofInt a) = popK (bitLength a.natAbs) a.natAbs

theorem bitCountExact_proven : BitCountExact := bitCount_spec

/-- `bool(...)` through `tp_new` and vectorcall agree for every argument list and every
truth oracle in which `False` is false. -/
def BoolTwinsAgree : Prop :=
  ∀ (α : Type) (isTrue : α → Py Bool) (false_ : α), isTrue false_ = .ok false →
    ∀ (args : List α) (kw : Bool), boolNew isTrue false_ args kw = boolVectorcall isTrue args kw

theorem boolTwinsAgree_proven : BoolTwinsAgree := fun _ t f h a k => boolNew_eq_vectorcall t f h a k

/-- `repr`, and `~` with its deprecation. -/
def BoolInvertExact : Prop :=
  boolRepr true = "True" ∧ boolRepr false = "False" ∧
  ∀ v : Bool, boolInvert false v = .ok (-(BoolOperand.b v).toInt - 1) ∧
    boolInvert true v = .error (.named "DeprecationWarning" boolInvertMsg)

theorem boolInvertExact_proven : BoolInvertExact :=
  ⟨rfl, rfl, boolInvert_spec⟩

/-- What `repr` of a constructor result shows: the text of the `bool`, or the exception. -/
def reprOf (r : Py Bool) : Py String :=
  match r with
  | .ok b => .ok (boolRepr b)
  | .error e => .error e

/-- `bool_repr`, boolobject.c:14-17: the text is `"True"` exactly for `True` and `"False"` exactly
for `False` (the spelling of the two constants), and `repr(bool(x))` through vectorcall is
`"True"` exactly when `x` is true, `"False"` exactly when it is false, and the exception of
`x.__bool__` otherwise, for every argument type and truth oracle. Swapped branches, the int
repr `"1"`/`"0"`, lower-case text and a constant text each fail. -/
def BoolReprExact : Prop :=
  (∀ v : Bool, (boolRepr v = "True" ↔ v = true) ∧ (boolRepr v = "False" ↔ v = false)) ∧
  ∀ (α : Type) (isTrue : α → Py Bool) (x : α),
    (reprOf (boolVectorcall isTrue [x] false) = .ok "True" ↔ isTrue x = .ok true) ∧
    (reprOf (boolVectorcall isTrue [x] false) = .ok "False" ↔ isTrue x = .ok false) ∧
    (∀ e, reprOf (boolVectorcall isTrue [x] false) = .error e ↔ isTrue x = .error e)

theorem boolReprExact_proven : BoolReprExact := by
  refine ⟨fun v => by cases v <;> decide, fun α isTrue x => ?_⟩
  cases h : isTrue x with
  | error e =>
    simp [reprOf, boolVectorcall, h]
  | ok t =>
    cases t <;> simp [reprOf, boolVectorcall, h, boolFromLong, boolRepr]

/-- `PyBool_FromLong(ok)`, boolobject.c:21-24, for every C `long` (64-bit, LP64): `True` exactly
when `ok` is not 0, so a negative value, an even value and a value with no low 32 bits are all
`True`; and the constructors, which pass it 0 or 1, return the truth value itself: `bool(x)` is
`x.__bool__()`'s answer or exception, `bool()` is `False`. `ok > 0`, `ok & 1`, `(int)ok != 0` and
`ok == 1` each fail. -/
def BoolFromLongExact : Prop :=
  (∀ ok : Int, -2 ^ 63 ≤ ok → ok < 2 ^ 63 → (boolFromLong ok = true ↔ ok ≠ 0)) ∧
  ∀ (α : Type) (isTrue : α → Py Bool),
    (∀ x : α, boolVectorcall isTrue [x] false = isTrue x) ∧ boolVectorcall isTrue [] false = .ok false

theorem boolFromLongExact_proven : BoolFromLongExact := by
  refine ⟨fun ok _ _ => by simp [boolFromLong], fun α isTrue => ⟨fun x => ?_, rfl⟩⟩
  cases h : isTrue x with
  | error e => simp [boolVectorcall, h]
  | ok t => cases t <;> simp [boolVectorcall, h, boolFromLong]

/-- `&`, `|`, `^` on bools and ints: the bits of the operation on the values, a `bool`
exactly when both operands are, and `NotImplemented` beside any other object. -/
def BoolOpsExact : Prop :=
  ∀ (op : BitOp) (a b : BoolOperand),
    (boolOp op .other b = .ok none ∧ boolOp op a .other = .ok none) ∧
    (a ≠ .other → b ≠ .other → digitCount a.toInt.natAbs + 1 ≤ maxLongDigits →
      digitCount b.toInt.natAbs + 1 ≤ maxLongDigits →
      ∃ r, boolOp op a b = .ok (some r) ∧
        (∀ i, bitZ r.toInt i = op.bool (bitZ a.toInt i) (bitZ b.toInt i)) ∧
        ((∃ x, r = .b x) ↔ (∃ x y, a = .b x ∧ b = .b y)))

theorem boolOpsExact_proven : BoolOpsExact := fun op a b =>
  ⟨by cases a <;> cases b <;> exact ⟨rfl, rfl⟩, boolOp_spec op a b⟩

def entriesConv : List Entry := [
  { id := "longobj-from-c", pyFile := "Objects/longobject.c"
    pyFns := ["PyLong_FromLong", "PyLong_FromUnsignedLong", "PyLong_FromUnsignedLongLong", "PyLong_FromSize_t",
      "PyLong_FromLongLong", "PyLong_FromSsize_t", "PyLong_FromVoidPtr", "PyLong_FromInt32", "PyLong_FromUInt32",
      "PyLong_FromInt64", "PyLong_FromUInt64"]
    statement := "Every PyLong_From* of a 32 or 64 bit C integer builds the canonical object of its value."
    source := "C API docs: Integer Objects", status := .proven
    prop := ``FromCCanonical, thm := some ``fromCCanonical_proven },
  { id := "longobj-as-mask", pyFile := "Objects/longobject.c"
    pyFns := ["_PyLong_AsUnsignedLongMask", "_PyLong_AsUnsignedLongLongMask"]
    statement := "The mask conversions return the value modulo 2**64 for every int."
    source := "C API docs: PyLong_AsUnsignedLongMask", status := .proven
    prop := ``AsMaskExact, thm := some ``asMaskExact_proven },
  { id := "longobj-sign", pyFile := "Objects/longobject.c"
    pyFns := ["long_sign", "_PyLong_Sign"]
    statement := "long_sign is -1, 0 or 1 by the sign of the value."
    source := "C API docs: PyLong_GetSign", status := .proven
    prop := ``LongSignExact, thm := some ``longSignExact_proven },
  { id := "longobj-num-bits", pyFile := "Objects/longobject.c"
    pyFns := ["_PyLong_NumBits", "int_bit_length_impl"]
    statement := "_PyLong_NumBits and int.bit_length are the bit length of the magnitude, for all ints."
    source := "int.bit_length docs", status := .proven
    prop := ``NumBitsExact, thm := some ``numBitsExact_proven },
  { id := "longobj-hash", pyFile := "Objects/longobject.c", pyFns := ["long_hash"]
    statement := "hash(a) is sign(a) * (abs(a) % (2**61 - 1)), with -1 replaced by -2, for all ints, on the compact and digit paths."
    source := "stdtypes: Hashing of numeric types", status := .proven
    prop := ``LongHashExact, thm := some ``longHashExact_proven
    notes := "Proves the rotation argument of the comment at longobject.c:3708-3732, including the two digits 3.15 unrolled." },
  { id := "longobj-bit-count", pyFile := "Objects/longobject.c"
    pyFns := ["int_bit_count_impl", "popcount_digit"]
    statement := "int.bit_count is the number of ones in the binary representation of the absolute value."
    source := "int.bit_count docs", status := .proven
    prop := ``BitCountExact, thm := some ``bitCountExact_proven },
  { id := "bool-twins", pyFile := "Objects/boolobject.c"
    pyFns := ["bool_new", "bool_vectorcall"]
    statement := "bool(...) through tp_new and through vectorcall agree for every argument list and truth oracle."
    source := "implementation twins", status := .proven
    prop := ``BoolTwinsAgree, thm := some ``boolTwinsAgree_proven },
  { id := "bool-repr-invert", pyFile := "Objects/boolobject.c", pyFns := ["bool_invert"]
    statement := "repr gives True or False; ~v is -int(v)-1, or the DeprecationWarning when warnings are errors."
    source := "boolobject.c:14-17, :71-84", status := .proven
    prop := ``BoolInvertExact, thm := some ``boolInvertExact_proven },
  { id := "bool-repr", pyFile := "Objects/boolobject.c", pyFns := ["bool_repr"]
    statement := "repr of a bool is \"True\" exactly for True and \"False\" exactly for False; repr(bool(x)) is \"True\" exactly when x is true, \"False\" exactly when false, else the exception of x.__bool__, for every argument type and truth oracle."
    source := "boolobject.c:14-17; stdtypes: Boolean type (the two constants True and False)", status := .proven
    prop := ``BoolReprExact, thm := some ``boolReprExact_proven
    notes := "Run on 3.15.2: repr(True), repr(False), repr(bool([])), repr(bool([0])); a raising __bool__ propagates. Wrong bodies rejected: swapped branches, the int repr 1/0, lower-case true/false, always \"True\". Difftest longobj bool_repr, and bool_fromlong (repr of the result)." },
  { id := "bool-from-long", pyFile := "Objects/boolobject.c", pyFns := ["PyBool_FromLong"]
    statement := "PyBool_FromLong(ok) is True exactly when ok is not 0, for every 64-bit C long; through bool_vectorcall, bool(x) is the truth value of x or its exception, and bool() is False."
    source := "boolobject.c:21-24; C API docs: PyBool_FromLong returns Py_True or Py_False depending on the truth value of v", status := .proven
    prop := ``BoolFromLongExact, thm := some ``boolFromLongExact_proven
    notes := "Run on 3.15.2 through ctypes (argtypes c_long): -1, 2, 2**32 and -2**63 give True, 0 gives False. Wrong bodies rejected: ok > 0 (-1), ok & 1 (2), a 32-bit truncation (2**32), ok == 1 (2). Difftest longobj bool_fromlong calls the C function over the C long range. LP64 assumed (on Windows long is 32-bit)." },
  { id := "bool-ops", pyFile := "Objects/boolobject.c", pyFns := ["bool_and", "bool_or", "bool_xor"]
    statement := "&, | and ^ on bools and ints have the bits of the operation on the values, return a bool exactly when both operands are, and give NotImplemented beside any other object."
    source := "stdtypes: boolean type", status := .proven
    prop := ``BoolOpsExact, thm := some ``boolOpsExact_proven }
]

end PyLean.LongObj
