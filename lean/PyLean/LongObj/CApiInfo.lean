import PyLean.LongObj.LongAlloc
import PyLean.LongObj.Conv
import PyLean.LongObj.Format
import PyLean.LongObj.PylongStr

/-!
`PyLong_GetInfo` (Objects/longobject.c:6721-6748), `PyUnstable_Long_IsCompact` (:6776-6778),
`PyUnstable_Long_CompactValue` (:6783-6785), `PyLong_GetNativeLayout` (:6876-6879) and
`PyLong_Export` (:6883-6922), CPython 3.15.2, 64-bit little-endian build.

An int object's header is modelled as `LongValue`: `lv_tag` and the digit slots. Its tag is
`TAG_FROM_SIGN_AND_SIZE` (Include/internal/pycore_long.h:297-298) with bit 2,
`IMMORTALITY_BIT_MASK` (:176), set for the static small ints (:333-335); a zero made by
`long_alloc(0)` has an uninitialised slot, any value.
-/

namespace PyLean.LongObj

open PyLean PyLean.MathInt

/-! ## `PyLong_GetInfo` -/

/-- The field names of `sys.int_info`, `int_info_fields` (:6705-6711). -/
def intInfoNames : List String :=
  ["bits_per_digit", "sizeof_digit", "default_max_str_digits", "str_digits_check_threshold"]

/-- `PyLong_FromLong(ival)` (:407-410, `PYLONG_FROM_INT` :370-401) for a non-negative `ival`
below `2**30`, the only kind `PyLong_GetInfo` passes: the cached object for a small value
(:373-375), else `_PyLong_FromMedium` (:251-270), which pops the freelist or calls
`PyObject_Malloc(sizeof(PyLongObject))` (32 bytes) and raises MemoryError when that fails. -/
def fromLongSmallC (env : AllocEnv) (ival : Int) : Py Unit :=
  if isSmallInt ival then .ok ()
  else if env.freelist then .ok ()
  else if env.malloc 32 then .ok ()
  else .error longNoMemory

/-- `PyLong_GetInfo()`, longobject.c:6721-6748. `newSeq` is `PyStructSequence_New`
(:6725-6727). Each `PyStructSequence_SET_ITEM` stores `PyLong_FromLong(...)` even when it
fails (:6728-6742: `PyLong_SHIFT`, `sizeof(digit)`, `_PY_LONG_DEFAULT_MAX_STR_DIGITS`,
`_PY_LONG_MAX_STR_DIGITS_THRESHOLD`); `PyErr_Occurred()` afterwards (:6743-6746) returns the
pending exception, the last one set. -/
def pyLongGetInfoR (newSeq : Py Unit) (env : AllocEnv) : Py (List (String × Int)) :=
  match newSeq with
  | .error e => .error e
  | .ok () =>
    let vals : List Int := [30, 4, (defaultMaxStrDigits : Int), (strDigitsThreshold : Int)]
    let errs := vals.filterMap (fun v => match fromLongSmallC env v with
      | .error e => some e
      | .ok () => none)
    match errs.getLast? with
    | some e => .error e
    | none => .ok (intInfoNames.zip vals)

/-- `sys.int_info` for every outcome of `PyStructSequence_New` and every allocator: the
struct sequence's failure first; then MemoryError exactly when the one value outside the
small-int cache, 4300, finds neither a freelist object nor memory; otherwise the four fields
in order, `bits_per_digit = 30` (the digit base `2**30` of every digit-level model:
`IsDigits`), `sizeof_digit = 4`, `default_max_str_digits = 4300` and
`str_digits_check_threshold = 640`, the constants the string conversions use
(`defaultMaxStrDigits`, `strDigitsThreshold`, the lower bound of `ValidLimit`). -/
def GetInfoExact : Prop :=
  (∀ (newSeq : Py Unit) (env : AllocEnv),
    pyLongGetInfoR newSeq env =
      (match newSeq with
      | .error e => .error e
      | .ok () =>
        if env.freelist = false ∧ env.malloc 32 = false then .error longNoMemory
        else .ok [("bits_per_digit", 30), ("sizeof_digit", 4),
          ("default_max_str_digits", (defaultMaxStrDigits : Int)),
          ("str_digits_check_threshold", (strDigitsThreshold : Int))])) ∧
    defaultMaxStrDigits = 4300 ∧ strDigitsThreshold = 640 ∧
    (∀ l : List Nat, IsDigits l ↔ ∀ d ∈ l, d < 2 ^ 30) ∧
    (∀ lim, ValidLimit lim ↔ lim = 0 ∨ strDigitsThreshold ≤ lim)

theorem getInfoExact_proven : GetInfoExact := by
  refine ⟨fun newSeq env => ?_, rfl, rfl, fun _ => Iff.rfl, fun _ => Iff.rfl⟩
  cases newSeq with
  | error e => rfl
  | ok u =>
    cases u
    simp only [pyLongGetInfoR, fromLongSmallC, defaultMaxStrDigits, strDigitsThreshold]
    have h30 : isSmallInt 30 = true := by decide
    have h4 : isSmallInt 4 = true := by decide
    have h4300 : isSmallInt 4300 = false := by decide
    have h640 : isSmallInt 640 = true := by decide
    simp only [List.filterMap, h30, h4, h4300, h640, if_true, Bool.false_eq_true, if_false]
    cases hf : env.freelist <;> cases hm : env.malloc 32 <;> rfl

/-! ## `PyUnstable_Long_IsCompact`, `PyUnstable_Long_CompactValue` -/

/-- The value part of an int object: `lv_tag` and the digit slots (at least one). -/
structure LongValue where
  tag : Nat
  digits : List Nat
  deriving DecidableEq, Repr

/-- The object of value `v`: `lv_tag = TAG_FROM_SIGN_AND_SIZE(sign, size)`, with
`IMMORTALITY_BIT_MASK` (4) for a static small int, and the digits of `|v|`; the zero's one
slot holds `slot0` (0 for the static zero, unspecified after `long_alloc(0)`). -/
def longValueOf (v : Int) (immortal : Bool) (slot0 : Nat) : LongValue :=
  let x := Long.ofInt v
  let sign : Int := if v = 0 then 0 else if v < 0 then -1 else 1
  ⟨lvTagOf sign x.ds.length ||| (if immortal then 4 else 0), if x.ds = [] then [slot0] else x.ds⟩

/-- `_PyLong_IsCompact(op)`, Include/cpython/longintrepr.h:121-125:
`op->long_value.lv_tag < (2 << _PyLong_NON_SIZE_BITS)`. `PyUnstable_Long_IsCompact`
(:6776-6778) is that call. -/
def isCompactC (o : LongValue) : Bool := decide (o.tag < 2 <<< 3)

/-- `_PyLong_CompactValue(op)`, longintrepr.h:129-142: `sign = 1 - (lv_tag & _PyLong_SIGN_MASK)`,
`return sign * (Py_ssize_t)op->long_value.ob_digit[0]` (the `assert`s are not in a release
build). `PyUnstable_Long_CompactValue` (:6783-6785) is that call. -/
def compactValueC (o : LongValue) : Int :=
  let sign : Int := 1 - ((o.tag &&& 3 : Nat) : Int)
  sign * ((o.digits.headD 0 : Nat) : Int)

theorem tag_low (T m : Nat) (hm : m = 0 ∨ m = 4) : (T ||| m) &&& 3 = T % 4 := by
  rw [Nat.and_or_distrib_right, show (3 : Nat) = 2 ^ 2 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
  rcases hm with rfl | rfl <;> simp

theorem tag_lt (T m : Nat) (hm : m = 0 ∨ m = 4) : (T ||| m < 16 ↔ T < 16) := by
  constructor
  · intro h; exact Nat.lt_of_le_of_lt Nat.left_le_or h
  · intro h
    have : m < 2 ^ 4 := by rcases hm with rfl | rfl <;> decide
    exact Nat.or_lt_two_pow (show T < 2 ^ 4 by simpa using h) this

/-- `PyUnstable_Long_IsCompact` and `PyUnstable_Long_CompactValue` for every int object
(value, immortality bit, and whatever the unused slot of a zero holds): compact exactly when
`|v| < 2**30`, that is at most one digit, mortal or immortal; and for a compact object
(the documented precondition of `CompactValue`) the value itself, the zero included whatever
its slot holds. -/
def CompactApiExact : Prop :=
  ∀ (v : Int) (immortal : Bool) (slot0 : Nat),
    isCompactC (longValueOf v immortal slot0) = decide (v.natAbs < 2 ^ 30) ∧
    (v.natAbs < 2 ^ 30 → compactValueC (longValueOf v immortal slot0) = v)

theorem compactApiExact_proven : CompactApiExact := by
  intro v immortal slot0
  have hsg : (1 - (if v = 0 then (0 : Int) else if v < 0 then -1 else 1)).toNat < 4 := by
    split
    · decide
    · split <;> decide
  have hT := lvTagOf_eq (if v = 0 then (0 : Int) else if v < 0 then -1 else 1)
    (Long.ofInt v).ds.length (by omega)
  have hm : (if immortal then 4 else 0) = 0 ∨ (if immortal then (4 : Nat) else 0) = 4 := by
    cases immortal <;> simp
  have hlen : (Long.ofInt v).ds.length ≤ 1 ↔ v.natAbs < 2 ^ 30 := by
    rw [length_ofInt]; exact digitCount_le_one_iff v.natAbs
  unfold isCompactC compactValueC longValueOf
  simp only
  refine ⟨?_, fun hv => ?_⟩
  · rw [show (2 <<< 3 : Nat) = 16 from rfl, decide_eq_decide, tag_lt _ _ hm, hT]
    omega
  · rw [tag_low _ _ hm, hT]
    have hmod : ((Long.ofInt v).ds.length * 8 +
        (1 - (if v = 0 then (0 : Int) else if v < 0 then -1 else 1)).toNat) % 4 =
        (1 - (if v = 0 then (0 : Int) else if v < 0 then -1 else 1)).toNat := by omega
    rw [hmod]
    by_cases h0 : v = 0
    · subst h0; simp
    · have hne : (Long.ofInt v).ds ≠ [] := by
        intro h
        have := congrArg val h
        rw [val_ofInt] at this
        simp at this; omega
      have hl1 : (Long.ofInt v).ds.length = 1 := by
        have := hlen.2 hv
        have : (Long.ofInt v).ds.length ≠ 0 := by simpa using hne
        omega
      obtain ⟨x, hx⟩ : ∃ x, (Long.ofInt v).ds = [x] := by
        match h : (Long.ofInt v).ds, hl1 with
        | [x], _ => exact ⟨x, rfl⟩
      have hxv : x = v.natAbs := by
        have := val_ofInt v
        rw [hx] at this; simpa using this
      simp only [hx, hxv, if_neg h0]
      by_cases hn : v < 0
      · simp [hn]; omega
      · simp [hn]; omega

/-! ## `PyLong_GetNativeLayout`, `PyLong_Export` -/

/-- `PyLongLayout`, Include/longobject.h. -/
structure PyLongLayout where
  bitsPerDigit : Nat
  digitSize : Nat
  digitsOrder : Int
  digitEndianness : Int
  deriving DecidableEq, Repr

/-- `PyLong_LAYOUT`, longobject.c:6867-6872: `PyLong_SHIFT`, `-1` (least significant digit
first), `PY_LITTLE_ENDIAN ? -1 : 1` (-1 on this build), `sizeof(digit)`. -/
def pyLongLayoutC : PyLongLayout := ⟨30, 4, -1, -1⟩

/-- `PyLong_GetNativeLayout()`, longobject.c:6876-6879: `&PyLong_LAYOUT`. -/
def getNativeLayoutR : PyLongLayout := pyLongLayoutC

/-- The bytes of one digit in memory on this (little-endian) build. -/
def digitMem (d : Nat) : List Nat := [d % 256, d / 256 % 256, d / 65536 % 256, d / 16777216 % 256]

/-- Reading `digit_size` bytes as a digit with the layout's `digit_endianness`
(-1 little, 1 big), as the layout's documentation describes. -/
def readDigit (L : PyLongLayout) (bs : List Nat) : Nat :=
  (if L.digitEndianness = -1 then bs.reverse else bs).foldl (fun acc b => acc * 256 + b) 0

/-- The magnitude a reader computes from an exported digit array with layout `L`:
`digits_order` -1 means least significant digit first, 1 most significant first. -/
def readDigits (L : PyLongLayout) (ds : List Nat) : Nat :=
  (if L.digitsOrder = -1 then ds.reverse else ds).foldl (fun acc d => acc * 2 ^ L.bitsPerDigit + d) 0

/-- The argument of `PyLong_Export`: a non-int object (its type name), or an int of value `v`
(exact, subclass or `bool`). `NULL` is outside the API (the documented precondition). -/
inductive ExportArg where
  | other (tp : String)
  | int (v : Int)
  deriving DecidableEq, Repr

/-- The `PyLongExport` structure: `value`, `negative`, `ndigits`, `digits` (`none` is
`NULL`), and whether `_reserved` holds a strong reference to the object. -/
structure ExportOut where
  value : Int
  negative : Nat
  ndigits : Nat
  digits : Option (List Nat)
  reserved : Bool
  deriving DecidableEq, Repr

/-- `memset(export_long, 0, sizeof(*export_long))`. -/
def exportZero : ExportOut := ⟨0, 0, 0, none, false⟩

/-- `PyLong_Export(obj, export_long)`, longobject.c:6883-6922: a non-int zeroes the struct
and raises TypeError (:6885-6889); otherwise `PyLong_AsLongAndOverflow` (:6894, a 64-bit
`long`), and without overflow the value with `negative = 0`, `ndigits = 0`, `digits = NULL`,
`_reserved = 0` (:6903-6909); with overflow `value = 0`, the sign, the digit count (at least
1, :6914-6917), the object's own digit array and a new reference in `_reserved`
(:6910-6920). The result is the return value (0 or the exception) and the struct. -/
def pyLongExportR : ExportArg → Py Unit × ExportOut
  | .other tp => (.error (.typeError s!"expect int, got {tp}"), exportZero)
  | .int v =>
    let self := Long.ofInt v
    let (value, overflow) := asLongAndOverflow self
    if overflow = 0 then (.ok (), ⟨value, 0, 0, none, false⟩)
    else
      let nd := self.ds.length
      let nd := if nd = 0 then 1 else nd
      (.ok (), ⟨0, if self.neg then 1 else 0, nd, some self.ds, true⟩)

theorem foldl_base (B : Nat) : ∀ (ds : List Nat) (acc : Nat),
    ds.foldl (fun a d => a * B + d) acc =
      acc * B ^ ds.length + ds.foldl (fun a d => a * B + d) 0
  | [], acc => by simp
  | d :: ds, acc => by
    simp only [List.foldl_cons, Nat.zero_mul, Nat.zero_add, List.length_cons]
    rw [foldl_base B ds (acc * B + d), foldl_base B ds d, Nat.pow_succ]
    rw [Nat.add_mul, Nat.add_assoc, Nat.mul_assoc, Nat.mul_comm B]

theorem readDigits_native (ds : List Nat) : readDigits pyLongLayoutC ds = val ds := by
  unfold readDigits pyLongLayoutC
  simp only [if_true]
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [List.reverse_cons, List.foldl_append, ih, val_cons]
    simp only [List.foldl_cons, List.foldl_nil]
    omega

/-- `PyLong_GetNativeLayout` and `PyLong_Export` for every argument: a non-int is TypeError
'expect int, got T' with the whole struct zeroed; an int in `[-2**63, 2**63)` is exported by
value with `negative = 0`, no digit array and no reference; any other int has `value = 0`,
`negative` its sign, a new reference, and the object's digit array, which is non-empty,
normalized, holds digits below `2**bits_per_digit`, has `ndigits` digits, and reads back as
`|v|` with the native layout (`digits_order = -1`: least significant first), each digit's
`digit_size` bytes read back with the layout's `digit_endianness`. -/
def ExportExact : Prop :=
  getNativeLayoutR = ⟨30, 4, -1, -1⟩ ∧
  (∀ d : Nat, d < 2 ^ 32 → readDigit getNativeLayoutR (digitMem d) = d ∧
    (digitMem d).length = getNativeLayoutR.digitSize) ∧
  (∀ tp, pyLongExportR (.other tp) = (.error (.typeError s!"expect int, got {tp}"), exportZero)) ∧
  ∀ v : Int,
    (-(2 ^ 63 : Int) ≤ v ∧ v < 2 ^ 63 → pyLongExportR (.int v) = (.ok (), ⟨v, 0, 0, none, false⟩)) ∧
    (¬ (-(2 ^ 63 : Int) ≤ v ∧ v < 2 ^ 63) → ∃ ds,
      pyLongExportR (.int v) = (.ok (), ⟨0, if v < 0 then 1 else 0, ds.length, some ds, true⟩) ∧
      ds ≠ [] ∧ Normal ds ∧ (∀ d ∈ ds, d < 2 ^ getNativeLayoutR.bitsPerDigit) ∧
      readDigits getNativeLayoutR ds = v.natAbs)

theorem exportExact_proven : ExportExact := by
  refine ⟨rfl, fun d hd => ⟨?_, rfl⟩, fun _ => rfl, fun v => ⟨fun h => ?_, fun h => ?_⟩⟩
  · unfold readDigit digitMem getNativeLayoutR pyLongLayoutC
    simp only [if_true, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.foldl_cons, List.foldl_nil]
    omega
  · unfold pyLongExportR
    simp only [asLongAndOverflow_spec, if_pos h]
    rfl
  · unfold pyLongExportR
    simp only [asLongAndOverflow_spec, if_neg h]
    have hov : ¬ ((if v < 0 then (-1 : Int) else 1) = 0) := by split <;> decide
    simp only [if_neg hov]
    have hne : (Long.ofInt v).ds ≠ [] := by
      intro h0
      have := congrArg val h0
      rw [val_ofInt] at this
      simp at this; omega
    have hlen0 : ¬ (Long.ofInt v).ds.length = 0 := by simpa using hne
    refine ⟨(Long.ofInt v).ds, ?_, hne, normal_digitsOf _, digitsOf_digits _, ?_⟩
    · simp only [if_neg hlen0, ofInt_neg_flag, decide_eq_true_eq]
    · rw [show getNativeLayoutR = pyLongLayoutC from rfl, readDigits_native, val_ofInt]

end PyLean.LongObj
