import PyLean.LongObj.Digits
import PyLean.MathInt.Isqrt

/-!
Allocation, the small-int cache and `bit_length_digit`, `Objects/longobject.c`
(CPython 3.15.2): `get_small_int` (:61-65), `maybe_small_long` (:68-78), `long_alloc`
(:159-197), `_PyLong_New` (:200-203), `bit_length_digit` (:966-973).

The allocator is an explicit environment (`AllocEnv`): whether the `ints` freelist has an
object to hand out (`_Py_FREELIST_POP(PyLongObject, ints)`) and whether `PyObject_Malloc(n)`
returns memory for `n` bytes. Scope limit: the outcome of `PyObject_Malloc` is a function
of the request size; there is no heap model.

Objects are by identity: `LongRef.static i` is element `i` of the static array
`_PyLong_SMALL_INTS` (one immortal object per index), `LongRef.heap x` the heap object the
caller passed in, holding `x`.
-/

namespace PyLean.LongObj

open PyLean PyLean.MathInt

/-! ## `long_alloc`, `_PyLong_New` -/

/-- The allocator as `long_alloc` and `_PyLong_FromMedium` see it. -/
structure AllocEnv where
  /-- `_Py_FREELIST_POP(PyLongObject, ints)` returns an object. -/
  freelist : Bool
  /-- `PyObject_Malloc(n)` returns memory. -/
  malloc : Nat → Bool

/-- `offsetof(PyLongObject, long_value.ob_digit)` on a 64-bit build: `PyObject_HEAD` (16
bytes) and `lv_tag` (8). -/
def longDigitOffset : Nat := 24

/-- `sizeof(digit)`, `uint32_t` (longintrepr.h:43). -/
def sizeofDigit : Nat := 4

/-- `PyErr_NoMemory()`. -/
def longNoMemory : PyExc := .named "MemoryError" ""

/-- `long_alloc`'s OverflowError (:163-166). -/
def tooManyDigitsExc : PyExc := .overflowError "too many digits in integer"

/-- `TAG_FROM_SIGN_AND_SIZE(sign, size)`, Include/internal/pycore_long.h:297-298:
`(1 - sign) | (size << NON_SIZE_BITS)`, `NON_SIZE_BITS = 3`, for `sign` in -1, 0, 1. -/
def lvTagOf (sign : Int) (size : Nat) : Nat := (1 - sign).toNat ||| (size <<< 3)

/-- What `long_alloc` returns: a new exact int with `slots` digit slots allocated, the
`lv_tag` set by `_PyLong_SetSignAndDigitCount(result, size != 0, size)`, and whether the
object came from the freelist. The digits themselves are not initialised. -/
structure NewLong where
  slots : Nat
  tag : Nat
  recycled : Bool
  deriving DecidableEq, Repr

/-- `long_alloc(size)`, longobject.c:159-197, for `size >= 0` (its `assert` at :161):
OverflowError above `MAX_LONG_DIGITS` (:163-167); `ndigits = size ? size : 1` (:170);
a one-slot request tries the freelist first (:172-174); otherwise, or when the freelist is
empty, `PyObject_Malloc(offsetof(...) + ndigits*sizeof(digit))` (:181-182) and
MemoryError when it fails (:183-186); then the sign and digit count (:190). The
`Py_DEBUG` fill (:191-195) is not in a release build. -/
def longAllocR (env : AllocEnv) (size : Nat) : Py NewLong :=
  if size > maxLongDigits then .error tooManyDigitsExc
  else
    let ndigits := if size ≠ 0 then size else 1
    let tag := lvTagOf (if size ≠ 0 then 1 else 0) size
    if ndigits = 1 ∧ env.freelist = true then .ok ⟨ndigits, tag, true⟩
    else if env.malloc (longDigitOffset + ndigits * sizeofDigit) then .ok ⟨ndigits, tag, false⟩
    else .error longNoMemory

/-- `_PyLong_New(size)`, longobject.c:200-203: `return long_alloc(size);` (deprecated in
3.14, still exported). -/
def pyLongNewR (env : AllocEnv) (size : Nat) : Py NewLong := longAllocR env size

/-- `long_alloc` as the digit kernels use it: only whether it fails, and with what. -/
def allocM (env : AllocEnv) (n : Nat) : Py Unit := longAllocR env n >>= fun _ => pure ()

/-- An allocator that always has memory. -/
def AllocEnv.ample (env : AllocEnv) : Prop := ∀ n, env.malloc n = true

/-- `long_alloc(size)` for every size and every allocator: OverflowError exactly above
`MAX_LONG_DIGITS = (2**63 - 2) // 30`, whatever the allocator; otherwise an object with
`max(size, 1)` digit slots (never zero slots: the "always at least one digit" invariant of
:168-169), digit count `size` and the sign positive for `size != 0` and zero for `size == 0`
(so compact exactly for `size <= 1`, `lv_tag < 16`), taken from the freelist only for one slot,
and MemoryError exactly when neither the freelist (one slot) nor `PyObject_Malloc` of
`24 + 4*max(size, 1)` bytes provides it. With memory available it fails exactly when the
digit kernels' `longAlloc` does. `_PyLong_New` is the same call. -/
def LongAllocExact : Prop :=
  (∀ (env : AllocEnv) (size : Nat),
    longAllocR env size =
      if size > maxLongDigits then .error tooManyDigitsExc
      else if (max size 1 = 1 ∧ env.freelist = true) then
        .ok ⟨1, lvTagOf (if size = 0 then 0 else 1) size, true⟩
      else if env.malloc (24 + 4 * max size 1) then
        .ok ⟨max size 1, lvTagOf (if size = 0 then 0 else 1) size, false⟩
      else .error longNoMemory) ∧
  (∀ (env : AllocEnv) (size : Nat) (r : NewLong), longAllocR env size = .ok r →
    1 ≤ r.slots ∧ size ≤ r.slots ∧ r.tag >>> 3 = size ∧ r.tag &&& 3 = (if size = 0 then 1 else 0) ∧
    (r.tag < 2 <<< 3 ↔ size ≤ 1)) ∧
  (∀ (env : AllocEnv) (size : Nat), env.ample →
    (allocM env size = .ok () ↔ longAlloc size = .ok ())) ∧
  ∀ (env : AllocEnv) (size : Nat), pyLongNewR env size = longAllocR env size

theorem lvTagOf_eq (s : Int) (size : Nat) (h : (1 - s).toNat < 8) :
    lvTagOf s size = size * 8 + (1 - s).toNat := by
  unfold lvTagOf
  rw [Nat.or_comm, Nat.shiftLeft_eq, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt h]

theorem tag_facts (size : Nat) :
    let t := lvTagOf (if size = 0 then 0 else 1) size
    t >>> 3 = size ∧ t &&& 3 = (if size = 0 then 1 else 0) ∧ (t < 2 <<< 3 ↔ size ≤ 1) := by
  intro t
  have ht : t = size * 8 + (if size = 0 then 1 else 0) := by
    show lvTagOf _ size = _
    by_cases h : size = 0
    · subst h; decide
    · rw [lvTagOf_eq _ _ (by simp [h])]; simp [h]
  have h3 : (3 : Nat) = 2 ^ 2 - 1 := rfl
  rw [ht, Nat.shiftRight_eq_div_pow, h3, Nat.and_two_pow_sub_one_eq_mod]
  refine ⟨?_, ?_, ?_⟩
  · split <;> omega
  · split <;> omega
  · rw [show (2 <<< 3 : Nat) = 16 by decide]; split <;> omega

theorem longAllocR_eq (env : AllocEnv) (size : Nat) :
    longAllocR env size =
      if size > maxLongDigits then .error tooManyDigitsExc
      else if (max size 1 = 1 ∧ env.freelist = true) then
        .ok ⟨1, lvTagOf (if size = 0 then 0 else 1) size, true⟩
      else if env.malloc (24 + 4 * max size 1) then
        .ok ⟨max size 1, lvTagOf (if size = 0 then 0 else 1) size, false⟩
      else .error longNoMemory := by
  unfold longAllocR
  by_cases h : size > maxLongDigits
  · simp [h]
  · simp only [h, if_false]
    have hn : (if size ≠ 0 then size else 1) = max size 1 := by
      by_cases h0 : size = 0 <;> simp [h0] <;> omega
    have hs : (if size ≠ 0 then (1 : Int) else 0) = (if size = 0 then 0 else 1) := by
      by_cases h0 : size = 0 <;> simp [h0]
    rw [hn, hs]
    by_cases hf : max size 1 = 1 ∧ env.freelist = true
    · rw [if_pos hf, if_pos hf, hf.1]
    · rw [if_neg hf, if_neg hf]
      simp only [longDigitOffset, sizeofDigit, Nat.mul_comm (max size 1) 4]

theorem longAllocExact_proven : LongAllocExact := by
  refine ⟨longAllocR_eq, fun env size r hr => ?_, fun env size hamp => ?_, fun _ _ => rfl⟩
  · obtain ⟨t1, t2, t3⟩ := tag_facts size
    rw [longAllocR_eq] at hr
    by_cases h1 : size > maxLongDigits
    · rw [if_pos h1] at hr; cases hr
    · rw [if_neg h1] at hr
      by_cases h2 : max size 1 = 1 ∧ env.freelist = true
      · rw [if_pos h2] at hr
        cases hr
        have := h2.1
        exact ⟨Nat.le_refl _, show size ≤ 1 by omega, t1, t2, t3⟩
      · rw [if_neg h2] at hr
        by_cases h3 : env.malloc (24 + 4 * max size 1) = true
        · rw [if_pos h3] at hr
          cases hr
          exact ⟨Nat.le_max_right _ _, Nat.le_max_left _ _, t1, t2, t3⟩
        · rw [if_neg h3] at hr; cases hr
  · unfold allocM longAlloc
    rw [longAllocR_eq]
    by_cases h : size > maxLongDigits
    · rw [if_pos h, if_pos h]
      constructor <;> intro h' <;> simp [bind, Except.bind] at h' 
    · rw [if_neg h, if_neg h]
      by_cases hf : max size 1 = 1 ∧ env.freelist = true
      · rw [if_pos hf]; exact ⟨fun _ => rfl, fun _ => rfl⟩
      · rw [if_neg hf, if_pos (hamp _)]; exact ⟨fun _ => rfl, fun _ => rfl⟩

/-! ## The small-int cache -/

/-- An int by identity: element `i` of the static array `_PyLong_SMALL_INTS`, or a heap
object holding `x`. -/
inductive LongRef where
  | static (idx : Nat)
  | heap (x : Long)
  deriving DecidableEq, Repr

/-- `_PY_NSMALLNEGINTS`, Include/internal/pycore_runtime_structs.h. -/
def nSmallNegN : Nat := 5

/-- The number of elements of `_PyLong_SMALL_INTS`:
`_PY_NSMALLNEGINTS + _PY_NSMALLPOSINTS`. -/
def nSmallInts : Nat := 5 + 1025

/-- The value of element `i` of `_PyLong_SMALL_INTS`: the static initializer
`_PyLong_DIGIT_INIT(i - _PY_NSMALLNEGINTS)` of each slot. -/
def smallIntValue (i : Nat) : Int := (i : Int) - nSmallNegN

/-- The value an `LongRef` holds. -/
def LongRef.value : LongRef → Int
  | .static i => smallIntValue i
  | .heap x => x.toInt

/-- `get_small_int(ival)`, longobject.c:61-65, for `IS_SMALL_INT(ival)` (its assert):
`&_PyLong_SMALL_INTS[_PY_NSMALLNEGINTS + ival]`. -/
def getSmallInt (ival : Int) : LongRef := .static ((nSmallNegN : Int) + ival).toNat

/-- `maybe_small_long(v)`, longobject.c:68-78: `NULL` (the caller's error) passes through
(:70); a compact object whose `medium_value` is small is released and replaced by the
cached object (:71-75); anything else is returned as is (:77). -/
def maybeSmallLong (v : Py Long) : Py LongRef :=
  match v with
  | .error e => .error e
  | .ok x =>
    if x.isCompact then
      let ival := x.medium
      if isSmallInt ival then .ok (getSmallInt ival) else .ok (.heap x)
    else .ok (.heap x)

/-- `get_small_int` and `maybe_small_long`, for every argument: each value of the cache
range `-5 <= ival < 1025` has its own element of `_PyLong_SMALL_INTS`, inside the array and
holding that value; `maybe_small_long` passes a failure (`NULL`) through, and for every int
object (canonical digits, the type invariant of every caller's `long_normalize` result)
returns the cached object exactly when the value is in the cache range and the object
itself otherwise. -/
def MaybeSmallLongExact : Prop :=
  (∀ ival : Int, isSmallInt ival →
    (∃ i, getSmallInt ival = .static i ∧ i < nSmallInts) ∧ (getSmallInt ival).value = ival ∧
    ∀ j : Int, isSmallInt j → (getSmallInt ival = getSmallInt j ↔ ival = j)) ∧
  (∀ e, maybeSmallLong (.error e) = .error e) ∧
  ∀ v : Int, maybeSmallLong (.ok (.ofInt v)) =
    if -5 ≤ v ∧ v < 1025 then .ok (getSmallInt v) else .ok (.heap (.ofInt v))

theorem isSmallInt_iff (v : Int) : isSmallInt v = true ↔ -5 ≤ v ∧ v < 1025 := by
  unfold isSmallInt nSmallNeg nSmallPos
  simp only [Bool.and_eq_true, decide_eq_true_eq]

theorem maybeSmallLongExact_proven : MaybeSmallLongExact := by
  refine ⟨fun ival h => ?_, fun _ => rfl, fun v => ?_⟩
  · rw [isSmallInt_iff] at h
    refine ⟨⟨_, rfl, ?_⟩, ?_, fun j hj => ?_⟩
    · simp only [nSmallInts, nSmallNegN]; omega
    · simp only [getSmallInt, LongRef.value, smallIntValue, nSmallNegN]; omega
    · rw [isSmallInt_iff] at hj
      simp only [getSmallInt, nSmallNegN, LongRef.static.injEq]
      omega
  · simp only [maybeSmallLong]
    by_cases hc : (Long.ofInt v).isCompact = true
    · rw [if_pos hc]
      have hv : v.natAbs < 2 ^ 30 := by
        rw [Long.isCompact_ofInt] at hc; simpa using hc
      rw [Long.medium_ofInt hv]
      simp only [isSmallInt_iff]
    · rw [if_neg hc]
      have hv : ¬ v.natAbs < 2 ^ 30 := by
        rw [Long.isCompact_ofInt] at hc; simpa using hc
      rw [if_neg (by omega)]

/-! ## `bit_length_digit` -/

/-- `__builtin_clzl` on a 64-bit `unsigned long`, scanning from bit `k - 1` down: the number
of zero bits above the highest set bit among the low `k`. -/
def clzGo (x : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => if x.testBit k then 0 else 1 + clzGo x k

/-- `__builtin_clzl(x)` for `unsigned long` (64 bits on this build). -/
def clzl (x : Nat) : Nat := clzGo x 64

/-- `_Py_bit_length(x)`, Include/internal/pycore_bitutils.h:146-156 (the GCC/clang branch):
`x != 0 ? sizeof(unsigned long) * 8 - __builtin_clzl(x) : 0`. -/
def pyBitLength (x : Nat) : Nat := if x ≠ 0 then 8 * 8 - clzl x else 0

/-- `bit_length_digit(x)`, longobject.c:966-973: `_Py_bit_length((unsigned long)x)`; a
`digit` is a `uint32_t`, so the cast keeps the value. -/
def bitLengthDigitC (x : Nat) : Nat := pyBitLength (x % 2 ^ 64)

theorem testBit_top {x k : Nat} (h : x < 2 ^ (k + 1)) : x.testBit k = decide (2 ^ k ≤ x) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have h1 : x / 2 ^ k < 2 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)]
    rw [Nat.pow_succ] at h; omega
  by_cases h2 : 2 ^ k ≤ x
  · have : 1 ≤ x / 2 ^ k := (Nat.le_div_iff_mul_le (Nat.two_pow_pos k)).2 (by omega)
    simp [h2]; omega
  · have : x / 2 ^ k = 0 := Nat.div_eq_of_lt (by omega)
    simp [h2, this]

theorem bitLength_le_of_lt_pow {x k : Nat} (h : x < 2 ^ k) : bitLength x ≤ k := by
  rcases Nat.eq_zero_or_pos x with h0 | h0
  · subst h0; simp [bitLength]
  · have := (bitLength_bounds x h0).1
    have h3 : 2 ^ (bitLength x - 1) < 2 ^ k := Nat.lt_of_le_of_lt this h
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1 h3
    have : 1 ≤ bitLength x := by unfold bitLength; simp [show x ≠ 0 by omega]
    omega

theorem clzGo_eq (x : Nat) : ∀ k, x < 2 ^ k → clzGo x k = k - bitLength x
  | 0, h => by simp [clzGo]
  | k + 1, h => by
    unfold clzGo
    rw [testBit_top h]
    by_cases h2 : 2 ^ k ≤ x
    · simp only [h2, decide_true, if_true]
      have h1 : 1 ≤ x := Nat.le_trans (Nat.one_le_two_pow) h2
      obtain ⟨b1, b2⟩ := bitLength_bounds x h1
      have l1 : bitLength x ≤ k + 1 := bitLength_le_of_lt_pow h
      have l2 : k < bitLength x := by
        apply Nat.lt_of_not_le
        intro hle
        have : 2 ^ bitLength x ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hle
        omega
      omega
    · simp only [h2, decide_false, Bool.false_eq_true, if_false]
      rw [clzGo_eq x k (by omega)]
      have := bitLength_le_of_lt_pow (show x < 2 ^ k by omega)
      omega

/-- `bit_length_digit(x)` for every `digit` (`x < 2**32`, the type): 0 for 0, and otherwise
the `b` with `2**(b-1) <= x < 2**b`, which is `bitLength x`. -/
def BitLengthDigitExact : Prop :=
  ∀ x : Nat, x < 2 ^ 32 → bitLengthDigitC x = bitLength x ∧
    (x = 0 → bitLengthDigitC x = 0) ∧
    (0 < x → 2 ^ (bitLengthDigitC x - 1) ≤ x ∧ x < 2 ^ bitLengthDigitC x)

theorem bitLengthDigitC_eq {x : Nat} (h : x < 2 ^ 64) : bitLengthDigitC x = bitLength x := by
  unfold bitLengthDigitC pyBitLength clzl
  rw [Nat.mod_eq_of_lt h]
  by_cases h0 : x = 0
  · subst h0; simp [bitLength]
  · rw [if_pos h0, clzGo_eq x 64 h]
    have := bitLength_le_of_lt_pow h
    omega

theorem bitLengthDigitExact_proven : BitLengthDigitExact := by
  intro x hx
  have h64 : x < 2 ^ 64 := Nat.lt_of_lt_of_le hx (by decide)
  rw [bitLengthDigitC_eq h64]
  refine ⟨rfl, fun h => by subst h; rfl, fun h => bitLength_bounds x h⟩

end PyLean.LongObj
