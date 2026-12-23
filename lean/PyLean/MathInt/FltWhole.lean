import PyLean.MathInt.FltEft
import PyLean.MathInt.FltLogProps
import PyLean.MathInt.FltGammaProps
import PyLean.MathInt.Isqrt

/-!
# Whole-body properties of `Modules/mathmodule.c` helpers

CPython 3.15.2. One statement per function, over every input:

* `RemainderWhole`: `m_remainder` through `math_2`, the exact finite case and every special
  value (mathmodule.c:530-618).
* `LoghelperIntWhole`: `loghelper_int` (:1582-1612), including the `_PyLong_Frexp` mantissa and
  `fma(func(2.0), e, func(x))` for ints beyond the float range.
* `FsumReallocWhole`: `_fsum_realloc` (:1212-1237) and when `math_fsum` can raise its
  `MemoryError`.
-/

namespace PyLean.MathInt

open PyLean PyLean.Binary64 PyLean.Binary64.F64

/-! ## `m_remainder` -/

/-- `math.remainder(x, y)` on all floats: for finite `x` and finite nonzero `y` the exact IEEE
remainder (`RemainderExact`); `ValueError('math domain error')` for a zero `y` with finite `x`
and for an infinite `x` with non-NaN `y` (the C function returns a NaN from non-NaN arguments,
:537-539 and `if (isinf(x)) return Py_NAN;` at :613-615, which `math_2` reports); a NaN `x` is
returned (:607-609), else a NaN `y` (:610-612); and `x` for finite `x` and infinite `y`
(`assert(isinf(y)); return x;` at :616-617), as Doc/library/math.rst documents
("remainder(x, math.inf) is x for any finite x, and remainder(x, 0) and remainder(math.inf, x)
raise ValueError for any non-NaN x"). -/
def RemainderWhole : Prop :=
  ∀ x y : F64,
    (x.isFinite = true → y.isFinite = true → y.isZero = false →
      ∃ r, math_remainder [.float x, .float y] = .ok r ∧ r.isFinite = true ∧
        r.toRat = x.toRat - (roundHalfEven (x.toRat / y.toRat) : Rat) * y.toRat ∧
        (r.isZero = true → r.sign = x.sign)) ∧
    (x.isFinite = true → y.isZero = true →
      math_remainder [.float x, .float y] = .error (.valueError "math domain error")) ∧
    (x.isInf = true → y.isNaN = false →
      math_remainder [.float x, .float y] = .error (.valueError "math domain error")) ∧
    (x.isNaN = true → math_remainder [.float x, .float y] = .ok x) ∧
    (x.isNaN = false → y.isNaN = true → math_remainder [.float x, .float y] = .ok y) ∧
    (x.isFinite = true → y.isInf = true → math_remainder [.float x, .float y] = .ok x)

theorem remainderWhole_proven : RemainderWhole := by
  intro x y
  have R := ((math2Rules_proven (fun x y => (m_remainder x y, .zero)) "remainder"
    [.float x, .float y]).2 (.float x) (.float y) rfl).2.2 x y rfl rfl
  obtain ⟨_, rNaN, _, rNaNok, _, _, _, rOk, _⟩ := R
  have hmr : math_remainder [.float x, .float y] =
      math_2 [.float x, .float y] (fun x y => (m_remainder x y, .zero)) "remainder" := rfl
  refine ⟨remainderExact_proven x y, fun fx hz => ?_, fun ix ny => ?_, fun nx => ?_,
    fun nx ny => ?_, fun fx iy => ?_⟩
  · have fy := isFinite_of_isZero hz
    have hm : m_remainder x y = cNaN := by
      simp [m_remainder, fx, fy, isZeroC_eq, hz]
    rw [hmr]; apply rNaN (by simp only; rw [hm]; rfl)
    simp [isNaN_false_of_finite fx, isNaN_false_of_finite fy]
  · have hm : m_remainder x y = cNaN := by
      simp [m_remainder, not_finite_of_inf ix, not_nan_of_inf ix, ix, ny]
    rw [hmr]; apply rNaN (by simp only; rw [hm]; rfl)
    simp [not_nan_of_inf ix, ny]
  · have hm : m_remainder x y = x := by
      have : x.isFinite = false := by
        cases h : x.isFinite
        · rfl
        · rw [isNaN_false_of_finite h] at nx; cases nx
      simp [m_remainder, this, nx]
    rw [hmr]
    have := rNaNok (by simp only; rw [hm]; exact nx) (by simp [nx])
    simp only at this; rw [this, hm]
  · have hm : m_remainder x y = y := by
      have : y.isFinite = false := by
        cases h : y.isFinite
        · rfl
        · rw [isNaN_false_of_finite h] at ny; cases ny
      simp [m_remainder, this, nx, ny]
    rw [hmr]
    have := rNaNok (by simp only; rw [hm]; exact ny) (by simp [ny])
    simp only at this; rw [this, hm]
  · have hm : m_remainder x y = x := by
      simp [m_remainder, fx, not_finite_of_inf iy, isNaN_false_of_finite fx, not_nan_of_inf iy,
        isInf_false_of_finite fx]
    rw [hmr]
    have := rOk (by simp only; rw [hm]; exact fx) rfl
    simp only at this; rw [this, hm]

/-! ## `loghelper_int` -/

/-- `loghelper_int(n, func)` for every int `n` and every C function `func` (`m_log`, `m_log2`,
`m_log10`): `ValueError('expected a positive input')` for `n <= 0`; `func(float(n))` when `n`
converts (`PyLong_AsDouble`, round half to even); otherwise, with `b` the bit length of `n`
(`2**(b-1) <= n < 2**b`) and `x = n / 2**b` rounded to a double (so `0.5 <= x <= 1`), the result
is `fma(func(2.0), b, func(x))`, or `fma(func(2.0), b + 1, func(0.5))` when `x` rounded up to
`1.0` (`_PyLong_Frexp`, longobject.c:3467-3561, and mathmodule.c:1600-1606: "Value is ~= x * 2**e,
so the log ~= log(x) + log(2) * e"). -/
def LoghelperIntWhole : Prop :=
  ∀ (func : CFun1) (n : Int),
    (n ≤ 0 → loghelper_int n func = .error (.valueError "expected a positive input")) ∧
    (0 < n → (F64.ofInt n).isFinite = true → loghelper_int n func = .ok (func (F64.ofInt n)).1) ∧
    (0 < n → (F64.ofInt n).isFinite = false →
      2 ^ (bitLength n.natAbs - 1) ≤ n.natAbs ∧ n.natAbs < 2 ^ bitLength n.natAbs ∧
      (1 / 2 : Rat) ≤ (F64.ofRat ((n : Rat) / ((2 ^ bitLength n.natAbs : Nat) : Rat))).toRat ∧
      (F64.ofRat ((n : Rat) / ((2 ^ bitLength n.natAbs : Nat) : Rat))).toRat ≤ 1 ∧
      loghelper_int n func = .ok
        (if (F64.ofRat ((n : Rat) / ((2 ^ bitLength n.natAbs : Nat) : Rat))).toRat = 1 then
          F64.fma (func c2).1 (F64.ofInt ((bitLength n.natAbs : Int) + 1)) (func cHalf).1
        else
          F64.fma (func c2).1 (F64.ofInt (bitLength n.natAbs : Int))
            (func (F64.ofRat ((n : Rat) / ((2 ^ bitLength n.natAbs : Nat) : Rat)))).1))

theorem loghelperIntWhole_proven : LoghelperIntWhole := by
  intro func n
  refine ⟨fun hn => ?_, fun hn hf => ?_, fun hn hf => ?_⟩
  · simp [loghelper_int, hn]
  · have : PyLong_AsDouble n = .ok (F64.ofInt n) := by
      unfold PyLong_AsDouble; simp [isInf_false_of_finite hf]
    simp [loghelper_int, show ¬ n ≤ 0 by omega, this]
  · have hinf : (F64.ofInt n).isInf = true := nonfinite_inf (ofRat_isNaN _) hf
    have hconv : PyLong_AsDouble n = .error (.overflowError "int too large to convert to float") := by
      unfold PyLong_AsDouble; simp [hinf]
    have hpos : 1 ≤ n.natAbs := by omega
    obtain ⟨b1, b2⟩ := bitLength_bounds n.natAbs hpos
    generalize hb : bitLength n.natAbs = b at b1 b2 ⊢
    have hnq : (n : Rat) = ((n.natAbs : Nat) : Rat) := by
      have : n = (n.natAbs : Int) := by omega
      conv => lhs; rw [this]
      rfl
    have hP : (0 : Rat) < ((2 ^ b : Nat) : Rat) := by exact_mod_cast Nat.two_pow_pos b
    -- `n / 2**b` lies in `[1/2, 1)`
    have q1 : (1 / 2 : Rat) ≤ (n : Rat) / ((2 ^ b : Nat) : Rat) := by
      apply Rat.not_lt.1; intro hlt; rw [Rat.div_lt_iff hP, hnq] at hlt; revert hlt; apply Rat.not_lt.2
      have hb0 : 1 ≤ b := by
        rcases Nat.eq_zero_or_pos b with h | h
        · subst h; simp at b2; omega
        · exact h
      have : ((2 ^ b : Nat) : Rat) = 2 * ((2 ^ (b - 1) : Nat) : Rat) := by
        have e2 : 2 ^ b = 2 * 2 ^ (b - 1) := by rw [← Nat.pow_succ']; congr 1; omega
        rw [e2]; push_cast; rfl
      rw [this]
      have : ((2 ^ (b - 1) : Nat) : Rat) ≤ ((n.natAbs : Nat) : Rat) := by exact_mod_cast b1
      grind
    have q2 : (n : Rat) / ((2 ^ b : Nat) : Rat) ≤ 1 := by
      apply Rat.not_lt.1; intro hlt; rw [Rat.lt_div_iff hP, hnq] at hlt; revert hlt; apply Rat.not_lt.2
      have : ((n.natAbs : Nat) : Rat) ≤ ((2 ^ b : Nat) : Rat) := by exact_mod_cast (Nat.le_of_lt b2)
      grind
    have fh : (ofRat (1 / 2 : Rat)).isFinite = true := by decide +kernel
    have f1 : (ofRat (1 : Rat)).isFinite = true := by decide +kernel
    have fq : (ofRat ((n : Rat) / ((2 ^ b : Nat) : Rat))).isFinite = true := by
      rw [ofRat_isFinite, abs_of_nonneg (by grind)]
      have : (1 : Rat) < overflowLimit := by unfold overflowLimit; decide +kernel
      grind
    have m1 := ofRat_mono q1 fh fq
    have m2 := ofRat_mono q2 fq f1
    rw [show (ofRat (1 / 2 : Rat)).toRat = 1 / 2 by decide +kernel] at m1
    rw [show (ofRat (1 : Rat)).toRat = 1 by decide +kernel] at m2
    refine ⟨b1, b2, m1, m2, ?_⟩
    have heq : F64.eq (F64.ofRat ((n : Rat) / ((2 ^ b : Nat) : Rat))) c1 =
        decide ((F64.ofRat ((n : Rat) / ((2 ^ b : Nat) : Rat))).toRat = 1) := by
      rw [eq_of_finite fq (by decide +kernel), show c1.toRat = 1 by decide +kernel]
    simp only [loghelper_int, show ¬ n ≤ 0 by omega, ↓reduceIte, hconv, _PyLong_Frexp, hb, heq]
    split <;> simp_all

/-! ## `_fsum_realloc` -/

/-- `_fsum_realloc(p, n, ps, m)` doubles the capacity `m`, and fails with
`MemoryError('math.fsum partials')` exactly when `n >= 2m` or `2m >= PY_SSIZE_T_MAX / 8`
(:1219-1236; a failing allocator is not modelled). Inside `math_fsum` it is called only when the
partials fill the array (`n >= m && _fsum_realloc(&p, n, ps, &m)`, :1340), and the capacity never exceeds the number of items
seen (or the initial 32); so `fsum` over fewer than `2**59` items never raises that `MemoryError`
itself (an item's `__float__` or the iterator may still raise any exception). -/
def FsumReallocWhole : Prop :=
  (∀ n m : Nat, _fsum_realloc n m =
    if n < 2 * m ∧ 2 * m < 2 ^ 60 - 1 then some (2 * m) else none) ∧
  ∀ (na : NaNPick) (it : It), it.items.length < 2 ^ 59 →
    (∀ a ∈ it.items, assignDouble a ≠ .error (.named "MemoryError" "math.fsum partials")) →
    it.err ≠ some (.named "MemoryError" "math.fsum partials") →
    fsumIter na it ≠ .error (.named "MemoryError" "math.fsum partials")

/-- The invariant between items: at most one partial per item seen, and they fit the
capacity, which is at least the initial 32. -/
def CapInv (st : FsumSt) (k : Nat) : Prop :=
  st.p.length ≤ k ∧ st.p.length ≤ st.m ∧ 32 ≤ st.m

theorem fsumInner_len : ∀ (ys : List F64) (x : F64) (acc : List F64),
    (fsumInner x ys acc).2.length ≤ ys.length + acc.length
  | [], x, acc => by simp [fsumInner]
  | y :: ys, x, acc => by
    unfold fsumInner
    generalize (if F64.lt (F64.abs x) (F64.abs y) then (y, x) else (x, y)) = pr
    obtain ⟨a, b⟩ := pr
    simp only
    generalize F64.sub b (F64.sub (F64.add a b) a) = lo
    have := fsumInner_len ys (F64.add a b) (if !F64.eq lo c0 then lo :: acc else acc)
    by_cases hlo : (!F64.eq lo c0) = true <;>
      simp only [hlo, ↓reduceIte, Bool.false_eq_true, List.length_cons] at this ⊢ <;> omega

theorem fsumStep_inv {na : NaNPick} {st st' : FsumSt} {k : Nat} (h : CapInv st k) (x : F64)
    (hs : fsumStep na st x = .ok st') : CapInv st' (k + 1) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hl := fsumInner_len st.p x []
  simp only [List.length_nil, Nat.add_zero] at hl
  unfold fsumStep at hs
  generalize fsumInner x st.p [] = r at hs hl
  obtain ⟨x', ps⟩ := r
  try simp only at hs hl
  split at hs
  · split at hs
    · split at hs
      · cases hs
      · cases hs; simp only [CapInv, List.length_nil]; omega
    · split at hs
      · rename_i hm
        cases hR : _fsum_realloc ps.length st.m with
        | none => rw [hR] at hs; cases hs
        | some m =>
          rw [hR] at hs; cases hs
          unfold _fsum_realloc at hR
          simp only at hR
          split at hR
          · rename_i hc; cases hR
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
            simp only [CapInv, List.length_append, List.length_cons, List.length_nil]; omega
          · cases hR
      · cases hs; simp only [CapInv, List.length_append, List.length_cons, List.length_nil]; omega
  · cases hs; simp only [CapInv]; omega

theorem fsumStep_noMem {na : NaNPick} {st : FsumSt} {k : Nat} (h : CapInv st k) (hk : k < 2 ^ 59) (x : F64) :
    fsumStep na st x ≠ .error (.named "MemoryError" "math.fsum partials") := by
  obtain ⟨h1, h2, h3⟩ := h
  have hl := fsumInner_len st.p x []
  simp only [List.length_nil, Nat.add_zero] at hl
  unfold fsumStep
  generalize fsumInner x st.p [] = r at hl
  obtain ⟨x', ps⟩ := r
  try simp only at hl ⊢
  split
  · split
    · split
      · simp
      · simp
    · split
      · unfold _fsum_realloc
        have : (ps.length < st.m + st.m && st.m + st.m < (2 ^ 63 - 1) / 8) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]; constructor <;> omega
        simp [this]
      · simp
  · simp

theorem fsum_fold_noMem {na : NaNPick} : ∀ (items : List Arg) (st : FsumSt) (k : Nat), CapInv st k →
    k + items.length < 2 ^ 59 →
    (∀ a ∈ items, assignDouble a ≠ .error (.named "MemoryError" "math.fsum partials")) →
    items.foldlM (fun st item => do fsumStep na st (← assignDouble item)) st ≠
      .error (.named "MemoryError" "math.fsum partials")
  | [], st, k, _, _, _ => by simp [List.foldlM, pure, Except.pure]
  | a :: rest, st, k, h, hk, ha => by
    simp only [List.foldlM, bind, Except.bind]
    have ha0 := ha a (by simp)
    cases hA : assignDouble a with
    | error e => simp only; intro hc; cases hc; exact ha0 hA
    | ok x =>
      simp only
      cases hS : fsumStep na st x with
      | error e => simp only; intro hc; cases hc; exact fsumStep_noMem h (by simp at hk; omega) x hS
      | ok st' =>
        simp only
        exact fsum_fold_noMem rest st' (k + 1) (fsumStep_inv h x hS) (by simp at hk; omega)
          (fun b hb => ha b (by simp [hb]))

theorem fsumEnd_noMem (st : FsumSt) :
    fsumEnd st ≠ .error (.named "MemoryError" "math.fsum partials") := by
  unfold fsumEnd fsum_tail_c; intro h
  by_cases h1 : isZeroC st.special_sum = true
  · simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · generalize fsumWhile _ _ _ _ = t at h
      obtain ⟨n, hi, lo⟩ := t
      simp only at h
      split at h
      · split at h <;> cases h
      · cases h
    · cases h
  · simp only [Bool.not_eq_true] at h1
    simp only [h1, Bool.not_false, ↓reduceIte] at h
    split at h <;> cases h

theorem fsumReallocWhole_proven : FsumReallocWhole := by
  refine ⟨fun n m => ?_, fun na it hlen hitems herr => ?_⟩
  · unfold _fsum_realloc
    have e : (2 ^ 63 - 1) / 8 = 2 ^ 60 - 1 := by decide
    rw [e, show m + m = 2 * m by omega]
    by_cases h : n < 2 * m ∧ 2 * m < 2 ^ 60 - 1
    · have : (n < 2 * m && 2 * m < 2 ^ 60 - 1) = true := by simpa using h
      simp [this, h]
    · have : (n < 2 * m && 2 * m < 2 ^ 60 - 1) = false := by simpa using h
      simp [this, h]
  · have hf := fsum_fold_noMem (na := na) it.items {} 0 ⟨by simp, by simp [NUM_PARTIALS], by simp [NUM_PARTIALS]⟩
      (by omega) hitems
    unfold fsumIter; intro h
    cases hF : it.items.foldlM (fun st item => do fsumStep na st (← assignDouble item)) {} with
    | error e =>
      rw [hF] at h; simp only [bind, Except.bind] at h; cases h; exact hf hF
    | ok st =>
      rw [hF] at h
      cases hE : it.err with
      | some e =>
        simp only [bind, Except.bind, It.finish, hE] at h; cases h; exact herr hE
      | none =>
        simp only [bind, Except.bind, It.finish, hE] at h
        exact fsumEnd_noMem st h

end PyLean.MathInt
