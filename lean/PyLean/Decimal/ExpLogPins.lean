import PyLean.Decimal.ExpLogProps

/-!
Statements for `_iexp`, `_dlog10`, `_dlog`, `_dexp`, `_dpower` (`ExpLog.lean`), and value pins for
`_ilog` and `_Log10Memoize`.

Each helper gets (a) the outcome for every input: which exception, in source order, with the
`_log10_digits` cache it leaves, and that every other input returns; (b) exact values on inputs
chosen so that every loop, Taylor step and branch runs, checked against CPython 3.15.2 and
decided by the kernel; (c) where cheap, an independent property over all inputs (`exp(0) = 1`,
`ln(1) = 0`, `log10(10**n) = n`, `_dpower`'s "not exactly 1" result) or a cross-check between
helpers on concrete inputs (`_iexp(_ilog(x, M), M)` is within 40 of `x`).

The docstrings' error bounds (`_ilog` within 22 of `M*log(x/M)`, `_dexp`/`_dpower` within one
unit) are not stated: the model has no real logarithm or exponential.
-/

namespace PyLean.Decimal

open PyLean

/-- The outcome of an `MS` computation from cache `s`: the value and the cache after it. -/
def msOut {α : Type} (m : MS α) (s : List Char) : Py (α × List Char) :=
  match m.run s with
  | .ok a s' => .ok (a, s')
  | .error e _ => .error e

/-- `len(str(n))` once `str(n)` succeeds. -/
def lenC (n : Int) : Int := (numDigits n.natAbs : Int) + (if n < 0 then 1 else 0)

/-- The scope error of `pow10` (a float `10**n`, `n < 0`). -/
def pow10Scope : PyExc := .typeError "~10**n with n < 0 is a float (outside the int model)"

/-! ## Small lemmas -/

theorem lenStr_ok (n : Int) (h : numDigits n.natAbs ≤ maxStrDigits) : lenStr n = .ok (lenC n) := by
  simp [lenStr, lenC, strLimit, Nat.not_lt.2 h, bind, Except.bind, pure, Except.pure]

theorem lenStr_big (n : Int) (h : maxStrDigits < numDigits n.natAbs) :
    lenStr n = .error (.valueError limitToStrMsg) := by
  simp [lenStr, strLimit, h, bind, Except.bind]

theorem divNear_ok (a b : Int) (hb : b ≠ 0) : ∃ t, pyDivNearest a b = .ok t := by
  simp [pyDivNearest, hb]

/-- `_div_nearest(a, b)` for `b != 0` as a value. -/
def dn (a b : Int) : Int := a.fdiv b + if 2 * a.fmod b + a.fdiv b % 2 > b then 1 else 0

theorem pyDivNearest_dn (a b : Int) (hb : 0 < b) : pyDivNearest a b = .ok (dn a b) := by
  simp [pyDivNearest, dn, show b ≠ 0 by omega]

theorem pyDivNearest_pow10 (a : Int) (k : Nat) : pyDivNearest a (10 ^ k) = .ok (dn a (10 ^ k)) :=
  pyDivNearest_dn a _ (Int.pow_pos (by decide))

theorem lenStr_natAbs (f : Int) (h : numDigits f.natAbs ≤ maxStrDigits) :
    lenStr (f.natAbs : Int) = .ok (numDigits f.natAbs : Int) := by
  simp [lenStr, strLimit, Nat.not_lt.2 h, bind, Except.bind, pure, Except.pure,
    show ¬ ((f.natAbs : Int) < 0) by omega]

theorem pow10_ok (n : Int) (h : 0 ≤ n) : pow10 n = .ok (10 ^ n.toNat) := by
  simp [pow10, Int.not_lt.2 h]

theorem pow10_neg (n : Int) (h : n < 0) : pow10 n = .error pow10Scope := by
  simp [pow10, h, pow10Scope]

theorem numDigits_tenPow (n : Nat) : numDigits (10 ^ n) = n + 1 :=
  numDigits_eq (by simp) (Nat.pow_lt_pow_right (by decide) (by omega)) (by omega)

theorem natAbs_pow10 (n : Nat) : ((10 : Int) ^ n).natAbs = 10 ^ n := by
  rw [Int.natAbs_pow]; rfl

theorem tenPow_pos (n : Nat) : (0 : Int) < 10 ^ n := Int.pow_pos (by decide)

theorem foldlM_exists {α β : Type} (f : β → α → Py β) :
    ∀ (l : List α), (∀ b a, a ∈ l → ∃ c, f b a = .ok c) → ∀ b, ∃ c, l.foldlM f b = .ok c
  | [], _, b => ⟨b, rfl⟩
  | a :: l, h, b => by
    obtain ⟨c, hc⟩ := h b a (List.mem_cons_self ..)
    obtain ⟨d, hd⟩ := foldlM_exists f l (fun b a ha => h b a (List.mem_cons_of_mem _ ha)) c
    exact ⟨d, by simp only [List.foldlM_cons, hc]; exact hd⟩

theorem foldlM_fix {α β : Type} (f : β → α → Py β) (z : β) :
    ∀ (l : List α), (∀ a, a ∈ l → f z a = .ok z) → l.foldlM f z = .ok z
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.foldlM_cons, h a (List.mem_cons_self ..)]
    exact foldlM_fix f z l (fun a ha => h a (List.mem_cons_of_mem _ ha))

theorem divNear_zero (b : Int) (hb : 0 < b) : pyDivNearest 0 b = .ok 0 := by
  simp [pyDivNearest, show b ≠ 0 by omega]; omega

theorem divNear_mul (k b : Int) (hb : 0 < b) : pyDivNearest (k * b) b = .ok k := by
  simp only [pyDivNearest, show (b == 0) = false by simp; omega, Bool.false_eq_true, ↓reduceIte]
  have h1 : (k * b).fdiv b = k := by
    rw [Int.fdiv_eq_ediv_of_dvd ⟨k, Int.mul_comm k b⟩]; exact Int.mul_ediv_cancel k (by omega)
  have h2 : (k * b).fmod b = 0 := by
    rw [Int.fmod_eq_emod_of_nonneg _ (by omega)]; exact Int.mul_emod_left k b
  rw [h1, h2]
  have := Int.emod_lt_of_pos k (show (0 : Int) < 2 by decide)
  rw [if_neg (by omega)]; simp

/-! ## `_iexp` -/

/-- The term count `T = -int(-10*len(str(M))//(3*L))` of `_ilog`/`_iexp` is positive for `L > 0`. -/
theorem taylorT_pos (M L : Int) (hL : 0 < L) (hl : numDigits M.natAbs ≤ maxStrDigits) :
    ∃ T, taylorT M L = .ok T ∧ 1 ≤ T := by
  refine ⟨-((-10 * lenC M).fdiv (3 * L)), ?_, ?_⟩
  · simp [taylorT, lenStr_ok M hl, floorDiv, show 3 * L ≠ 0 by omega, bind, Except.bind, pure,
      Except.pure]
  · have hn := numDigits_pos M.natAbs
    have hc : 1 ≤ lenC M := by unfold lenC; split <;> omega
    have hd := Int.fdiv_mul_add_fmod (-10 * lenC M) (3 * L)
    have hr0 := Int.fmod_nonneg_of_pos (-10 * lenC M) (show 0 < 3 * L by omega)
    have hr1 := Int.fmod_lt_of_pos (-10 * lenC M) (show 0 < 3 * L by omega)
    generalize (-10 * lenC M).fdiv (3 * L) = q at *
    rcases Int.lt_or_le q 0 with hq | hq
    · omega
    · have : 0 ≤ q * (3 * L) := Int.mul_nonneg hq (by omega)
      omega

/-- `_iexp(x, M, L)` for every triple of ints (docstring, _pydecimal.py:5971-5974: "Given
integers x and M, M > 0, such that x/M is small in absolute value"). In source order: a negative
`L` raises `ValueError('negative shift count')` (`x<<L`), `M = 0` raises
`ZeroDivisionError('division by zero')` (`(x<<L)//M`), an `M` of more than 4300 digits the
int/str-limit `ValueError` of `len(str(M))`, `L = 0` `ZeroDivisionError` (`//(3*L)`); every other
input (any `x`, `M` of either sign) returns an int. For `x = 0`, `M > 0` the result is `M`
(`exp(0) = 1`). -/
def IexpExact : Prop :=
  ∀ x M L : Int,
    (L < 0 → pyIexp x M L = .error (.valueError "negative shift count")) ∧
    (0 ≤ L → M = 0 → pyIexp x M L = .error (.zeroDivisionError zeroDivMsg)) ∧
    (0 ≤ L → M ≠ 0 → maxStrDigits < numDigits M.natAbs →
      pyIexp x M L = .error (.valueError limitToStrMsg)) ∧
    (M ≠ 0 → numDigits M.natAbs ≤ maxStrDigits → L = 0 →
      pyIexp x M L = .error (.zeroDivisionError zeroDivMsg)) ∧
    (M ≠ 0 → numDigits M.natAbs ≤ maxStrDigits → 0 < L → ∃ r, pyIexp x M L = .ok r) ∧
    (0 < M → numDigits M.natAbs ≤ maxStrDigits → 0 < L → pyIexp 0 M L = .ok M)

theorem iexpExact_proven : IexpExact := by
  intro x M L
  refine ⟨fun hL => ?_, fun hL hM => ?_, fun hL hM hl => ?_, fun hM hl hL => ?_, fun hM hl hL => ?_,
    fun hM hl hL => ?_⟩
  · simp [pyIexp, hL, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
  · subst hM; simp [pyIexp, Int.not_lt.2 hL, floorDiv, bind, Except.bind]
  · simp [pyIexp, Int.not_lt.2 hL, floorDiv, hM, taylorT, lenStr_big M hl, bind, Except.bind, pure,
      Except.pure]
  · subst hL; simp [pyIexp, floorDiv, hM, taylorT, lenStr_ok M hl, bind, Except.bind, pure, Except.pure]
  · obtain ⟨T, hT, hT1⟩ := taylorT_pos M L hL hl
    have hM2 : ∀ n : Nat, M * 2 ^ n ≠ 0 := fun n =>
      Int.mul_ne_zero hM (Int.ne_of_gt (Int.pow_pos (by decide)))
    obtain ⟨y0, hy0⟩ := divNear_ok x T (by omega)
    simp only [pyIexp, show ¬ L < 0 by omega, ↓reduceIte, floorDiv, hM, hT, hy0, bind, Except.bind,
      pure, Except.pure]
    generalize bitLen _ = R
    obtain ⟨y1, hy1⟩ := foldlM_exists (fun y i => pyDivNearest (x * (M * 2 ^ R + y)) (M * 2 ^ R * i))
      (downFrom T) (fun b a ha => divNear_ok _ _ (Int.mul_ne_zero (hM2 R)
        (Int.ne_of_gt (downFrom_pos T a ha)))) y0
    obtain ⟨y2, hy2⟩ := foldlM_exists (fun y (k : Nat) => pyDivNearest (y * (y + M * 2 ^ (k + 2))) (M * 2 ^ (k + 2)))
      (List.range R).reverse (fun b a _ => divNear_ok _ _ (hM2 (a + 2))) y1
    simp only [hy1, hy2]; exact ⟨_, rfl⟩
  · obtain ⟨T, hT, hT1⟩ := taylorT_pos M L hL hl
    have hM2 : ∀ n : Nat, 0 < M * 2 ^ n := fun n => Int.mul_pos hM (Int.pow_pos (by decide))
    simp only [pyIexp, show ¬ L < 0 by omega, ↓reduceIte, floorDiv, show M ≠ 0 by omega, hT,
      divNear_zero T (by omega), Int.zero_mul, Int.zero_fdiv, bind, Except.bind, pure, Except.pure]
    rw [foldlM_fix _ 0 _ (fun a ha => by
      exact divNear_zero _ (Int.mul_pos (hM2 _) (downFrom_pos T a ha)))]
    simp only [show bitLen (Int.natAbs 0) = 0 from rfl, List.range_zero, List.reverse_nil,
      List.foldlM_nil]
    simp [pure, Except.pure]


/-! ## `_dlog10` -/

/-- `f = e+l - (e+l >= 1)`, `l = len(str(c))`. -/
def fOf (c e : Int) : Int := e + lenC c - (if e + lenC c ≥ 1 then 1 else 0)

theorem dlogF_ok (c e : Int) (h : numDigits c.natAbs ≤ maxStrDigits) : dlogF c e = .ok (fOf c e) := by
  simp [dlogF, fOf, lenStr_ok c h, bind, Except.bind, pure, Except.pure]

theorem dlogF_big (c e : Int) (h : maxStrDigits < numDigits c.natAbs) :
    dlogF c e = .error (.valueError limitToStrMsg) := by
  simp [dlogF, lenStr_big c h, bind, Except.bind]

theorem pow_le_of_digits (c : Int) (hc : 0 < c) (j : Nat) (hj : j + 1 ≤ numDigits c.natAbs) :
    (10 : Int) ^ j ≤ c := by
  have h := pow_numDigits_le (n := c.natAbs) (by omega)
  have h2 : 10 ^ j ≤ 10 ^ (numDigits c.natAbs - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h3 : ((10 ^ j : Nat) : Int) ≤ (c.natAbs : Int) := by exact_mod_cast Nat.le_trans h2 h
  rw [Int.natAbs_of_nonneg (by omega)] at h3
  simpa [Int.natCast_pow] using h3

theorem divNear_pos (a b : Int) (hb : 0 < b) (h : b ≤ a) : ∃ t, pyDivNearest a b = .ok t ∧ 0 < t := by
  obtain ⟨t, ht, hn⟩ := div_ok a b hb
  refine ⟨t, ht, ?_⟩
  obtain ⟨h1, h2⟩ := ne_bounds hb hn
  rcases Int.lt_or_le 0 t with h0 | h0
  · exact h0
  · have : t * b ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg h0 (by omega)
    omega

/-- `c *= 10**k` or `c = _div_nearest(c, 10**-k)`: an int, non-positive for `c <= 0`, positive
for `c > 0` when `10**-k` has at most as many digits as `c`. -/
theorem dlogScale_facts (c k : Int) : ∃ c', dlogScale c k = .ok c' ∧ (c ≤ 0 → c' ≤ 0) ∧
    (0 < c → -k + 1 ≤ numDigits c.natAbs → 0 < c') := by
  unfold dlogScale
  by_cases hk : k ≥ 0
  · refine ⟨_, by rw [if_pos hk], fun h => ?_, fun h _ => Int.mul_pos h (tenPow_pos _)⟩
    exact Int.mul_nonpos_of_nonpos_of_nonneg h (Int.le_of_lt (tenPow_pos _))
  · rw [if_neg hk]
    obtain ⟨t, ht, hn⟩ := div_ok c (10 ^ (-k).toNat) (tenPow_pos _)
    refine ⟨t, ht, fun h => ne_nonpos (tenPow_pos _) hn h, fun h hd => ?_⟩
    obtain ⟨t', ht', hp⟩ := divNear_pos c (10 ^ (-k).toNat) (tenPow_pos _)
      (pow_le_of_digits c h _ (by omega))
    rw [ht] at ht'; cases ht'; exact hp

theorem ilog_ok (x M : Int) (hM : 0 < M) (hx : 0 < x) (hl : numDigits M.natAbs ≤ maxStrDigits) :
    ∃ r, pyIlog x M = .ok r := (ilogExact_proven x M 8).2.2.2.2.2.2.1 hM hx hl (by decide)

theorem ilog_bad (x M : Int) (hM : 0 < M) (hx : x ≤ 0) : pyIlog x M = .error (.valueError sqrtMsg) :=
  (ilogExact_proven x M 8).2.2.1 hM hx (by decide)

theorem ilog_big (x M : Int) (hM : 0 < M) (hx : 0 < x) (hl : maxStrDigits < numDigits M.natAbs) :
    pyIlog x M = .error (.valueError limitToStrMsg) := (ilogExact_proven x M 8).2.2.2.2.1 hM hx hl

theorem digits_pow10_iff (p : Int) (hp : 0 ≤ p) :
    numDigits ((10 : Int) ^ p.toNat).natAbs ≤ maxStrDigits ↔ p < 4300 := by
  rw [natAbs_pow10, numDigits_tenPow]; simp [maxStrDigits]; omega

/-- `_dlog10(c, e, p)` for every triple of ints and every `_log10_digits` cache `st` (docstring,
_pydecimal.py:5856-5858: "c > 0, p >= 0"). With `P = p + 2`: a `c` of more than 4300 digits
raises the int/str-limit `ValueError` of `len(str(c))`; for `P <= 0` the result is an int and the
cache is not read; for `P > 0` a `c <= 0` raises `_sqrt_nearest`'s `ValueError` (inside
`_ilog`), a `P >= 4300` the int/str-limit `ValueError` of `_ilog`'s `len(str(M))`; otherwise
`_log10_digits(P)` is called next, after `_ilog`: its exception propagates with the cache it
leaves, a zero result raises `ZeroDivisionError`, any other returns an int with that cache. -/
def Dlog10Exact : Prop :=
  ∀ (c e p0 : Int) (st : List Char),
    (maxStrDigits < numDigits c.natAbs → (pyDlog10 c e p0).run st = .error (.valueError limitToStrMsg) st) ∧
    (numDigits c.natAbs ≤ maxStrDigits → p0 + 2 ≤ 0 → ∃ r, (pyDlog10 c e p0).run st = .ok r st) ∧
    (numDigits c.natAbs ≤ maxStrDigits → 0 < p0 + 2 → c ≤ 0 →
      (pyDlog10 c e p0).run st = .error (.valueError sqrtMsg) st) ∧
    (numDigits c.natAbs ≤ maxStrDigits → 0 < p0 + 2 → 0 < c → 4300 ≤ p0 + 2 →
      (pyDlog10 c e p0).run st = .error (.valueError limitToStrMsg) st) ∧
    (numDigits c.natAbs ≤ maxStrDigits → 0 < p0 + 2 → 0 < c → p0 + 2 < 4300 →
      (∀ x s', (getdigits (p0 + 2)).run st = .error x s' → (pyDlog10 c e p0).run st = .error x s') ∧
      (∀ s', (getdigits (p0 + 2)).run st = .ok 0 s' →
        (pyDlog10 c e p0).run st = .error (.zeroDivisionError zeroDivMsg) s') ∧
      (∀ lg s', (getdigits (p0 + 2)).run st = .ok lg s' → lg ≠ 0 →
        ∃ r, (pyDlog10 c e p0).run st = .ok r s'))

theorem dlog10Exact_proven : Dlog10Exact := by
  intro c e p0 st
  refine ⟨fun hc => ?_, fun hc hp => ?_, fun hc hp hc0 => ?_, fun hc hp hc0 hP => ?_,
    fun hc hp hc0 hP => ?_⟩
  · simp [pyDlog10, dlogF_big c e hc, liftMS, EStateM.run, bind, EStateM.bind]
  · obtain ⟨t, ht⟩ := divNear_ok (fOf c e) (10 ^ (-(p0 + 2)).toNat) (Int.ne_of_gt (tenPow_pos _))
    obtain ⟨u, hu⟩ := divNear_ok t 100 (by decide)
    refine ⟨u, ?_⟩
    simp [pyDlog10, dlogF_ok c e hc, show ¬ (0 < p0 + 2) by omega, ht, hu, liftMS, EStateM.run, bind,
      EStateM.bind, pure, EStateM.pure]
  · obtain ⟨c', hs, hn, -⟩ := dlogScale_facts c (e + (p0 + 2) - fOf c e)
    simp [pyDlog10, dlogF_ok c e hc, hp, hs, ilog_bad c' _ (tenPow_pos _) (hn hc0), liftMS, EStateM.run,
      bind, EStateM.bind]
  · obtain ⟨c', hs, -, hpos⟩ := dlogScale_facts c (e + (p0 + 2) - fOf c e)
    have hc' : 0 < c' := hpos hc0 (by
      have : lenC c = numDigits c.natAbs := by simp [lenC, Int.not_lt.2 (Int.le_of_lt hc0)]
      unfold fOf; rw [this]; split <;> omega)
    have hb : maxStrDigits < numDigits ((10 : Int) ^ (p0 + 2).toNat).natAbs := by
      have := digits_pow10_iff (p0 + 2) (by omega); omega
    simp [pyDlog10, dlogF_ok c e hc, hp, hs, ilog_big c' _ (tenPow_pos _) hc' hb, liftMS, EStateM.run,
      bind, EStateM.bind]
  · obtain ⟨c', hs, -, hpos⟩ := dlogScale_facts c (e + (p0 + 2) - fOf c e)
    have hc' : 0 < c' := hpos hc0 (by
      have : lenC c = numDigits c.natAbs := by simp [lenC, Int.not_lt.2 (Int.le_of_lt hc0)]
      unfold fOf; rw [this]; split <;> omega)
    obtain ⟨r, hr⟩ := ilog_ok c' (10 ^ (p0 + 2).toNat) (tenPow_pos _) hc'
      ((digits_pow10_iff (p0 + 2) (by omega)).2 hP)
    refine ⟨fun x s' hg => ?_, fun s' hg => ?_, fun lg s' hg hlg => ?_⟩
    · simp only [EStateM.run] at hg
      simp [pyDlog10, dlogF_ok c e hc, hp, hs, hr, hg, liftMS, EStateM.run, bind, EStateM.bind]
    · simp only [EStateM.run] at hg
      simp [pyDlog10, dlogF_ok c e hc, hp, hs, hr, hg, liftMS, EStateM.run, bind, EStateM.bind,
        pyDivNearest, zeroDivMsg]
    · simp only [EStateM.run] at hg
      obtain ⟨a, ha⟩ := divNear_ok (r * 10 ^ (p0 + 2).toNat) lg hlg
      obtain ⟨u, hu⟩ := divNear_ok (fOf c e * 10 ^ (p0 + 2).toNat + a) 100 (by decide)
      refine ⟨u, ?_⟩
      simp [pyDlog10, dlogF_ok c e hc, hp, hs, hr, hg, ha, hu, liftMS, EStateM.run, bind, EStateM.bind,
        pure, EStateM.pure]


/-! ## `_dlog` -/

theorem lenC_pos (c : Int) (hc : 0 < c) : lenC c = numDigits c.natAbs := by
  simp [lenC, Int.not_lt.2 (Int.le_of_lt hc)]

theorem dlogD_nonpos (c e p f : Int) (hp : p ≤ 0) : dlogD c e p f = .ok 0 := by
  simp [dlogD, show ¬ (0 < p) by omega, pure, Except.pure]

theorem getdigits_neg (q : Int) (st : List Char) (hq : q < 0) :
    (getdigits q).run st = .error (.valueError "p should be nonnegative") st :=
  (getdigitsExact_proven st q).1 hq

/-- `_dlog(c, e, p)` for every triple of ints and every cache `st` (docstring,
_pydecimal.py:5890-5892: "c > 0"). With `P = p + 2`, `f = e+l - (e+l >= 1)` and
`extra = len(str(abs(f)))-1`: a `c` of more than 4300 digits raises the int/str-limit
`ValueError`; for `P > 0`, `c <= 0` raises `_sqrt_nearest`'s `ValueError` and `P >= 4300` the
int/str-limit `ValueError` of `_ilog` (`log_d` comes first); then `f = 0` returns an int without
reading the cache, an `f` of more than 4300 digits raises the int/str-limit `ValueError`,
`P + extra < 0` returns an int without reading the cache, and otherwise `_log10_digits(P+extra)`
is called: its exception propagates with its cache, else an int is returned with its cache. -/
def DlogExact : Prop :=
  ∀ (c e p0 : Int) (st : List Char),
    (maxStrDigits < numDigits c.natAbs → (pyDlog c e p0).run st = .error (.valueError limitToStrMsg) st) ∧
    (numDigits c.natAbs ≤ maxStrDigits → 0 < p0 + 2 → c ≤ 0 →
      (pyDlog c e p0).run st = .error (.valueError sqrtMsg) st) ∧
    (numDigits c.natAbs ≤ maxStrDigits → 0 < p0 + 2 → 0 < c → 4300 ≤ p0 + 2 →
      (pyDlog c e p0).run st = .error (.valueError limitToStrMsg) st) ∧
    (numDigits c.natAbs ≤ maxStrDigits → (p0 + 2 ≤ 0 ∨ (0 < c ∧ p0 + 2 < 4300)) →
      (fOf c e = 0 → ∃ r, (pyDlog c e p0).run st = .ok r st) ∧
      (fOf c e ≠ 0 → maxStrDigits < numDigits (fOf c e).natAbs →
        (pyDlog c e p0).run st = .error (.valueError limitToStrMsg) st) ∧
      (fOf c e ≠ 0 → numDigits (fOf c e).natAbs ≤ maxStrDigits →
        p0 + 2 + ((numDigits (fOf c e).natAbs : Int) - 1) < 0 → ∃ r, (pyDlog c e p0).run st = .ok r st) ∧
      (fOf c e ≠ 0 → numDigits (fOf c e).natAbs ≤ maxStrDigits →
        0 ≤ p0 + 2 + ((numDigits (fOf c e).natAbs : Int) - 1) →
        (∀ x s', (getdigits (p0 + 2 + ((numDigits (fOf c e).natAbs : Int) - 1))).run st = .error x s' →
          (pyDlog c e p0).run st = .error x s') ∧
        (∀ d s', (getdigits (p0 + 2 + ((numDigits (fOf c e).natAbs : Int) - 1))).run st = .ok d s' →
          ∃ r, (pyDlog c e p0).run st = .ok r s')))

theorem dlogExact_proven : DlogExact := by
  intro c e p0 st
  refine ⟨fun hc => ?_, fun hc hp hc0 => ?_, fun hc hp hc0 hP => ?_, fun hc hgood => ?_⟩
  · simp [pyDlog, dlogF_big c e hc, liftMS, EStateM.run, bind, EStateM.bind]
  · obtain ⟨c', hs, hn, -⟩ := dlogScale_facts c (e + (p0 + 2) - fOf c e)
    simp [pyDlog, dlogF_ok c e hc, dlogD, hp, hs, ilog_bad c' _ (tenPow_pos _) (hn hc0), liftMS,
      EStateM.run, bind, EStateM.bind, Except.bind]
  · obtain ⟨c', hs, -, hpos⟩ := dlogScale_facts c (e + (p0 + 2) - fOf c e)
    have hc' : 0 < c' := hpos hc0 (by unfold fOf; rw [lenC_pos c hc0]; split <;> omega)
    have hb : maxStrDigits < numDigits ((10 : Int) ^ (p0 + 2).toNat).natAbs := by
      have := digits_pow10_iff (p0 + 2) (by omega); omega
    simp [pyDlog, dlogF_ok c e hc, dlogD, hp, hs, ilog_big c' _ (tenPow_pos _) hc' hb, liftMS,
      EStateM.run, bind, EStateM.bind, Except.bind]
  · obtain ⟨D, hD⟩ : ∃ D, dlogD c e (p0 + 2) (fOf c e) = .ok D := by
      rcases hgood with h | ⟨hc0, hP⟩
      · exact ⟨0, dlogD_nonpos _ _ _ _ h⟩
      · by_cases hp : 0 < p0 + 2
        · obtain ⟨c', hs, -, hpos⟩ := dlogScale_facts c (e + (p0 + 2) - fOf c e)
          have hc' : 0 < c' := hpos hc0 (by unfold fOf; rw [lenC_pos c hc0]; split <;> omega)
          obtain ⟨r, hr⟩ := ilog_ok c' (10 ^ (p0 + 2).toNat) (tenPow_pos _) hc'
            ((digits_pow10_iff (p0 + 2) (by omega)).2 hP)
          exact ⟨r, by simp [dlogD, hp, hs, hr, bind, Except.bind]⟩
        · exact ⟨0, dlogD_nonpos _ _ _ _ (by omega)⟩
    have hF := dlogF_ok c e hc
    generalize fOf c e = f at *
    refine ⟨fun hf => ?_, fun hf hb => ?_, fun hf hl hneg => ?_, fun hf hl hpos => ⟨fun x s' hg => ?_,
      fun d s' hg => ?_⟩⟩
    · obtain ⟨u, hu⟩ := divNear_ok D 100 (by decide)
      subst hf
      refine ⟨u, ?_⟩
      simp [pyDlog, hF, hD, hu, liftMS, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]
    · simp [pyDlog, hF, hD, hf, lenStr_big _ (show maxStrDigits < numDigits (f.natAbs : Int).natAbs by simpa using hb),
        liftMS, EStateM.run, bind, EStateM.bind]
    · simp [pyDlog, hF, hD, hf, lenStr_natAbs f hl,
        show ¬ (0 ≤ p0 + 2 + ((numDigits f.natAbs : Int) - 1)) by omega, pyDivNearest_dn _ 100 (by decide),
        liftMS, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]
    · simp only [EStateM.run] at hg
      simp [pyDlog, hF, hD, hf, lenStr_natAbs f hl, hpos, hg, liftMS, EStateM.run, bind, EStateM.bind]
    · simp only [EStateM.run] at hg
      simp [pyDlog, hF, hD, hf, lenStr_natAbs f hl, hpos, hg, pyDivNearest_pow10,
        pyDivNearest_dn _ 100 (by decide), liftMS, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]

/-- `ln(1) = 0`: `_dlog(10**n, -n, p)` is `0` for every `n >= 0` and every `p` (with
`p + 2 < 4300` and `10**n` of at most 4300 digits, where `str()` succeeds), and the cache is not
read (`f = 0`, and `_ilog(M, M) = 0`). Independent of the docstring's error bound, whose
assumption "not exactly 1" this input breaks on purpose. -/
def DlogOne : Prop :=
  ∀ (n : Nat) (p0 : Int) (st : List Char), n + 1 ≤ maxStrDigits → p0 + 2 < 4300 →
    (pyDlog (10 ^ n) (-(n : Int)) p0).run st = .ok 0 st

theorem dlogOne_proven : DlogOne := by
  intro n p0 st hn hP
  have hc : numDigits ((10 : Int) ^ n).natAbs ≤ maxStrDigits := by rw [natAbs_pow10, numDigits_tenPow]; omega
  have hl : lenC ((10 : Int) ^ n) = n + 1 := by
    rw [lenC_pos _ (tenPow_pos n), natAbs_pow10, numDigits_tenPow]; simp
  have hf : fOf (10 ^ n) (-(n : Int)) = 0 := by unfold fOf; rw [hl]; simp; omega
  have hD : dlogD (10 ^ n) (-(n : Int)) (p0 + 2) 0 = .ok 0 := by
    by_cases hp : 0 < p0 + 2
    · have hM : (0 : Int) < 10 ^ (p0 + 2).toNat := tenPow_pos _
      have hs : dlogScale (10 ^ n) (-(n : Int) + (p0 + 2)) = .ok (10 ^ (p0 + 2).toNat) := by
        unfold dlogScale
        by_cases hk : -(n : Int) + (p0 + 2) ≥ 0
        · rw [if_pos hk, ← Int.pow_add]; congr 3; omega
        · rw [if_neg hk]
          have : (10 : Int) ^ n = 10 ^ (p0 + 2).toNat * 10 ^ (-(-(n : Int) + (p0 + 2))).toNat := by
            rw [← Int.pow_add]; congr 1; omega
          rw [this]; exact divNear_mul _ _ (tenPow_pos _)
      have hz := (ilogExact_proven 0 (10 ^ (p0 + 2).toNat) 8).2.2.2.2.2.2.2 hM
        ((digits_pow10_iff (p0 + 2) (by omega)).2 hP) (by decide)
      simp [dlogD, hp, hs, hz, bind, Except.bind]
    · exact dlogD_nonpos _ _ _ _ (by omega)
  simp [pyDlog, dlogF_ok _ _ hc, hf, hD, divNear_zero 100 (by decide), liftMS, EStateM.run, bind,
    EStateM.bind, pure, EStateM.pure]


/-! ## `_dexp` -/

/-- `q = p + extra` of `_dexp` (after `p += 2`), `extra = max(0, e + len(str(c)) - 1)`. -/
def dexpQ (c e p0 : Int) : Int := p0 + 2 + max 0 (e + lenC c - 1)

theorem iexp_ok (x M : Int) (hM : M ≠ 0) (hl : numDigits M.natAbs ≤ maxStrDigits) :
    ∃ r, pyIexp x M = .ok r := (iexpExact_proven x M 8).2.2.2.2.1 hM hl (by decide)

/-- The value of `_iexp(x, M)` where it returns. -/
def iexpVal (x M : Int) : Int := match pyIexp x M with
  | .ok r => r
  | .error _ => 0

theorem iexpVal_eq (x M : Int) (hM : M ≠ 0) (hl : numDigits M.natAbs ≤ maxStrDigits) :
    pyIexp x M = .ok (iexpVal x M) := by
  obtain ⟨r, hr⟩ := iexp_ok x M hM hl
  simp [iexpVal, hr]

/-- `_dexp(c, e, p)` for every triple of ints and every cache `st` (docstring,
_pydecimal.py:6008-6019 states no precondition; callers pass `p >= 1`). In source order: a `c`
of more than 4300 digits raises the int/str-limit `ValueError` (`len(str(c))`); `q < 0` raises
`ValueError('p should be nonnegative')` from `_log10_digits(q)` with the cache unchanged;
otherwise `_log10_digits(q)` runs: its exception propagates with its cache, a zero result raises
`ZeroDivisionError` (`divmod`), and then, with `P = p + 2`: `P < 0` is out of the int model
(`10**P` is a float; `pow10Scope`), `P >= 4300` raises the int/str-limit `ValueError` of
`_iexp`'s `len(str(M))`, and every other input returns a pair of ints with that cache. -/
def DexpExact : Prop :=
  ∀ (c e p0 : Int) (st : List Char),
    (maxStrDigits < numDigits c.natAbs → (pyDexp c e p0).run st = .error (.valueError limitToStrMsg) st) ∧
    (numDigits c.natAbs ≤ maxStrDigits → dexpQ c e p0 < 0 →
      (pyDexp c e p0).run st = .error (.valueError "p should be nonnegative") st) ∧
    (numDigits c.natAbs ≤ maxStrDigits → 0 ≤ dexpQ c e p0 →
      (∀ x s', (getdigits (dexpQ c e p0)).run st = .error x s' → (pyDexp c e p0).run st = .error x s') ∧
      (∀ s', (getdigits (dexpQ c e p0)).run st = .ok 0 s' →
        (pyDexp c e p0).run st = .error (.zeroDivisionError zeroDivMsg) s') ∧
      (∀ lg s', (getdigits (dexpQ c e p0)).run st = .ok lg s' → lg ≠ 0 →
        (p0 + 2 < 0 → (pyDexp c e p0).run st = .error pow10Scope s') ∧
        (0 ≤ p0 + 2 → 4300 ≤ p0 + 2 → (pyDexp c e p0).run st = .error (.valueError limitToStrMsg) s') ∧
        (0 ≤ p0 + 2 → p0 + 2 < 4300 → ∃ d f, (pyDexp c e p0).run st = .ok (d, f) s')))

theorem dexpExact_proven : DexpExact := by
  intro c e p0 st
  refine ⟨fun hc => ?_, fun hc hq => ?_, fun hc hq => ?_⟩
  · simp [pyDexp, lenStr_big c hc, liftMS, EStateM.run, bind, EStateM.bind]
  · have hg := getdigits_neg _ st hq
    unfold dexpQ at hg
    simp only [EStateM.run] at hg
    by_cases hs : e + (p0 + 2 + max 0 (e + lenC c - 1)) ≥ 0
    · simp [pyDexp, lenStr_ok c hc, hs, hg, liftMS, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]
    · simp [pyDexp, lenStr_ok c hc, hs, hg, floorDiv, Int.ne_of_gt (tenPow_pos _), liftMS, EStateM.run, bind,
        EStateM.bind, pure, EStateM.pure]
  · unfold dexpQ at *
    refine ⟨fun x s' hg => ?_, fun s' hg => ?_, fun lg s' hg hlg => ⟨fun hp => ?_, fun hp hP => ?_, fun hp hP => ?_⟩⟩
    all_goals simp only [EStateM.run] at hg
    all_goals by_cases hs : e + (p0 + 2 + max 0 (e + lenC c - 1)) ≥ 0
    all_goals simp only [pyDexp, lenStr_ok c hc, hs, ↓reduceIte, floorDiv, Int.ne_of_gt (tenPow_pos _),
      liftMS, EStateM.run, bind, EStateM.bind, pure, EStateM.pure, hg]
    all_goals simp [throw, throwThe, MonadExceptOf.throw, EStateM.throw, pyDivNearest_pow10]
    · simp [hlg, pow10_neg _ hp, liftMS, EStateM.bind]
    · simp [hlg, pow10_neg _ hp, liftMS, EStateM.bind]
    · have hb : maxStrDigits < numDigits ((10 : Int) ^ (p0 + 2).toNat).natAbs := by
        have := digits_pow10_iff (p0 + 2) hp; omega
      simp [hlg, pow10_ok _ hp, (iexpExact_proven _ _ 8).2.2.1 (by decide) (Int.ne_of_gt (tenPow_pos _)) hb, liftMS, EStateM.bind]
    · have hb : maxStrDigits < numDigits ((10 : Int) ^ (p0 + 2).toNat).natAbs := by
        have := digits_pow10_iff (p0 + 2) hp; omega
      simp [hlg, pow10_ok _ hp, (iexpExact_proven _ _ 8).2.2.1 (by decide) (Int.ne_of_gt (tenPow_pos _)) hb, liftMS, EStateM.bind]
    · simp [hlg, pow10_ok _ hp, iexpVal_eq _ _ (Int.ne_of_gt (tenPow_pos _)) ((digits_pow10_iff (p0 + 2) hp).2 hP),
        pyDivNearest_dn _ 1000 (by decide), liftMS, EStateM.bind, EStateM.pure]
    · simp [hlg, pow10_ok _ hp, iexpVal_eq _ _ (Int.ne_of_gt (tenPow_pos _)) ((digits_pow10_iff (p0 + 2) hp).2 hP),
        pyDivNearest_dn _ 1000 (by decide), liftMS, EStateM.bind, EStateM.pure]

/-- `exp(0) = 1`: for `c = 0`, every `e` and every `p >= 1` with `p + 2 < 4300`, once
`_log10_digits(q)` returns a non-zero `lg`, `_dexp(0, e, p) == (10**(p-1), 1-p)`, the cache being the
one `_log10_digits` left (the quotient and remainder are 0, `_iexp(0, M) = M` and
`_div_nearest(10**(p+2), 1000) = 10**(p-1)`). -/
def DexpZero : Prop :=
  ∀ (e p0 : Int) (st : List Char) (lg : Int) (s' : List Char), 1 ≤ p0 → p0 + 2 < 4300 →
    (getdigits (dexpQ 0 e p0)).run st = .ok lg s' → lg ≠ 0 →
    (pyDexp 0 e p0).run st = .ok (10 ^ (p0 - 1).toNat, 1 - p0) s'

theorem dexpZero_proven : DexpZero := by
  intro e p0 st lg s' hp hP hg hlg
  unfold dexpQ at hg
  simp only [EStateM.run] at hg
  have h0 : numDigits (0 : Int).natAbs ≤ maxStrDigits := by decide
  have hM := (iexpExact_proven 0 (10 ^ (p0 + 2).toNat) 8).2.2.2.2.2 (tenPow_pos _)
    ((digits_pow10_iff (p0 + 2) (by omega)).2 hP) (by decide)
  have hpow : (10 : Int) ^ (p0 + 2).toNat = 10 ^ (p0 - 1).toNat * 1000 := by
    rw [show (1000 : Int) = 10 ^ 3 by rfl, ← Int.pow_add]; congr 1; omega
  have hd : pyDivNearest (10 ^ (p0 + 2).toNat) 1000 = .ok (10 ^ (p0 - 1).toNat) := by
    rw [hpow]; exact divNear_mul _ _ (by decide)
  have hlc : lenC 0 = 1 := rfl
  simp only [hlc, Int.add_sub_cancel] at hg
  by_cases hs : e + (p0 + 2 + max 0 e) ≥ 0
  · simp [pyDexp, lenStr_ok 0 h0, hlc, hs, hg, hlg, divNear_zero _ (tenPow_pos _), pow10_ok _ (show 0 ≤ p0 + 2 by omega),
      hM, hd, liftMS, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]
    omega
  · simp [pyDexp, lenStr_ok 0 h0, hlc, hs, hg, hlg, floorDiv, Int.ne_of_gt (tenPow_pos _), divNear_zero _ (tenPow_pos _),
      pow10_ok _ (show 0 ≤ p0 + 2 by omega), hM, hd, liftMS, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]
    omega


/-! ## `_dpower` -/

/-- `pc` of `_dpower`, _pydecimal.py:6065-6069, with `b = len(str(abs(yc))) + ye`. -/
def pcOf (lxc yc ye b : Int) : Int :=
  if ye - b ≥ 0 then lxc * yc * 10 ^ (ye - b).toNat else dn (lxc * yc) (10 ^ (-(ye - b)).toNat)

/-- `_dpower(xc, xe, yc, ye, p)` for all ints and every cache `st` (docstring,
_pydecimal.py:6044-6056: "x is positive and not equal to 1, and y is nonzero"). With
`b = len(str(abs(yc))) + ye`: a `yc` of more than 4300 digits raises the int/str-limit
`ValueError`; then `_dlog(xc, xe, p+b+1)` runs first (its exception propagates with its cache, see
`DlogExact`); on its result `lxc` the product `pc` is formed; `pc == 0` returns the value just
above 1, `(10**(p-1)+1, 1-p)`, when `(len(str(xc)) + xe >= 1) == (yc > 0)`, else the value just
below 1, `(10**p-1, -p)`, without touching the cache again (for `p < 1`, resp. `p < 0`, the
`10**` is a float, outside the int model); `pc != 0` calls `_dexp(pc, -(p+1), p+1)`, whose
exception propagates with its cache, and returns `(_div_nearest(coeff, 10), exp + 1)`. -/
def DpowerExact : Prop :=
  ∀ (xc xe yc ye p : Int) (st : List Char),
    (maxStrDigits < numDigits yc.natAbs →
      (pyDpower xc xe yc ye p).run st = .error (.valueError limitToStrMsg) st) ∧
    (numDigits yc.natAbs ≤ maxStrDigits →
      (∀ x s', (pyDlog xc xe (p + ((numDigits yc.natAbs : Int) + ye) + 1)).run st = .error x s' →
        (pyDpower xc xe yc ye p).run st = .error x s') ∧
      (∀ lxc s', (pyDlog xc xe (p + ((numDigits yc.natAbs : Int) + ye) + 1)).run st = .ok lxc s' →
        pcOf lxc yc ye ((numDigits yc.natAbs : Int) + ye) = 0 →
        (decide (lenC xc + xe ≥ 1) = decide (yc > 0) →
          (1 ≤ p → (pyDpower xc xe yc ye p).run st = .ok (10 ^ (p - 1).toNat + 1, 1 - p) s') ∧
          (p < 1 → (pyDpower xc xe yc ye p).run st = .error pow10Scope s')) ∧
        (decide (lenC xc + xe ≥ 1) ≠ decide (yc > 0) →
          (0 ≤ p → (pyDpower xc xe yc ye p).run st = .ok (10 ^ p.toNat - 1, -p) s') ∧
          (p < 0 → (pyDpower xc xe yc ye p).run st = .error pow10Scope s'))) ∧
      (∀ lxc s', (pyDlog xc xe (p + ((numDigits yc.natAbs : Int) + ye) + 1)).run st = .ok lxc s' →
        pcOf lxc yc ye ((numDigits yc.natAbs : Int) + ye) ≠ 0 →
        (∀ x s'', (pyDexp (pcOf lxc yc ye ((numDigits yc.natAbs : Int) + ye)) (-(p + 1)) (p + 1)).run s' =
            .error x s'' → (pyDpower xc xe yc ye p).run st = .error x s'') ∧
        (∀ co ex s'', (pyDexp (pcOf lxc yc ye ((numDigits yc.natAbs : Int) + ye)) (-(p + 1)) (p + 1)).run s' =
            .ok (co, ex) s'' → (pyDpower xc xe yc ye p).run st = .ok (dn co 10, ex + 1) s'')))

theorem dlog_ok_digits (c e p0 : Int) (st : List Char) (r : Int) (s' : List Char)
    (h : (pyDlog c e p0).run st = .ok r s') : numDigits c.natAbs ≤ maxStrDigits := by
  rcases Nat.lt_or_ge maxStrDigits (numDigits c.natAbs) with hb | hb
  · rw [(dlogExact_proven c e p0 st).1 hb] at h; cases h
  · exact hb

theorem dpowerExact_proven : DpowerExact := by
  intro xc xe yc ye p st
  refine ⟨fun hb => ?_, fun hb => ⟨fun x s' hg => ?_, fun lxc s' hg hpc => ?_, fun lxc s' hg hpc => ?_⟩⟩
  · simp [pyDpower, lenStr_big _ (show maxStrDigits < numDigits (yc.natAbs : Int).natAbs by simpa using hb),
      liftMS, EStateM.run, bind, EStateM.bind]
  · simp only [EStateM.run] at hg
    simp [pyDpower, lenStr_natAbs yc hb, hg, liftMS, EStateM.run, bind, EStateM.bind]
  · have hx := dlog_ok_digits _ _ _ _ _ _ hg
    simp only [EStateM.run] at hg
    have hpc' : (if ye - ((numDigits yc.natAbs : Int) + ye) ≥ 0 then
        lxc * yc * 10 ^ (ye - ((numDigits yc.natAbs : Int) + ye)).toNat
        else dn (lxc * yc) (10 ^ (-(ye - ((numDigits yc.natAbs : Int) + ye))).toNat)) = 0 := hpc
    refine ⟨fun hd => ⟨fun hp => ?_, fun hp => ?_⟩, fun hd => ⟨fun hp => ?_, fun hp => ?_⟩⟩
    all_goals have hd' := hd
    all_goals simp only [ne_eq, decide_eq_decide, ge_iff_le, gt_iff_lt] at hd'
    all_goals by_cases hs : ye - ((numDigits yc.natAbs : Int) + ye) ≥ 0
    all_goals simp only [hs, ↓reduceIte] at hpc'
    all_goals simp only [ge_iff_le, Int.sub_nonneg] at hs
    all_goals simp [pyDpower, lenStr_natAbs yc hb, hg, hs, hpc', pyDivNearest_pow10, lenStr_ok xc hx, hd',
      liftMS, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]
    all_goals first
      | simp [pow10_ok _ (show 0 ≤ p - 1 by omega), liftMS, EStateM.bind, EStateM.pure]
      | simp [pow10_ok _ (show 0 ≤ p by omega), liftMS, EStateM.bind, EStateM.pure]
      | simp [pow10_neg _ (show p - 1 < 0 by omega), liftMS, EStateM.bind, EStateM.pure]
      | simp [pow10_neg _ (show p < 0 by omega), liftMS, EStateM.bind, EStateM.pure]
  · simp only [EStateM.run] at hg
    have hpc' : (if ye - ((numDigits yc.natAbs : Int) + ye) ≥ 0 then
        lxc * yc * 10 ^ (ye - ((numDigits yc.natAbs : Int) + ye)).toNat
        else dn (lxc * yc) (10 ^ (-(ye - ((numDigits yc.natAbs : Int) + ye))).toNat)) ≠ 0 := hpc
    unfold pcOf
    refine ⟨fun x s'' hd => ?_, fun co ex s'' hd => ?_⟩
    all_goals simp only [EStateM.run] at hd
    all_goals by_cases hs : ye - ((numDigits yc.natAbs : Int) + ye) ≥ 0
    all_goals simp only [hs, ↓reduceIte] at hpc' hd
    all_goals simp only [ge_iff_le, Int.sub_nonneg] at hs
    all_goals simp [pyDpower, lenStr_natAbs yc hb, hg, hs, hpc', hd, pyDivNearest_pow10,
      pyDivNearest_dn _ 10 (by decide), liftMS, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]

/-! ## Value pins (CPython 3.15.2) -/

/-- Exact values of `_ilog` on 3.15.2, chosen so that every part of the body runs: `x > M`
(`ln 2`), `x < M` (negative `y`, `ln 0.5`), `x/M` just under 10 (many reductions), `x = M+1`
(no reduction), `L = 2` (the `R > L` arm of the loop condition), a small `M = 7`, and `x < M` by a
factor 3. Plus an independent cross-check: `_iexp(_ilog(x, M), M)` is within 40 of `x` for each
`M = 10**20` input (`exp(log x) = x`; observed differences 0, 0, -33, 0). -/
def IlogValues : Prop :=
  pyIlog 200000000000000000000 100000000000000000000 8 = .ok 69314718055994530942 ∧
  pyIlog 50000000000000000000 100000000000000000000 8 = .ok (-69314718055994530944 : Int) ∧
  pyIlog 999999999999999999999 100000000000000000000 8 = .ok 230258509299404568399 ∧
  pyIlog 100000000000000000001 100000000000000000000 8 = .ok 1 ∧
  pyIlog 300000000000000000000 100000000000000000000 2 = .ok 109861228866810969139 ∧
  pyIlog 13 7 8 = .ok 5 ∧
  pyIlog 100000000000000000000 300000000000000000000 8 = .ok (-329583686600432907418 : Int) ∧
  ([2 * 10 ^ 20, 5 * 10 ^ 19, 10 ^ 21 - 1, 10 ^ 20 + 1].all fun (x : Int) =>
    match pyIlog x (10 ^ 20) with
    | .ok r => match pyIexp r (10 ^ 20) with
      | .ok t => decide ((t - x).natAbs ≤ 40)
      | .error _ => false
    | .error _ => false) = true

theorem ilogValues_proven : IlogValues := by unfold IlogValues; and_intros <;> decide +kernel

/-- Exact values of `_iexp` on 3.15.2: `e`, `1/e`, `exp(2.3)` (the docstring's upper range), a
tiny `x = 1` (no expansion), a small negative `x`, a small `M = 7`, and `L = 3`. Plus the
independent identity `exp(a) * exp(b) = exp(a+b)` within 30 units on `M = 10**20` (observed -17,
0, 22). -/
def IexpValues : Prop :=
  pyIexp 100000000000000000000 100000000000000000000 8 = .ok 271828182845904523535 ∧
  pyIexp (-100000000000000000000 : Int) 100000000000000000000 8 = .ok 36787944117144232160 ∧
  pyIexp 230000000000000000000 100000000000000000000 8 = .ok 997418245481472074008 ∧
  pyIexp 1 100000000000000000000 8 = .ok 100000000000000000001 ∧
  pyIexp (-100000000000000000 : Int) 100000000000000000000 8 = .ok 99900049983337499167 ∧
  pyIexp 5 7 8 = .ok 13 ∧
  pyIexp 100000000000000000000 100000000000000000000 3 = .ok 271828182845904523535 ∧
  ([((10 : Int) ^ 20, (10 : Int) ^ 20), (10 ^ 20, -10 ^ 20), (23 * 10 ^ 19, -10 ^ 17)].all fun ab =>
    match pyIexp ab.1 (10 ^ 20), pyIexp ab.2 (10 ^ 20), pyIexp (ab.1 + ab.2) (10 ^ 20) with
    | .ok u, .ok v, .ok w => decide ((u * v / 10 ^ 20 - w).natAbs ≤ 30)
    | _, _, _ => false) = true

theorem iexpValues_proven : IexpValues := by unfold IexpValues; and_intros <;> decide +kernel

/-- `_dlog10` on 3.15.2 from a new instance's cache: `log10(2)`, a value below 1 (`f < 0`), a
large `c` with `k < 0`, the `p <= 0` arm twice, `p = 50`, which extends the cache (the
cache after it is pinned), and `c = 123456789987654321987654321` at `p = 5` (`k = -19`, the dropped
digits round `c` up: a floor at :5877 gives 2609151). -/
def Dlog10Values : Prop :=
  msOut (pyDlog10 2 0 20) log10Init = .ok (30102999566398119521, log10Init) ∧
  msOut (pyDlog10 5 (-3 : Int) 10) log10Init = .ok ((-23010299957 : Int), log10Init) ∧
  msOut (pyDlog10 123456789 5 15) log10Init = .ok (13091514977169270, log10Init) ∧
  msOut (pyDlog10 7 2 (-2 : Int)) log10Init = .ok (0, log10Init) ∧
  msOut (pyDlog10 99 100 (-3 : Int)) log10Init = .ok (0, log10Init) ∧
  msOut (pyDlog10 3 0 50) log10Init = .ok (47712125471966243729502790325511530920012886419070, "230258509299404568401799145468436420760110148862877297".toList) ∧
  msOut (pyDlog10 123456789987654321987654321 0 5) log10Init = .ok (2609152, log10Init)

theorem dlog10Values_proven : Dlog10Values := by unfold Dlog10Values; and_intros <;> decide +kernel

/-- `_dlog` on 3.15.2 from a new instance's cache: `ln 2`, `ln 0.3` (`f = 0`, below 1), `ln 10**30`
(`f = 30`, `extra = 1`), the `p <= 0` arm, `p + extra >= 0` with `f = -39`, `p = 50`, a large
`f = 961368` (`extra = 6`) `p + extra < 0` (`f = -3999`, `p = -4`), and `61436055491008265073e-36` at `p = 5` (`k < 0`, `c` rounded
up: a floor at :5910 gives -3732854). -/
def DlogValues : Prop :=
  msOut (pyDlog 2 0 20) log10Init = .ok (69314718055994530942, log10Init) ∧
  msOut (pyDlog 3 (-1 : Int) 15) log10Init = .ok ((-1203972804325936 : Int), log10Init) ∧
  msOut (pyDlog 1000000000000000000000000000000 0 10) log10Init = .ok (690775527898, log10Init) ∧
  msOut (pyDlog 7 2 (-2 : Int)) log10Init = .ok (0, log10Init) ∧
  msOut (pyDlog 5 (-40 : Int) (-1 : Int)) log10Init = .ok ((-9 : Int), log10Init) ∧
  msOut (pyDlog 3 0 50) log10Init = .ok (109861228866810969139524523692252570464749055782275, log10Init) ∧
  msOut (pyDlog 33 961367 15) log10Init = .ok (2213632819603968183587, log10Init) ∧
  msOut (pyDlog 5 (-4000 : Int) (-6 : Int)) log10Init = .ok (0, log10Init) ∧
  msOut (pyDlog 61436055491008265073 (-36 : Int) 5) log10Init = .ok ((-3732853 : Int), log10Init)

theorem dlogValues_proven : DlogValues := by unfold DlogValues; and_intros <;> decide +kernel

/-- `_dexp` on 3.15.2 from a new instance's cache: `e`, `1/e`, `exp(2.3)`, a tiny argument
(`shift < 0`), a large one (`exp(12300)`, `extra = 4`), `p = 50`, which extends the cache, and
`-95051248284724311135e-33` at `p = 10` (`shift = -18`, `cshift` floored to -96: rounding at :6034
gives (1000000000, -9)). -/
def DexpValues : Prop :=
  msOut (pyDexp 1 0 20) log10Init = .ok ((27182818284590452354, (-19 : Int)), log10Init) ∧
  msOut (pyDexp (-1 : Int) 0 20) log10Init = .ok ((36787944117144232160, (-20 : Int)), log10Init) ∧
  msOut (pyDexp 23 (-1 : Int) 15) log10Init = .ok ((997418245481472, (-14 : Int)), log10Init) ∧
  msOut (pyDexp 5 (-30 : Int) 10) log10Init = .ok ((1000000000, (-9 : Int)), log10Init) ∧
  msOut (pyDexp 123 2 12) log10Init = .ok ((663937822840, 5330), log10Init) ∧
  msOut (pyDexp 1 0 50) log10Init = .ok ((27182818284590452353602874713526624977572470937000, (-49 : Int)), "230258509299404568401799145468436420760110148862877297".toList) ∧
  msOut (pyDexp (-95051248284724311135 : Int) (-33 : Int) 10) log10Init = .ok ((10000000000, (-10 : Int)), log10Init)

theorem dexpValues_proven : DexpValues := by unfold DexpValues; and_intros <;> decide +kernel

/-- `_dpower` on 3.15.2 from a new instance's cache: `2**10`, `2**0.1`, `0.3**-2.5`, `5**3`, the
`pc == 0` arm both ways (`2**1e-40` just above 1, `2**-1e-40` just below), `1.1**700`, and
`0.99**30.8` (`pc` rounded to nearest, not floored). -/
def DpowerValues : Prop :=
  msOut (pyDpower 2 0 1 1 20) log10Init = .ok ((10240000000000000000, (-16 : Int)), log10Init) ∧
  msOut (pyDpower 2 0 1 (-1 : Int) 20) log10Init = .ok ((10717734625362931642, (-19 : Int)), log10Init) ∧
  msOut (pyDpower 3 (-1 : Int) (-25 : Int) (-1 : Int) 15) log10Init = .ok ((202860206483395, (-13 : Int)), log10Init) ∧
  msOut (pyDpower 5 0 3 0 10) log10Init = .ok ((1250000000, (-7 : Int)), log10Init) ∧
  msOut (pyDpower 2 0 1 (-40 : Int) 10) log10Init = .ok ((1000000001, (-9 : Int)), log10Init) ∧
  msOut (pyDpower 2 0 (-1 : Int) (-40 : Int) 10) log10Init = .ok ((9999999999, (-10 : Int)), log10Init) ∧
  msOut (pyDpower 11 (-1 : Int) 7 2 12) log10Init = .ok ((943799212767, 17), log10Init) ∧
  msOut (pyDpower 99 (-2 : Int) 308 (-1 : Int) 13) log10Init = .ok ((7337768289968, (-13 : Int)), log10Init)

theorem dpowerValues_proven : DpowerValues := by unfold DpowerValues; and_intros <;> decide +kernel

/-- `_Log10Memoize`: the constant `__init__` stores is what the class's own recomputation
produces: the `while True` loop for `p = 46` (from an empty cache) returns digits that start with
the 47 stored ones, and for every `0 <= p <= 46`, `getdigits(p)` on an empty cache returns the
same int as on a new instance. Cache misses, with the value and the cache after them:
`getdigits(10)` on `'2302'`, `getdigits(60)` on a new instance (the old cache stays a prefix of
the new one), `getdigits(0)` on `''`. -/
def Log10MemoValues : Prop :=
  log10Init = "23025850929940456840179914546843642076011014886".toList ∧
  (match getdigitsLoop 46 1500 3 with
    | .ok d => log10Init.isPrefixOf d
    | .error _ => false) = true ∧
  ((List.range 47).all fun p =>
    match (getdigits (p : Int)).run log10Init, (getdigits (p : Int)).run [] with
    | .ok a _, .ok b _ => a == b
    | _, _ => false) = true ∧
  msOut (getdigits 10) "2302".toList = .ok (23025850929, "230258509299".toList) ∧
  msOut (getdigits 60) log10Init = .ok (2302585092994045684017991454684364207601101488628772976033327, "230258509299404568401799145468436420760110148862877297603332790".toList) ∧
  msOut (getdigits 0) "".toList = .ok (2, "230".toList) ∧
  log10Init.isPrefixOf "230258509299404568401799145468436420760110148862877297603332790".toList = true

theorem log10MemoValues_proven : Log10MemoValues := by unfold Log10MemoValues; and_intros <;> decide +kernel

end PyLean.Decimal
