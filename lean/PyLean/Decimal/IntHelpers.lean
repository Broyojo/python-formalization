import PyLean.Decimal.Lemmas

/-!
The integer helpers at the end of `Lib/_pydecimal.py` (:5755-6092) that `sqrt`, `exp`, `ln`,
`log10` and `**` are built on: `_decimal_lshift_exact`, `_sqrt_nearest`, `_rshift_nearest`,
`_div_nearest` and `_log10_lb`.

Python ints are `Int`. `x >> s` and `x // b` for `b > 0` are floor divisions, which Lean's
`/` on `Int` is for a positive divisor; `divmod(a, b)` for any `b` is `Int.fdiv`/`Int.fmod`.
For `b = 2**s`, `x & (b - 1)` is `x % b` (two's complement of unbounded width), and
`q & 1` is `q % 2`. `str(i)` goes through `strLimit`, which raises past 4300 digits.
-/

namespace PyLean.Decimal

open PyLean

/-! ## `_decimal_lshift_exact` -/

/-- `s.rstrip('0')`. -/
def rstripZeros (s : List Char) : List Char := (s.reverse.dropWhile (· == '0')).reverse

/-- `_decimal_lshift_exact(n, e)`, _pydecimal.py:5755-5774; `none` is `None`. -/
def pyDecimalLshiftExact (n e : Int) : Py (Option Int) :=
  if n == 0 then .ok (some 0)
  else if e ≥ 0 then .ok (some (n * 10 ^ e.toNat))
  else do
    -- str_n = str(abs(n))
    strLimit n.natAbs
    let strN := Nat.toDigits 10 n.natAbs
    -- val_n = len(str_n) - len(str_n.rstrip('0'))
    let valN : Int := strN.length - (rstripZeros strN).length
    -- return None if val_n < -e else n // 10**-e
    return if valN < -e then none else some (n / 10 ^ (-e).toNat)

/-! ## `_sqrt_nearest` -/

/-- The loop of `_sqrt_nearest`, _pydecimal.py:5786-5789: `while a != b: b, a = a, a--n//a>>1`.
`a` stays positive (`sqrtLoop_ok`), so `//` and `>>` are Lean's `/`. -/
def sqrtLoop (n : Int) : Nat → Int → Int → Py Int
  | 0, _, _ => .error .modelFuel
  | k + 1, a, b => if a != b then sqrtLoop n k ((a - (-n) / a) / 2) a else .ok a

/-- `_sqrt_nearest(n, a)`, _pydecimal.py:5776-5789, with fuel `n + a + 2`. -/
def pySqrtNearest (n a : Int) : Py Int :=
  if n ≤ 0 || a ≤ 0 then .error (.valueError "Both arguments to _sqrt_nearest should be positive.")
  else sqrtLoop n (n + a + 2).toNat a 0

/-! ## `_rshift_nearest` and `_div_nearest` -/

/-- `_rshift_nearest(x, shift)`, _pydecimal.py:5791-5797. `1 << shift` raises for a negative
shift (Objects/longobject.c, `long_lshift`: "negative shift count"). -/
def pyRshiftNearest (x shift : Int) : Py Int :=
  if shift < 0 then .error (.valueError "negative shift count")
  else
    -- b, q = 1 << shift, x >> shift
    let b : Int := 2 ^ shift.toNat
    let q := x / b
    -- return q + (2*(x & (b-1)) + (q&1) > b)
    .ok (q + if 2 * (x % b) + q % 2 > b then 1 else 0)

/-- `_div_nearest(a, b)`, _pydecimal.py:5799-5805. `divmod(a, 0)` raises
`ZeroDivisionError('division by zero')` (3.15 wording). -/
def pyDivNearest (a b : Int) : Py Int :=
  if b == 0 then .error (.zeroDivisionError "division by zero")
  else
    -- q, r = divmod(a, b)
    let q := a.fdiv b
    let r := a.fmod b
    -- return q + (2*r + (q&1) > b)
    .ok (q + if 2 * r + q % 2 > b then 1 else 0)

/-! ## `_log10_lb` -/

/-- The default `correction` dict of `_log10_lb`, _pydecimal.py:6085-6087. -/
def log10Correction (ch : Char) : Option Nat :=
  if ch = '1' then some 100 else if ch = '2' then some 70 else if ch = '3' then some 53
  else if ch = '4' then some 40 else if ch = '5' then some 31 else if ch = '6' then some 23
  else if ch = '7' then some 16 else if ch = '8' then some 10 else if ch = '9' then some 5
  else none

/-- `_log10_lb(c)`, _pydecimal.py:6085-6092, with the default `correction` (no caller passes
another). -/
def pyLog10Lb (c : Int) : Py Int :=
  if c ≤ 0 then .error (.valueError "The argument to _log10_lb should be nonnegative.")
  else do
    -- str_c = str(c)
    strLimit c.natAbs
    let strC := Nat.toDigits 10 c.natAbs
    -- return 100*len(str_c) - correction[str_c[0]]
    match log10Correction (strC.headD '0') with
    | some k => return 100 * (strC.length : Int) - k
    | none => throw (.keyError "~")

/-! ## Statements -/

/-- `t` is the integer nearest to `a / b` (`b > 0`), a tie going to the even one. -/
def NearestEven (a b t : Int) : Prop :=
  (-b < 2 * (a - t * b) ∧ 2 * (a - t * b) < b) ∨
    ((2 * (a - t * b) = b ∨ 2 * (a - t * b) = -b) ∧ t % 2 = 0)

/-- `_decimal_lshift_exact(n, e)` returns `n * 10**e` when that is an integer and `None`
otherwise (docstring, _pydecimal.py:5756-5764), for every pair of ints: `0` for `n = 0`;
`n * 10**e` for `e >= 0`; for `e < 0` the int `r` with `r * 10**-e = n` when `10**-e`
divides `n`, else `None`; except that for `n != 0`, `e < 0` and `|n|` of more than 4300
digits, `str(abs(n))` raises the int/str-limit `ValueError`. -/
def LshiftExact : Prop :=
  ∀ n e : Int,
    (n = 0 → pyDecimalLshiftExact n e = .ok (some 0)) ∧
    (n ≠ 0 → 0 ≤ e → pyDecimalLshiftExact n e = .ok (some (n * 10 ^ e.toNat))) ∧
    (n ≠ 0 → e < 0 → numDigits n.natAbs > maxStrDigits →
      pyDecimalLshiftExact n e = .error (.valueError limitToStrMsg)) ∧
    (n ≠ 0 → e < 0 → numDigits n.natAbs ≤ maxStrDigits →
      ((10 : Int) ^ (-e).toNat ∣ n → ∃ r, pyDecimalLshiftExact n e = .ok (some r) ∧
          r * 10 ^ (-e).toNat = n) ∧
      (¬ (10 : Int) ^ (-e).toNat ∣ n → pyDecimalLshiftExact n e = .ok none))

/-- `_sqrt_nearest(n, a)` is the closest integer to the square root of `n` for every pair of
positive ints, whatever the starting guess `a` (docstring, _pydecimal.py:5777-5782): the
loop stops, and its result `r` has `r*(r-1) < n <= r*(r+1)`, i.e. `(r - 1/2)**2 < n <
(r + 1/2)**2`. A non-positive argument raises `ValueError`. -/
def SqrtNearestExact : Prop :=
  ∀ n a : Int,
    ((n ≤ 0 ∨ a ≤ 0) → pySqrtNearest n a =
      .error (.valueError "Both arguments to _sqrt_nearest should be positive.")) ∧
    (0 < n → 0 < a → ∃ r, pySqrtNearest n a = .ok r ∧ r * (r - 1) < n ∧ n ≤ r * (r + 1))

/-- `_rshift_nearest(x, shift)` is the integer closest to `x / 2**shift`, ties to even, for
every int `x` (negative ones included) and nonnegative `shift` (docstring,
_pydecimal.py:5792-5794); a negative shift raises `ValueError('negative shift count')`. -/
def RshiftNearestExact : Prop :=
  ∀ x s : Int,
    (s < 0 → pyRshiftNearest x s = .error (.valueError "negative shift count")) ∧
    (0 ≤ s → ∃ t, pyRshiftNearest x s = .ok t ∧ NearestEven x (2 ^ s.toNat) t)

/-- `_div_nearest(a, b)` is the integer closest to `a / b`, ties to even, for every int `a`
and positive `b` (docstring, _pydecimal.py:5800-5802: "a and b positive integers"; a
negative `a` is fine). Outside the documented range: `b = 0` raises
`ZeroDivisionError('division by zero')`, and for `b < 0` the result is the *farther* of the
two integers around `a / b` (it is `floor(a/b)` or `floor(a/b) + 1`, at distance more than
half, a tie going to the even one): `_div_nearest(10, -5) == -1`, `_div_nearest(1, -10) == -1`. -/
def DivNearestExact : Prop :=
  ∀ a b : Int,
    (b = 0 → pyDivNearest a b = .error (.zeroDivisionError "division by zero")) ∧
    (0 < b → ∃ t, pyDivNearest a b = .ok t ∧ NearestEven a b t) ∧
    (b < 0 → ∃ t, pyDivNearest a b = .ok t ∧
      b < a - t * b ∧ a - t * b ≤ -b ∧
      ((2 * (a - t * b) < b ∨ -b < 2 * (a - t * b)) ∨
        ((2 * (a - t * b) = b ∨ 2 * (a - t * b) = -b) ∧ t % 2 = 0)))

/-- `_log10_lb(c)` is a lower bound for `100*log10(c)` (docstring, _pydecimal.py:6088): for
every positive int `c` of at most 4300 digits it is `r = floor(100*log10(c0))`, where `c0` is
`c` cut to its leading digit (`c0 = d * 10**(L-1)`, `L` digits), stated without logarithms as
`10**r <= c0**100 < 10**(r+1)`; hence `10**r <= c**100`. A `c <= 0` raises `ValueError` and a
longer `c` the int/str-limit `ValueError` of `str(c)`. -/
def Log10LbExact : Prop :=
  ∀ c : Int,
    (c ≤ 0 → pyLog10Lb c =
      .error (.valueError "The argument to _log10_lb should be nonnegative.")) ∧
    (0 < c → numDigits c.natAbs > maxStrDigits → pyLog10Lb c = .error (.valueError limitToStrMsg)) ∧
    (0 < c → numDigits c.natAbs ≤ maxStrDigits → ∃ r : Nat, pyLog10Lb c = .ok (r : Int) ∧
      let L := numDigits c.natAbs
      let c0 := c.natAbs / 10 ^ (L - 1) * 10 ^ (L - 1)
      10 ^ r ≤ c0 ^ 100 ∧ c0 ^ 100 < 10 ^ (r + 1) ∧ 10 ^ r ≤ c.natAbs ^ 100)

/-! ## Proofs: `_div_nearest`, `_rshift_nearest` -/

/-- The nearest-even step shared by both: `q + (2*r + (q&1) > b)` with `a = q*b + r`,
`0 <= r < b`. -/
theorem nearest_step (a b q r : Int) (hb : 0 < b) (hr0 : 0 ≤ r) (hrb : r < b)
    (ha : a = q * b + r) :
    NearestEven a b (q + if 2 * r + q % 2 > b then 1 else 0) := by
  have hq2 : 0 ≤ q % 2 ∧ q % 2 < 2 := ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
  unfold NearestEven
  split
  · have e : a - (q + 1) * b = r - b := by rw [ha, Int.add_mul, Int.one_mul]; omega
    rw [e]
    by_cases h : 2 * r > b
    · left; omega
    · right; refine ⟨by omega, ?_⟩
      have : q % 2 = 1 := by omega
      omega
  · have e : a - (q + 0) * b = r := by rw [ha, Int.add_zero]; omega
    rw [e]
    by_cases h : 2 * r < b
    · left; omega
    · right; refine ⟨by omega, ?_⟩
      simp only [Int.add_zero]; omega

theorem divNearestExact_proven : DivNearestExact := by
  intro a b
  refine ⟨fun h => by simp [pyDivNearest, h], fun hb => ?_, fun hb => ?_⟩
  · refine ⟨_, by simp [pyDivNearest, show b ≠ 0 by omega]; rfl, ?_⟩
    have h1 := Int.fmod_nonneg_of_pos a hb
    have h2 := Int.fmod_lt_of_pos a hb
    exact nearest_step a b _ _ hb h1 h2 (Int.fdiv_mul_add_fmod a b).symm
  · refine ⟨_, by simp [pyDivNearest, show b ≠ 0 by omega]; rfl, ?_⟩
    have hd := Int.fdiv_mul_add_fmod a b
    have hm := @Int.fmod_eq_emod a b
    have he0 := Int.emod_nonneg a (show b ≠ 0 by omega)
    have he1 := Int.emod_lt_of_pos a (show 0 < -b by omega)
    rw [Int.emod_neg] at he1
    generalize a.fdiv b = q at *
    generalize hr : a.fmod b = r at *
    have hq2 : 0 ≤ q % 2 ∧ q % 2 < 2 := ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
    have hrr : b < r ∧ r ≤ 0 := by
      split at hm
      · rename_i h
        rcases h with h | h
        · omega
        · have := Int.emod_emod_of_dvd a h
          rw [Int.emod_eq_zero_of_dvd h] at hm; omega
      · omega
    split
    · have e : a - (q + 1) * b = r - b := by rw [Int.add_mul, Int.one_mul]; omega
      rw [e]
      refine ⟨by omega, by omega, ?_⟩
      by_cases h : 2 * r = b
      · right; refine ⟨by omega, ?_⟩
        have : q % 2 = 1 := by omega
        omega
      · left; omega
    · have e : a - (q + 0) * b = r := by rw [Int.add_zero]; omega
      rw [e]
      refine ⟨by omega, by omega, ?_⟩
      by_cases h : 2 * r = b
      · right; refine ⟨by omega, ?_⟩
        simp only [Int.add_zero]; omega
      · left; omega

theorem rshiftNearestExact_proven : RshiftNearestExact := by
  intro x s
  refine ⟨fun h => by simp [pyRshiftNearest, h], fun hs => ?_⟩
  have hb : (0 : Int) < 2 ^ s.toNat := Int.pow_pos (by decide)
  refine ⟨_, by simp [pyRshiftNearest, show ¬ s < 0 by omega]; rfl, ?_⟩
  exact nearest_step x _ _ _ hb (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ hb)
    (by rw [Int.mul_comm]; exact (Int.mul_ediv_add_emod x _).symm)

/-! ## Proofs: `_sqrt_nearest` -/

/-- One Newton step `(a + ceil(n/a)) // 2`. -/
abbrev sqStep (n a : Int) : Int := (a - (-n) / a) / 2

/-- The ceiling `c = -((-n) // a)`: `a*c >= n > a*(c-1)`. -/
theorem ceil_facts (n a : Int) (ha : 0 < a) :
    n ≤ a * (-((-n) / a)) ∧ a * (-((-n) / a)) < n + a := by
  have h1 := Int.mul_ediv_add_emod (-n) a
  have h2 := Int.emod_nonneg (-n) (show a ≠ 0 by omega)
  have h3 := Int.emod_lt_of_pos (-n) ha
  rw [Int.mul_neg]
  constructor <;> omega

/-- Two positive integers with sum at most `2m+1` have product at most `m*(m+1)`. -/
theorem prod_le_of_sum (a c m : Int) (h : a + c ≤ 2 * m + 1) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    a * c ≤ m * (m + 1) := by
  have hsq : 0 ≤ (a - c) * (a - c) := by
    rcases Int.le_total 0 (a - c) with h' | h'
    · exact Int.mul_nonneg h' h'
    · exact Int.mul_nonneg_of_nonpos_of_nonpos h' h'
  have hm : 0 ≤ 2 * m + 1 := by omega
  have h2 : (a + c) * (a + c) ≤ (2 * m + 1) * (2 * m + 1) :=
    Int.mul_le_mul h h (by omega) hm
  have e1 : (a - c) * (a - c) = (a + c) * (a + c) - 4 * (a * c) := by
    simp only [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add]; rw [Int.mul_comm c a]; omega
  have e2 : (2 * m + 1) * (2 * m + 1) = 4 * (m * (m + 1)) + 1 := by
    simp only [Int.add_mul, Int.mul_add, Int.mul_one, Int.one_mul]
    rw [show 2 * m * (2 * m) = 4 * (m * m) by
      rw [Int.mul_assoc, Int.mul_left_comm m 2 m, ← Int.mul_assoc]; rfl]
    omega
  omega

/-- After any step the guess `m` has `m*(m+1) >= n`, and `m >= 1`. -/
theorem step_ge (n a : Int) (hn : 0 < n) (ha : 0 < a) :
    n ≤ sqStep n a * (sqStep n a + 1) ∧ 1 ≤ sqStep n a := by
  obtain ⟨h1, h2⟩ := ceil_facts n a ha
  generalize hc : -((-n) / a) = c at *
  have hcs : sqStep n a = (a + c) / 2 := by unfold sqStep; rw [← hc]; congr 1
  rw [hcs]
  have hc1 : 1 ≤ c := by
    rcases Int.lt_or_le c 1 with h | h
    · have : a * c ≤ a * 0 := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
    · exact h
  have hm1 : 1 ≤ (a + c) / 2 := by omega
  refine ⟨?_, hm1⟩
  rcases Int.lt_or_le ((a + c) / 2 * ((a + c) / 2 + 1)) n with h | h
  · have := prod_le_of_sum a c ((a + c) / 2) (by omega) (by omega) (by omega)
    omega
  · exact h

/-- A guess that is too large (`a*(a-1) >= n`) strictly decreases. -/
theorem step_lt (n a : Int) (ha : 0 < a) (hbig : n ≤ a * (a - 1)) : sqStep n a < a := by
  obtain ⟨h1, h2⟩ := ceil_facts n a ha
  generalize hc : -((-n) / a) = c at *
  have hcs : sqStep n a = (a + c) / 2 := by unfold sqStep; rw [← hc]; congr 1
  rw [hcs]
  have : c ≤ a - 1 := by
    rcases Int.lt_or_le (a - 1) c with h | h
    · have : a * a ≤ a * c := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      have e : a * (a - 1) = a * a - a := by rw [Int.mul_sub, Int.mul_one]
      omega
    · exact h
  omega

/-- A guess with `a*(a-1) < n <= a*(a+1)` is a fixed point. -/
theorem step_fix (n a : Int) (ha : 0 < a) (hlo : a * (a - 1) < n) (hhi : n ≤ a * (a + 1)) :
    sqStep n a = a := by
  obtain ⟨h1, h2⟩ := ceil_facts n a ha
  generalize hc : -((-n) / a) = c at *
  have hcs : sqStep n a = (a + c) / 2 := by unfold sqStep; rw [← hc]; congr 1
  rw [hcs]
  have e1 : a * (a - 1) = a * a - a := by rw [Int.mul_sub, Int.mul_one]
  have e2 : a * (a + 1) = a * a + a := by rw [Int.mul_add, Int.mul_one]
  have hlo' : a ≤ c := by
    rcases Int.lt_or_le c a with h | h
    · have : a * c ≤ a * (a - 1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
    · exact h
  have hhi' : c ≤ a + 1 := by
    rcases Int.lt_or_le (a + 1) c with h | h
    · have : a * (a + 2) ≤ a * c := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      have e3 : a * (a + 2) = a * a + 2 * a := by rw [Int.mul_add]; omega
      omega
    · exact h
  omega

/-- The loop from a state `(a, b)` with `a = sqStep b`, `b >= 1`: it ends with the nearest
integer to `sqrt n`. -/
theorem sqrtLoop_good (n : Int) (hn : 0 < n) :
    ∀ (k : Nat) (a b : Int), 1 ≤ b → a = sqStep n b → (if a = b then 0 else a.toNat) + 1 ≤ k →
      ∃ r, sqrtLoop n k a b = .ok r ∧ r * (r - 1) < n ∧ n ≤ r * (r + 1) := by
  intro k
  induction k with
  | zero => intro a b _ _ hk; split at hk <;> omega
  | succ k ih =>
    intro a b hb hab hk
    obtain ⟨hge, ha1⟩ := step_ge n b hn (by omega)
    rw [← hab] at hge ha1
    by_cases he : a = b
    · subst he
      refine ⟨a, by simp [sqrtLoop], ?_, hge⟩
      rcases Int.lt_or_le (a * (a - 1)) n with h | h
      · exact h
      · have := step_lt n a (by omega) h; omega
    · simp only [he, ↓reduceIte] at hk
      have hs : sqrtLoop n (k + 1) a b = sqrtLoop n k (sqStep n a) a := by
        simp [sqrtLoop, he]
      rw [hs]
      apply ih _ a ha1 rfl
      rcases Int.lt_or_le (a * (a - 1)) n with h | h
      · rw [step_fix n a (by omega) h hge]; simp; omega
      · have h1 := step_lt n a (by omega) h
        have h2 := (step_ge n a hn (by omega)).2
        rw [ite_eq_right_iff.mpr (by omega)]; omega

theorem sqrtNearestExact_proven : SqrtNearestExact := by
  intro n a
  refine ⟨fun h => ?_, fun hn ha => ?_⟩
  · have : (n ≤ 0 || a ≤ 0) = true := by rcases h with h | h <;> simp [h]
    simp [pySqrtNearest, this]
  · have h0 : (n ≤ 0 || a ≤ 0) = false := by simp; omega
    simp only [pySqrtNearest, h0, Bool.false_eq_true, ↓reduceIte]
    have hs : sqrtLoop n (n + a + 2).toNat a 0 = sqrtLoop n (n + a + 1).toNat (sqStep n a) a := by
      rw [show (n + a + 2).toNat = (n + a + 1).toNat + 1 by omega]
      simp [sqrtLoop, show a ≠ 0 by omega]
    rw [hs]
    apply sqrtLoop_good n hn _ _ a ha rfl
    obtain ⟨h1, h2⟩ := ceil_facts n a ha
    have hcn : -((-n) / a) ≤ n := by
      rcases Int.lt_or_le n (-((-n) / a)) with h | h
      · have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ a by omega) (show 0 ≤ -((-n) / a) - 1 by omega)
        have e : a * (-((-n) / a) - 1) = a * -((-n) / a) - a := by rw [Int.mul_sub, Int.mul_one]
        omega
      · exact h
    have : sqStep n a = (a + -((-n) / a)) / 2 := by unfold sqStep; congr 1
    split <;> omega

/-! ## Proofs: `_decimal_lshift_exact` -/

theorem rstripZeros_snoc_zero (l : List Char) : rstripZeros (l ++ ['0']) = rstripZeros l := by
  simp [rstripZeros]

theorem rstripZeros_snoc_ne (l : List Char) (c : Char) (h : c ≠ '0') :
    rstripZeros (l ++ [c]) = l ++ [c] := by
  simp [rstripZeros, List.dropWhile_cons_of_neg, h]

theorem dropWhile_len {α : Type} (p : α → Bool) : ∀ l : List α, (l.dropWhile p).length ≤ l.length
  | [] => by simp
  | a :: l => by
    have := dropWhile_len p l
    rw [List.dropWhile_cons]; split <;> simp <;> omega

theorem rstripZeros_length_le (l : List Char) : (rstripZeros l).length ≤ l.length := by
  unfold rstripZeros
  simp only [List.length_reverse]
  exact Nat.le_trans (dropWhile_len _ _) (by simp)

/-- The `'0'`s `rstrip` removes from `str(m)` count the factors of ten of `m > 0`. -/
theorem tz_iff : ∀ (m : Nat), 0 < m → ∀ k : Nat,
    (k ≤ (Nat.toDigits 10 m).length - (rstripZeros (Nat.toDigits 10 m)).length ↔ 10 ^ k ∣ m) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm k
    rw [Nat.toDigits_eq_ite (by decide)]
    by_cases h10 : m < 10
    · simp only [h10, ↓reduceIte]
      have hc : m.digitChar ≠ '0' := by rw [Ne, Nat.digitChar_eq_zero]; omega
      have : rstripZeros [m.digitChar] = [m.digitChar] := by
        simpa using rstripZeros_snoc_ne [] _ hc
      rw [this]
      constructor
      · intro hk; simp at hk; subst hk; simp
      · intro hd
        rcases k with _ | k
        · simp
        · exfalso
          have := Nat.le_of_dvd hm hd
          have : 10 ≤ 10 ^ (k + 1) := by
            rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_left 10 (Nat.pow_pos (by decide))
          omega
    · simp only [h10, ↓reduceIte]
      by_cases hz : m % 10 = 0
      · rw [hz, show (0 : Nat).digitChar = '0' from rfl, rstripZeros_snoc_zero]
        have ih' := ih (m / 10) (by omega) (by omega)
        have hle := rstripZeros_length_le (Nat.toDigits 10 (m / 10))
        simp only [List.length_append, List.length_singleton]
        rcases k with _ | k
        · simp
        · rw [show k + 1 ≤ (Nat.toDigits 10 (m / 10)).length + 1 -
              (rstripZeros (Nat.toDigits 10 (m / 10))).length ↔
              k ≤ (Nat.toDigits 10 (m / 10)).length - (rstripZeros (Nat.toDigits 10 (m / 10))).length by omega,
            ih' k, Nat.pow_succ]
          constructor
          · intro ⟨a, ha⟩; exact ⟨a, by rw [Nat.mul_right_comm, ← ha]; omega⟩
          · intro ⟨a, ha⟩
            refine ⟨a, ?_⟩
            rw [Nat.mul_right_comm] at ha
            omega
      · have hc : (m % 10).digitChar ≠ '0' := by rw [Ne, Nat.digitChar_eq_zero]; exact hz
        rw [rstripZeros_snoc_ne _ _ hc]
        simp only [Nat.sub_self, Nat.le_zero]
        constructor
        · intro hk; subst hk; simp
        · intro hd
          rcases k with _ | k
          · rfl
          · exfalso; apply hz
            exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans ⟨10 ^ k, by rw [Nat.pow_succ, Nat.mul_comm]⟩ hd)

theorem lshiftExact_proven : LshiftExact := by
  intro n e
  refine ⟨fun h => by simp [pyDecimalLshiftExact, h], fun h he => ?_, fun h he hl => ?_, fun h he hl => ?_⟩
  · simp [pyDecimalLshiftExact, h, he]
  · simp [pyDecimalLshiftExact, h, show ¬ 0 ≤ e by omega, strLimit, hl, bind, Except.bind]
  · have hm : 0 < n.natAbs := by omega
    have hiff := tz_iff n.natAbs hm (-e).toNat
    have hs : pyDecimalLshiftExact n e =
        .ok (if ((Nat.toDigits 10 n.natAbs).length : Int) - (rstripZeros (Nat.toDigits 10 n.natAbs)).length < -e
          then none else some (n / 10 ^ (-e).toNat)) := by
      simp [pyDecimalLshiftExact, h, show ¬ 0 ≤ e by omega, strLimit, Nat.not_lt.2 hl, bind, Except.bind,
        pure, Except.pure]
    have hle := rstripZeros_length_le (Nat.toDigits 10 n.natAbs)
    have hdv : (10 : Int) ^ (-e).toNat ∣ n ↔ 10 ^ (-e).toNat ∣ n.natAbs := by
      rw [show (10 : Int) ^ (-e).toNat = ((10 ^ (-e).toNat : Nat) : Int) by simp]
      exact Int.ofNat_dvd_left
    refine ⟨fun hd => ⟨n / 10 ^ (-e).toNat, ?_, Int.ediv_mul_cancel hd⟩, fun hd => ?_⟩
    · rw [hs]
      have := hiff.2 (hdv.1 hd)
      rw [if_neg (by omega)]
    · rw [hs]
      have : ¬ (-e).toNat ≤ (Nat.toDigits 10 n.natAbs).length - (rstripZeros (Nat.toDigits 10 n.natAbs)).length :=
        fun h' => hd (hdv.2 (hiff.1 h'))
      rw [if_pos (by omega)]

/-! ## Proofs: `_log10_lb` -/

theorem head_toDigits : ∀ m : Nat,
    (Nat.toDigits 10 m).headD '0' = (m / 10 ^ (numDigits m - 1)).digitChar := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h10 : m < 10
    · have h1 : numDigits m = 1 := by
        unfold numDigits; rw [Nat.toDigits_eq_ite (by decide)]; simp [h10]
      rw [Nat.toDigits_eq_ite (by decide), h1]; simp [h10]
    · have hnd : numDigits m = numDigits (m / 10) + 1 := by
        unfold numDigits; rw [Nat.toDigits_eq_ite (by decide) (n := m)]; simp [h10]
      have hne := Nat.toDigits_ne_nil (n := m / 10) (b := 10)
      rw [Nat.toDigits_eq_ite (by decide), if_neg h10, hnd]
      rw [show ((Nat.toDigits 10 (m / 10)) ++ [(m % 10).digitChar]).headD '0' =
          (Nat.toDigits 10 (m / 10)).headD '0' by
        cases hl : Nat.toDigits 10 (m / 10) with
        | nil => exact absurd hl hne
        | cons a l => rfl]
      rw [ih (m / 10) (by omega)]
      have hpos := numDigits_pos (m / 10)
      rw [show numDigits (m / 10) + 1 - 1 = (numDigits (m / 10) - 1) + 1 by omega, Nat.pow_succ,
        Nat.mul_comm, ← Nat.div_div_eq_div_mul]

/-- `floor(100*log10(d))` for a leading digit `d`, read off the default table. -/
theorem corr_table : ∀ d : Nat, 1 ≤ d → d ≤ 9 → ∃ k : Nat, log10Correction d.digitChar = some k ∧
    k ≤ 100 ∧ 10 ^ (100 - k) ≤ d ^ 100 ∧ d ^ 100 < 10 ^ (100 - k + 1) := by
  intro d h1 h9
  rcases (show d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨_, rfl, by decide, by decide, by decide⟩

theorem log10LbExact_proven : Log10LbExact := by
  intro c
  refine ⟨fun h => by simp [pyLog10Lb, h], fun h hl => ?_, fun h hl => ?_⟩
  · simp [pyLog10Lb, show ¬ c ≤ 0 by omega, strLimit, hl, bind, Except.bind]
  · have hm : c.natAbs ≠ 0 := by omega
    have hlo := pow_numDigits_le hm
    have hhi := lt_pow_numDigits c.natAbs
    have hL := numDigits_pos c.natAbs
    generalize hd : c.natAbs / 10 ^ (numDigits c.natAbs - 1) = d
    have hd1 : 1 ≤ d := by rw [← hd]; exact (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).2 (by omega)
    have hd9 : d ≤ 9 := by
      rw [← hd]
      apply Nat.le_of_lt_succ
      rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))]
      rw [show numDigits c.natAbs = (numDigits c.natAbs - 1) + 1 by omega, Nat.pow_succ] at hhi
      omega
    obtain ⟨k, hk, hk100, hlb, hub⟩ := corr_table d hd1 hd9
    refine ⟨100 * numDigits c.natAbs - k, ?_, ?_⟩
    · have hhead := head_toDigits c.natAbs
      rw [hd] at hhead
      simp only [pyLog10Lb, show ¬ c ≤ 0 by omega, ↓reduceIte, strLimit, gt_iff_lt, Nat.not_lt.2 hl,
        bind, Except.bind, hhead, hk, pure, Except.pure]
      congr 1
      have e : (Nat.toDigits 10 c.natAbs).length = numDigits c.natAbs := rfl
      omega
    · intro L c0
      have hc0 : c0 = d * 10 ^ (L - 1) := by simp only [c0, L, hd]
      have hc0le : c0 ≤ c.natAbs := by rw [hc0, ← hd]; exact Nat.div_mul_le_self _ _
      have hr : 100 * L - k = 100 * (L - 1) + (100 - k) := by simp only [L] at *; omega
      have hpow : c0 ^ 100 = d ^ 100 * 10 ^ (100 * (L - 1)) := by
        rw [hc0, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm (L - 1) 100]
      refine ⟨?_, ?_, ?_⟩
      · rw [hr, hpow, Nat.pow_add, Nat.mul_comm]
        exact Nat.mul_le_mul_right _ hlb
      · rw [hr, hpow, show 100 * (L - 1) + (100 - k) + 1 = 100 * (L - 1) + (100 - k + 1) by omega,
          Nat.pow_add, Nat.mul_comm (10 ^ (100 * (L - 1)))]
        exact Nat.mul_lt_mul_of_pos_right hub (Nat.pow_pos (by decide))
      · have h1 : 10 ^ (100 * L - k) ≤ c0 ^ 100 := by
          rw [hr, hpow, Nat.pow_add, Nat.mul_comm]
          exact Nat.mul_le_mul_right _ hlb
        exact Nat.le_trans h1 (Nat.pow_le_pow_left hc0le 100)

end PyLean.Decimal
