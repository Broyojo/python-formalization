import PyLean.Binary64.Exact
import PyLean.Binary64.OpenProps

/-!
`float_hash`, `Objects/floatobject.c:534-539`, and `_Py_HashDouble`, `Python/pyhash.c:87-130`
(CPython 3.15.2), on every double: the value against the rule of
`Doc/builtins/stdtypes.rst` ("Hashing of numeric types"), computed with exact rational
arithmetic and not with the loop.
-/

namespace PyLean.Binary64

open PyLean F64

/-! ## Arithmetic modulo `2 ** 61 - 1` -/

theorem hashModulus_eq : hashModulus = 2305843009213693951 := rfl

theorem pow61_mod : 2 ^ 61 % hashModulus = 1 := by decide

theorem pow61k_mod (k : Nat) : 2 ^ (61 * k) % hashModulus = 1 := by
  rw [Nat.pow_mul, Nat.pow_mod, pow61_mod, Nat.one_pow]; decide

/-- `2 ^ a` modulo `P` depends only on `a % 61`. -/
theorem pow_mod61 (a : Nat) : 2 ^ a % hashModulus = 2 ^ (a % 61) % hashModulus := by
  conv => lhs; rw [← Nat.div_add_mod a 61, Nat.pow_add, Nat.mul_mod, pow61k_mod]
  rw [Nat.one_mul, Nat.mod_mod]

/-- Multiplying by a power of two can be undone modulo `P`. -/
theorem cancel_pow2 {a b k : Nat} (h : a * 2 ^ k % hashModulus = b * 2 ^ k % hashModulus) :
    a % hashModulus = b % hashModulus := by
  have h1 : ∀ c, c * 2 ^ k * 2 ^ (60 * k) % hashModulus = c % hashModulus := by
    intro c
    rw [Nat.mul_assoc, ← Nat.pow_add, show k + 60 * k = 61 * k by omega, Nat.mul_mod, pow61k_mod,
      Nat.mul_one, Nat.mod_mod]
  rw [← h1 a, ← h1 b, Nat.mul_mod, h, ← Nat.mul_mod]

theorem modP_lin {a b : Nat} (c d : Nat) (h : a % hashModulus = b % hashModulus) :
    (a * c + d) % hashModulus = (b * c + d) % hashModulus := by
  rw [Nat.add_mod, Nat.mul_mod, h, ← Nat.mul_mod, ← Nat.add_mod]

theorem modP_mul {a b : Nat} (c : Nat) (h : a % hashModulus = b % hashModulus) :
    (a * c) % hashModulus = (b * c) % hashModulus := by
  have := modP_lin c 0 h
  simpa using this

/-- The rotation `((x << n) & MOD) | x >> (BITS - n)` of pyhash.c:112 and :124 is a
multiplication by `2 ^ n` modulo `P`, for `x < P`. -/
theorem hashRotate_spec {x n : Nat} (hx : x < hashModulus) (hn : n ≤ 60) :
    hashRotate x n < hashModulus ∧ hashRotate x n % hashModulus = x * 2 ^ n % hashModulus := by
  have hP := hashModulus_eq
  have hk : n + (61 - n) = 61 := by omega
  have hAB : 2 ^ n * 2 ^ (61 - n) = 2 ^ 61 := by rw [← Nat.pow_add, hk]
  have hBpos : 0 < 2 ^ (61 - n) := Nat.two_pow_pos _
  have hApos : 0 < 2 ^ n := Nat.two_pow_pos _
  have hx2 := Nat.div_add_mod x (2 ^ (61 - n))
  generalize hq : x / 2 ^ (61 - n) = q at hx2
  generalize hr : x % 2 ^ (61 - n) = r at hx2
  have hr' : r < 2 ^ (61 - n) := by rw [← hr]; exact Nat.mod_lt _ hBpos
  have hq' : q < 2 ^ n := by
    rw [← hq, Nat.div_lt_iff_lt_mul hBpos, hAB]; omega
  -- the shifted word
  have hlow : (x * 2 ^ n) % 2 ^ 64 % 2 ^ 61 = 2 ^ n * r := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 61 ∣ 2 ^ 64)]
    have e : x * 2 ^ n = 2 ^ 61 * q + 2 ^ n * r := by
      rw [← hx2, ← hAB]; grind
    rw [e, Nat.mul_add_mod]
    apply Nat.mod_eq_of_lt
    calc 2 ^ n * r < 2 ^ n * 2 ^ (61 - n) := Nat.mul_lt_mul_of_pos_left hr' hApos
      _ = 2 ^ 61 := hAB
  have hval : hashRotate x n = 2 ^ n * r + q := by
    unfold hashRotate hashBits
    rw [show hashModulus = 2 ^ 61 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, hlow]
    rw [hq]
    exact (Nat.two_pow_add_eq_or_of_lt hq' r).symm
  have hmod : hashRotate x n % hashModulus = x * 2 ^ n % hashModulus := by
    have e : x * 2 ^ n = hashModulus * q + hashRotate x n := by
      rw [hval, ← hx2]
      have : 2 ^ n * (2 ^ (61 - n) * q) = (hashModulus + 1) * q := by
        rw [← Nat.mul_assoc, hAB]; rfl
      grind
    rw [e, Nat.mul_add_mod]
  refine ⟨?_, hmod⟩
  have hle : hashRotate x n ≤ hashModulus := by
    rw [hval]
    have h1 : 2 ^ n * r ≤ 2 ^ n * (2 ^ (61 - n) - 1) := Nat.mul_le_mul_left _ (by omega)
    have h2 : 2 ^ n * (2 ^ (61 - n) - 1) = 2 ^ 61 - 2 ^ n := by
      rw [Nat.mul_sub_one, hAB]
    have h3 : 2 ^ n ≤ 2 ^ 61 := hAB ▸ Nat.le_mul_of_pos_right _ hBpos
    rw [hP]; omega
  rcases Nat.lt_or_eq_of_le hle with h | h
  · exact h
  · exfalso
    have h0 : x * 2 ^ n % hashModulus = 0 * 2 ^ n % hashModulus := by
      rw [← hmod, h, Nat.mod_self]; simp
    have := cancel_pow2 h0
    rw [Nat.mod_eq_of_lt hx, Nat.zero_mod] at this
    subst this
    have hq0 : q = 0 := by rw [← hq]; simp
    have hr0 : r = 0 := by rw [← hr]; simp
    rw [hval, hq0, hr0] at h
    rw [hP] at h; omega

/-! ## The loop -/

theorem c28_hasVal : HasVal (F64.ofBits 0x41b0000000000000) (((2 ^ 28 : Nat) : Rat)) := by
  unfold HasVal; decide +kernel

theorem hashLoop_zero (fuel : Nat) {m : F64} (hz : m.isZero = true) (e : Int) (x : Nat) :
    hashLoop fuel m e x = (e, x) := by
  cases fuel <;> simp [hashLoop, hz]

/-- One trip round the loop of pyhash.c:111-120 takes 28 more bits of the mantissa. With
the mantissa `A / 2 ^ j`, the quantity `x * 2 ^ j + A` is multiplied by `2 ^ 28` modulo `P`. -/
theorem hashLoop_step (fuel : Nat) {m : F64} (e : Int) {x A j : Nat}
    (hm : HasVal m ((A : Rat) * pw (-(j : Int)))) (hA0 : 0 < A) (hA : A < 2 ^ j) (hj : j ≤ 53)
    (hx : x < hashModulus) :
    ∃ m2 x3, HasVal m2 (((A * 2 ^ 28 % 2 ^ j : Nat) : Rat) * pw (-(j : Int))) ∧ x3 < hashModulus ∧
      (x3 * 2 ^ j + A * 2 ^ 28 % 2 ^ j) % hashModulus = (x * 2 ^ j + A) * 2 ^ 28 % hashModulus ∧
      hashLoop (fuel + 1) m e x = hashLoop fuel m2 (e - 28) x3 := by
  have hP := hashModulus_eq
  have hz : m.isZero = false := by
    rw [isZero_of_hasVal hm]
    have : (A : Rat) * pw (-(j : Int)) ≠ 0 := Rat.ne_of_gt (Rat.mul_pos (natCast_pos' hA0) (pw_pos _))
    simp [this]
  -- m1 = m * 2 ** 28
  have hv1 : (A : Rat) * pw (-(j : Int)) * ((2 ^ 28 : Nat) : Rat) =
      ((A * 2 ^ 28 : Nat) : Rat) * pw (-(j : Int)) := by
    rw [Rat.natCast_mul]; grind
  have hv1' : (A : Rat) * pw (-(j : Int)) * ((2 ^ 28 : Nat) : Rat) = (A : Rat) * pw (28 - (j : Int)) := by
    rw [show (28 : Int) - j = 28 + -(j : Int) by omega, pw_add, ← pw_natCast 28]
    have : ((28 : Nat) : Int) = 28 := rfl
    rw [this]; grind
  have hjpos : 1 ≤ j := by
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h; rw [Nat.pow_zero] at hA; omega
    · exact h
  have hA53 : A < 2 ^ 53 := Nat.lt_of_lt_of_le hA (Nat.pow_le_pow_right (by decide) hj)
  have hm1 := mul_hasVal hm c28_hasVal hA53 (by omega) (by omega) hv1'
  rw [hv1] at hm1
  generalize hm1d : F64.mul m (F64.ofBits 0x41b0000000000000) = m1 at hm1
  have ht : m1.truncInt = ((A * 2 ^ 28 / 2 ^ j : Nat) : Int) := by
    rw [truncInt_of_nonneg hm1 (grid_nonneg _ _), floor_nat_pw]
  have hY : A * 2 ^ 28 / 2 ^ j < 2 ^ 28 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos j)]
    rw [Nat.mul_comm (2 ^ 28) (2 ^ j)]
    exact Nat.mul_lt_mul_of_pos_right hA (Nat.two_pow_pos 28)
  generalize hYd : A * 2 ^ 28 / 2 ^ j = Y at ht hY
  have hyv : HasVal (F64.ofInt ((Y : Nat) : Int)) ((Y : Int) : Rat) := ofInt_hasVal (by simp; omega)
  have hsplit := nat_split (A * 2 ^ 28) j
  rw [hYd] at hsplit
  have hR : A * 2 ^ 28 % 2 ^ j < 2 ^ 53 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos j)) (Nat.pow_le_pow_right (by decide) hj)
  have hq2 : ((A * 2 ^ 28 : Nat) : Rat) * pw (-(j : Int)) - ((Y : Int) : Rat) =
      ((A * 2 ^ 28 % 2 ^ j : Nat) : Rat) * pw (-(j : Int)) := by
    rw [hsplit, Rat.intCast_natCast]; grind
  have hm2 := sub_hasVal hm1 hyv hR (by omega) (by omega) hq2
  rw [hq2] at hm2
  obtain ⟨hr1, hr2⟩ := hashRotate_spec (n := 28) hx (by decide)
  refine ⟨_, (if hashModulus ≤ hashRotate x 28 + Y then hashRotate x 28 + Y - hashModulus
      else hashRotate x 28 + Y), hm2, ?_, ?_, ?_⟩
  · rw [hP] at hr1 ⊢; split <;> omega
  · have hx3 : (if hashModulus ≤ hashRotate x 28 + Y then hashRotate x 28 + Y - hashModulus
        else hashRotate x 28 + Y) % hashModulus = (hashRotate x 28 + Y) % hashModulus := by
      split
      · rename_i h
        conv => rhs; rw [show hashRotate x 28 + Y = (hashRotate x 28 + Y - hashModulus) + hashModulus by omega]
        rw [Nat.add_mod_right]
      · rfl
    rw [modP_lin _ _ hx3]
    have hdm := Nat.div_add_mod (A * 2 ^ 28) (2 ^ j)
    rw [hYd] at hdm
    have e1 : (hashRotate x 28 + Y) * 2 ^ j + A * 2 ^ 28 % 2 ^ j =
        hashRotate x 28 * 2 ^ j + (Y * 2 ^ j + A * 2 ^ 28 % 2 ^ j) := by grind
    have e2 : (x * 2 ^ j + A) * 2 ^ 28 = x * 2 ^ 28 * 2 ^ j + (Y * 2 ^ j + A * 2 ^ 28 % 2 ^ j) := by
      grind
    rw [e1, e2]
    exact modP_lin _ _ hr2
  · simp only [hashLoop, hz, Bool.false_eq_true, ↓reduceIte, hm1d, ht, Int.toNat_natCast]

/-- The whole loop, for a mantissa `M / 2 ^ j` with `j ≤ 53`: it stops after `c` trips,
with `x * 2 ^ j ≡ M * 2 ^ (28 c)`. -/
theorem hashLoop_spec {m : F64} {M j : Nat} (hm : HasVal m ((M : Rat) * pw (-(j : Int))))
    (hM : M < 2 ^ j) (hj : j ≤ 53) (e : Int) :
    ∃ c xf : Nat, hashLoop 4 m e 0 = (e - 28 * c, xf) ∧ xf < hashModulus ∧
      xf * 2 ^ j % hashModulus = M * 2 ^ (28 * c) % hashModulus := by
  have hP := hashModulus_eq
  rcases Nat.eq_zero_or_pos M with h0 | hM0
  · subst h0
    have hz : m.isZero = true := by rw [isZero_of_hasVal hm]; simp
    exact ⟨0, 0, by rw [hashLoop_zero 4 hz]; simp, (by rw [hP]; omega : (0 : Nat) < hashModulus), by simp⟩
  obtain ⟨m2, x3, hm2, hx3, hc3, he3⟩ := hashLoop_step (x := 0) 3 e hm hM0 hM hj (by rw [hP]; omega)
  rw [he3]
  obtain ⟨A1, hA1⟩ : ∃ A1, M * 2 ^ 28 % 2 ^ j = A1 := ⟨_, rfl⟩
  rw [hA1] at hm2 hc3
  rcases Nat.eq_zero_or_pos A1 with h1 | h1
  · subst h1
    have hz : m2.isZero = true := by rw [isZero_of_hasVal hm2]; simp
    refine ⟨1, x3, by rw [hashLoop_zero 3 hz]; simp, hx3, ?_⟩
    simpa using hc3
  · have hA1lt : A1 < 2 ^ j := by rw [← hA1]; exact Nat.mod_lt _ (Nat.two_pow_pos j)
    obtain ⟨m3, x4, hm3, hx4, hc4, he4⟩ := hashLoop_step 2 (e - 28) hm2 h1 hA1lt hj hx3
    have hA2 : A1 * 2 ^ 28 % 2 ^ j = 0 := by
      rw [← hA1, Nat.mod_mul_mod, Nat.mul_assoc, ← Nat.pow_add]
      apply Nat.mod_eq_zero_of_dvd
      exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : j ≤ 28 + 28)) (Nat.dvd_mul_left _ _)
    rw [hA2] at hm3 hc4
    have hz : m3.isZero = true := by rw [isZero_of_hasVal hm3]; simp
    refine ⟨2, x4, by rw [he4, hashLoop_zero 2 hz]; congr 1; omega, hx4, ?_⟩
    simp only [Nat.add_zero] at hc4
    rw [hc4, modP_mul _ hc3]
    simp only [Nat.zero_mul, Nat.zero_add]
    rw [Nat.mul_assoc, ← Nat.pow_add]

theorem pow_congr {X Y : Nat} (z : Nat) (h : X % 61 = Y % 61) :
    z * 2 ^ X % hashModulus = z * 2 ^ Y % hashModulus := by
  rw [Nat.mul_mod, pow_mod61, h, ← pow_mod61, ← Nat.mul_mod]

/-- The sign step and the `-1` check of pyhash.c:126-128. -/
theorem final_sign (r : Nat) (hr : r < hashModulus) (neg : Bool) :
    toSigned64 (let x2 := if neg then (2 ^ 64 - r) % 2 ^ 64 else r
      if x2 = 2 ^ 64 - 1 then 2 ^ 64 - 2 else x2) =
      if neg then (if r = 1 then -2 else -(r : Int)) else r := by
  rw [hashModulus_eq] at hr
  cases neg <;> simp only [Bool.false_eq_true, ↓reduceIte, toSigned64] <;> (repeat' split) <;> omega

/-! ## The specification -/

/-- `hash(x)` on every double, against the rule of `Doc/builtins/stdtypes.rst`:

* a NaN hashes by object identity (`none`: not a function of the value);
* `hash(inf)` is `314159` and `hash(-inf)` is `-314159`;
* a finite `x` with exact value `±m / n` (lowest terms) hashes to `±r`, where `r` is
  the one residue below `P = 2 ** 61 - 1` with `r * n ≡ m (mod P)`, the sign that of `x`
  (`-0.0` hashes to `0`), and `-1` is replaced by `-2`.

The residue is unique (the last conjunct), so the statement fixes the value. -/
def FloatHashExact : Prop :=
  ∀ x : F64,
    (x.isNaN = true → float_hash x = none) ∧
    (x.isInf = true → float_hash x = some (if x.sign then -314159 else 314159)) ∧
    (x.isFinite = true → ∃ r : Nat, r < hashModulus ∧
      r * x.toRat.den % hashModulus = x.toRat.num.natAbs % hashModulus ∧
      (∀ r', r' < hashModulus → r' * x.toRat.den % hashModulus = x.toRat.num.natAbs % hashModulus →
        r' = r) ∧
      float_hash x = some (if x.toRat < 0 then (if r = 1 then -2 else -(r : Int)) else r))

/-- `|num| * 2 ^ a = M * 2 ^ b * den` for the value `M * 2 ^ L` of a float, `a = max(-L, 0)`,
`b = max(L, 0)`. -/
theorem num_den_cross {q : Rat} {M : Nat} {L : Int} (h : Rat.abs q = (M : Rat) * pw L) :
    q.num.natAbs * 2 ^ (-L).toNat = M * 2 ^ L.toNat * q.den := by
  have hq : Rat.abs q = (q.num.natAbs : Rat) / (q.den : Rat) := by
    have h1 : q = (q.num : Rat) / (q.den : Rat) := by
      have := Rat.num_divInt_den q
      rw [Rat.divInt_eq_div, Rat.intCast_natCast] at this
      exact this.symm
    have hd : (0 : Rat) < q.den := natCast_pos' q.den_pos
    rw [abs_eq_ite]
    split
    · rename_i hn
      have : q.num < 0 := Int.not_le.1 (fun h => by have := Rat.num_nonneg.1 h; grind)
      have e : (q.num.natAbs : Rat) = -(q.num : Rat) := by
        rw [← Rat.intCast_natCast]; rw [show ((q.num.natAbs : Nat) : Int) = -q.num by omega]; simp
      rw [e, neg_div']; grind
    · rename_i hn
      have : 0 ≤ q.num := Rat.num_nonneg.2 (by grind)
      have e : (q.num.natAbs : Rat) = (q.num : Rat) := by
        rw [← Rat.intCast_natCast]; rw [show ((q.num.natAbs : Nat) : Int) = q.num by omega]
      rw [e]; exact h1
  rw [hq] at h
  have hd : (q.den : Rat) ≠ 0 := Rat.ne_of_gt (natCast_pos' q.den_pos)
  have hpL : pw L * ((2 ^ (-L).toNat : Nat) : Rat) = ((2 ^ L.toNat : Nat) : Rat) := by
    rw [← pw_natCast, ← pw_natCast, ← pw_add]; congr 1; omega
  have hc : ((q.num.natAbs * 2 ^ (-L).toNat : Nat) : Rat) = ((M * 2 ^ L.toNat * q.den : Nat) : Rat) := by
    rw [Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_mul, ← hpL]
    have : (q.num.natAbs : Rat) = (M : Rat) * pw L * q.den := by
      rw [← h, Rat.div_mul_cancel hd]
    rw [this]; grind
  exact Rat.natCast_inj.1 hc

theorem floatHashExact_proven : FloatHashExact := by
  have hP := hashModulus_eq
  intro x
  refine ⟨fun hn => ?_, fun hi => ?_, fun hf => ?_⟩
  · simp [float_hash, _Py_HashDouble, isNaN_eq] at hn ⊢
    have := (isFinite_eq x).1
    simp [isInf_eq, hn.1, hn.2, F64.isFinite]
  · have hf : x.isFinite = false := not_finite_of_inf hi
    have hlt : F64.lt d0 x = !x.sign := by
      simp [F64.lt, not_nan_of_inf hi, hi, d0_isFinite, isInf_false_of_finite d0_isFinite,
        isNaN_false_of_finite d0_isFinite]
    simp only [float_hash, _Py_HashDouble, hf, Bool.not_false, ↓reduceIte, hi, hlt]
    cases x.sign <;> rfl
  -- finite
  -- the residue is unique
  have huniq : ∀ r r', r < hashModulus → r' < hashModulus →
      r * x.toRat.den % hashModulus = x.toRat.num.natAbs % hashModulus →
      r' * x.toRat.den % hashModulus = x.toRat.num.natAbs % hashModulus → r' = r := by
    intro r r' hr hr' h1 h2
    -- den divides 2 ^ a
    have habs : Rat.abs x.toRat = (x.mant : Rat) * pw x.lsbExp := MathInt.toRat_abs_val hf
    have hc := num_den_cross habs
    have hcop : Nat.Coprime x.toRat.den x.toRat.num.natAbs := by
      have := x.toRat.reduced; unfold Nat.Coprime at this ⊢; rw [Nat.gcd_comm]; exact this
    have hdv : x.toRat.den ∣ 2 ^ (-x.lsbExp).toNat :=
      hcop.dvd_of_dvd_mul_left ⟨x.mant * 2 ^ x.lsbExp.toNat, by rw [hc]; grind⟩
    obtain ⟨t, ht⟩ := hdv
    have e : r' * 2 ^ (-x.lsbExp).toNat % hashModulus = r * 2 ^ (-x.lsbExp).toNat % hashModulus := by
      rw [ht, ← Nat.mul_assoc, ← Nat.mul_assoc, modP_mul _ h2, modP_mul _ h1.symm]
    have := cancel_pow2 e
    rwa [Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hr'] at this
  by_cases hz : x.isZero = true
  · have h0 := toRat_of_isZero hz
    refine ⟨0, by rw [hP]; omega, by rw [h0]; rfl, fun r' hr' h => ?_, ?_⟩
    · rw [h0] at h
      simp at h
      rw [Nat.mod_eq_of_lt hr'] at h; exact h
    · have hfr : F64.frexp x = (x, 0) := by simp [F64.frexp, hf, hz]
      have hnl : F64.lt x d0 = false := by
        rw [lt_of_finite hf d0_isFinite, h0, d0_toRat]; decide
      simp only [float_hash, _Py_HashDouble, hf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfr,
        hnl, hashLoop_zero 4 hz, h0]
      decide
  have hz' : x.isZero = false := by simpa using hz
  -- the pieces
  obtain ⟨hfr1, hfr2⟩ := frexp_hasVal hf hz'
  generalize hb : Nat.log2 x.mant + 1 = b at hfr1 hfr2
  have hM := mant_pos_of_not_zero hz'
  have hMb : x.mant < 2 ^ b := by rw [← hb]; exact Nat.lt_log2_self
  have hb53 : b ≤ 53 := by
    have := (Nat.log2_lt (by omega)).2 (mant_lt x); omega
  have hvpos : 0 < (x.mant : Rat) * pw (-(b : Int)) := Rat.mul_pos (natCast_pos' hM) (pw_pos _)
  have hsg : F64.lt (F64.frexp x).1 d0 = x.sign := by
    rw [lt_hasVal hfr1 d0_hasVal]
    cases x.sign <;> simp <;> grind
  have hm1 : HasVal (if x.sign then (F64.frexp x).1.neg else (F64.frexp x).1)
      ((x.mant : Rat) * pw (-(b : Int))) := by
    cases hs : x.sign
    · simpa [hs] using hfr1
    · have := neg_hasVal hfr1; simp [hs] at this; simpa using this
  obtain ⟨c, xf, hloop, hxf, hcong⟩ := hashLoop_spec hm1 hMb hb53 (F64.frexp x).2
  -- the final rotation
  generalize hE : (F64.frexp x).2 - 28 * (c : Int) = E at hloop
  have hE' : (if 0 ≤ E then (E % (hashBits : Int)).toNat
      else (hashBits : Int).toNat - 1 - ((-1 - E) % (hashBits : Int)).toNat) = (E % 61).toNat := by
    simp only [hashBits]; split <;> omega
  have hE61 : (E % 61).toNat ≤ 60 := by omega
  obtain ⟨hx1, hx1m⟩ := hashRotate_spec hxf hE61
  generalize hr : hashRotate xf (E % 61).toNat = r at hx1 hx1m
  -- the congruence r * den ≡ |num|
  have habs : Rat.abs x.toRat = (x.mant : Rat) * pw x.lsbExp := MathInt.toRat_abs_val hf
  have hc := num_den_cross habs
  have hcong2 : r * x.toRat.den % hashModulus = x.toRat.num.natAbs % hashModulus := by
    apply cancel_pow2 (k := (-x.lsbExp).toNat + b)
    have lhs : r * x.toRat.den * 2 ^ ((-x.lsbExp).toNat + b) % hashModulus =
        x.mant * x.toRat.den * 2 ^ (28 * c + (E % 61).toNat + (-x.lsbExp).toNat) % hashModulus := by
      have s1 : r * x.toRat.den * 2 ^ ((-x.lsbExp).toNat + b) =
          r * (x.toRat.den * 2 ^ ((-x.lsbExp).toNat + b)) := by grind
      rw [s1, modP_mul _ hx1m]
      have s2 : xf * 2 ^ (E % 61).toNat * (x.toRat.den * 2 ^ ((-x.lsbExp).toNat + b)) =
          xf * 2 ^ b * (2 ^ (E % 61).toNat * x.toRat.den * 2 ^ (-x.lsbExp).toNat) := by
        rw [Nat.pow_add]; grind
      rw [s2, modP_mul _ hcong]
      congr 1
      rw [Nat.pow_add, Nat.pow_add]; grind
    have rhs : x.toRat.num.natAbs * 2 ^ ((-x.lsbExp).toNat + b) =
        x.mant * x.toRat.den * 2 ^ (x.lsbExp.toNat + b) := by
      rw [Nat.pow_add, ← Nat.mul_assoc, hc, Nat.pow_add]; grind
    rw [lhs, rhs]
    apply pow_congr
    have := hfr2
    omega
  have hsx : x.toRat < 0 ↔ x.sign = true := by
    rw [toRat_of_finite hf]
    have hv : 0 < (x.mant : Rat) * pw x.lsbExp := Rat.mul_pos (natCast_pos' hM) (pw_pos _)
    cases x.sign <;> simp <;> grind
  refine ⟨r, hx1, hcong2, fun r' hr' h => huniq r r' hx1 hr' hcong2 h, ?_⟩
  have hfin : float_hash x = some (toSigned64 (let x2 := if x.sign then (2 ^ 64 - r) % 2 ^ 64 else r
      if x2 = 2 ^ 64 - 1 then 2 ^ 64 - 2 else x2)) := by
    unfold float_hash _Py_HashDouble
    simp only [hf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    simp only [hsg]
    cases hs : x.sign
    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hloop ⊢
      simp only [hloop, hE', hr]
      all_goals first | rfl | simp
    · simp only [hs, ↓reduceIte] at hloop ⊢
      simp only [hloop, hE', hr]
      all_goals first | rfl | simp
  rw [hfin, final_sign r hx1]
  simp only [hsx]

/-- The numeric-tower form of `OpenProps.lean` follows. -/
theorem floatHashNumericTower_proven : FloatHashNumericTower := by
  intro x hf
  obtain ⟨r, hr, hc, _, hh⟩ := (floatHashExact_proven x).2.2 hf
  refine ⟨_, hh, ?_, ?_⟩
  · split
    · split <;> omega
    · omega
  · split
    · split
      · rename_i h1
        right
        subst h1
        refine ⟨rfl, ?_⟩
        simpa using hc
      · left; simpa using hc
    · left; simpa using hc

end PyLean.Binary64
