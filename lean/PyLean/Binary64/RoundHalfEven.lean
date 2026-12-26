import PyLean.Binary64.FloatDecimal

/-!
`round(x)` with no `ndigits` (floatobject.c:1031-1039): C `round`, the half-way correction
`2.0*round(x/2.0)`, and `PyLong_FromDouble`. Every step on the way is exact, so the result is the
nearest int, ties to even.
-/

namespace PyLean.Binary64

open PyLean F64

namespace RHE

/-- `±v`. -/
def sg (s : Bool) (v : Rat) : Rat := if s then -v else v

theorem ofRat_sg (s : Bool) {N : Nat} {e : Int} (hN : N < 2 ^ 53) (he1 : -1074 ≤ e) (he2 : e ≤ 971) :
    HasVal (ofRat (sg s ((N : Rat) * pw e))) (sg s ((N : Rat) * pw e)) := ofRat_grid s hN he1 he2

theorem sub_sg (s : Bool) {a b : F64} {qa qb : Rat} (ha : HasVal a qa) (hb : HasVal b qb) {N : Nat}
    {e : Int} (hN : N < 2 ^ 53) (he1 : -1074 ≤ e) (he2 : e ≤ 971) (hq : qa - qb = sg s ((N : Rat) * pw e)) :
    HasVal (F64.sub a b) (qa - qb) := by
  obtain ⟨hfa, rfl⟩ := ha
  obtain ⟨hfb, rfl⟩ := hb
  have hfn : b.neg.isFinite = true := by rw [neg_isFinite]; exact hfb
  unfold F64.sub
  rw [add_of_finite hfa hfn, toRat_neg, (Rat.sub_eq_add_neg _ _).symm]
  split
  · rename_i h; rw [h]; exact hasVal_zero _
  · rw [hq]; exact ofRat_sg s hN he1 he2

theorem div_sg (s : Bool) {a b : F64} {qa qb : Rat} (ha : HasVal a qa) (hb : HasVal b qb) (hbz : b.isZero = false)
    {N : Nat} {e : Int} (hN : N < 2 ^ 53) (he1 : -1074 ≤ e) (he2 : e ≤ 971)
    (hq : qa / qb = sg s ((N : Rat) * pw e)) : HasVal (F64.div a b) (qa / qb) := by
  obtain ⟨hfa, rfl⟩ := ha
  obtain ⟨hfb, rfl⟩ := hb
  rw [div_of_finite hfa hfb hbz]
  split
  · rename_i h; rw [h]; exact hasVal_zero _
  · rw [hq]; exact ofRat_sg s hN he1 he2

theorem abs_hasVal {a : F64} {q : Rat} (h : HasVal a q) : HasVal a.abs (Rat.abs q) := by
  obtain ⟨h1, rfl⟩ := h
  obtain ⟨-, h2, h3⟩ := Dk.abs_facts h1
  exact ⟨h2, h3⟩

/-- C `round` of `±v`: `±⌊v + 1/2⌋`, exactly. -/
theorem roundAway_sg (s : Bool) {y : F64} {v : Rat} (hy : HasVal y (sg s v)) (hv : 0 ≤ v) {n : Int}
    (hn : (v + 1 / 2).floor = n) (hb : n.natAbs < 2 ^ 53) :
    HasVal (F64.roundAway y) ((if s then -n else n : Int) : Rat) := by
  obtain ⟨hf, hq⟩ := hy
  have hnn := isNaN_false_of_finite hf
  by_cases hz : y.isZero = true
  · have e : F64.roundAway y = y := by simp [F64.roundAway, hnn, hf, hz]
    have h0 := toRat_of_isZero hz
    have hv0 : v = 0 := by rw [hq] at h0; unfold sg at h0; split at h0 <;> grind
    have hn0 : n = 0 := by rw [← hn, hv0]; decide +kernel
    rw [e, hn0]; refine ⟨hf, ?_⟩; rw [h0]; cases s <;> rfl
  · have hz' : y.isZero = false := by simpa using hz
    have hne : y.toRat ≠ 0 := fun h => hz ((isZero_iff_toRat hf).2 h)
    have hs : y.sign = s := by
      have h0 := mantVal_nonneg y
      have h1 := toRat_of_finite hf
      rw [hq] at h1 hne
      unfold sg at h1 hne
      cases hs : y.sign <;> cases s <;> first | rfl | (simp only [hs, Bool.false_eq_true, ↓reduceIte] at h1 hne; exfalso; grind)
    have hhalf : mkRat 1 2 = (1 / 2 : Rat) := by decide +kernel
    have ha : (if s = true then -y.toRat else y.toRat) = v := by rw [hq]; unfold sg; cases s <;> simp
    have e : F64.roundAway y = ofIntS s (if s then -n else n) := by
      simp only [F64.roundAway, hnn, hf, hz', hs, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      rw [ha, hhalf, hn]
    rw [e]
    exact ofIntS_value s hf hz' (Or.inr (by split <;> omega))

theorem fromDouble_val {y : F64} {n : Int} (h : HasVal y (n : Rat)) : PyLong_FromDouble y = .ok n := by
  simp [PyLong_FromDouble, isInf_false_of_finite h.1, isNaN_false_of_finite h.1, truncInt_of_int h.2]

/-- C `round` of an integral double, of any size, is itself. -/
theorem roundAway_whole {y : F64} {t : Int} (hy : HasVal y (t : Rat)) : HasVal (F64.roundAway y) (t : Rat) := by
  obtain ⟨hf, ht⟩ := hy
  have hn := isNaN_false_of_finite hf
  by_cases hz : y.isZero = true
  · have e : F64.roundAway y = y := by simp [F64.roundAway, hn, hf, hz]
    rw [e]; exact ⟨hf, ht⟩
  · have hz' : y.isZero = false := by simpa using hz
    have fh : ∀ k : Int, ((k : Rat) + mkRat 1 2).floor = k := fun k => by
      rw [Rat.add_comm, Rat.floor_add_intCast, show (mkRat 1 2).floor = 0 by decide, Int.zero_add]
    have e : F64.roundAway y = F64.ofIntS y.sign t := by
      simp only [F64.roundAway, hn, hf, hz', Bool.not_true, Bool.false_or, Bool.false_eq_true, ite_false]
      rw [ht]
      cases y.sign
      · simp only [Bool.false_eq_true, ite_false]; rw [fh t]
      · simp only [ite_true]; rw [← Rat.intCast_neg, fh (-t), Int.neg_neg]
    rw [e]
    exact ofIntS_value _ hf hz' (Or.inl ht)

theorem dHalf_val : HasVal dHalf (1 / 2) := by unfold HasVal; decide +kernel

/-- A whole double: nothing to round. -/
theorem whole {x : F64} {t : Int} (hx : HasVal x (t : Rat)) : float_round_int x = .ok t := by
  have hr := roundAway_whole hx
  have hs := sub_sg false (N := 0) (e := 0) hx hr (by decide) (by decide) (by decide)
    (by unfold sg; simp only [Bool.false_eq_true, ↓reduceIte]; rw [show ((0 : Nat) : Rat) = 0 from rfl]; grind)
  have he : F64.eq (F64.sub x (F64.roundAway x)).abs dHalf = false := by
    rw [eq_hasVal (abs_hasVal hs) dHalf_val, show (t : Rat) - t = 0 by grind]
    decide +kernel
  unfold float_round_int
  simp only [he, Bool.false_eq_true, ↓reduceIte]
  exact fromDouble_val hr

theorem intCast_sg (s : Bool) (n : Nat) : (((if s then -(n : Int) else n : Int)) : Rat) = sg s (n : Rat) := by
  cases s
  · simp [sg, Rat.intCast_natCast]
  · simp [sg, Rat.intCast_neg, Rat.intCast_natCast]

theorem sg_sub (s : Bool) (a b : Rat) : sg s a - sg s b = sg s (a - b) := by unfold sg; cases s <;> grind
theorem sg_abs (s : Bool) (a : Rat) : Rat.abs (sg s a) = Rat.abs a := by unfold sg; cases s <;> simp

theorem ar1 {b r : Rat} (h : r < 1 / 2) : b + r + 1 / 2 < b + 1 := by grind
theorem ar2 {t r d u : Rat} (h : d + r = t) (h1 : t * u = 1) : d * u = 1 - r * u := by grind
theorem ar3 {b r : Rat} (h : 1 / 2 ≤ r) : b + 1 ≤ b + r + 1 / 2 := by grind
theorem ar4 {b r : Rat} (h : r < 1) : b + r + 1 / 2 < b + 1 + 1 := by grind

/-- A double with a fraction: `x = ±M / 2 ^ k`, `B` the whole part and `R / 2 ^ k` the rest. -/
theorem fraction {x : F64} (hx : x.isFinite = true) (hl : x.lsbExp < 0) :
    ∃ n : Int, float_round_int x = .ok n ∧ Rat.abs (x.toRat - n) ≤ 1 / 2 ∧
      (Rat.abs (x.toRat - n) = 1 / 2 → n % 2 = 0) := by
  have hM := mant_lt x
  have hlo := lsbExp_ge x
  have hv : HasVal x (sg x.sign ((x.mant : Rat) * pw x.lsbExp)) := ⟨hx, toRat_of_finite hx⟩
  generalize x.mant = M at *
  generalize x.sign = s at *
  obtain ⟨j, hj⟩ : ∃ j : Nat, x.lsbExp = -((j + 1 : Nat) : Int) := ⟨(-x.lsbExp).toNat - 1, by omega⟩
  rw [hj] at hv hlo
  clear hl hj
  obtain ⟨T, hT⟩ : ∃ T, T = 2 ^ (j + 1) := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H = 2 ^ j := ⟨_, rfl⟩
  have hTH : T = 2 * H := by rw [hT, hH, Nat.pow_succ]; omega
  have hHpos : 0 < H := by rw [hH]; exact Nat.two_pow_pos j
  have hsplit := nat_split M (j + 1)
  rw [← hT] at hsplit
  obtain ⟨B, hB⟩ : ∃ B, B = M / T := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = M % T := ⟨_, rfl⟩
  have hdm : T * B + R = M := by rw [hB, hR]; exact Nat.div_add_mod M T
  have hRT : R < T := by rw [hR]; exact Nat.mod_lt _ (by omega)
  rw [← hB, ← hR] at hsplit
  have hu : (H : Rat) * pw (-((j + 1 : Nat) : Int)) = 1 / 2 := by
    rw [hH, ← pw_natCast, ← pw_add, show (j : Int) + -((j + 1 : Nat) : Int) = -1 by omega]; decide +kernel
  have hup := pw_pos (-((j + 1 : Nat) : Int))
  generalize hue : pw (-((j + 1 : Nat) : Int)) = u at *
  -- sizes: when the unit is below `2 ** -53` the value is below one half
  have hsmall : 2 ^ 53 ≤ H → B = 0 ∧ R = M := by
    intro h
    have : B = 0 := by rw [hB]; exact Nat.div_eq_of_lt (by omega)
    subst this; exact ⟨rfl, by omega⟩
  have hBM : 2 * B ≤ M := by
    have : 2 * B ≤ T * B := Nat.mul_le_mul_right _ (by omega)
    omega
  have half_le : ∀ {A C : Nat}, A ≤ C → (A : Rat) * u ≤ (C : Rat) * u := fun h =>
    Rat.mul_le_mul_of_nonneg_right (by exact_mod_cast h) (Rat.le_of_lt hup)
  have half_lt : ∀ {A C : Nat}, A < C → (A : Rat) * u < (C : Rat) * u := fun h =>
    (Rat.mul_lt_mul_right hup).2 (by exact_mod_cast h)
  have hRu : 0 ≤ (R : Rat) * u := Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt hup)
  have hTu : (T : Rat) * u = 1 := by rw [hTH]; push_cast; grind
  have hRu1 : (R : Rat) * u < 1 := by rw [← hTu]; exact half_lt hRT
  have hB0 : (0 : Rat) ≤ (B : Rat) := Rat.natCast_nonneg
  -- `n` is the whole part of `|x| + 1/2`, `D` the distance in units
  obtain ⟨n, D, hfl, hnb, hD53, hDs, hDabs, hDhalf⟩ : ∃ (n D : Nat),
      ((M : Rat) * u + 1 / 2).floor = (n : Int) ∧ n < 2 ^ 53 ∧ D < 2 ^ 53 ∧
      (∃ s', (M : Rat) * u - n = sg s' ((D : Rat) * u)) ∧ (D : Rat) * u ≤ 1 / 2 ∧
      ((D : Rat) * u = 1 / 2 → R = H) := by
    by_cases hc : R < H
    · refine ⟨B, R, ?_, by omega, by omega, ⟨false, ?_⟩, ?_, fun h => ?_⟩
      · apply floor_eq_of
        · rw [hsplit, Rat.intCast_natCast]; grind
        · have := half_lt hc; rw [hu] at this
          rw [hsplit, Rat.intCast_natCast]; exact ar1 this
      · rw [hsplit]; unfold sg; simp only [Bool.false_eq_true, ↓reduceIte]; grind
      · have := half_lt hc; grind
      · have := half_lt hc; grind
    · have e1 : ((T - R : Nat) : Rat) * u = 1 - (R : Rat) * u := by
        have : ((T - R : Nat) : Rat) + (R : Rat) = (T : Rat) := by rw [← Rat.natCast_add]; congr 1; omega
        exact ar2 this hTu
      have hge := half_le (Nat.not_lt.1 hc)
      rw [hu] at hge
      refine ⟨B + 1, T - R, ?_, by omega, ?_, ⟨true, ?_⟩, ?_, fun h => ?_⟩
      · apply floor_eq_of
        · rw [hsplit, Rat.intCast_natCast]; push_cast; exact ar3 hge
        · rw [hsplit, Rat.intCast_natCast]; push_cast; exact ar4 hRu1
      · by_cases h : 2 ^ 53 ≤ H
        · have := (hsmall h).2; omega
        · omega
      · rw [hsplit, e1]; unfold sg; simp only [↓reduceIte]; push_cast; grind
      · rw [e1]; grind
      · rw [e1] at h
        rcases Nat.lt_or_ge H R with h2 | h2
        · have := half_lt h2; grind
        · omega
  have hMu : 0 ≤ (M : Rat) * u := Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt hup)
  have hr := roundAway_sg s hv hMu hfl (by omega)
  obtain ⟨s', hs'⟩ := hDs
  have hq : sg s ((M : Rat) * u) - (((if s then -(n : Int) else n : Int)) : Rat) =
      sg (s != s') ((D : Rat) * u) := by
    rw [intCast_sg, sg_sub, hs']; cases s <;> cases s' <;> simp [sg]
  have hsub := sub_sg (s != s') hv hr hD53 (by omega) (by omega) (by rw [hq, hue])
  have hDu : 0 ≤ (D : Rat) * u := Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt hup)
  have habs := abs_hasVal hsub
  rw [hq, sg_abs, abs_of_nonneg hDu] at habs
  have he := eq_hasVal habs dHalf_val
  unfold float_round_int
  simp only [he]
  by_cases ht : (D : Rat) * u = 1 / 2
  · -- a tie: `x / 2.0` is exact and never half-way itself
    simp only [ht, decide_true, ↓reduceIte]
    have hRH := hDhalf ht
    have hH53 : H < 2 ^ 53 := by
      rcases Nat.lt_or_ge H (2 ^ 53) with h | h
      · exact h
      · have := (hsmall h).2; omega
    have hj53 : j < 53 := by
      apply Nat.lt_of_not_le; intro h
      have := Nat.pow_le_pow_right (show 0 < 2 by decide) h
      omega
    have hpu : pw (-((j + 2 : Nat) : Int)) = u / 2 := by
      have : pw (-((j + 1 : Nat) : Int)) = 2 * pw (-((j + 2 : Nat) : Int)) := by
        rw [show (-((j + 1 : Nat) : Int)) = -((j + 2 : Nat) : Int) + 1 by omega, pw_succ]
      rw [hue] at this; grind
    have hdq : sg s ((M : Rat) * u) / 2 = sg s ((M : Rat) * pw (-((j + 2 : Nat) : Int))) := by
      rw [hpu]; unfold sg; cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> grind
    have hdv := div_sg s hv d2_hasVal (by decide +kernel) hM (by omega) (by omega) hdq
    rw [hdq] at hdv
    have hval : (M : Rat) * u = (B : Rat) + 1 / 2 := by rw [hsplit, hRH, hu]
    have hfl2 : ((M : Rat) * pw (-((j + 2 : Nat) : Int)) + 1 / 2).floor = (((B + 1) / 2 : Nat) : Int) := by
      have e : (M : Rat) * pw (-((j + 2 : Nat) : Int)) = ((B : Rat) + 1 / 2) / 2 := by rw [← hval, hpu]; grind
      rw [e]
      rcases Nat.mod_two_eq_zero_or_one B with h | h
      · obtain ⟨c, rfl⟩ : ∃ c, B = 2 * c := ⟨B / 2, by omega⟩
        rw [show (2 * c + 1) / 2 = c by omega]
        apply floor_eq_of <;> rw [Rat.intCast_natCast] <;> push_cast <;> grind
      · obtain ⟨c, rfl⟩ : ∃ c, B = 2 * c + 1 := ⟨B / 2, by omega⟩
        rw [show (2 * c + 1 + 1) / 2 = c + 1 by omega]
        apply floor_eq_of <;> rw [Rat.intCast_natCast] <;> push_cast <;> grind
    have hr2 := roundAway_sg s hdv (by rw [hpu]; grind) hfl2 (by omega)
    generalize hE : (B + 1) / 2 = E at *
    have hm : HasVal (F64.mul d2 (F64.roundAway (F64.div x d2)))
        ((2 * (if s then -(E : Int) else E) : Int) : Rat) := by
      rw [mul_of_finite d2_hasVal.1 hr2.1, d2_hasVal.2, hr2.2]
      generalize hW : (if s then -(E : Int) else E : Int) = W
      have hWb : W.natAbs < 2 ^ 52 := by rw [← hW]; split <;> omega
      have e : (2 : Rat) * (W : Rat) = ((2 * W : Int) : Rat) := by
        rw [Rat.intCast_mul]; rfl
      rw [e]
      split
      · rename_i h; rw [h]; exact hasVal_zero _
      · exact ofInt_hasVal (by omega)
    refine ⟨_, fromDouble_val hm, ?_, fun _ => by omega⟩
    have e : x.toRat - ((2 * (if s then -(E : Int) else E) : Int) : Rat) = sg s ((B : Rat) + 1 / 2 - 2 * (E : Rat)) := by
      rw [hv.2, hval, Rat.intCast_mul, intCast_sg, ← sg_sub]; unfold sg; cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> grind
    rw [e, sg_abs]
    rcases Nat.mod_two_eq_zero_or_one B with h | h
    · have : B = 2 * E := by omega
      have : (B : Rat) = 2 * (E : Rat) := by rw [this]; push_cast; rfl
      rw [this, abs_eq_ite]; split <;> grind
    · have : B + 1 = 2 * E := by omega
      have : (B : Rat) + 1 = 2 * (E : Rat) := by
        have h := congrArg (Nat.cast (R := Rat)) this
        push_cast at h; exact h
      rw [abs_eq_ite]; split <;> grind
  · simp only [ht, decide_false, Bool.false_eq_true, ↓reduceIte]
    refine ⟨_, fromDouble_val hr, ?_, ?_⟩ <;> rw [hv.2, hq, sg_abs, abs_of_nonneg hDu]
    · exact hDabs
    · intro h; exact absurd h ht

end RHE

theorem floatRoundHalfEven_proven : FloatRoundHalfEven := by
  refine fun x => ⟨fun hx => ?_, fun hx => ?_, fun hx => ?_⟩
  · by_cases hl : x.lsbExp < 0
    · exact RHE.fraction hx hl
    · obtain ⟨t, ht⟩ : ∃ t : Int, x.toRat = t := by
        have h1 : (x.mant : Rat) * pw x.lsbExp = ((x.mant * 2 ^ x.lsbExp.toNat : Nat) : Rat) := by
          rw [Rat.natCast_mul, ← pw_natCast, show (x.lsbExp.toNat : Int) = x.lsbExp by omega]
        rw [toRat_of_finite hx, h1]
        split
        · exact ⟨-((x.mant * 2 ^ x.lsbExp.toNat : Nat) : Int), by rw [Rat.intCast_neg, Rat.intCast_natCast]⟩
        · exact ⟨((x.mant * 2 ^ x.lsbExp.toNat : Nat) : Int), by rw [Rat.intCast_natCast]⟩
      refine ⟨t, RHE.whole ⟨hx, ht⟩, ?_, ?_⟩ <;> rw [ht, show (t : Rat) - t = 0 by grind]
      · decide +kernel
      · intro h; exact absurd h (by decide +kernel)
  · rw [eq_inf_of_isInf hx]; cases x.sign <;> decide +kernel
  · have hr : F64.roundAway x = qnan := by simp [F64.roundAway, hx]
    have he : F64.eq (F64.sub x (F64.roundAway x)).abs dHalf = false := by
      have : (F64.sub x qnan).abs = qnan.abs := by
        have : F64.sub x qnan = qnan := by simp [F64.sub, F64.add, hx]
        rw [this]
      rw [hr, this]; decide +kernel
    unfold float_round_int
    simp only [he, Bool.false_eq_true, ↓reduceIte]
    rw [hr]; decide +kernel

end PyLean.Binary64
