import PyLean.CoreLibs.Ptm.Ints
import PyLean.Binary64.RoundHalfEven

/-! Proofs of the laws of Python/pytime.c about doubles. -/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.Ptm
open PyLean PyLean.Binary64 F64 RHE
variable {O S T : Type}

/-- A double with a fraction: `x = ±M / 2 ^ k`, `B` the whole part and `R / 2 ^ k` the rest. -/
theorem halfEven_fraction {x : F64} (hx : x.isFinite = true) (hl : x.lsbExp < 0) :
    ∃ n : Int, HasVal (halfEven_ x) (n : Rat) ∧ Rat.abs (x.toRat - n) ≤ 1 / 2 ∧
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
  unfold halfEven_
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
    refine ⟨_, hm, ?_, fun _ => by omega⟩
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
    refine ⟨_, hr, ?_, ?_⟩ <;> rw [hv.2, hq, sg_abs, abs_of_nonneg hDu]
    · exact hDabs
    · intro h; exact absurd h ht


theorem halfEven_whole {x : F64} {t : Int} (hx : HasVal x (t : Rat)) : HasVal (halfEven_ x) (t : Rat) := by
  have hr := roundAway_whole hx
  have hs := sub_sg false (N := 0) (e := 0) hx hr (by decide) (by decide) (by decide)
    (by unfold sg; simp only [Bool.false_eq_true, ↓reduceIte]; rw [show ((0 : Nat) : Rat) = 0 from rfl]; grind)
  have he : F64.eq (F64.sub x (F64.roundAway x)).abs dHalf = false := by
    rw [eq_hasVal (abs_hasVal hs) dHalf_val, show (t : Rat) - t = 0 by grind]
    decide +kernel
  unfold halfEven_
  simp only [he, Bool.false_eq_true, ↓reduceIte]
  exact hr

theorem rq2_eq {q : Rat} {n : Int} (h : Rat.abs (q - n) ≤ 1 / 2) (h2 : Rat.abs (q - n) = 1 / 2 → n % 2 = 0) : rq 2 q = n := by
  have h1 := Rat.floor_le q
  have h3 := Rat.lt_floor_add_one q
  rw [Rat.intCast_add, show ((1 : Int) : Rat) = 1 from rfl] at h3
  unfold rq
  simp only [ite_true]
  generalize q.floor = f at *
  rw [abs_eq_ite] at h h2
  have b : -(1 / 2) ≤ q - n ∧ q - n ≤ 1 / 2 := by split at h <;> grind
  have l1 : n < f + 2 := by
    have : (n : Rat) < ((f + 2 : Int) : Rat) := by rw [Rat.intCast_add, show ((2 : Int) : Rat) = 2 from rfl]; grind
    exact_mod_cast this
  have l2 : f - 1 < n := by
    have : ((f - 1 : Int) : Rat) < (n : Rat) := by rw [Rat.intCast_sub, show ((1 : Int) : Rat) = 1 from rfl]; grind
    exact_mod_cast this
  rcases (show n = f ∨ n = f + 1 by omega) with rfl | rfl
  · split
    · rfl
    · split
      · grind
      · have : n % 2 = 0 := h2 (by split <;> grind)
        rw [if_pos this]
  · rw [Rat.intCast_add, show ((1 : Int) : Rat) = 1 from rfl] at *
    split
    · grind
    · split
      · rfl
      · have : (f + 1) % 2 = 0 := h2 (by split <;> grind)
        rw [if_neg (by omega)]

theorem halfEven_val {x : F64} (hx : x.isFinite = true) : HasVal (halfEven_ x) ((rq 2 x.toRat : Int) : Rat) := by
  by_cases hl : x.lsbExp < 0
  · obtain ⟨n, h1, h2, h3⟩ := halfEven_fraction hx hl
    rw [rq2_eq h2 h3]; exact h1
  · obtain ⟨t, ht⟩ : ∃ t : Int, x.toRat = t := by
      have h1 : (x.mant : Rat) * pw x.lsbExp = ((x.mant * 2 ^ x.lsbExp.toNat : Nat) : Rat) := by
        rw [Rat.natCast_mul, ← pw_natCast, show (x.lsbExp.toNat : Int) = x.lsbExp by omega]
      rw [toRat_of_finite hx, h1]
      split
      · exact ⟨-((x.mant * 2 ^ x.lsbExp.toNat : Nat) : Int), by rw [Rat.intCast_neg, Rat.intCast_natCast]⟩
      · exact ⟨((x.mant * 2 ^ x.lsbExp.toNat : Nat) : Int), by rw [Rat.intCast_natCast]⟩
    rw [ht, rq2_eq (q := (t : Rat)) (n := t) (by rw [show (t : Rat) - t = 0 by grind]; decide +kernel) (by rw [show (t : Rat) - t = 0 by grind]; intro h; exact absurd h (by decide +kernel))]
    exact halfEven_whole ⟨hx, ht⟩

theorem ge_val {a b : F64} {qa qb : Rat} (ha : HasVal a qa) (hb : HasVal b qb) : F64.ge a b = decide (qb ≤ qa) := by
  unfold F64.ge F64.le; rw [lt_hasVal hb ha, eq_hasVal hb ha]
  by_cases h : qb ≤ qa
  · rcases (show qb < qa ∨ qb = qa by grind) with h1 | h1 <;> simp [h, h1]
  · simp [h, show ¬ qb < qa by grind, show ¬ qb = qa by grind]
theorem le_val {a b : F64} {qa qb : Rat} (ha : HasVal a qa) (hb : HasVal b qb) : F64.le a b = decide (qa ≤ qb) := ge_val hb ha

theorem round_val {x : F64} (m : Int) (hx : x.isFinite = true) : HasVal (round_ x m) ((rq m x.toRat : Int) : Rat) := by
  unfold round_ rq
  by_cases h2 : m = 2
  · subst h2; simpa [rq] using halfEven_val hx
  · simp only [h2, ite_false]
    split
    · exact ceil_value hx
    · split
      · exact floor_value hx
      · rw [ge_val (hasVal_self hx) d0_hasVal]
        by_cases h : 0 ≤ x.toRat
        · simp only [h, decide_true, ite_true]; exact ceil_value hx
        · simp only [h, decide_false, ite_false, Bool.false_eq_true]; exact floor_value hx

theorem halfEven_inf {x : F64} (h : x.isInf = true) : halfEven_ x = x := by rw [eq_inf_of_isInf h]; cases x.sign <;> decide +kernel
theorem round_inf {x : F64} (m : Int) (h : x.isInf = true) : round_ x m = x := by
  unfold round_; split
  · exact halfEven_inf h
  · rw [eq_inf_of_isInf h]; cases x.sign <;> (repeat' split) <;> first | decide +kernel | (rename_i h; exact absurd h (by decide +kernel))
theorem halfEven_nan {x : F64} (hx : x.isNaN = true) : (halfEven_ x).isNaN = true := by
  have hr : F64.roundAway x = qnan := by simp [F64.roundAway, hx]
  have he : F64.eq (F64.sub x (F64.roundAway x)).abs dHalf = false := by
    have : F64.sub x qnan = qnan := by simp [F64.sub, F64.add, hx]
    rw [hr, this]; decide +kernel
  unfold halfEven_
  simp only [he, Bool.false_eq_true, ↓reduceIte]
  rw [hr]; decide +kernel
theorem round_nan {x : F64} (m : Int) (h : x.isNaN = true) : (round_ x m).isNaN = true := by
  have h1 : (F64.ceil x).isNaN = true := by unfold F64.ceil; rw [if_pos h]; decide +kernel
  have h2 : (F64.floor x).isNaN = true := by unfold F64.floor; rw [if_pos h]; decide +kernel
  unfold round_; (repeat' split) <;> first | exact halfEven_nan h | exact h1 | exact h2

/-! The check of the range -/

theorem dmin_val : HasVal dmin ((MIN : Int) : Rat) := by unfold HasVal; decide +kernel
theorem dmax_val : HasVal dmin.neg ((2 ^ 63 : Int) : Rat) := by unfold HasVal; decide +kernel
theorem range_val {y : F64} {n : Int} (h : HasVal y (n : Rat)) : (F64.le dmin y && F64.lt y dmin.neg) = decide (I64 n) := by
  rw [le_val dmin_val h, lt_hasVal h dmax_val, ← Bool.decide_and]
  apply decide_eq_decide.2
  rw [Rat.intCast_le_intCast, Rat.intCast_lt_intCast]; unfold I64 MAX; omega
theorem range_inf {y : F64} (h : y.isInf = true) : (F64.le dmin y && F64.lt y dmin.neg) = false := by
  rw [eq_inf_of_isInf h]; cases y.sign <;> decide +kernel
theorem range_nan {y : F64} (h : y.isNaN = true) : (F64.le dmin y && F64.lt y dmin.neg) = false := by
  have : F64.lt y dmin.neg = false := by simp [F64.lt, h]
  rw [this, Bool.and_false]

theorem fromDouble_law (d : F64) (m u : Int) (s : St S) : ProductSays d m u s (fromDouble_ d m u s) := by
  unfold ProductSays fromDouble_
  dsimp only
  generalize F64.mul d (F64.ofInt u) = p
  by_cases hf : p.isFinite = true
  · have h := round_val m hf
    rw [range_val h, truncInt_of_int h.2]
    by_cases hi : I64 (rq m p.toRat) <;> simp [hf, hi, overflow_, PYTIME]
  · rcases classify p with h | h | h
    · exact absurd h hf
    · rw [round_inf m h, range_inf h]; simp [hf, overflow_, PYTIME]
    · rw [range_nan (round_nan m h)]; simp [hf, overflow_, PYTIME]

theorem trunc_int {y : F64} {n : Int} (h : HasVal y (n : Rat)) : HasVal (F64.trunc y) (n : Rat) := by
  by_cases hz : y.isZero = true
  · have : F64.trunc y = y := by simp [F64.trunc, hz, isNaN_false_of_finite h.1]
    rw [this]; exact h
  · have := trunc_value h.1 (by simpa using hz)
    rw [truncInt_of_int h.2] at this; exact this

theorem modf_whole {y : F64} {n : Int} (h : HasVal y (n : Rat)) : HasVal (modf y).2 (n : Rat) := by
  unfold modf; simp only [isNaN_false_of_finite h.1, isInf_false_of_finite h.1, Bool.false_eq_true, ite_false]; exact trunc_int h
theorem modf_inf {y : F64} (h : y.isInf = true) : (modf y).2 = y := by
  have : y.isNaN = false := by rw [eq_inf_of_isInf h]; exact inf_isNaN _
  unfold modf; simp [h, this]
theorem modf_nan {y : F64} (h : y.isNaN = true) : (modf y).2 = y := by unfold modf; simp [h]

/-! Between two whole numbers -/

theorem ofRat_between {q : Rat} {a b : Int} (ha : a.natAbs < 2 ^ 53) (hb : b.natAbs < 2 ^ 53) (h1 : (a : Rat) ≤ q) (h2 : q ≤ (b : Rat)) :
    (ofRat q).isFinite = true ∧ (a : Rat) ≤ (ofRat q).toRat ∧ (ofRat q).toRat ≤ (b : Rat) := by
  have va := ofInt_small ha
  have vb := ofInt_small hb
  have la := abs_toRat_lt va.1
  have lb := abs_toRat_lt vb.1
  rw [va.2, abs_eq_ite] at la
  rw [vb.2, abs_eq_ite] at lb
  have hf : (ofRat q).isFinite = true := by
    rw [ofRat_isFinite, abs_eq_ite]; split at la <;> split at lb <;> split <;> grind
  have na := ofRat_nearest q hf va.1
  have nb := ofRat_nearest q hf vb.1
  rw [va.2] at na; rw [vb.2] at nb
  rw [abs_eq_ite, abs_eq_ite] at na nb
  refine ⟨hf, ?_, ?_⟩
  · split at na <;> split at na <;> grind
  · split at nb <;> split at nb <;> grind

theorem mul_between {x y : F64} {a b : Int} (hx : x.isFinite = true) (hy : y.isFinite = true) (ha : a.natAbs < 2 ^ 53) (hb : b.natAbs < 2 ^ 53)
    (h1 : (a : Rat) ≤ x.toRat * y.toRat) (h2 : x.toRat * y.toRat ≤ (b : Rat)) :
    (F64.mul x y).isFinite = true ∧ (a : Rat) ≤ (F64.mul x y).toRat ∧ (F64.mul x y).toRat ≤ (b : Rat) := by
  rw [mul_of_finite hx hy]; split
  · rename_i h; rw [h] at h1 h2; rw [zero_toRat]; exact ⟨zero_isFinite _, h1, h2⟩
  · exact ofRat_between ha hb h1 h2

theorem rq_between {q : Rat} (m : Int) {a b : Int} (h1 : (a : Rat) ≤ q) (h2 : q ≤ (b : Rat)) : a ≤ rq m q ∧ rq m q ≤ b := by
  have f1 : a ≤ q.floor := Rat.le_floor_iff.2 h1
  have f2 := Rat.floor_le q
  have c1 : q.ceil ≤ b := Rat.ceil_le_iff.2 h2
  have c2 : q ≤ (q.ceil : Rat) := Rat.le_ceil
  have fc : q.floor ≤ q.ceil := by have : (q.floor : Rat) ≤ (q.ceil : Rat) := by grind
                                   exact_mod_cast this
  have up : (q.floor : Rat) < q → q.floor + 1 ≤ b := by
    intro h
    have : (q.floor : Rat) < (b : Rat) := by grind
    have : q.floor < b := by exact_mod_cast this
    omega
  unfold rq
  (repeat' split) <;> first | omega | (have := up (by grind); omega)

theorem sub_ints {x y : F64} {a b : Int} (hx : HasVal x (a : Rat)) (hy : HasVal y (b : Rat)) (h : (a - b).natAbs < 2 ^ 53) : HasVal (F64.sub x y) ((a - b : Int) : Rat) := by
  have hn : HasVal y.neg (-(b : Rat)) := neg_hasVal hy
  unfold F64.sub
  rw [add_of_finite hx.1 hn.1, hx.2, hn.2, ← Rat.sub_eq_add_neg, ← Rat.intCast_sub]
  split
  · rename_i h; rw [h]; exact hasVal_zero _
  · exact ofInt_small h
theorem add_ints {x y : F64} {a b : Int} (hx : HasVal x (a : Rat)) (hy : HasVal y (b : Rat)) (h : (a + b).natAbs < 2 ^ 53) : HasVal (F64.add x y) ((a + b : Int) : Rat) := by
  rw [add_of_finite hx.1 hy.1, hx.2, hy.2, ← Rat.intCast_add]
  split
  · rename_i h; rw [h]; exact hasVal_zero _
  · exact ofInt_small h

theorem lt0_val {a : F64} {n : Int} (h : HasVal a (n : Rat)) : F64.lt a d0 = decide (n < 0) := by
  rw [lt_hasVal h d0_hasVal]; apply decide_eq_decide.2
  rw [show (0 : Rat) = ((0 : Int) : Rat) from rfl, Rat.intCast_lt_intCast]
theorem ge_ints {a b : F64} {n k : Int} (h : HasVal a (n : Rat)) (h' : HasVal b (k : Rat)) : F64.ge a b = decide (k ≤ n) := by
  rw [ge_val h h']; apply decide_eq_decide.2; rw [Rat.intCast_le_intCast]

theorem trunc_whole {d : F64} (hd : d.isFinite = true) : HasVal (F64.trunc d) ((whole d : Int) : Rat) := by
  by_cases hz : d.isZero = true
  · have e : F64.trunc d = d := by simp [F64.trunc, hz, isNaN_false_of_finite hd]
    have h0 := toRat_of_isZero hz
    rw [e]; refine ⟨hd, ?_⟩; unfold whole; rw [h0]; rfl
  · have hz' : d.isZero = false := by simpa using hz
    have h := trunc_value hd hz'
    have e : d.truncInt = whole d := by
      have h1 := lt_d0_sign hd hz'
      rw [lt_hasVal (hasVal_self hd) d0_hasVal] at h1
      unfold F64.truncInt whole ceilInt floorInt
      rw [← h1]; simp
    rw [← e]; exact h

set_option maxRecDepth 4000 in
theorem doubleTo_law (d : F64) (den m : Int) (s : St S) (hden : den = 1000000 ∨ den = 1000000000) : DoubleSays d den m s (doubleTo_ d den m s) := by
  have vden : HasVal (F64.ofInt den) (den : Rat) := ofInt_small (by omega)
  unfold DoubleSays
  by_cases hf : d.isFinite = true
  · have hw := trunc_whole hf
    have hmod : modf d = (F64.sub d (F64.trunc d), F64.trunc d) := by unfold modf; simp [isNaN_false_of_finite hf, isInf_false_of_finite hf]
    -- the rest is between 0 and 1, or between -1 and 0
    obtain ⟨a, b, hab, hs⟩ : ∃ a b : Int, ((a = 0 ∧ b = 1) ∨ (a = -1 ∧ b = 0)) ∧ ((F64.sub d (F64.trunc d)).isFinite = true ∧
        (a : Rat) ≤ (F64.sub d (F64.trunc d)).toRat ∧ (F64.sub d (F64.trunc d)).toRat ≤ (b : Rat)) := by
      have hn := neg_hasVal hw
      have f1 := Rat.floor_le d.toRat
      have f2 := Rat.lt_floor_add_one d.toRat
      have f3 : d.toRat ≤ (d.toRat.ceil : Rat) := Rat.le_ceil
      have f4 : (d.toRat.ceil : Rat) < d.toRat + 1 := Rat.ceil_lt
      rw [Rat.intCast_add, show ((1 : Int) : Rat) = 1 from rfl] at f2
      have hb : ∃ a b : Int, ((a = 0 ∧ b = 1) ∨ (a = -1 ∧ b = 0)) ∧ (a : Rat) ≤ d.toRat - whole d ∧ d.toRat - whole d ≤ (b : Rat) := by
        unfold whole; split
        · exact ⟨-1, 0, Or.inr ⟨rfl, rfl⟩, by rw [show ((-1 : Int) : Rat) = -1 from rfl]; grind, by rw [show ((0 : Int) : Rat) = 0 from rfl]; grind⟩
        · exact ⟨0, 1, Or.inl ⟨rfl, rfl⟩, by rw [show ((0 : Int) : Rat) = 0 from rfl]; grind, by rw [show ((1 : Int) : Rat) = 1 from rfl]; grind⟩
      obtain ⟨a, b, hab, h1, h2⟩ := hb
      refine ⟨a, b, hab, ?_⟩
      unfold F64.sub
      rw [add_of_finite hf hn.1, hn.2, ← Rat.sub_eq_add_neg]
      split
      · rename_i h; rw [h] at h1 h2; rw [zero_toRat]; exact ⟨zero_isFinite _, h1, h2⟩
      · exact ofRat_between (by omega) (by omega) h1 h2
    have hdq : (0 : Rat) < (den : Rat) := by
      have : 0 < den := by omega
      exact_mod_cast this
    have hp := mul_between (x := F64.sub d (F64.trunc d)) (y := F64.ofInt den) (a := a * den) (b := b * den) hs.1 vden.1
      (by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega) (by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
      (by rw [vden.2, Rat.intCast_mul]; exact Rat.mul_le_mul_of_nonneg_right hs.2.1 (Rat.le_of_lt hdq))
      (by rw [vden.2, Rat.intCast_mul]; exact Rat.mul_le_mul_of_nonneg_right hs.2.2 (Rat.le_of_lt hdq))
    have hr := round_val m hp.1
    have hb := rq_between m hp.2.1 hp.2.2
    -- without a rest nothing is carried
    have small : ∀ r', rq m (F64.mul (F64.sub d (F64.trunc d)) (F64.ofInt den)).toRat = r' → r' ≠ 0 → (whole d).natAbs < 2 ^ 53 - 1 := by
      intro r' hr0 hne; rw [← hr0] at hne
      rcases int_or_small hf with ⟨t, ht⟩ | h
      · exfalso; apply hne
        have hv : HasVal d (t : Rat) := ⟨hf, ht⟩
        have h1 := sub_ints hv (trunc_int hv) (by omega)
        rw [show t - t = 0 by omega] at h1
        have h2 : (F64.mul (F64.sub d (F64.trunc d)) (F64.ofInt den)).toRat = 0 := by
          rw [mul_of_finite h1.1 vden.1, h1.2, show ((0 : Int) : Rat) * (F64.ofInt den).toRat = 0 by rw [show ((0 : Int) : Rat) = 0 from rfl]; grind, if_pos rfl]; exact zero_toRat _
        rw [h2]; have := rq_between (q := 0) m (a := 0) (b := 0) (by decide +kernel) (by decide +kernel); omega
      · have b : ((2 ^ 52 : Nat) : Rat) = ((4503599627370496 : Int) : Rat) := by decide +kernel
        rw [b, abs_eq_ite] at h
        have f1 := Rat.floor_le d.toRat
        have f3 : d.toRat ≤ (d.toRat.ceil : Rat) := Rat.le_ceil
        unfold whole; split
        · rename_i hneg
          rw [if_pos hneg] at h
          have h1 : d.toRat.ceil ≤ 0 := Rat.ceil_le_iff.2 (by rw [show ((0 : Int) : Rat) = 0 from rfl]; grind)
          have h2 : ((-4503599627370496 : Int) : Rat) < (d.toRat.ceil : Rat) := by
            rw [show ((-4503599627370496 : Int) : Rat) = -((4503599627370496 : Int) : Rat) from rfl]; grind
          have h2 : -4503599627370496 < d.toRat.ceil := Rat.intCast_lt_intCast.1 h2
          omega
        · rename_i hneg
          rw [if_neg hneg] at h
          have h1 : 0 ≤ d.toRat.floor := Rat.le_floor_iff.2 (by rw [show ((0 : Int) : Rat) = 0 from rfl]; grind)
          have h2 : (d.toRat.floor : Rat) < ((4503599627370496 : Int) : Rat) := by grind
          have h2 : d.toRat.floor < 4503599627370496 := Rat.intCast_lt_intCast.1 h2
          omega
    unfold doubleTo_
    rw [hmod]
    dsimp only
    rw [ge_ints hr vden, lt0_val hr]
    unfold units
    generalize hr0 : rq m (F64.mul (F64.sub d (F64.trunc d)) (F64.ofInt den)).toRat = r at hr hb ⊢
    have small := small r hr0
    have hr' : -den ≤ r ∧ r ≤ den := by
      rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at hb <;> omega
    have fin : ∀ (c : Int) (fp ip : F64), 0 ≤ r - c * den → r - c * den < den → HasVal fp ((r - c * den : Int) : Rat) → HasVal ip ((whole d + c : Int) : Rat) →
        (if d.isFinite = true ∧ I64 ((whole d * den + r) / den) then
          (if (!(F64.le dmin ip && F64.lt ip dmin.neg)) = true then ((⟨-1, none, none⟩ : Two), timeTOverflow_ s) else (⟨0, some ip.truncInt, some fp.truncInt⟩, s)) = (⟨0, some ((whole d * den + r) / den), some ((whole d * den + r) % den)⟩, s)
        else (if (!(F64.le dmin ip && F64.lt ip dmin.neg)) = true then ((⟨-1, none, none⟩ : Two), timeTOverflow_ s) else (⟨0, some ip.truncInt, some fp.truncInt⟩, s)) = (⟨-1, none, none⟩, s.set TIME_T)) := by
      intro c fp ip h1 h2 v1 v2
      have e : whole d * den + r = (r - c * den) + den * (whole d + c) := by rw [Int.mul_add, Int.mul_comm den, Int.mul_comm den]; omega
      rw [e, Int.add_mul_ediv_left _ _ (by omega), Int.add_mul_emod_self_left, Int.ediv_eq_zero_of_lt h1 h2, Int.emod_eq_of_lt h1 h2, Int.zero_add,
        range_val v2, truncInt_of_int v1.2, truncInt_of_int v2.2]
      by_cases hi : I64 (whole d + c) <;> simp [hf, hi, timeTOverflow_, TIME_T]
    by_cases c1 : den ≤ r
    · simp only [c1, decide_true, ite_true]
      refine fin 1 _ _ (by omega) (by omega) ?_ (add_ints hw d1_hasVal (by have := small (by omega); omega))
      rw [show r - 1 * den = r - den by omega]; exact sub_ints hr vden (by omega)
    · by_cases c2 : r < 0
      · simp only [c1, c2, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true]
        refine fin (-1) _ _ (by omega) (by omega) ?_ ?_
        · rw [show r - -1 * den = r + den by omega]; exact add_ints hr vden (by omega)
        · rw [show whole d + -1 = whole d - 1 by omega]; exact sub_ints hw d1_hasVal (by have := small (by omega); omega)
      · simp only [c1, c2, decide_false, ite_false, Bool.false_eq_true]
        refine fin 0 _ _ (by omega) (by omega) ?_ ?_
        · rw [show r - 0 * den = r by omega]; exact hr
        · rw [Int.add_zero]; exact hw
  · rw [if_neg (fun h => hf h.1)]
    unfold doubleTo_
    rcases classify d with h | h | h
    · exact absurd h hf
    · have hn : d.isNaN = false := by rw [eq_inf_of_isInf h]; exact inf_isNaN _
      have hmod : modf d = (F64.zero d.sign, d) := by unfold modf; simp [h, hn]
      have h1 : HasVal (F64.mul (F64.zero d.sign) (F64.ofInt den)) 0 := by
        rw [mul_of_finite (zero_isFinite _) vden.1, zero_toRat, Rat.zero_mul, if_pos rfl]; exact hasVal_zero _
      have h2 := round_val m h1.1
      rw [h1.2, show rq m 0 = 0 by have := rq_between (q := 0) m (a := 0) (b := 0) (by decide +kernel) (by decide +kernel); omega] at h2
      rw [hmod]; dsimp only
      rw [ge_ints h2 vden, lt0_val h2]
      simp only [show ¬ den ≤ 0 by omega, show ¬ (0 : Int) < 0 by decide, decide_false, Bool.false_eq_true, ite_false]
      rw [range_inf h]; rfl
    · have hmod : modf d = (d, d) := by unfold modf; simp [h]
      have h1 : (F64.mul d (F64.ofInt den)).isNaN = true := by
        have : F64.mul d (F64.ofInt den) = qnan := by simp [F64.mul, h]
        rw [this]; decide +kernel
      have h2 := round_nan m h1
      rw [hmod]; dsimp only
      have h3 : F64.ge (round_ (F64.mul d (F64.ofInt den)) m) (F64.ofInt den) = false := by simp [F64.ge, F64.le, F64.lt, F64.eq, h2]
      have h4 : F64.lt (round_ (F64.mul d (F64.ofInt den)) m) d0 = false := by simp [F64.lt, h2]
      rw [h3, h4]
      simp only [Bool.false_eq_true, ite_false]
      rw [range_nan h]; rfl

end PyLean.CoreLibs.Ptm
