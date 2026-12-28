import PyLean.CoreLibs.CalStat.SqrtMain

/-!
`_sqrtprod(x, y)` of `Lib/statistics.py:1772-1795`, for every pair of floats that are not negative.
-/

namespace PyLean.CoreLibs.CalStat.SqrtP

open PyLean
open PyLean.Binary64
open PyLean.Binary64.F64 (abs_eq_ite abs_neg rep_neg)
open PyLean.MathInt (rep_onGrid)

/-! ### Overflow and underflow of the product -/

theorem ofRat_big {q : Rat} (h : overflowLimit ≤ q) : Flt.ofRat q = .inf false := by
  have q0 : 0 < q := by have := lim_pos; grind
  obtain ⟨hn, hd, hv⟩ := natAbs_div_den (Rat.ne_of_gt q0)
  rw [if_neg (by grind)] at hv
  have hN := (roundPos_none_iff hn hd).2 (by rw [hv]; exact h)
  unfold Flt.ofRat
  rw [if_neg (Rat.ne_of_gt q0), roundMag_eq]
  unfold roundPos at hN
  dsimp only at hN ⊢
  generalize q.num.natAbs = n at *
  generalize q.den = d at *
  obtain ⟨s1, s2, s3⟩ := roundExp_spec binary64 (by decide) hn hd
  generalize roundExp binary64 n d = e at *
  obtain ⟨d1, d2, d3⟩ := divPow2_spec (n := n) hd e
  have hc := roundInt_cases (divPow2 n d e).1 (divPow2 n d e).2.1 (divPow2 n d e).2.2
  have hp := pw_pos e
  have ha : pw (e + 52) ≤ (n : Rat) / d → 2 ^ 52 ≤ (divPow2 n d e).1 := by
    intro h
    have f1 := (frac_facts d1 d2).2.1
    have h1 : ((2 ^ 52 : Nat) : Rat) ≤ (n : Rat) / d / pw e := by
      apply Rat.not_lt.1; intro hc
      rw [Rat.div_lt_iff hp, ← pw_natCast, ← pw_add, Int.add_comm] at hc
      exact absurd h (Rat.not_le.2 hc)
    have : ((2 ^ 52 : Nat) : Rat) < (((divPow2 n d e).1 + 1 : Nat) : Rat) := by push_cast; push_cast at h1; grind
    have := Rat.natCast_lt_natCast.1 this
    omega
  generalize roundInt _ _ _ = m at *
  have key : m ≠ 0 ∧ pw 1024 ≤ (m : Rat) * pw e := by
    by_cases hm : m = 2 ^ 53
    · subst hm
      simp only [binary64, ite_true] at hN
      have he : 971 ≤ e := by
        apply Classical.byContradiction; intro hc
        rw [if_neg (by simp; omega)] at hN; cases hN
      refine ⟨by decide, ?_⟩
      rw [← pw_natCast, ← pw_add]; exact pw_le (by omega)
    · rw [if_neg (c := m = 2 ^ binary64.p) hm] at hN
      have he : 972 ≤ e := by
        apply Classical.byContradiction; intro hc
        rw [if_neg (by simp [binary64]; omega)] at hN; cases hN
      have h52 : pw (e + 52) ≤ (n : Rat) / d := by
        rcases s2 with h | h
        · have : e = -1074 := h
          omega
        · exact h
      have := ha h52
      have hm2 : 2 ^ 52 ≤ m := by omega
      refine ⟨by omega, ?_⟩
      have h3 : pw 1024 ≤ pw (52 + e) := pw_le (by omega)
      have h4 : pw (52 + e) = ((2 ^ 52 : Nat) : Rat) * pw e := by rw [pw_add, show (52 : Int) = ((52 : Nat) : Int) from rfl, pw_natCast]
      have h5 : ((2 ^ 52 : Nat) : Rat) * pw e ≤ (m : Rat) * pw e := Rat.mul_le_mul_of_nonneg_right (by exact_mod_cast hm2) (Rat.le_of_lt hp)
      grind
  rw [if_neg key.1, pow2_eq, pow2_eq, if_pos key.2]
  simp; grind

theorem ofRat_small {q : Rat} (q0 : 0 < q) (h : q ≤ eta) : Flt.ofRat q = .zero false := by
  obtain ⟨hn, hd, hv⟩ := natAbs_div_den (Rat.ne_of_gt q0)
  rw [if_neg (by grind)] at hv
  unfold Flt.ofRat
  rw [if_neg (Rat.ne_of_gt q0), roundMag_eq]
  dsimp only
  generalize q.num.natAbs = n at *
  generalize q.den = d at *
  obtain ⟨s1, s2, s3⟩ := roundExp_spec binary64 (by decide) hn hd
  generalize roundExp binary64 n d = e at *
  have he : e = -1074 := by
    rcases s2 with h1 | h1
    · exact h1
    · have h2 : pw (e + 52) ≤ q := by rw [← hv]; exact h1
      have h3 : pw (-1074) ≤ pw (e + 52) := pw_le (by have : -1074 ≤ e := s3
                                                      omega)
      rw [two_eta] at h3
      have := eta_pos
      grind
  subst he
  obtain ⟨d1, d2, d3⟩ := divPow2_spec (n := n) hd (-1074)
  have hc := roundInt_cases (divPow2 n d (-1074)).1 (divPow2 n d (-1074)).2.1 (divPow2 n d (-1074)).2.2
  obtain ⟨f0, f1, f2, f3, f4⟩ := frac_facts d1 d2
  rw [hv] at d3
  have hx : q / pw (-1074) ≤ 1 / 2 := by
    apply Rat.not_lt.1; intro hc
    have : 1 / 2 * pw (-1074) < q / pw (-1074) * pw (-1074) := Rat.mul_lt_mul_of_pos_right hc (pw_pos _)
    rw [Rat.div_mul_cancel (pw_ne _), two_eta] at this
    grind
  have ha : (divPow2 n d (-1074)).1 = 0 := by
    have : ((divPow2 n d (-1074)).1 : Rat) < ((1 : Nat) : Rat) := by push_cast; grind
    have := Rat.natCast_lt_natCast.1 this
    omega
  rw [ha] at hc d3
  have hm : roundInt 0 (divPow2 n d (-1074)).2.1 (divPow2 n d (-1074)).2.2 = 0 := by
    rcases hc with ⟨c, h⟩ | ⟨c, c2, h⟩ | ⟨c, c2, h⟩ | ⟨c, c2, h⟩
    · have := f2 c; exfalso; simp at d3; grind
    · simp at c2
    · exact h
    · exact h
  rw [ha, if_pos hm]
  simp; grind

/-! ### The statement -/

/-- `t` is the square root of `q`, up to `2 ** -97` of `q` and `2 ** -1072`. -/
def Root (q t : Rat) : Prop := 0 < t ∧ Rat.abs (t * t - q) ≤ pw (-97) * q + pw (-1072)

/-- **`_sqrtprod(x, y)`** for floats that are not negative. `Flt.ofRat` is the nearest float, `R q` its value; the product is taken exactly.
The product in the range of the floats: the float nearest to a number that is the root of the product up to `2 ** -97`.
A product that overflows: that for a quarter of the exponent range lower, times `2 ** 512`, which is exact. A product that rounds to zero:
that for the product times `2 ** 1074`, divided by `2 ** 537` and rounded. Then the zeros, infinities and NaN. -/
def SqrtprodValueOf (f : Flt → Flt → Py Flt) : Prop :=
  (∀ a b : Rat, 0 < a → 0 < b → IsFloat a → IsFloat b →
    (pw (-1075) < a * b → a * b < overflowLimit → ∃ t, Root (a * b) t ∧ f (.fin a) (.fin b) = .ok (Flt.ofRat t)) ∧
    (overflowLimit ≤ a * b → ∃ t, Root (a * b * pw (-1024)) t ∧ f (.fin a) (.fin b) = .ok (.fin (R t * pw 512))) ∧
    (a * b ≤ pw (-1075) → ∃ t, Root (a * b * pw 1074) t ∧ f (.fin a) (.fin b) = .ok (Flt.ofRat (R t / pw 537)))) ∧
  (∀ (y : Flt), y.isFinite = true → ∀ s, f (.zero s) y = .ok (.zero (s != y.signBit)) ∧ f y (.zero s) = .ok (.zero (s != y.signBit))) ∧
  (∀ b : Rat, 0 < b → f (.inf false) (.fin b) = .ok (.inf false) ∧ f (.fin b) (.inf false) = .ok (.inf false)) ∧
  f (.inf false) (.inf false) = .ok (.inf false) ∧
  (∀ s, f (.inf false) (.zero s) = .ok .nan ∧ f (.zero s) (.inf false) = .ok .nan) ∧
  ∀ y, f .nan y = .ok .nan ∧ f y .nan = .ok .nan

theorem scaleDown : Flt.ofRat (Flt.pow2 (-512)) = .fin (pw (-512)) := by
  rw [pow2_eq]; exact ofRat_exact (pw_ne _) (pwRep (by omega)) (by rw [pow2_eq]; decide +kernel)
theorem scaleUp : Flt.ofRat (Flt.pow2 537) = .fin (pw 537) := by
  rw [pow2_eq]; exact ofRat_exact (pw_ne _) (pwRep (by omega)) (by rw [pow2_eq]; decide +kernel)

/-- A product that is a float is exact. -/
theorem mul_exact {a b : Rat} (h0 : 0 < a * b) (hr : Rep binary64 (a * b)) (h : a * b < pw 1024) : Flt.mul (.fin a) (.fin b) = .fin (a * b) := by
  show (match Flt.ofRat (a * b) with | .zero _ => Flt.zero (decide (a * b < 0)) | r => r) = _
  rw [ofRat_exact (Rat.ne_of_gt h0) hr (by rw [pow2_eq, abs_of_nonneg (Rat.le_of_lt h0)]; exact h)]

/-- Scaling down is exact away from the subnormal numbers. -/
theorem rep_down {a : Rat} {k : Nat} (h : Rep binary64 a) (ha : pw (-1022 + k) ≤ a) : Rep binary64 (pw (-k) * a) := by
  have hg := grid_top (j := -1074 + k) (by omega) h (by rw [show (52 : Int) + (-1074 + k) = -1022 + k by omega]; exact ha)
  obtain ⟨M, E, hM, hE, hq⟩ := h
  have hp := pw_pos E
  have p0 := pw_pos (-1022 + k)
  have hn : (0 : Rat) ≤ M * pw E := Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt hp)
  have hv : a = M * pw E := by rcases hq with h | h <;> grind
  have := MathInt.mant_lt_pw (E := E) hM
  have hh : -1074 + k ≤ E := by
    apply Classical.byContradiction; intro hc
    have : pw (53 + E) ≤ pw (-1022 + k) := pw_le (by omega)
    grind
  refine ⟨M, E - k, hM, by show (-1074 : Int) ≤ _; omega, .inl ?_⟩
  rw [hv, show E - (k : Int) = -k + E by omega, pw_add]; grind

theorem rep_up {a : Rat} {k : Nat} (h0 : 0 ≤ a) (h : Rep binary64 a) : Rep binary64 (pw k * a) := by
  obtain ⟨M, E, hM, hE, hq⟩ := h
  have hn : (0 : Rat) ≤ M * pw E := Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (pw_pos _))
  have hv : a = M * pw E := by rcases hq with h | h <;> grind
  have : (-1074 : Int) ≤ E := hE
  refine ⟨M, k + E, hM, by show (-1074 : Int) ≤ _; omega, .inl ?_⟩
  rw [hv, pw_add]; grind

theorem c97 : pw (-97) = 1 / 158456325028528675187087900672 := by decide +kernel
theorem c1072 : pw (-1072) = 8 * eta := by decide +kernel

theorem mid_root {a b : Rat} (n : Nat) (h1 : eta < a * b) (h2 : a * b < overflowLimit) :
    ∃ t, Root (a * b) t ∧ pw (-542) ≤ t ∧ t < pw 514 ∧ sqrtprodGo (n + 1) (.fin a) (.fin b) = .ok (Flt.ofRat t) := by
  obtain ⟨t, t0, t1, t2, t3⟩ := go_mid n h1 h2
  exact ⟨t, ⟨by have := pw_pos (-542); grind, by rw [c97, c1072]; exact t1⟩, t0, t2, t3⟩

theorem zero_sign {q : Rat} {s : Bool} (h : Flt.ofRat q = .zero s) (h0 : 0 < q) : s = false := by
  unfold Flt.ofRat at h
  rw [if_neg (Rat.ne_of_gt h0)] at h
  dsimp only at h
  split at h
  · injection h with h; rw [← h]; simp; grind
  · split at h <;> cases h

theorem div_fin {a b : Rat} (h : 0 < a / b) : Flt.div (.fin a) (.fin b) = Flt.ofRat (a / b) := by
  show (match Flt.ofRat (a / b) with | .zero _ => Flt.zero (decide (a / b < 0)) | r => r) = _
  cases hz : Flt.ofRat (a / b) <;> try rfl
  rw [zero_sign hz h]; simp; grind

theorem mathSqrt_big {a b : Rat} (h : overflowLimit ≤ a * b) : mathSqrt (Flt.mul (.fin a) (.fin b)) = .ok (.inf false) := by
  have : Flt.mul (.fin a) (.fin b) = .inf false := by
    show (match Flt.ofRat (a * b) with | .zero _ => Flt.zero (decide (a * b < 0)) | r => r) = _
    rw [ofRat_big h]
  rw [this]; rfl

theorem mathSqrt_small {a b : Rat} (h0 : 0 < a * b) (h : a * b ≤ eta) : mathSqrt (Flt.mul (.fin a) (.fin b)) = .ok (.zero false) := by
  have : Flt.mul (.fin a) (.fin b) = .zero false := by
    show (match Flt.ofRat (a * b) with | .zero _ => Flt.zero (decide (a * b < 0)) | r => r) = _
    rw [ofRat_small h0 h]; simp; grind
  rw [this]; rfl

theorem go_big (n : Nat) {a b : Rat} (h : overflowLimit ≤ a * b) {r : Flt}
    (hr : sqrtprodGo n (Flt.mul (.fin (pw (-512))) (.fin a)) (Flt.mul (.fin (pw (-512))) (.fin b)) = .ok r) :
    sqrtprodGo (n + 1) (.fin a) (.fin b) = .ok (Flt.div r (.fin (pw (-512)))) := by
  unfold sqrtprodGo
  rw [mathSqrt_big h, scaleDown]
  simp only [bind, Except.bind, Flt.isFinite, Flt.isInf, Bool.not_false, Bool.and_true, ite_true]
  rw [hr]; rfl

theorem go_small (n : Nat) {a b : Rat} (h0 : 0 < a * b) (h : a * b ≤ eta) {r : Flt}
    (hr : sqrtprodGo n (Flt.mul (.fin (pw 537)) (.fin a)) (Flt.mul (.fin (pw 537)) (.fin b)) = .ok r) :
    sqrtprodGo (n + 1) (.fin a) (.fin b) = .ok (Flt.div r (.fin (pw 537))) := by
  unfold sqrtprodGo
  rw [mathSqrt_small h0 h, scaleUp]
  simp only [bind, Except.bind, Flt.isFinite, Flt.truthy, Bool.not_true, Bool.not_false, Bool.and_true, Bool.false_eq_true, ite_true, ite_false]
  rw [hr]; rfl

theorem float_top {a : Rat} (h0 : 0 < a) (h : IsFloat a) : a ≤ pw 1024 - pw 971 :=
  rep_below (j := 971) (by omega) h.1 (by have := h.2; rw [abs_of_nonneg (Rat.le_of_lt h0)] at this; exact this)
theorem float_low {a : Rat} (h0 : 0 < a) (h : IsFloat a) : pw (-1074) ≤ a := by
  have := grid_step (MathInt.onGrid_zero (-1074)) (rep_onGrid h.1) h0; grind

theorem mul_mono {a b c d : Rat} (h1 : a ≤ c) (h2 : b ≤ d) (h3 : 0 ≤ b) (h4 : 0 ≤ c) : a * b ≤ c * d :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h1 h3) (Rat.mul_le_mul_of_nonneg_left h2 h4)

theorem R_fin_of {t : Rat} (h1 : pw (-542) ≤ t) (h2 : t < pw 514) : Flt.ofRat t = .fin (R t) ∧ Rat.abs (t - R t) ≤ 1 / 9007199254740992 * t ∧ 0 < R t ∧ Rep binary64 (R t) := by
  have p := pw_pos (-542)
  have e1 : eta < pw (-542) := by decide +kernel
  have l : Rat.abs t < overflowLimit := by
    rw [abs_of_nonneg (by grind)]; have : pw 514 < overflowLimit := by decide +kernel
    grind
  have r := R_ge (by grind) l
  refine ⟨fin_ofRat (by grind) l, ?_, by have := eta_pos; grind, R_rep l⟩
  rcases R_err l with h | h
  · have : eta ≤ 1 / 9007199254740992 * pw (-542) := by decide +kernel
    grind
  · rwa [abs_of_nonneg (a := t) (by grind)] at h

theorem big_case {a b : Rat} (n : Nat) (a0 : 0 < a) (b0 : 0 < b) (fa : IsFloat a) (fb : IsFloat b) (h : overflowLimit ≤ a * b) :
    ∃ t, Root (a * b * pw (-1024)) t ∧ pw (-542) ≤ t ∧ t < pw 514 ∧ sqrtprodGo (n + 2) (.fin a) (.fin b) = .ok (.fin (R t * pw 512)) := by
  have ta := float_top a0 fa
  have tb := float_top b0 fb
  have p512 := pw_pos (-512)
  have low : ∀ x y : Rat, 0 < x → 0 < y → y ≤ pw 1024 - pw 971 → overflowLimit ≤ x * y → pw (-1022 + (512 : Nat)) ≤ x := by
    intro x y x0 y0 hy hxy
    apply Rat.not_lt.1; intro hc
    have := mul_mono (Rat.le_of_lt hc) hy (Rat.le_of_lt y0) (Rat.le_of_lt (pw_pos _))
    have : pw (-1022 + (512 : Nat)) * (pw 1024 - pw 971) < overflowLimit := by decide +kernel
    grind
  have ra := rep_down (k := 512) fa.1 (low a b a0 b0 tb h)
  have rb := rep_down (k := 512) fb.1 (low b a b0 a0 ta (by rw [Rat.mul_comm]; exact h))
  have a1 := Rat.mul_pos p512 a0
  have b1 := Rat.mul_pos p512 b0
  have ta1 := Rat.mul_le_mul_of_nonneg_left ta (Rat.le_of_lt p512)
  have tb1 := Rat.mul_le_mul_of_nonneg_left tb (Rat.le_of_lt p512)
  have c0 : pw (-512) * (pw 1024 - pw 971) = pw 512 - pw 459 := by decide +kernel
  have c1 : pw 512 - pw 459 < pw 1024 := by decide +kernel
  rw [c0] at ta1 tb1
  have ma := mul_exact a1 ra (by grind)
  have mb := mul_exact b1 rb (by grind)
  have pp : pw (-512) * a * (pw (-512) * b) = a * b * pw (-1024) := by
    rw [show pw (-1024) = pw (-512) * pw (-512) by rw [← pw_add]; rfl]; grind
  have top := mul_mono ta1 tb1 (Rat.le_of_lt b1) (by decide +kernel)
  have c2 : (pw 512 - pw 459) * (pw 512 - pw 459) < overflowLimit := by decide +kernel
  have bot : eta < a * b * pw (-1024) := by
    have := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (pw_pos (-1024)))
    have : eta < overflowLimit * pw (-1024) := by decide +kernel
    grind
  obtain ⟨t, t0, t1, t2, t3⟩ := mid_root (a := pw (-512) * a) (b := pw (-512) * b) n (by rw [pp]; exact bot) (by grind)
  obtain ⟨r1, r2, r3, r4⟩ := R_fin_of t1 t2
  have t5 : t < pw 512 - pw 458 := by
    apply Rat.not_le.1; intro hc
    have h3 := mul_mono hc hc (by decide +kernel) (Rat.le_of_lt t0.1)
    have h4 := (abs_iff.1 t0.2).2
    have h5 : pw (-97) * (pw (-512) * a * (pw (-512) * b)) ≤ pw (-97) * ((pw 512 - pw 459) * (pw 512 - pw 459)) := Rat.mul_le_mul_of_nonneg_left top (Rat.le_of_lt (pw_pos _))
    have : (pw 512 - pw 459) * (pw 512 - pw 459) + pw (-97) * ((pw 512 - pw 459) * (pw 512 - pw 459)) + pw (-1072) < (pw 512 - pw 458) * (pw 512 - pw 458) := by decide +kernel
    grind
  have y1 : Rep binary64 (pw 512 - pw 459) := ⟨2 ^ 53 - 1, 459, by decide, by decide, .inl (by decide +kernel)⟩
  have l : Rat.abs t < overflowLimit := by
    rw [abs_of_nonneg (Rat.le_of_lt t0.1)]; have : pw 514 < overflowLimit := by decide +kernel
    grind
  have nn := R_nearest l y1
  have e459 : pw 459 = 2 * pw 458 := by decide +kernel
  have p458 := pw_pos 458
  have t6 : R t < pw 512 := by
    rw [abs_eq_ite, abs_eq_ite (t - _)] at nn
    split at nn <;> split at nn <;> grind
  have hq : R t / pw (-512) = R t * pw 512 := by
    rw [Rat.div_def, ← pw_neg]; rfl
  have q0 : 0 < R t * pw 512 := Rat.mul_pos r3 (pw_pos _)
  refine ⟨t, by rw [← pp]; exact t0, t1, t2, ?_⟩
  rw [go_big (n + 1) h (by rw [ma, mb]; exact t3), r1, div_fin (by rw [hq]; exact q0), hq]
  refine congrArg Except.ok (ofRat_exact (Rat.ne_of_gt q0) (by rw [Rat.mul_comm]; exact rep_up (k := 512) (Rat.le_of_lt r3) r4) ?_)
  rw [pow2_eq, abs_of_nonneg (Rat.le_of_lt q0), show pw 1024 = pw 512 * pw 512 by rw [← pw_add]; rfl]
  exact Rat.mul_lt_mul_of_pos_right t6 (pw_pos _)

theorem small_case {a b : Rat} (n : Nat) (a0 : 0 < a) (b0 : 0 < b) (fa : IsFloat a) (fb : IsFloat b) (h : a * b ≤ eta) :
    ∃ t, Root (a * b * pw 1074) t ∧ sqrtprodGo (n + 2) (.fin a) (.fin b) = .ok (Flt.ofRat (R t / pw 537)) := by
  have la := float_low a0 fa
  have lb := float_low b0 fb
  have p537 := pw_pos 537
  have up : ∀ x y : Rat, 0 < x → pw (-1074) ≤ y → x * y ≤ eta → x ≤ 1 / 2 := by
    intro x y x0 hy hxy
    have h1 := Rat.mul_le_mul_of_nonneg_left hy (Rat.le_of_lt x0)
    rw [two_eta] at h1
    have h2 : x * eta ≤ 1 / 2 * eta := by grind
    exact Rat.le_of_mul_le_mul_right h2 eta_pos
  have ua := up a b a0 lb h
  have ub := up b a b0 la (by rw [Rat.mul_comm]; exact h)
  have ra := rep_up (k := 537) (Rat.le_of_lt a0) fa.1
  have rb := rep_up (k := 537) (Rat.le_of_lt b0) fb.1
  have ta1 := Rat.mul_le_mul_of_nonneg_left ua (Rat.le_of_lt p537)
  have tb1 := Rat.mul_le_mul_of_nonneg_left ub (Rat.le_of_lt p537)
  have c1 : pw 537 * (1 / 2) < pw 1024 := by decide +kernel
  have ma := mul_exact (Rat.mul_pos p537 a0) ra (by grind)
  have mb := mul_exact (Rat.mul_pos p537 b0) rb (by grind)
  have pp : pw 537 * a * (pw 537 * b) = a * b * pw 1074 := by
    rw [show pw 1074 = pw 537 * pw 537 by rw [← pw_add]; rfl]; grind
  have p1 := pw_pos 1074
  have bot : eta < a * b * pw 1074 := by
    have := Rat.mul_le_mul_of_nonneg_right (mul_mono la lb (Rat.le_of_lt (pw_pos _)) (Rat.le_of_lt a0)) (Rat.le_of_lt p1)
    have : eta < pw (-1074) * pw (-1074) * pw 1074 := by decide +kernel
    grind
  have top : a * b * pw 1074 < overflowLimit := by
    have := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt p1)
    have : eta * pw 1074 < overflowLimit := by decide +kernel
    grind
  obtain ⟨t, t0, t1, t2, t3⟩ := mid_root (a := pw 537 * a) (b := pw 537 * b) n (by rw [pp]; exact bot) (by rw [pp]; exact top)
  obtain ⟨r1, r2, r3, r4⟩ := R_fin_of t1 t2
  refine ⟨t, by rw [← pp]; exact t0, ?_⟩
  rw [go_small (n + 1) (Rat.mul_pos a0 b0) h (by rw [ma, mb]; exact t3), r1, div_fin ?_]
  rw [Rat.div_def]; exact Rat.mul_pos r3 (Rat.inv_pos.2 p537)

def SqrtprodValue : Prop := SqrtprodValueOf sqrtprod

theorem sqrtprodValue_proven : SqrtprodValue := by
  refine ⟨fun a b a0 b0 fa fb => ⟨fun h1 h2 => ?_, fun h => ?_, fun h => ?_⟩, ?_, ?_, rfl, ?_, ?_⟩
  · obtain ⟨t, t0, -, -, t3⟩ := mid_root (a := a) (b := b) 3 h1 h2; exact ⟨t, t0, t3⟩
  · obtain ⟨t, t0, -, -, t3⟩ := big_case 2 a0 b0 fa fb h; exact ⟨t, t0, t3⟩
  · exact small_case 2 a0 b0 fa fb h
  · intro y hy s
    cases y <;> first | (cases hy; done) | skip
    · rename_i s2; cases s <;> cases s2 <;> exact ⟨rfl, rfl⟩
    · rename_i q
      exact ⟨rfl, rfl⟩
  · intro b hb
    have e : decide (b < 0) = false := by simp; grind
    constructor <;> (show sqrtprodGo 4 _ _ = _; unfold sqrtprodGo; simp only [Flt.mul, e]; rfl)
  · intro s; exact ⟨rfl, rfl⟩
  · intro y; cases y <;> exact ⟨rfl, rfl⟩

/-- Its accuracy: from `2 ** -900` upwards the square of the result is the product up to `2 ** -52`, no matter whether the product overflows. -/
def SqrtprodNearOf (f : Flt → Flt → Py Flt) : Prop :=
  ∀ a b : Rat, 0 < a → 0 < b → IsFloat a → IsFloat b → pw (-900) ≤ a * b →
    ∃ v, 0 < v ∧ f (.fin a) (.fin b) = .ok (.fin v) ∧ Rat.abs (v * v - a * b) ≤ 1099511627777 / 1099511627776 * pw (-52) * (a * b)

theorem near_sq {t v q : Rat} (t0 : 0 < t) (hq : pw (-960) ≤ q) (h : Rat.abs (t * t - q) ≤ pw (-97) * q + pw (-1072)) (hv : Rat.abs (t - v) ≤ 1 / 9007199254740992 * t) :
    Rat.abs (v * v - q) ≤ 1099511627777 / 1099511627776 * pw (-52) * q := by
  rw [abs_iff] at h hv
  have e1 : pw (-1072) ≤ 1 / 1267650600228229401496703205376 * pw (-960) := by decide +kernel
  have e0 := pw_pos (-960)
  have e2 : pw (-52) = 1 / 4503599627370496 := by decide +kernel
  rw [c97] at h
  rw [e2]
  have m1 : (v - t) * (v + t) ≤ 1 / 9007199254740992 * t * (v + t) := Rat.mul_le_mul_of_nonneg_right (by grind) (by grind)
  have m2 : -(1 / 9007199254740992 * t) * (v + t) ≤ (v - t) * (v + t) := Rat.mul_le_mul_of_nonneg_right (by grind) (by grind)
  have m3 : t * (v + t) ≤ t * (18014398509481985 / 9007199254740992 * t) := Rat.mul_le_mul_of_nonneg_left (by grind) (Rat.le_of_lt t0)
  rw [abs_iff]; constructor <;> grind

theorem eta900 : eta < pw (-900) := by decide +kernel
def SqrtprodNear : Prop := SqrtprodNearOf sqrtprod
theorem sqrtprodNear_proven : SqrtprodNear := by
  intro a b a0 b0 fa fb h
  by_cases hb : a * b < overflowLimit
  · obtain ⟨t, t0, t1, t2, t3⟩ := mid_root (a := a) (b := b) 3 (Std.lt_of_lt_of_le eta900 h) hb
    obtain ⟨r1, r2, r3, r4⟩ := R_fin_of t1 t2
    rw [r1] at t3
    exact ⟨R t, r3, t3, near_sq t0.1 (Rat.le_trans (pw_le (by omega)) h) t0.2 r2⟩
  · have hb := Rat.not_lt.1 hb
    obtain ⟨t, t0, t1, t2, t3⟩ := big_case 2 a0 b0 fa fb hb
    obtain ⟨r1, r2, r3, r4⟩ := R_fin_of t1 t2
    refine ⟨_, Rat.mul_pos r3 (pw_pos _), t3, ?_⟩
    have low : pw (-960) ≤ a * b * pw (-1024) := by
      have := Rat.mul_le_mul_of_nonneg_right hb (Rat.le_of_lt (pw_pos (-1024)))
      have : pw (-960) ≤ overflowLimit * pw (-1024) := by decide +kernel
      grind
    have n := near_sq t0.1 low t0.2 r2
    have c : pw (-1024) * pw 1024 = 1 := by rw [← pw_add]; exact pw_zero
    have n2 := Rat.mul_le_mul_of_nonneg_right n (Rat.le_of_lt (pw_pos 1024))
    rw [← Binary64.abs_mul_pos _ (pw_pos 1024)] at n2
    rw [show ∀ k x p q : Rat, k * (x * p) * q = k * x * (p * q) by intros; grind, c, Rat.mul_one] at n2
    have e : R t * pw 512 * (R t * pw 512) - a * b = (R t * R t - a * b * pw (-1024)) * pw 1024 := by
      rw [show (R t * R t - a * b * pw (-1024)) * pw 1024 = R t * R t * pw 1024 - a * b * (pw (-1024) * pw 1024) by grind, c,
        show pw 1024 = pw 512 * pw 512 by rw [← pw_add]; rfl]
      grind
    rw [e]; exact n2

/-- Both parts. -/
def SqrtprodLawOf (f : Flt → Flt → Py Flt) : Prop := SqrtprodValueOf f ∧ SqrtprodNearOf f
def SqrtprodLaw : Prop := SqrtprodLawOf sqrtprod
theorem sqrtprodLaw_proven : SqrtprodLaw := ⟨sqrtprodValue_proven, sqrtprodNear_proven⟩

end PyLean.CoreLibs.CalStat.SqrtP
