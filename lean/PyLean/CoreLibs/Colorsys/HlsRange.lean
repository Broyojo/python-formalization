import PyLean.CoreLibs.Colorsys.Law

/-!
`hls_to_rgb` for coordinates from 0.0 to 1.0 gives coordinates from 0.0 to 1.0, with every rounding. With `u = 2 ** -54`: `m1` and `m2` are
from 0 to 1, `m1 + (m2-m1)*hue*6.0` is before its last rounding at most `1 + 2 * u`, the middle of 1 and the next float, which rounds to 1.
-/

namespace PyLean.CoreLibs.Colorsys

open PyLean PyLean.Binary64 PyLean.Binary64.F64 PyLean.CoreLibs.Rand.F64Order
open PyLean.MathInt hiding rnd
open PyLean.CoreLibs.Functools.Eff (EM bind_run pure_run)

theorem pws : pw (-53) = 1 / 9007199254740992 ∧ pw (-54) = 1 / 18014398509481984 ∧ pw (-55) = 1 / 36028797018963968 ∧
    pw (-56) = 1 / 72057594037927936 ∧ pw (-57) = 1 / 144115188075855872 ∧ pw 1 = 2 ∧ pw 0 = 1 ∧ pw (-1) = 1 / 2 ∧ pw (-2) = 1 / 4 ∧
    pw (-3) = 1 / 8 := by decide +kernel

/-- `N * 2 ** e` is a float for `N` up to `2 ** 53`. -/
theorem grid {N : Nat} {e : Int} (hN : N ≤ 2 ^ 53) (h1 : -1074 ≤ e) (h2 : e ≤ 900) : ∃ y : F64, y.isFinite = true ∧ y.toRat = (N : Rat) * pw e := by
  by_cases h : N < 2 ^ 53
  · exact ⟨_, ofRat_grid_pos h h1 (by omega)⟩
  · have : N = 2 ^ 53 := by omega
    subst this
    obtain ⟨a, b⟩ := ofRat_grid_pos (N := 1) (e := e + (53 : Nat)) (by decide) (by omega) (by omega)
    refine ⟨_, a, b.trans ?_⟩
    rw [pw_add, pw_natCast]; push_cast; grind

theorem rnd_fin {q : Rat} (z : Bool) (h1 : -4 ≤ q) (h2 : q ≤ 4) : (rnd q z).isFinite = true := by
  obtain ⟨_, _, _, _, c4, _⟩ := consts
  have := rnd_in (A := f4.neg) z (by rw [neg_isFinite]; exact c4.1) c4.1 (by rw [toRat_neg, c4.2]; exact h1) (by rw [c4.2]; exact h2)
  exact this.1

/-- Half an ulp: the error of rounding a number up to `2 ** k`. -/
theorem rnd_err {q : Rat} (z : Bool) {k : Int} (hk : -1000 ≤ k) (hk1 : k ≤ 1) (h1 : -pw k ≤ q) (h2 : q ≤ pw k) :
    q - pw (k - 54) ≤ (rnd q z).toRat ∧ (rnd q z).toRat ≤ q + pw (k - 54) := by
  have p2 : pw k ≤ 2 := by
    have := pw_le hk1
    rwa [pws.2.2.2.2.2.1] at this
  have hf := rnd_fin z (by grind : -4 ≤ q) (by grind)
  have g0 := pw_pos (k - 53)
  have g1 : pw (k - 53) = 2 * pw (k - 54) := by rw [show k - 53 = (k - 54) + 1 by omega, pw_succ]
  have g2 : pw k = 9007199254740992 * pw (k - 53) := by
    have := pw_add ((53 : Nat) : Int) (k - 53)
    rw [pw_natCast, show ((53 : Nat) : Int) + (k - 53) = k by omega] at this
    rw [this]; congr 1
  have near : ∃ y : F64, y.isFinite = true ∧ Rat.abs (q - y.toRat) ≤ pw (k - 54) := by
    have key : ∀ a : Rat, 0 ≤ a → a ≤ pw k → ∃ y : F64, y.isFinite = true ∧ -pw (k - 54) ≤ y.toRat - a ∧ y.toRat - a ≤ pw (k - 54) := by
      intro a a0 a1
      have b1 := Rat.floor_le (a / pw (k - 53) + 1 / 2)
      have b2 := Rat.lt_floor_add_one (a / pw (k - 53) + 1 / 2)
      have e : a / pw (k - 53) * pw (k - 53) = a := by rw [Rat.div_mul_cancel (Rat.ne_of_gt g0)]
      have c0 : 0 ≤ a / pw (k - 53) := div_ge a0 g0
      have c1 : a / pw (k - 53) ≤ 9007199254740992 := by
        apply Classical.byContradiction; intro hc
        have := Rat.mul_lt_mul_of_pos_right (Rat.not_le.1 hc) g0
        rw [e] at this; grind
      generalize hZ : (a / pw (k - 53) + 1 / 2).floor = Z at b1 b2
      push_cast at b2
      have z0 : 0 ≤ Z := by
        have : ((-1 : Int) : Rat) < Z := by push_cast; grind
        have := Rat.intCast_lt_intCast.1 this; omega
      have z1 : Z ≤ 2 ^ 53 := by
        have : (Z : Rat) < ((2 ^ 53 + 1 : Int) : Rat) := by push_cast; grind
        have := Rat.intCast_lt_intCast.1 this; omega
      obtain ⟨y, y1, y2⟩ := grid (N := Z.toNat) (e := k - 53) (by omega) (by omega) (by omega)
      refine ⟨y, y1, ?_⟩
      have cast : ((Z.toNat : Nat) : Rat) = (Z : Rat) := by
        rw [← Rat.intCast_natCast]; congr 1; omega
      rw [cast] at y2
      have m1 := Rat.mul_le_mul_of_nonneg_right b1 (Rat.le_of_lt g0)
      have m2 := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt b2) (Rat.le_of_lt g0)
      rw [Rat.add_mul, e] at m1 m2
      rw [Rat.add_mul] at m2
      rw [y2]
      constructor <;> grind
    by_cases hq : 0 ≤ q
    · obtain ⟨y, y1, y2, y3⟩ := key q hq h2
      exact ⟨y, y1, by rw [abs_eq_ite]; split <;> grind⟩
    · obtain ⟨y, y1, y2, y3⟩ := key (-q) (by grind) (by grind)
      exact ⟨y.neg, by rw [neg_isFinite]; exact y1, by rw [toRat_neg, abs_eq_ite]; split <;> grind⟩
  obtain ⟨y, y1, y2⟩ := near
  have main : Rat.abs (q - (rnd q z).toRat) ≤ pw (k - 54) := by
    unfold rnd at hf ⊢
    by_cases h0 : q = 0
    · rw [ite_eq_left h0, zero_toRat, h0, abs_eq_ite]
      have := pw_pos (k - 54); split <;> grind
    · rw [ite_eq_right h0] at hf ⊢
      exact Rat.le_trans (ofRat_nearest q hf y1) y2
  rw [abs_eq_ite] at main
  split at main <;> constructor <;> grind

/-- A float is not rounded. -/
theorem rnd_exact {q : Rat} (z : Bool) (h : ∃ y : F64, y.isFinite = true ∧ y.toRat = q) (hf : (rnd q z).isFinite = true) : (rnd q z).toRat = q := by
  obtain ⟨y, y1, y2⟩ := h
  have a := rnd_ge y1 (by rw [y2]; exact Rat.le_refl) hf
  have b := rnd_le y1 (by rw [y2]; exact Rat.le_refl) hf
  grind

/-- Up to `1 + 2 ** -53` is rounded to 1 at most: the tie goes to the even one. -/
theorem rnd_le_one {q : Rat} (z : Bool) (h0 : 0 ≤ q) (h : q ≤ 1 + 1 / 9007199254740992) : Unit' (rnd q z) := by
  have hf := rnd_fin z (by grind : -4 ≤ q) (by grind)
  have t : (rnd (1 + 1 / 9007199254740992) false).isFinite = true ∧ (rnd (1 + 1 / 9007199254740992) false).toRat = 1 := by decide +kernel
  have := rnd_mono h hf t.1
  rw [t.2] at this
  have g := rnd_ge consts.1.1 (by rw [consts.1.2]; exact h0) hf
  rw [consts.1.2] at g
  exact ⟨hf, g, this⟩

theorem val_nonneg {x : F64} (hx : x.isFinite = true) (h0 : 0 ≤ x.toRat) : x.toRat = (x.mant : Rat) * pw x.lsbExp := by
  have h := toRat_of_finite hx
  have p : 0 ≤ (x.mant : Rat) * pw x.lsbExp := grid_nonneg _ _
  split at h <;> grind

theorem pw_split {a b : Int} (h : b ≤ a) : pw a = ((2 ^ (a - b).toNat : Nat) : Rat) * pw b := by
  rw [← pw_natCast, ← pw_add]; congr 1; omega

/-- A float above `2 ** j` is a multiple of `2 ** (j - 52)`. -/
theorem multiple {x : F64} (hx : x.isFinite = true) {j : Int} (h : pw j < x.toRat) : ∃ M : Nat, x.toRat = (M : Rat) * pw (j - 52) := by
  have hv := val_nonneg hx (by have := pw_pos j; grind)
  have : j - 52 ≤ x.lsbExp := by
    apply Classical.byContradiction; intro hc
    have a := pw_le (show x.lsbExp + (53 : Nat) ≤ j by omega)
    rw [pw_add, pw_natCast] at a
    have b : (x.mant : Rat) ≤ ((2 ^ 53 : Nat) : Rat) := Rat.natCast_le_natCast.2 (Nat.le_of_lt (mant_lt x))
    have := Rat.mul_le_mul_of_nonneg_right b (Rat.le_of_lt (pw_pos x.lsbExp))
    grind
  refine ⟨x.mant * 2 ^ (x.lsbExp - (j - 52)).toNat, ?_⟩
  rw [hv, pw_split this]; push_cast; grind

theorem double {l : F64} (hl : Unit' l) : (F64.mul f2 l).isFinite = true ∧ (F64.mul f2 l).toRat = 2 * l.toRat := by
  obtain ⟨_, _, _, c2, _⟩ := consts
  have hf := rnd_fin (q := 2 * l.toRat) (f2.sign != l.sign) (by have := hl.2.1; grind) (by have := hl.2.2; grind)
  rw [mul_eq c2.1 hl.1, c2.2]
  refine ⟨hf, rnd_exact _ ?_ hf⟩
  obtain ⟨y, y1, y2⟩ := grid (N := l.mant) (e := l.lsbExp + 1) (Nat.le_of_lt (mant_lt l)) (by have := lsbExp_ge l; omega) (by
    apply Classical.byContradiction; intro hc
    have hv := val_nonneg hl.1 hl.2.1
    have := mant_canon l
    have m : ((2 ^ 52 : Nat) : Rat) ≤ l.mant := Rat.natCast_le_natCast.2 (by omega)
    have p := pw_le (show 0 ≤ l.lsbExp by omega)
    have := Rat.mul_le_mul_of_nonneg_right m (Rat.le_of_lt (pw_pos l.lsbExp))
    rw [pws.2.2.2.2.2.2.1] at p
    push_cast at this
    have := hl.2.2
    grind)
  exact ⟨y, y1, by rw [y2, pw_succ, val_nonneg hl.1 hl.2.1]; grind⟩

/-- `l + s - 1` is a float for `1/2 < l`. -/
theorem sum_less_one {l s : F64} (hl : Unit' l) (hs : Unit' s) (h : 1 / 2 < l.toRat) (h1 : 1 ≤ l.toRat + s.toRat) :
    ∃ y : F64, y.isFinite = true ∧ y.toRat = l.toRat + s.toRat - 1 := by
  obtain ⟨M, hM⟩ := multiple hl.1 (j := -1) (by rw [pws.2.2.2.2.2.2.2.1]; exact h)
  rw [show (-1 : Int) - 52 = -53 by decide] at hM
  have hv := val_nonneg hs.1 hs.2.1
  have l1 := hl.2.2
  have s1 := hs.2.2
  have one : (1 : Rat) = ((2 ^ 53 : Nat) : Rat) * pw (-53) := by rw [pws.1]; push_cast; grind
  by_cases he : -53 ≤ s.lsbExp
  · have hs' : s.toRat = ((s.mant * 2 ^ (s.lsbExp - -53).toNat : Nat) : Rat) * pw (-53) := by rw [hv, pw_split he]; push_cast; grind
    generalize s.mant * 2 ^ (s.lsbExp - -53).toNat = N at hs'
    have p := pw_pos (-53)
    have cancel : ∀ a b : Nat, (a : Rat) * pw (-53) ≤ (b : Rat) * pw (-53) → a ≤ b := fun a b hab => by
      apply Classical.byContradiction; intro hc
      have : (b : Rat) < a := Rat.natCast_lt_natCast.2 (by omega)
      have := Rat.mul_lt_mul_of_pos_right this p
      grind
    have b1 : 2 ^ 53 ≤ M + N := cancel _ _ (by rw [← one]; push_cast; rw [Rat.add_mul, ← hM, ← hs']; exact h1)
    have b2 : N ≤ 2 ^ 53 := cancel _ _ (by rw [← one, ← hs']; exact s1)
    have b3 : M ≤ 2 ^ 53 := cancel _ _ (by rw [← one, ← hM]; exact l1)
    obtain ⟨y, y1, y2⟩ := grid (N := M + N - 2 ^ 53) (e := -53) (by omega) (by decide) (by decide)
    refine ⟨y, y1, ?_⟩
    have c := congrArg (fun n : Nat => (n : Rat)) (show (M + N - 2 ^ 53) + 2 ^ 53 = M + N by omega)
    simp only [Rat.natCast_add] at c
    rw [y2, hM, hs', one]
    have := congrArg (· * pw (-53)) c
    simp only [Rat.add_mul] at this
    grind
  · have hb : M ≤ 2 ^ 53 := by
      apply Classical.byContradiction; intro hc
      have : ((2 ^ 53 : Nat) : Rat) < M := Rat.natCast_lt_natCast.2 (by omega)
      have := Rat.mul_lt_mul_of_pos_right this (pw_pos (-53))
      grind
    have p := pw_pos s.lsbExp
    have hk := pw_split (show s.lsbExp ≤ -53 by omega)
    generalize hT : 2 ^ (-53 - s.lsbExp).toNat = T at hk
    have rest : 1 - l.toRat = (((2 ^ 53 - M) * T : Nat) : Rat) * pw s.lsbExp := by
      have c : ((2 ^ 53 - M : Nat) : Rat) + M = ((2 ^ 53 : Nat) : Rat) := by rw [← Rat.natCast_add]; congr 1; omega
      have := congrArg (· * pw (-53)) c
      simp only [Rat.add_mul] at this
      rw [Rat.natCast_mul, Rat.mul_assoc, ← hk]
      grind
    generalize (2 ^ 53 - M) * T = K at rest
    have hK : K ≤ s.mant := by
      apply Classical.byContradiction; intro hc
      have : (s.mant : Rat) < K := Rat.natCast_lt_natCast.2 (by omega)
      have := Rat.mul_lt_mul_of_pos_right this p
      grind
    obtain ⟨y, y1, y2⟩ := grid (N := s.mant - K) (e := s.lsbExp) (by have := mant_lt s; omega) (lsbExp_ge s) (by omega)
    refine ⟨y, y1, ?_⟩
    have c : ((s.mant - K : Nat) : Rat) + K = (s.mant : Rat) := by rw [← Rat.natCast_add]; congr 1; omega
    have := congrArg (· * pw s.lsbExp) c
    simp only [Rat.add_mul] at this
    rw [y2]
    grind

/-- What the interpolation needs of `m1` and `m2`. -/
def Ends (m1 m2 : F64) : Prop := Unit' m1 ∧ Unit' m2 ∧ (m1.toRat ≤ m2.toRat ∨ 1 / 4 ≤ m2.toRat)

theorem ends_low {l s : F64} (hl : Unit' l) (hs : Unit' s) (h : l.toRat ≤ 1 / 2) :
    Ends (F64.sub (F64.mul f2 l) (F64.mul l (F64.add f1 s))) (F64.mul l (F64.add f1 s)) := by
  obtain ⟨c0, _, c1, c2, _⟩ := consts
  obtain ⟨d1, d2⟩ := double hl
  have ha := add_in (A := f1) (B := f2) (hx := (⟨c1.1, by rw [c1.2]; exact Rat.le_refl, by rw [c1.2]; exact Rat.le_refl⟩ : In 1 1 f1)) hs c1.1 c2.1
    (by rw [c1.2]; grind) (by rw [c2.2]; grind)
  rw [c1.2, c2.2] at ha
  generalize F64.add f1 s = a at ha
  have l0 := hl.2.1
  have q1 := Rat.mul_le_mul_of_nonneg_left ha.2.1 l0
  have q2 := Rat.mul_le_mul_of_nonneg_left ha.2.2 l0
  have hm : In l.toRat (F64.mul f2 l).toRat (F64.mul l a) := by
    rw [mul_eq hl.1 ha.1]; exact rnd_in _ hl.1 d1 (by grind) (by rw [d2]; grind)
  rw [d2] at hm
  generalize F64.mul l a = m2 at hm
  have hm1 : In 0 l.toRat (F64.sub (F64.mul f2 l) m2) := by
    rw [sub_eq d1 hm.1, d2]
    have := rnd_in (q := 2 * l.toRat - m2.toRat) ((F64.mul f2 l).sign && m2.neg.sign) c0.1 hl.1 (by rw [c0.2]; have := hm.2.2; grind) (by have := hm.2.1; grind)
    rwa [c0.2] at this
  have h1 := hm.2.1
  have h2 := hm.2.2
  have h3 := hm1.2.2
  exact ⟨⟨hm1.1, hm1.2.1, by grind⟩, ⟨hm.1, by grind, by grind⟩, .inl (by grind)⟩

theorem ends_high {l s : F64} (hl : Unit' l) (hs : Unit' s) (h : 1 / 2 < l.toRat) :
    Ends (F64.sub (F64.mul f2 l) (F64.sub (F64.add l s) (F64.mul l s))) (F64.sub (F64.add l s) (F64.mul l s)) := by
  obtain ⟨c0, _, c1, c2, _⟩ := consts
  obtain ⟨d1, d2⟩ := double hl
  have l0 := hl.2.1
  have l1 := hl.2.2
  have s0 := hs.2.1
  have s1 := hs.2.2
  have p0 : 0 ≤ l.toRat * s.toRat := Rat.mul_nonneg l0 s0
  have p1 : l.toRat * s.toRat ≤ s.toRat := by have := Rat.mul_le_mul_of_nonneg_right l1 s0; grind
  have p2 : l.toRat * s.toRat ≤ l.toRat := by have := Rat.mul_le_mul_of_nonneg_left s1 l0; grind
  have p3 : l.toRat + s.toRat - 1 ≤ l.toRat * s.toRat := by
    have := Rat.mul_nonneg (show 0 ≤ 1 - l.toRat by grind) (show 0 ≤ 1 - s.toRat by grind); grind
  have hP := rnd_fin (q := l.toRat + s.toRat) (l.sign && s.sign) (by grind) (by grind)
  have eP := rnd_err (q := l.toRat + s.toRat) (l.sign && s.sign) (k := 1) (by decide) (by decide) (by rw [pws.2.2.2.2.2.1]; grind) (by rw [pws.2.2.2.2.2.1]; grind)
  rw [show (1 : Int) - 54 = -53 by decide, pws.1] at eP
  have P1 : l.toRat + s.toRat ≤ 1 → (rnd (l.toRat + s.toRat) (l.sign && s.sign)).toRat ≤ 1 := fun h => by
    have := rnd_le c1.1 (by rw [c1.2]; exact h) hP; rwa [c1.2] at this
  have hQ := rnd_fin (q := l.toRat * s.toRat) (l.sign != s.sign) (by grind) (by grind)
  have Q0 := rnd_ge c0.1 (by rw [c0.2]; exact p0) hQ
  rw [c0.2] at Q0
  have Q1 := rnd_le hs.1 p1 hQ
  have Q2 : 1 ≤ l.toRat + s.toRat → l.toRat + s.toRat - 1 ≤ (rnd (l.toRat * s.toRat) (l.sign != s.sign)).toRat := fun h1 => by
    obtain ⟨y, y1, y2⟩ := sum_less_one hl hs h h1
    rw [← y2]; exact rnd_ge y1 (by rw [y2]; exact p3) hQ
  rw [← add_eq hl.1 hs.1] at hP eP P1
  rw [← mul_eq hl.1 hs.1] at hQ Q0 Q1 Q2
  generalize F64.add l s = P at *
  generalize F64.mul l s = Q at *
  have up : P.toRat - Q.toRat ≤ 1 + 1 / 9007199254740992 := by
    by_cases c : 1 ≤ l.toRat + s.toRat
    · have := Q2 c; grind
    · have := P1 (by grind); grind
  have lo : l.toRat - 1 / 9007199254740992 ≤ P.toRat - Q.toRat := by grind
  have um : Unit' (F64.sub P Q) := by rw [sub_eq hP hQ]; exact rnd_le_one _ (by grind) up
  have quarter : (lit 0x3fd0000000000000).isFinite = true ∧ (lit 0x3fd0000000000000).toRat = 1 / 4 := by decide +kernel
  have m4 : 1 / 4 ≤ (F64.sub P Q).toRat := by
    have hf := um.1
    rw [sub_eq hP hQ] at hf ⊢
    have := rnd_ge quarter.1 (by rw [quarter.2]; grind) hf
    rwa [quarter.2] at this
  have m5 : 2 * l.toRat - 1 - 1 / 9007199254740992 ≤ (F64.sub P Q).toRat := by
    have hf := um.1
    rw [sub_eq hP hQ] at hf ⊢
    obtain ⟨M, hM⟩ := multiple hl.1 (j := -1) (by rw [pws.2.2.2.2.2.2.2.1]; exact h)
    rw [show (-1 : Int) - 52 = -53 by decide, pws.1] at hM
    have b1 : 2 ^ 52 < M := Rat.natCast_lt_natCast.1 (by push_cast; grind)
    have b2 : M ≤ 2 ^ 53 := Rat.natCast_le_natCast.1 (by push_cast; grind)
    obtain ⟨y, y1, y2⟩ := grid (N := 2 * M - 2 ^ 53 - 1) (e := -53) (by omega) (by decide) (by decide)
    have c : ((2 * M - 2 ^ 53 - 1 : Nat) : Rat) + ((2 ^ 53 + 1 : Nat) : Rat) = ((2 * M : Nat) : Rat) := by rw [← Rat.natCast_add]; congr 1; omega
    push_cast at c
    rw [pws.1] at y2
    have e : y.toRat = 2 * l.toRat - 1 - 1 / 9007199254740992 := by rw [y2, hM]; grind
    rw [← e]
    exact rnd_ge y1 (by rw [e]; grind) hf
  generalize F64.sub P Q = m2 at *
  refine ⟨?_, um, .inr m4⟩
  have := um.2.2
  rw [sub_eq d1 um.1, d2]
  exact rnd_le_one _ (by grind) (by grind)

/-- The interpolation between `m1` and `m2` with a factor up to the float below 1/6. -/
theorem between {m1 m2 g : F64} (hm : Ends m1 m2) (hg : g.isFinite = true) (g0 : 0 ≤ g.toRat) (g1 : 6 * g.toRat ≤ 1 - 1 / 4503599627370496) :
    Unit' (F64.add m1 (F64.mul (F64.mul (F64.sub m2 m1) g) f6)) := by
  obtain ⟨c0, _, _, _, _, c6⟩ := consts
  obtain ⟨h1, h2, h3⟩ := hm
  obtain ⟨a0, a1, a2⟩ := h1
  obtain ⟨b0, b1, b2⟩ := h2
  obtain ⟨_, w54, w55, w56, w57, _, w0, w1, w2, w3⟩ := pws
  rw [sub_eq b0 a0]
  have hd := rnd_fin (q := m2.toRat - m1.toRat) (m2.sign && m1.neg.sign) (by grind) (by grind)
  have dpos : 0 ≤ m2.toRat - m1.toRat → 0 ≤ (rnd (m2.toRat - m1.toRat) (m2.sign && m1.neg.sign)).toRat := fun h => by
    have := rnd_ge c0.1 (by rw [c0.2]; exact h) hd; rwa [c0.2] at this
  have dneg : m2.toRat - m1.toRat ≤ 0 → (rnd (m2.toRat - m1.toRat) (m2.sign && m1.neg.sign)).toRat ≤ 0 := fun h => by
    have := rnd_le c0.1 (by rw [c0.2]; exact h) hd; rwa [c0.2] at this
  have dbig := rnd_err (q := m2.toRat - m1.toRat) (m2.sign && m1.neg.sign) (k := 0) (by decide) (by decide) (by rw [w0]; grind) (by rw [w0]; grind)
  have dsmall : -(1 / 2) ≤ m2.toRat - m1.toRat → m2.toRat - m1.toRat ≤ 1 / 2 → _ := fun h h' =>
    rnd_err (q := m2.toRat - m1.toRat) (m2.sign && m1.neg.sign) (k := -1) (by decide) (by decide) (by rw [w1]; exact h) (by rw [w1]; exact h')
  obtain ⟨_, c5, _⟩ := consts
  have dhalf : 1 / 2 ≤ m2.toRat - m1.toRat → 1 / 2 ≤ (rnd (m2.toRat - m1.toRat) (m2.sign && m1.neg.sign)).toRat := fun h => by
    have := rnd_ge c5.1 (by rw [c5.2]; exact h) hd; rwa [c5.2] at this
  have dhalf' : m2.toRat - m1.toRat ≤ 1 / 2 → (rnd (m2.toRat - m1.toRat) (m2.sign && m1.neg.sign)).toRat ≤ 1 / 2 := fun h => by
    have := rnd_le c5.1 (by rw [c5.2]; exact h) hd; rwa [c5.2] at this
  have n5 : f05.neg.isFinite = true ∧ f05.neg.toRat = -(1 / 2) := ⟨by rw [neg_isFinite]; exact c5.1, by rw [toRat_neg, c5.2]⟩
  have dhalfn : -(1 / 2) ≤ m2.toRat - m1.toRat → -(1 / 2) ≤ (rnd (m2.toRat - m1.toRat) (m2.sign && m1.neg.sign)).toRat := fun h => by
    have := rnd_ge n5.1 (by rw [n5.2]; exact h) hd; rwa [n5.2] at this
  have dle : (rnd (m2.toRat - m1.toRat) (m2.sign && m1.neg.sign)).toRat ≤ 1 := by
    obtain ⟨_, _, c1, _⟩ := consts
    have := rnd_le c1.1 (by rw [c1.2]; grind) hd; rwa [c1.2] at this
  have dge : -1 ≤ (rnd (m2.toRat - m1.toRat) (m2.sign && m1.neg.sign)).toRat := by
    have := rnd_ge consts'.2.2.1.1 (by rw [consts'.2.2.1.2]; grind) hd; rwa [consts'.2.2.1.2] at this
  generalize rnd (m2.toRat - m1.toRat) (m2.sign && m1.neg.sign) = d at *
  rw [show (0 : Int) - 54 = -54 by decide, w54] at dbig
  rw [show (-1 : Int) - 54 = -55 by decide, w55] at dsmall
  -- The exact product.
  have gp : 0 ≤ d.toRat → 0 ≤ d.toRat * g.toRat ∧ 6 * (d.toRat * g.toRat) ≤ d.toRat - d.toRat * (1 / 4503599627370496) := fun h => by
    have := Rat.mul_le_mul_of_nonneg_left g1 h
    exact ⟨Rat.mul_nonneg h g0, by grind⟩
  have gn : d.toRat ≤ 0 → d.toRat * g.toRat ≤ 0 ∧ d.toRat - d.toRat * (1 / 4503599627370496) ≤ 6 * (d.toRat * g.toRat) := fun h => by
    have := Rat.mul_le_mul_of_nonneg_left g1 (show 0 ≤ -d.toRat by grind)
    have := Rat.mul_nonneg (show 0 ≤ -d.toRat by grind) g0
    constructor <;> grind
  rw [mul_eq hd hg]
  generalize hX : d.toRat * g.toRat = X at *
  have xr : -(1 / 4) ≤ X ∧ X ≤ 1 / 4 := by
    by_cases c : 0 ≤ d.toRat
    · have := gp c; constructor <;> grind
    · have := gn (by grind); constructor <;> grind
  have hx := rnd_fin (q := X) (d.sign != g.sign) (by grind) (by grind)
  have xpos : 0 ≤ X → 0 ≤ (rnd X (d.sign != g.sign)).toRat := fun h => by
    have := rnd_ge c0.1 (by rw [c0.2]; exact h) hx; rwa [c0.2] at this
  have xneg : X ≤ 0 → (rnd X (d.sign != g.sign)).toRat ≤ 0 := fun h => by
    have := rnd_le c0.1 (by rw [c0.2]; exact h) hx; rwa [c0.2] at this
  have xbig := rnd_err (q := X) (d.sign != g.sign) (k := -2) (by decide) (by decide) (by rw [w2]; exact xr.1) (by rw [w2]; exact xr.2)
  have xsmall : -(1 / 8) ≤ X → X ≤ 1 / 8 → _ := fun h h' =>
    rnd_err (q := X) (d.sign != g.sign) (k := -3) (by decide) (by decide) (by rw [w3]; exact h) (by rw [w3]; exact h')
  rw [show (-2 : Int) - 54 = -56 by decide, w56] at xbig
  rw [show (-3 : Int) - 54 = -57 by decide, w57] at xsmall
  generalize rnd X (d.sign != g.sign) = x at *
  rw [mul_eq hx c6.1, c6.2]
  have yr : -1 ≤ x.toRat * 6 ∧ x.toRat * 6 ≤ 1 := by
    by_cases c : 0 ≤ d.toRat
    · have := gp c
      by_cases c' : d.toRat ≤ 1 / 2 <;> constructor <;> grind
    · have := gn (by grind)
      by_cases c' : -(1 / 2) ≤ d.toRat <;> constructor <;> grind
  have hy := rnd_fin (q := x.toRat * 6) (x.sign != f6.sign) (by grind) (by grind)
  have ypos : 0 ≤ x.toRat * 6 → 0 ≤ (rnd (x.toRat * 6) (x.sign != f6.sign)).toRat := fun h => by
    have := rnd_ge c0.1 (by rw [c0.2]; exact h) hy; rwa [c0.2] at this
  have yneg : x.toRat * 6 ≤ 0 → (rnd (x.toRat * 6) (x.sign != f6.sign)).toRat ≤ 0 := fun h => by
    have := rnd_le c0.1 (by rw [c0.2]; exact h) hy; rwa [c0.2] at this
  have ybig := rnd_err (q := x.toRat * 6) (x.sign != f6.sign) (k := 0) (by decide) (by decide) (by rw [w0]; exact yr.1) (by rw [w0]; exact yr.2)
  have ysmall : -(1 / 2) ≤ x.toRat * 6 → x.toRat * 6 ≤ 1 / 2 → _ := fun h h' =>
    rnd_err (q := x.toRat * 6) (x.sign != f6.sign) (k := -1) (by decide) (by decide) (by rw [w1]; exact h) (by rw [w1]; exact h')
  rw [show (0 : Int) - 54 = -54 by decide, w54] at ybig
  rw [show (-1 : Int) - 54 = -55 by decide, w55] at ysmall
  generalize rnd (x.toRat * 6) (x.sign != f6.sign) = t at *
  rw [add_eq a0 hy]
  by_cases c : 0 ≤ m2.toRat - m1.toRat
  · have dp := dpos c
    obtain ⟨g2, g3⟩ := gp dp
    have t0 := ypos (by have := xpos g2; grind)
    refine rnd_le_one _ (by grind) ?_
    by_cases c' : m2.toRat - m1.toRat ≤ 1 / 2
    · have e1 := dsmall (by grind) c'
      have e2 := dhalf' c'
      have e3 := xsmall (by grind) (by grind)
      have e4 := ysmall (by grind) (by grind)
      grind
    · have e2 := dhalf (by grind)
      grind
  · have dn := dneg (by grind)
    obtain ⟨g2, g3⟩ := gn dn
    have t0 := yneg (by have := xneg g2; grind)
    have m4 : 1 / 4 ≤ m2.toRat := by rcases h3 with h | h <;> grind
    exact rnd_le_one _ (by grind) (by grind)

theorem ev_mix (m1 m2 h six : F64) : ev fltW (.v m1 + (.v m2 - .v m1) * .v h * .n six) () =
    (.ok (F64.add m1 (F64.mul (F64.mul (F64.sub m2 m1) h) six)), ()) := rfl
theorem ev_mix' (m1 m2 h six c : F64) : ev fltW (.v m1 + (.v m2 - .v m1) * (.n c - .v h) * .n six) () =
    (.ok (F64.add m1 (F64.mul (F64.mul (F64.sub m2 m1) (F64.sub c h)) six)), ()) := rfl
theorem ev_mod (h one : F64) : ev fltW (.v h % .n one) () = (floatRemCore h one, ()) := rfl

theorem thirds : (oneThird.isFinite = true ∧ oneThird.toRat = 6004799503160661 / 18014398509481984) ∧
    (oneSixth.isFinite = true ∧ oneSixth.toRat = 6004799503160661 / 36028797018963968) ∧
    (twoThird.isFinite = true ∧ twoThird.toRat = 6004799503160661 / 9007199254740992) := by decide +kernel

theorem v_unit {m1 m2 h : F64} (hm : Ends m1 m2) (hh : h.isFinite = true) : ∃ r, v fltW m1 m2 h () = (.ok r, ()) ∧ Unit' r := by
  obtain ⟨c0, c5, _⟩ := consts
  obtain ⟨_, t6, t2⟩ := thirds
  obtain ⟨x, e, hx⟩ := mod_one hh
  rw [v, bind_run, ev_mod, e]
  dsimp only
  rw [bind_run, flt_cmp, flt_flt, cmp_lt hx.1 t6.1]
  dsimp only
  by_cases h1 : x.toRat < oneSixth.toRat
  · rw [ite_eq_left (by simp [h1]), ev_mix]
    refine ⟨_, rfl, between hm hx.1 hx.2.1 ?_⟩
    rw [t6.2] at h1
    by_cases h8 : pw (-3) < x.toRat
    · obtain ⟨M, hM⟩ := multiple hx.1 h8
      rw [show (-3 : Int) - 52 = -55 by decide, pws.2.2.1] at hM
      have : M < 6004799503160661 := Rat.natCast_lt_natCast.1 (by push_cast; grind)
      have : ((M : Nat) : Rat) ≤ ((6004799503160660 : Nat) : Rat) := Rat.natCast_le_natCast.2 (by omega)
      push_cast at this
      grind
    · rw [pws.2.2.2.2.2.2.2.2.2] at h8; grind
  rw [ite_eq_right (by simp [h1]), bind_run, flt_cmp, flt_flt, cmp_lt hx.1 c5.1]
  dsimp only
  by_cases h2 : x.toRat < f05.toRat
  · rw [ite_eq_left (by simp [h2])]; exact ⟨_, rfl, hm.2.1⟩
  rw [ite_eq_right (by simp [h2]), bind_run, flt_cmp, flt_flt, cmp_lt hx.1 t2.1]
  dsimp only
  by_cases h3 : x.toRat < twoThird.toRat
  · rw [ite_eq_left (by simp [h3]), ev_mix']
    obtain ⟨y, y1, y2⟩ := grid (N := 1501199875790165) (e := -53) (by decide) (by decide) (by decide)
    rw [pws.1] at y2
    push_cast at y2
    rw [c5.2] at h2
    have hg : In 0 y.toRat (F64.sub twoThird x) := by
      rw [sub_eq t2.1 hx.1]
      have := rnd_in (q := twoThird.toRat - x.toRat) (twoThird.sign && x.neg.sign) c0.1 y1 (by rw [c0.2]; grind) (by rw [t2.2, y2]; grind)
      rwa [c0.2] at this
    refine ⟨_, rfl, between hm hg.1 hg.2.1 ?_⟩
    have := hg.2.2
    grind
  · rw [ite_eq_right (by simp [h3])]; exact ⟨_, rfl, hm.1⟩

theorem ev_m2 (l s one : F64) : ev fltW (.v l * (.n one + .v s)) () = (.ok (F64.mul l (F64.add one s)), ()) := rfl
theorem ev_m2' (l s : F64) : ev fltW (.v l + .v s - .v l * .v s) () = (.ok (F64.sub (F64.add l s) (F64.mul l s)), ()) := rfl
theorem ev_m1 (l m2 two : F64) : ev fltW (.n two * .v l - .v m2) () = (.ok (F64.sub (F64.mul two l) m2), ()) := rfl
theorem ev_plus (h c : F64) : ev fltW (.v h + .n c) () = (.ok (F64.add h c), ()) := rfl
theorem ev_minus (h c : F64) : ev fltW (.v h - .n c) () = (.ok (F64.sub h c), ()) := rfl

/-- For floats from 0.0 to 1.0, `hls_to_rgb` raises nothing and gives floats from 0.0 to 1.0. -/
theorem hlsRange_proven : HlsRange := by
  intro h l s hh hl hs
  obtain ⟨c0, c5, _⟩ := consts
  obtain ⟨t3, _, _⟩ := thirds
  rw [hlsToRgb, bind_run, flt_cmp]
  dsimp only
  split
  · exact ⟨_, _, _, rfl, hl, hl, hl⟩
  have m2 : ∃ m2, ((do
      if ← fltW.cmp .le l (fltW.flt f05) then ev fltW (.v l * (.n f1 + .v s))
      else ev fltW (.v l + .v s - .v l * .v s) : EM Unit F64)) () = (.ok m2, ()) ∧ Ends (F64.sub (F64.mul f2 l) m2) m2 := by
    rw [bind_run, flt_cmp, flt_flt, cmp_le hl.1 c5.1]
    dsimp only
    by_cases c : l.toRat ≤ f05.toRat
    · rw [ite_eq_left (by simp [c]), ev_m2]
      exact ⟨_, rfl, ends_low hl hs (by rwa [c5.2] at c)⟩
    · rw [ite_eq_right (by simp [c]), ev_m2']
      exact ⟨_, rfl, ends_high hl hs (by rw [c5.2] at c; grind)⟩
  obtain ⟨m2, e2, hm⟩ := m2
  have f1' : (F64.add h oneThird).isFinite = true := by
    rw [add_eq hh.1 t3.1, t3.2]; exact rnd_fin _ (by have := hh.2.1; grind) (by have := hh.2.2; grind)
  have f3' : (F64.sub h oneThird).isFinite = true := by
    rw [sub_eq hh.1 t3.1, t3.2]; exact rnd_fin _ (by have := hh.2.1; grind) (by have := hh.2.2; grind)
  obtain ⟨r, er, hr⟩ := v_unit hm f1'
  obtain ⟨g, eg, hg⟩ := v_unit hm hh.1
  obtain ⟨b, eb, hb⟩ := v_unit hm f3'
  rw [bind_run, e2]
  dsimp only
  rw [bind_run, ev_m1]
  dsimp only
  rw [bind_run, ev_plus]
  dsimp only
  rw [bind_run, er]
  dsimp only
  rw [bind_run, eg]
  dsimp only
  rw [bind_run, ev_minus]
  dsimp only
  rw [bind_run, eb]
  exact ⟨_, _, _, rfl, hr, hg, hb⟩

end PyLean.CoreLibs.Colorsys
