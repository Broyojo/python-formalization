import PyLean.Binary64.DtoaFixed

/-!
The floating-point quick path of `_Py_dg_dtoa` in mode 3 (dtoa.c:2401-2497) rounds
correctly whenever it returns digits (`dtoaQuickRounds_proven`), which closes
`DtoaFixedCorrect` through `dtoaFixedCorrect_of_quick`.

* `rnd_rel`: one rounding is off by at most `2^-53` relative, for a result that is
  normal or a multiple of `2^-1074` (every product of a double by an integer is one).
* `Iv a A m`: `a` is within a factor `(1 + 2^-53) ^ m` of `A`. `qs_iv`: the scaling of
  dtoa.c:2410-2433 leaves `u` within `(1 + 2^-53) ^ (2 * ieps - 3)` of `x / 10 ** k`:
  each `bigtens[i]` is itself rounded and its product rounded again, so each `ieps++`
  pays for two roundings, and the start `ieps = 2` pays for the last division.
* `qd_val`: the digit loop (dtoa.c:2474-2490). Each `u - L` is exact and each `u *= 10`
  is off by at most `10 * 2^-53`, so after `i` digits the error is at most
  `10 ** (i - 1) * G`, with `G` the scaling error plus `10/9 * 2^-53`; the
  `eps = (ieps * u + 7) * 2^-52 * 10 ** (ilim - 1)` of dtoa.c:2441-2442 and :2473
  covers it (`key_bound`), so both exits `u > 0.5 + eps` and `u < 0.5 - eps` decide
  the rounding, a tie never passes either test.
-/

namespace PyLean.Binary64
open F64

namespace DQR

/-- `2 ** -53`. -/
def eu : Rat := 1 / 9007199254740992

theorem eu_pw : eu = pw (-53) := by decide +kernel

theorem eu_pos : 0 < eu := by decide +kernel

theorem abs_le_iff {a b : Rat} : Rat.abs a ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  rw [abs_eq_ite]
  constructor
  · intro h; split at h <;> grind
  · intro h; split <;> grind

/-! ## One rounding -/

/-- A number of the format within `q * 2^-53` of `q > 0`, when `q` is normal or on the
`2^-1074` grid. -/
theorem rep_near {q : Rat} (hq : 0 < q)
    (hn : pw (-1022) ≤ q ∨ ∃ Z : Int, q = (Z : Rat) * pw (-1074)) :
    ∃ y, Rep binary64 y ∧ Rat.abs (q - y) ≤ q * eu := by
  by_cases hN : pw (-1022) ≤ q
  · have hq0 : q ≠ 0 := Rat.ne_of_gt hq
    obtain ⟨hn1, hd1, hv⟩ := natAbs_div_den hq0
    rw [if_neg (Rat.not_lt.2 (Rat.le_of_lt hq))] at hv
    obtain ⟨h1, h2⟩ := floorLog2Q_spec hn1 hd1
    rw [hv] at h1 h2
    generalize floorLog2Q q.num.natAbs q.den = E at h1 h2
    have hE : -1022 ≤ E := by
      apply Int.not_lt.1; intro hc
      have := pw_le (show E + 1 ≤ -1022 by omega)
      grind
    have ht1 : pw 52 ≤ q * pw (52 - E) := by
      have := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt (pw_pos (52 - E)))
      rw [← pw_add, show E + (52 - E) = 52 by omega] at this; exact this
    have ht2 : q * pw (52 - E) < pw 53 := by
      have := Rat.mul_lt_mul_of_pos_right h2 (pw_pos (52 - E))
      rw [← pw_add, show E + 1 + (52 - E) = 53 by omega] at this; exact this
    have hq' : q = q * pw (52 - E) * pw (E - 52) := by
      rw [Rat.mul_assoc, ← pw_add, show 52 - E + (E - 52) = 0 by omega, pw_zero, Rat.mul_one]
    generalize q * pw (52 - E) = t at ht1 ht2 hq'
    have hf1 := Rat.floor_le (t + 1 / 2)
    have hf2 := Rat.lt_floor_add_one (t + 1 / 2)
    generalize (t + 1 / 2).floor = N at hf1 hf2
    have p52 : pw 52 = 4503599627370496 := by decide +kernel
    have p53 : pw 53 = 9007199254740992 := by decide +kernel
    rw [p52] at ht1
    rw [p53] at ht2
    have hN0 : 0 ≤ N := by
      have : ((-1 : Int) : Rat) < (N : Rat) := by push_cast; grind
      have := Rat.intCast_lt_intCast.1 this; omega
    have hN53 : N ≤ 2 ^ 53 := by
      have : (N : Rat) < ((2 ^ 53 + 1 : Int) : Rat) := by push_cast; grind
      have := Rat.intCast_lt_intCast.1 this; omega
    have key : Rat.abs (q - (N : Rat) * pw (E - 52)) ≤ q * eu := by
      have hqt : q - (N : Rat) * pw (E - 52) = (t - N) * pw (E - 52) := by rw [hq']; grind
      rw [hqt, abs_mul_pos _ (pw_pos _)]
      have ha : Rat.abs (t - N) ≤ 1 / 2 := abs_le_iff.2 ⟨by grind, by grind⟩
      have e1 : pw (E - 52) = 2 * (pw E * eu) := by
        rw [eu_pw, ← pw_add, show E - 52 = (E + -53) + 1 by omega, pw_succ]
      have h3 : pw E * eu ≤ q * eu := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt eu_pos)
      have h4 := Rat.mul_le_mul_of_nonneg_right ha (Rat.le_of_lt (pw_pos (E - 52)))
      rw [e1] at h4 ⊢
      grind
    refine ⟨_, ?_, key⟩
    by_cases hlt : N < 2 ^ 53
    · have e : (N : Rat) = ((N.toNat : Nat) : Rat) := by
        rw [← Rat.intCast_natCast]; congr 1; omega
      rw [e]; exact Dk.rep_dy _ _ (by omega) (by omega)
    · have hN' : N = 2 ^ 53 := by omega
      have e : (N : Rat) * pw (E - 52) = ((2 ^ 52 : Nat) : Rat) * pw (E - 51) := by
        rw [hN', show E - 51 = 1 + (E - 52) by omega, pw_add, pw_one]
        push_cast; grind
      rw [e]; exact Dk.rep_dy _ _ (by decide) (by omega)
  · rcases hn with h | ⟨Z, hZ⟩
    · exact absurd h hN
    refine ⟨q, ?_, by rw [Rat.sub_self, abs_of_nonneg Rat.le_refl]; exact Rat.le_of_lt (Rat.mul_pos hq eu_pos)⟩
    have hZ0 : 0 < Z := by
      have : (0 : Rat) < (Z : Rat) := by
        apply Rat.not_le.1; intro hc
        have := Rat.mul_le_mul_of_nonneg_right hc (Rat.le_of_lt (pw_pos (-1074)))
        grind
      exact Rat.intCast_pos.1 this
    have hZ52 : Z < 2 ^ 52 := by
      have hlt := Rat.not_le.1 hN
      have e : pw (-1022) = ((2 ^ 52 : Int) : Rat) * pw (-1074) := by
        rw [show (-1022 : Int) = 52 + -1074 by omega, pw_add]; push_cast; rfl
      rw [hZ, e] at hlt
      have := Rat.lt_of_mul_lt_mul_right hlt (Rat.le_of_lt (pw_pos _))
      exact Rat.intCast_lt_intCast.1 this
    have e : (Z : Rat) = ((Z.toNat : Nat) : Rat) := by
      rw [← Rat.intCast_natCast]; congr 1; omega
    rw [hZ, e]; exact Dk.rep_dy _ _ (by omega) (by omega)

/-- Round to nearest is off by at most `2^-53` relative, for a normal or on-grid `q > 0`. -/
theorem rnd_rel {q : Rat} (hq : 0 < q)
    (hn : pw (-1022) ≤ q ∨ ∃ Z : Int, q = (Z : Rat) * pw (-1074))
    (hf : (ofRat q).isFinite = true) :
    q * (1 - eu) ≤ (ofRat q).toRat ∧ (ofRat q).toRat ≤ q * (1 + eu) := by
  obtain ⟨y, hy, hd⟩ := rep_near hq hn
  have h := Rat.le_trans (ofRat_nearest_rep q hf hy) hd
  obtain ⟨a, b⟩ := abs_le_iff.1 h
  constructor <;> grind

/-- A finite double is a multiple of `2^-1074`. -/
theorem grid_of {x : F64} (hx : x.isFinite = true) : ∃ Z : Int, x.toRat = (Z : Rat) * pw (-1074) := by
  have hl := lsbExp_ge x
  obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ x.lsbExp + 1074 by omega)
  have e : (x.mant : Rat) * pw x.lsbExp = ((x.mant * 2 ^ t : Nat) : Rat) * pw (-1074) := by
    rw [show x.lsbExp = (t : Int) + -1074 by omega, pw_add, pw_natCast]; push_cast; grind
  rw [toRat_of_finite hx]
  cases x.sign
  · exact ⟨(x.mant * 2 ^ t : Nat), by simp only [Bool.false_eq_true, ↓reduceIte]; rw [e]; push_cast; rfl⟩
  · refine ⟨-((x.mant * 2 ^ t : Nat) : Int), ?_⟩
    simp only [↓reduceIte]; rw [e]; push_cast; grind

/-- A double times an integer is on the grid. -/
theorem grid_mul {x : F64} (hx : x.isFinite = true) (n : Int) :
    ∃ Z : Int, x.toRat * n = (Z : Rat) * pw (-1074) := by
  obtain ⟨Z, hZ⟩ := grid_of hx
  exact ⟨Z * n, by rw [hZ]; push_cast; grind⟩

/-! ## Error factors -/

/-- `1 + 2^-53 + 2^-105`, at least `1 / (1 - 2^-53)`: one rounding moves a value by at most
this factor either way. -/
def r1 : Rat := 1 + eu + 2 * eu * eu

theorem r1_pos : 0 < r1 := by decide +kernel

theorem one_le_r1 : 1 ≤ r1 := by decide +kernel

theorem rp_pos (m : Nat) : 0 < r1 ^ m := Rat.pow_pos r1_pos

theorem rp_add (m n : Nat) : r1 ^ (m + n) = r1 ^ m * r1 ^ n := by
  induction n with
  | zero => rw [Nat.add_zero, Rat.pow_zero, Rat.mul_one]
  | succ n ih => rw [← Nat.add_assoc, Rat.pow_succ, Rat.pow_succ, ih, Rat.mul_assoc]

theorem one_le_rp (m : Nat) : 1 ≤ r1 ^ m := by
  induction m with
  | zero => rw [Rat.pow_zero]; exact Rat.le_refl
  | succ m ih =>
    rw [Rat.pow_succ]
    have := Rat.mul_le_mul_of_nonneg_left one_le_r1 (Rat.le_of_lt (rp_pos m))
    grind

theorem rp_mono {m n : Nat} (h : m ≤ n) : r1 ^ m ≤ r1 ^ n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [rp_add]
  have := Rat.mul_le_mul_of_nonneg_left (one_le_rp d) (Rat.le_of_lt (rp_pos m))
  grind

/-- `a` is within a factor `r1 ^ m` of `A`, both ways. -/
def Iv (a A : Rat) (m : Nat) : Prop := A ≤ a * r1 ^ m ∧ a ≤ A * r1 ^ m

theorem iv_refl {a : Rat} : Iv a a 0 := by
  unfold Iv; rw [Rat.pow_zero, Rat.mul_one]; exact ⟨Rat.le_refl, Rat.le_refl⟩

theorem iv_eq {a A : Rat} (h : a = A) : Iv a A 0 := by rw [h]; exact iv_refl

theorem iv_mono {a A : Rat} {m n : Nat} (h : Iv a A m) (hmn : m ≤ n) (ha : 0 ≤ a) (hA : 0 ≤ A) :
    Iv a A n := by
  have p := rp_mono hmn
  obtain ⟨h1, h2⟩ := h
  exact ⟨Rat.le_trans h1 (Rat.mul_le_mul_of_nonneg_left p ha),
    Rat.le_trans h2 (Rat.mul_le_mul_of_nonneg_left p hA)⟩

theorem iv_mul {a A b B : Rat} {m n : Nat} (h1 : Iv a A m) (h2 : Iv b B n) (ha : 0 ≤ a) (hA : 0 ≤ A)
    (hb : 0 ≤ b) (hB : 0 ≤ B) : Iv (a * b) (A * B) (m + n) := by
  obtain ⟨p1, p2⟩ := h1
  obtain ⟨q1, q2⟩ := h2
  have pm := Rat.le_of_lt (rp_pos m)
  have pn := Rat.le_of_lt (rp_pos n)
  unfold Iv
  rw [rp_add]
  constructor
  · have c1 := Rat.mul_le_mul_of_nonneg_right p1 hB
    have c2 := Rat.mul_le_mul_of_nonneg_left q1 (Rat.mul_nonneg ha pm)
    have : a * r1 ^ m * (b * r1 ^ n) = a * b * (r1 ^ m * r1 ^ n) := by grind
    grind
  · have c1 := Rat.mul_le_mul_of_nonneg_right p2 hb
    have c2 := Rat.mul_le_mul_of_nonneg_left q2 (Rat.mul_nonneg hA pm)
    have : A * r1 ^ m * (B * r1 ^ n) = A * B * (r1 ^ m * r1 ^ n) := by grind
    grind

theorem iv_inv {b B : Rat} {n : Nat} (h : Iv b B n) (hb : 0 < b) (hB : 0 < B) : Iv b⁻¹ B⁻¹ n := by
  obtain ⟨q1, q2⟩ := h
  have hbi : 0 < b⁻¹ := Rat.inv_pos.2 hb
  have hBi : 0 < B⁻¹ := Rat.inv_pos.2 hB
  have e1 : b * b⁻¹ = 1 := Rat.mul_inv_cancel _ (Rat.ne_of_gt hb)
  have e2 : B * B⁻¹ = 1 := Rat.mul_inv_cancel _ (Rat.ne_of_gt hB)
  constructor
  · have := Rat.mul_le_mul_of_nonneg_left q2 (Rat.le_of_lt (Rat.mul_pos hbi hBi))
    have l : b⁻¹ * B⁻¹ * b = B⁻¹ := by grind
    have r : b⁻¹ * B⁻¹ * (B * r1 ^ n) = b⁻¹ * r1 ^ n := by grind
    grind
  · have := Rat.mul_le_mul_of_nonneg_left q1 (Rat.le_of_lt (Rat.mul_pos hbi hBi))
    have l : b⁻¹ * B⁻¹ * B = b⁻¹ := by grind
    have r : b⁻¹ * B⁻¹ * (b * r1 ^ n) = B⁻¹ * r1 ^ n := by grind
    grind

theorem iv_div {a A b B : Rat} {m n : Nat} (h1 : Iv a A m) (h2 : Iv b B n) (ha : 0 ≤ a) (hA : 0 ≤ A)
    (hb : 0 < b) (hB : 0 < B) : Iv (a / b) (A / B) (m + n) := by
  rw [Rat.div_def, Rat.div_def]
  exact iv_mul h1 (iv_inv h2 hb hB) ha hA (Rat.le_of_lt (Rat.inv_pos.2 hb)) (Rat.le_of_lt (Rat.inv_pos.2 hB))

theorem iv_trans {a b B : Rat} {m n : Nat} (h1 : Iv a b m) (h2 : Iv b B n) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Iv a B (m + n) := by
  obtain ⟨p1, p2⟩ := h1
  obtain ⟨q1, q2⟩ := h2
  have pm := Rat.le_of_lt (rp_pos m)
  have pn := Rat.le_of_lt (rp_pos n)
  unfold Iv
  rw [rp_add]
  constructor
  · have := Rat.mul_le_mul_of_nonneg_right p1 pn
    have : a * r1 ^ m * r1 ^ n = a * (r1 ^ m * r1 ^ n) := by grind
    grind
  · have := Rat.mul_le_mul_of_nonneg_right q2 pm
    have : B * r1 ^ n * r1 ^ m = B * (r1 ^ m * r1 ^ n) := by grind
    grind

/-- One rounding, as an `Iv`. -/
theorem iv_rnd {q : Rat} (hq : 0 < q)
    (hn : pw (-1022) ≤ q ∨ ∃ Z : Int, q = (Z : Rat) * pw (-1074))
    (hf : (ofRat q).isFinite = true) : Iv (ofRat q).toRat q 1 := by
  obtain ⟨a, b⟩ := rnd_rel hq hn hf
  unfold Iv
  rw [Rat.pow_succ, Rat.pow_zero, Rat.one_mul]
  have hr : (1 + eu) ≤ r1 := by unfold r1 eu; decide +kernel
  have k : (1 : Rat) ≤ (1 - eu) * r1 := by unfold r1 eu; decide +kernel
  constructor
  · have h1 := Rat.mul_le_mul_of_nonneg_right a (Rat.le_of_lt r1_pos)
    have h2 := Rat.mul_le_mul_of_nonneg_left k (Rat.le_of_lt hq)
    rw [Rat.mul_one, ← Rat.mul_assoc] at h2
    exact Rat.le_trans h2 h1
  · exact Rat.le_trans b (Rat.mul_le_mul_of_nonneg_left hr (Rat.le_of_lt hq))

/-- What an `Iv` says about the absolute error. -/
theorem iv_abs {a A : Rat} {m : Nat} (h : Iv a A m) (ha : 0 ≤ a) :
    Rat.abs (a - A) ≤ a * (r1 ^ m - 1) := by
  obtain ⟨p1, p2⟩ := h
  apply abs_le_iff.2
  have q := one_le_rp m
  constructor
  · grind
  · by_cases hc : a ≤ A
    · have : 0 ≤ a * (r1 ^ m - 1) := Rat.mul_nonneg ha (by grind)
      grind
    · have := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt (Rat.not_le.1 hc)) (show 0 ≤ r1 ^ m - 1 by grind)
      grind

/-! ## Rounded operations as `Iv` steps -/

theorem lim_r20 : (10 : Rat) ^ 308 * r1 ^ 20 < overflowLimit := by unfold r1 eu; decide +kernel

/-- A value within `r1 ^ 20` of something at most `10 ** 308` does not overflow. -/
theorem lim_of_iv {x X : Rat} {m : Nat} (h : Iv x X m) (hX : X ≤ 10 ^ 308) (hm : m ≤ 20) (hX0 : 0 ≤ X) :
    x < overflowLimit := by
  have a := h.2
  have b := Rat.mul_le_mul_of_nonneg_left (rp_mono hm) hX0
  have c := Rat.mul_le_mul_of_nonneg_right hX (Rat.le_of_lt (rp_pos 20))
  have := lim_r20
  grind

theorem mul_iv {a b : F64} {A B : Rat} {m n : Nat} (ha : a.isFinite = true) (hb : b.isFinite = true)
    (ha0 : 0 < a.toRat) (hb0 : 0 < b.toRat)
    (hg : pw (-1022) ≤ a.toRat * b.toRat ∨ ∃ Z : Int, a.toRat * b.toRat = (Z : Rat) * pw (-1074))
    (hlim : a.toRat * b.toRat < overflowLimit)
    (h1 : Iv a.toRat A m) (h2 : Iv b.toRat B n) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    (F64.mul a b).isFinite = true ∧ 0 < (F64.mul a b).toRat ∧
      Iv (F64.mul a b).toRat (A * B) (1 + (m + n)) := by
  have hq := Rat.mul_pos ha0 hb0
  rw [mul_of_finite ha hb, if_neg (Rat.ne_of_gt hq)]
  have hf : (ofRat (a.toRat * b.toRat)).isFinite = true :=
    (ofRat_isFinite _).2 (by rw [abs_of_nonneg (Rat.le_of_lt hq)]; exact hlim)
  have r := iv_rnd hq hg hf
  obtain ⟨l, -⟩ := rnd_rel hq hg hf
  have hp : 0 < (ofRat (a.toRat * b.toRat)).toRat := by
    have : 0 < a.toRat * b.toRat * (1 - eu) := Rat.mul_pos hq (by unfold eu; decide +kernel)
    exact Rat.not_le.1 fun h => absurd (Rat.le_trans l h) (Rat.not_le.2 this)
  exact ⟨hf, hp, iv_trans r (iv_mul h1 h2 (Rat.le_of_lt ha0) hA (Rat.le_of_lt hb0) hB) (Rat.le_of_lt hp)
    (Rat.le_of_lt hq)⟩

theorem isZero_false_of_pos {b : F64} (hb : b.isFinite = true) (h : 0 < b.toRat) : b.isZero = false := by
  cases hz : b.isZero
  · rfl
  · rw [toRat_of_isZero hz] at h; exact absurd h (by decide)

theorem div_iv {a b : F64} {A B : Rat} {m n : Nat} (ha : a.isFinite = true) (hb : b.isFinite = true)
    (ha0 : 0 < a.toRat) (hb0 : 0 < b.toRat)
    (hg : pw (-1022) ≤ a.toRat / b.toRat)
    (hlim : a.toRat / b.toRat < overflowLimit)
    (h1 : Iv a.toRat A m) (h2 : Iv b.toRat B n) (hA : 0 ≤ A) (hB : 0 < B) :
    (F64.div a b).isFinite = true ∧ 0 < (F64.div a b).toRat ∧
      Iv (F64.div a b).toRat (A / B) (1 + (m + n)) := by
  have hq : 0 < a.toRat / b.toRat := by
    rw [Rat.div_def]; exact Rat.mul_pos ha0 (Rat.inv_pos.2 hb0)
  rw [div_of_finite ha hb (isZero_false_of_pos hb hb0), if_neg (Rat.ne_of_gt hq)]
  have hf : (ofRat (a.toRat / b.toRat)).isFinite = true :=
    (ofRat_isFinite _).2 (by rw [abs_of_nonneg (Rat.le_of_lt hq)]; exact hlim)
  have r := iv_rnd hq (Or.inl hg) hf
  obtain ⟨l, -⟩ := rnd_rel hq (Or.inl hg) hf
  have hp : 0 < (ofRat (a.toRat / b.toRat)).toRat := by
    have : 0 < a.toRat / b.toRat * (1 - eu) := Rat.mul_pos hq (by unfold eu; decide +kernel)
    exact Rat.not_le.1 fun h => absurd (Rat.le_trans l h) (Rat.not_le.2 this)
  exact ⟨hf, hp, iv_trans r (iv_div h1 h2 (Rat.le_of_lt ha0) hA hb0 hB) (Rat.le_of_lt hp) (Rat.le_of_lt hq)⟩

/-! ## The scaling, dtoa.c:2410-2433 -/

/-- One pass of the `for (; j; j >>= 1, i++) if (j & 1) { ieps++; ... *= bigtens[i]; }` loops. -/
def stepB (j : Nat) (st : F64 × Nat) (i : Nat) : F64 × Nat :=
  if (j / 2 ^ i) &&& 1 != 0 then (F64.mul st.1 (bigtens i), st.2 + 1) else st

/-- The exact product those loops stand for. -/
def prodB (j : Nat) : List Nat → Nat
  | [] => 1
  | i :: is => (if (j / 2 ^ i) &&& 1 != 0 then 10 ^ (16 * 2 ^ i) else 1) * prodB j is

def bigN (i : Nat) : Nat := (bigtens i).toRat.floor.toNat

/-- `bigtens[i]` is an integer within one rounding of `10 ** (16 * 2 ** i)`. -/
theorem bigtens_facts : ∀ i, i < 5 → (bigtens i).isFinite = true ∧
    (bigtens i).toRat = ((bigN i : Nat) : Rat) ∧
    ((10 ^ (16 * 2 ^ i) : Nat) : Rat) ≤ (bigtens i).toRat * r1 ∧
    (bigtens i).toRat ≤ ((10 ^ (16 * 2 ^ i) : Nat) : Rat) * r1 := by
  unfold r1 eu; decide +kernel

theorem bigtens_iv {i : Nat} (hi : i < 5) : Iv (bigtens i).toRat ((10 ^ (16 * 2 ^ i) : Nat) : Rat) 1 := by
  obtain ⟨-, -, a, b⟩ := bigtens_facts i hi
  unfold Iv; rw [Rat.pow_succ, Rat.pow_zero, Rat.one_mul]; exact ⟨a, b⟩

theorem prodB_pos (j : Nat) : ∀ l, 1 ≤ prodB j l
  | [] => by simp [prodB]
  | i :: is => by
    simp only [prodB]
    have : 1 ≤ (if (j / 2 ^ i) &&& 1 != 0 then 10 ^ (16 * 2 ^ i) else 1) := by
      split
      · exact Nat.one_le_pow _ _ (by decide)
      · exact Nat.le_refl _
    exact Nat.le_trans (prodB_pos j is) (Nat.le_mul_of_pos_left _ (by omega))

theorem fold_iv (j : Nat) : ∀ (l : List Nat), (∀ i ∈ l, i < 5) → ∀ (a : F64) (ie : Nat) (V : Rat) (c : Nat),
    a.isFinite = true → 0 < a.toRat → 0 < V → Iv a.toRat V c → c + 2 * l.length ≤ 20 →
    V * ((prodB j l : Nat) : Rat) ≤ 10 ^ 308 →
    (l.foldl (stepB j) (a, ie)).1.isFinite = true ∧ 0 < (l.foldl (stepB j) (a, ie)).1.toRat ∧
    Iv (l.foldl (stepB j) (a, ie)).1.toRat (V * ((prodB j l : Nat) : Rat))
      (c + 2 * ((l.foldl (stepB j) (a, ie)).2 - ie)) ∧
    ie ≤ (l.foldl (stepB j) (a, ie)).2 ∧ (l.foldl (stepB j) (a, ie)).2 ≤ ie + l.length := by
  intro l
  induction l with
  | nil =>
    intro _ a ie V c ha ha0 _ hv _ _
    simp only [List.foldl_nil, prodB, Nat.sub_self, Nat.mul_zero, Nat.add_zero, List.length_nil]
    have e : V * ((1 : Nat) : Rat) = V := by push_cast; exact Rat.mul_one V
    rw [e]
    exact ⟨ha, ha0, hv, Nat.le_refl _, Nat.le_refl _⟩
  | cons i is ih =>
    intro hl a ie V c ha ha0 hV hv hc hb
    have hi : i < 5 := hl i (by simp)
    have hl' : ∀ i' ∈ is, i' < 5 := fun i' h => hl i' (by simp [h])
    simp only [List.foldl_cons, List.length_cons] at hc ⊢
    have hP1 : (1 : Rat) ≤ ((prodB j is : Nat) : Rat) := by exact_mod_cast prodB_pos j is
    have hs : stepB j (a, ie) i =
        if (j / 2 ^ i) &&& 1 != 0 then (F64.mul a (bigtens i), ie + 1) else (a, ie) := rfl
    rw [hs]
    simp only [prodB] at hb ⊢
    split
    · rename_i hbit
      simp only [hbit, ↓reduceIte] at hb ⊢
      obtain ⟨bf, bn, -, -⟩ := bigtens_facts i hi
      have bp : 0 < (bigtens i).toRat := by
        have := bigtens_iv hi
        have h10 : (0 : Rat) < ((10 ^ (16 * 2 ^ i) : Nat) : Rat) := by
          have : 0 < 10 ^ (16 * 2 ^ i) := Nat.one_le_pow _ _ (by decide)
          exact_mod_cast this
        have := this.1
        have hr := rp_pos 1
        apply Rat.not_le.1; intro hc'
        have := Rat.mul_le_mul_of_nonneg_right hc' (Rat.le_of_lt hr)
        grind
      have hB0 : (0 : Rat) ≤ ((10 ^ (16 * 2 ^ i) : Nat) : Rat) := Rat.natCast_nonneg
      have hVB : V * ((10 ^ (16 * 2 ^ i) : Nat) : Rat) ≤ 10 ^ 308 := by
        push_cast at hb ⊢
        have := Rat.mul_le_mul_of_nonneg_left hP1 (Rat.mul_nonneg (Rat.le_of_lt hV) (by push_cast at hB0; exact hB0))
        grind
      have hiv := iv_mul hv (bigtens_iv hi) (Rat.le_of_lt ha0) (Rat.le_of_lt hV) (Rat.le_of_lt bp) hB0
      have hlim := lim_of_iv hiv hVB (by omega) (Rat.mul_nonneg (Rat.le_of_lt hV) hB0)
      obtain ⟨m1, m2, m3⟩ := mul_iv ha bf ha0 bp
        (by rw [bn]; obtain ⟨Z, hZ⟩ := grid_mul ha (bigN i : Int); exact Or.inr ⟨Z, by rw [← hZ]; push_cast; rfl⟩)
        hlim hv (bigtens_iv hi) (Rat.le_of_lt hV) hB0
      have hV' : 0 < V * ((10 ^ (16 * 2 ^ i) : Nat) : Rat) := by
        have : (0 : Rat) < ((10 ^ (16 * 2 ^ i) : Nat) : Rat) := by
          have : 0 < 10 ^ (16 * 2 ^ i) := Nat.one_le_pow _ _ (by decide)
          exact_mod_cast this
        exact Rat.mul_pos hV this
      obtain ⟨r1', r2, r3, r4, r5⟩ := ih hl' _ (ie + 1) _ (1 + (c + 1)) m1 m2 hV' m3 (by omega)
        (by push_cast at hb ⊢; rw [Rat.mul_assoc]; exact hb)
      refine ⟨r1', r2, ?_, by omega, by omega⟩
      have e : c + 2 * ((List.foldl (stepB j) (F64.mul a (bigtens i), ie + 1) is).2 - ie) =
          1 + (c + 1) + 2 * ((List.foldl (stepB j) (F64.mul a (bigtens i), ie + 1) is).2 - (ie + 1)) := by
        omega
      rw [e]
      push_cast at r3 ⊢
      rw [← Rat.mul_assoc]; exact r3
    · rename_i hbit
      simp only [hbit, Bool.false_eq_true, ↓reduceIte, Nat.one_mul] at hb ⊢
      obtain ⟨r1', r2, r3, r4, r5⟩ := ih hl' a ie V c ha ha0 hV hv (by omega) hb
      exact ⟨r1', r2, r3, r4, by omega⟩

end DQR

end PyLean.Binary64
