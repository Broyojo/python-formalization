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
  `eps = (ieps * u + 7) * 2^-52 * 10 ** (ilim - 1)` of dtoa.c:2442-2443 and :2474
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

/-! ## `10 ** k` the way the loops split it -/

def negOK (n : Nat) : Bool := decide (10 ^ n = 10 ^ (n % 16) * prodB (n / 16) (List.range 5))

set_option maxRecDepth 100000 in
theorem neg_all : (List.range 325).all negOK = true := by decide +kernel

theorem neg_at {n : Nat} (h : n < 325) : 10 ^ n = 10 ^ (n % 16) * prodB (n / 16) (List.range 5) := by
  have := List.all_eq_true.1 neg_all n (List.mem_range.2 h)
  unfold negOK at this
  exact of_decide_eq_true this

def posC (n : Nat) : Bool := (n / 16) &&& Bletch != 0

def posJ (n : Nat) : Nat := if posC n then (n / 16) &&& (Bletch - 1) else n / 16

def posOK (n : Nat) : Bool :=
  decide (10 ^ n = 10 ^ (n % 16) * prodB (posJ n) (List.range 5) * (if posC n then 10 ^ 256 else 1)) &&
    (!posC n || decide (256 ≤ n))

set_option maxRecDepth 100000 in
theorem pos_all : (List.range 309).all posOK = true := by decide +kernel

theorem pos_at {n : Nat} (h : n < 309) :
    10 ^ n = 10 ^ (n % 16) * prodB (posJ n) (List.range 5) * (if posC n then 10 ^ 256 else 1) ∧
      (posC n = true → 256 ≤ n) := by
  have := List.all_eq_true.1 pos_all n (List.mem_range.2 h)
  unfold posOK at this
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at this
  obtain ⟨a, b⟩ := this
  refine ⟨a, fun hc => ?_⟩
  rcases b with b | b
  · rw [hc] at b; cases b
  · exact b

theorem lo_r20 : pw (-1022) * r1 ^ 20 ≤ 1 / 10 ^ 300 := by unfold r1 eu; decide +kernel

/-- A value within `r1 ^ 20` of something at least `10 ** -300` is a normal double's size. -/
theorem low_of_iv {a A : Rat} {m : Nat} (h : Iv a A m) (hm : m ≤ 20) (hA : 1 / 10 ^ 300 ≤ A) (ha : 0 ≤ a) :
    pw (-1022) ≤ a := by
  have c1 := h.1
  have c2 := Rat.mul_le_mul_of_nonneg_left (rp_mono hm) ha
  have c3 := lo_r20
  apply Rat.not_lt.1; intro hc
  have := Rat.mul_lt_mul_of_pos_right hc (rp_pos 20)
  grind

theorem p10_pos (n : Nat) : (0 : Rat) < ((10 ^ n : Nat) : Rat) := by
  have : 0 < 10 ^ n := Nat.one_le_pow _ _ (by decide)
  exact_mod_cast this

theorem p10_le {a b : Nat} (h : a ≤ b) : ((10 ^ a : Nat) : Rat) ≤ ((10 ^ b : Nat) : Rat) := by
  exact_mod_cast Nat.pow_le_pow_right (by decide) h

theorem tens_pos' {m : Nat} (hm : m < 23) : (tens m).isFinite = true ∧ 0 < (tens m).toRat ∧
    Iv (tens m).toRat ((10 ^ m : Nat) : Rat) 0 := by
  obtain ⟨tf, tv⟩ := tens_exact m hm
  exact ⟨tf, by rw [tv]; exact p10_pos m, iv_eq tv⟩

theorem and15 (n : Nat) : n &&& 0xf = n % 16 := Nat.and_two_pow_sub_one_eq_mod n 4

/-- dtoa.c:2426-2433 (`k < 0`): `u` is within `r1 ^ (2 * ieps - 3)` of `x * 10 ** -k`. -/
theorem qs_neg_iv {x : F64} (xf : x.isFinite = true) (x0 : 0 < x.toRat) {k : Int} (hk : k < 0)
    (hk0 : -324 ≤ k) (hT : x.toRat * (10 : Rat) ^ (-k) ≤ 10) :
    (quickScale x k).1.isFinite = true ∧ 0 < (quickScale x k).1.toRat ∧
    Iv (quickScale x k).1.toRat (x.toRat * (10 : Rat) ^ (-k)) (2 * (quickScale x k).2 - 3) ∧
    2 ≤ (quickScale x k).2 ∧ (quickScale x k).2 ≤ 8 := by
  obtain ⟨n, hn⟩ : ∃ n : Nat, -k = n := ⟨(-k).toNat, by omega⟩
  have hn325 : n < 325 := by omega
  have e : quickScale x k = (List.range 5).foldl (stepB (n / 16)) (F64.mul x (tens (n % 16)), 2) := by
    unfold quickScale
    simp only [show ¬ (0 < k) by omega, ↓reduceIte, show (k != 0) = true by simp; omega,
      show (-k).toNat = n by omega, and15]
    rfl
  rw [e]
  rw [hn, Dk.z10_nat] at hT ⊢
  obtain ⟨tf, tp, tv⟩ := tens_pos' (m := n % 16) (by omega)
  have hsplit := neg_at hn325
  have hx0 := Rat.le_of_lt x0
  have hP := p10_pos (n % 16)
  have hVle : x.toRat * ((10 ^ (n % 16) : Nat) : Rat) ≤ 10 := by
    have := Rat.mul_le_mul_of_nonneg_left (p10_le (Nat.mod_le n 16)) hx0
    grind
  have h10 : (10 : Rat) ≤ 10 ^ 308 := by decide +kernel
  have iv0 := iv_mul (iv_refl (a := x.toRat)) tv hx0 hx0 (Rat.le_of_lt tp) (Rat.le_of_lt hP)
  have hlim := lim_of_iv iv0 (by grind) (by omega) (Rat.mul_nonneg hx0 (Rat.le_of_lt hP))
  obtain ⟨m1, m2, m3⟩ := mul_iv xf tf x0 tp
    (by
      obtain ⟨Z, hZ⟩ := grid_mul xf ((10 ^ (n % 16) : Nat) : Int)
      obtain ⟨-, tv'⟩ := tens_exact (n % 16) (by omega)
      exact Or.inr ⟨Z, by rw [tv', ← hZ]; push_cast; rfl⟩)
    hlim (iv_refl (a := x.toRat)) tv hx0 (Rat.le_of_lt hP)
  have hprod : x.toRat * ((10 ^ (n % 16) : Nat) : Rat) * ((prodB (n / 16) (List.range 5) : Nat) : Rat) =
      x.toRat * ((10 ^ n : Nat) : Rat) := by
    rw [hsplit]; push_cast; grind
  obtain ⟨f1, f2, f3, f4, f5⟩ := fold_iv (n / 16) (List.range 5) (fun i hi => List.mem_range.1 hi) _ 2 _ _
    m1 m2 (Rat.mul_pos x0 hP) m3 (by simp) (by rw [hprod]; grind)
  rw [hprod] at f3
  simp only [List.length_range] at f5
  refine ⟨f1, f2, ?_, f4, by omega⟩
  have e2 : 2 * ((List.range 5).foldl (stepB (n / 16)) (F64.mul x (tens (n % 16)), 2)).2 - 3 =
      1 + (0 + 0) + 2 * (((List.range 5).foldl (stepB (n / 16)) (F64.mul x (tens (n % 16)), 2)).2 - 2) := by
    omega
  rw [e2]; exact f3

theorem mul_inv_le {a B C : Rat} (hB : 0 < B) (h : a * B⁻¹ ≤ C) : a ≤ C * B := by
  have := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hB)
  have e : a * B⁻¹ * B = a := by have := Rat.mul_inv_cancel B (Rat.ne_of_gt hB); grind
  grind

/-- dtoa.c:2410-2425 (`k > 0`): `u` is within `r1 ^ (2 * ieps - 3)` of `x / 10 ** k`, given
`x / 10 ** k >= 10 ** -300` (so no quotient is subnormal). -/
theorem qs_pos_iv {x : F64} (xf : x.isFinite = true) (x0 : 0 < x.toRat) {k : Int} (hk : 0 < k)
    (hk1 : k ≤ 308) (hT : x.toRat * (10 : Rat) ^ (-k) ≤ 10)
    (hlow : 1 / 10 ^ 300 ≤ x.toRat * (10 : Rat) ^ (-k)) :
    (quickScale x k).1.isFinite = true ∧ 0 < (quickScale x k).1.toRat ∧
    Iv (quickScale x k).1.toRat (x.toRat * (10 : Rat) ^ (-k)) (2 * (quickScale x k).2 - 3) ∧
    2 ≤ (quickScale x k).2 ∧ (quickScale x k).2 ≤ 8 := by
  obtain ⟨n, hn⟩ : ∃ n : Nat, k = n := ⟨k.toNat, by omega⟩
  have hn309 : n < 309 := by omega
  have e : quickScale x k =
      (F64.div (if posC n then F64.div x (bigtens 4) else x)
        ((List.range 5).foldl (stepB (posJ n)) (tens (n % 16), if posC n then 3 else 2)).1,
       ((List.range 5).foldl (stepB (posJ n)) (tens (n % 16), if posC n then 3 else 2)).2) := by
    unfold quickScale posJ posC
    simp only [hk, ↓reduceIte, show k.toNat = n by omega, and15]
    split <;> rfl
  rw [e]
  rw [hn, Dk.z10_neg] at hT hlow ⊢
  obtain ⟨hsplit, h256⟩ := pos_at hn309
  obtain ⟨tf, tp, tv⟩ := tens_pos' (m := n % 16) (by omega)
  have hx0 := Rat.le_of_lt x0
  have hPn := p10_pos n
  have hP := p10_pos (n % 16)
  have h10 : (10 : Rat) ≤ 10 ^ 308 := by decide +kernel
  -- the divisor
  generalize hD : 10 ^ (n % 16) * prodB (posJ n) (List.range 5) = D at hsplit
  have hDle : ((D : Nat) : Rat) ≤ ((10 ^ n : Nat) : Rat) := by
    have : D ≤ 10 ^ n := by
      rw [hsplit]; split
      · exact Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by decide))
      · omega
    exact_mod_cast this
  have h308 : ((10 ^ n : Nat) : Rat) ≤ 10 ^ 308 := by
    have := p10_le (show n ≤ 308 by omega); push_cast at this ⊢; exact this
  have hDpos : (0 : Rat) < ((D : Nat) : Rat) := by
    rw [← hD]; push_cast
    exact Rat.mul_pos (by have := p10_pos (n % 16); push_cast at this; exact this)
      (by have := prodB_pos (posJ n) (List.range 5); exact_mod_cast this)
  obtain ⟨d1, d2, d3, d4, d5⟩ := fold_iv (posJ n) (List.range 5) (fun i hi => List.mem_range.1 hi) _
    (if posC n then 3 else 2) _ 0 tf tp hP tv (by simp)
    (by rw [← Rat.natCast_mul, hD]; exact Rat.le_trans hDle h308)
  rw [← Rat.natCast_mul, hD] at d3
  simp only [List.length_range] at d5
  generalize hF : (List.range 5).foldl (stepB (posJ n)) (tens (n % 16), if posC n then 3 else 2) = F
    at d1 d2 d3 d4 d5 ⊢
  obtain ⟨ds, ie⟩ := F
  simp only at d1 d2 d3 d4 d5 ⊢
  have hxle : x.toRat ≤ 10 * ((10 ^ n : Nat) : Rat) := mul_inv_le hPn hT
  by_cases hc : posC n = true
  · simp only [hc, ↓reduceIte] at hsplit d3 d4 d5 ⊢
    have hn256 := h256 hc
    obtain ⟨bf, -, -, -⟩ := bigtens_facts 4 (by decide)
    have bi := bigtens_iv (i := 4) (by decide)
    have hB := p10_pos (16 * 2 ^ 4)
    have bp : 0 < (bigtens 4).toRat := by
      apply Rat.not_le.1; intro hc'
      have := Rat.mul_le_mul_of_nonneg_right hc' (Rat.le_of_lt (rp_pos 1))
      have := bi.1; grind
    have e256 : ((10 ^ (16 * 2 ^ 4) : Nat) : Rat) = ((10 ^ 256 : Nat) : Rat) := rfl
    rw [e256] at bi hB
    have ivq := iv_div (iv_refl (a := x.toRat)) bi hx0 hx0 bp hB
    -- x / 10^256 is at least 10^-300 and at most 10^308
    have hlo1 : 1 / 10 ^ 300 ≤ x.toRat / ((10 ^ 256 : Nat) : Rat) := by
      have : x.toRat * ((10 ^ n : Nat) : Rat)⁻¹ ≤ x.toRat / ((10 ^ 256 : Nat) : Rat) := by
        rw [Rat.div_def]
        apply Rat.mul_le_mul_of_nonneg_left _ hx0
        have := p10_le hn256
        have i1 : ((10 ^ 256 : Nat) : Rat)⁻¹ * ((10 ^ n : Nat) : Rat)⁻¹ * ((10 ^ 256 : Nat) : Rat) ≤
            ((10 ^ 256 : Nat) : Rat)⁻¹ * ((10 ^ n : Nat) : Rat)⁻¹ * ((10 ^ n : Nat) : Rat) :=
          Rat.mul_le_mul_of_nonneg_left this
            (Rat.le_of_lt (Rat.mul_pos (Rat.inv_pos.2 (p10_pos 256)) (Rat.inv_pos.2 hPn)))
        have a1 := Rat.mul_inv_cancel _ (Rat.ne_of_gt (p10_pos 256))
        have a2 := Rat.mul_inv_cancel _ (Rat.ne_of_gt hPn)
        grind
      exact Rat.le_trans hlow this
    have hhi1 : x.toRat / ((10 ^ 256 : Nat) : Rat) ≤ 10 ^ 308 := by
      rw [Rat.div_def]
      have c : (10 : Rat) * ((10 ^ n : Nat) : Rat) * ((10 ^ 256 : Nat) : Rat)⁻¹ ≤ 10 ^ 308 := by
        have := Rat.mul_le_mul_of_nonneg_left h308 (show (0 : Rat) ≤ 10 by decide)
        have q : (10 : Rat) * 10 ^ 308 * ((10 ^ 256 : Nat) : Rat)⁻¹ ≤ 10 ^ 308 := by decide +kernel
        have := Rat.mul_le_mul_of_nonneg_right this (Rat.le_of_lt (Rat.inv_pos.2 (p10_pos 256)))
        grind
      have := Rat.mul_le_mul_of_nonneg_right hxle (Rat.le_of_lt (Rat.inv_pos.2 (p10_pos 256)))
      grind
    have hq0 : 0 ≤ x.toRat / ((10 ^ 256 : Nat) : Rat) := by
      rw [Rat.div_def]; exact Rat.mul_nonneg hx0 (Rat.le_of_lt (Rat.inv_pos.2 (p10_pos 256)))
    have hdq0 : 0 ≤ x.toRat / (bigtens 4).toRat := by
      rw [Rat.div_def]; exact Rat.mul_nonneg hx0 (Rat.le_of_lt (Rat.inv_pos.2 bp))
    obtain ⟨u1f, u1p, u1v⟩ := div_iv xf bf x0 bp
      (low_of_iv ivq (by omega) (Rat.le_trans (by decide +kernel) hlo1) hdq0)
      (lim_of_iv ivq hhi1 (by omega) hq0) (iv_refl (a := x.toRat)) bi hx0 hB
    generalize F64.div x (bigtens 4) = u1 at u1f u1p u1v ⊢
    -- the quotient
    have ivf := iv_div u1v d3 (Rat.le_of_lt u1p) hq0 d2 hDpos
    have hT' : x.toRat / ((10 ^ 256 : Nat) : Rat) / ((D : Nat) : Rat) = x.toRat * ((10 ^ n : Nat) : Rat)⁻¹ := by
      rw [hsplit]; push_cast
      have := Rat.ne_of_gt hDpos; have := Rat.ne_of_gt (p10_pos 256); push_cast at this; grind
    rw [hT'] at ivf
    have hq1 : 0 ≤ u1.toRat / ds.toRat := by
      rw [Rat.div_def]; exact Rat.mul_nonneg (Rat.le_of_lt u1p) (Rat.le_of_lt (Rat.inv_pos.2 d2))
    obtain ⟨g1, g2, g3⟩ := div_iv u1f d1 u1p d2
      (low_of_iv ivf (by omega) hlow hq1) (lim_of_iv ivf (Rat.le_trans hT h10) (by omega) (by grind))
      u1v d3 hq0 hDpos
    rw [hT'] at g3
    refine ⟨g1, g2, ?_, by omega, by omega⟩
    have e2 : 2 * ie - 3 = 1 + (1 + (0 + 1) + (0 + 2 * (ie - 3))) := by omega
    rw [e2]; exact g3
  · have hc' : posC n = false := by simpa using hc
    simp only [hc', Bool.false_eq_true, ↓reduceIte, Nat.mul_one] at hsplit d3 d4 d5 ⊢
    have ivf := iv_div (iv_refl (a := x.toRat)) d3 hx0 hx0 d2 hDpos
    have hT' : x.toRat / ((D : Nat) : Rat) = x.toRat * ((10 ^ n : Nat) : Rat)⁻¹ := by
      rw [hsplit, Rat.div_def]
    rw [hT'] at ivf
    have hq1 : 0 ≤ x.toRat / ds.toRat := by
      rw [Rat.div_def]; exact Rat.mul_nonneg hx0 (Rat.le_of_lt (Rat.inv_pos.2 d2))
    obtain ⟨g1, g2, g3⟩ := div_iv xf d1 x0 d2
      (low_of_iv ivf (by omega) hlow hq1) (lim_of_iv ivf (Rat.le_trans hT h10) (by omega) (by grind))
      (iv_refl (a := x.toRat)) d3 hx0 hDpos
    rw [hT'] at g3
    refine ⟨g1, g2, ?_, by omega, by omega⟩
    have e2 : 2 * ie - 3 = 1 + (0 + (0 + 2 * (ie - 2))) := by omega
    rw [e2]; exact g3

/-- dtoa.c:2401-2433 as a whole: `u` is within `r1 ^ (2 * ieps - 3)` of `x * 10 ** -k`. -/
theorem qs_iv {x : F64} (xf : x.isFinite = true) (x0 : 0 < x.toRat) {k : Int} (hk0 : -324 ≤ k)
    (hk1 : k ≤ 308) (hT : x.toRat * (10 : Rat) ^ (-k) ≤ 10)
    (hlow : 0 < k → 1 / 10 ^ 300 ≤ x.toRat * (10 : Rat) ^ (-k)) :
    (quickScale x k).1.isFinite = true ∧ 0 < (quickScale x k).1.toRat ∧
    Iv (quickScale x k).1.toRat (x.toRat * (10 : Rat) ^ (-k)) (2 * (quickScale x k).2 - 3) ∧
    2 ≤ (quickScale x k).2 ∧ (quickScale x k).2 ≤ 8 := by
  rcases Int.lt_trichotomy k 0 with h | h | h
  · exact qs_neg_iv xf x0 h hk0 hT
  · subst h
    have e : quickScale x 0 = (x, 2) := by unfold quickScale; simp
    rw [e]
    simp only
    have e1 : x.toRat * (10 : Rat) ^ (-(0 : Int)) = x.toRat := by
      rw [show -(0 : Int) = ((0 : Nat) : Int) from rfl, Dk.z10_nat]; simp
    rw [e1]
    exact ⟨xf, x0, iv_mono iv_refl (by omega) (Rat.le_of_lt x0) (Rat.le_of_lt x0), by omega, by omega⟩
  · exact qs_pos_iv xf x0 h hk1 hT (hlow h)

open Dk DQ in
theorem kOf_le298 (u : F64) {d : F64} (hd : d.isFinite = true) (hd1 : 1 ≤ d.toRat) (hd2 : d.toRat < 2)
    {i : Int} (hi0 : -1100 ≤ i) (hi1 : i ≤ 990) : (D2.kOf u d i).1 ≤ 298 := by
  obtain ⟨f, l, u'⟩ := ds_range hd hd1 hd2 hi0 (by omega)
  obtain ⟨-, -, hn⟩ := ds_near hd hd1 hd2 hi0 (by omega)
  have hk1 := k1_floor f l u'
  have riu : (i : Rat) ≤ 990 := by have := intR_le hi1; push_cast at this; exact this
  have : (dsF d i).toRat < 299 := by unfold dsE q1 q2 q3 at hn; grind
  have hf : (dsF d i).toRat.floor < 299 := Rat.floor_lt_iff.2 (by push_cast; exact this)
  unfold D2.kOf
  simp only
  rw [hk1]
  generalize (dsF d i).toRat.floor = K at hf
  split
  · split <;> simp only <;> omega
  · simp only; omega

/-- A `k > 0` from dtoa.c:2320-2330 leaves `x / 10 ** k >= 10 ** -300`: the double is normal
with binary exponent at least 0, and below `2 ** 991` the estimate gives `k <= 298`. -/
theorem k_low {u : F64} (uf : u.isFinite = true) (us : u.sign = false) (hz : u.isZero = false)
    (hk : 0 < (D2.kOf u (D2.tripOf u (d2b u).2.1 (d2b u).2.2).1 (D2.tripOf u (d2b u).2.1 (d2b u).2.2).2.1).1) :
    1 / 10 ^ 300 ≤ u.toRat * (10 : Rat) ^ (-(D2.kOf u (D2.tripOf u (d2b u).2.1 (d2b u).2.2).1
      (D2.tripOf u (d2b u).2.1 (d2b u).2.2).2.1).1) := by
  have hx0 : 0 ≤ u.toRat := by rw [toRat_of_finite uf, us]; exact mantVal_nonneg u
  unfold D2.tripOf at hk ⊢
  rw [Dk.i0_eq us] at hk ⊢
  by_cases hb : u.bexp = 0
  · exfalso
    simp only [hb, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hk
    obtain ⟨a1, a2, a3, a4, a5, -⟩ := Dk.k_sub us uf hb hz rfl rfl
    obtain ⟨L, hL, -, l2, -⟩ := Dk.sub_len us uf hb hz
    have := (D2.k_up u a1 a2 a3 a4 a5).2 (by rw [hL]; unfold Bias P; omega)
    omega
  · have hb' : (u.bexp != 0) = true := by simp [hb]
    simp only [hb', ↓reduceIte] at hk ⊢
    obtain ⟨d2f, d2a, d2b'⟩ := Dk.d2_facts (u := u) us
    have hbl := bexp_lt u
    have hfin := (isFinite_eq u).1 uf
    have hv := Dk.d2_val us uf hb
    have h308 := DQ.kOf_le308 u d2f d2a d2b' (i := (u.bexp : Int) - Bias) (by unfold Bias; omega)
      (by unfold Bias; omega)
    have hup := D2.k_up u d2f d2a d2b' (i := (u.bexp : Int) - Bias) (by unfold Bias; omega)
      (by unfold Bias; omega)
    have h298 := fun h => kOf_le298 u d2f d2a d2b' (i := (u.bexp : Int) - Bias) (by unfold Bias; omega) h
    generalize (D2.kOf u (mkWords ((word0 u &&& Frac_mask) ||| Exp_1) (word1 u))
      ((u.bexp : Int) - Bias)).1 = K at hk h308 hup h298 ⊢
    generalize mkWords ((word0 u &&& Frac_mask) ||| Exp_1) (word1 u) = d at d2f d2a d2b' hv
    generalize hI : (u.bexp : Int) - Bias = I at hv hup h298
    have hI0 : 0 ≤ I := by
      apply Int.not_lt.1; intro hc; have := hup.2 (by omega); omega
    have hxI : pw I ≤ u.toRat := by
      rw [hv]
      have := Rat.mul_le_mul_of_nonneg_right d2a (Rat.le_of_lt (pw_pos I))
      grind
    by_cases hI1 : I ≤ 990
    · have hK := h298 hI1
      have a1 : (10 : Rat) ^ (-(298 : Int)) ≤ (10 : Rat) ^ (-K) := Dk.ten_le (by omega)
      have a2 : (1 : Rat) ≤ u.toRat := Rat.le_trans (by have := pw_le hI0; rw [pw_zero] at this; exact this) hxI
      have a3 : (1 : Rat) / 10 ^ 300 ≤ (10 : Rat) ^ (-(298 : Int)) := by decide +kernel
      have a4 := Rat.mul_le_mul_of_nonneg_right a2 (Rat.le_of_lt (Rat.zpow_pos (n := -K) (by decide : (0 : Rat) < 10)))
      grind
    · have a1 : (10 : Rat) ^ (-(308 : Int)) ≤ (10 : Rat) ^ (-K) := Dk.ten_le (by omega)
      have a2 : pw 991 ≤ u.toRat := Rat.le_trans (pw_le (by omega)) hxI
      have a3 : (1 : Rat) / 10 ^ 300 ≤ pw 991 * (10 : Rat) ^ (-(308 : Int)) := by decide +kernel
      have a4 := Rat.mul_le_mul_of_nonneg_right a2 (Rat.le_of_lt (Rat.zpow_pos (n := -K) (by decide : (0 : Rat) < 10)))
      have a5 := Rat.mul_le_mul_of_nonneg_left a1 (Rat.le_of_lt (pw_pos 991))
      grind

/-! ## `eps`, dtoa.c:2442-2443 and :2474 -/

/-- `word0(&eps) -= (P-1)*Exp_msk1` divides a double `>= 7` by `2 ** 52` exactly. -/
theorem sw52 {e : F64} (ef : e.isFinite = true) (es : e.sign = false) (e7 : 7 ≤ e.toRat) :
    (setWord0 e (word0 e + 2 ^ 32 - (P - 1) * Exp_msk1)).isFinite = true ∧
    (setWord0 e (word0 e + 2 ^ 32 - (P - 1) * Exp_msk1)).toRat = e.toRat * pw (-52) := by
  have hb53 : 53 ≤ e.bexp := by
    apply Nat.not_lt.1; intro hc
    have hv := toRat_of_finite ef
    simp only [es, Bool.false_eq_true, ↓reduceIte] at hv
    have hm : (e.mant : Rat) < 9007199254740992 := by
      have := mant_lt e; have : e.mant < 9007199254740992 := by omega
      exact_mod_cast this
    have hl : e.lsbExp ≤ -1023 := by unfold F64.lsbExp; omega
    have a := Rat.mul_le_mul_of_nonneg_left (pw_le hl) (show (0 : Rat) ≤ (e.mant : Rat) from Rat.natCast_nonneg)
    have b := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt hm) (Rat.le_of_lt (pw_pos (-1023)))
    have c : (9007199254740992 : Rat) * pw (-1023) < 7 := by decide +kernel
    grind
  have hfin := (isFinite_eq e).1 ef
  have hbl := bexp_lt e
  obtain ⟨w1, w2, w3⟩ := word_parts e
  simp only [es, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at w1
  have hfl := frac_lt e
  have hw : (word0 e + 2 ^ 32 - (P - 1) * Exp_msk1) % 2 ^ 32 = (e.bexp - 52) * 2 ^ 20 + e.frac / 2 ^ 32 := by
    rw [w1]; unfold Exp_msk1 P; omega
  have hbits : (setWord0 e (word0 e + 2 ^ 32 - (P - 1) * Exp_msk1)).bits = (e.bexp - 52) * 2 ^ 52 + e.frac := by
    unfold setWord0 mkWords
    rw [hw, w2, bits_ofBits]; omega
  generalize setWord0 e (word0 e + 2 ^ 32 - (P - 1) * Exp_msk1) = y at hbits ⊢
  have hbe : y.bexp = e.bexp - 52 := by show (y.bits / 2 ^ 52) % 2048 = _; rw [hbits]; omega
  have hfr : y.frac = e.frac := by show y.bits % 2 ^ 52 = _; rw [hbits]; omega
  have hsg : y.sign = false := by unfold F64.sign; rw [hbits]; simp; omega
  have hyf : y.isFinite = true := by rw [isFinite_eq, hbe]; omega
  refine ⟨hyf, ?_⟩
  rw [toRat_of_finite hyf, toRat_of_finite ef, hsg, es]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hm : y.mant = e.mant := by
    unfold F64.mant; rw [hbe, hfr, if_neg (show e.bexp - 52 ≠ 0 by omega), if_neg (show e.bexp ≠ 0 by omega)]
  have hl : y.lsbExp = e.lsbExp + -52 := by
    unfold F64.lsbExp; rw [hbe]; omega
  rw [hm, hl, pw_add, Rat.mul_assoc]

theorem ofNat_hasVal (n : Nat) (h : n < 2 ^ 53) : HasVal (F64.ofInt (n : Int)) (n : Rat) := by
  have := ofInt_hasVal (n := (n : Int)) (by omega)
  obtain ⟨a, b⟩ := this
  exact ⟨a, by rw [b]; rfl⟩

/-- `eps = ieps * u + 7`, then `word0(&eps) -= (P-1)*Exp_msk1`: at least
`(ieps * u + 7) * (1 - 2^-53)^2 * 2^-52`, positive and small. -/
theorem eps1_facts {u : F64} (uf : u.isFinite = true) (u0 : 0 < u.toRat) (u10 : u.toRat < 10) {ie : Nat}
    (hie1 : 1 ≤ ie) (hie : ie ≤ 9) :
    (setWord0 (F64.add (F64.mul (F64.ofInt ie) u) (F64.ofInt 7))
      (word0 (F64.add (F64.mul (F64.ofInt ie) u) (F64.ofInt 7)) + 2 ^ 32 - (P - 1) * Exp_msk1)).isFinite = true ∧
    ((ie : Rat) * u.toRat + 7) * (1 - eu) ^ 2 * pw (-52) ≤
      (setWord0 (F64.add (F64.mul (F64.ofInt ie) u) (F64.ofInt 7))
        (word0 (F64.add (F64.mul (F64.ofInt ie) u) (F64.ofInt 7)) + 2 ^ 32 - (P - 1) * Exp_msk1)).toRat ∧
    (setWord0 (F64.add (F64.mul (F64.ofInt ie) u) (F64.ofInt 7))
        (word0 (F64.add (F64.mul (F64.ofInt ie) u) (F64.ofInt 7)) + 2 ^ 32 - (P - 1) * Exp_msk1)).toRat ≤
      200 * pw (-52) := by
  obtain ⟨if', iv'⟩ := ofNat_hasVal ie (by omega)
  obtain ⟨sf, sv⟩ := ofInt_hasVal (n := 7) (by decide)
  have sv' : (F64.ofInt 7).toRat = 7 := by rw [sv]; rfl
  have hie0 : (1 : Rat) ≤ (ie : Rat) := by exact_mod_cast hie1
  have hie9 : (ie : Rat) ≤ 9 := by exact_mod_cast hie
  have hq : 0 < (ie : Rat) * u.toRat := Rat.mul_pos (by grind) u0
  have hq90 : (ie : Rat) * u.toRat ≤ 90 := by
    have := Rat.mul_le_mul_of_nonneg_right hie9 (Rat.le_of_lt u0)
    grind
  have hlim : (ie : Rat) * u.toRat < overflowLimit := by
    have : (90 : Rat) < overflowLimit := by decide +kernel
    grind
  have hg : ∃ Z : Int, (ie : Rat) * u.toRat = (Z : Rat) * pw (-1074) := by
    obtain ⟨Z, hZ⟩ := grid_mul uf (ie : Int)
    exact ⟨Z, by rw [← hZ]; push_cast; grind⟩
  rw [mul_of_finite if' uf, iv', if_neg (Rat.ne_of_gt hq)]
  have pf : (ofRat ((ie : Rat) * u.toRat)).isFinite = true :=
    (ofRat_isFinite _).2 (by rw [abs_of_nonneg (Rat.le_of_lt hq)]; exact hlim)
  obtain ⟨p1, p2⟩ := rnd_rel hq (Or.inr hg) pf
  generalize ofRat ((ie : Rat) * u.toRat) = pp at pf p1 p2
  have heu : (0 : Rat) < 1 - eu := by unfold eu; decide +kernel
  have heu' : (1 : Rat) + eu ≤ 101 / 100 := by unfold eu; decide +kernel
  have pp0 : 0 < pp.toRat := Rat.not_le.1 fun h => absurd (Rat.le_trans p1 h) (Rat.not_le.2 (Rat.mul_pos hq heu))
  have pp180 : pp.toRat ≤ 91 := by
    have := Rat.mul_le_mul_of_nonneg_left heu' (Rat.le_of_lt hq)
    grind
  have hs : 0 < pp.toRat + 7 := by grind
  rw [add_of_finite pf sf, sv', if_neg (Rat.ne_of_gt hs)]
  have sf' : (ofRat (pp.toRat + 7)).isFinite = true :=
    (ofRat_isFinite _).2 (by
      rw [abs_of_nonneg (Rat.le_of_lt hs)]
      have : (187 : Rat) < overflowLimit := by decide +kernel
      grind)
  have hn7 : pw (-1022) ≤ pp.toRat + 7 := by
    have : pw (-1022) ≤ 7 := by decide +kernel
    grind
  obtain ⟨s1, s2⟩ := rnd_rel hs (Or.inl hn7) sf'
  have rep7 : Rep binary64 7 := by
    have := Dk.rep_dy 7 0 (by decide) (by decide); rw [pw_zero, Rat.mul_one] at this; exact this
  have e07 := Dk.rnd_ge rep7 (show (7 : Rat) ≤ pp.toRat + 7 by grind) sf'
  generalize ofRat (pp.toRat + 7) = e0 at sf' s1 s2 e07
  have es : e0.sign = false := by
    cases h : e0.sign
    · rfl
    · have := Dk.toRat_nonpos_of_sign sf' h; grind
  obtain ⟨w1, w2⟩ := sw52 sf' es e07
  refine ⟨w1, ?_, ?_⟩
  · rw [w2]
    apply Rat.mul_le_mul_of_nonneg_right _ (Rat.le_of_lt (pw_pos (-52)))
    have a := Rat.mul_le_mul_of_nonneg_right p1 (Rat.le_of_lt heu)
    have b := Rat.mul_le_mul_of_nonneg_right (show (ie : Rat) * u.toRat * (1 - eu) + 7 ≤ pp.toRat + 7 by grind)
      (Rat.le_of_lt heu)
    have c : (ie : Rat) * u.toRat * (1 - eu) * (1 - eu) + 7 * (1 - eu) * (1 - eu) ≤
        (ie : Rat) * u.toRat * (1 - eu) * (1 - eu) + 7 * (1 - eu) := by
      have : (1 - eu) * (1 - eu) ≤ 1 - eu := by unfold eu; decide +kernel
      have := Rat.mul_le_mul_of_nonneg_left this (show (0 : Rat) ≤ 7 by decide)
      grind
    rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_zero, Rat.one_mul]
    grind
  · rw [w2]
    apply Rat.mul_le_mul_of_nonneg_right _ (Rat.le_of_lt (pw_pos (-52)))
    have := Rat.mul_le_mul_of_nonneg_left heu' (Rat.le_of_lt hs)
    grind

/-- The comparison `budget`: `r1 ^ (2 * ieps - 3) - 1 <= 2 * ieps * 2^-53 * (1 - 2^-53)^3`. -/
def budOK (ie : Nat) : Bool := ie < 2 || decide (r1 ^ (2 * ie - 3) - 1 ≤ 2 * (ie : Rat) * eu * (1 - eu) ^ 3)

theorem bud_all : (List.range 10).all budOK = true := by unfold budOK r1 eu; decide +kernel

theorem bud_at {ie : Nat} (h2 : 2 ≤ ie) (h9 : ie ≤ 9) : r1 ^ (2 * ie - 3) - 1 ≤ 2 * (ie : Rat) * eu * (1 - eu) ^ 3 := by
  have := List.all_eq_true.1 bud_all ie (List.mem_range.2 (by omega))
  unfold budOK at this
  simp only [Bool.or_eq_true, decide_eq_true_eq, show ¬ ie < 2 by omega, false_or] at this
  exact this

/-- `eps` covers the error: the scaling error `E1` plus `10/9 * 2^-53` for the digit loop,
scaled by `10 ** (ilim - 1)`, plus `2^-53` for rounding `0.5 ± eps`. -/
theorem key_bound {u E1 e2 : Rat} {ie : Nat} {n : Int} (hn : 0 ≤ n) (hie2 : 2 ≤ ie) (hie9 : ie ≤ 9)
    (hu : 0 ≤ u) (hE : E1 ≤ u * (r1 ^ (2 * ie - 3) - 1))
    (he : ((ie : Rat) * u + 7) * (1 - eu) ^ 3 * (2 * eu) * (10 : Rat) ^ n ≤ e2) :
    (10 : Rat) ^ n * (E1 + 10 * eu / 9) + eu ≤ e2 := by
  have b := bud_at hie2 hie9
  have c : 10 * eu / 9 + eu ≤ 7 * (1 - eu) ^ 3 * (2 * eu) := by unfold eu; decide +kernel
  have h1 : (1 : Rat) ≤ (10 : Rat) ^ n := by
    have := Dk.ten_le (a := 0) (b := n) hn; simpa using this
  have hp : (0 : Rat) < (10 : Rat) ^ n := Rat.zpow_pos (by decide)
  have d := Rat.mul_le_mul_of_nonneg_left b hu
  have hE' : E1 + 10 * eu / 9 + eu ≤ ((ie : Rat) * u + 7) * (1 - eu) ^ 3 * (2 * eu) := by
    have : u * (2 * (ie : Rat) * eu * (1 - eu) ^ 3) = (ie : Rat) * u * (1 - eu) ^ 3 * (2 * eu) := by grind
    have e : ((ie : Rat) * u + 7) * (1 - eu) ^ 3 * (2 * eu) =
        (ie : Rat) * u * (1 - eu) ^ 3 * (2 * eu) + 7 * (1 - eu) ^ 3 * (2 * eu) := by grind
    grind
  have f := Rat.mul_le_mul_of_nonneg_left hE' (Rat.le_of_lt hp)
  have g : eu ≤ (10 : Rat) ^ n * eu := by
    have := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt eu_pos); grind
  have e3 : (10 : Rat) ^ n * (E1 + 10 * eu / 9 + eu) = (10 : Rat) ^ n * (E1 + 10 * eu / 9) + (10 : Rat) ^ n * eu := by
    grind
  have e4 : (10 : Rat) ^ n * (((ie : Rat) * u + 7) * (1 - eu) ^ 3 * (2 * eu)) =
      ((ie : Rat) * u + 7) * (1 - eu) ^ 3 * (2 * eu) * (10 : Rat) ^ n := by grind
  grind

/-! ## The comparisons -/

theorem half_facts : dHalf.isFinite = true ∧ dHalf.toRat = 1 / 2 := by
  obtain ⟨a, b⟩ := dHalf_hasVal
  exact ⟨a, by rw [b]; decide +kernel⟩

theorem rep_of {x : F64} (hx : x.isFinite = true) : Rep binary64 x.toRat := toRat_rep hx

theorem eu_lt : eu < 1 / 4 := by unfold eu; decide +kernel

/-- `u > 0.5 + eps` (dtoa.c:2481) for `u` in `[0, 1)` and `0 < eps <= 1`: then `eps < 1/2` and
`u > 1/2 + eps - 2^-53`. -/
theorem cmp_up {w eps : F64} (wf : w.isFinite = true) (w0 : 0 ≤ w.toRat) (w1 : w.toRat < 1)
    (ef : eps.isFinite = true) (e0 : 0 < eps.toRat) (e1 : eps.toRat ≤ 1)
    (h : F64.gt w (F64.add dHalf eps) = true) : eps.toRat < 1 / 2 ∧ 1 / 2 + eps.toRat - eu < w.toRat := by
  obtain ⟨hf, hv⟩ := half_facts
  have hq : 0 < 1 / 2 + eps.toRat := by grind
  rw [add_of_finite hf ef, hv, if_neg (Rat.ne_of_gt hq)] at h
  have qf : (ofRat (1 / 2 + eps.toRat)).isFinite = true :=
    (ofRat_isFinite _).2 (by
      rw [abs_of_nonneg (Rat.le_of_lt hq)]
      have : (3 / 2 : Rat) < overflowLimit := by decide +kernel
      grind)
  unfold F64.gt at h
  rw [lt_of_finite qf wf] at h
  simp only [decide_eq_true_eq] at h
  have hn : pw (-1022) ≤ 1 / 2 + eps.toRat := by
    have : pw (-1022) ≤ 1 / 2 := by decide +kernel
    grind
  obtain ⟨a, -⟩ := rnd_rel hq (Or.inl hn) qf
  have he : eps.toRat < 1 / 2 := by
    apply Rat.not_le.1; intro hc
    have r1' : Rep binary64 1 := by
      have := Dk.rep_dy 1 0 (by decide) (by decide); rw [pw_zero, Rat.mul_one] at this; exact this
    have := Dk.rnd_ge r1' (show (1 : Rat) ≤ 1 / 2 + eps.toRat by grind) qf
    grind
  refine ⟨he, ?_⟩
  have : (1 / 2 + eps.toRat) * eu ≤ eu := by
    have := Rat.mul_le_mul_of_nonneg_right (show 1 / 2 + eps.toRat ≤ 1 by grind) (Rat.le_of_lt eu_pos)
    grind
  grind

/-- `u < 0.5 - eps` (dtoa.c:2483): then `eps < 1/2` and `u < 1/2 - eps + 2^-53`. -/
theorem cmp_down {w eps : F64} (wf : w.isFinite = true) (w0 : 0 ≤ w.toRat)
    (ef : eps.isFinite = true) (e0 : 0 < eps.toRat) (e1 : eps.toRat ≤ 1)
    (h : F64.lt w (F64.sub dHalf eps) = true) : eps.toRat < 1 / 2 ∧ w.toRat < 1 / 2 - eps.toRat + eu := by
  obtain ⟨hf, hv⟩ := half_facts
  unfold F64.sub at h
  have nf : eps.neg.isFinite = true := by rw [neg_isFinite]; exact ef
  rw [add_of_finite hf nf, hv, toRat_neg] at h
  by_cases hq0 : 1 / 2 + -eps.toRat = 0
  · rw [if_pos hq0] at h
    rw [lt_of_finite wf (zero_isFinite _), zero_toRat] at h
    simp only [decide_eq_true_eq] at h
    grind
  rw [if_neg hq0] at h
  have qf : (ofRat (1 / 2 + -eps.toRat)).isFinite = true :=
    (ofRat_isFinite _).2 (by
      apply Dk.lim_of_le (B := 1) (by grind) (by grind) (by decide))
  rw [lt_of_finite wf qf] at h
  simp only [decide_eq_true_eq] at h
  by_cases hq : 0 < 1 / 2 + -eps.toRat
  · have hg : ∃ Z : Int, 1 / 2 + -eps.toRat = (Z : Rat) * pw (-1074) := by
      obtain ⟨Z, hZ⟩ := grid_of ef
      refine ⟨2 ^ 1073 - Z, ?_⟩
      rw [hZ]
      have : (1 / 2 : Rat) = ((2 ^ 1073 : Int) : Rat) * pw (-1074) := by decide +kernel
      rw [this]; push_cast; grind
    obtain ⟨-, b⟩ := rnd_rel hq (Or.inr hg) qf
    refine ⟨by grind, ?_⟩
    have : (1 / 2 + -eps.toRat) * eu ≤ eu := by
      have := Rat.mul_le_mul_of_nonneg_right (show 1 / 2 + -eps.toRat ≤ 1 by grind) (Rat.le_of_lt eu_pos)
      grind
    grind
  · exfalso
    have := Dk.rnd_le rep_zero (show 1 / 2 + -eps.toRat ≤ 0 by grind) qf
    grind

/-- `u -= 5.; if (u > eps)` (dtoa.c:2446-2448): then `u - 5 > eps`. -/
theorem cmp5_up {u eps : F64} (uf : u.isFinite = true) (u0 : 0 ≤ u.toRat) (u1 : u.toRat < 10)
    (ef : eps.isFinite = true) (e0 : 0 < eps.toRat)
    (h : F64.gt (F64.sub u (F64.ofInt 5)) eps = true) : eps.toRat < u.toRat - 5 := by
  obtain ⟨ff, fv⟩ := ofInt_hasVal (n := 5) (by decide)
  have fv' : (F64.ofInt 5).toRat = 5 := by rw [fv]; rfl
  unfold F64.sub at h
  have nf : (F64.ofInt 5).neg.isFinite = true := by rw [neg_isFinite]; exact ff
  rw [add_of_finite uf nf, toRat_neg, fv'] at h
  unfold F64.gt at h
  by_cases hq0 : u.toRat + -5 = 0
  · rw [if_pos hq0, lt_of_finite ef (zero_isFinite _), zero_toRat] at h
    simp only [decide_eq_true_eq] at h; grind
  rw [if_neg hq0] at h
  have qf : (ofRat (u.toRat + -5)).isFinite = true :=
    (ofRat_isFinite _).2 (Dk.lim_of_le (B := 10) (by grind) (by grind) (by decide))
  rw [lt_of_finite ef qf] at h
  simp only [decide_eq_true_eq] at h
  apply Rat.not_le.1; intro hc
  have := Dk.rnd_le (rep_of ef) (show u.toRat + -5 ≤ eps.toRat by grind) qf
  grind

/-- `if (u < -eps)` (dtoa.c:2449): then `u - 5 < -eps`. -/
theorem cmp5_down {u eps : F64} (uf : u.isFinite = true) (u0 : 0 ≤ u.toRat) (u1 : u.toRat < 10)
    (ef : eps.isFinite = true) (e0 : 0 < eps.toRat)
    (h : F64.lt (F64.sub u (F64.ofInt 5)) eps.neg = true) : u.toRat - 5 < -eps.toRat := by
  obtain ⟨ff, fv⟩ := ofInt_hasVal (n := 5) (by decide)
  have fv' : (F64.ofInt 5).toRat = 5 := by rw [fv]; rfl
  unfold F64.sub at h
  have nf : (F64.ofInt 5).neg.isFinite = true := by rw [neg_isFinite]; exact ff
  have nef : eps.neg.isFinite = true := by rw [neg_isFinite]; exact ef
  rw [add_of_finite uf nf, toRat_neg, fv'] at h
  by_cases hq0 : u.toRat + -5 = 0
  · rw [if_pos hq0, lt_of_finite (zero_isFinite _) nef, zero_toRat, toRat_neg] at h
    simp only [decide_eq_true_eq] at h; grind
  rw [if_neg hq0] at h
  have qf : (ofRat (u.toRat + -5)).isFinite = true :=
    (ofRat_isFinite _).2 (Dk.lim_of_le (B := 10) (by grind) (by grind) (by decide))
  rw [lt_of_finite qf nef, toRat_neg] at h
  simp only [decide_eq_true_eq] at h
  apply Rat.not_le.1; intro hc
  have := Dk.rnd_ge (rep_neg (rep_of ef)) (show -eps.toRat ≤ u.toRat + -5 by grind) qf
  grind

/-! ## The digit loop, dtoa.c:2474-2490 -/

/-- `L = (Long)u; u -= L` for `u` in `[0, 10)`: a digit, and an exact subtraction. -/
theorem step_val {u : F64} (uf : u.isFinite = true) (u0 : 0 ≤ u.toRat) (u1 : u.toRat < 10) :
    ∃ B : Nat, B ≤ 9 ∧ u.truncInt = (B : Int) ∧
      HasVal (F64.sub u (F64.ofInt u.truncInt)) (u.toRat - B) ∧ 0 ≤ u.toRat - B ∧ u.toRat - B < 1 := by
  have hv : ∃ (N : Nat) (e : Int), N < 2 ^ 53 ∧ -1074 ≤ e ∧ u.toRat = (N : Rat) * pw e := by
    cases hs : u.sign
    · refine ⟨u.mant, u.lsbExp, mant_lt u, lsbExp_ge u, ?_⟩
      rw [toRat_of_finite uf, hs]; rfl
    · refine ⟨0, 0, by decide, by decide, ?_⟩
      have := Dk.toRat_nonpos_of_sign uf hs
      have : u.toRat = 0 := by grind
      rw [this]; simp
  obtain ⟨N, e, hN, he, hu⟩ := hv
  obtain ⟨B, hB, b1, b2, hsub⟩ := trunc_frac (y := u) ⟨uf, hu⟩ hN he (by
    rw [← hu]; have : (10 : Rat) < ((2 ^ 53 : Nat) : Rat) := by decide
    grind)
  rw [← hu] at b1 b2 hsub
  have hB9 : B ≤ 9 := by
    have : (B : Rat) < 10 := by grind
    have : (B : Rat) < ((10 : Nat) : Rat) := this
    have := Rat.natCast_lt_natCast.1 this
    omega
  refine ⟨B, hB9, hB, by rw [hB]; exact hsub, by grind, by grind⟩

/-- `u *= 10.` for `u` in `[0, 1)` is off by at most `10 * 2^-53`. -/
theorem mul10_err {w : F64} (wf : w.isFinite = true) (w0 : 0 ≤ w.toRat) (w1 : w.toRat < 1) :
    Rat.abs ((F64.mul w (F64.ofInt 10)).toRat - 10 * w.toRat) ≤ 10 * eu := by
  obtain ⟨tf, tv⟩ := DQ.ten_hasVal
  rw [mul_of_finite wf tf, tv]
  by_cases hq : w.toRat * 10 = 0
  · rw [if_pos hq, zero_toRat]
    rw [show 10 * w.toRat = w.toRat * 10 by grind, hq]
    simp only [Rat.sub_self]
    rw [abs_of_nonneg Rat.le_refl]; exact Rat.le_of_lt (Rat.mul_pos (by decide) eu_pos)
  rw [if_neg hq]
  have hq' : 0 < w.toRat * 10 := by grind
  have qf : (ofRat (w.toRat * 10)).isFinite = true :=
    (ofRat_isFinite _).2 (Dk.lim_of_le (B := 10) (by grind) (by grind) (by decide))
  obtain ⟨Z, hZ⟩ := grid_mul wf 10
  obtain ⟨a, b⟩ := rnd_rel hq' (Or.inr ⟨Z, by rw [← hZ]; rfl⟩) qf
  apply abs_le_iff.2
  have c := Rat.mul_le_mul_of_nonneg_right (show w.toRat * 10 ≤ 10 by grind) (Rat.le_of_lt eu_pos)
  constructor <;> grind

theorem rhe_of_lt {q : Rat} {M : Int} (h1 : -(1 / 2) < q - M) (h2 : q - M < 1 / 2) : IsRoundHalfEven q M := by
  unfold IsRoundHalfEven
  have : Rat.abs (q - M) < 1 / 2 := by rw [abs_eq_ite]; split <;> grind
  exact ⟨Rat.le_of_lt this, fun h => absurd h (Rat.ne_of_lt this)⟩

theorem rhe_of_lt' {q Mq : Rat} {M : Int} (hM : (M : Rat) = Mq)
    (h : -(1 / 2) < q - Mq ∧ q - Mq < 1 / 2) : IsRoundHalfEven q M := by
  rw [← hM] at h; exact rhe_of_lt h.1 h.2

open DF in
/-- The exit test of dtoa.c:2480-2488, at digit `i` (either `i = ilim`, or `u - L` came out
zero and `ilim = i`): the digits read the half-even rounding of `Y = x * 10 ** ndigits`. -/
theorem check_val (eps : F64) (ef : eps.isFinite = true) (e0 : 0 < eps.toRat) (e1 : eps.toRat ≤ 1)
    (n i : Nat) (Y G : Rat) (kk : Int) (hG : 0 ≤ G)
    (hkey : (10 : Rat) ^ ((n : Int) - 1) * G + eu ≤ eps.toRat) (hi1 : 1 ≤ i) (hin : i ≤ n)
    (w : F64) (wf : w.isFinite = true) (w0 : 0 ≤ w.toRat) (w1 : w.toRat < 1)
    (s' : List Nat) (hs' : AllDig s') (hl : s'.length = i)
    (hR : Rat.abs (Y * (10 : Rat) ^ ((i : Int) - n) - (revVal s' : Rat) - w.toRat) ≤
      (10 : Rat) ^ ((i : Int) - 1) * G)
    (hzi : i < n → w.toRat = 0) (r : List Nat × Int)
    (h : (if F64.gt w (F64.add dHalf eps) = true then some (bumpUp s' kk)
      else if F64.lt w (F64.sub dHalf eps) = true then some (stripTrailingZeros s', kk) else none) = some r) :
    AllDig r.1 ∧ ∃ M : Int, outVal r = (M : Rat) * (10 : Rat) ^ (kk + 1 - n) ∧ IsRoundHalfEven Y M := by
  have hne : s' ≠ [] := by intro h; rw [h] at hl; simp at hl; omega
  have hGi : (10 : Rat) ^ ((i : Int) - 1) * G ≤ (10 : Rat) ^ ((n : Int) - 1) * G :=
    Rat.mul_le_mul_of_nonneg_right (Dk.ten_le (by omega)) hG
  have heu := eu_pos
  obtain ⟨R1, R2⟩ := abs_le_iff.1 hR
  split at h
  · rename_i hup
    cases h
    obtain ⟨he, hw⟩ := cmp_up wf w0 w1 ef e0 e1 hup
    have hin' : i = n := by
      apply Nat.le_antisymm hin; apply Nat.not_lt.1; intro hc
      have := hzi hc; grind
    subst hin'
    refine ⟨(D2.bumpUp_ok s' kk hne hs').1, (revVal s' : Int) + 1, ?_, ?_⟩
    · rw [bumpUp_val s' kk hne hs', hl]; push_cast; rfl
    · have e : (10 : Rat) ^ ((i : Int) - i) = 1 := by rw [Int.sub_self]; rfl
      rw [e, Rat.mul_one] at R1 R2
      apply rhe_of_lt <;> push_cast <;> grind
  · split at h
    · rename_i _ hdn
      cases h
      obtain ⟨he, hw⟩ := cmp_down wf w0 ef e0 e1 hdn
      have eM : ((((revVal s' * 10 ^ (n - i) : Nat) : Int)) : Rat) =
          (revVal s' : Rat) * (10 : Rat) ^ ((n : Int) - i) := by
        rw [Rat.intCast_natCast, Rat.natCast_mul, ← Dk.z10_nat]; congr 2; omega
      refine ⟨(D2.strip_ok s' hs').1, ((revVal s' * 10 ^ (n - i) : Nat) : Int), ?_, ?_⟩
      · rw [strip_val, eM]
        simp only [outVal]
        rw [hl, Rat.mul_assoc, ← t10_add]
        congr 2; omega
      · apply rhe_of_lt' eM
        have hP := t10_pos ((n : Int) - i)
        have e1' : (10 : Rat) ^ ((n : Int) - i) * (10 : Rat) ^ ((i : Int) - n) = 1 := by
          rw [← t10_add, show (n : Int) - i + (i - n) = 0 by omega]; rfl
        have e2' : (10 : Rat) ^ ((n : Int) - i) * (10 : Rat) ^ ((i : Int) - 1) = (10 : Rat) ^ ((n : Int) - 1) := by
          rw [← t10_add]; congr 1; omega
        by_cases hin' : i = n
        · subst hin'
          have e : (10 : Rat) ^ ((i : Int) - i) = 1 := by rw [Int.sub_self]; rfl
          rw [e, Rat.mul_one] at R1 R2
          rw [e, Rat.mul_one]
          constructor <;> grind
        · have hw0 := hzi (by omega)
          have ez : ∀ a : Rat, a - 0 = a := fun a => by grind
          rw [hw0, ez] at R1 R2
          have a1 := Rat.mul_le_mul_of_nonneg_left R2 (Rat.le_of_lt hP)
          have a2 := Rat.mul_le_mul_of_nonneg_left R1 (Rat.le_of_lt hP)
          have eA : (10 : Rat) ^ ((n : Int) - i) * (Y * (10 : Rat) ^ ((i : Int) - n) - (revVal s' : Rat)) =
              Y - (revVal s' : Rat) * (10 : Rat) ^ ((n : Int) - i) := by
            have : (10 : Rat) ^ ((n : Int) - i) * (Y * (10 : Rat) ^ ((i : Int) - n)) =
                Y * ((10 : Rat) ^ ((n : Int) - i) * (10 : Rat) ^ ((i : Int) - n)) := by grind
            rw [e1', Rat.mul_one] at this; grind
          have eB : (10 : Rat) ^ ((n : Int) - i) * ((10 : Rat) ^ ((i : Int) - 1) * G) =
              (10 : Rat) ^ ((n : Int) - 1) * G := by rw [← Rat.mul_assoc, e2']
          have eC : (10 : Rat) ^ ((n : Int) - i) * (-((10 : Rat) ^ ((i : Int) - 1) * G)) =
              -((10 : Rat) ^ ((n : Int) - 1) * G) := by rw [Rat.mul_neg, eB]
          rw [eA, eB] at a1
          rw [eA, eC] at a2
          constructor <;> grind
    · cases h

open DF in
/-- The digit loop of dtoa.c:2474-2490 returns the half-even rounding of `Y`, given that the
first value it sees is within `G - 10/9 * 2^-53` of `Y / 10 ** (ilim - 1)` and that
`10 ** (ilim - 1) * G + 2^-53 <= eps`. After `i` digits `D`, the invariant is
`|Y * 10 ** (i - ilim) - 10 * D - u| <= 10 ** (i - 1) * G - 10/9 * 2^-53`. -/
theorem qd_val (eps : F64) (ef : eps.isFinite = true) (e0 : 0 < eps.toRat) (e1 : eps.toRat ≤ 1)
    (n : Nat) (Y G : Rat) (kk : Int) (hG : 0 ≤ G)
    (hkey : (10 : Rat) ^ ((n : Int) - 1) * G + eu ≤ eps.toRat) :
    ∀ (fuel i : Nat) (u : F64) (s : List Nat) (r : List Nat × Int),
    u.isFinite = true → 0 ≤ u.toRat → u.toRat < 10 → AllDig s → s.length + 1 = i → 1 ≤ i → i ≤ n →
    Rat.abs (Y * (10 : Rat) ^ ((i : Int) - n) - 10 * (revVal s : Rat) - u.toRat) ≤
      (10 : Rat) ^ ((i : Int) - 1) * G - 10 * eu / 9 →
    quickDigits eps fuel (n : Int) i u s kk = some r →
    AllDig r.1 ∧ ∃ M : Int, outVal r = (M : Rat) * (10 : Rat) ^ (kk + 1 - n) ∧ IsRoundHalfEven Y M := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ h; simp [quickDigits] at h
  | succ fuel ih =>
    intro i u s r uf u0 u1 hs hl hi1 hin hR h
    obtain ⟨B, hB9, hT, ⟨wf, wv⟩, w0, w1⟩ := step_val uf u0 u1
    unfold quickDigits at h
    simp only at h
    rw [hT] at h wf wv
    simp only [Int.toNat_natCast] at h
    generalize F64.sub u (F64.ofInt (B : Int)) = w at wf wv h
    have hd : isDigit (48 + B) = true := by simp [isDigit]; omega
    have hs' : AllDig ((48 + B) :: s) := allDig_cons hd hs
    have hrev : (revVal ((48 + B) :: s) : Rat) = 10 * (revVal s : Rat) + (B : Rat) := by
      simp only [revVal, show 48 + B - 48 = B by omega]; push_cast; rfl
    have heu := eu_pos
    obtain ⟨R1, R2⟩ := abs_le_iff.1 hR
    have hR' : Rat.abs (Y * (10 : Rat) ^ ((i : Int) - n) - (revVal ((48 + B) :: s) : Rat) - w.toRat) ≤
        (10 : Rat) ^ ((i : Int) - 1) * G := by
      rw [hrev, wv]; apply abs_le_iff.2; constructor <;> grind
    have hl' : ((48 + B) :: s).length = i := by simp; omega
    by_cases hz : w.isZero = true
    · simp only [hz, ↓reduceIte, beq_self_eq_true] at h
      exact check_val eps ef e0 e1 n i Y G kk hG hkey hi1 hin w wf (by rw [wv]; exact w0) (by rw [wv]; exact w1)
        _ hs' hl' hR' (fun _ => toRat_of_isZero hz) r h
    · simp only [hz, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hin' : (i : Int) = n
      · rw [if_pos (by simp [hin'])] at h
        exact check_val eps ef e0 e1 n i Y G kk hG hkey hi1 hin w wf (by rw [wv]; exact w0) (by rw [wv]; exact w1)
          _ hs' hl' hR' (fun hc => absurd hin' (by omega)) r h
      · rw [if_neg (by simp [hin'])] at h
        have w0' : 0 ≤ w.toRat := by rw [wv]; exact w0
        have w1' : w.toRat < 1 := by rw [wv]; exact w1
        obtain ⟨m1, m2, m3⟩ := DQ.mul10 wf w0' w1'
        obtain ⟨q1, q2⟩ := abs_le_iff.1 (mul10_err wf w0' w1')
        refine ih (i + 1) _ _ r m1 m2 m3 hs' (by simp; omega) (by omega) (by omega) ?_ h
        have e1' : (10 : Rat) ^ (((i + 1 : Nat) : Int) - n) = 10 * (10 : Rat) ^ ((i : Int) - n) := by
          rw [t10_succ]; congr 2; omega
        have e2' : (10 : Rat) ^ (((i + 1 : Nat) : Int) - 1) = 10 * (10 : Rat) ^ ((i : Int) - 1) := by
          rw [t10_succ]; congr 2; omega
        rw [e1', e2', hrev]
        apply abs_le_iff.2
        rw [wv] at q1 q2
        constructor <;> grind

theorem pw52 : pw (-52) = 2 * eu := by rw [eu_pw, show (-52 : Int) = -53 + 1 by omega, pw_succ]

open DF in
/-- dtoa.c:2442-2490 after the scaling and the `k_check` step: `eps`, the `ilim == 0` case
(`one_digit` / `no_digits`), and the digit loop. -/
theorem tail_val (x : F64) (nd : Int) (u2 : F64) (ieps : Nat) (ilim k : Int) (r : List Nat × Int)
    (u2f : u2.isFinite = true) (u20 : 0 < u2.toRat) (u210 : u2.toRat < 10) (hx0 : 0 ≤ x.toRat)
    (hiv : Iv u2.toRat (x.toRat * (10 : Rat) ^ (-k)) (2 * ieps - 3)) (hie2 : 2 ≤ ieps) (hie9 : ieps ≤ 9)
    (hil : ilim = nd + k + 1) (hil0 : 0 ≤ ilim) (hil14 : ilim ≤ 14)
    (hz : ilim = 0 → x.toRat * (10 : Rat) ^ (-k) < 10)
    (h : (let eps0 := F64.add (F64.mul (F64.ofInt ieps) u2) (F64.ofInt 7)
      let eps1 := setWord0 eps0 (word0 eps0 + 2 ^ 32 - (P - 1) * Exp_msk1)
      if ilim == 0 then
        let u3 := F64.sub u2 (F64.ofInt 5)
        if F64.gt u3 eps1 then some ([49], k + 1)
        else if F64.lt u3 eps1.neg then some ([], -1 - nd)
        else none
      else
        let eps2 := F64.mul eps1 (tens (ilim - 1).toNat)
        quickDigits eps2 (ilim.toNat + 1) ilim 1 u2 [] k) = some r) :
    AllDig r.1 ∧ ∃ M : Int, outVal r = (M : Rat) * (10 : Rat) ^ (-nd) ∧
      IsRoundHalfEven (x.toRat * (10 : Rat) ^ nd) M := by
  simp only at h
  obtain ⟨ef, el, eh⟩ := eps1_facts u2f u20 u210 (ie := ieps) (by omega) hie9
  generalize setWord0 (F64.add (F64.mul (F64.ofInt ieps) u2) (F64.ofInt 7))
    (word0 (F64.add (F64.mul (F64.ofInt ieps) u2) (F64.ofInt 7)) + 2 ^ 32 - (P - 1) * Exp_msk1) = e1 at ef el eh h
  have heu := eu_pos
  have hu0 := Rat.le_of_lt u20
  have hie0 : (0 : Rat) ≤ (ieps : Rat) := Rat.natCast_nonneg
  have om : (0 : Rat) < 1 - eu := by unfold eu; decide +kernel
  have om3 : (1 - eu) ^ 3 ≤ (1 - eu) ^ 2 := by unfold eu; decide +kernel
  have om2 : (0 : Rat) ≤ (1 - eu) ^ 2 := by unfold eu; decide +kernel
  have hiu : (0 : Rat) ≤ (ieps : Rat) * u2.toRat := Rat.mul_nonneg hie0 hu0
  have hX0 : (0 : Rat) ≤ (ieps : Rat) * u2.toRat + 7 := by grind
  -- the scaling error
  generalize hT : x.toRat * (10 : Rat) ^ (-k) = T at hiv hz
  have hT0 : 0 ≤ T := by rw [← hT]; exact Rat.mul_nonneg hx0 (Rat.le_of_lt (t10_pos _))
  obtain ⟨a1, a2⟩ := abs_le_iff.1 (iv_abs hiv hu0)
  have hb := bud_at hie2 hie9
  have hE1 : u2.toRat * (r1 ^ (2 * ieps - 3) - 1) ≤ ((ieps : Rat) * u2.toRat + 7) * (1 - eu) ^ 3 * (2 * eu) := by
    have c := Rat.mul_le_mul_of_nonneg_left hb hu0
    have d : (0 : Rat) ≤ 7 * (1 - eu) ^ 3 * (2 * eu) := by unfold eu; decide +kernel
    have e : ((ieps : Rat) * u2.toRat + 7) * (1 - eu) ^ 3 * (2 * eu) =
      u2.toRat * (2 * (ieps : Rat) * eu * (1 - eu) ^ 3) + 7 * (1 - eu) ^ 3 * (2 * eu) := by grind
    grind
  have hE1' : ((ieps : Rat) * u2.toRat + 7) * (1 - eu) ^ 3 * (2 * eu) ≤ e1.toRat := by
    rw [pw52] at el
    have := Rat.mul_le_mul_of_nonneg_left om3 hX0
    have := Rat.mul_le_mul_of_nonneg_right this (show (0 : Rat) ≤ 2 * eu by grind)
    grind
  have e1p : 0 < e1.toRat := by
    have : (0 : Rat) < 7 * (1 - eu) ^ 3 * (2 * eu) := by unfold eu; decide +kernel
    have := Rat.mul_le_mul_of_nonneg_right
      (Rat.mul_le_mul_of_nonneg_right (show (7 : Rat) ≤ (ieps : Rat) * u2.toRat + 7 by grind)
        (show (0 : Rat) ≤ (1 - eu) ^ 3 by unfold eu; decide +kernel)) (show (0 : Rat) ≤ 2 * eu by grind)
    grind
  by_cases h0 : ilim = 0
  · rw [if_pos (by simp [h0])] at h
    have hT10 := hz h0
    have hnd : nd = -k - 1 := by omega
    have eY : x.toRat * (10 : Rat) ^ nd = T / 10 := by
      rw [← hT, hnd, show -k - 1 = -k + -1 by omega, t10_add]
      have : (10 : Rat) ^ (-1 : Int) = 1 / 10 := by decide +kernel
      rw [this]; grind
    rw [eY]
    split at h
    · rename_i hup
      cases h
      have := cmp5_up u2f hu0 u210 ef e1p hup
      refine ⟨fun c hc => by simp at hc; subst hc; decide, 1, ?_, ?_⟩
      · simp only [outVal, revVal, List.length_cons, List.length_nil]
        rw [hnd]; push_cast
        congr 2; omega
      · apply rhe_of_lt <;> push_cast <;> grind
    · split at h
      · rename_i _ hdn
        cases h
        have := cmp5_down u2f hu0 u210 ef e1p hdn
        refine ⟨fun c hc => by simp at hc, 0, ?_, ?_⟩
        · simp [outVal, revVal]
        · apply rhe_of_lt <;> push_cast <;> grind
      · cases h
  · rw [if_neg (by simp [h0])] at h
    obtain ⟨n, hn⟩ : ∃ n : Nat, ilim = n := ⟨ilim.toNat, by omega⟩
    have hn1 : 1 ≤ n := by omega
    subst hn
    simp only [Int.toNat_natCast, show ((n : Int) - 1).toNat = n - 1 by omega] at h
    obtain ⟨tf, tv⟩ := tens_exact (n - 1) (by omega)
    have tvz : (tens (n - 1)).toRat = (10 : Rat) ^ ((n : Int) - 1) := by
      rw [tv, ← Dk.z10_nat]; congr 1; omega
    have hp := t10_pos ((n : Int) - 1)
    have h1p : (1 : Rat) ≤ (10 : Rat) ^ ((n : Int) - 1) := by
      have := Dk.ten_le (a := 0) (b := (n : Int) - 1) (by omega); simpa using this
    have hq : 0 < e1.toRat * (tens (n - 1)).toRat := by rw [tvz]; exact Rat.mul_pos e1p hp
    have hp13 : (10 : Rat) ^ ((n : Int) - 1) ≤ (10 : Rat) ^ (13 : Int) := Dk.ten_le (by omega)
    have hqs : e1.toRat * (tens (n - 1)).toRat ≤ 200 * pw (-52) * (10 : Rat) ^ (13 : Int) := by
      rw [tvz]
      have := Rat.mul_le_mul_of_nonneg_right eh (Rat.le_of_lt hp)
      have := Rat.mul_le_mul_of_nonneg_left hp13 (show (0 : Rat) ≤ 200 * pw (-52) by decide +kernel)
      grind
    have hbig : (200 : Rat) * pw (-52) * (10 : Rat) ^ (13 : Int) * (1 + eu) ≤ 1 := by unfold eu; decide +kernel
    have qf : (ofRat (e1.toRat * (tens (n - 1)).toRat)).isFinite = true :=
      (ofRat_isFinite _).2 (by
        rw [abs_of_nonneg (Rat.le_of_lt hq)]
        have : (1 : Rat) < overflowLimit := by decide +kernel
        have := Rat.mul_le_mul_of_nonneg_left (show (1 : Rat) ≤ 1 + eu by grind)
          (show (0 : Rat) ≤ 200 * pw (-52) * (10 : Rat) ^ (13 : Int) by decide +kernel)
        grind)
    have hnorm : pw (-1022) ≤ e1.toRat * (tens (n - 1)).toRat := by
      rw [tvz]
      have l7 : pw (-1022) ≤ 7 * (1 - eu) ^ 3 * (2 * eu) := by unfold eu; decide +kernel
      have := Rat.mul_le_mul_of_nonneg_left h1p (Rat.le_of_lt e1p)
      have := Rat.mul_le_mul_of_nonneg_right
        (Rat.mul_le_mul_of_nonneg_right (show (7 : Rat) ≤ (ieps : Rat) * u2.toRat + 7 by grind)
          (show (0 : Rat) ≤ (1 - eu) ^ 3 by unfold eu; decide +kernel)) (show (0 : Rat) ≤ 2 * eu by grind)
      grind
    obtain ⟨q1, q2⟩ := rnd_rel hq (Or.inl hnorm) qf
    rw [mul_of_finite ef tf, if_neg (Rat.ne_of_gt hq)] at h
    generalize ofRat (e1.toRat * (tens (n - 1)).toRat) = e2 at qf q1 q2 h
    rw [tvz] at q1 q2 hqs
    have e2p : 0 < e2.toRat := Rat.not_le.1 fun hc => absurd (Rat.le_trans q1 hc)
      (Rat.not_le.2 (Rat.mul_pos (Rat.mul_pos e1p hp) om))
    have e21 : e2.toRat ≤ 1 := by
      have := Rat.mul_le_mul_of_nonneg_right hqs (show (0 : Rat) ≤ 1 + eu by grind)
      grind
    have hkey : (10 : Rat) ^ ((n : Int) - 1) * (u2.toRat * (r1 ^ (2 * ieps - 3) - 1) + 10 * eu / 9) + eu ≤
        e2.toRat := by
      apply key_bound (u := u2.toRat) (ie := ieps) (by omega) hie2 hie9 hu0 Rat.le_refl
      have el' : ((ieps : Rat) * u2.toRat + 7) * (1 - eu) ^ 2 * (2 * eu) ≤ e1.toRat := by
        rw [pw52] at el; exact el
      have m1 := Rat.mul_le_mul_of_nonneg_right el' (Rat.le_of_lt hp)
      have m2 := Rat.mul_le_mul_of_nonneg_right m1 (Rat.le_of_lt om)
      have e : ((ieps : Rat) * u2.toRat + 7) * (1 - eu) ^ 3 * (2 * eu) * (10 : Rat) ^ ((n : Int) - 1) =
          ((ieps : Rat) * u2.toRat + 7) * (1 - eu) ^ 2 * (2 * eu) * (10 : Rat) ^ ((n : Int) - 1) * (1 - eu) := by
        rw [Rat.pow_succ (1 - eu) 2]; grind
      rw [e]; exact Rat.le_trans m2 q1
    have hG : 0 ≤ u2.toRat * (r1 ^ (2 * ieps - 3) - 1) + 10 * eu / 9 := by
      have := Rat.mul_nonneg hu0 (show 0 ≤ r1 ^ (2 * ieps - 3) - 1 by have := one_le_rp (2 * ieps - 3); grind)
      grind
    obtain ⟨d1, M, d2, d3⟩ := qd_val e2 qf e2p e21 n (x.toRat * (10 : Rat) ^ nd) _ k hG hkey (n + 1) 1 u2 [] r
      u2f hu0 u210 (fun c hc => by simp at hc) rfl (by omega) (by omega) (by
        have eY : x.toRat * (10 : Rat) ^ nd * (10 : Rat) ^ (((1 : Nat) : Int) - n) = T := by
          rw [← hT, Rat.mul_assoc, ← t10_add]; congr 2; omega
        rw [eY]
        apply abs_le_iff.2
        have e0 : (10 : Rat) * ((revVal [] : Nat) : Rat) = 0 := by simp [revVal]
        rw [e0]
        rw [show ((1 : Nat) : Int) - 1 = 0 by omega]
        constructor <;> grind) h
    refine ⟨d1, M, ?_, d3⟩
    rw [d2]; congr 2; omega

/-! ## The quick path, and `DtoaFixedCorrect` -/

open DF in
/-- The quick path of mode 3 (dtoa.c:2401-2497), when it returns digits, returns the
half-even rounding of `x * 10 ** ndigits`. -/
theorem dtoaQuickRounds_proven : DtoaQuickRounds := by
  intro x nd hx hs hz hn0 hn1 k kc hK hil0 hil14 r h
  have hlowp := D2.pw_le_toRat hx hs hz
  have x0 : 0 < x.toRat := Rat.not_le.1 fun hc => absurd (Rat.le_trans hlowp hc) (Rat.not_le.2 (pw_pos _))
  have hx0 := Rat.le_of_lt x0
  have hm := DQ.k_margin hx hs hz
  have hkns := D2.k_ns hx hs hz
  have hlow := k_low hx hs hz
  have hq10 := DQ.qs_lt10 hx hs hz
  rw [hK] at hm hkns hlow hq10
  simp only at hm hkns hlow hq10
  obtain ⟨-, h308⟩ := hm
  have hk0 : -324 ≤ k := by
    apply Int.not_lt.1; intro hc
    have a1 := Dk.ten_le (show k + 1 ≤ -324 by omega)
    have a2 : (10 : Rat) ^ (-324 : Int) < pw (-1074) := by decide +kernel
    grind
  have hT : x.toRat * (10 : Rat) ^ (-k) < 10 := by
    have := Rat.mul_lt_mul_of_pos_right hkns (t10_pos (-k))
    rw [← t10_add, show k + 1 + -k = 1 by omega, t10_one] at this
    exact this
  obtain ⟨qf, qp, qiv, qie2, qie8⟩ := qs_iv hx x0 hk0 h308 (Rat.le_of_lt hT) hlow
  unfold dtoaQuick at h
  generalize quickScale x k = Q at qf qp qiv qie2 qie8 hq10 h
  obtain ⟨u1, ie1⟩ := Q
  simp only at qf qp qiv qie2 qie8 hq10 h
  obtain ⟨-, -, hu10⟩ := hq10
  by_cases hc : (kc && F64.lt u1 d1 && decide (0 < nd + k + 1)) = true
  · rw [if_pos hc] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨-, hlt⟩, -⟩ := hc
    rw [lt_of_finite qf d1_hasVal.1, d1_hasVal.2] at hlt
    simp only [decide_eq_true_eq] at hlt
    by_cases hil1 : nd + k ≤ 0
    · rw [if_pos hil1] at h; simp at h
    rw [if_neg hil1] at h
    simp only at h
    obtain ⟨tf, tv⟩ := DQ.ten_hasVal
    have tp : 0 < (F64.ofInt 10).toRat := by rw [tv]; decide
    have hlim : u1.toRat * (F64.ofInt 10).toRat < overflowLimit := by
      rw [tv]; have : (10 : Rat) < overflowLimit := by decide +kernel
      grind
    obtain ⟨m1, m2, m3⟩ := mul_iv qf tf qp tp
      (by obtain ⟨Z, hZ⟩ := grid_mul qf 10; exact Or.inr ⟨Z, by rw [tv, ← hZ]; rfl⟩)
      hlim qiv (iv_eq tv) (Rat.mul_nonneg hx0 (Rat.le_of_lt (t10_pos _))) (by decide)
    obtain ⟨-, -, u2lt⟩ := DQ.mul10 qf (Rat.le_of_lt qp) hlt
    have eT : x.toRat * (10 : Rat) ^ (-k) * 10 = x.toRat * (10 : Rat) ^ (-(k - 1)) := by
      rw [show -(k - 1) = -k + 1 by omega, t10_add, t10_one, Rat.mul_assoc]
    rw [eT] at m3
    exact tail_val x nd _ (ie1 + 1) (nd + k) (k - 1) r m1 m2 u2lt hx0
      (iv_mono m3 (by omega) (Rat.le_of_lt m2) (Rat.mul_nonneg hx0 (Rat.le_of_lt (t10_pos _))))
      (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => absurd h (by omega)) h
  · rw [if_neg hc] at h
    simp only at h
    exact tail_val x nd u1 ie1 (nd + k + 1) k r qf qp hu10 hx0 qiv qie2 (by omega) rfl hil0 hil14
      (fun _ => hT) h

/-- `_Py_dg_dtoa` in mode 3 rounds half to even, on every path. -/
theorem dtoaFixedCorrect_proven : DtoaFixedCorrect := DF.dtoaFixedCorrect_of_quick dtoaQuickRounds_proven

end DQR

end PyLean.Binary64
