import PyLean.Binary64.RatioGap

/-!
Foundation for `RatioBoundNear` (`OpenPropsProofs`): the significand of the double that `b2d` builds.
-/

namespace PyLean.Binary64

open PyLean.Binary64

theorem exp1_or_X (r : Nat) (hr : r < 2 ^ 20) :
    Exp_1 ||| (2 ^ 20 + r) = 0x3ff00000 + r := by
  have h1 : 2 ^ 20 + r = 2 ^ 20 ||| r := by
    have := Nat.two_pow_add_eq_or_of_lt hr 1
    simpa using this
  have h2 : Exp_1 ||| 2 ^ 20 = Exp_1 := by decide
  have h3 : 0x3ff00000 + r = 0x3ff00000 ||| r := by
    have := Nat.two_pow_add_eq_or_of_lt hr 1023
    simpa using this
  rw [h1, ← Nat.or_assoc, h2]
  exact h3.symm

/-- The significand of `mkWords (Exp_1 ||| X) w1` is the 53 bits `X * 2^32 + w1`
(`X` has its top bit, bit 20, set, so it merges with the implicit one of `Exp_1`). -/
theorem mant_mk (X w1 : Nat) (hX1 : 2 ^ 20 ≤ X) (hX : X < 2 ^ 21) (hw1 : w1 < 2 ^ 32) :
    (mkWords (Exp_1 ||| X) w1).mant = X * 2 ^ 32 + w1 := by
  have hb := bexp_mk X w1 hX hw1
  obtain ⟨r, rfl⟩ : ∃ r, X = 2 ^ 20 + r := ⟨X - 2 ^ 20, by omega⟩
  have hr : r < 2 ^ 20 := by simp only [Nat.reducePow] at hX ⊢; omega
  have e := exp1_or_X r hr
  unfold F64.mant
  rw [if_neg (by rw [hb]; decide)]
  unfold mkWords at hb ⊢
  rw [e] at hb ⊢
  unfold F64.frac F64.ofBits
  simp only [Nat.reducePow] at hr hw1 ⊢
  omega

/-- Case `k < Ebits` of `b2d`: the 53 bits are `(y * 2^32 + z) / 2^d` for `d = 11 - k`. -/
theorem shl_or_div (y z d : Nat) (hd : d ≤ 32) (hz : z < 2 ^ 32) :
    (y / 2 ^ d) * 2 ^ 32 + (shl32 y (32 - d) ||| z / 2 ^ d) = (y * 2 ^ 32 + z) / 2 ^ d := by
  have hdiv := Nat.div_add_mod y (2 ^ d)
  have hr : y % 2 ^ d < 2 ^ d := Nat.mod_lt _ (Nat.two_pow_pos d)
  have hpow : 2 ^ 32 = 2 ^ (32 - d) * 2 ^ d := by rw [← Nat.pow_add]; congr 1; omega
  have hzd : z / 2 ^ d < 2 ^ (32 - d) := div_pow_lt z d 32 (32 - d) hz (by omega)
  generalize y / 2 ^ d = q at hdiv ⊢
  generalize y % 2 ^ d = r at hdiv hr ⊢
  have hrI : r * 2 ^ (32 - d) < 2 ^ 32 := by
    rw [hpow, Nat.mul_comm (2 ^ (32 - d))]
    exact Nat.mul_lt_mul_of_pos_right hr (Nat.two_pow_pos _)
  have hyI : y * 2 ^ (32 - d) = r * 2 ^ (32 - d) + q * 2 ^ 32 := by
    rw [← hdiv, Nat.add_mul, hpow]; ac_rfl
  have hsh : shl32 y (32 - d) = r * 2 ^ (32 - d) := by
    unfold shl32
    rw [hyI, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrI]
  rw [hsh, show r * 2 ^ (32 - d) = 2 ^ (32 - d) * r by rw [Nat.mul_comm],
    ← Nat.two_pow_add_eq_or_of_lt hzd r]
  have : y * 2 ^ 32 + z = (y * 2 ^ (32 - d)) * 2 ^ d + z := by rw [Nat.mul_assoc, ← hpow]
  have hdv : (y * 2 ^ (32 - d) * 2 ^ d + z) / 2 ^ d = z / 2 ^ d + y * 2 ^ (32 - d) := by
    rw [Nat.add_comm (y * 2 ^ (32 - d) * 2 ^ d) z]
    exact Nat.add_mul_div_right _ _ (Nat.two_pow_pos d)
  rw [this, hdv, hyI, Nat.mul_comm (2 ^ (32 - d)) r]
  ac_rfl

/-- Case `k' = k - Ebits ≠ 0` of `b2d`, with `d = 32 - k'`. -/
theorem shl_or_div3 (y z y' d k' : Nat) (hdk : d + k' = 32) (hy : y * 2 ^ k' < 2 ^ 32)
    (hz : z < 2 ^ 32) (hy' : y' < 2 ^ 32) :
    (shl32 y k' ||| z / 2 ^ d) * 2 ^ 32 + (shl32 z k' ||| y' / 2 ^ d) =
      (y * 2 ^ 64 + z * 2 ^ 32 + y') / 2 ^ d := by
  have hzd : z / 2 ^ d < 2 ^ k' := div_pow_lt z d 32 k' hz (by omega)
  have h1 : shl32 y k' = y * 2 ^ k' := by unfold shl32; exact Nat.mod_eq_of_lt hy
  have h2 : shl32 y k' ||| z / 2 ^ d = y * 2 ^ k' + z / 2 ^ d := by
    rw [h1, Nat.mul_comm y, ← Nat.two_pow_add_eq_or_of_lt hzd y]
  have h3 := shl_or_div z y' d (by omega) hy'
  rw [show 32 - d = k' by omega] at h3
  have h4 : y * 2 ^ 64 + z * 2 ^ 32 + y' = y * 2 ^ (k' + 32) * 2 ^ d + (z * 2 ^ 32 + y') := by
    have e : 2 ^ 64 = 2 ^ (k' + 32) * 2 ^ d := by
      rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
    rw [e]
    generalize 2 ^ (k' + 32) = A
    generalize 2 ^ d = D
    generalize 2 ^ 32 = C
    ac_rfl
  have h5 : (y * 2 ^ (k' + 32) * 2 ^ d + (z * 2 ^ 32 + y')) / 2 ^ d =
      (z * 2 ^ 32 + y') / 2 ^ d + y * 2 ^ (k' + 32) := by
    rw [Nat.add_comm (y * 2 ^ (k' + 32) * 2 ^ d)]
    exact Nat.add_mul_div_right _ _ (Nat.two_pow_pos d)
  rw [h4, h5, ← h3, h2, Nat.pow_add, Nat.add_mul]
  ac_rfl

/-- Case `k' = 0`: `mkWords (Exp_1 ||| y) z`. -/
theorem div_top3 (y z y' : Nat) (hy' : y' < 2 ^ 32) :
    y * 2 ^ 32 + z = (y * 2 ^ 64 + z * 2 ^ 32 + y') / 2 ^ 32 := by
  have e : y * 2 ^ 64 + z * 2 ^ 32 + y' = y' + (y * 2 ^ 32 + z) * 2 ^ 32 := by omega
  rw [e, Nat.add_mul_div_right _ _ (Nat.two_pow_pos 32), Nat.div_eq_of_lt hy', Nat.zero_add]

/-- The significand `b2d` builds is the top 53 bits of the three limbs it reads: with `T` those limbs
as one number and `e = 32 - hi0bits y` the bit length of the top one, `mant = T / 2^(e + 11)`.
Hypotheses: the three limbs are below `2^32` (type invariant of `ULong`, see `B2dGap`), and the top
limb is nonzero (the `Bigint` invariant, so that `y` has its leading bit). -/
theorem b2d_mant (a : Bigint) (hy : a.top < 2 ^ 32) (hn1 : a.x.reverse.getD 1 0 < 2 ^ 32)
    (hn2 : a.x.reverse.getD 2 0 < 2 ^ 32) (hy0 : 0 < a.top) :
    (b2d a).1.mant = (a.top * 2 ^ 64 + a.x.reverse.getD 1 0 * 2 ^ 32 + a.x.reverse.getD 2 0) /
      2 ^ (43 - hi0bits a.top) := by
  have htop : a.x.reverse.headD 0 = a.top := by
    unfold Bigint.top
    simp [List.getLastD_eq_getLast?, ← List.head?_reverse]
  unfold b2d
  dsimp only
  rw [htop]
  generalize a.x.reverse.getD 1 0 = z at hn1 ⊢
  generalize a.x.reverse.getD 2 0 = y' at hn2 ⊢
  obtain ⟨hk32, hyk, hyl⟩ := hi0bits_spec _ hy
  have hyl := hyl hy0
  generalize hi0bits a.top = k at hk32 hyk hyl ⊢
  generalize a.top = y at hy hy0 hyk hyl ⊢
  have hE : Ebits = 11 := rfl
  have hk31 : k ≤ 31 := by
    apply Classical.byContradiction; intro h
    have : 2 ^ (32 - k) ≤ 2 ^ 0 := Nat.pow_le_pow_right (by decide) (by omega)
    simp at this; omega
  by_cases h1 : k < Ebits
  · simp only [h1, ↓reduceIte]
    rw [hE] at h1
    have hd := shl_or_div y z (11 - k) (by omega) hn1
    rw [show 32 - (11 - k) = (32 - Ebits) + k by rw [hE]; omega] at hd
    have hlt : y / 2 ^ (Ebits - k) < 2 ^ 21 := div_pow_lt y _ (32 - k) 21 hyk (by simp [Ebits] at h1 ⊢; omega)
    have hge : 2 ^ 20 ≤ y / 2 ^ (Ebits - k) := by
      rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _), ← Nat.pow_add]
      exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by rw [hE]; omega)) hyl
    rw [mant_mk _ _ hge hlt (Nat.or_lt_two_pow (shl32_lt _ _)
      (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hn1))]
    rw [hE] at hd ⊢
    rw [hd, show 2 ^ (43 - k) = 2 ^ 32 * 2 ^ (11 - k) by rw [← Nat.pow_add]; congr 1; omega,
      ← Nat.div_div_eq_div_mul, ← div_top3 y z y' hn2]
  · simp only [h1, ↓reduceIte]
    rw [hE] at h1
    by_cases h2 : (k - Ebits != 0) = true
    · simp only [h2, ↓reduceIte]
      have hk' : k - Ebits ≠ 0 := by simpa using h2
      have hs : y * 2 ^ (k - Ebits) < 2 ^ 21 := mul_pow_lt y _ (32 - k) 21 hyk (by rw [hE]; omega)
      have hs' : shl32 y (k - Ebits) = y * 2 ^ (k - Ebits) := by
        unfold shl32; exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hs (Nat.pow_le_pow_right (by decide) (by decide)))
      have hd : z / 2 ^ (32 - (k - Ebits)) < 2 ^ 21 :=
        div_pow_lt z _ 32 21 hn1 (by rw [hE]; omega)
      have e : Exp_1 ||| shl32 y (k - Ebits) ||| z / 2 ^ (32 - (k - Ebits)) =
          Exp_1 ||| (shl32 y (k - Ebits) ||| z / 2 ^ (32 - (k - Ebits))) := Nat.or_assoc _ _ _
      rw [e]
      have hge : 2 ^ 20 ≤ shl32 y (k - Ebits) ||| z / 2 ^ (32 - (k - Ebits)) := by
        refine Nat.le_trans ?_ Nat.left_le_or
        rw [hs']
        refine Nat.le_trans ?_ (Nat.mul_le_mul_right _ hyl)
        rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by rw [hE] at *; omega)
      rw [mant_mk _ _ hge (Nat.or_lt_two_pow (Nat.lt_of_le_of_lt (by rw [hs']; exact Nat.le_refl _) hs) hd)
        (Nat.or_lt_two_pow (shl32_lt _ _) (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hn2))]
      rw [shl_or_div3 y z y' (32 - (k - Ebits)) (k - Ebits) (by rw [hE] at *; omega)
        (Nat.lt_of_lt_of_le hs (Nat.pow_le_pow_right (by decide) (by decide))) hn1 hn2]
      rw [show 43 - k = 32 - (k - Ebits) by rw [hE]; omega]
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      have hk' : k - Ebits = 0 := by simpa using h2
      have hk11 : k = 11 := by rw [hE] at *; omega
      subst hk11
      have hyk' : y < 2 ^ 21 := hyk
      have hyl' : 2 ^ 20 ≤ y := hyl
      rw [mant_mk _ _ hyl' hyk' hn1]
      rw [show 43 - 11 = 32 from rfl, ← div_top3 y z y' hn2]

/-- Shape of the double `b2d` builds: `mkWords (Exp_1 ||| X) w1` with `X < 2^21`, `w1 < 2^32`. -/
theorem b2d_form (a : Bigint) (hy : a.top < 2 ^ 32) (hn1 : a.x.reverse.getD 1 0 < 2 ^ 32)
    (hn2 : a.x.reverse.getD 2 0 < 2 ^ 32) (hy0 : 0 < a.top) :
    ∃ X w1, X < 2 ^ 21 ∧ w1 < 2 ^ 32 ∧ (b2d a).1 = mkWords (Exp_1 ||| X) w1 := by
  have htop : a.x.reverse.headD 0 = a.top := by
    unfold Bigint.top
    simp [List.getLastD_eq_getLast?, ← List.head?_reverse]
  unfold b2d
  dsimp only
  rw [htop]
  generalize a.x.reverse.getD 1 0 = z at hn1 ⊢
  generalize a.x.reverse.getD 2 0 = y' at hn2 ⊢
  obtain ⟨hk32, hyk, hyl⟩ := hi0bits_spec _ hy
  have hyl := hyl hy0
  generalize hi0bits a.top = k at hk32 hyk hyl ⊢
  generalize a.top = y at hy hy0 hyk hyl ⊢
  have hE : Ebits = 11 := rfl
  have hk31 : k ≤ 31 := by
    apply Classical.byContradiction; intro h
    have : 2 ^ (32 - k) ≤ 2 ^ 0 := Nat.pow_le_pow_right (by decide) (by omega)
    simp at this; omega
  by_cases h1 : k < Ebits
  · simp only [h1, ↓reduceIte]
    rw [hE] at h1
    have hlt : y / 2 ^ (Ebits - k) < 2 ^ 21 :=
      div_pow_lt y _ (32 - k) 21 hyk (by simp [Ebits] at h1 ⊢; omega)
    exact ⟨_, _, hlt, Nat.or_lt_two_pow (shl32_lt _ _)
      (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hn1), rfl⟩
  · simp only [h1, ↓reduceIte]
    rw [hE] at h1
    by_cases h2 : (k - Ebits != 0) = true
    · simp only [h2, ↓reduceIte]
      have hs : y * 2 ^ (k - Ebits) < 2 ^ 21 := mul_pow_lt y _ (32 - k) 21 hyk (by rw [hE]; omega)
      have hs' : shl32 y (k - Ebits) = y * 2 ^ (k - Ebits) := by
        unfold shl32
        exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hs (Nat.pow_le_pow_right (by decide) (by decide)))
      have hd : z / 2 ^ (32 - (k - Ebits)) < 2 ^ 21 :=
        div_pow_lt z _ 32 21 hn1 (by rw [hE]; omega)
      refine ⟨shl32 y (k - Ebits) ||| z / 2 ^ (32 - (k - Ebits)),
        shl32 z (k - Ebits) ||| y' / 2 ^ (32 - (k - Ebits)),
        Nat.or_lt_two_pow (by rw [hs']; exact hs) hd,
        Nat.or_lt_two_pow (shl32_lt _ _) (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hn2), ?_⟩
      rw [Nat.or_assoc]
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      have hk11 : k = 11 := by
        have : k - Ebits = 0 := by simpa using h2
        rw [hE] at *; omega
      subst hk11
      exact ⟨y, z, hyk, hn1, rfl⟩

/-- A double with exponent field `1023` and no sign bit is `mant * 2^-52`. -/
theorem toRat_of_one (v : F64) (hb : v.bexp = 1023) (hs : v.bits < 2 ^ 63) :
    v.toRat = dyadic v.mant (-52) := by
  have hfin : v.isFinite = true := by simp [F64.isFinite, hb]
  have hsg : v.sign = false := by simp [F64.sign]; exact hs
  have hl : v.lsbExp = -52 := by simp [F64.lsbExp, hb]
  simp [F64.toRat, hfin, hsg, hl]

/-- The double `b2d` builds is `T / 2^(e + 11) * 2^-52` as a rational, with `T` the top three limbs
(same hypotheses as `b2d_mant`). -/
theorem b2d_toRat (a : Bigint) (hy : a.top < 2 ^ 32) (hn1 : a.x.reverse.getD 1 0 < 2 ^ 32)
    (hn2 : a.x.reverse.getD 2 0 < 2 ^ 32) (hy0 : 0 < a.top) :
    (b2d a).1.toRat = dyadic ((a.top * 2 ^ 64 + a.x.reverse.getD 1 0 * 2 ^ 32 +
      a.x.reverse.getD 2 0) / 2 ^ (43 - hi0bits a.top)) (-52) := by
  rw [← b2d_mant a hy hn1 hn2 hy0]
  obtain ⟨X, w1, hX, hw1, he⟩ := b2d_form a hy hn1 hn2 hy0
  have hb := bexp_mk X w1 hX hw1
  have hB : Exp_1 ||| X < 2 ^ 30 := Nat.or_lt_two_pow (by decide)
    (Nat.lt_of_lt_of_le hX (Nat.pow_le_pow_right (by decide) (by decide)))
  have hbits : (mkWords (Exp_1 ||| X) w1).bits < 2 ^ 63 := by
    unfold mkWords F64.ofBits
    simp only [Nat.reducePow] at hB hw1 ⊢
    omega
  rw [he]
  exact toRat_of_one _ hb hbits

/-- `ratio`'s exponent shift, `setWord0 x (word0 x + k * Exp_msk1)`, adds `k` to the exponent field and
leaves the sign and fraction alone, provided the exponent stays below `2047` and `x` has no sign bit.
Hypotheses: `x.bits < 2^63` (non-negative) and `x.bexp + k < 2047` (no carry into the sign/NaN range). -/
theorem shift_bits (x : F64) (k : Nat) (hx : x.bits < 2 ^ 63) (hk : x.bexp + k < 2047) :
    (setWord0 x (word0 x + k * Exp_msk1)).bits = x.bits + k * 2 ^ 52 := by
  unfold setWord0 mkWords F64.ofBits word0 word1 Exp_msk1
  unfold F64.bexp at hk
  simp only [Nat.reducePow] at hx hk ⊢
  omega

theorem shift_bexp (x : F64) (k : Nat) (hx : x.bits < 2 ^ 63) (hk : x.bexp + k < 2047) :
    (setWord0 x (word0 x + k * Exp_msk1)).bexp = x.bexp + k := by
  have h := shift_bits x k hx hk
  unfold F64.bexp at hk ⊢
  rw [h]
  simp only [Nat.reducePow] at hx hk ⊢
  omega

theorem shift_mant (x : F64) (k : Nat) (hx : x.bits < 2 ^ 63) (hk : x.bexp + k < 2047)
    (h0 : x.bexp ≠ 0) :
    (setWord0 x (word0 x + k * Exp_msk1)).mant = x.mant := by
  have h := shift_bits x k hx hk
  have hb := shift_bexp x k hx hk
  unfold F64.mant F64.frac
  rw [if_neg h0, if_neg (by omega), h]
  simp only [Nat.reducePow]
  omega

end PyLean.Binary64
