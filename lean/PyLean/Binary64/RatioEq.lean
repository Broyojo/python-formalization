/-
The 2.5-ulp bound for `ratio a b` (Python/dtoa.c `ratio`) under `RatioBoundNear`'s hypotheses.
`RatioBound` as written is refuted (`RatioGap`); here the limbs are below `2^32`, both tops
nonzero and the exponent difference `K` satisfies `|K| ≤ 1000`.
-/
import PyLean.Binary64.RatioBound

namespace PyLean.Binary64

open PyLean.Binary64 PyLean.Binary64.F64 PyLean.Binary64.Bigint

/-- Division of two positive normal doubles: the correctly rounded quotient of the mantissas
scaled by the exponent difference. -/
theorem div_norm (x y : F64) (hx1 : 1 ≤ x.bexp) (hx2 : x.bexp < 2047) (hxs : x.bits < 2 ^ 63)
    (hy1 : 1 ≤ y.bexp) (hy2 : y.bexp < 2047) (hys : y.bits < 2 ^ 63)
    (hxm : 0 < x.mant) (hym : 0 < y.mant) :
    F64.div x y = ofRat ((x.mant : Rat) / (y.mant : Rat) * pw ((x.bexp : Int) - y.bexp)) := by
  have hfx : x.isFinite = true := by rw [F64.isFinite_eq]; omega
  have hfy : y.isFinite = true := by rw [F64.isFinite_eq]; omega
  have hz : y.isZero = false := by
    cases h : y.isZero
    · rfl
    · have := (isZero_eq y).1 h; omega
  have hNx : (x.mant : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.2 hxm)
  have hNy : (y.mant : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.2 hym)
  rw [div_of_finite hfx hfy hz, toRat_norm x hx1 hx2 hxs, toRat_norm y hy1 hy2 hys]
  have e : pw ((x.bexp : Int) - 1075) = pw ((x.bexp : Int) - y.bexp) * pw ((y.bexp : Int) - 1075) := by
    rw [← pw_add]; congr 1; omega
  rw [e, div_cancel_helper _ _ _ _ hNy (pw_ne _)]
  have hP := pw_ne ((x.bexp : Int) - y.bexp)
  have hne : (x.mant : Rat) / (y.mant : Rat) * pw ((x.bexp : Int) - y.bexp) ≠ 0 := by
    intro h
    apply hNx
    grind
  rw [if_neg hne]


/-- `ratio` computes the correctly rounded quotient of the two mantissas, scaled by `2^K`
(`K` the exponent difference). Hypotheses: limbs below `2^32`, nonzero tops, and `|K| ≤ 1000`
(so neither shifted exponent leaves the normal range). -/
theorem ratio_eq (a b : Bigint) (hxa : Limbs32 a.x) (hxb : Limbs32 b.x) (hya : 0 < a.top)
    (hyb : 0 < b.top)
    (K : Int) (hK : K = ((32 - hi0bits a.top : Nat) : Int) - ((32 - hi0bits b.top : Nat) : Int) +
      32 * ((a.wds : Int) - b.wds)) (hK1 : -1000 ≤ K) (hK2 : K ≤ 1000) :
    ratio a b = ofRat (((b2d a).1.mant : Rat) / ((b2d b).1.mant : Rat) * pw K) := by
  obtain ⟨hba, hsa, hea, hma1, hma2⟩ := b2d_props a hxa hya
  obtain ⟨hbb, hsb, heb, hmb1, hmb2⟩ := b2d_props b hxb hyb
  unfold ratio
  rcases hA : b2d a with ⟨da, ka⟩
  rcases hB : b2d b with ⟨db, kb⟩
  rw [hA] at hba hsa hea hma1 hma2
  rw [hB] at hbb hsb heb hmb1 hmb2
  dsimp only at hba hsa hea hma1 hma2 hbb hsb heb hmb1 hmb2 ⊢
  have hKk : ((ka : Int) - kb + 32 * ((a.wds : Int) - b.wds)) = K := by
    rw [hK, hea, heb]
  rw [hKk]
  by_cases hK0 : 0 < K
  · rw [if_pos hK0]
    have hsb' := shift_bexp da K.toNat hsa (by omega)
    have hbits := shift_bits da K.toNat hsa (by omega)
    have hsm := shift_mant da K.toNat hsa (by omega) (by omega)
    have hbl : (setWord0 da (word0 da + K.toNat * Exp_msk1)).bits < 2 ^ 63 := by
      rw [hbits]
      unfold F64.bexp at hba
      simp only [Nat.reducePow] at hba hsa ⊢
      omega
    rw [div_norm _ _ (by omega) (by omega) hbl (by omega) (by omega) hsb (by rw [hsm]; omega)
      (by omega), hsb', hsm]
    have e : (((da.bexp + K.toNat : Nat) : Int) - (db.bexp : Int)) = K := by omega
    rw [e]
  · rw [if_neg hK0]
    have hsb' := shift_bexp db (-K).toNat hsb (by omega)
    have hbits := shift_bits db (-K).toNat hsb (by omega)
    have hsm := shift_mant db (-K).toNat hsb (by omega) (by omega)
    have hbl : (setWord0 db (word0 db + (-K).toNat * Exp_msk1)).bits < 2 ^ 63 := by
      rw [hbits]
      unfold F64.bexp at hbb
      simp only [Nat.reducePow] at hbb hsb ⊢
      omega
    rw [div_norm _ _ (by omega) (by omega) hsa (by omega) (by omega) hbl (by omega)
      (by rw [hsm]; omega), hsb', hsm]
    have e : ((da.bexp : Int) - ((db.bexp + (-K).toNat : Nat) : Int)) = K := by omega
    rw [e]


theorem quot_core (Ma Mb A B u w PK : Rat) (hMa1 : 2 ^ 52 ≤ Ma) (hMa2 : Ma < 2 ^ 53)
    (hMb1 : 2 ^ 52 ≤ Mb) (hMb2 : Mb < 2 ^ 53) (hu : 0 < u) (hw : 0 < w) (hPK : PK * w = u)
    (hA1 : Ma * u ≤ A) (hA2 : A < (Ma + 1) * u) (hB1 : Mb * w ≤ B) (hB2 : B < (Mb + 1) * w) :
    (Mb ≤ Ma → Rat.abs (A / B - Ma / Mb * PK) * 2 ^ 52 ≤ 2 * PK) ∧
    (Ma < Mb → Rat.abs (A / B - Ma / Mb * PK) * 2 ^ 52 ≤ PK) := by
  have hMb0 : 0 < Mb := by grind
  have hMa0 : 0 < Ma := by grind
  have hBpos : 0 < B := by
    have : 0 < Mb * w := Rat.mul_pos hMb0 hw
    grind
  have hApos : 0 < A := by
    have : 0 < Ma * u := Rat.mul_pos hMa0 hu
    grind
  have hPKpos : 0 < PK := by
    by_cases h : 0 < PK
    · exact h
    · have : PK * w ≤ 0 := by
        have h0 : PK ≤ 0 := by grind
        have := Rat.mul_le_mul_of_nonneg_right h0 (Rat.le_of_lt hw)
        simpa using this
      grind
  have hB0 : B ≠ 0 := Rat.ne_of_gt hBpos
  have hMb0' : Mb ≠ 0 := Rat.ne_of_gt hMb0
  generalize ht : A / B = t
  generalize hr : Ma / Mb = r
  have htB : t * B = A := by rw [← ht]; exact Rat.div_mul_cancel hB0
  have hrM : r * Mb = Ma := by rw [← hr]; exact Rat.div_mul_cancel hMb0'
  have htpos : 0 < t := by
    by_cases h : 0 < t
    · exact h
    · have h0 : t ≤ 0 := by grind
      have := Rat.mul_le_mul_of_nonneg_right h0 (Rat.le_of_lt hBpos)
      grind
  have hrpos : 0 < r := by
    by_cases h : 0 < r
    · exact h
    · have h0 : r ≤ 0 := by grind
      have := Rat.mul_le_mul_of_nonneg_right h0 (Rat.le_of_lt hMb0)
      grind
  have hup : t * Mb < (Ma + 1) * PK := by
    have h1 : t * (Mb * w) ≤ t * B := Rat.mul_le_mul_of_nonneg_left hB1 (Rat.le_of_lt htpos)
    have h2 : (t * Mb) * w < ((Ma + 1) * PK) * w := by
      have : (Ma + 1) * u = ((Ma + 1) * PK) * w := by rw [← hPK]; grind
      grind
    exact Rat.lt_of_mul_lt_mul_right h2 (Rat.le_of_lt hw)
  have hlo : Ma * PK < t * (Mb + 1) := by
    have h1 : t * B < t * ((Mb + 1) * w) := Rat.mul_lt_mul_of_pos_left hB2 htpos
    have h2 : (Ma * PK) * w < (t * (Mb + 1)) * w := by
      have : Ma * u = (Ma * PK) * w := by rw [← hPK]; grind
      grind
    exact Rat.lt_of_mul_lt_mul_right h2 (Rat.le_of_lt hw)
  have h3 : (r * Mb) * PK = Ma * PK := by rw [hrM]
  have hE1 : (t - r * PK) * Mb < PK := by grind
  have hE2 : (r * PK - t) * (Mb + 1) < r * PK := by grind
  have hr2 : r < 2 := by
    by_cases h : r < 2
    · exact h
    · have h0 : 2 ≤ r := by grind
      have := Rat.mul_le_mul_of_nonneg_right h0 (Rat.le_of_lt hMb0)
      grind
  have hrPK2 : r * PK < 2 * PK := Rat.mul_lt_mul_of_pos_right hr2 hPKpos
  refine ⟨fun hle => ?_, fun hlt => ?_⟩
  · rcases abs_cases' (a := t - r * PK) with ⟨h0, ha⟩ | ⟨h0, ha⟩ <;> rw [ha]
    · have := Rat.mul_le_mul_of_nonneg_left hMb1 h0
      grind
    · have h5 : 0 ≤ -(t - r * PK) := by grind
      have h6 := Rat.mul_le_mul_of_nonneg_left hMb1 h5
      have h7 := Rat.mul_le_mul_of_nonneg_left (show Mb ≤ Mb + 1 by grind) h5
      grind
  · have hr1 : r < 1 := by
      by_cases h : r < 1
      · exact h
      · have h0 : 1 ≤ r := by grind
        have := Rat.mul_le_mul_of_nonneg_right h0 (Rat.le_of_lt hMb0)
        grind
    have hrPK1 : r * PK < 1 * PK := Rat.mul_lt_mul_of_pos_right hr1 hPKpos
    rcases abs_cases' (a := t - r * PK) with ⟨h0, ha⟩ | ⟨h0, ha⟩ <;> rw [ha]
    · have := Rat.mul_le_mul_of_nonneg_left hMb1 h0
      grind
    · have h5 : 0 ≤ -(t - r * PK) := by grind
      have h6 := Rat.mul_le_mul_of_nonneg_left hMb1 h5
      have h7 := Rat.mul_le_mul_of_nonneg_left (show Mb ≤ Mb + 1 by grind) h5
      grind


theorem rho_ge_one (Ma Mb : Rat) (h0 : 0 < Mb) (h : Mb ≤ Ma) : 1 ≤ Ma / Mb := by
  generalize hr : Ma / Mb = r
  have hrM : r * Mb = Ma := by rw [← hr]; exact Rat.div_mul_cancel (Rat.ne_of_gt h0)
  by_cases h1 : 1 ≤ r
  · exact h1
  · have h2 : r < 1 := by grind
    have := Rat.mul_lt_mul_of_pos_right h2 h0
    grind

theorem rho_lt_two (Ma Mb : Rat) (h0 : 0 < Mb) (h : Ma < 2 * Mb) : Ma / Mb < 2 := by
  generalize hr : Ma / Mb = r
  have hrM : r * Mb = Ma := by rw [← hr]; exact Rat.div_mul_cancel (Rat.ne_of_gt h0)
  by_cases h1 : r < 2
  · exact h1
  · have h2 : 2 ≤ r := by grind
    have := Rat.mul_le_mul_of_nonneg_right h2 (Rat.le_of_lt h0)
    grind

theorem rho_gt_half (Ma Mb : Rat) (h0 : 0 < Mb) (h : Mb < 2 * Ma) : 1 / 2 ≤ Ma / Mb := by
  generalize hr : Ma / Mb = r
  have hrM : r * Mb = Ma := by rw [← hr]; exact Rat.div_mul_cancel (Rat.ne_of_gt h0)
  by_cases h1 : 1 / 2 ≤ r
  · exact h1
  · have h2 : r < 1 / 2 := by grind
    have := Rat.mul_lt_mul_of_pos_right h2 h0
    grind

theorem pw_limit : pw 1001 < overflowLimit := by
  have hlim : overflowLimit = 18014398509481983 * pw 970 := by
    unfold overflowLimit; congr 1
  have h31 : pw 31 = 2147483648 := by
    have := pw_natCast 31
    simpa using this
  have e : pw 1001 = 2147483648 * pw 970 := by
    rw [show (1001 : Int) = 970 + 31 from rfl, pw_add, h31, Rat.mul_comm]
  have := pw_pos 970
  rw [hlim, e]
  grind

theorem pw_52 (j : Int) : pw (j + 52) = ((2 : Rat) ^ 52) * pw j := by
  have h : pw 52 = (2 : Rat) ^ 52 := by
    have := pw_natCast 52
    exact_mod_cast this
  rw [Int.add_comm, pw_add, h]

theorem le_of_mul_le' (D P T : Rat) (hT : 0 < T) (h : D * T ≤ P * T) : D ≤ P := by
  by_cases hd : D ≤ P
  · exact hd
  · have h2 : P < D := by grind
    have := Rat.mul_lt_mul_of_pos_right h2 hT
    grind

theorem tri_bound (X Q R W : Rat) (h1 : 2 * Rat.abs (Q - R) ≤ W) (h2 : Rat.abs (X - Q) ≤ 2 * W) :
    Rat.abs (R - X) ≤ 5 / 2 * W := by
  rcases abs_cases' (a := Q - R) with ⟨_, e1⟩ | ⟨_, e1⟩ <;>
  rcases abs_cases' (a := X - Q) with ⟨_, e2⟩ | ⟨_, e2⟩ <;>
  rcases abs_cases' (a := R - X) with ⟨_, e3⟩ | ⟨_, e3⟩ <;> grind

/-- `RatioBoundNear`: for normalised bigints (limbs below `2^32`, nonzero top limb)
whose exponent difference `K` is at most 1000 in absolute value, `ratio a b` is within 2.5
ulps of `a / b`. (The unrestricted statement is refuted by `ratioBound_far_sizes_refuted`.) -/
theorem ratio_bound_fixed (a b : Bigint) (hxa : Limbs32 a.x) (hxb : Limbs32 b.x)
    (hya : 0 < a.top) (hyb : 0 < b.top) (K : Int)
    (hK : K = ((32 - hi0bits a.top : Nat) : Int) - ((32 - hi0bits b.top : Nat) : Int) +
      32 * ((a.wds : Int) - b.wds)) (hK1 : -1000 ≤ K) (hK2 : K ≤ 1000) :
    Rat.abs ((ratio a b).toRat - (a.val : Rat) / (b.val : Rat)) ≤ 5 / 2 * pw (ratio a b).lsbExp := by
  obtain ⟨hba, hsa, hea, hma1, hma2⟩ := b2d_props a hxa hya
  obtain ⟨hbb, hsb, heb, hmb1, hmb2⟩ := b2d_props b hxb hyb
  obtain ⟨hA1, hA2⟩ := val_interval a hxa hya
  obtain ⟨hB1, hB2⟩ := val_interval b hxb hyb
  rw [ratio_eq a b hxa hxb hya hyb K hK hK1 hK2]
  generalize (b2d a).1.mant = Ma at *
  generalize (b2d b).1.mant = Mb at *
  generalize hca : ((32 - hi0bits a.top : Nat) : Int) + 32 * (a.wds : Int) - 85 = ca at hA1 hA2
  generalize hcb : ((32 - hi0bits b.top : Nat) : Int) + 32 * (b.wds : Int) - 85 = cb at hB1 hB2
  have hKc : K = ca - cb := by omega
  have hPK : pw K * pw cb = pw ca := by rw [← pw_add]; congr 1; omega
  generalize (a.val : Rat) = A at *
  generalize (b.val : Rat) = B at *
  have hMa1 : ((2 : Rat) ^ 52) ≤ (Ma : Rat) := by
    exact_mod_cast hma1
  have hMa2 : (Ma : Rat) < (2 : Rat) ^ 53 := by
    exact_mod_cast hma2
  have hMb1 : ((2 : Rat) ^ 52) ≤ (Mb : Rat) := by
    exact_mod_cast hmb1
  have hMb2 : (Mb : Rat) < (2 : Rat) ^ 53 := by
    exact_mod_cast hmb2
  obtain ⟨hc1, hc2⟩ := quot_core (Ma : Rat) (Mb : Rat) A B (pw ca) (pw cb) (pw K) hMa1 hMa2 hMb1 hMb2
    (pw_pos _) (pw_pos _) hPK hA1 hA2 hB1 hB2
  have hMb0 : (0 : Rat) < Mb := by grind
  have hlt2 : (Ma : Rat) / Mb < 2 := rho_lt_two _ _ hMb0 (by grind)
  have hPKp := pw_pos K
  have hQlt : (Ma : Rat) / Mb * pw K < pw 1001 := by
    have h1 := Rat.mul_lt_mul_of_pos_right hlt2 hPKp
    have h2 : pw (K + 1) = 2 * pw K := by rw [pw_succ]
    have h3 : pw (K + 1) ≤ pw 1001 := pw_le (by omega)
    grind
  have hMb0' : (0 : Rat) < Mb := hMb0
  have hge2 : 1 / 2 ≤ (Ma : Rat) / Mb := rho_gt_half _ _ hMb0 (by grind)
  have hQpos : 0 < (Ma : Rat) / Mb * pw K := Rat.mul_pos (by grind) hPKp
  have hfin : (ofRat ((Ma : Rat) / Mb * pw K)).isFinite = true := by
    rw [ofRat_isFinite, abs_of_nonneg (Rat.le_of_lt hQpos)]
    have := pw_limit
    grind
  have hhalf := ofRat_half_ulp _ hQpos hfin
  have hT : (0 : Rat) < (2 : Rat) ^ 52 := by grind
  have hpwK : ∀ j : Int, pw K = pw (K - j) * pw j := by
    intro j; rw [← pw_add]; congr 1; omega
  have p52 := pw_52 (K - 52)
  rw [Int.sub_add_cancel] at p52
  by_cases hcase : (Mb : Rat) ≤ Ma
  · have hr1 : 1 ≤ (Ma : Rat) / Mb := rho_ge_one _ _ hMb0 hcase
    have hQ1 : pw K ≤ (Ma : Rat) / Mb * pw K := by
      have := Rat.mul_le_mul_of_nonneg_right hr1 (Rat.le_of_lt hPKp)
      grind
    have hl := ofRat_lsb_ge _ K (by omega) hQ1 hfin
    have hc := hc1 hcase
    have hD : Rat.abs (A / B - (Ma : Rat) / Mb * pw K) ≤ 2 * pw (K - 52) := by
      apply le_of_mul_le' _ _ ((2 : Rat) ^ 52) hT
      grind
    have hpl : pw (K - 52) ≤ pw (ofRat ((Ma : Rat) / Mb * pw K)).lsbExp := pw_le hl
    exact tri_bound _ _ _ _ hhalf (by grind)
  · have hlt : (Ma : Rat) < Mb := by grind
    have hc := hc2 hlt
    have hQ1 : pw (K - 1) ≤ (Ma : Rat) / Mb * pw K := by
      have e : pw K = 2 * pw (K - 1) := by
        have := pw_succ (K - 1)
        rw [Int.sub_add_cancel] at this
        exact this
      have := Rat.mul_le_mul_of_nonneg_right hge2 (Rat.le_of_lt hPKp)
      grind
    have hl := ofRat_lsb_ge _ (K - 1) (by omega) hQ1 hfin
    have p53 := pw_52 (K - 53)
    rw [show K - 53 + 52 = K - 1 by omega] at p53
    have e : pw K = 2 * pw (K - 1) := by
      have := pw_succ (K - 1)
      rw [Int.sub_add_cancel] at this
      exact this
    have hD : Rat.abs (A / B - (Ma : Rat) / Mb * pw K) ≤ 2 * pw (K - 53) := by
      apply le_of_mul_le' _ _ ((2 : Rat) ^ 52) hT
      grind
    have hpl : pw (K - 53) ≤ pw (ofRat ((Ma : Rat) / Mb * pw K)).lsbExp :=
      pw_le (by omega)
    exact tri_bound _ _ _ _ hhalf (by grind)

end PyLean.Binary64
