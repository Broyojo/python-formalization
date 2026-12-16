import PyLean.Binary64.Exact

/-!
`float_hex_impl`, `Objects/floatobject.c:1153-1205` (CPython 3.15.2), on every double: the
exact output string, against a closed form computed from the bit fields alone.
-/

namespace PyLean.Binary64

open PyLean F64

/-- The hex digit for `0 ≤ d < 16`. -/
def hexDigitChar (d : Nat) : Char := "0123456789abcdef".toList.getD d '?'

/-- The `n` low base-16 digits of `F`, most significant first. -/
def nibbles : Nat → Nat → List Char
  | 0, _ => []
  | n + 1, F => hexDigitChar (F / 2 ^ (4 * n)) :: nibbles n (F % 2 ^ (4 * n))

/-- `x.hex()` from the bit fields: `nan`, `[-]inf`, `[-]0x0.0p+0` for a zero,
`[-]0x1.` + 13 hex digits of the 52 fraction bits + `p` + the signed unbiased exponent for a
normal number, and `[-]0x0.` + the 13 fraction digits + `p-1022` for a subnormal one. -/
def hexSpec (x : F64) : String :=
  if x.isNaN then "nan"
  else if x.isInf then (if x.sign then "-inf" else "inf")
  else if x.isZero then (if x.sign then "-0x0.0p+0" else "0x0.0p+0")
  else
    let lead : Char := if x.bexp = 0 then '0' else '1'
    let e : Int := if x.bexp = 0 then -1022 else (x.bexp : Int) - 1023
    let body := "0x" ++ String.ofList (lead :: '.' :: nibbles 13 x.frac) ++ "p" ++
      String.singleton (if e < 0 then '-' else '+') ++ toString e.natAbs
    if x.sign then "-" ++ body else body

/-- `float.hex()` on every double is `hexSpec`. -/
def FloatHexExact : Prop := ∀ x : F64, float_hex x = hexSpec x

theorem pw4 : pw 4 = 16 := by have := pw_natCast 4; simpa using this

/-- The digit loop of floatobject.c:1186-1191 on `F / 16 ^ n` writes the `n` digits of `F`. -/
theorem hexDigits_spec : ∀ (n F : Nat) (m : F64), n ≤ 13 → F < 2 ^ (4 * n) →
    HasVal m ((F : Rat) * pw (-((4 * n : Nat) : Int))) → hexDigits n m = nibbles n F
  | 0, _, _, _, _, _ => rfl
  | n + 1, F, m, hn, hF, hm => by
    have hF53 : F < 2 ^ 53 := Nat.lt_of_lt_of_le hF (Nat.pow_le_pow_right (by decide) (by omega))
    have hv : (F : Rat) * pw (-((4 * (n + 1) : Nat) : Int)) * 16 =
        (F : Rat) * pw (-((4 * n : Nat) : Int)) := by
      rw [← pw4, Rat.mul_assoc, ← pw_add]; congr 2; push_cast; omega
    have hm1 := mul_hasVal hm d16_hasVal hF53 (by omega) (by omega) hv
    rw [hv] at hm1
    have ht : (F64.mul m d16).truncInt = ((F / 2 ^ (4 * n) : Nat) : Int) := by
      rw [truncInt_of_nonneg hm1 (grid_nonneg _ _), floor_nat_pw]
    have hk : F / 2 ^ (4 * n) < 16 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
      have : 2 ^ (4 * (n + 1)) = 16 * 2 ^ (4 * n) := by
        rw [show 4 * (n + 1) = 4 + 4 * n by omega, Nat.pow_add]
      omega
    have hy := ofInt_hasVal (n := ((F / 2 ^ (4 * n) : Nat) : Int))
      (Nat.lt_of_lt_of_le hk (by decide) : F / 2 ^ (4 * n) < 2 ^ 53)
    have hq := nat_split F (4 * n)
    have hR : F % 2 ^ (4 * n) < 2 ^ 53 :=
      Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by decide) (by omega))
    have hq2 : (F : Rat) * pw (-((4 * n : Nat) : Int)) - (((F / 2 ^ (4 * n) : Nat) : Int) : Rat) =
        ((F % 2 ^ (4 * n) : Nat) : Rat) * pw (-((4 * n : Nat) : Int)) := by
      rw [hq, Rat.intCast_natCast]; grind
    have hm2 := sub_hasVal hm1 hy hR (by omega) (by omega) hq2
    rw [hq2] at hm2
    have ih := hexDigits_spec n (F % 2 ^ (4 * n)) _ (by omega) (Nat.mod_lt _ (Nat.two_pow_pos _)) hm2
    simp only [hexDigits, nibbles, ht, Int.toNat_natCast, ih]
    rfl

theorem abs_fields (x : F64) : x.abs.sign = false ∧ x.abs.bexp = x.bexp ∧ x.abs.frac = x.frac := by
  unfold F64.abs
  cases hs : x.sign
  · simp [hs]
  · obtain ⟨a, b, c⟩ := neg_fields x
    rw [hs] at a
    simp only [↓reduceIte]
    exact ⟨by simpa using a, b, c⟩

theorem floatHexExact_proven : FloatHexExact := by
  intro x
  unfold float_hex hexSpec
  rcases classify x with hf | hi | hn
  · simp only [isNaN_false_of_finite hf, isInf_false_of_finite hf, Bool.false_eq_true, ↓reduceIte]
    by_cases hz : x.isZero = true
    · simp only [eq_d0_of_zero hz, hz, ↓reduceIte]
    have hz' : x.isZero = false := by simpa using hz
    simp only [eq_d0_of_not_zero hf hz', hz', Bool.false_eq_true, ↓reduceIte, lt_d0_sign hf hz']
    obtain ⟨hsa, hba, hfa⟩ := abs_fields x
    have haf : x.abs.isFinite = true := by unfold isFinite; rw [hba]; exact hf
    have haz : x.abs.isZero = false := by unfold isZero; rw [hba, hfa]; exact hz'
    have hma : x.abs.mant = x.mant := by unfold mant; rw [hba, hfa]
    have hla : x.abs.lsbExp = x.lsbExp := by unfold lsbExp; rw [hba]
    obtain ⟨hfr1, hfr2⟩ := frexp_hasVal haf haz
    rw [hsa, hma] at hfr1
    rw [hma, hla] at hfr2
    simp only [Bool.false_eq_true, ↓reduceIte] at hfr1
    generalize hb : Nat.log2 x.mant + 1 = b at hfr1 hfr2
    have hM := mant_pos_of_not_zero hz'
    have hMb : x.mant < 2 ^ b := by rw [← hb]; exact Nat.lt_log2_self
    have hbM : 2 ^ (b - 1) ≤ x.mant := by
      rw [← hb, Nat.add_sub_cancel]; exact Nat.log2_self_le (by omega)
    have hfrac := frac_lt x
    -- the two cases of the exponent field
    have hcase : (x.bexp = 0 ∧ x.mant = x.frac ∧ x.lsbExp = -1074 ∧ b ≤ 52) ∨
        (x.bexp ≠ 0 ∧ x.mant = 2 ^ 52 + x.frac ∧ x.lsbExp = (x.bexp : Int) - 1075 ∧ b = 53) := by
      by_cases h0 : x.bexp = 0
      · left
        have hm : x.mant = x.frac := by simp [mant, h0]
        refine ⟨h0, hm, by simp [lsbExp, h0], ?_⟩
        rw [hm] at hbM
        rcases Nat.lt_or_ge 52 b with hc | hc
        · have : 2 ^ 52 ≤ 2 ^ (b - 1) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        · exact hc
      · right
        have hm : x.mant = 2 ^ 52 + x.frac := by simp [mant, h0]
        refine ⟨h0, hm, by simp [lsbExp]; omega, ?_⟩
        have h1 : b ≤ 53 := by
          rcases Nat.lt_or_ge 53 b with hc | hc
          · have : 2 ^ 53 ≤ 2 ^ (b - 1) := Nat.pow_le_pow_right (by decide) (by omega)
            have := mant_lt x; omega
          · exact hc
        have h2 : 53 ≤ b := by
          rcases Nat.lt_or_ge b 53 with hc | hc
          · have : 2 ^ b ≤ 2 ^ 52 := Nat.pow_le_pow_right (by decide) (by omega)
            omega
          · exact hc
        omega
    rcases hp : F64.frexp x.abs with ⟨m0, e0⟩
    rw [hp] at hfr1 hfr2
    simp only at hfr1 hfr2
    simp only
    -- the shift and the exponent
    have hsh : -(b : Int) + (1 - max (-1021 - e0) 0) = -((52 : Nat) : Int) := by
      rcases hcase with ⟨_, _, h3, h4⟩ | ⟨_, _, h3, h4⟩ <;> omega
    have he1 : e0 - (1 - max (-1021 - e0) 0) = if x.bexp = 0 then -1022 else (x.bexp : Int) - 1023 := by
      rcases hcase with ⟨h1, _, h3, h4⟩ | ⟨h1, _, h3, h4⟩ <;> simp [h1] <;> omega
    have hm1 := ldexp_hasVal hfr1 (n := 1 - max (-1021 - e0) 0) (N := x.mant) (e := -((52 : Nat) : Int))
      (by omega) (by omega) (mant_lt x)
      (by omega) (by omega) (by rw [Rat.mul_assoc, ← pw_add, hsh])
    rw [Rat.mul_assoc, ← pw_add, hsh] at hm1
    have ht : (F64.ldexp m0 (1 - max (-1021 - e0) 0)).truncInt = ((x.mant / 2 ^ 52 : Nat) : Int) := by
      rw [truncInt_of_nonneg hm1 (grid_nonneg _ _), floor_nat_pw]
    have hH : x.mant / 2 ^ 52 = if x.bexp = 0 then 0 else 1 := by
      rcases hcase with ⟨h1, h2, _, _⟩ | ⟨h1, h2, _, _⟩ <;> simp [h1, h2] <;> omega
    have hR : x.mant % 2 ^ 52 = x.frac := by
      rcases hcase with ⟨_, h2, _, _⟩ | ⟨_, h2, _, _⟩ <;> rw [h2] <;> omega
    have hy := ofInt_hasVal (n := ((x.mant / 2 ^ 52 : Nat) : Int)) (by rw [hH]; split <;> decide)
    have hq := nat_split x.mant 52
    have hq2 : (x.mant : Rat) * pw (-((52 : Nat) : Int)) - (((x.mant / 2 ^ 52 : Nat) : Int) : Rat) =
        ((x.mant % 2 ^ 52 : Nat) : Rat) * pw (-((52 : Nat) : Int)) := by
      rw [hq, Rat.intCast_natCast]; grind
    have hm2 := sub_hasVal hm1 hy (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (by decide))
      (by omega) (by omega) hq2
    rw [hq2, hR] at hm2
    have hdig := hexDigits_spec 13 x.frac _ (by decide) (frac_lt x) hm2
    simp only [ht]
    rw [hdig]
    simp only [he1, hH, intToDecimal]
    have hlead : char_from_hex (Int.toNat ((if x.bexp = 0 then 0 else 1 : Nat) : Int)) =
        (if x.bexp = 0 then '0' else '1') := by split <;> rfl
    rw [hlead]
    generalize (if x.bexp = 0 then -1022 else (x.bexp : Int) - 1023) = e
    by_cases he : e < 0
    · have : (-e).toNat = e.natAbs := by omega
      simp only [he, ↓reduceIte, this]
    · have : e.toNat = e.natAbs := by omega
      simp only [he, ↓reduceIte, this]
  · simp only [not_nan_of_inf hi, hi, Bool.false_eq_true, ↓reduceIte]
  · simp only [hn, ↓reduceIte]

end PyLean.Binary64
