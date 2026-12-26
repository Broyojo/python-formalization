import PyLean.Binary64.StrtodApprox

/-!
The initial approximation of `_Py_dg_strtod` for a negative exponent (dtoa.c:1661-1687), with the
clearing of the bits that `rv / 2 ** 106` cannot hold.
-/

namespace PyLean.Binary64
open F64

namespace DStr
open Dt

/-- `rv` after the divisions of dtoa.c:1661-1671. -/
def rawDown (rv0 : F64) (e0 : Nat) : F64 :=
  (List.range 5).foldl
    (fun rv j => if ((e0 / 16) / 2 ^ j) &&& 1 != 0 then F64.mul rv (tinytens j) else rv)
    (if (e0 &&& 15) != 0 then F64.div rv0 (tens (e0 &&& 15)) else rv0)

/-- dtoa.c:1672-1684. -/
def clearLow (scale : Nat) (rv2 : F64) : F64 :=
  if scale != 0 && decide ((word0 rv2 &&& Exp_mask) / 2 ^ Exp_shift < 2 * P + 1) then
    if 32 ≤ 2 * P + 1 - (word0 rv2 &&& Exp_mask) / 2 ^ Exp_shift then
      if 53 ≤ 2 * P + 1 - (word0 rv2 &&& Exp_mask) / 2 ^ Exp_shift then
        setWord0 (setWord1 rv2 0) ((P + 2) * Exp_msk1)
      else setWord0 (setWord1 rv2 0) (word0 (setWord1 rv2 0) &&&
        ((0xffffffff * 2 ^ (2 * P + 1 - (word0 rv2 &&& Exp_mask) / 2 ^ Exp_shift - 32)) % 2 ^ 32))
    else setWord1 rv2 (word1 rv2 &&&
      ((0xffffffff * 2 ^ (2 * P + 1 - (word0 rv2 &&& Exp_mask) / 2 ^ Exp_shift)) % 2 ^ 32))
  else rv2

theorem scaleDown_eq (rv0 : F64) (e0 : Nat) : scaleDown rv0 e0 =
    (if e0 / 16 == 0 then .ok (if (e0 &&& 15) != 0 then F64.div rv0 (tens (e0 &&& 15)) else rv0, 0)
     else if 32 ≤ e0 / 16 then .error .undfl
     else if (clearLow (if (e0 / 16) &&& 16 != 0 then 2 * P else 0) (rawDown rv0 e0)).isZero then .error .undfl
     else .ok (clearLow (if (e0 / 16) &&& 16 != 0 then 2 * P else 0) (rawDown rv0 e0),
      if (e0 / 16) &&& 16 != 0 then 2 * P else 0)) := by
  unfold scaleDown rawDown clearLow
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

/-! ## Clearing the low bits -/

theorem mask32 : ∀ i, i < 32 → (0xffffffff * 2 ^ i) % 2 ^ 32 = 2 ^ 32 - 2 ^ i := by decide

theorem clear_bits {rv : F64} (hs : rv.sign = false) (h1 : 55 ≤ rv.bexp) (h2 : rv.bexp ≤ 106) :
    (clearLow 106 rv).bits = rv.bits / 2 ^ (107 - rv.bexp) * 2 ^ (107 - rv.bexp) := by
  unfold clearLow
  have c1 : ((106 : Nat) != 0 && decide (rv.bexp < 107)) = true := by
    have : rv.bexp < 107 := by omega
    simp [this]
  simp only [(word_fields hs).2.2.2, show 2 * P + 1 = 107 from rfl, c1, ↓reduceIte]
  have hlt := rv.isLt
  have hw : rv.bits = word0 rv * 2 ^ 32 + word1 rv := by unfold word0 word1; omega
  have w0 : word0 rv < 2 ^ 32 := by unfold word0; omega
  have w1 : word1 rv < 2 ^ 32 := by unfold word1; omega
  generalize hj : 107 - rv.bexp = j
  have c53 : ¬ 53 ≤ j := by omega
  by_cases h32 : 32 ≤ j
  · simp only [h32, c53, ↓reduceIte]
    have e0 : word0 (setWord1 rv 0) = word0 rv := by
      unfold setWord1 mkWords
      show (ofBits _).bits / 2 ^ 32 = _
      rw [bits_ofBits_of_lt (by omega)]; omega
    have e1 : word1 (setWord1 rv 0) = 0 := by
      unfold setWord1 mkWords
      show (ofBits _).bits % 2 ^ 32 = _
      rw [bits_ofBits_of_lt (by omega)]; omega
    rw [e0, mask32 _ (by omega), land_high_mask w0 (by omega)]
    unfold setWord0 mkWords
    rw [e1]
    have hle : word0 rv / 2 ^ (j - 32) * 2 ^ (j - 32) ≤ word0 rv := Nat.div_mul_le_self _ _
    rw [Nat.mod_eq_of_lt (by omega), bits_ofBits_of_lt (by omega)]
    have hs : 2 ^ j = 2 ^ 32 * 2 ^ (j - 32) := by rw [← Nat.pow_add]; congr 1; omega
    rw [hs, ← Nat.div_div_eq_div_mul]
    show word0 rv / _ * _ * _ + 0 = word0 rv / _ * _
    grind
  · simp only [h32, ↓reduceIte]
    rw [mask32 _ (by omega), land_high_mask w1 (by omega)]
    unfold setWord1 mkWords
    have hle : word1 rv / 2 ^ j * 2 ^ j ≤ word1 rv := Nat.div_mul_le_self _ _
    rw [Nat.mod_eq_of_lt (by omega), bits_ofBits_of_lt (by omega), hw]
    have hs : 2 ^ 32 = 2 ^ j * 2 ^ (32 - j) := by rw [← Nat.pow_add]; congr 1; omega
    have : (word0 rv * 2 ^ 32 + word1 rv) / 2 ^ j = word0 rv * 2 ^ (32 - j) + word1 rv / 2 ^ j := by
      rw [show word0 rv * 2 ^ 32 = 2 ^ j * (word0 rv * 2 ^ (32 - j)) by rw [hs]; grind,
        Nat.mul_add_div (Nat.two_pow_pos _)]
    rw [this]
    conv => lhs; rw [hs]
    grind

def leastScaled : F64 := ofBits (55 * 2 ^ 52)

theorem leastScaled_facts : leastScaled.isFinite = true ∧ leastScaled.sign = false ∧
    leastScaled.toRat = ((1 : Nat) : Rat) * pw (-1074) * pw (106 : Nat) := by decide +kernel

/-- After the clearing, `rv / 2 ** 106` is a double: `rv` itself scaled when that is normal, and
otherwise a multiple of the least double less than two of them away. -/
theorem clearLow_ok {rv : F64} (hf : rv.isFinite = true) (hs : rv.sign = false) (hu : rv.toRat < pw (-500)) :
    ∃ x, Sc 106 (clearLow 106 rv) x ∧ x.isZero = false ∧
      ((107 ≤ rv.bexp ∧ x.toRat = rv.toRat * pw (-106)) ∨
       (rv.bexp < 107 ∧ x.toRat < pw (-1022) ∧ Rat.abs (x.toRat - rv.toRat * pw (-106)) ≤ pw (-1074))) := by
  have hr0 := toRat_nonneg hf hs
  -- the subnormal case, from the value
  have sub : ∀ (y : F64) (N : Nat), y.isFinite = true → 1 ≤ N → N < 2 ^ 52 → y.toRat = (N : Rat) * pw (-1074) * pw (106 : Nat) →
      Sc 106 y (ofRat ((N : Rat) * pw (-1074))) ∧ (ofRat ((N : Rat) * pw (-1074))).isZero = false ∧
      (ofRat ((N : Rat) * pw (-1074))).toRat = (N : Rat) * pw (-1074) ∧ (N : Rat) * pw (-1074) < pw (-1022) := by
    intro y N hyf h1 h2 hv
    have hN0 : 0 < (N : Rat) * pw (-1074) := Rat.mul_pos (natCast_pos' h1) (pw_pos _)
    have hlt : (N : Rat) * pw (-1074) < pw (-1022) := by
      have h3 : (N : Rat) < ((2 ^ 52 : Nat) : Rat) := by exact_mod_cast h2
      have := Rat.mul_lt_mul_of_pos_right h3 (pw_pos (-1074))
      rwa [← pw_natCast, ← pw_add] at this
    have hfit : Fits 106 ((N : Rat) * pw (-1074)) :=
      Or.inr ⟨rfl, lt_trans' hlt (pw_lt (by omega)), Or.inr ⟨N, by omega, rfl⟩⟩
    have hsc := sc_exact hfit hN0 hyf hv
    have hval : (ofRat ((N : Rat) * pw (-1074))).toRat = (N : Rat) * pw (-1074) :=
      ofRat_exact (rep_nat (by omega) (by omega)) ((ofRat_isFinite _).1 hsc.xf)
    exact ⟨hsc, not_zero_of_pos (by rw [hval]; exact hN0), hval, hlt⟩
  by_cases h107 : 107 ≤ rv.bexp
  · have hc : clearLow 106 rv = rv := by
      unfold clearLow
      have c1 : ((106 : Nat) != 0 && decide (rv.bexp < 2 * P + 1)) = false := by
        have : ¬ rv.bexp < 2 * P + 1 := by unfold P; omega
        simp [this]
      simp only [(word_fields hs).2.2.2, c1, Bool.false_eq_true, ↓reduceIte]
    rw [hc]
    have hlow := val_ge_of_bexp hf hs (by omega)
    have hlow2 : pw (-916) ≤ rv.toRat := Rat.le_trans (pw_le (by omega)) hlow
    have hq1 := Rat.mul_le_mul_of_nonneg_right hlow2 (Rat.le_of_lt (pw_pos (-106)))
    rw [← pw_add] at hq1
    have hq1 : pw (-1022) ≤ rv.toRat * pw (-106) := hq1
    have hq2 := Rat.mul_lt_mul_of_pos_right hu (pw_pos (-106))
    rw [← pw_add] at hq2
    have hfit : Fits 106 (rv.toRat * pw (-106)) := by
      refine Or.inr ⟨rfl, lt_trans' hq2 (pw_lt (by omega)), Or.inl ?_⟩
      have := pw_pos (-1077); grind
    have hsc := sc_exact hfit (DS.lt_le (pw_pos _) hq1) hf (pw_cancel _ (-106)).symm
    have hxv : (ofRat (rv.toRat * pw (-106))).toRat = rv.toRat * pw (-106) :=
      (pw_cancel _ 106).symm.trans (congrArg (· * pw (-106)) hsc.val.symm)
    exact ⟨_, hsc, not_zero_of_pos (by rw [hxv]; exact DS.lt_le (pw_pos _) hq1), Or.inl ⟨h107, hxv⟩⟩
  · by_cases h55 : 55 ≤ rv.bexp
    · -- some bits stay
      have hbits := clear_bits hs h55 (by omega)
      have hdec := bits_decomp rv
      rw [hs] at hdec
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hdec
      have hfl := frac_lt rv
      generalize hj : 107 - rv.bexp = j at *
      have hP : 2 ^ 52 = 2 ^ j * 2 ^ (52 - j) := by rw [← Nat.pow_add]; congr 1; omega
      have hjp := Nat.two_pow_pos j
      have hdiv : rv.bits / 2 ^ j = rv.bexp * 2 ^ (52 - j) + rv.frac / 2 ^ j := by
        rw [hdec, show rv.bexp * 2 ^ 52 = 2 ^ j * (rv.bexp * 2 ^ (52 - j)) by rw [hP]; grind,
          Nat.mul_add_div hjp]
      have hfle : rv.frac / 2 ^ j * 2 ^ j ≤ rv.frac := Nat.div_mul_le_self _ _
      have hfgt := Nat.lt_div_mul_add (a := rv.frac) hjp
      have hbits2 : (clearLow 106 rv).bits = rv.bexp * 2 ^ 52 + rv.frac / 2 ^ j * 2 ^ j := by
        rw [hbits, hdiv, hP]; grind
      have hy : clearLow 106 rv = ofBits (rv.bexp * 2 ^ 52 + rv.frac / 2 ^ j * 2 ^ j) := by
        rw [← ofBits_bits (clearLow 106 rv), hbits2]
      obtain ⟨f1, f2, f3⟩ := mk_fields (B := rv.bexp) (f := rv.frac / 2 ^ j * 2 ^ j) (by omega) (by omega)
      rw [← hy] at f1 f2 f3
      have ff : (clearLow 106 rv).isFinite = true := fin_of_bexp (by omega)
      generalize clearLow 106 rv = y at *
      have hyv : y.toRat = ((2 ^ (52 - j) + rv.frac / 2 ^ j : Nat) : Rat) * pw (-1074) * pw (106 : Nat) := by
        rw [DS.toRat_pos_eq ff f1, mant_normal (by omega), lsb_normal (by omega), f3, f2]
        have : 2 ^ 52 + rv.frac / 2 ^ j * 2 ^ j = (2 ^ (52 - j) + rv.frac / 2 ^ j) * 2 ^ j := by
          rw [hP]; grind
        rw [this, Rat.natCast_mul, ← pw_natCast, Rat.mul_assoc, ← pw_add, Rat.mul_assoc _ (pw (-1074)), ← pw_add]
        congr 2; omega
      have hNlt : 2 ^ (52 - j) + rv.frac / 2 ^ j < 2 ^ 52 := by
        have h1 : rv.frac / 2 ^ j < 2 ^ (52 - j) := by
          rw [Nat.div_lt_iff_lt_mul hjp, Nat.mul_comm, ← hP]; exact hfl
        have h2 : 2 ^ (52 - j) ≤ 2 ^ 51 := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      obtain ⟨g1, g2, g3, g4⟩ := sub y _ ff (Nat.le_trans (Nat.two_pow_pos _) (Nat.le_add_right _ _)) hNlt hyv
      refine ⟨_, g1, g2, Or.inr ⟨by omega, by rw [g3]; exact g4, ?_⟩⟩
      -- less than one least double was cleared
      have hxv := g1.val
      have hr : rv.toRat = ((2 ^ 52 + rv.frac : Nat) : Rat) * pw ((rv.bexp : Int) - 1075) := by
        rw [DS.toRat_pos_eq hf hs, mant_normal (by omega), lsb_normal (by omega)]
      have hyr : y.toRat = ((2 ^ 52 + rv.frac / 2 ^ j * 2 ^ j : Nat) : Rat) * pw ((rv.bexp : Int) - 1075) := by
        rw [DS.toRat_pos_eq ff f1, mant_normal (by omega), lsb_normal (by omega), f3, f2]
      have hp := pw_pos ((rv.bexp : Int) - 1075)
      have b1 : ((2 ^ 52 + rv.frac / 2 ^ j * 2 ^ j : Nat) : Rat) ≤ ((2 ^ 52 + rv.frac : Nat) : Rat) := by
        exact_mod_cast (by omega)
      have b2 : ((2 ^ 52 + rv.frac : Nat) : Rat) ≤ ((2 ^ 52 + rv.frac / 2 ^ j * 2 ^ j : Nat) : Rat) + ((2 ^ j : Nat) : Rat) := by
        rw [← Rat.natCast_add]; exact_mod_cast (by omega)
      have b1 := Rat.mul_le_mul_of_nonneg_right b1 (Rat.le_of_lt hp)
      have b2 := Rat.mul_le_mul_of_nonneg_right b2 (Rat.le_of_lt hp)
      rw [Rat.add_mul, ← pw_natCast, ← pw_add, show ((j : Nat) : Int) + ((rv.bexp : Int) - 1075) = -968 by omega,
        ← hr, ← hyr] at b2
      rw [← hr, ← hyr] at b1
      have hx2 : (ofRat (((2 ^ (52 - j) + rv.frac / 2 ^ j : Nat) : Rat) * pw (-1074))).toRat = y.toRat * pw (-106) := by
        rw [hxv]; exact (pw_cancel _ 106).symm
      rw [hx2, ← sub_mul', abs_mul_pos _ (pw_pos _)]
      have : pw (-1074) = pw (-968) * pw (-106) := by rw [← pw_add]; rfl
      rw [this]
      refine Rat.mul_le_mul_of_nonneg_right ?_ (Rat.le_of_lt (pw_pos _))
      rw [abs_eq_ite]; split <;> grind
    · -- everything goes: the least double
      have hc : clearLow 106 rv = leastScaled := by
        unfold clearLow
        have c1 : ((106 : Nat) != 0 && decide (rv.bexp < 2 * P + 1)) = true := by
          have : rv.bexp < 2 * P + 1 := by unfold P; omega
          simp [this]
        have c2 : 32 ≤ 2 * P + 1 - rv.bexp := by unfold P; omega
        have c3 : 53 ≤ 2 * P + 1 - rv.bexp := by unfold P; omega
        simp only [(word_fields hs).2.2.2, c1, c2, c3, ↓reduceIte]
        have w0 : word0 rv < 2 ^ 32 := by have := rv.isLt; unfold word0; omega
        have e1 : word1 (setWord1 rv 0) = 0 := by
          unfold setWord1 mkWords
          show (ofBits _).bits % 2 ^ 32 = _
          rw [bits_ofBits_of_lt (by omega)]; omega
        unfold setWord0 mkWords
        rw [e1]; decide
      rw [hc]
      obtain ⟨l1, l2, l3⟩ := leastScaled_facts
      obtain ⟨g1, g2, g3, g4⟩ := sub leastScaled 1 l1 (by omega) (by decide) l3
      refine ⟨_, g1, g2, Or.inr ⟨by omega, by rw [g3]; exact g4, ?_⟩⟩
      have hv := val_lt_of_bexp hf hs (k := 55) (by omega)
      have hv : rv.toRat < pw (-968) := hv
      have h1 := Rat.mul_lt_mul_of_pos_right hv (pw_pos (-106))
      have h2 : pw (-968) * pw (-106) = pw (-1074) := by rw [← pw_add]; rfl
      have h3 := Rat.mul_nonneg hr0 (Rat.le_of_lt (pw_pos (-106)))
      have : ((1 : Nat) : Rat) = 1 := rfl
      rw [g3, this]
      rw [h2] at h1
      rw [abs_eq_ite]; split <;> grind

end DStr
end PyLean.Binary64
