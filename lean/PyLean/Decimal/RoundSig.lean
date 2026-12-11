import PyLean.Decimal.FormatOut
import PyLean.Decimal.Props
import PyLean.Decimal.Quantize

/-!
`Decimal._round(places, rounding)` (Lib/_pydecimal.py:2710-2731), the significant-digit rounding
`__format__` uses for types `e`, `E`, `g`, `G`.
-/

namespace PyLean.Decimal

open PyLean

theorem numDigits_eq_of {n P : Nat} (hP : 1 ≤ P) (h1 : 10 ^ (P - 1) ≤ n) (h2 : n < 10 ^ P) :
    numDigits n = P := by
  have a := (numDigits_le_iff (by omega : 0 < P)).mpr h2
  have hn : n ≠ 0 := by have := Nat.pow_pos (n := P - 1) (by decide : 0 < 10); omega
  have b := pow_numDigits_le hn
  rcases Nat.lt_or_ge (numDigits n) P with h | h
  · have : 10 ^ (numDigits n) ≤ 10 ^ (P - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have := lt_pow_numDigits n
    omega
  · omega

theorem div_pow_bounds {c P K : Nat} (hP : 1 ≤ P) (hc : c ≠ 0) (hd : numDigits c = P + K) :
    10 ^ (P - 1) ≤ c / 10 ^ K ∧ c / 10 ^ K < 10 ^ P := by
  have h1 := pow_numDigits_le hc
  have h2 := lt_pow_numDigits c
  rw [hd] at h1 h2
  constructor
  · rw [Nat.le_div_iff_mul_le (Nat.pow_pos (by decide)), ← Nat.pow_add]
    rwa [show P - 1 + K = P + K - 1 by omega]
  · rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)), ← Nat.pow_add]; exact h2

theorem roundSpec_cases (m : Rounding) (neg : Bool) (q r b : Nat) :
    roundSpec m neg q r b = q ∨ roundSpec m neg q r b = q + 1 := by
  cases m <;> simp only [roundSpec] <;> (try split) <;> simp

/-- For every value, `places` and rounding mode: `places <= 0` raises
`ValueError('argument should be at least 1 in _round')`; an infinity, NaN or zero comes back
unchanged; a nonzero `c·10^e` with at most `places` digits is padded with zeros to exactly
`places` digits; one with more is cut to its first `places` digits `q` and rounded as the mode
prescribes (`roundSpec` on the dropped digits), giving `r` digits at the exponent that leaves
`places` digits, except that a carry to `10**places` is written as `10**(places-1)` one exponent
higher (so the result always has exactly `places` digits), and the int/str-limit `ValueError`
when the incremented coefficient has more than 4300 digits. -/
def RoundSigExact : Prop :=
  ∀ (d : Dec) (places : Int) (m : Rounding),
    (places ≤ 0 → roundSig d places m = .error (.valueError "argument should be at least 1 in _round")) ∧
    (0 < places → (isSpecial d = true ∨ isZero d = true) → roundSig d places m = .ok d) ∧
    (∀ neg c e, d = .fin neg c e → c ≠ 0 → 0 < places →
      let x := adjustedD c e + 1 - places
      (x ≤ e → roundSig d places m = .ok (.fin neg (c * 10 ^ (e - x).toNat) x)) ∧
      (e < x →
        let K := (x - e).toNat
        let q := c / 10 ^ K
        let r := roundSpec m neg q (c % 10 ^ K) (10 ^ K)
        ((r = q ∨ numDigits r ≤ maxStrDigits) →
          roundSig d places m = .ok (if r = 10 ^ places.toNat then
            .fin neg (10 ^ (places.toNat - 1)) (x + 1) else .fin neg r x)) ∧
        (r ≠ q → maxStrDigits < numDigits r → ∃ msg, roundSig d places m = .error (.valueError msg))))

theorem numDigits_pow10 (P : Nat) : numDigits (10 ^ P) = P + 1 :=
  numDigits_eq_of (by omega) (by simp) (Nat.pow_lt_pow_right (by decide) (by omega))

theorem roundSigExact_proven : RoundSigExact := by
  intro d places m
  refine ⟨fun h => ?_, fun h hs => ?_, fun neg c e hd hc hp => ?_⟩
  · simp [roundSig, show places ≤ 0 from h]
  · have hn : ¬ places ≤ 0 := by omega
    cases d with
    | fin neg c e =>
      simp only [isSpecial, Bool.false_eq_true, false_or, isZero] at hs
      have : c = 0 := by cases c <;> simp_all
      subst this; simp [roundSig, hn]
    | inf _ => simp [roundSig, hn]
    | nan _ _ _ => simp [roundSig, hn]
  · subst hd
    have hn : ¬ places ≤ 0 := by omega
    intro x
    have hadj : (Dec.fin neg c e).adjusted = adjustedD c e := rfl
    have hP := numDigits_pos c
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · -- padding: exactly `places` digits, the adjusted exponent kept
      have hr : rescale (.fin neg c e) x m = .ok (.fin neg (c * 10 ^ (e - x).toNat) x) := by
        simp [rescale, hc, show e ≥ x from hx]
      have hnd : numDigits (c * 10 ^ (e - x).toNat) = numDigits c + (e - x).toNat := by
        have h1 := pow_numDigits_le hc
        have h2 := lt_pow_numDigits c
        apply numDigits_eq_of (by omega)
        · rw [show numDigits c + (e - x).toNat - 1 = (numDigits c - 1) + (e - x).toNat by omega,
            Nat.pow_add]
          exact Nat.mul_le_mul_right _ h1
        · rw [Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_right h2 (Nat.pow_pos (by decide))
      have hadj2 : (Dec.fin neg (c * 10 ^ (e - x).toNat) x).adjusted = adjustedD c e := by
        simp only [Dec.adjusted, adjustedD, hnd]; simp only [x, adjustedD] at hx ⊢; omega
      simp only [roundSig, hn, ↓reduceIte, hc, hadj, bind, Except.bind]
      rw [show adjustedD c e + 1 - places = x from rfl, hr]
      simp [hadj2, pure, Except.pure]
    · intro K q r
      obtain ⟨hok, herr⟩ := rescale_exact m neg c e x hc hx
      simp only [K, q, r]
      have hK : numDigits c = places.toNat + (x - e).toNat := by simp only [x, adjustedD] at hx ⊢; omega
      have hpl : 1 ≤ places.toNat := by omega
      obtain ⟨hq1, hq2⟩ := div_pow_bounds hpl hc hK
      have hq : numDigits (c / 10 ^ (x - e).toNat) = places.toNat := numDigits_eq_of hpl hq1 hq2
      generalize (x - e).toNat = Kg at *
      generalize c / 10 ^ Kg = qg at *
      generalize hrg : roundSpec m neg qg (c % 10 ^ Kg) (10 ^ Kg) = rg at *
      refine ⟨fun h => ?_, fun h1 h2 => ?_⟩
      · have h1 := hok h
        simp only [roundSig, hn, ↓reduceIte, hc, hadj, bind, Except.bind]
        rw [show adjustedD c e + 1 - places = x from rfl, h1]
        rcases roundSpec_cases m neg qg (c % 10 ^ Kg) (10 ^ Kg) with hrq | hrq <;> rw [hrg] at hrq
        · -- no carry
          subst hrq
          have hne : rg ≠ 10 ^ places.toNat := by omega
          have ha : (Dec.fin neg rg x).adjusted = adjustedD c e := by
            simp only [Dec.adjusted, adjustedD, hq]; simp only [x, adjustedD]; omega
          simp [ha, hne, pure, Except.pure]
        · by_cases hcar : rg = 10 ^ places.toNat
          · -- carry: one more digit, rescaled once more
            have hrd : numDigits rg = places.toNat + 1 := by rw [hcar]; exact numDigits_pow10 _
            have ha : (Dec.fin neg rg x).adjusted ≠ adjustedD c e := by
              simp only [Dec.adjusted, adjustedD, hrd]; simp only [x, adjustedD]; omega
            have ha' : (Dec.fin neg rg x).adjusted + 1 - places = x + 1 := by
              simp only [Dec.adjusted, adjustedD, hrd]; simp only [x, adjustedD]; omega
            have h2 := (rescale_exact m neg rg x (x + 1) (by rw [hcar]; exact Nat.ne_of_gt (Nat.pow_pos (by decide))) (by omega)).1
            have hk1 : (x + 1 - x).toNat = 1 := by omega
            have hdiv : rg / 10 ^ 1 = 10 ^ (places.toNat - 1) := by
              rw [hcar, show places.toNat = (places.toNat - 1) + 1 by omega, Nat.pow_succ]; simp
            have hmod : rg % 10 ^ 1 = 0 := by
              rw [hcar, show places.toNat = (places.toNat - 1) + 1 by omega, Nat.pow_succ]; simp
            simp only [hk1, hdiv, hmod, roundSpec_exact _ _ _ _ (by decide : 0 < 10 ^ 1)] at h2
            show (if (Dec.fin neg rg x).adjusted ≠ adjustedD c e then
              rescale (Dec.fin neg rg x) ((Dec.fin neg rg x).adjusted + 1 - places) m
              else pure (Dec.fin neg rg x)) = _
            rw [if_pos ha, ha', h2 (by simp), if_pos hcar]
          · have hrd : numDigits rg = places.toNat := numDigits_eq_of hpl (by omega) (by omega)
            have ha : (Dec.fin neg rg x).adjusted = adjustedD c e := by
              simp only [Dec.adjusted, adjustedD, hrd]; simp only [x, adjustedD]; omega
            simp [ha, hcar, pure, Except.pure]
      · obtain ⟨msg, hm⟩ := herr h1 h2
        refine ⟨msg, ?_⟩
        simp only [roundSig, hn, ↓reduceIte, hc, hadj, bind, Except.bind]
        rw [show adjustedD c e + 1 - places = x from rfl, hm]

end PyLean.Decimal
