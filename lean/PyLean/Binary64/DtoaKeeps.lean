import PyLean.Binary64.Props4
import PyLean.Binary64.DtoaProps
import PyLean.Binary64.Exact

/-!
`_Py_dg_dtoa` in mode 3 for `|x| >= 1`: the `log10` estimate of dtoa.c:2320-2330 lands in
`[0, 309]`, so `ilim = ndigits + k + 1` is positive, none of the "no digits" exits is
taken, and every digit loop leaves `k` where it was or raises it.

The rounding lemmas at the top (`rnd_ge`, `rnd_le`, `rnd_bound`) follow from
`ofRat_nearest` alone: a correctly rounded result lies between any two floats that
bracket the exact result.
-/

namespace PyLean.Binary64
open F64

namespace Dk

def cC1 : F64 := F64.ofRat (mkRat 289529654602168 (10 ^ 15))
def cC2 : F64 := F64.ofRat (mkRat 1760912590558 (10 ^ 13))
def cC3 : F64 := F64.ofRat (mkRat 301029995663981 (10 ^ 15))

theorem cC1_facts : cC1.isFinite = true ∧ 0 < cC1.toRat ∧ cC1.toRat ≤ 19 / 64 := by
  unfold cC1; decide +kernel
theorem cC2_facts : cC2.isFinite = true ∧ 19 / 128 ≤ cC2.toRat ∧ cC2.toRat ≤ 1 / 2 := by
  unfold cC2; decide +kernel
theorem cC3_facts : cC3.isFinite = true ∧ 0 < cC3.toRat ∧ cC3.toRat ≤ 308 / 1023 := by
  unfold cC3; decide +kernel

theorem rnd_ge {q R : Rat} (hR : Rep binary64 R) (hq : R ≤ q) (hf : (ofRat q).isFinite = true) :
    R ≤ (ofRat q).toRat := by
  have h := ofRat_nearest_rep q hf hR
  by_cases hc : R ≤ (ofRat q).toRat
  · exact hc
  exfalso
  have hc' : (ofRat q).toRat < R := Rat.not_le.1 hc
  rw [abs_of_nonneg (by grind : (0:Rat) ≤ q - (ofRat q).toRat),
    abs_of_nonneg (by grind : (0:Rat) ≤ q - R)] at h
  grind

theorem rnd_le {q R : Rat} (hR : Rep binary64 R) (hq : q ≤ R) (hf : (ofRat q).isFinite = true) :
    (ofRat q).toRat ≤ R := by
  have h := ofRat_nearest_rep q hf hR
  by_cases hc : (ofRat q).toRat ≤ R
  · exact hc
  exfalso
  have hc' : R < (ofRat q).toRat := Rat.not_le.1 hc
  rw [abs_of_nonpos (by grind : q - (ofRat q).toRat ≤ 0),
    abs_of_nonpos (by grind : q - R ≤ 0)] at h
  grind

/-- A rounded operation whose exact result lies between two floats lies between them too. -/
theorem rnd_bound {q lo hi : Rat} (s : Bool) (hlo : Rep binary64 lo) (hhi : Rep binary64 hi)
    (h1 : lo ≤ q) (h2 : q ≤ hi) (hlim : Rat.abs q < overflowLimit) :
    (if q = 0 then zero s else ofRat q).isFinite = true ∧
      lo ≤ (if q = 0 then zero s else ofRat q).toRat ∧
      (if q = 0 then zero s else ofRat q).toRat ≤ hi := by
  split
  · rename_i h; subst h
    exact ⟨zero_isFinite s, by rw [zero_toRat]; exact h1, by rw [zero_toRat]; exact h2⟩
  · have hf := (ofRat_isFinite q).2 hlim
    exact ⟨hf, rnd_ge hlo h1 hf, rnd_le hhi h2 hf⟩

theorem rep_dy (M : Nat) (E : Int) (hM : M < 2 ^ 53) (hE : -1074 ≤ E) : Rep binary64 ((M : Rat) * pw E) :=
  ⟨M, E, hM, by simp [Fmt.etiny, binary64]; omega, Or.inl rfl⟩

theorem rep_ndy (M : Nat) (E : Int) (hM : M < 2 ^ 53) (hE : -1074 ≤ E) : Rep binary64 (-((M : Rat) * pw E)) :=
  ⟨M, E, hM, by simp [Fmt.etiny, binary64]; omega, Or.inr rfl⟩

theorem lim_of_le {q B : Rat} (h1 : -B ≤ q) (h2 : q ≤ B) (hB : B ≤ 1024) : Rat.abs q < overflowLimit := by
  have : (1024 : Rat) < overflowLimit := by
    have := pw_natAbs_le_limit
    have e : ((2 ^ 53 : Nat) : Rat) = 9007199254740992 := by simp
    rw [e] at this; grind
  rw [abs_eq_ite]; split <;> grind


theorem rep_div (M k : Nat) (hM : M < 2 ^ 53) (hk : k ≤ 1074) : Rep binary64 ((M : Rat) / (2 ^ k : Nat)) := by
  have e : (M : Rat) / (2 ^ k : Nat) = (M : Rat) * pw (-(k : Int)) := by
    rw [pw_neg, pw_natCast, Rat.div_def]
  rw [e]; exact rep_dy M _ hM (by omega)

theorem rep_ndiv (M k : Nat) (hM : M < 2 ^ 53) (hk : k ≤ 1074) : Rep binary64 (-((M : Rat) / (2 ^ k : Nat))) := by
  have e : (M : Rat) / (2 ^ k : Nat) = (M : Rat) * pw (-(k : Int)) := by
    rw [pw_neg, pw_natCast, Rat.div_def]
  rw [e]; exact rep_ndy M _ hM (by omega)

def c15 : F64 := F64.ofBits 0x3ff8000000000000

theorem c15_isFinite : c15.isFinite = true := by unfold c15; decide +kernel
theorem c15_neg : c15.neg.isFinite = true ∧ c15.neg.toRat = -3/2 := by unfold c15; decide +kernel

/-- The estimate of `log10` at dtoa.c:2320-2321 for a float of magnitude at least one:
`d2` in `[1, 2)` and `i` the unbiased exponent in `[0, 1023]` give `0 <= ds <= 309`. -/
theorem ds_bound {d : F64} (hd : d.isFinite = true) (hd1 : 1 ≤ d.toRat) (hd2 : d.toRat < 2)
    {i : Int} (hi0 : 0 ≤ i) (hi1 : i ≤ 1023) :
    (F64.add (F64.add (F64.mul (F64.sub d c15) cC1) cC2) (F64.mul (F64.ofInt i) cC3)).isFinite = true ∧
    0 ≤ (F64.add (F64.add (F64.mul (F64.sub d c15) cC1) cC2) (F64.mul (F64.ofInt i) cC3)).toRat ∧
    (F64.add (F64.add (F64.mul (F64.sub d c15) cC1) cC2) (F64.mul (F64.ofInt i) cC3)).toRat ≤ 309 := by
  obtain ⟨f1, p1, q1⟩ := cC1_facts
  obtain ⟨f2, p2, q2⟩ := cC2_facts
  obtain ⟨f3, p3, q3⟩ := cC3_facts
  obtain ⟨fn, vn⟩ := c15_neg
  -- t1 = d - 1.5
  have ht1 := rnd_bound (d.sign && c15.neg.sign) (rep_ndiv 1 1 (by decide) (by decide))
    (rep_div 1 1 (by decide) (by decide)) (q := d.toRat + c15.neg.toRat)
    (by rw [vn]; simp; grind) (by rw [vn]; simp; grind) (lim_of_le (B := 2) (by rw [vn]; grind) (by rw [vn]; grind) (by decide))
  rw [← add_of_finite hd fn] at ht1
  have e1 : F64.sub d c15 = F64.add d c15.neg := rfl
  rw [← e1] at ht1
  generalize F64.sub d c15 = t1 at ht1 ⊢
  obtain ⟨g1, l1, u1⟩ := ht1
  simp at l1 u1
  -- t2 = t1 * C1
  have a1 := Rat.mul_nonneg (by grind : (0:Rat) ≤ t1.toRat + 1/2) (Rat.le_of_lt p1)
  have a2 := Rat.mul_nonneg (by grind : (0:Rat) ≤ 1/2 - t1.toRat) (Rat.le_of_lt p1)
  have ht2 := rnd_bound (t1.sign != cC1.sign) (rep_ndiv 19 7 (by decide) (by decide))
    (rep_div 19 7 (by decide) (by decide)) (q := t1.toRat * cC1.toRat)
    (by simp; grind) (by simp; grind) (lim_of_le (B := 1) (by grind) (by grind) (by decide))
  rw [← mul_of_finite g1 f1] at ht2
  generalize F64.mul t1 cC1 = t2 at ht2 ⊢
  obtain ⟨g2, l2, u2⟩ := ht2
  simp at l2 u2
  -- t3 = t2 + C2
  have ht3 := rnd_bound (t2.sign && cC2.sign) rep_zero (rep_div 1 0 (by decide) (by decide))
    (q := t2.toRat + cC2.toRat) (by grind) (by simp; grind) (lim_of_le (B := 1) (by grind) (by grind) (by decide))
  rw [← add_of_finite g2 f2] at ht3
  generalize F64.add t2 cC2 = t3 at ht3 ⊢
  obtain ⟨g3, l3, u3⟩ := ht3
  simp at u3
  -- t4 = i * C3
  have hi := ofInt_small (n := i) (by omega)
  have hiR : 0 ≤ (ofInt i).toRat := by rw [hi.2]; exact Rat.intCast_nonneg.2 hi0
  have hiR2 : (ofInt i).toRat ≤ 1023 := by
    rw [hi.2]; have : ((i : Int) : Rat) ≤ ((1023 : Int) : Rat) := Rat.intCast_le_intCast.2 hi1
    simpa using this
  have a3 := Rat.mul_nonneg hiR (Rat.le_of_lt p3)
  have a4 := Rat.mul_nonneg (by grind : (0:Rat) ≤ 1023 - (ofInt i).toRat) (Rat.le_of_lt p3)
  have ht4 := rnd_bound ((ofInt i).sign != cC3.sign) rep_zero (rep_div 308 0 (by decide) (by decide))
    (q := (ofInt i).toRat * cC3.toRat) (by grind) (by simp; grind) (lim_of_le (B := 308) (by grind) (by grind) (by decide))
  rw [← mul_of_finite hi.1 f3] at ht4
  generalize F64.mul (ofInt i) cC3 = t4 at ht4 ⊢
  obtain ⟨g4, l4, u4⟩ := ht4
  simp at u4
  have ht5 := rnd_bound (t3.sign && t4.sign) rep_zero (rep_div 309 0 (by decide) (by decide))
    (q := t3.toRat + t4.toRat) (by grind) (by simp; grind) (lim_of_le (B := 309) (by grind) (by grind) (by decide))
  rw [← add_of_finite g3 g4] at ht5
  obtain ⟨g5, l5, u5⟩ := ht5
  simp at u5
  exact ⟨g5, l5, by grind⟩


theorem bumpUp_k (s : List Nat) (k : Int) : k ≤ (bumpUp s k).2 := by
  induction s with
  | nil => simp [bumpUp]; omega
  | cons d ds ih =>
    unfold bumpUp
    split
    · split
      · simp; omega
      · exact ih
    · simp

macro "kfin" : tactic => `(tactic| first
  | (simp only [Option.some.injEq] at *; subst_vars; first | exact bumpUp_k _ _ | exact Int.le_refl _)
  | exact bumpUp_k _ _ | exact Int.le_refl _
  | (simp at *))

theorem quickDigits_k (eps : F64) (fuel : Nat) : ∀ (ilim : Int) (i : Nat) (u : F64) (s : List Nat)
    (k : Int) (r : List Nat × Int), quickDigits eps fuel ilim i u s k = some r → k ≤ r.2 := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ h; simp [quickDigits] at h
  | succ n ih =>
    intro ilim i u s k r h
    unfold quickDigits at h
    simp only at h
    repeat' split at h
    all_goals first | exact ih _ _ _ _ _ _ h | kfin

theorem smallIntDigits_k (ds : F64) (ilim : Int) (fuel : Nat) : ∀ (i : Nat) (u : F64) (s : List Nat)
    (k : Int), k ≤ (smallIntDigits ds ilim fuel i u s k).2 := by
  induction fuel with
  | zero => intro _ _ _ _; simp [smallIntDigits]
  | succ n ih =>
    intro i u s k
    unfold smallIntDigits
    simp only
    repeat' split
    all_goals first | exact ih _ _ _ _ | kfin

theorem fixedDigits_k (S : Bigint) (ilim : Int) (fuel : Nat) : ∀ (i : Nat) (b : Bigint) (s : List Nat)
    (k : Int) (r : List Nat × Int), fixedDigits S ilim fuel i b s k = some r → k ≤ r.2 := by
  induction fuel with
  | zero => intro _ _ _ _ _ h; simp [fixedDigits] at h
  | succ n ih =>
    intro i b s k r h
    unfold fixedDigits at h
    simp only at h
    repeat' split at h
    all_goals first | exact ih _ _ _ _ _ h | kfin

theorem dtoaQuick_k (u0 : F64) (k0 ilim0 ilim1 nd : Int) (kc : Bool) (hk : 0 ≤ k0)
    (hil : 1 ≤ ilim0) (hkc : kc = true → 1 ≤ k0 ∧ 1 ≤ ilim1) (r : List Nat × Int)
    (h : dtoaQuick u0 k0 ilim0 ilim1 nd kc = some r) : 0 ≤ r.2 := by
  unfold dtoaQuick at h
  simp only at h
  generalize quickScale u0 k0 = qs at h
  by_cases c : (kc && F64.lt qs.1 d1 && decide (0 < ilim0)) = true
  · simp only [c, ↓reduceIte] at h
    have hkc' := hkc (by simp at c; exact c.1.1)
    have h1 : ¬ ilim1 ≤ 0 := by omega
    simp only [h1, ↓reduceIte] at h
    have h2 : (ilim1 == 0) = false := by simp; omega
    rw [h2] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have := quickDigits_k _ _ _ _ _ _ _ _ h
    omega
  · simp only [c, Bool.false_eq_true, ↓reduceIte] at h
    have h2 : (ilim0 == 0) = false := by simp; omega
    rw [h2] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have := quickDigits_k _ _ _ _ _ _ _ _ h
    omega

theorem dtoaBig_k (u : F64) (b0 : Bigint) (be : Int) (bbits : Nat) (denorm kc : Bool)
    (b20 s20 : Int) (b5 s5 : Nat) (k0 ilim0 ilim1 nd : Int) (hk : 0 ≤ k0)
    (hil : 1 ≤ ilim0) (hkc : kc = true → 1 ≤ k0 ∧ 1 ≤ ilim1) (r : List Nat × Int)
    (h : dtoaBig u 3 b0 be bbits denorm kc b20 s20 b5 s5 k0 ilim0 ilim1 nd = some r) : 0 ≤ r.2 := by
  unfold dtoaBig at h
  simp only [show ((3 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte, Bool.false_and] at h
  generalize hC : (kc && decide (cmp _ _ < 0)) = C at h
  cases C
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    have hn : ¬ (decide (ilim0 ≤ 0) && (3 == 3)) = true := by simp; omega
    simp only [hn] at h
    have := fixedDigits_k _ _ _ _ _ _ _ _ h
    omega
  · simp only [↓reduceIte] at h
    have hk' := hkc (by simp at hC; exact hC.1)
    have hn : ¬ (decide (ilim1 ≤ 0) && (3 == 3)) = true := by simp; omega
    simp only [hn] at h
    have := fixedDigits_k _ _ _ _ _ _ _ _ h
    omega

theorem abs_facts {x : F64} (hx : x.isFinite = true) :
    x.abs.sign = false ∧ x.abs.isFinite = true ∧ x.abs.toRat = Rat.abs x.toRat := by
  obtain ⟨h1, h2, h3⟩ := abs_fields x
  have hf : x.abs.isFinite = true := by rw [isFinite_eq, h2]; exact (isFinite_eq x).1 hx
  refine ⟨h1, hf, ?_⟩
  have hm : x.abs.mant = x.mant := by unfold F64.mant; rw [h2, h3]
  have hl : x.abs.lsbExp = x.lsbExp := by unfold F64.lsbExp; rw [h2]
  rw [toRat_of_finite hf, toRat_of_finite hx, h1, hm, hl]
  have := mantVal_nonneg x
  cases x.sign
  · simp [abs_of_nonneg this]
  · simp only [↓reduceIte, abs_neg, abs_of_nonneg this, Bool.false_eq_true]

theorem bexp_ge_of_one_le {u : F64} (hs : u.sign = false) (hf : u.isFinite = true)
    (h1 : 1 ≤ u.toRat) : 1023 ≤ u.bexp := by
  by_cases hb : 1023 ≤ u.bexp
  · exact hb
  exfalso
  rw [toRat_of_finite hf, hs] at h1
  simp only [Bool.false_eq_true, ↓reduceIte] at h1
  have hl : u.lsbExp ≤ -53 := by unfold F64.lsbExp; omega
  have hm := mant_lt u
  have a1 : pw u.lsbExp ≤ pw (-53) := pw_le hl
  have a2 : (u.mant : Rat) * pw u.lsbExp ≤ (u.mant : Rat) * pw (-53) :=
    Rat.mul_le_mul_of_nonneg_left a1 Rat.natCast_nonneg
  have a3 : (u.mant : Rat) < ((2 ^ 53 : Nat) : Rat) := Rat.natCast_lt_natCast.2 hm
  have a4 : ((2 ^ 53 : Nat) : Rat) * pw (-53) = 1 := by
    rw [pw_neg, ← pw_natCast]; exact pw_mul_inv _
  have a5 : (u.mant : Rat) * pw (-53) < ((2 ^ 53 : Nat) : Rat) * pw (-53) :=
    Rat.mul_lt_mul_of_pos_right a3 (pw_pos _)
  grind

theorem i0_eq {u : F64} (hs : u.sign = false) :
    ((word0 u / 2 ^ 20) &&& (Exp_mask / 2 ^ 20)) = u.bexp := by
  obtain ⟨h1, _, h3⟩ := word_parts u
  simp only [hs, Bool.false_eq_true, ↓reduceIte] at h1
  have hb := bexp_lt u
  have e : Exp_mask / 2 ^ 20 = 2 ^ 11 - 1 := by decide
  rw [e, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem d2_facts {u : F64} (_hs : u.sign = false) :
    (mkWords ((word0 u &&& Frac_mask) ||| Exp_1) (word1 u)).isFinite = true ∧
    1 ≤ (mkWords ((word0 u &&& Frac_mask) ||| Exp_1) (word1 u)).toRat ∧
    (mkWords ((word0 u &&& Frac_mask) ||| Exp_1) (word1 u)).toRat < 2 := by
  obtain ⟨_, h2, h3⟩ := word_parts u
  have hF := frac_word u
  have hor : u.frac / 2 ^ 32 ||| Exp_1 = 2 ^ 20 * 1023 + u.frac / 2 ^ 32 := by
    rw [show Exp_1 = 2 ^ 20 * 1023 from rfl, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt h3 1023]
  have hfl := frac_lt u
  have hbits : (mkWords ((word0 u &&& Frac_mask) ||| Exp_1) (word1 u)).bits = 1023 * 2 ^ 52 + u.frac := by
    unfold mkWords; rw [hF, hor, h2, bits_ofBits]; omega
  generalize mkWords ((word0 u &&& Frac_mask) ||| Exp_1) (word1 u) = d at hbits ⊢
  have e1 : d.sign = false := by unfold F64.sign; rw [hbits]; simp; omega
  have e2 : d.bexp = 1023 := by unfold F64.bexp; rw [hbits]; omega
  have e3 : d.frac = u.frac := by show d.bits % 2 ^ 52 = u.frac; rw [hbits]; omega
  have hf : d.isFinite = true := by rw [isFinite_eq, e2]; omega
  have hm : d.mant = 2 ^ 52 + u.frac := by unfold F64.mant; rw [e2, e3]; simp
  have hl : d.lsbExp = -52 := by unfold F64.lsbExp; rw [e2]; rfl
  rw [toRat_of_finite hf, e1, hm, hl]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have a4 : ((2 ^ 52 : Nat) : Rat) * pw (-52) = 1 := by
    rw [pw_neg, ← pw_natCast]; exact pw_mul_inv _
  have a1 : ((2 ^ 52 : Nat) : Rat) ≤ ((2 ^ 52 + u.frac : Nat) : Rat) := Rat.natCast_le_natCast.2 (by omega)
  have a2 : ((2 ^ 52 + u.frac : Nat) : Rat) < ((2 ^ 52 + 2 ^ 52 : Nat) : Rat) := Rat.natCast_lt_natCast.2 (by omega)
  have a3 : ((2 ^ 52 + 2 ^ 52 : Nat) : Rat) = ((2 ^ 52 : Nat) : Rat) + ((2 ^ 52 : Nat) : Rat) := Rat.natCast_add _ _
  have hp := pw_pos (-52)
  refine ⟨hf, ?_, ?_⟩
  · have := Rat.mul_le_mul_of_nonneg_right a1 (Rat.le_of_lt hp); grind
  · have := Rat.mul_lt_mul_of_pos_right a2 hp; grind

end Dk

open Dk in
theorem fixedKeeps_core (x : F64) (nd : Int) (hx : x.isFinite = true) (h1 : 1 ≤ Rat.abs x.toRat)
    (hn0 : 0 ≤ nd) (hn1 : nd ≤ 2147483647) (out : DtoaOut) (h : _Py_dg_dtoa x 3 nd = some out) :
    1 ≤ out.decpt := by
  obtain ⟨us, uf, uv⟩ := abs_facts hx
  rw [← uv] at h1
  have hb := bexp_ge_of_one_le us uf h1
  unfold _Py_dg_dtoa at h
  have hne : (x.abs.bexp != 0) = true := by simp; omega
  have hexp : (word0 x.abs &&& Exp_mask == Exp_mask) = false := by
    rw [exp_word us]; have := (isFinite_eq _).1 uf; simp [Exp_mask]; omega
  have hz : x.abs.isZero = false := by
    cases hz : x.abs.isZero
    · rfl
    · rw [isZero_eq] at hz; omega
  simp only [sign_word, clear_sign, i0_eq us, hne, hexp, hz, ↓reduceIte, Bool.false_eq_true,
    show ((3 : Nat) == 2) = false from rfl, show ((3 : Nat) == 3) = true from rfl] at h
  generalize hds : F64.add (F64.add (F64.mul (F64.sub (mkWords _ _) _) _) _) (F64.mul _ _) = ds at h
  obtain ⟨d2f, d2a, d2b⟩ := d2_facts us
  have hdb := ds_bound d2f d2a d2b (i := (x.abs.bexp : Int) - Bias) (by unfold Bias; omega)
    (by have := (isFinite_eq _).1 uf; have := bexp_lt x.abs; unfold Bias; omega)
  simp only [cC1, cC2, cC3, c15] at hdb
  rw [hds] at hdb
  obtain ⟨dsf, dsl, dsu⟩ := hdb
  have hlt : F64.lt ds d0 = false := by
    rw [lt_of_finite dsf d0_isFinite, d0_toRat]; simp; exact Rat.not_lt.2 dsl
  have htr := truncInt_of_nonneg (hasVal_self dsf) dsl
  simp only [hlt, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
  generalize ds.truncInt = k0 at h htr
  have hk0 : 0 ≤ k0 ∧ k0 ≤ 309 := by
    rw [htr]; constructor
    · exact Rat.le_floor_iff.2 (by simpa using dsl)
    · have := Rat.floor_le ds.toRat
      have : ((ds.toRat.floor : Int) : Rat) ≤ ((309 : Int) : Rat) := by simp; grind
      exact Rat.intCast_le_intCast.1 this
  obtain ⟨k, kc, hK, hk1, hk2, hk3⟩ : ∃ k kc,
      (if 0 ≤ k0 && k0 ≤ Ten_pmax then (if F64.lt x.abs (tens k0.toNat) then k0 - 1 else k0, false)
        else (k0, true) : Int × Bool) = (k, kc) ∧ 0 ≤ k ∧ k ≤ 309 ∧ (kc = true → 23 ≤ k) := by
    by_cases hc : (0 ≤ k0 && k0 ≤ Ten_pmax) = true
    · rw [if_pos hc]
      by_cases hl : F64.lt x.abs (tens k0.toNat) = true
      · rw [if_pos hl]
        refine ⟨_, _, rfl, ?_, by omega, by simp⟩
        by_cases e : k0 = 0
        · subst e
          exfalso
          have h10 : (tens (0 : Int).toNat).isFinite = true ∧ (tens (0 : Int).toNat).toRat = 1 := by
            unfold tens; decide +kernel
          rw [lt_of_finite uf h10.1, h10.2] at hl
          simp at hl
          exact absurd h1 (Rat.not_le.2 hl)
        · omega
      · rw [if_neg hl]
        exact ⟨_, _, rfl, by omega, by omega, by simp⟩
    · rw [if_neg hc]
      have hc' : 22 < k0 := by
        unfold Ten_pmax at hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; omega
      exact ⟨k0, true, rfl, by omega, by omega, fun _ => by omega⟩
  rw [hK] at h
  simp only at h
  have hL := (mode3NoWrap_proven nd k (by omega) (by omega) (by omega) (by omega)).1
  have hcl : 0 ≤ clampNdigits nd ∧ clampNdigits nd ≤ precisionMax := by
    unfold clampNdigits precisionMax
    split
    · omega
    · split <;> omega
  generalize clampNdigits nd = n at hL hcl
  rw [hL] at h
  simp only at h
  generalize Binary64.d2b x.abs = D at h
  obtain ⟨b, be, bbits⟩ := D
  simp only at h
  have e1 : (decide (0 ≤ n + k + 1)) = true := by simp; omega
  have e2 : (decide (n < 0)) = false := by simp; omega
  simp only [hk1, e1, e2, ↓reduceIte, Bool.true_and, Bool.false_and, Bool.false_eq_true] at h
  have hkc : kc = true → 1 ≤ k ∧ 1 ≤ n + k := fun hc => by have := hk3 hc; omega
  repeat' split at h
  all_goals first
    | (simp at h; done)
    | (simp only [Option.some.injEq] at h; subst h; try simp only
       first
        | (have := fun hil => dtoaQuick_k _ _ _ _ _ _ hk1 hil hkc _ ‹dtoaQuick _ _ _ _ _ _ = some _›
           have := this (by omega); omega)
        | (have := smallIntDigits_k (tens k.toNat) (n + k + 1) 40 1 x.abs [] k; omega)
        | (have := fun hil => dtoaBig_k _ _ _ _ _ _ _ _ _ _ _ _ _ _ hk1 hil hkc _
             ‹dtoaBig _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = some _›
           have := this (by omega); omega))
    | trace_state

/-- In mode 3, for `|x| >= 1` and every `int` `ndigits >= 0`, every result the model returns
has its decimal point to the right of the first digit. Partial: it says nothing when the
model runs out of fuel, so the registry entry stays open. -/
theorem dtoaFixedKeepsIntegerPart_partial : DtoaFixedKeepsIntegerPart := by
  intro x nd hx h1 hn0 hn1
  cases h : _Py_dg_dtoa x 3 nd with
  | none => rfl
  | some out =>
    have := fixedKeeps_core x nd hx h1 hn0 hn1 out h
    simp [this]

end PyLean.Binary64
