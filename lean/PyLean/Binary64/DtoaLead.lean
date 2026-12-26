import PyLean.Binary64.DtoaSig

/-!
The leading digit and `decpt` of what mode 3 of `_Py_dg_dtoa` returns (dtoa.c:2197-2814 with
`mode = 3`, and mode 7, the same without the quick path), for every finite `x` and every C
`int` `ndigits`, including `|x| < 1` and `ndigits < 0`, where the integer part is not kept.

* `LeadR c r`: a digit run at `10 ** -c` is the fcvt `no_digits` exit (`k = -1 - c`, so
  `decpt = -c`), or its leading digit is not `0` (`10 ** k <= value < 10 ** (k + 1)`).
* `quick3_lead`: the floating-point quick path (dtoa.c:2401-2497), through `tail_val`,
  `quickDigits_shape` and `sig_of` (the `k` of the float test `u < 1` of :2434 may be one off).
* `dtoaBig3_struct`, `bigPath3_lead`: the small-integer loop (:2501-2541) and the bignum path
  (:2543-2787) with the `k_check` fix-up of :2631-2642 and the fcvt exits of :2645-2663.
* `mode3_lead`, `DtoaMode3AllNdigits`, `DtoaMode7AllNdigits`, `DtoaFixedCorrect`.
-/

namespace PyLean.Binary64
open F64 Bigint

namespace DLead

open DF DSig

/-- What a mode 3 digit run at `10 ** -c` ends in: no digits and `k = -1 - c` (the
`no_digits` exit, `decpt = -c`), or digits with a nonzero leading one. -/
def LeadR (c : Int) (r : List Nat × Int) : Prop :=
  (r.1 = [] ∧ r.2 = -1 - c) ∨ ((10 : Rat) ^ r.2 ≤ outVal r ∧ outVal r < (10 : Rat) ^ (r.2 + 1))

theorem lead_nil (c : Int) : LeadR c ([], -1 - c) := Or.inl ⟨rfl, rfl⟩

theorem lead_one (c j : Int) : LeadR c ([49], j) := by
  right
  have e := outVal_one (j - 1)
  rw [show j - 1 + 1 = j by omega, Rat.intCast_one, Rat.one_mul] at e
  rw [e, t10_add j 1, t10_one]
  have := t10_pos j
  constructor
  · exact Rat.le_refl
  · grind

theorem lead_of_sig {Y : Rat} {n : Int} {c : Int} {r : List Nat × Int} (h : Sig Y n r) : LeadR c r :=
  Or.inr ⟨h.2.2.2.1, h.2.2.2.2.1⟩

/-- A run in shape at the exact decimal exponent `kk` of `Y` (`10 ** kk <= Y`), with
`n = c + kk + 1 >= 1` digits asked, whose value is the half-even rounding of `Y` at `10 ** -c`. -/
theorem lead_shape {Y : Rat} {c kk n M : Int} {r : List Nat × Int} (hd : AllDig r.1)
    (hsh : Shape kk n r) (hn : 1 ≤ n) (hnc : n = c + kk + 1)
    (hv : outVal r = (M : Rat) * (10 : Rat) ^ (-c)) (hM : IsRoundHalfEven (Y * (10 : Rat) ^ c) M)
    (hY : (10 : Rat) ^ kk ≤ Y) : LeadR c r := by
  have hY' : (10 : Rat) ^ (n - 1) ≤ Y * (10 : Rat) ^ c := by
    have := Rat.mul_le_mul_of_nonneg_right hY (Rat.le_of_lt (t10_pos c))
    rw [← t10_add, show kk + c = n - 1 by omega] at this
    exact this
  have hm := m_lower hn hY' hM
  obtain ⟨-, -, a, b⟩ := sig_fin hn hd hsh (by rw [hv]; congr 2; omega) hm
  exact Or.inr ⟨a, b⟩

open DQR DQ in
/-- The floating-point quick path of mode 3 (dtoa.c:2401-2497, `ilim = ndigits + k + 1`,
`ilim1 = ilim - 1`): what it returns has a nonzero leading digit, or is the `no_digits` exit. -/
theorem quick3_lead (x : F64) (hx : x.isFinite = true) (hs : x.sign = false) (hz : x.isZero = false)
    (nd k : Int) (kc : Bool)
    (hK : D2.kOf x (D2.tripOf x (d2b x).2.1 (d2b x).2.2).1 (D2.tripOf x (d2b x).2.1 (d2b x).2.2).2.1 = (k, kc))
    (hil0 : 0 ≤ nd + k + 1) (hil14 : nd + k + 1 ≤ 14) (r : List Nat × Int)
    (h : dtoaQuick x k (nd + k + 1) (nd + k) nd kc = some r) : LeadR nd r := by
  have hlowp := D2.pw_le_toRat hx hs hz
  have x0 : 0 < x.toRat := Rat.not_le.1 fun hc => absurd (Rat.le_trans hlowp hc) (Rat.not_le.2 (pw_pos _))
  have hx0 := Rat.le_of_lt x0
  have hm := DQ.k_margin hx hs hz
  have hlow := DQR.k_low hx hs hz
  have hq10 := DQ.qs_lt10 hx hs hz
  obtain ⟨kb1, kb2, hkns⟩ := k_bounds hx hs hz
  rw [hK] at hm hlow hq10 kb1 kb2 hkns
  simp only at hm hlow hq10 kb1 kb2 hkns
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
  have hpk : 0 < (10 : Rat) ^ (-k) := t10_pos (-k)
  obtain ⟨qf, qp, qiv, qie2, qie8⟩ := qs_iv hx x0 hk0 h308 (Rat.le_of_lt hT) hlow
  unfold dtoaQuick at h
  generalize quickScale x k = Q at qf qp qiv qie2 qie8 hq10 h
  obtain ⟨u1, ie1⟩ := Q
  simp only at qf qp qiv qie2 qie8 hq10 h
  obtain ⟨-, -, hu10⟩ := hq10
  have hRq : r1 ^ (2 * (ie1 + 1) - 3) ≤ Rq := rp_mono (by omega)
  by_cases hc : (kc && F64.lt u1 d1 && decide (0 < nd + k + 1)) = true
  · -- the `k_check` step ran: `k - 1`, `u * 10`, `ilim1 = nd + k` digits
    rw [if_pos hc] at h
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
    rw [← t10_neg_split] at m3
    have m3' := iv_mono m3 (show 1 + (2 * ie1 - 3 + 0) ≤ 2 * (ie1 + 1) - 3 by omega) (Rat.le_of_lt m2)
      (Rat.mul_nonneg hx0 (Rat.le_of_lt (t10_pos _)))
    have hn0 : (nd + k == 0) = false := by simp; omega
    have h' := h
    simp only [hn0, Bool.false_eq_true, ↓reduceIte] at h'
    obtain ⟨d1', M, d2', d3'⟩ := tail_val x nd _ (ie1 + 1) (nd + k) (k - 1) r m1 m2 u2lt hx0 m3'
      (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => absurd h (by omega))
      (by simp only [hn0, Bool.false_eq_true, ↓reduceIte]; exact h')
    have hsh := quickDigits_shape _ _ (nd + k) 1 _ [] (k - 1) r h' rfl (by omega)
    refine lead_of_sig (sig_of (show 1 ≤ nd + k by omega) (by omega) d1' hsh
      (by rw [d2']; congr 2; omega) (by rw [show nd + k - 1 - (k - 1) = nd by omega]; exact d3') ?_)
    have c1 : 1 ≤ x.toRat * (10 : Rat) ^ (-(k - 1)) := by
      have := Rat.mul_le_mul_of_nonneg_right kb1 (Rat.le_of_lt (t10_pos (-(k - 1))))
      rw [← t10_add, show (k - 1) + -(k - 1) = 0 by omega] at this
      exact this
    have c2 : x.toRat * (10 : Rat) ^ (-(k - 1)) ≤ 10 * Rq := by
      have a1 := m3'.1
      have a2 := Rat.mul_le_mul_of_nonneg_left hRq (Rat.le_of_lt m2)
      have a3 := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt u2lt) (Rat.le_of_lt (rp_pos 15))
      unfold Rq at *
      grind
    by_cases c3 : x.toRat * (10 : Rat) ^ (-(k - 1)) < 10
    · exact Or.inl ⟨c1, c3⟩
    · exact Or.inr (Or.inl ⟨Rat.not_lt.1 c3, c2⟩)
  · rw [if_neg hc] at h
    simp only at h
    by_cases hz0 : nd + k + 1 = 0
    · -- `one_digit` / `no_digits` (dtoa.c:2444-2452)
      have hb : (nd + k + 1 == 0) = true := by simp [hz0]
      simp only [hb, ↓reduceIte] at h
      split at h
      · cases h; exact lead_one _ _
      · split at h
        · cases h; exact lead_nil _
        · cases h
    have hn0 : (nd + k + 1 == 0) = false := by simp; omega
    have h' := h
    simp only [hn0, Bool.false_eq_true, ↓reduceIte] at h'
    obtain ⟨d1', M, d2', d3'⟩ := tail_val x nd u1 ie1 (nd + k + 1) k r qf qp hu10 hx0 qiv qie2 (by omega)
      rfl hil0 hil14 (fun h => absurd h hz0)
      (by simp only [hn0, Bool.false_eq_true, ↓reduceIte]; exact h')
    have hsh := quickDigits_shape _ _ (nd + k + 1) 1 _ [] k r h' rfl (by omega)
    refine lead_of_sig (sig_of (show 1 ≤ nd + k + 1 by omega) hil14 d1' hsh
      (by rw [d2']; congr 2; omega) (by rw [show nd + k + 1 - 1 - k = nd by omega]; exact d3') ?_)
    cases hkc : kc
    · have c1 : 1 ≤ x.toRat * (10 : Rat) ^ (-k) := by
        have := Rat.mul_le_mul_of_nonneg_right (kb2 hkc) (Rat.le_of_lt hpk)
        rw [← t10_add, show k + -k = 0 by omega] at this
        exact this
      exact Or.inl ⟨c1, hT⟩
    · rw [hkc] at hc
      have hge : 1 ≤ u1.toRat := by
        apply Rat.not_lt.1; intro hl
        apply hc
        simp only [Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨?_, by omega⟩
        rw [lt_of_finite qf d1_hasVal.1, d1_hasVal.2]; simpa using hl
      have hRq' : r1 ^ (2 * ie1 - 3) ≤ Rq := rp_mono (by omega)
      have c1 : 1 ≤ x.toRat * (10 : Rat) ^ (-k) * Rq := by
        have a1 := qiv.2
        have a2 := Rat.mul_le_mul_of_nonneg_left hRq' (Rat.mul_nonneg hx0 (Rat.le_of_lt hpk))
        grind
      by_cases c3 : 1 ≤ x.toRat * (10 : Rat) ^ (-k)
      · exact Or.inl ⟨c3, hT⟩
      · exact Or.inr (Or.inr ⟨c1, Rat.not_le.1 c3⟩)

open Dt D2 in
/-- The multiple-precision path in mode 3 (dtoa.c:2543-2787, `leftright == 0`), for every
`ilim`: what it returns is the fcvt `no_digits` exit (dtoa.c:2645-2650, `k = -1 - ndigits`), the
single digit `1` (`one_digit`, :2659-2662), or a digit run in shape at `(k0, ilim0)` (with
`X = b / S >= 1` when `k_check` ran) or at `(k0 - 1, ilim1)` after the fix-up of :2631-2642. -/
theorem dtoaBig3_struct (u : F64) (b0 : Bigint) (be : Int) (bbits : Nat) (denorm kc : Bool)
    (b20 s20 : Int) (b5 s5 : Nat) (k0 ilim0 ilim1 nd : Int) (hb0 : Normal b0)
    (hb20 : 0 ≤ b20) (hs20 : 0 ≤ s20) (hs20' : s20 ≤ 1200) (hs5 : s5 ≤ 1000) (hb5 : b5 < 1024)
    (hlt : ((b0.val * 5 ^ b5 : Nat) : Rat) * pw (b20 - s20) < 10 * ((5 ^ s5 : Nat) : Rat))
    (r : List Nat × Int) :
    dtoaBig u 3 b0 be bbits denorm kc b20 s20 b5 s5 k0 ilim0 ilim1 nd = some r →
    (r.1 = [] ∧ r.2 = -1 - nd) ∨ (∃ j, r = ([49], j)) ∨
    ∃ kk ilim, Shape kk ilim r ∧ 1 ≤ ilim ∧
      ((kk = k0 ∧ ilim = ilim0 ∧ (kc = true → 1 ≤ bigX b0 b5 s5 b20 s20)) ∨ (kk = k0 - 1 ∧ ilim = ilim1)) := by
  have hm0 : ((3 : Nat) == 0) = false := rfl
  unfold dtoaBig bigX
  simp only [hm0, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
  have e5 : (if 0 < b5 then (pow5mult b0 b5, i2b 1) else (b0, i2b 1)) =
      ((if 0 < b5 then pow5mult b0 b5 else b0), i2b 1) := by split <;> rfl
  rw [e5]
  simp only
  have hb1n : Normal (if 0 < b5 then pow5mult b0 b5 else b0) := by
    split
    · exact pow5mult_normal hb0 hb5
    · exact hb0
  have hb1v : (if 0 < b5 then pow5mult b0 b5 else b0).val = b0.val * 5 ^ b5 := by
    split
    · exact pow5multValue_proven _ _ hb5
    · rename_i h; rw [show b5 = 0 by omega]; simp
  have hb1p : 0 < b0.val → 0 < (if 0 < b5 then pow5mult b0 b5 else b0).val := fun h => by
    rw [hb1v]; exact Nat.mul_pos h (Nat.pow_pos (by decide))
  generalize (if 0 < b5 then pow5mult b0 b5 else b0) = b1 at hb1n hb1v hb1p ⊢
  rw [← hb1v] at hlt ⊢
  clear hb1v hb0
  have hT : ∀ T : Int × Int × Int,
      (if (decide (0 < b20) && decide (0 < s20)) = true then
        (b20 - min b20 s20, b20 - min b20 s20, s20 - min b20 s20) else (b20, b20, s20)) = T →
      0 ≤ T.1 ∧ 0 ≤ T.2.2 ∧ T.1 - T.2.2 = b20 - s20 ∧ T.2.2 ≤ s20 := by
    intro T hT; subst hT; split <;> simp <;> omega
  generalize hTT : (if (decide (0 < b20) && decide (0 < s20)) = true then
        (b20 - min b20 s20, b20 - min b20 s20, s20 - min b20 s20) else (b20, b20, s20)) = T
  obtain ⟨hb23, hs23, hd23, hs23le⟩ := hT T hTT
  obtain ⟨b23, m21, s23⟩ := T
  simp only at hb23 hs23 hd23 hs23le ⊢
  obtain ⟨hS1n, h27, h28, hS1v⟩ := S_norm s5 (by omega) s23 hs23
  generalize (if 0 < s23 + (dshift (if 0 < s5 then pow5mult (i2b 1) s5 else i2b 1) s23 : Int)
      then lshift (if 0 < s5 then pow5mult (i2b 1) s5 else i2b 1)
        (s23 + (dshift (if 0 < s5 then pow5mult (i2b 1) s5 else i2b 1) s23 : Int)).toNat
      else (if 0 < s5 then pow5mult (i2b 1) s5 else i2b 1)) = S1 at hS1n h27 h28 hS1v ⊢
  have hD32 := (dshiftSpec_proven (if 0 < s5 then pow5mult (i2b 1) s5 else i2b 1) s23).1
  generalize dshift (if 0 < s5 then pow5mult (i2b 1) s5 else i2b 1) s23 = D at hS1v hD32 ⊢
  have hb2n : Normal (if 0 < b23 + (D : Int) then lshift b1 (b23 + (D : Int)).toNat else b1) := by
    split
    · exact lshift_normal hb1n _
    · exact hb1n
  have hb2v : (if 0 < b23 + (D : Int) then lshift b1 (b23 + (D : Int)).toNat else b1).val =
      b1.val * 2 ^ (b23 + (D : Int)).toNat := by
    split
    · exact lshiftValue_proven _ _ hb1n.limbs
    · rename_i h; rw [show (b23 + (D : Int)).toNat = 0 by omega]; simp
  generalize (if 0 < b23 + (D : Int) then lshift b1 (b23 + (D : Int)).toNat else b1) = b2 at hb2n hb2v ⊢
  have hb2p : 0 < b0.val → 0 < b2.val := fun h => by
    rw [hb2v]; exact Nat.mul_pos (hb1p h) (Nat.two_pow_pos _)
  have hSpos : 0 < S1.val := by rw [hS1v]; exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.two_pow_pos _)
  -- `b2 / S1 = X`
  have hX : (b2.val : Rat) / (S1.val : Rat) = (b1.val : Rat) * pw (b20 - s20) / ((5 ^ s5 : Nat) : Rat) := by
    rw [hb2v, hS1v]
    have e1 : ((b1.val * 2 ^ (b23 + (D : Int)).toNat : Nat) : Rat) =
        (b1.val : Rat) * pw (b20 - s20) * pw ((s23 + (D : Int)).toNat : Int) := by
      rw [Rat.natCast_mul, ← pw_natCast, Rat.mul_assoc, ← pw_add]
      congr 2; omega
    have e2 : ((5 ^ s5 * 2 ^ (s23 + (D : Int)).toNat : Nat) : Rat) =
        ((5 ^ s5 : Nat) : Rat) * pw ((s23 + (D : Int)).toNat : Int) := by
      rw [pw_natCast]; push_cast; rfl
    rw [e1, e2]
    have hp := pw_pos ((s23 + (D : Int)).toNat : Int)
    have hpne : pw ((s23 + (D : Int)).toNat : Int) ≠ 0 := Rat.ne_of_gt hp
    rw [Rat.div_def, Rat.div_def, Rat.inv_mul_rev]
    grind
  have hlt2 : b2.val < 10 * S1.val := by
    rw [hb2v, hS1v]
    have e1 : ((b1.val * 2 ^ (b23 + (D : Int)).toNat : Nat) : Rat) =
        (b1.val : Rat) * pw (b20 - s20) * pw ((s23 + (D : Int)).toNat : Int) := by
      rw [Rat.natCast_mul, ← pw_natCast, Rat.mul_assoc, ← pw_add]
      congr 2; omega
    have e2 : ((10 * (5 ^ s5 * 2 ^ (s23 + (D : Int)).toNat) : Nat) : Rat) =
        10 * ((5 ^ s5 : Nat) : Rat) * pw ((s23 + (D : Int)).toNat : Int) := by
      rw [pw_natCast]; push_cast; rw [Rat.mul_assoc]
    have := Rat.mul_lt_mul_of_pos_right hlt (pw_pos ((s23 + (D : Int)).toNat : Int))
    rw [← e1, ← e2] at this
    exact Rat.natCast_lt_natCast.1 this
  rw [← hX]
  have hSq : (0 : Rat) < (S1.val : Rat) := by exact_mod_cast hSpos
  have hSne : (S1.val : Rat) ≠ 0 := Rat.ne_of_gt hSq
  -- the `k_check` fix-up
  have hQ : ∀ Q : Bigint × Bigint × Int × Int,
      (if (kc && decide (cmp b2 S1 < 0)) = true then (multadd b2 10 0, i2b 1, k0 - 1, ilim1)
        else (b2, i2b 1, k0, ilim0)) = Q →
      Normal Q.1 ∧ Q.1.val < 10 * S1.val ∧
      ((Q.2.2.1 = k0 ∧ Q.2.2.2 = ilim0 ∧ Q.1.val = b2.val ∧ (kc = true → S1.val ≤ b2.val)) ∨
        (Q.2.2.1 = k0 - 1 ∧ Q.2.2.2 = ilim1 ∧ Q.1.val = b2.val * 10 ∧ kc = true ∧ b2.val < S1.val)) := by
    intro Q hQ; subst hQ
    split
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have := ((cmpSpec_proven b2 S1 hb2n hS1n).1).1 h.2
      refine ⟨multadd_normal hb2n (by decide) (by decide), by rw [multadd_val]; omega,
        Or.inr ⟨rfl, rfl, by rw [multadd_val]; omega, h.1, this⟩⟩
    · rename_i h
      refine ⟨hb2n, hlt2, Or.inl ⟨rfl, rfl, rfl, fun hk => ?_⟩⟩
      apply Nat.not_lt.1; intro hc
      apply h
      simp only [hk, Bool.true_and, decide_eq_true_eq]
      obtain ⟨c1, c2, c3⟩ := cmpSpec_proven b2 S1 hb2n hS1n
      rcases Int.lt_trichotomy (cmp b2 S1) 0 with h1 | h1 | h1
      · exact h1
      · have := c2.1 h1; omega
      · have := c3.1 h1; omega
  generalize hQQ : (if (kc && decide (cmp b2 S1 < 0)) = true then (multadd b2 10 0, i2b 1, k0 - 1, ilim1)
        else (b2, i2b 1, k0, ilim0)) = Q
  obtain ⟨qn, qv, qc⟩ := hQ Q hQQ
  obtain ⟨b3, mh, k, ilim⟩ := Q
  simp only at qn qv qc ⊢
  by_cases hneg : ilim ≤ 0
  · -- the fcvt exits, dtoa.c:2645-2663
    simp only [hneg, decide_true, show ((3 : Nat) == 3) = true from rfl, Bool.and_self, ↓reduceIte]
    intro h
    by_cases hl : ilim < 0
    · simp only [hl, ↓reduceIte, Option.some.injEq] at h; subst h; exact Or.inl ⟨rfl, rfl⟩
    · by_cases hc : cmp b3 (multadd S1 5 0) ≤ 0
      · simp only [hl, hc, ↓reduceIte, Option.some.injEq] at h; subst h; exact Or.inl ⟨rfl, rfl⟩
      · simp only [hl, hc, ↓reduceIte, Option.some.injEq] at h; subst h; exact Or.inr (Or.inl ⟨_, rfl⟩)
  simp only [hneg, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  intro h
  have hsh := fixedDigits_shape S1 ilim 1300 1 b3 [] k r h rfl (by omega)
  refine Or.inr (Or.inr ⟨k, ilim, hsh, by omega, ?_⟩)
  rcases qc with ⟨h1, h2, -, h4⟩ | ⟨h1, h2, -, -, -⟩
  · refine Or.inl ⟨h1, h2, fun hk => ?_⟩
    have := h4 hk
    rw [D2.le_div' hSq, Rat.one_mul]; exact_mod_cast this
  · exact Or.inr ⟨h1, h2⟩

theorem fin_inj' {r s : List Nat × Int} {sg : Bool}
    (h : ({ digits := r.1.reverse, decpt := r.2 + 1, sign := sg } : DtoaOut) =
      { digits := s.1.reverse, decpt := s.2 + 1, sign := sg }) : r = s := by
  obtain ⟨r1, r2⟩ := r
  obtain ⟨s1, s2⟩ := s
  simp only [DtoaOut.mk.injEq, List.reverse_inj] at h
  obtain ⟨h1, h2, -⟩ := h
  subst h1
  congr 1; omega

open D2 Dt in
/-- The small-integer and multiple-precision paths of mode 3 (dtoa.c:2501-2787, through
`bigPathV`, with mode 3's `ilim = c + k + 1`, `ilim1 = c + k`): a result whose value is the
half-even rounding at `10 ** -c` has a nonzero leading digit, or is the `no_digits` exit. -/
theorem bigPath3_lead (x : F64) (_uf : x.isFinite = true) (b : Bigint) (be : Int) (bbits : Nat)
    (denorm kc : Bool) (i1 k : Int) (hDn : Normal b)
    (hxv : x.toRat = (b.val : Rat) * pw be) (hK : x.toRat < (10 : Rat) ^ (k + 1))
    (kb1 : (10 : Rat) ^ (k - 1) ≤ x.toRat) (kb2 : kc = false → (10 : Rat) ^ k ≤ x.toRat)
    (hkc : kc = true → k < 0 ∨ 22 < k)
    (ti : i1 = be + bbits - 1) (hbe' : -1074 ≤ be) (hk0 : -324 ≤ k) (hk1 : k ≤ 308)
    (hk2 : 1 ≤ k → -52 ≤ be) (hsm : 0 ≤ be → 0 ≤ k) (c : Int) (sign : Bool) (r : List Nat × Int)
    (h : bigPathV x 3 b be bbits denorm kc (scalesOf bbits i1 k).1
      (scalesOf bbits i1 k).2.1 (scalesOf bbits i1 k).2.2.1 (scalesOf bbits i1 k).2.2.2 k
      (c + k + 1) (c + k) c sign = some { digits := r.1.reverse, decpt := r.2 + 1, sign })
    (hd : AllDig r.1) (M : Int) (hv : outVal r = (M : Rat) * (10 : Rat) ^ (-c))
    (hM : IsRoundHalfEven (x.toRat * (10 : Rat) ^ c) M) : LeadR c r := by
  unfold bigPathV at h
  by_cases hc : (0 ≤ be && k ≤ Int_max) = true
  · rw [if_pos hc] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨hbe, hk14⟩ := hc
    unfold Int_max at hk14
    have hk00 := hsm hbe
    have hkcf : kc = false := by
      cases kc
      · rfl
      · have := hkc rfl; omega
    by_cases hz : (decide (c < 0) && decide (c + k + 1 ≤ 0)) = true
    · rw [if_pos hz] at h
      split at h
      · have := fin_inj' (Option.some.inj h); subst this; exact lead_nil c
      · have := fin_inj' (Option.some.inj h); subst this; exact lead_one c _
    · rw [if_neg hz] at h
      have hil : 1 ≤ c + k + 1 := by simp at hz; omega
      have := fin_inj' (Option.some.inj h)
      subst this
      exact lead_shape hd (smallIntDigits_shape _ _ 40 1 x [] k rfl (by omega)) hil (by omega) hv hM
        (kb2 hkcf)
  · rw [if_neg hc] at h
    split at h
    · cases h
    · rename_i r' hr'
      have := fin_inj' (Option.some.inj h)
      subst this
      obtain ⟨s1, s2, s3, s4, s5, s6⟩ := scales_ok bbits be i1 k b.val ti hbe' hk0 (by omega) hk2
        (by rw [← hxv]; exact hK)
      have hX : bigX b (scalesOf bbits i1 k).2.2.1 (scalesOf bbits i1 k).2.2.2 (scalesOf bbits i1 k).1
          (scalesOf bbits i1 k).2.1 = x.toRat * (10 : Rat) ^ (-k) := by
        unfold bigX; rw [DF.scales_val bbits be i1 k b.val ti, ← hxv]
      rcases dtoaBig3_struct x b be bbits denorm kc _ _ _ _ k (c + k + 1) (c + k) c hDn s1 s2 s3 s4 s5 s6 r' hr'
        with ⟨h1, h2⟩ | ⟨j, hj⟩ | ⟨kk, ilim, hsh, hil, hcase⟩
      · obtain ⟨r1, r2⟩ := r'; simp only at h1 h2; subst h1 h2; exact lead_nil c
      · subst hj; exact lead_one c j
      · rcases hcase with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
        · rw [h1] at hsh; rw [h2] at hil hsh
          refine lead_shape hd hsh hil (by omega) hv hM ?_
          cases hkc' : kc
          · exact kb2 hkc'
          · have := h3 hkc'
            rw [hX] at this
            have h' := Rat.mul_le_mul_of_nonneg_right this (Rat.le_of_lt (t10_pos k))
            rw [Rat.one_mul, Rat.mul_assoc, ← t10_add, show -k + k = 0 by omega,
              show (10 : Rat) ^ (0 : Int) = 1 from rfl, Rat.mul_one] at h'
            exact h'
        · rw [h1] at hsh; rw [h2] at hil hsh
          exact lead_shape hd hsh hil (by omega) hv hM kb1

/-- The decimal exponent `decpt` of what mode 3 (and mode 5 when it rounds) returns, and its
leading digit: an empty string (the fcvt `no_digits` exit, dtoa.c:2645-2650, and the `ilim == 0`
tests of :2444-2452 and :2504-2509, all setting `k = -1 - ndigits` so that `*decpt = k + 1`,
:2798) has `decpt = -ndigits`, with `ndigits` after the clamp of :2385-2388; a nonempty one
starts with a digit other than `0`, so `decpt` is the decimal exponent of the value it reads
plus one: `10 ** (decpt - 1) <= value < 10 ** decpt`. -/
def LeadDecpt (nd : Int) (out : DtoaOut) : Prop :=
  (out.digits = [] → out.decpt = -(max (-(2147483647 - 1024)) (min nd (2147483647 - 1024)))) ∧
  (out.digits ≠ [] → out.digits.head? ≠ some 48 ∧
    (10 : Rat) ^ (out.decpt - 1) ≤ digitsValue out ∧ digitsValue out < (10 : Rat) ^ out.decpt)

theorem outVal_lt (r : List Nat × Int) (hd : AllDig r.1) : outVal r < (10 : Rat) ^ (r.2 + 1) := by
  obtain ⟨s, k⟩ := r
  have hR : revVal s + 1 ≤ 10 ^ s.length := revVal_lt s hd
  have hRr : ((revVal s : Nat) : Rat) + 1 ≤ ((10 ^ s.length : Nat) : Rat) := by exact_mod_cast hR
  have hp := t10_pos (k + 1 - (s.length : Int))
  have e1 : ((10 ^ s.length : Nat) : Rat) * (10 : Rat) ^ (k + 1 - (s.length : Int)) = (10 : Rat) ^ (k + 1) := by
    rw [← Dk.z10_nat, ← t10_add]; congr 1; omega
  simp only [outVal]
  have := Rat.mul_le_mul_of_nonneg_right hRr (Rat.le_of_lt hp)
  rw [e1] at this
  grind

theorem digitsValue_cons0 (t : List Nat) (d : Int) (sg : Bool) :
    digitsValue { digits := 48 :: t, decpt := d, sign := sg } =
      digitsValue { digits := t, decpt := d - 1, sign := sg } := by
  unfold digitsValue
  simp only [List.foldl_cons, List.length_cons, Nat.sub_self, Nat.mul_zero, Nat.add_zero]
  rw [show d - ((t.length + 1 : Nat) : Int) = d - 1 - (t.length : Int) by push_cast; omega]

/-- A digit string reading at least `10 ** (decpt - 1)` does not start with `0`. -/
theorem head_of_lower (ds : List Nat) (d : Int) (sg : Bool) (hd : ∀ c ∈ ds, isDigit c = true)
    (h : (10 : Rat) ^ (d - 1) ≤ digitsValue { digits := ds, decpt := d, sign := sg }) : ds.head? ≠ some 48 := by
  intro hh
  cases ds with
  | nil => simp at hh
  | cons a t =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    rw [digitsValue_cons0] at h
    have ht : AllDig t.reverse := fun c hc => hd c (List.mem_cons_of_mem _ (List.mem_reverse.1 hc))
    have e := digitsValue_eq (t.reverse, d - 1 - 1) sg
    simp only [List.reverse_reverse, show d - 1 - 1 + 1 = d - 1 by omega] at e
    have := outVal_lt (t.reverse, d - 1 - 1) ht
    simp only [show d - 1 - 1 + 1 = d - 1 by omega] at this
    rw [e] at h
    exact absurd h (Rat.not_le.2 this)

theorem lead_out {c nd : Int} {r : List Nat × Int} (sg : Bool) (hd : AllDig r.1) (h : LeadR c r)
    (hc : clampNdigits nd = c) :
    LeadDecpt nd { digits := r.1.reverse, decpt := r.2 + 1, sign := sg } := by
  have hcl : c = max (-(2147483647 - 1024)) (min nd (2147483647 - 1024)) := by
    rw [← hc]; unfold clampNdigits precisionMax; split
    · omega
    · split <;> omega
  have hv := digitsValue_eq r sg
  have hdd : ∀ c ∈ r.1.reverse, isDigit c = true := fun c hc => hd c (List.mem_reverse.1 hc)
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨fun _ => by simp only; omega, fun hne => absurd (by simp [h1]) hne⟩
  · have hlow : (10 : Rat) ^ (r.2 + 1 - 1) ≤ digitsValue { digits := r.1.reverse, decpt := r.2 + 1, sign := sg } := by
      rw [hv, show r.2 + 1 - 1 = r.2 by omega]; exact h1
    refine ⟨fun he => ?_, fun _ => ⟨head_of_lower _ _ sg hdd hlow, hlow, by rw [hv]; exact h2⟩⟩
    exfalso
    have hr : r.1 = [] := List.reverse_eq_nil_iff.1 he
    have : outVal r = 0 := by obtain ⟨s, k⟩ := r; simp only at hr; subst hr; simp [outVal, revVal]
    have := t10_pos r.2
    grind

open D2 Dt Dk in
/-- Mode 3 for every C `int` `ndigits`, every path, with `try_quick = false` (mode 7) the quick
path skipped: `LeadDecpt` for every finite nonzero `x`. -/
theorem mode3_lead (tq : Bool) (x : F64) (nd : Int) (hx : x.isFinite = true) (hn0 : -(2 : Int) ^ 31 ≤ nd)
    (hn1 : nd < 2 ^ 31) :
    ∃ out : DtoaOut, dtoaVq x 3 tq nd = some out ∧ (x.isZero = false → LeadDecpt nd out) := by
  obtain ⟨us, uf, uv⟩ := abs_facts hx
  have hexp : (word0 x.abs &&& Exp_mask == Exp_mask) = false := by
    rw [exp_word us]; have := (isFinite_eq _).1 uf; simp [Exp_mask]; omega
  unfold dtoaVq
  simp only [sign_word, clear_sign, hexp, Bool.false_eq_true, ↓reduceIte]
  by_cases hz : x.abs.isZero = true
  · rw [if_pos hz]
    exact ⟨_, rfl, fun h => by rw [← abs_isZero, hz] at h; cases h⟩
  rw [if_neg hz]
  have hz' : x.abs.isZero = false := by simpa using hz
  -- the clamp of dtoa.c:2385-2388
  generalize hc : clampNdigits nd = c
  have hc0 : -precisionMax ≤ c ∧ c ≤ precisionMax ∧ (-precisionMax ≤ nd → nd ≤ precisionMax → c = nd) ∧
      (precisionMax < nd → c = precisionMax) ∧ (nd < -precisionMax → c = -precisionMax) := by
    rw [← hc]; unfold clampNdigits precisionMax at *
    split
    · omega
    · split <;> omega
  obtain ⟨tf, t1, t2, ti, ti0, ti1⟩ := trip_facts us uf hz'
  obtain ⟨kb1, kb2, hK⟩ := k_bounds uf us hz'
  have hkc := DS.kOf_kc x.abs (tripOf x.abs (d2b x.abs).2.1 (d2b x.abs).2.2).1
    (tripOf x.abs (d2b x.abs).2.1 (d2b x.abs).2.2).2.1
  obtain ⟨hDn, hDv, -⟩ := d2bSpec_proven x.abs uf
  obtain ⟨hD1, -, hD3, hD4⟩ := hDv hz'
  have hbe := be_ge uf us hz'
  have hk308 := (DQ.k_margin uf us hz').2
  have hq' := fun k kc => quick3_lead x.abs uf us hz' c k kc
  have hqv := fun k kc => DQR.dtoaQuickRounds_proven x.abs c uf us hz' k kc
  generalize hT : tripOf x.abs (d2b x.abs).2.1 (d2b x.abs).2.2 = T at tf t1 t2 ti ti0 ti1 kb1 kb2 hK hkc hk308 hq' hqv ⊢
  obtain ⟨d2', i1, denorm⟩ := T
  simp only at tf t1 t2 ti ti0 ti1 kb1 kb2 hK hkc hk308 hq' hqv ⊢
  obtain ⟨ku1, ku2⟩ := k_up x.abs tf t1 t2 ti0 ti1
  have hknn : 0 ≤ i1 → 1 ≤ x.abs.toRat → 0 ≤ (kOf x.abs d2' i1).1 := fun h0 h1 =>
    k_nonneg uf h1 tf t1 t2 h0 ti1
  generalize hKK : kOf x.abs d2' i1 = KK at kb1 kb2 hK hkc hk308 hq' hqv ku1 ku2 hknn ⊢
  obtain ⟨k, kc⟩ := KK
  simp only at kb1 kb2 hK hkc hk308 hq' hqv ku1 ku2 hknn ⊢
  have hk0 : -324 ≤ k := by
    apply Int.not_lt.1; intro hc'
    have a1 := Dk.ten_le (show k + 1 ≤ -324 by omega)
    have a2 : (10 : Rat) ^ (-324 : Int) < pw (-1074) := by decide +kernel
    have := D2.pw_le_toRat uf us hz'
    grind
  obtain ⟨hL3, -⟩ := mode3NoWrap_proven nd k hn0 hn1 (by omega) (by omega)
  rw [hc] at hL3
  have hL : limitsOf 3 nd k = (c + k + 1, c + k, c) := by
    simp only [limitsOf, show ((3 : Nat) == 2) = false from rfl, show ((3 : Nat) == 3) = true from rfl,
      Bool.false_eq_true, ↓reduceIte]
    exact hL3
  rw [hL]
  simp only
  generalize hDD : d2b x.abs = D at hDn hD1 hD3 hD4 hbe ti ⊢
  obtain ⟨b, be, bbits⟩ := D
  simp only at hDn hD1 hD3 hD4 hbe ti ⊢
  have hbb53 : bbits ≤ 53 := by have := bbits_le uf us hz'; rw [hDD] at this; exact this
  have hbb : 1 ≤ bbits := by
    rcases Nat.eq_zero_or_pos bbits with h | h
    · subst h; simp at hD4; omega
    · exact h
  have hk2 : 1 ≤ k → -52 ≤ be := by
    intro h; have := mt ku2 (by omega); omega
  have hx0 : 0 ≤ x.abs.toRat := by rw [toRat_of_finite uf, us]; exact mantVal_nonneg x.abs
  rw [abs_of_nonneg hx0] at hD1
  have hbe' : -1074 ≤ be := by
    have : -1074 ≤ x.abs.lsbExp := by unfold F64.lsbExp; omega
    omega
  have hsm : 0 ≤ be → 0 ≤ k := by
    intro h
    apply hknn (by omega)
    obtain ⟨E, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [← hD1, pw_natCast]
    have hb1 : 1 ≤ b.val := Nat.le_trans (Nat.one_le_two_pow) hD3
    have : 1 ≤ b.val * 2 ^ E := Nat.le_trans hb1 (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    exact_mod_cast this
  -- the small-integer and bignum paths, at `c`
  have big : ∃ (r : List Nat × Int) (M : Int), bigPathV x.abs 3 b be bbits denorm kc (scalesOf bbits i1 k).1
        (scalesOf bbits i1 k).2.1 (scalesOf bbits i1 k).2.2.1 (scalesOf bbits i1 k).2.2.2 k
        (c + k + 1) (c + k) c x.sign = some { digits := r.1.reverse, decpt := r.2 + 1, sign := x.sign } ∧
      AllDig r.1 ∧ outVal r = (M : Rat) * (10 : Rat) ^ (-c) ∧
      IsRoundHalfEven (x.abs.toRat * (10 : Rat) ^ c) M ∧ HeadOK r.1 := by
    have hb0 : 0 < b.val := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hD3
    by_cases hsmall : c + k + 1 ≤ 1300
    · obtain ⟨r0, hr0, hd0, hh0, M0, hM01, hM02⟩ := bigPath3_val x.abs b be bbits denorm kc i1 k c x.sign uf hDn
        hD1.symm hK ti hbe' hk0 hk308 hk2 hsm hsmall
      exact ⟨r0, M0, hr0, hd0, hM01, hM02, hh0 hb0⟩
    · obtain ⟨r0, kk, ilim, M0, hr0, hd0, hh0, -, -, hv0, hM0, -, -, hcase⟩ :=
        bigPathF x.abs uf b be bbits denorm kc i1 k hDn hD1.symm hK kb1 kb2 hkc ti hbe' hk0 hk308 hk2 hsm
          3 rfl (c + k + 1) (c + k) c (by omega) (by omega) (fun _ => by omega) x.sign
      have hik : ilim - 1 - kk = c := by rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      refine ⟨r0, M0, hr0, hd0, by rw [hv0]; congr 2; omega, by rw [← hik]; exact hM0, hh0 hb0⟩
  obtain ⟨r0, M0, hr0, hd0, hM01, hM02, -⟩ := big
  have hfin : ∀ r : List Nat × Int, AllDig r.1 → LeadR c r →
      x.isZero = false → LeadDecpt nd { digits := r.1.reverse, decpt := r.2 + 1, sign := x.sign } :=
    fun r hd h _ => lead_out x.sign hd h hc
  have hB := hfin r0 hd0 (bigPath3_lead x.abs uf b be bbits denorm kc i1 k hDn hD1.symm hK kb1 kb2 hkc ti hbe'
    hk0 hk308 hk2 hsm c x.sign r0 hr0 hd0 M0 hM01 hM02)
  split
  · rename_i hq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
    split
    · rename_i r hr
      obtain ⟨hd, -⟩ := hqv k kc rfl hq.2.1
        (by unfold Quick_max at hq; omega) r hr
      exact ⟨_, rfl, hfin r hd (hq' k kc rfl hq.2.1 (by unfold Quick_max at hq; omega) r hr)⟩
    · rw [hr0]; exact ⟨_, rfl, hB⟩
  · rw [hr0]; exact ⟨_, rfl, hB⟩

/-! ## Modes 0 and 1 start with a digit other than `0`

Their statements already rule a leading `0` out: dropping it leaves a string of one digit fewer
with the same value (and `decpt` one less). With the value, that pins `decpt`. -/

/-- A digit string whose value has a property no string of one digit fewer has does not start
with `0`. -/
theorem lead_of_short {out : DtoaOut} (hd : ∀ c ∈ out.digits, isDigit c = true) (P : Rat → Prop)
    (hP : P (digitsValue out))
    (hns : ∀ (M : Nat) (e : Int), M < 10 ^ (out.digits.length - 1) → ¬ P ((M : Rat) * (10 : Rat) ^ e)) :
    out.digits.head? ≠ some 48 := by
  obtain ⟨ds, dp, sg⟩ := out
  simp only at hd hP hns ⊢
  intro hh
  cases ds with
  | nil => simp at hh
  | cons a t =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    rw [digitsValue_cons0] at hP
    have ht : AllDig t.reverse := fun c hc => hd c (List.mem_cons_of_mem _ (List.mem_reverse.1 hc))
    have e := digitsValue_eq (t.reverse, dp - 1 - 1) sg
    simp only [List.reverse_reverse, show dp - 1 - 1 + 1 = dp - 1 by omega] at e
    rw [e] at hP
    unfold outVal at hP
    have hl := revVal_lt t.reverse ht
    simp only [List.length_reverse] at hl hP
    exact hns (revVal t.reverse) _ (by simpa using hl) hP

/-- Mode 0 (`repr`) starts with a digit other than `0`: a consequence of `DtoaShortestRoundTrip`. -/
theorem dtoaMode0_lead (x : F64) (hx : x.isFinite = true) (hz : x.isZero = false) :
    ∃ out, _Py_dg_dtoa x 0 0 = some out ∧ out.digits.head? ≠ some 48 := by
  obtain ⟨out, h, -, hd, hv, hns, -⟩ := DS.dtoaShortestRoundTrip_proven x 0 0 hx hz (by decide)
  exact ⟨out, h, lead_of_short hd (fun v => ofRat v = x.abs) hv hns⟩

/-- Mode 1 starts with a digit other than `0`: a consequence of `DtoaMode1Shortest`. -/
theorem dtoaMode1_lead (x : F64) (hx : x.isFinite = true) (hz : x.isZero = false) (nd : Int) :
    ∃ out, _Py_dg_dtoa x 1 nd = some out ∧ out.digits.head? ≠ some 48 := by
  obtain ⟨out, h, -, hd, hin, -, hns, -⟩ := DS.dtoaMode1Shortest_proven x hx hz nd
  exact ⟨out, h, lead_of_short hd (fun v => DS.InIv x.abs.toRat (DS.loH x.abs) (DS.hiH x.abs) false v) hin
    (fun M e hM => hns M e hM)⟩

end DLead

open DLead DF

/-- Mode 3 of `_Py_dg_dtoa` (`'%.{p}f'`, `round(x, n)`) for every finite `x` of either sign and
every C `int` `ndigits`: the call returns `sign(x)` and ASCII digits that read
`M * 10 ** -ndigits`, with `M` the integer nearest `|x| * 10 ** ndigits`, ties to even; for
`x != 0` the last digit is not `0` (`NoTrailZero`, the strips of dtoa.c:2484-2485, :2533-2535,
:2785-2786) and `LeadDecpt`: an empty string (`M = 0`, the `no_digits` exits) has
`decpt = -ndigits` after the clamp of dtoa.c:2385-2388 (saturating at `INT_MAX - 1024` for
`ndigits < -(INT_MAX - 1024)`), and a nonempty one starts with a digit other than `0`, so
`10 ** (decpt - 1) <= value < 10 ** decpt`. Together these make the string exactly the decimal
digits of `M` with its trailing zeros cut. A zero `x` gives `'0'` with `decpt = 1`
(dtoa.c:2269-2271, `DtoaSpecial`). -/
def DtoaMode3AllNdigits : Prop :=
  ∀ (x : F64) (ndigits : Int), x.isFinite = true → -(2 : Int) ^ 31 ≤ ndigits → ndigits < 2 ^ 31 →
    ∃ (out : DtoaOut) (M : Int), _Py_dg_dtoa x 3 ndigits = some out ∧ out.sign = x.sign ∧
      (∀ c ∈ out.digits, isDigit c = true) ∧ digitsValue out = (M : Rat) * (10 : Rat) ^ (-ndigits) ∧
      IsRoundHalfEven (Rat.abs x.toRat * (10 : Rat) ^ ndigits) M ∧
      (x.isZero = false → NoTrailZero out ∧ LeadDecpt ndigits out)

theorem dtoaMode3AllNdigits_proven : DtoaMode3AllNdigits := by
  intro x nd hx hn0 hn1
  obtain ⟨out, M, h, a, b, c, d, e⟩ := dtoaMode3Value_proven x nd hx hn0 hn1
  obtain ⟨out', h', hl⟩ := mode3_lead true x nd hx hn0 hn1
  rw [D2.dtoa_eqVq3, h'] at h
  obtain rfl := Option.some.inj h
  exact ⟨_, M, by rw [D2.dtoa_eqVq3, h'], a, b, c, d, fun hz => ⟨e hz, hl hz⟩⟩

/-- Mode 7 (a debugging mode: mode 3 without the floating-point quick path, dtoa.c:2353-2357),
which CPython never calls, returns what `DtoaMode3AllNdigits` says mode 3 returns. -/
def DtoaMode7AllNdigits : Prop :=
  ∀ (x : F64) (ndigits : Int), x.isFinite = true → -(2 : Int) ^ 31 ≤ ndigits → ndigits < 2 ^ 31 →
    ∃ (out : DtoaOut) (M : Int), _Py_dg_dtoa x 7 ndigits = some out ∧ out.sign = x.sign ∧
      (∀ c ∈ out.digits, isDigit c = true) ∧ digitsValue out = (M : Rat) * (10 : Rat) ^ (-ndigits) ∧
      IsRoundHalfEven (Rat.abs x.toRat * (10 : Rat) ^ ndigits) M ∧
      (x.isZero = false → NoTrailZero out ∧ LeadDecpt ndigits out)

theorem dtoaMode7AllNdigits_proven : DtoaMode7AllNdigits := by
  intro x nd hx hn0 hn1
  obtain ⟨out, M, h, a, b, c, d, e⟩ := dtoaMode7Value_proven x nd hx hn0 hn1
  obtain ⟨out', h', hl⟩ := mode3_lead false x nd hx hn0 hn1
  rw [D2.dtoa_eqVq7, h'] at h
  obtain rfl := Option.some.inj h
  exact ⟨_, M, by rw [D2.dtoa_eqVq7, h'], a, b, c, d, fun hz => ⟨e hz, hl hz⟩⟩

/-- Mode 3 of `_Py_dg_dtoa` for every finite `x` of either sign and the `ndigits` that
`double_round` passes (-308..323, so the clamp of dtoa.c:2385-2388 does nothing): the call
returns `*sign` equal to the sign bit of `x` (dtoa.c:2251-2258) and ASCII digits reading
`M * 10 ** -ndigits` with `M` the integer nearest `|x| * 10 ** ndigits`, ties to even; for
`x != 0`: the last digit is not `0`; an empty string (exactly when `M = 0`) has
`decpt = -ndigits` (`k = -1 - ndigits` at dtoa.c:2444-2452, :2504-2509 and :2645-2650, then
`*decpt = k + 1` at :2798); a nonempty one starts with a digit other than `0` and
`10 ** (decpt - 1) <= value < 10 ** decpt`. So the string is the decimal digits of `M` with its
trailing zeros cut, and `decpt` places the point. -/
def DtoaFixedCorrect : Prop :=
  ∀ (x : F64) (ndigits : Int), x.isFinite = true → -308 ≤ ndigits → ndigits ≤ 323 →
    ∃ (out : DtoaOut) (M : Int), _Py_dg_dtoa x 3 ndigits = some out ∧ out.sign = x.sign ∧
      (∀ c ∈ out.digits, isDigit c = true) ∧ digitsValue out = (M : Rat) * (10 : Rat) ^ (-ndigits) ∧
      IsRoundHalfEven (Rat.abs x.toRat * (10 : Rat) ^ ndigits) M ∧
      (x.isZero = false → NoTrailZero out ∧ (out.digits = [] → out.decpt = -ndigits) ∧
        (out.digits ≠ [] → out.digits.head? ≠ some 48 ∧
          (10 : Rat) ^ (out.decpt - 1) ≤ digitsValue out ∧ digitsValue out < (10 : Rat) ^ out.decpt))

theorem dtoaFixedCorrect_proven : DtoaFixedCorrect := by
  intro x nd hx hn0 hn1
  obtain ⟨out, M, h, a, b, c, d, e⟩ := dtoaMode3AllNdigits_proven x nd hx (by omega) (by omega)
  refine ⟨out, M, h, a, b, c, d, fun hz => ?_⟩
  obtain ⟨e1, e2, e3⟩ := e hz
  refine ⟨e1, fun he => ?_, e3⟩
  have := e2 he
  omega

end PyLean.Binary64
