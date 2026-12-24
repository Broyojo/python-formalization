import PyLean.Binary64.DtoaTerm

/-!
`_Py_dg_dtoa` in mode 2 (dtoa.c:2197-2814 with `ilim = ilim1 = ndigits`, :2364-2370).

The bignum digit loop (dtoa.c:2756-2787) returns within its fuel, every character it writes
is a digit (`quorem` of `b < 10 * S` is below 10), and it writes at most `ilim` of them
(`fixedDigits_ok`); `bump_up` and the trailing-zero strip keep both facts (`bumpUp_ok`).
`dtoaBig2_ok` lifts this to the whole multiple-precision path in mode 2, for every `k`
(negative `k` multiplies `b` by `5 ** -k`, dtoa.c:2543-2556).
-/

namespace PyLean.Binary64
open F64 Bigint

namespace D2

/-- Reversed digits that are all ASCII digits, at most `n` of them. -/
def DigOK (n : Int) (s : List Nat) : Prop := (∀ c ∈ s, isDigit c = true) ∧ (s.length : Int) ≤ n

theorem bumpUp_ok : ∀ (s : List Nat) (k : Int), s ≠ [] → (∀ c ∈ s, isDigit c = true) →
    (∀ c ∈ (bumpUp s k).1, isDigit c = true) ∧ (bumpUp s k).1.length ≤ s.length := by
  intro s
  induction s with
  | nil => intro _ h; exact absurd rfl h
  | cons d ds ih =>
    intro k _ hd
    unfold bumpUp
    by_cases h57 : d = 57
    · subst h57
      simp only [beq_self_eq_true, ↓reduceIte]
      cases ds with
      | nil => simp [isDigit]
      | cons e es =>
        simp only
        obtain ⟨a, b⟩ := ih k (by simp) (fun c hc => hd c (by simp [hc]))
        exact ⟨a, by simp at b ⊢; omega⟩
    · have hd' := hd d (by simp)
      simp only [show (d == 57) = false by simpa using h57, Bool.false_eq_true, ↓reduceIte]
      refine ⟨?_, by simp⟩
      intro c hc
      simp only [List.mem_cons] at hc
      rcases hc with hc | hc
      · subst hc; simp [isDigit] at hd' ⊢; omega
      · exact hd c (by simp [hc])

theorem strip_ok (s : List Nat) (h : ∀ c ∈ s, isDigit c = true) :
    (∀ c ∈ stripTrailingZeros s, isDigit c = true) ∧ (stripTrailingZeros s).length ≤ s.length := by
  unfold stripTrailingZeros
  exact ⟨fun c hc => h c ((List.dropWhile_sublist _).subset hc), (List.dropWhile_sublist _).length_le⟩

open Dt in
/-- The digit loop of dtoa.c:2756-2787: under the hypotheses of `fixedDigits_some`, it
returns, every character is a digit, and there are at most `ilim` of them. -/
theorem fixedDigits_ok {S : Bigint} (hS : Normal S) (h27 : 2 ^ 27 ≤ S.top) (h28 : S.top < 2 ^ 28)
    (ilim : Int) : ∀ (m fuel i : Nat) (b : Bigint) (s : List Nat) (k : Int), m < fuel →
    Limbs32 b.x → (b.wds ≤ 1 ∨ b.top ≠ 0) → b.val < 10 * S.val → S.val ∣ b.val * 10 ^ m →
    (∀ c ∈ s, isDigit c = true) → s.length + 1 = i → (i : Int) ≤ ilim →
    ∃ r, fixedDigits S ilim fuel i b s k = some r ∧ DigOK ilim r.1 := by
  have hSpos : 0 < S.val := val_pos_of_top hS.limbs (by omega)
  intro m
  induction m with
  | zero =>
    intro fuel i b s k hf hl ht hb hd hs hi hil
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hq := quoremSpec_proven b S hl ht hS h27 h28 hb
    unfold fixedDigits
    generalize quorem b S = r at hq ⊢
    obtain ⟨q, b1⟩ := r
    obtain ⟨hq1, hv, hl1, ht1⟩ := hq
    have h0 : b1.val = 0 := by
      simp only at hv; rw [hv]; exact Nat.mod_eq_zero_of_dvd (by simpa using hd)
    simp only at hl1 ht1 hq1
    have hq10 : q < 10 := by rw [hq1]; exact (Nat.div_lt_iff_lt_mul hSpos).2 (by omega)
    simp only [isZero_of_val0 hl1 ht1 h0, ↓reduceIte, Option.some.injEq, exists_eq_left']
    refine ⟨?_, ?_⟩
    · intro c hc
      simp only [List.mem_cons] at hc
      rcases hc with hc | hc
      · subst hc; simp [isDigit]; omega
      · exact hs c hc
    · simp; omega
  | succ m ih =>
    intro fuel i b s k hf hl ht hb hd hs hi hil
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hq := quoremSpec_proven b S hl ht hS h27 h28 hb
    unfold fixedDigits
    generalize quorem b S = r at hq ⊢
    obtain ⟨q, b1⟩ := r
    obtain ⟨hq1, hv, hl1, ht1⟩ := hq
    simp only at hv hl1 ht1 hq1 ⊢
    have hq10 : q < 10 := by rw [hq1]; exact (Nat.div_lt_iff_lt_mul hSpos).2 (by omega)
    have hs' : ∀ c ∈ (q + 48) :: s, isDigit c = true := by
      intro c hc
      simp only [List.mem_cons] at hc
      rcases hc with hc | hc
      · subst hc; simp [isDigit]; omega
      · exact hs c hc
    have hlen : (((q + 48) :: s).length : Int) ≤ ilim := by simp; omega
    split
    · exact ⟨_, rfl, hs', hlen⟩
    split
    · split
      · obtain ⟨a, b⟩ := bumpUp_ok ((q + 48) :: s) k (by simp) hs'
        exact ⟨_, rfl, a, by omega⟩
      · obtain ⟨a, b⟩ := strip_ok ((q + 48) :: s) hs'
        exact ⟨_, rfl, a, by dsimp only; omega⟩
    rename_i hlt
    obtain ⟨sl, st⟩ := multadd_shape hl1 ht1
    apply ih f (i + 1) _ _ k (by omega) sl st
    · rw [multadd_val, hv]; have := Nat.mod_lt b.val hSpos; omega
    · rw [multadd_val, hv]
      have hdm := Nat.div_add_mod b.val S.val
      have e : b.val * 10 ^ (m + 1) =
          S.val * (b.val / S.val * 10 ^ (m + 1)) + (b.val % S.val * 10 + 0) * 10 ^ m := by
        rw [Nat.pow_succ]
        conv => lhs; rw [← hdm]
        rw [Nat.add_zero]
        simp only [Nat.add_mul, Nat.mul_assoc]
        rw [Nat.mul_comm 10 (10 ^ m)]
      rw [e] at hd
      exact (Nat.dvd_add_right (Nat.dvd_mul_right _ _)).1 hd
    · exact hs'
    · simp; omega
    · omega

open Dt in
/-- The multiple-precision path, dtoa.c:2543-2787, in mode 2 (`leftright == 0`, no fcvt
zero case): when `b / S = b0 * 5 ** b5 * 2 ** (b2 - s2) / 5 ** s5` is below 10 at the start,
it returns at most `ilim` characters, all digits. -/
theorem dtoaBig2_ok (u : F64) (b0 : Bigint) (be : Int) (bbits : Nat) (denorm kc : Bool)
    (b20 s20 : Int) (b5 s5 : Nat) (k0 ilim0 nd : Int) (hb0 : Normal b0)
    (hb20 : 0 ≤ b20) (hs20 : 0 ≤ s20) (hs20' : s20 ≤ 1200) (hs5 : s5 ≤ 1000) (hb5 : b5 < 1024)
    (hlt : ((b0.val * 5 ^ b5 : Nat) : Rat) * pw (b20 - s20) < 10 * ((5 ^ s5 : Nat) : Rat))
    (hil : 1 ≤ ilim0) :
    ∃ r, dtoaBig u 2 b0 be bbits denorm kc b20 s20 b5 s5 k0 ilim0 ilim0 nd = some r ∧
      DigOK ilim0 r.1 := by
  unfold dtoaBig
  simp only [show ((2 : Nat) == 0) = false from rfl, show ((2 : Nat) == 3) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.and_false]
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
  generalize (if 0 < b5 then pow5mult b0 b5 else b0) = b1 at hb1n hb1v ⊢
  rw [← hb1v] at hlt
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
  have hQ : ∀ Q : Bigint × Bigint × Int × Int,
      (if (kc && decide (cmp b2 S1 < 0)) = true then (multadd b2 10 0, i2b 1, k0 - 1, ilim0)
        else (b2, i2b 1, k0, ilim0)) = Q →
      Limbs32 Q.1.x ∧ (Q.1.wds ≤ 1 ∨ Q.1.top ≠ 0) ∧ Q.1.val < 10 * S1.val ∧ Q.2.2.2 = ilim0 := by
    intro Q hQ; subst hQ
    split
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have := ((cmpSpec_proven b2 S1 hb2n hS1n).1).1 h.2
      obtain ⟨l, t⟩ := multadd_shape hb2n.limbs (by rcases hb2n.top with h | h <;> omega)
      exact ⟨l, t, by rw [multadd_val]; omega, rfl⟩
    · simp only
      exact ⟨hb2n.limbs, by rcases hb2n.top with h | h <;> omega, hlt2, by simp⟩
  generalize hQQ : (if (kc && decide (cmp b2 S1 < 0)) = true then (multadd b2 10 0, i2b 1, k0 - 1, ilim0)
        else (b2, i2b 1, k0, ilim0)) = Q
  obtain ⟨ql, qt, qv, qi⟩ := hQ Q hQQ
  obtain ⟨b3, mh, k, ilim⟩ := Q
  simp only at ql qt qv qi ⊢
  subst qi
  have hdvd : S1.val ∣ b3.val * 10 ^ (max s5 (s23 + (D : Int)).toNat) := by
    rw [hS1v]
    apply Nat.dvd_trans _ (Nat.dvd_mul_left _ _)
    rw [show (10 : Nat) = 5 * 2 from rfl, Nat.mul_pow]
    exact Nat.mul_dvd_mul (Nat.pow_dvd_pow _ (Nat.le_max_left _ _))
      (Nat.pow_dvd_pow _ (Nat.le_max_right _ _))
  exact fixedDigits_ok hS1n h27 h28 ilim (max s5 (s23 + (D : Int)).toNat) 1300 1 b3 [] k
    (by omega) ql qt qv hdvd (by simp) rfl (by simpa using hil)

end D2

end PyLean.Binary64
