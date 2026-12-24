import PyLean.Binary64.DtoaTerm

/-!
`_Py_dg_dtoa` in mode 2 (dtoa.c:2197-2814 with `ilim = ilim1 = ndigits`, :2368-2375).

The bignum digit loop (dtoa.c:2756-2787) returns within its fuel, every character it writes
is a digit (`quorem` of `b < 10 * S` is below 10), and it writes at most `ilim` of them
(`fixedDigits_ok`); `bump_up` and the trailing-zero strip keep both facts (`bumpUp_ok`).
`dtoaBig2_ok` lifts this to the whole multiple-precision path in mode 2, for every `k`
(negative `k` multiplies `b` by `5 ** -k`, dtoa.c:2561-2584, the non-`leftright` branch :2579-2583).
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

def tripOf (u : F64) (be : Int) (bbits : Nat) : F64 × Int × Bool :=
  let i0 : Nat := (word0 u / 2 ^ 20) &&& (Exp_mask / 2 ^ 20)
  if i0 != 0 then
    (mkWords ((word0 u &&& Frac_mask) ||| Exp_1) (word1 u), (i0 : Int) - Bias, false)
  else
    let i : Int := bbits + be + ((Bias : Int) + (P - 1) - 1)
    let x : Nat :=
      if 32 < i then shl32 (word0 u) (64 - i).toNat ||| (word1 u / 2 ^ (i - 32).toNat)
      else shl32 (word1 u) (32 - i).toNat
    let d := F64.ofInt x
    (setWord0 d (word0 d + 2 ^ 32 - 31 * Exp_msk1), i - ((Bias : Int) + (P - 1) - 1 + 1), true)

def kOf (u : F64) (d2' : F64) (i1 : Int) : Int × Bool :=
  let ds := Dk.dsF d2' i1
  let k0 := ds.truncInt
  let k1 := if F64.lt ds d0 && F64.ne ds (F64.ofInt k0) then k0 - 1 else k0
  if 0 ≤ k1 && k1 ≤ Ten_pmax then
    (if F64.lt u (tens k1.toNat) then k1 - 1 else k1, false)
  else (k1, true)

def limitsOf (mode : Nat) (ndigits0 k : Int) : Int × Int × Int :=
  if mode == 2 then
    let n := if ndigits0 ≤ 0 then 1 else ndigits0
    (n, n, n)
  else if mode == 3 then mode3Limits ndigits0 k
  else (-1, -1, 0)

/-- `b2, s2, b5, s5` of dtoa.c:2331-2349. -/
def scalesOf (bbits : Nat) (i1 k : Int) : Int × Int × Nat × Nat :=
  let j : Int := (bbits : Int) - i1 - 1
  let (b2a, s2a) : Int × Int := if 0 ≤ j then (0, j) else (-j, 0)
  if 0 ≤ k then (b2a, s2a + k, 0, k.toNat) else (b2a - k, s2a, (-k).toNat, 0)

/-- The tail of `_Py_dg_dtoa` from dtoa.c:2501 on: the small-integer loop or the bignum path. -/
def bigPathV (u' : F64) (mode : Nat) (b : Bigint) (be : Int) (bbits : Nat) (denorm k_check : Bool)
    (b2 s2 : Int) (b5 s5 : Nat) (k ilim ilim1 ndigits : Int) (sign : Bool) : Option DtoaOut :=
  let finish (r : List Nat × Int) : Option DtoaOut :=
    some { digits := r.1.reverse, decpt := r.2 + 1, sign }
  if 0 ≤ be && k ≤ Int_max then
    let ds' := tens k.toNat
    if ndigits < 0 && ilim ≤ 0 then
      if ilim < 0 || F64.le u' (F64.mul (F64.ofInt 5) ds') then
        finish ([], -1 - ndigits)
      else finish ([49], k + 1)
    else finish (smallIntDigits ds' ilim 40 1 u' [] k)
  else
    match dtoaBig u' mode b be bbits denorm k_check b2 s2 b5 s5 k ilim ilim1 ndigits with
    | none => none
    | some r => finish r

def dtoaV (dd : F64) (mode : Nat) (ndigits0 : Int) : Option DtoaOut :=
  let sign := word0 dd &&& Sign_bit != 0
  let u := if sign then setWord0 dd (word0 dd - Sign_bit) else dd
  if (word0 u &&& Exp_mask) == Exp_mask then
    let isInfBits := word1 u == 0 && (word0 u &&& 0xfffff) == 0
    some { digits := if isInfBits then [73, 110, 102, 105, 110, 105, 116, 121] else [78, 97, 78]
           decpt := 9999, sign }
  else if u.isZero then some { digits := [48], decpt := 1, sign }
  else
    let (b, be, bbits) := d2b u
    let (d2', i1, denorm) := tripOf u be bbits
    let (k, k_check) := kOf u d2' i1
    let (b2, s2, b5, s5) := scalesOf bbits i1 k
    let (ilim, ilim1, ndigits) := limitsOf mode ndigits0 k
    let finish (r : List Nat × Int) : Option DtoaOut :=
      some { digits := r.1.reverse, decpt := r.2 + 1, sign }
    let bigPath (u' : F64) : Option DtoaOut :=
      bigPathV u' mode b be bbits denorm k_check b2 s2 b5 s5 k ilim ilim1 ndigits sign
    if 0 ≤ ilim && ilim ≤ Quick_max then
      match dtoaQuick u k ilim ilim1 ndigits k_check with
      | some r => finish r
      | none => bigPath u
    else bigPath u

/-- `dtoaV` with `try_quick` (dtoa.c:2354-2357): false in the debugging modes 6 and 7. -/
def dtoaVq (dd : F64) (mode : Nat) (try_quick : Bool) (ndigits0 : Int) : Option DtoaOut :=
  let sign := word0 dd &&& Sign_bit != 0
  let u := if sign then setWord0 dd (word0 dd - Sign_bit) else dd
  if (word0 u &&& Exp_mask) == Exp_mask then
    let isInfBits := word1 u == 0 && (word0 u &&& 0xfffff) == 0
    some { digits := if isInfBits then [73, 110, 102, 105, 110, 105, 116, 121] else [78, 97, 78]
           decpt := 9999, sign }
  else if u.isZero then some { digits := [48], decpt := 1, sign }
  else
    let (b, be, bbits) := d2b u
    let (d2', i1, denorm) := tripOf u be bbits
    let (k, k_check) := kOf u d2' i1
    let (b2, s2, b5, s5) := scalesOf bbits i1 k
    let (ilim, ilim1, ndigits) := limitsOf mode ndigits0 k
    let finish (r : List Nat × Int) : Option DtoaOut :=
      some { digits := r.1.reverse, decpt := r.2 + 1, sign }
    let bigPath (u' : F64) : Option DtoaOut :=
      bigPathV u' mode b be bbits denorm k_check b2 s2 b5 s5 k ilim ilim1 ndigits sign
    if try_quick && (0 ≤ ilim && ilim ≤ Quick_max) then
      match dtoaQuick u k ilim ilim1 ndigits k_check with
      | some r => finish r
      | none => bigPath u
    else bigPath u

theorem dtoa_eqV : dtoa023 = dtoaV := by
  funext dd mode nd
  rfl

theorem dtoa_eqV0 (dd : F64) (nd : Int) : _Py_dg_dtoa dd 0 nd = dtoaV dd 0 nd := by
  rw [dtoa_eq0, dtoa_eqV]
theorem dtoa_eqV2 (dd : F64) (nd : Int) : _Py_dg_dtoa dd 2 nd = dtoaV dd 2 nd := by
  rw [dtoa_eq2, dtoa_eqV]
theorem dtoa_eqV3 (dd : F64) (nd : Int) : _Py_dg_dtoa dd 3 nd = dtoaV dd 3 nd := by
  rw [dtoa_eq3, dtoa_eqV]

theorem dtoa_eqVq2 (dd : F64) (nd : Int) : _Py_dg_dtoa dd 2 nd = dtoaVq dd 2 true nd := rfl
theorem dtoa_eqVq3 (dd : F64) (nd : Int) : _Py_dg_dtoa dd 3 nd = dtoaVq dd 3 true nd := by
  rw [dtoa_eqV3]; rfl
/-- Mode 6 is mode 2 without the quick path (dtoa.c:2354-2357). -/
theorem dtoa_eqVq6 (dd : F64) (nd : Int) : _Py_dg_dtoa dd 6 nd = dtoaVq dd 2 false nd := by
  unfold _Py_dg_dtoa dtoaVq
  rw [show dtoaMode 6 = (2, false) from rfl]
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rfl
/-- Mode 7 is mode 3 without the quick path (dtoa.c:2354-2357). -/
theorem dtoa_eqVq7 (dd : F64) (nd : Int) : _Py_dg_dtoa dd 7 nd = dtoaVq dd 3 false nd := by
  unfold _Py_dg_dtoa
  rw [show dtoaMode 7 = (3, false) from rfl]
  rfl

open Dk in
/-- The leading part `d2` and exponent `i1` of dtoa.c:2276-2319, for a nonzero finite
positive double: `d2` in `[1, 2)` and `i1 = be + bbits - 1`, with `d2b`'s `be` and `bbits`. -/
theorem trip_facts {u : F64} (us : u.sign = false) (uf : u.isFinite = true) (hz : u.isZero = false) :
    (tripOf u (d2b u).2.1 (d2b u).2.2).1.isFinite = true ∧
    1 ≤ (tripOf u (d2b u).2.1 (d2b u).2.2).1.toRat ∧
    (tripOf u (d2b u).2.1 (d2b u).2.2).1.toRat < 2 ∧
    (tripOf u (d2b u).2.1 (d2b u).2.2).2.1 = (d2b u).2.1 + (d2b u).2.2 - 1 ∧
    -1100 ≤ (tripOf u (d2b u).2.1 (d2b u).2.2).2.1 ∧ (tripOf u (d2b u).2.1 (d2b u).2.2).2.1 ≤ 1100 := by
  unfold tripOf
  rw [i0_eq us]
  by_cases hb : u.bexp = 0
  · simp only [hb, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨a1, a2, a3, a4, a5, -⟩ := k_sub us uf hb hz rfl rfl
    refine ⟨a1, a2, a3, ?_, a4, a5⟩
    simp only [Bias, P]; omega
  · have hb' : (u.bexp != 0) = true := by simp [hb]
    simp only [hb', ↓reduceIte]
    obtain ⟨d2f, d2a, d2b'⟩ := d2_facts (u := u) us
    have hxv := d2_val us uf hb
    obtain ⟨-, hDv, -⟩ := d2bSpec_proven u uf
    obtain ⟨hD1, -, hD3, hD4⟩ := hDv hz
    generalize d2b u = D at hD1 hD3 hD4 ⊢
    obtain ⟨b, be, bbits⟩ := D
    simp only at hD1 hD3 hD4 ⊢
    have hx0 : 0 ≤ u.toRat := by rw [toRat_of_finite uf, us]; exact mantVal_nonneg u
    rw [abs_of_nonneg hx0] at hD1
    have hbb : 1 ≤ bbits := by
      rcases Nat.eq_zero_or_pos bbits with h | h
      · subst h; simp at hD4; omega
      · exact h
    have hpb := pw_pos be
    have e1 : pw (((bbits - 1 : Nat) : Int) + be) ≤ u.toRat := by
      rw [pw_add, pw_natCast, ← hD1]
      exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 hD3) (Rat.le_of_lt hpb)
    have e2 : u.toRat < pw (((bbits - 1 : Nat) : Int) + be + 1) := by
      rw [show ((bbits - 1 : Nat) : Int) + be + 1 = ((bbits : Nat) : Int) + be by omega, pw_add, pw_natCast, ← hD1]
      exact Rat.mul_lt_mul_of_pos_right (Rat.natCast_lt_natCast.2 hD4) hpb
    have e3 : pw ((u.bexp : Int) - Bias) ≤ u.toRat := by
      rw [hxv]; have := pw_pos ((u.bexp : Int) - Bias)
      have := Rat.mul_le_mul_of_nonneg_right d2a (Rat.le_of_lt this); simpa using this
    have e4 : u.toRat < pw ((u.bexp : Int) - Bias + 1) := by
      rw [hxv, pw_succ]; have := pw_pos ((u.bexp : Int) - Bias)
      have := Rat.mul_lt_mul_of_pos_right d2b' this; grind
    have hbe2 := pw_unique e3 e4 e1 e2
    have hbl := bexp_lt u
    have hfin := (isFinite_eq _).1 uf
    refine ⟨d2f, d2a, d2b', by omega, by unfold Bias; omega, by unfold Bias; omega⟩

theorem k_from_ds' {u : F64} (hf : u.isFinite = true) {d : F64} (hd : d.isFinite = true)
    (hd1 : 1 ≤ d.toRat) (hd2 : d.toRat < 2) {i : Int} (hi0 : -1100 ≤ i) (hi1 : i ≤ 1100)
    (h : u.toRat < (10 : Rat) ^ ((Dk.dsF d i).toRat.floor + 1)) :
    u.toRat < (10 : Rat) ^ ((kOf u d i).1 + 1) := Dk.k_from_ds hf hd hd1 hd2 hi0 hi1 h

/-- `dtoa_k_never_small` for `kOf`. -/
theorem k_ns {u : F64} (uf : u.isFinite = true) (us : u.sign = false) (hz : u.isZero = false) :
    u.toRat < (10 : Rat) ^ ((kOf u (tripOf u (d2b u).2.1 (d2b u).2.2).1
      (tripOf u (d2b u).2.1 (d2b u).2.2).2.1).1 + 1) := by
  unfold tripOf
  rw [Dk.i0_eq us]
  by_cases hb : u.bexp = 0
  · simp only [hb, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := Dk.k_sub us uf hb hz rfl rfl
    exact k_from_ds' uf a1 a2 a3 a4 a5 a6
  · have hb' : (u.bexp != 0) = true := by simp [hb]
    simp only [hb', ↓reduceIte]
    obtain ⟨d2f, d2a, d2b'⟩ := Dk.d2_facts (u := u) us
    have hbl := bexp_lt u
    have hfin := (isFinite_eq u).1 uf
    exact k_from_ds' uf d2f d2a d2b' (by unfold Bias; omega) (by unfold Bias; omega) (Dk.k_normal us uf hb)

open Dk in
/-- The `k` of dtoa.c:2322-2330 is at most `floor(ds)`, so at most 1000, and at most 0 when
the binary exponent `i1` is negative. -/
theorem k_up (u : F64) {d : F64} (hd : d.isFinite = true) (hd1 : 1 ≤ d.toRat) (hd2 : d.toRat < 2)
    {i : Int} (hi0 : -1100 ≤ i) (hi1 : i ≤ 1100) :
    (kOf u d i).1 ≤ 1000 ∧ (i ≤ -1 → (kOf u d i).1 ≤ 0) := by
  obtain ⟨f, l, u'⟩ := ds_range hd hd1 hd2 hi0 hi1
  obtain ⟨-, -, hn⟩ := ds_near hd hd1 hd2 hi0 hi1
  have hk1 := k1_floor f l u'
  have hfl := Rat.floor_le (dsF d i).toRat
  have hf1 : (dsF d i).toRat.floor ≤ 1000 := by
    have : (((dsF d i).toRat.floor : Int) : Rat) ≤ ((1000 : Int) : Rat) := by
      push_cast; exact Rat.le_trans hfl u'
    exact Rat.intCast_le_intCast.1 this
  have hf2 : i ≤ -1 → (dsF d i).toRat.floor ≤ 0 := by
    intro hi
    have hiR : (i : Rat) ≤ -1 := by
      have := Rat.intCast_le_intCast.2 hi; push_cast at this; exact this
    have : (dsF d i).toRat < 1 := by unfold dsE q1 q2 q3 at hn; grind
    have : (dsF d i).toRat.floor < 1 := Rat.floor_lt_iff.2 (by push_cast; exact this)
    omega
  unfold kOf
  simp only
  rw [hk1]
  generalize (dsF d i).toRat.floor = K at hf1 hf2
  split
  · split <;> simp only <;> omega
  · simp only; omega

theorem pw_le_toRat {u : F64} (uf : u.isFinite = true) (us : u.sign = false) (hz : u.isZero = false) :
    pw (-1074) ≤ u.toRat := by
  rw [toRat_of_finite uf, us]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hm := mant_pos_of_not_zero hz
  have hl : -1074 ≤ u.lsbExp := by unfold F64.lsbExp; omega
  have a := pw_le hl
  have b : (1 : Rat) ≤ (u.mant : Rat) := by exact_mod_cast hm
  have c := Rat.mul_le_mul_of_nonneg_right b (Rat.le_of_lt (pw_pos u.lsbExp))
  grind

/-- `bigPathV` in mode 2 with `ilim = n >= 1`: the small-integer loop, or the bignum path
under the hypotheses of `dtoaBig2_ok`. -/
theorem bigPathV_ok (u : F64) (b : Bigint) (be : Int) (bbits : Nat) (denorm kc : Bool)
    (b2 s2 : Int) (b5 s5 : Nat) (k n : Int) (sign : Bool) (P : Int → List Nat × Int → Prop)
    (hn : 1 ≤ n)
    (hS : 0 ≤ be → k ≤ 14 → P n (smallIntDigits (tens k.toNat) n 40 1 u [] k))
    (hB : ∀ r : List Nat × Int, DigOK n r.1 → P n r)
    (hb0 : Normal b) (hb20 : 0 ≤ b2) (hs20 : 0 ≤ s2) (hs20' : s2 ≤ 1200) (hs5 : s5 ≤ 1000) (hb5 : b5 < 1024)
    (hlt : ((b.val * 5 ^ b5 : Nat) : Rat) * pw (b2 - s2) < 10 * ((5 ^ s5 : Nat) : Rat)) :
    ∃ r : List Nat × Int, bigPathV u 2 b be bbits denorm kc b2 s2 b5 s5 k n n n sign =
      some { digits := r.1.reverse, decpt := r.2 + 1, sign } ∧ P n r := by
  unfold bigPathV
  by_cases hc : (0 ≤ be && k ≤ Int_max) = true
  · rw [if_pos hc]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have hn' : ¬ (decide (n < 0) && decide (n ≤ 0)) = true := by simp; omega
    simp only [hn', Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl, hS hc.1 (by unfold Int_max at hc; omega)⟩
  · rw [if_neg hc]
    obtain ⟨r, hr, hd⟩ := dtoaBig2_ok u b be bbits denorm kc b2 s2 b5 s5 k n n hb0 hb20 hs20 hs20'
      hs5 hb5 hlt hn
    rw [hr]
    exact ⟨r, rfl, hB r hd⟩

/-- `scalesOf` gives `bigPathV` what `dtoaBig2_ok` asks: nonnegative shifts, `s2 <= 1200`,
and `b / S < 10` when `b * 2 ** be < 10 ** (k + 1)`. -/
theorem scales_ok (bbits : Nat) (be i1 k : Int) (b : Nat) (hi : i1 = be + bbits - 1)
    (hbe : -1074 ≤ be) (hk0 : -324 ≤ k) (hk1 : k ≤ 1000) (hk2 : 1 ≤ k → -52 ≤ be)
    (hx : (b : Rat) * pw be < (10 : Rat) ^ (k + 1)) :
    0 ≤ (scalesOf bbits i1 k).1 ∧ 0 ≤ (scalesOf bbits i1 k).2.1 ∧ (scalesOf bbits i1 k).2.1 ≤ 1200 ∧
    (scalesOf bbits i1 k).2.2.2 ≤ 1000 ∧ (scalesOf bbits i1 k).2.2.1 < 1024 ∧
    ((b * 5 ^ (scalesOf bbits i1 k).2.2.1 : Nat) : Rat) * pw ((scalesOf bbits i1 k).1 - (scalesOf bbits i1 k).2.1) <
      10 * ((5 ^ (scalesOf bbits i1 k).2.2.2 : Nat) : Rat) := by
  have hj : (bbits : Int) - i1 - 1 = -be := by omega
  unfold scalesOf
  simp only [hj]
  have hA : ∀ AB : Int × Int, (if 0 ≤ -be then (0, -be) else (- -be, 0)) = AB →
      0 ≤ AB.1 ∧ 0 ≤ AB.2 ∧ AB.1 - AB.2 = be ∧ AB.2 ≤ 1074 ∧ (-52 ≤ be → AB.2 ≤ 52) := by
    intro AB h; subst h; split <;> simp <;> omega
  obtain ⟨a1, a2, a3, a4, a5⟩ := hA _ rfl
  generalize (if 0 ≤ -be then (0, -be) else (- -be, 0)) = AB at a1 a2 a3 a4 a5
  obtain ⟨b2a, s2a⟩ := AB
  simp only at a1 a2 a3 a4 a5 ⊢
  have h10 : (10 : Rat) ≠ 0 := by decide
  by_cases hk : 0 ≤ k
  · simp only [hk, ↓reduceIte, Nat.pow_zero, Nat.mul_one]
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    simp only [Int.toNat_natCast]
    refine ⟨a1, by omega, ?_, by omega, by omega, ?_⟩
    · by_cases h1 : 1 ≤ (m : Int)
      · have := a5 (hk2 h1); omega
      · omega
    · rw [show b2a - (s2a + (m : Int)) = be + -(m : Int) by omega, pw_add, ← Rat.mul_assoc]
      rw [show (m : Int) + 1 = ((m + 1 : Nat) : Int) by omega, Dk.z10_nat] at hx
      have e10 : ((10 ^ (m + 1) : Nat) : Rat) = 10 * ((5 ^ m : Nat) : Rat) * ((2 ^ m : Nat) : Rat) := by
        rw [Nat.pow_succ, show (10 : Nat) = 5 * 2 from rfl, Nat.mul_pow]; push_cast; grind
      rw [e10] at hx
      have := Rat.mul_lt_mul_of_pos_right hx (pw_pos (-(m : Int)))
      rw [Rat.mul_assoc (10 * _), ← pw_natCast, ← pw_add, show (m : Int) + -(m : Int) = 0 by omega,
        pw_zero, Rat.mul_one] at this
      exact this
  · simp only [hk, ↓reduceIte, Nat.pow_zero]
    obtain ⟨m, hm⟩ : ∃ m : Nat, k = -(m : Int) := ⟨(-k).toNat, by omega⟩
    subst hm
    simp only [Int.neg_neg, Int.toNat_natCast]
    refine ⟨by omega, a2, by omega, by omega, by omega, ?_⟩
    rw [show b2a - -(m : Int) - s2a = be + (m : Int) by omega, pw_add]
    have e : (10 : Rat) ^ (-(m : Int) + 1) * (10 : Rat) ^ ((m : Nat) : Int) = 10 := by
      rw [← Rat.zpow_add h10, show -(m : Int) + 1 + (m : Int) = 1 by omega]; simp
    rw [Dk.z10_nat] at e
    have e10 : ((10 ^ m : Nat) : Rat) = ((5 ^ m : Nat) : Rat) * ((2 ^ m : Nat) : Rat) := by
      rw [show (10 : Nat) = 5 * 2 from rfl, Nat.mul_pow]; push_cast; rfl
    have := Rat.mul_lt_mul_of_pos_right hx (show (0 : Rat) < ((10 ^ m : Nat) : Rat) by
      have : 0 < 10 ^ m := Nat.pow_pos (by decide); exact_mod_cast this)
    rw [e, e10, ← pw_natCast] at this
    have e2 : ((b * 5 ^ m : Nat) : Rat) * (pw be * pw (m : Int)) =
        (b : Rat) * pw be * (((5 ^ m : Nat) : Rat) * pw (m : Int)) := by push_cast; grind
    rw [e2]; simpa using this

/-- `d2b`'s `b` has at most 53 bits. -/
theorem bbits_le {u : F64} (uf : u.isFinite = true) (us : u.sign = false) (hz : u.isZero = false) :
    (d2b u).2.2 ≤ 53 := by
  obtain ⟨-, hDv, -⟩ := d2bSpec_proven u uf
  obtain ⟨hD1, -, hD3, -⟩ := hDv hz
  have hbe := Dt.be_ge uf us hz
  have hx0 : 0 ≤ u.toRat := by rw [toRat_of_finite uf, us]; exact mantVal_nonneg u
  rw [abs_of_nonneg hx0, toRat_of_finite uf, us] at hD1
  simp only [Bool.false_eq_true, ↓reduceIte] at hD1
  generalize d2b u = D at hD1 hD3 hbe ⊢
  obtain ⟨b, be, bb⟩ := D
  simp only at hD1 hD3 hbe ⊢
  have h5 := Dk.pw_move hD1.symm
  obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ be - u.lsbExp by omega)
  rw [ht, pw_natCast] at h5
  have h6 : u.mant = b.val * 2 ^ t := by exact_mod_cast h5
  have hm : u.mant < 2 ^ 53 := by
    have := frac_lt u; unfold F64.mant; split <;> omega
  have hb : b.val ≤ u.mant := by rw [h6]; exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have : 2 ^ (bb - 1) < 2 ^ 53 := by omega
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1 this
  omega

open Dk Dt in
/-- `_Py_dg_dtoa` in mode 2 for every finite `x`, with the three ways the digits come back
kept apart: the floating-point quick path (dtoa.c:2401-2497), the small-integer loop
(:2501-2541) and the bignum path (:2543-2787). Whatever property `P` of the reversed digits
and `k` each path gives, the call returns and has it; the bignum path always gives `DigOK`. -/
theorem dtoa2_top (x : F64) (nd : Int) (hx : x.isFinite = true) (P : Int → List Nat × Int → Prop)
    (h0 : ∀ m, 1 ≤ m → P m ([48], 0))
    (hQ : ∀ (k : Int) (kc : Bool) (ilim : Int) (r : List Nat × Int), x.abs.isZero = false →
      kOf x.abs (tripOf x.abs (d2b x.abs).2.1 (d2b x.abs).2.2).1
        (tripOf x.abs (d2b x.abs).2.1 (d2b x.abs).2.2).2.1 = (k, kc) →
      1 ≤ ilim → ilim ≤ 14 → dtoaQuick x.abs k ilim ilim ilim kc = some r → P ilim r)
    (hS : ∀ (k : Int) (kc : Bool) (ilim : Int), x.abs.isZero = false →
      kOf x.abs (tripOf x.abs (d2b x.abs).2.1 (d2b x.abs).2.2).1
        (tripOf x.abs (d2b x.abs).2.1 (d2b x.abs).2.2).2.1 = (k, kc) →
      0 ≤ (d2b x.abs).2.1 → k ≤ 14 → 1 ≤ ilim →
      P ilim (smallIntDigits (tens k.toNat) ilim 40 1 x.abs [] k))
    (hB : ∀ ilim (r : List Nat × Int), 1 ≤ ilim → DigOK ilim r.1 → P ilim r) :
    ∃ (out : DtoaOut) (r : List Nat × Int), _Py_dg_dtoa x 2 nd = some out ∧
      out.digits = r.1.reverse ∧ out.decpt = r.2 + 1 ∧ P (if nd ≤ 0 then 1 else nd) r := by
  obtain ⟨us, uf, uv⟩ := abs_facts hx
  have hexp : (word0 x.abs &&& Exp_mask == Exp_mask) = false := by
    rw [exp_word us]; have := (isFinite_eq _).1 uf; simp [Exp_mask]; omega
  have hn : 1 ≤ (if nd ≤ 0 then 1 else nd) := by split <;> omega

  rw [dtoa_eqV2]
  unfold dtoaV
  simp only [sign_word, clear_sign, hexp, Bool.false_eq_true, ↓reduceIte]
  by_cases hz : x.abs.isZero = true
  · rw [if_pos hz]; exact ⟨_, ([48], 0), rfl, rfl, rfl, h0 _ hn⟩
  rw [if_neg hz]
  have hz' : x.abs.isZero = false := by simpa using hz
  obtain ⟨tf, t1, t2, ti, ti0, ti1⟩ := trip_facts us uf hz'
  have hK := k_ns uf us hz'
  have hlow := pw_le_toRat uf us hz'
  obtain ⟨hDn, hDv, -⟩ := d2bSpec_proven x.abs uf
  obtain ⟨hD1, -, hD3, hD4⟩ := hDv hz'
  have hbe := be_ge uf us hz'
  have hQ' := fun k kc ilim r => hQ k kc ilim r hz'
  have hS' := fun k kc ilim => hS k kc ilim hz'
  clear hQ hS
  generalize hT : tripOf x.abs (d2b x.abs).2.1 (d2b x.abs).2.2 = T at tf t1 t2 ti ti0 ti1 hK hQ' hS' ⊢
  obtain ⟨d2', i1, denorm⟩ := T
  simp only at tf t1 t2 ti ti0 ti1 hK hQ' hS' ⊢
  obtain ⟨ku1, ku2⟩ := k_up x.abs tf t1 t2 ti0 ti1
  generalize hKK : kOf x.abs d2' i1 = KK at hK hQ' hS' ku1 ku2 ⊢
  obtain ⟨k, kc⟩ := KK
  simp only at hK hQ' hS' ku1 ku2 ⊢
  have hL : limitsOf 2 nd k = (if nd ≤ 0 then 1 else nd, if nd ≤ 0 then 1 else nd, if nd ≤ 0 then 1 else nd) := by
    simp [limitsOf]
  rw [hL]
  simp only
  generalize (if nd ≤ 0 then 1 else nd) = n at hn ⊢
  generalize hDD : d2b x.abs = D at hDn hD1 hD3 hD4 hbe ti hS' ⊢
  obtain ⟨b, be, bbits⟩ := D
  simp only at hDn hD1 hD3 hD4 hbe ti hS' ⊢
  have hbb : bbits ≤ 53 := by have := bbits_le uf us hz'; rw [hDD] at this; exact this
  have hk0 : -324 ≤ k := by
    apply Int.not_lt.1; intro hc
    have a1 := Dk.ten_le (show k + 1 ≤ -324 by omega)
    have a2 : (10 : Rat) ^ (-324 : Int) < pw (-1074) := by decide +kernel
    grind
  have hk2 : 1 ≤ k → -52 ≤ be := by
    intro h; have := mt ku2 (by omega); omega
  have hx0 : 0 ≤ x.abs.toRat := by rw [toRat_of_finite uf, us]; exact mantVal_nonneg x.abs
  rw [abs_of_nonneg hx0] at hD1
  have hx : (b.val : Rat) * pw be < (10 : Rat) ^ (k + 1) := by rw [hD1]; exact hK
  have hbe' : -1074 ≤ be := by have : -1074 ≤ x.abs.lsbExp := by unfold F64.lsbExp; omega
                               omega
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := scales_ok bbits be i1 k b.val ti hbe' hk0 ku1 hk2 hx
  obtain ⟨r0, hr0, hp0⟩ := bigPathV_ok x.abs b be bbits denorm kc (scalesOf bbits i1 k).1
    (scalesOf bbits i1 k).2.1 (scalesOf bbits i1 k).2.2.1 (scalesOf bbits i1 k).2.2.2 k n x.sign P hn
    (fun h1 h2 => hS' k kc n rfl h1 h2 hn) (fun r hr => hB n r hn hr) hDn s1 s2 s3 s4 s5 s6
  split
  · rename_i hq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
    split
    · rename_i r hr
      exact ⟨_, r, rfl, rfl, rfl, hQ' k kc n r rfl hn (by unfold Quick_max at hq; omega) hr⟩
    · exact ⟨_, r0, hr0, rfl, rfl, hp0⟩
  · exact ⟨_, r0, hr0, rfl, rfl, hp0⟩

/-- `_Py_dg_dtoa` in mode 2 returns for every finite `x` and every `ndigits` (the model never
runs out of fuel): the quick path falls back to the bignum path when it fails, the
small-integer loop has no failure exit, and the bignum loop returns because the `k` estimate is
never too small (`dtoa_k_never_small`), for negative `k` and subnormals too. -/
theorem dtoa_mode2_some (x : F64) (nd : Int) (hx : x.isFinite = true) :
    (_Py_dg_dtoa x 2 nd).isSome = true := by
  obtain ⟨out, r, h, -⟩ := dtoa2_top x nd hx (fun _ _ => True) (fun _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
  rw [h]; rfl

theorem le_div' {a b c : Rat} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  constructor
  · intro h; exact Rat.not_lt.1 fun h2 => Rat.not_le.2 ((Rat.div_lt_iff hc).2 h2) h
  · intro h; exact Rat.not_lt.1 fun h2 => Rat.not_le.2 ((Rat.div_lt_iff hc).1 h2) h

theorem div_le' {a b c : Rat} (hc : 0 < c) : b / c ≤ a ↔ b ≤ a * c := by
  constructor
  · intro h; exact Rat.not_lt.1 fun h2 => Rat.not_le.2 ((Rat.lt_div_iff hc).2 h2) h
  · intro h; exact Rat.not_lt.1 fun h2 => Rat.not_le.2 ((Rat.lt_div_iff hc).1 h2) h

theorem smallInt_step {u ds : F64} {U D : Nat} (hu : HasVal u (U : Rat)) (hd : HasVal ds (D : Rat))
    (hD1 : 1 ≤ D) (hD48 : D < 2 ^ 48) (hU : U < 10 * D) :
    (F64.div u ds).truncInt = ((U / D : Nat) : Int) := by
  obtain ⟨hfu, hu'⟩ := hu
  obtain ⟨hfd, hd'⟩ := hd
  have hz : ds.isZero = false := by rw [isZero_of_hasVal ⟨hfd, hd'⟩]; simp; omega
  rw [div_of_finite hfu hfd hz, hu', hd']
  have hL : U / D < 10 := (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)
  have hm1 : U / D * D ≤ U := Nat.div_mul_le_self U D
  have hm2 : U < (U / D + 1) * D := by
    have := Nat.lt_div_mul_add (a := U) (b := D) (by omega); rw [Nat.add_mul, Nat.one_mul]; omega
  generalize U / D = L at hL hm1 hm2 ⊢
  have hDp : (0 : Rat) < (D : Rat) := by exact_mod_cast (show 0 < D by omega)
  have hlo : (L : Rat) ≤ (U : Rat) / (D : Rat) := by
    rw [le_div' hDp]; exact_mod_cast hm1
  have hhi : (U : Rat) / (D : Rat) ≤ (((2 ^ 48 * (L + 1) - 1 : Nat) : Rat)) * pw (-48) := by
    rw [div_le' hDp]
    have p48 : pw (-48) = 1 / 281474976710656 := by decide +kernel
    rw [p48]
    have h1 : U + 1 ≤ (L + 1) * D := hm2
    have h2 : ((2 ^ 48 * (L + 1) - 1 : Nat) : Rat) = 281474976710656 * ((L : Rat) + 1) - 1 := by
      have e : 2 ^ 48 * (L + 1) - 1 + 1 = 281474976710656 * (L + 1) := by omega
      have e' : (((2 ^ 48 * (L + 1) - 1 : Nat) : Rat)) + 1 = 281474976710656 * ((L : Rat) + 1) := by
        exact_mod_cast e
      grind
    have h3 : ((U : Rat) + 1) ≤ ((L : Rat) + 1) * (D : Rat) := by exact_mod_cast h1
    have h4 : (281474976710656 : Rat) ≥ (D : Rat) := by
      have : D ≤ 281474976710656 := by omega
      exact_mod_cast this
    rw [h2]
    grind
  have r1 : Rep binary64 ((L : Rat)) := by
    have := Dk.rep_dy L 0 (by omega) (by decide); rwa [pw_zero, Rat.mul_one] at this
  have r2 := Dk.rep_dy (2 ^ 48 * (L + 1) - 1) (-48) (by omega) (by decide)
  obtain ⟨f, a, b⟩ := Dk.rnd_bound (u.sign != ds.sign) r1 r2 hlo hhi
    (Dk.lim_of_le (B := 10) (by grind) (by
      rw [div_le' hDp]; have : U ≤ 10 * D := by omega
      have : (U : Rat) ≤ 10 * (D : Rat) := by exact_mod_cast this
      grind) (by decide))
  rw [truncInt_of_nonneg (hasVal_self f) (Rat.le_trans (by exact_mod_cast Nat.zero_le L) a)]
  apply Dk.flr_eq_of
  · push_cast; exact a
  · have p48 : pw (-48) = 1 / 281474976710656 := by decide +kernel
    have h2 : ((2 ^ 48 * (L + 1) - 1 : Nat) : Rat) = 281474976710656 * ((L : Rat) + 1) - 1 := by
      have e : 2 ^ 48 * (L + 1) - 1 + 1 = 281474976710656 * (L + 1) := by omega
      have e' : (((2 ^ 48 * (L + 1) - 1 : Nat) : Rat)) + 1 = 281474976710656 * ((L : Rat) + 1) := by
        exact_mod_cast e
      grind
    rw [p48, h2] at b
    push_cast
    grind

theorem nat_hasVal_ofInt (n : Nat) (h : n < 2 ^ 53) : HasVal (F64.ofInt (n : Int)) (n : Rat) := by
  obtain ⟨a, b⟩ := ofInt_hasVal (n := (n : Int)) (by simpa using h)
  exact ⟨a, by rw [b]; exact Rat.intCast_natCast n⟩

theorem smallInt_ok {ds : F64} {D : Nat} (hd : HasVal ds (D : Rat)) (hD1 : 1 ≤ D) (hD48 : D < 2 ^ 48)
    (ilim : Int) : ∀ (fuel i : Nat) (u : F64) (s : List Nat) (k : Int) (U : Nat),
    HasVal u (U : Rat) → U < 10 * D → (∀ c ∈ s, isDigit c = true) → s.length + 1 = i →
    (i : Int) ≤ ilim → DigOK ilim (smallIntDigits ds ilim fuel i u s k).1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro i u s k U _ _ hs hi hil
    simp only [smallIntDigits]
    exact ⟨hs, by omega⟩
  | succ f ih =>
    intro i u s k U hu hU hs hi hil
    simp only [smallIntDigits]
    rw [smallInt_step hu hd hD1 hD48 hU]
    have hL : U / D < 10 := (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)
    have hm1 : U / D * D ≤ U := Nat.div_mul_le_self U D
    have hm2 : U - U / D * D < D := by
      have := Nat.lt_div_mul_add (a := U) (b := D) (by omega); omega
    generalize U / D = L at hL hm1 hm2 ⊢
    have hLD : HasVal (F64.mul (F64.ofInt (L : Int)) ds) ((L : Rat) * (D : Rat)) :=
      mul_hasVal (nat_hasVal_ofInt L (by omega)) hd (N := L * D) (e := 0) (by omega) (by decide)
        (by decide) (by rw [pw_zero, Rat.mul_one]; push_cast; rfl)
    have h1 : HasVal (F64.sub u (F64.mul (F64.ofInt (L : Int)) ds)) ((U : Rat) - (L : Rat) * (D : Rat)) :=
      sub_hasVal hu hLD (N := U - L * D) (e := 0) (by omega) (by decide) (by decide) (by
        rw [pw_zero, Rat.mul_one]
        have : U - L * D + L * D = U := by omega
        have : ((U - L * D : Nat) : Rat) + (L : Rat) * (D : Rat) = (U : Rat) := by exact_mod_cast this
        grind)
    have e1 : (U : Rat) - (L : Rat) * (D : Rat) = ((U - L * D : Nat) : Rat) := by
      have : U - L * D + L * D = U := by omega
      have : ((U - L * D : Nat) : Rat) + (L : Rat) * (D : Rat) = (U : Rat) := by exact_mod_cast this
      grind
    rw [e1] at h1
    have hs' : ∀ c ∈ (48 + (L : Int).toNat) :: s, isDigit c = true := by
      intro c hc
      simp only [List.mem_cons] at hc
      rcases hc with hc | hc
      · subst hc; simp [isDigit]; omega
      · exact hs c hc
    rw [isZero_of_hasVal h1]
    split
    · exact ⟨hs', by simp; omega⟩
    split
    · split
      · obtain ⟨a, b⟩ := bumpUp_ok ((48 + (L : Int).toNat) :: s) k (by simp) hs'
        exact ⟨a, by simp at b ⊢; omega⟩
      · obtain ⟨a, b⟩ := strip_ok ((48 + (L : Int).toNat) :: s) hs'
        exact ⟨a, by simp [stripTrailingZeros] at a b ⊢; omega⟩
    · rename_i hne
      apply ih (i + 1) _ _ k (10 * (U - L * D)) _ (by omega) hs' (by simp; omega)
        (by simp at hne; omega)
      have := mul_hasVal h1 (nat_hasVal_ofInt 10 (by decide)) (N := 10 * (U - L * D)) (e := 0)
        (by omega) (by decide) (by decide) (by rw [pw_zero, Rat.mul_one]; push_cast; grind)
      obtain ⟨t1, t2⟩ := this
      exact ⟨t1, by
        have t2' : ((u.sub ((ofInt (L : Int)).mul ds)).mul (ofInt 10)).toRat = ((U - L * D : Nat) : Rat) * ((10 : Nat) : Rat) := t2
        rw [t2']; push_cast; grind⟩

open Dk in
/-- For `u >= 1` the `k` of dtoa.c:2322-2330 is nonnegative. -/
theorem k_nonneg {u : F64} (uf : u.isFinite = true) (h1 : 1 ≤ u.toRat) {d : F64} (hd : d.isFinite = true)
    (hd1 : 1 ≤ d.toRat) (hd2 : d.toRat < 2) {i : Int} (hi0 : 0 ≤ i) (hi1 : i ≤ 1100) :
    0 ≤ (kOf u d i).1 := by
  obtain ⟨f, l, u'⟩ := ds_range hd hd1 hd2 (by omega) hi1
  obtain ⟨-, hn, -⟩ := ds_near hd hd1 hd2 (i := i) (by omega) hi1
  have hk1 := k1_floor f l u'
  have hiR : (0 : Rat) ≤ (i : Rat) := by
    have := Rat.intCast_le_intCast.2 hi0; push_cast at this; exact this
  have hpos : 0 ≤ (dsF d i).toRat := by unfold dsE q1 q2 q3 at hn; grind
  have hf0 : 0 ≤ (dsF d i).toRat.floor := Rat.le_floor_iff.2 (by push_cast; exact hpos)
  unfold kOf
  simp only
  rw [hk1]
  generalize (dsF d i).toRat.floor = K at hf0
  split
  · split
    · rename_i hc hl
      by_cases e : K = 0
      · subst e
        exfalso
        have h10 : (tens (0 : Int).toNat).isFinite = true ∧ (tens (0 : Int).toNat).toRat = 1 := by
          unfold tens; decide +kernel
        rw [lt_of_finite uf h10.1, h10.2] at hl
        simp at hl
        exact absurd h1 (Rat.not_le.2 hl)
      · simp only; omega
    · simp only; omega
  · simp only; omega

/-- The small-integer loop of dtoa.c:2501-2541 in mode 2 (`ilim >= 1`, `x` an integer below
`10 ** 15`): every quotient `u / ds` is truncated to the exact digit, because `u` and `ds` are
integers below `2 ** 53` and `u / ds` is at least `10 ** -14` away from the next integer, so
every character is a digit and there are at most `ilim` of them. -/
theorem small_ok (x : F64) (hx : x.isFinite = true) : ∀ (k : Int) (kc : Bool) (ilim : Int),
    x.abs.isZero = false →
    kOf x.abs (tripOf x.abs (d2b x.abs).2.1 (d2b x.abs).2.2).1
      (tripOf x.abs (d2b x.abs).2.1 (d2b x.abs).2.2).2.1 = (k, kc) →
    0 ≤ (d2b x.abs).2.1 → k ≤ 14 → 1 ≤ ilim →
    DigOK ilim (smallIntDigits (tens k.toNat) ilim 40 1 x.abs [] k).1 := by
  intro k kc ilim hz hKK hbe hk14 hil
  obtain ⟨us, uf, uv⟩ := Dk.abs_facts hx
  have hK := k_ns uf us hz
  obtain ⟨tf, t1, t2, ti, ti0, ti1⟩ := trip_facts us uf hz
  obtain ⟨hDn, hDv, -⟩ := d2bSpec_proven x.abs uf
  obtain ⟨hD1, -, hD3, hD4⟩ := hDv hz
  have hx0 : 0 ≤ x.abs.toRat := by rw [toRat_of_finite uf, us]; exact mantVal_nonneg x.abs
  rw [abs_of_nonneg hx0] at hD1
  generalize hT : tripOf x.abs (d2b x.abs).2.1 (d2b x.abs).2.2 = T at tf t1 t2 ti ti0 ti1 hK hKK
  obtain ⟨d2', i1, dn⟩ := T
  simp only at tf t1 t2 ti ti0 ti1 hK hKK
  generalize hDD : d2b x.abs = D at hD1 hD3 hD4 ti hbe hT
  obtain ⟨b, be, bbits⟩ := D
  simp only at hD1 hD3 hD4 ti hbe
  have hbb : 1 ≤ bbits := by
    rcases Nat.eq_zero_or_pos bbits with h | h
    · subst h; simp at hD4; omega
    · exact h
  have hb1 : 1 ≤ b.val := Nat.le_trans (Nat.one_le_two_pow) hD3
  obtain ⟨E, rfl⟩ := Int.eq_ofNat_of_zero_le hbe
  have hU : x.abs.toRat = ((b.val * 2 ^ E : Nat) : Rat) := by
    rw [← hD1, pw_natCast]; push_cast; rfl
  have h1 : 1 ≤ x.abs.toRat := by
    rw [hU]; have : 1 ≤ b.val * 2 ^ E := Nat.le_trans hb1 (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    exact_mod_cast this
  have hk0 := k_nonneg uf h1 tf t1 t2 (by omega) ti1
  rw [hKK] at hk0 hK
  simp only at hk0 hK
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk0
  simp only [Int.toNat_natCast]
  obtain ⟨tf', tv'⟩ := tens_exact m (by omega)
  have hD48 : 10 ^ m < 2 ^ 48 := by
    have : 10 ^ m ≤ 10 ^ 14 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  apply smallInt_ok (D := 10 ^ m) ⟨tf', tv'⟩ (Nat.one_le_pow _ _ (by decide)) hD48 ilim 40 1 x.abs [] m
    (b.val * 2 ^ E) ⟨uf, hU⟩ _ (by simp) rfl (by simpa using hil)
  rw [hU, show (m : Int) + 1 = ((m + 1 : Nat) : Int) by omega, Dk.z10_nat] at hK
  have := Rat.natCast_lt_natCast.1 hK
  rw [Nat.pow_succ] at this; omega

end D2

end PyLean.Binary64
