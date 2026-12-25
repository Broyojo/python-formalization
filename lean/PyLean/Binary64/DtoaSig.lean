import PyLean.Binary64.DtoaQuickRound
import PyLean.Binary64.DtoaShortest

/-!
Significance of what `_Py_dg_dtoa` returns in modes 2 and 3 (dtoa.c:2197-2814): the leading
digit is not `0`, so `decpt` is the decimal exponent of the rounded value plus one.

* `Shape kk n r`: every digit loop ends with at most `n` digits and `k = kk`, or, after a
  carry through nines in `bump_up`/`roundoff` (dtoa.c:2520-2527, :2775-2782), the single digit
  `1` and `k = kk + 1` (`bumpUp_shape`, `quickDigits_shape`, `fixedDigits_shape`,
  `smallIntDigits_shape`).
* `sig_fin`: a result of that shape whose value is `M * 10 ** (kk + 1 - n)` with
  `M >= 10 ** (n - 1)` has a nonzero leading digit: `10 ** k <= value < 10 ** (k + 1)`.
* `fixedDigits_gen`: the bignum loop (dtoa.c:2756-2787) for any `ilim`, also beyond its fuel,
  when the rest reaches zero first (the exact expansion of a double is finite).
-/

namespace PyLean.Binary64
open F64 Bigint

namespace DSig

open DF

/-- How every digit loop ends: `k` unchanged and at most `n` digits, or a carry through
nines leaving `1` and `k + 1`. -/
def Shape (kk n : Int) (r : List Nat × Int) : Prop :=
  (r.2 = kk ∧ (r.1.length : Int) ≤ n) ∨ r = ([49], kk + 1)

theorem bumpUp_shape : ∀ (s : List Nat) (k : Int),
    ((bumpUp s k).2 = k ∧ (bumpUp s k).1.length ≤ s.length) ∨ bumpUp s k = ([49], k + 1)
  | [], k => Or.inr rfl
  | d :: ds, k => by
    unfold bumpUp
    by_cases h57 : d = 57
    · subst h57
      simp only [beq_self_eq_true, ↓reduceIte]
      cases ds with
      | nil => exact Or.inr rfl
      | cons e es =>
        simp only
        rcases bumpUp_shape (e :: es) k with h | h
        · left; exact ⟨h.1, by simp at h ⊢; omega⟩
        · right; exact h
    · simp only [show (d == 57) = false by simpa using h57, Bool.false_eq_true, ↓reduceIte]
      left; simp

theorem shape_bump {s : List Nat} {k n : Int} (hl : (s.length : Int) ≤ n) : Shape k n (bumpUp s k) := by
  rcases bumpUp_shape s k with h | h
  · left; exact ⟨h.1, by have := h.2; omega⟩
  · right; exact h

theorem shape_strip {s : List Nat} {k n : Int} (hl : (s.length : Int) ≤ n) :
    Shape k n (stripTrailingZeros s, k) := by
  left
  refine ⟨rfl, ?_⟩
  have h2 : (stripTrailingZeros s).length ≤ s.length := by
    unfold stripTrailingZeros; exact (List.dropWhile_sublist _).length_le
  simp only
  omega

/-- The quick digit loop of dtoa.c:2475-2490 ends in shape. -/
theorem quickDigits_shape (eps : F64) : ∀ (fuel : Nat) (n : Int) (i : Nat) (u : F64) (s : List Nat)
    (k : Int) (r : List Nat × Int), quickDigits eps fuel n i u s k = some r →
    s.length + 1 = i → (i : Int) ≤ n → Shape k n r := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ h; simp [quickDigits] at h
  | succ fuel ih =>
    intro n i u s k r h hl hi
    unfold quickDigits at h
    simp only at h
    have hl' : (((48 + u.truncInt.toNat) :: s).length : Int) ≤ n := by simp; omega
    by_cases hz : (F64.sub u (F64.ofInt u.truncInt)).isZero = true
    · simp only [hz, ↓reduceIte, beq_self_eq_true] at h
      split at h
      · cases h; exact shape_bump hl'
      · split at h
        · cases h; exact shape_strip hl'
        · cases h
    · simp only [hz, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hin : (i : Int) = n
      · rw [if_pos (by simp [hin])] at h
        split at h
        · cases h; exact shape_bump hl'
        · split at h
          · cases h; exact shape_strip hl'
          · cases h
      · rw [if_neg (by simp [hin])] at h
        exact ih n (i + 1) _ _ k r h (by simp; omega) (by omega)

/-- The bignum digit loop of dtoa.c:2756-2787 ends in shape. -/
theorem fixedDigits_shape (S : Bigint) (ilim : Int) : ∀ (fuel i : Nat) (b : Bigint) (s : List Nat)
    (k : Int) (r : List Nat × Int), fixedDigits S ilim fuel i b s k = some r →
    s.length + 1 = i → (i : Int) ≤ ilim → Shape k ilim r := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ h; simp [fixedDigits] at h
  | succ fuel ih =>
    intro i b s k r h hl hi
    unfold fixedDigits at h
    simp only at h
    have hl' : ((((quorem b S).1 + 48) :: s).length : Int) ≤ ilim := by simp; omega
    split at h
    · cases h; left; exact ⟨rfl, hl'⟩
    · split at h
      · split at h
        · cases h; exact shape_bump hl'
        · cases h; exact shape_strip hl'
      · rename_i hc
        exact ih (i + 1) _ _ k r h (by simp; omega) (by omega)

/-- The small-integer loop of dtoa.c:2510-2539 ends in shape. -/
theorem smallIntDigits_shape (ds : F64) (ilim : Int) : ∀ (fuel i : Nat) (u : F64) (s : List Nat)
    (k : Int), s.length + 1 = i → (i : Int) ≤ ilim → Shape k ilim (smallIntDigits ds ilim fuel i u s k) := by
  intro fuel
  induction fuel with
  | zero => intro i u s k hl hi; left; exact ⟨rfl, by show (s.length : Int) ≤ ilim; omega⟩
  | succ fuel ih =>
    intro i u s k hl hi
    unfold smallIntDigits
    simp only
    have hl'' : (((48 + (F64.div u ds).truncInt.toNat) :: s).length : Int) ≤ ilim := by simp; omega
    split
    · left; exact ⟨rfl, hl''⟩
    · split
      · split
        · exact shape_bump hl''
        · exact shape_strip hl''
      · rename_i _ h2
        have : (i : Int) ≠ ilim := by simpa using h2
        exact ih (i + 1) _ _ k (by rw [List.length_cons]; omega) (by omega)

/-! ## A result of that shape has a nonzero leading digit -/

theorem revVal_lt : ∀ s : List Nat, AllDig s → revVal s < 10 ^ s.length
  | [], _ => by simp [revVal]
  | d :: s, h => by
    have hd := h d (by simp)
    simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq] at hd
    have := revVal_lt s (fun c hc => h c (by simp [hc]))
    simp only [revVal, List.length_cons, Nat.pow_succ]
    omega

/-- A result of the loops' shape, with value `M * 10 ** (kk + 1 - n)` and
`M >= 10 ** (n - 1)`, has between 1 and `n` digits and a nonzero leading digit:
`10 ** k <= value < 10 ** (k + 1)`. -/
theorem sig_fin {n kk : Int} {M : Int} {r : List Nat × Int} (hn : 1 ≤ n) (hd : AllDig r.1)
    (hsh : Shape kk n r) (hv : outVal r = (M : Rat) * (10 : Rat) ^ (kk + 1 - n))
    (hM : (10 : Rat) ^ (n - 1) ≤ (M : Rat)) :
    1 ≤ r.1.length ∧ (r.1.length : Int) ≤ n ∧ (10 : Rat) ^ r.2 ≤ outVal r ∧
      outVal r < (10 : Rat) ^ (r.2 + 1) := by
  rcases hsh with ⟨h2, hl⟩ | h
  · obtain ⟨s, k⟩ := r
    simp only at h2 hl hd hv ⊢
    subst h2
    have hR : revVal s + 1 ≤ 10 ^ s.length := revVal_lt s hd
    have hRr : ((revVal s : Nat) : Rat) + 1 ≤ ((10 ^ s.length : Nat) : Rat) := by exact_mod_cast hR
    have hp := t10_pos (k + 1 - (s.length : Int))
    have e1 : ((10 ^ s.length : Nat) : Rat) * (10 : Rat) ^ (k + 1 - (s.length : Int)) = (10 : Rat) ^ (k + 1) := by
      rw [← Dk.z10_nat, ← t10_add]; congr 1; omega
    have hlow : (10 : Rat) ^ k ≤ outVal (s, k) := by
      rw [hv]
      have := Rat.mul_le_mul_of_nonneg_right hM (Rat.le_of_lt (t10_pos (k + 1 - n)))
      rw [← t10_add, show n - 1 + (k + 1 - n) = k by omega] at this
      exact this
    refine ⟨?_, hl, hlow, ?_⟩
    · rcases Nat.eq_zero_or_pos s.length with h0 | h0
      · exfalso
        have : s = [] := List.length_eq_zero_iff.1 h0
        subst this
        have hz : outVal ([], k) = 0 := by simp [outVal, revVal]
        have := t10_pos k
        grind
      · exact h0
    · simp only [outVal]
      have := Rat.mul_le_mul_of_nonneg_right hRr (Rat.le_of_lt hp)
      rw [e1] at this
      grind
  · subst h
    have e := outVal_one kk
    rw [Rat.intCast_one, Rat.one_mul] at e
    simp only [List.length_cons, List.length_nil]
    refine ⟨by omega, by omega, by rw [e]; exact Rat.le_refl, ?_⟩
    rw [e, t10_add (kk + 1) 1, t10_one]
    have := t10_pos (kk + 1)
    grind

/-- The half-even rounding of `Y >= 10 ** (n - 1)` is at least `10 ** (n - 1)`. -/
theorem m_lower {Y : Rat} {M : Int} {n : Int} (hn : 1 ≤ n) (hY : (10 : Rat) ^ (n - 1) ≤ Y)
    (h : IsRoundHalfEven Y M) : (10 : Rat) ^ (n - 1) ≤ (M : Rat) := by
  obtain ⟨a, -⟩ := h
  obtain ⟨-, a2⟩ := DQR.abs_le_iff.1 a
  obtain ⟨N, hN⟩ : ∃ N : Nat, n - 1 = (N : Int) := ⟨(n - 1).toNat, by omega⟩
  rw [hN, Dk.z10_nat] at hY ⊢
  have : ((10 ^ N : Nat) : Int) ≤ M := by
    apply Int.not_lt.1; intro hc
    have h2 : M ≤ ((10 ^ N : Nat) : Int) - 1 := by omega
    have h3 : (M : Rat) ≤ ((((10 ^ N : Nat) : Int) - 1 : Int) : Rat) := Rat.intCast_le_intCast.2 h2
    push_cast at h3 hY ⊢
    grind
  exact_mod_cast this

/-! ## The bignum loop beyond its fuel -/

open Dt in
/-- `fixedDigits_val` for any `ilim`: either `ilim` is within the fuel, or the rest reaches zero
within it (`S` divides `b * 10 ** m` for some `m` below the fuel). -/
theorem fixedDigits_gen {S : Bigint} (hS : Normal S) (h27 : 2 ^ 27 ≤ S.top) (h28 : S.top < 2 ^ 28)
    (ilim : Int) : ∀ (n fuel i : Nat) (b : Bigint) (s : List Nat) (k : Int),
    (n < fuel ∨ ∃ m, m < fuel ∧ S.val ∣ b.val * 10 ^ m) →
    Limbs32 b.x → (b.wds ≤ 1 ∨ b.top ≠ 0) → b.val < 10 * S.val → AllDig s →
    s.length + 1 = i → ilim = (i : Int) + n →
    ∃ r, fixedDigits S ilim fuel i b s k = some r ∧ AllDig r.1 ∧ ∃ M : Int,
      outVal r = (M : Rat) * (10 : Rat) ^ (k + 1 - ilim) ∧
      IsRoundHalfEven ((((revVal s * 10 : Nat) : Rat) + (b.val : Rat) / (S.val : Rat)) *
        (10 : Rat) ^ (n : Int)) M := by
  have hSpos : 0 < S.val := val_pos_of_top hS.limbs (by omega)
  intro n
  induction n with
  | zero =>
    intro fuel i b s k hf hl ht hb hs hi hil
    have hf' : 0 < fuel := by rcases hf with h | ⟨m, h, -⟩ <;> omega
    exact fixedDigits_val hS h27 h28 ilim 0 fuel i b s k hf' hl ht hb hs hi hil
  | succ n ih =>
    intro fuel i b s k hf hl ht hb hs hi hil
    by_cases hnf : n + 1 < fuel
    · exact fixedDigits_val hS h27 h28 ilim (n + 1) fuel i b s k hnf hl ht hb hs hi hil
    obtain ⟨m, hm, hdm⟩ : ∃ m, m < fuel ∧ S.val ∣ b.val * 10 ^ m := by
      rcases hf with h | h
      · omega
      · exact h
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hq := quoremSpec_proven b S hl ht hS h27 h28 hb
    unfold fixedDigits
    generalize quorem b S = r at hq ⊢
    obtain ⟨q, b1⟩ := r
    obtain ⟨hq1, hv, hl1, ht1⟩ := hq
    simp only at hq1 hv hl1 ht1 ⊢
    have hq10 : q < 10 := by rw [hq1]; exact (Nat.div_lt_iff_lt_mul hSpos).2 (by omega)
    have hdig : isDigit (q + 48) = true := by simp [isDigit]; omega
    have hs' := allDig_cons hdig hs
    have hrv : revVal ((q + 48) :: s) = revVal s * 10 + q := by
      simp only [revVal]; omega
    have hsplit := DF.div_split b.val S.val hSpos
    rw [← hq1, ← hv] at hsplit
    have hB1 : b1.val < S.val := by rw [hv]; exact Nat.mod_lt _ hSpos
    have hT : (((revVal s * 10 : Nat) : Rat) + (b.val : Rat) / (S.val : Rat)) * (10 : Rat) ^ ((n + 1 : Nat) : Int)
        = ((revVal ((q + 48) :: s) : Nat) + (b1.val : Rat) / (S.val : Rat)) * (10 : Rat) ^ ((n + 1 : Nat) : Int) := by
      rw [hsplit, hrv]; push_cast; grind
    split
    · rename_i hz
      have h0 := val0_of_isZero hz
      refine ⟨_, rfl, hs', (revVal ((q + 48) :: s) : Int) * ((10 ^ (n + 1) : Nat) : Int), ?_, ?_⟩
      · simp only [outVal]
        rw [t10_eq (show k + 1 - (((q + 48) :: s).length : Int) = ((n + 1 : Nat) : Int) + (k + 1 - ilim) by
          simp; omega), t10_add, Rat.zpow_natCast]
        push_cast; grind
      · have z : ((0 : Nat) : Rat) / (S.val : Rat) = 0 := by rw [Rat.div_def]; simp
        rw [hT, h0, z, Rat.add_zero]
        apply rhe_of_eq; rw [Rat.zpow_natCast]; push_cast; rfl
    · rename_i hz
      have hil' : ¬ (ilim ≤ (i : Int)) := by omega
      simp only [hil', Bool.false_eq_true, ↓reduceIte]
      obtain ⟨sl, st⟩ := multadd_shape hl1 ht1
      -- the rest is not zero, so `m >= 1`, and `S` divides `(10 * b1) * 10 ** (m - 1)`
      have hm1 : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with h0 | h0
        · exfalso; apply hz
          apply isZero_of_val0 hl1 ht1
          rw [hv]; exact Nat.mod_eq_zero_of_dvd (by simpa [h0] using hdm)
        · exact h0
      have hd' : S.val ∣ (multadd b1 10 0).val * 10 ^ (m - 1) := by
        rw [multadd_val, hv]
        have hdm2 := Nat.div_add_mod b.val S.val
        have e : b.val * 10 ^ m = S.val * (b.val / S.val * 10 ^ m) + (b.val % S.val * 10 + 0) * 10 ^ (m - 1) := by
          obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
          rw [Nat.pow_succ, show m' + 1 - 1 = m' by omega]
          conv => lhs; rw [← hdm2]
          rw [Nat.add_zero]
          simp only [Nat.add_mul, Nat.mul_assoc]
          rw [Nat.mul_comm 10 (10 ^ m')]
        rw [e] at hdm
        exact (Nat.dvd_add_right (Nat.dvd_mul_right _ _)).1 hdm
      obtain ⟨r, hr, hd, M, hM1, hM2⟩ := ih f (i + 1) (multadd b1 10 0) ((q + 48) :: s) k
        (Or.inr ⟨m - 1, by omega, hd'⟩) sl st
        (by rw [multadd_val]; omega) hs' (by simp; omega) (by omega)
      refine ⟨r, hr, hd, M, hM1, ?_⟩
      rw [hT]
      rw [multadd_val] at hM2
      have e : (((revVal ((q + 48) :: s) * 10 : Nat) : Rat) + ((b1.val * 10 + 0 : Nat) : Rat) / (S.val : Rat)) *
          (10 : Rat) ^ ((n : Nat) : Int) =
          ((revVal ((q + 48) :: s) : Nat) + (b1.val : Rat) / (S.val : Rat)) * (10 : Rat) ^ ((n + 1 : Nat) : Int) := by
        rw [t10_eq (show ((n + 1 : Nat) : Int) = 1 + ((n : Nat) : Int) by omega), t10_add, t10_one]
        push_cast
        rw [Rat.div_def, Rat.div_def]
        grind
      rw [← e]; exact hM2

/-! ## The multiple-precision path in modes 2 and 3 -/

/-- The ratio `b / S` the multiple-precision path starts from. -/
def bigX (b0 : Bigint) (b5 s5 : Nat) (b20 s20 : Int) : Rat :=
  ((b0.val * 5 ^ b5 : Nat) : Rat) * pw (b20 - s20) / ((5 ^ s5 : Nat) : Rat)

open Dt D2 in
/-- The multiple-precision path, dtoa.c:2543-2787, for `leftright == 0` (modes 2 and 3), when
no fcvt exit (dtoa.c:2645-2663) is taken because `ilim >= 1` after the `k_check` fix-up: with
`X = b / S` below 10, it returns, in shape, `M * 10 ** (kk + 1 - ilim)` with `M` the half-even
rounding of `X * 10 ** (k0 - kk) * 10 ** (ilim - 1)`, where `(kk, ilim)` is `(k0, ilim0)`, or
`(k0 - 1, ilim1)` after the fix-up of dtoa.c:2631-2642 (taken exactly when `X < 1`). Any
`ilim` is allowed: past the fuel the rest reaches zero first. -/
theorem dtoaBigF_val (u : F64) (mode : Nat) (hm0 : (mode == 0) = false) (b0 : Bigint) (be : Int)
    (bbits : Nat) (denorm kc : Bool)
    (b20 s20 : Int) (b5 s5 : Nat) (k0 ilim0 ilim1 nd : Int) (hb0 : Normal b0)
    (hb20 : 0 ≤ b20) (hs20 : 0 ≤ s20) (hs20' : s20 ≤ 1200) (hs5 : s5 ≤ 1000) (hb5 : b5 < 1024)
    (hlt : ((b0.val * 5 ^ b5 : Nat) : Rat) * pw (b20 - s20) < 10 * ((5 ^ s5 : Nat) : Rat))
    (hil0 : 1 ≤ ilim0) (hil1 : kc = true → 1 ≤ ilim1) :
    ∃ r, dtoaBig u mode b0 be bbits denorm kc b20 s20 b5 s5 k0 ilim0 ilim1 nd = some r ∧
      AllDig r.1 ∧ (0 < b0.val → HeadOK r.1) ∧ ∃ (kk ilim M : Int), Shape kk ilim r ∧ 1 ≤ ilim ∧
      outVal r = (M : Rat) * (10 : Rat) ^ (kk + 1 - ilim) ∧
      IsRoundHalfEven (bigX b0 b5 s5 b20 s20 * (10 : Rat) ^ (k0 - kk) * (10 : Rat) ^ (ilim - 1)) M ∧
      ((kk = k0 ∧ ilim = ilim0 ∧ (kc = true → 1 ≤ bigX b0 b5 s5 b20 s20)) ∨
        (kk = k0 - 1 ∧ ilim = ilim1 ∧ kc = true ∧ bigX b0 b5 s5 b20 s20 < 1)) := by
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
  have hdvd : ∀ b3 : Bigint, S1.val ∣ b3.val * 10 ^ (max s5 (s23 + (D : Int)).toNat) := by
    intro b3
    rw [hS1v]
    apply Nat.dvd_trans _ (Nat.dvd_mul_left _ _)
    rw [show (10 : Nat) = 5 * 2 from rfl, Nat.mul_pow]
    exact Nat.mul_dvd_mul (Nat.pow_dvd_pow _ (Nat.le_max_left _ _))
      (Nat.pow_dvd_pow _ (Nat.le_max_right _ _))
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
  have hil : 1 ≤ ilim := by
    rcases qc with ⟨-, h, -⟩ | ⟨-, h, -, hk, -⟩
    · omega
    · have := hil1 hk; omega
  have hneg : ¬ (ilim ≤ 0) := by omega
  simp only [hneg, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨n, hn⟩ : ∃ n : Nat, ilim = 1 + n := ⟨(ilim - 1).toNat, by omega⟩
  have hm : max s5 (s23 + (D : Int)).toNat < 1300 := by omega
  obtain ⟨r, hr, hd, M, hM1, hM2⟩ := fixedDigits_gen hS1n h27 h28 ilim n 1300 1 b3 [] k
    (Or.inr ⟨_, hm, hdvd b3⟩) qn.limbs (by rcases qn.top with h | h <;> omega) qv (fun c hc => by simp at hc) rfl (by omega)
  have hsh := fixedDigits_shape S1 ilim 1300 1 b3 [] k r hr rfl (by omega)
  have hb3p : 0 < b0.val → 0 < b3.val := fun h => by
    have := hb2p h
    rcases qc with ⟨-, -, h3, -⟩ | ⟨-, -, h3, -, -⟩ <;> rw [h3] <;> omega
  refine ⟨r, hr, hd, fun h0 => fixedDigits_head S1 ilim 1300 1 b3 [] k r ge48_nil
    (isZero_false_of_val_pos (hb3p h0)) hr, k, ilim, M, hsh, hil, hM1, ?_, ?_⟩
  · have e : ((revVal [] * 10 : Nat) : Rat) = 0 := by simp [revVal]
    rw [e, Rat.zero_add] at hM2
    rw [t10_eq (show ilim - 1 = (n : Int) by omega)]
    rcases qc with ⟨h1, -, h3, -⟩ | ⟨h1, -, h3, -, -⟩
    · rw [h1, Int.sub_self, show (10 : Rat) ^ (0 : Int) = 1 from rfl, Rat.mul_one, ← h3]; exact hM2
    · rw [h1, show k0 - (k0 - 1) = 1 by omega, t10_one]
      have : (b3.val : Rat) / (S1.val : Rat) = (b2.val : Rat) / (S1.val : Rat) * 10 := by
        rw [h3]; push_cast; rw [Rat.div_def, Rat.div_def]; grind
      rw [← this]; exact hM2
  · rcases qc with ⟨h1, h2, -, h4⟩ | ⟨h1, h2, -, h4, h5⟩
    · refine Or.inl ⟨h1, h2, fun hk => ?_⟩
      have := h4 hk
      rw [D2.le_div' hSq, Rat.one_mul]; exact_mod_cast this
    · refine Or.inr ⟨h1, h2, h4, ?_⟩
      apply Rat.not_le.1
      rw [D2.le_div' hSq, Rat.one_mul]
      intro hc
      have := Rat.natCast_le_natCast.1 hc
      omega

/-! ## From the `k` the call used to the decimal exponent of `x` -/

/-- What every path of modes 2 and 3 is shown to return for a positive `Y`, with `n` digits
asked: between 1 and `n` ASCII digits, the leading one not `0`
(`10 ** k <= value < 10 ** (k + 1)`), reading `M * 10 ** (E + 1 - n)` with `E` the decimal
exponent of `Y` and `M` the half-even rounding of `Y * 10 ** (n - 1 - E)`. -/
def Sig (Y : Rat) (n : Int) (r : List Nat × Int) : Prop :=
  AllDig r.1 ∧ 1 ≤ r.1.length ∧ (r.1.length : Int) ≤ n ∧ (10 : Rat) ^ r.2 ≤ outVal r ∧
    outVal r < (10 : Rat) ^ (r.2 + 1) ∧
    ∃ E M : Int, (10 : Rat) ^ E ≤ Y ∧ Y < (10 : Rat) ^ (E + 1) ∧
      IsRoundHalfEven (Y * (10 : Rat) ^ (n - 1 - E)) M ∧ outVal r = (M : Rat) * (10 : Rat) ^ (E + 1 - n)

theorem t10_mul_eq {Y : Rat} {a b : Int} : Y * (10 : Rat) ^ a * (10 : Rat) ^ b = Y * (10 : Rat) ^ (a + b) := by
  rw [Rat.mul_assoc, ← t10_add]

/-- The path computed with the right `k`: `10 ** kk <= Y < 10 ** (kk + 1)`. -/
theorem sig_of1 {Y : Rat} {n kk M : Int} {r : List Nat × Int} (hn : 1 ≤ n) (hd : AllDig r.1)
    (hsh : Shape kk n r) (hv : outVal r = (M : Rat) * (10 : Rat) ^ (kk + 1 - n))
    (hM : IsRoundHalfEven (Y * (10 : Rat) ^ (n - 1 - kk)) M)
    (h1 : (10 : Rat) ^ kk ≤ Y) (h2 : Y < (10 : Rat) ^ (kk + 1)) : Sig Y n r := by
  have hY : (10 : Rat) ^ (n - 1) ≤ Y * (10 : Rat) ^ (n - 1 - kk) := by
    have := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt (t10_pos (n - 1 - kk)))
    rw [← t10_add, show kk + (n - 1 - kk) = n - 1 by omega] at this
    exact this
  obtain ⟨a, b, c, d⟩ := sig_fin hn hd hsh hv (m_lower hn hY hM)
  exact ⟨hd, a, b, c, d, kk, M, h1, h2, hM, hv⟩

/-- `M` is pinned by a power of ten within less than one half of `Y`. -/
theorem int_pin {Y : Rat} {M N : Int} (h1 : IsRoundHalfEven Y M) (h2 : -(1 / 2) < Y - N)
    (h3 : Y - N < 1 / 2) : M = N := by
  obtain ⟨a, -⟩ := h1
  obtain ⟨a1, a2⟩ := DQR.abs_le_iff.1 a
  have c1 : (M : Rat) < (N : Rat) + 1 := by grind
  have c2 : (N : Rat) < (M : Rat) + 1 := by grind
  have d1 : M < N + 1 := by
    have : (M : Rat) < ((N + 1 : Int) : Rat) := by push_cast; exact c1
    exact Rat.intCast_lt_intCast.1 this
  have d2 : N < M + 1 := by
    have : (N : Rat) < ((M + 1 : Int) : Rat) := by push_cast; exact c2
    exact Rat.intCast_lt_intCast.1 this
  omega

/-- The error factor the quick path can leave, `(1 + 2^-53 + 2^-105) ** 15`. -/
def Rq : Rat := DQR.r1 ^ 15

theorem rq_small : (10 : Rat) ^ (14 : Int) * (Rq - 1) < 1 / 2 := by unfold Rq DQR.r1 DQR.eu; decide +kernel

theorem rq_ge : 1 ≤ Rq := DQR.one_le_rp 15

theorem rq_lt : Rq < 10 := by unfold Rq DQR.r1 DQR.eu; decide +kernel

theorem pow_int_of_nat (n : Int) (hn : 0 ≤ n) :
    ∃ N : Nat, n = (N : Int) ∧ (10 : Rat) ^ n = (((10 ^ N : Nat) : Int) : Rat) := by
  obtain ⟨N, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  exact ⟨N, rfl, by rw [Dk.z10_nat]; rfl⟩

theorem rq_small2 : (10 : Rat) ^ (14 : Int) * (Rq * (Rq - 1)) < 1 / 2 := by
  unfold Rq DQR.r1 DQR.eu; decide +kernel

theorem y_split (Y : Rat) (E j : Int) : Y * (10 : Rat) ^ (j - E) = Y * (10 : Rat) ^ (-E) * (10 : Rat) ^ j := by
  rw [t10_mul_eq]; congr 2; omega

/-- `A * 10 ** j` is within one half of `10 ** j` when `A` is within the factor `Rq` of 1. -/
theorem near_pow {A : Rat} {j : Int} (hj : j ≤ 14) (h1 : 1 ≤ A * Rq) (h2 : A ≤ Rq) :
    -(1 / 2) < A * (10 : Rat) ^ j - (10 : Rat) ^ j ∧ A * (10 : Rat) ^ j - (10 : Rat) ^ j < 1 / 2 := by
  have hP := t10_pos j
  have hP14 : (10 : Rat) ^ j ≤ (10 : Rat) ^ (14 : Int) := Dk.ten_le hj
  have hq1 := rq_ge
  have hq := rq_small2
  generalize (10 : Rat) ^ j = P at hP hP14 ⊢
  generalize (10 : Rat) ^ (14 : Int) = C at hP14 hq
  have hK0 : 0 ≤ Rq * (Rq - 1) := Rat.mul_nonneg (by grind) (by grind)
  have hKP : Rq * (Rq - 1) * P ≤ Rq * (Rq - 1) * C := Rat.mul_le_mul_of_nonneg_left hP14 hK0
  have hRK : Rq - 1 ≤ Rq * (Rq - 1) := by
    have := Rat.mul_le_mul_of_nonneg_right hq1 (show (0 : Rat) ≤ Rq - 1 by grind); grind
  -- above: `(A - 1) * P <= (Rq - 1) * P <= K * P`
  have u1 : (A - 1) * P ≤ (Rq - 1) * P := Rat.mul_le_mul_of_nonneg_right (by grind) (Rat.le_of_lt hP)
  have u2 : (Rq - 1) * P ≤ Rq * (Rq - 1) * P := Rat.mul_le_mul_of_nonneg_right hRK (Rat.le_of_lt hP)
  -- below: `1 - A <= A * (Rq - 1) <= K`
  have hA0 : 0 ≤ A := by
    apply Rat.not_lt.1; intro h
    have := Rat.mul_lt_mul_of_pos_right h (show (0 : Rat) < Rq by grind); grind
  have l1 : A * (Rq - 1) ≤ Rq * (Rq - 1) := Rat.mul_le_mul_of_nonneg_right h2 (by grind)
  have l2 : (1 - A) * P ≤ Rq * (Rq - 1) * P := Rat.mul_le_mul_of_nonneg_right (by grind) (Rat.le_of_lt hP)
  constructor <;> grind

/-- The quick path may run with `k` one off when `x / 10 ** k` lies within the factor `Rq`
of 1 or 10 (the float test `u < 1` of dtoa.c:2434 disagreeing with the exact ratio). Then
the half-even rounding is a power of ten either way, and the result is the same. -/
theorem sig_of {Y : Rat} {n kk M : Int} {r : List Nat × Int} (hn : 1 ≤ n) (hn14 : n ≤ 14)
    (hd : AllDig r.1) (hsh : Shape kk n r) (hv : outVal r = (M : Rat) * (10 : Rat) ^ (kk + 1 - n))
    (hM : IsRoundHalfEven (Y * (10 : Rat) ^ (n - 1 - kk)) M)
    (hc : (1 ≤ Y * (10 : Rat) ^ (-kk) ∧ Y * (10 : Rat) ^ (-kk) < 10) ∨
      (10 ≤ Y * (10 : Rat) ^ (-kk) ∧ Y * (10 : Rat) ^ (-kk) ≤ 10 * Rq) ∨
      (1 ≤ Y * (10 : Rat) ^ (-kk) * Rq ∧ Y * (10 : Rat) ^ (-kk) < 1)) : Sig Y n r := by
  have hYe : ∀ E : Int, Y = Y * (10 : Rat) ^ (-E) * (10 : Rat) ^ E := by
    intro E
    rw [Rat.mul_assoc, ← t10_add, show -E + E = 0 by omega, show (10 : Rat) ^ (0 : Int) = 1 from rfl,
      Rat.mul_one]
  have hq1 := rq_ge
  have hq10 := rq_lt
  have hpow : ∀ (j : Nat), (10 : Rat) ^ (j : Int) = (((10 ^ j : Nat) : Int) : Rat) := by
    intro j; rw [Dk.z10_nat]; rfl
  rcases hc with ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2⟩
  · have hpk := t10_pos kk
    refine sig_of1 hn hd hsh hv hM ?_ ?_
    · rw [hYe kk]; have := Rat.mul_le_mul_of_nonneg_right c1 (Rat.le_of_lt hpk); grind
    · rw [hYe kk, t10_add kk 1, t10_one]
      have := Rat.mul_lt_mul_of_pos_right c2 hpk; grind
  · -- `k` one too small: `E = kk + 1` and `M = 10 ** n`
    have hA : Y * (10 : Rat) ^ (-kk) = 10 * (Y * (10 : Rat) ^ (-(kk + 1))) := by
      rw [show -kk = -(kk + 1) + 1 by omega, ← t10_mul_eq, t10_one, Rat.mul_comm _ 10]
    rw [hA] at c1 c2
    generalize hAA : Y * (10 : Rat) ^ (-(kk + 1)) = A at c1 c2
    have a1 : 1 ≤ A := by grind
    have a2 : A ≤ Rq := by grind
    have hAR : 1 ≤ A * Rq := by
      have := Rat.mul_le_mul_of_nonneg_left hq1 (show (0 : Rat) ≤ A by grind); grind
    obtain ⟨N, hNn, -⟩ := pow_int_of_nat n (by omega)
    have hM' : IsRoundHalfEven (A * (10 : Rat) ^ n) M := by
      rw [← hAA, ← y_split]; rw [show n - (kk + 1) = n - 1 - kk by omega]; exact hM
    have hMN : M = ((10 ^ N : Nat) : Int) := by
      obtain ⟨p1, p2⟩ := near_pow hn14 hAR a2
      rw [hNn] at p1 p2 hM'
      exact int_pin hM' (by rw [← hpow N]; exact p1) (by rw [← hpow N]; exact p2)
    have hMr : (M : Rat) = (10 : Rat) ^ n := by rw [hMN, hNn, hpow]
    have hlow : (10 : Rat) ^ (n - 1) ≤ (M : Rat) := by rw [hMr]; exact Dk.ten_le (by omega)
    obtain ⟨a, b, c, d⟩ := sig_fin hn hd hsh hv hlow
    obtain ⟨N1, hN1n, -⟩ := pow_int_of_nat (n - 1) (by omega)
    refine ⟨hd, a, b, c, d, kk + 1, ((10 ^ N1 : Nat) : Int), ?_, ?_, ?_, ?_⟩
    · rw [hYe (kk + 1), hAA]
      have := Rat.mul_le_mul_of_nonneg_right a1 (Rat.le_of_lt (t10_pos (kk + 1))); grind
    · rw [hYe (kk + 1), hAA, t10_add (kk + 1) 1, t10_one]
      have := Rat.mul_lt_mul_of_pos_right (show A < 10 by grind) (t10_pos (kk + 1)); grind
    · rw [y_split, hAA]
      obtain ⟨p1, p2⟩ := near_pow (show n - 1 ≤ 14 by omega) hAR a2
      rw [hN1n] at p1 p2 ⊢
      exact DQR.rhe_of_lt' (hpow N1).symm ⟨p1, p2⟩
    · rw [hv, hMr, ← hpow, ← hN1n, ← t10_add, ← t10_add]; congr 1; omega
  · -- `k` one too large: `E = kk - 1` and `M = 10 ** (n - 1)`
    generalize hAA : Y * (10 : Rat) ^ (-kk) = A at c1 c2
    have a2 : A ≤ Rq := by grind
    have hM' : IsRoundHalfEven (A * (10 : Rat) ^ (n - 1)) M := by
      rw [← hAA, ← y_split]; rw [show n - 1 - kk = n - 1 - kk by omega]; exact hM
    obtain ⟨N, hNn, -⟩ := pow_int_of_nat (n - 1) (by omega)
    have hMN : M = ((10 ^ N : Nat) : Int) := by
      obtain ⟨p1, p2⟩ := near_pow (show n - 1 ≤ 14 by omega) c1 a2
      rw [hNn] at p1 p2 hM'
      exact int_pin hM' (by rw [← hpow N]; exact p1) (by rw [← hpow N]; exact p2)
    have hMr : (M : Rat) = (10 : Rat) ^ (n - 1) := by rw [hMN, hNn, hpow]
    obtain ⟨a, b, c, d⟩ := sig_fin hn hd hsh hv (by rw [hMr]; exact Rat.le_refl)
    obtain ⟨N1, hN1n, -⟩ := pow_int_of_nat n (by omega)
    have hA0 : 0 ≤ A := by
      apply Rat.not_lt.1; intro h
      have := Rat.mul_lt_mul_of_pos_right h (show (0 : Rat) < Rq by grind); grind
    refine ⟨hd, a, b, c, d, kk - 1, ((10 ^ N1 : Nat) : Int), ?_, ?_, ?_, ?_⟩
    · rw [hYe kk, hAA, show kk = (kk - 1) + 1 by omega, t10_add (kk - 1) 1, t10_one,
        show kk - 1 + 1 - 1 = kk - 1 by omega]
      have h10 : 1 ≤ A * 10 := by
        have := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hq10) hA0; grind
      have := Rat.mul_le_mul_of_nonneg_right h10 (Rat.le_of_lt (t10_pos (kk - 1))); grind
    · rw [hYe kk, hAA, show kk - 1 + 1 = kk by omega]
      have := Rat.mul_lt_mul_of_pos_right c2 (t10_pos kk); grind
    · rw [show n - 1 - (kk - 1) = n - kk by omega, y_split, hAA]
      obtain ⟨p1, p2⟩ := near_pow hn14 c1 a2
      rw [hN1n] at p1 p2 ⊢
      exact DQR.rhe_of_lt' (hpow N1).symm ⟨p1, p2⟩
    · rw [hv, hMr, ← hpow, ← hN1n, ← t10_add, ← t10_add]; congr 1; omega

/-! ## The quick path in mode 2 -/

open D2 in
/-- The `k` of dtoa.c:2320-2330 for a finite positive `x`: `10 ** (k - 1) <= x < 10 ** (k + 1)`,
and `10 ** k <= x` when the `tens[k]` check ran (`k_check` false). -/
theorem k_bounds {x : F64} (hx : x.isFinite = true) (hs : x.sign = false) (hz : x.isZero = false) :
    (10 : Rat) ^ ((kOf x (tripOf x (d2b x).2.1 (d2b x).2.2).1 (tripOf x (d2b x).2.1 (d2b x).2.2).2.1).1 - 1)
      ≤ x.toRat ∧
    ((kOf x (tripOf x (d2b x).2.1 (d2b x).2.2).1 (tripOf x (d2b x).2.1 (d2b x).2.2).2.1).2 = false →
      (10 : Rat) ^ (kOf x (tripOf x (d2b x).2.1 (d2b x).2.2).1 (tripOf x (d2b x).2.1 (d2b x).2.2).2.1).1
        ≤ x.toRat) ∧
    x.toRat < (10 : Rat) ^ ((kOf x (tripOf x (d2b x).2.1 (d2b x).2.2).1
      (tripOf x (d2b x).2.1 (d2b x).2.2).2.1).1 + 1) := by
  obtain ⟨tf, t1, t2, ti, ti0, ti1⟩ := trip_facts hs hx hz
  have hK := k_ns hx hs hz
  obtain ⟨-, hDv, -⟩ := d2bSpec_proven x hx
  obtain ⟨hD1, -, hD3, hD4⟩ := hDv hz
  have hx0 : 0 ≤ x.toRat := by rw [toRat_of_finite hx, hs]; exact mantVal_nonneg x
  rw [abs_of_nonneg hx0] at hD1
  have hbb : 1 ≤ (d2b x).2.2 := by
    rcases Nat.eq_zero_or_pos (d2b x).2.2 with h | h
    · rw [h] at hD3 hD4; simp at hD3 hD4; omega
    · exact h
  have hpw : pw (tripOf x (d2b x).2.1 (d2b x).2.2).2.1 ≤ x.toRat := by
    rw [ti, ← hD1]
    rw [show (d2b x).2.1 + ((d2b x).2.2 : Int) - 1 = (((d2b x).2.2 - 1 : Nat) : Int) + (d2b x).2.1 by omega,
      pw_add, pw_natCast]
    exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 hD3) (Rat.le_of_lt (pw_pos _))
  obtain ⟨a, b⟩ := DS.k_low hx tf t1 t2 ti0 ti1 hpw
  exact ⟨a, b, hK⟩

theorem t10_neg_split (x : Rat) (k : Int) : x * (10 : Rat) ^ (-(k - 1)) = x * (10 : Rat) ^ (-k) * 10 := by
  rw [show -(k - 1) = -k + 1 by omega, ← t10_mul_eq, t10_one]

open DQR DQ in
/-- The floating-point quick path in mode 2 (dtoa.c:2401-2497 with `ilim = ilim1 = ndigits`,
`1 <= ilim <= Quick_max`), when it returns digits: `Sig`. The digit loop gives the half-even
rounding at the `k` the path ran with (`tail_val`); that `k` is the decimal exponent of `x`,
or one off when the float test `u < 1` of dtoa.c:2434 disagrees with the exact ratio, which
leaves `x / 10 ** k` within `Rq` of 1 or 10 (`sig_of`). -/
theorem quick2_sig (x : F64) (hx : x.isFinite = true) (hs : x.sign = false) (hz : x.isZero = false)
    (k : Int) (kc : Bool)
    (hK : D2.kOf x (D2.tripOf x (d2b x).2.1 (d2b x).2.2).1 (D2.tripOf x (d2b x).2.1 (d2b x).2.2).2.1 = (k, kc))
    (n : Int) (hn1 : 1 ≤ n) (hn14 : n ≤ 14) (r : List Nat × Int) (h : dtoaQuick x k n n n kc = some r) :
    Sig x.toRat n r := by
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
  have hn0 : (n == 0) = false := by simp; omega
  have hpk : 0 < (10 : Rat) ^ (-k) := t10_pos (-k)
  obtain ⟨qf, qp, qiv, qie2, qie8⟩ := qs_iv hx x0 hk0 h308 (Rat.le_of_lt hT) hlow
  unfold dtoaQuick at h
  generalize quickScale x k = Q at qf qp qiv qie2 qie8 hq10 h
  obtain ⟨u1, ie1⟩ := Q
  simp only at qf qp qiv qie2 qie8 hq10 h
  obtain ⟨-, -, hu10⟩ := hq10
  have hRq : r1 ^ (2 * (ie1 + 1) - 3) ≤ Rq := rp_mono (by omega)
  by_cases hc : (kc && F64.lt u1 d1 && decide (0 < n)) = true
  · -- the `k_check` step ran: `k - 1`, `u * 10`
    rw [if_pos hc] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨-, hlt⟩, -⟩ := hc
    rw [lt_of_finite qf d1_hasVal.1, d1_hasVal.2] at hlt
    simp only [decide_eq_true_eq] at hlt
    rw [if_neg (by omega)] at h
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
    have h' := h
    simp only [hn0, Bool.false_eq_true, ↓reduceIte] at h'
    obtain ⟨d1', M, d2', d3'⟩ := tail_val x (n - 1 - (k - 1)) _ (ie1 + 1) n (k - 1) r m1 m2 u2lt hx0 m3'
      (by omega) (by omega) (by omega) (by omega) hn14 (fun h => absurd h (by omega))
      (by simp only [hn0, Bool.false_eq_true, ↓reduceIte]; exact h')
    have hsh := quickDigits_shape _ _ n 1 _ [] (k - 1) r h' rfl hn1
    refine sig_of hn1 hn14 d1' hsh (by rw [d2']; congr 2; omega) d3' ?_
    -- `x / 10 ** (k - 1)` is at least 1 (`k` is at most one too large) and below `10 * Rq`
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
    have h' := h
    simp only [hn0, Bool.false_eq_true, ↓reduceIte] at h'
    obtain ⟨d1', M, d2', d3'⟩ := tail_val x (n - 1 - k) u1 ie1 n k r qf qp hu10 hx0 qiv qie2 (by omega)
      (by omega) (by omega) hn14 (fun h => absurd h (by omega))
      (by simp only [hn0, Bool.false_eq_true, ↓reduceIte]; exact h')
    have hsh := quickDigits_shape _ _ n 1 _ [] k r h' rfl hn1
    refine sig_of hn1 hn14 d1' hsh (by rw [d2']; congr 2; omega) d3' ?_
    cases hkc : kc
    · -- the `tens[k]` check ran: `k` is exact
      have c1 : 1 ≤ x.toRat * (10 : Rat) ^ (-k) := by
        have := Rat.mul_le_mul_of_nonneg_right (kb2 hkc) (Rat.le_of_lt hpk)
        rw [← t10_add, show k + -k = 0 by omega] at this
        exact this
      exact Or.inl ⟨c1, hT⟩
    · -- `u >= 1` in floating point: `x / 10 ** k >= 1 / Rq`
      rw [hkc] at hc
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

/-! ## The small-integer and multiple-precision paths, modes 2 and 3 -/

open D2 Dt in
/-- `bigPathV` (dtoa.c:2501-2787) in modes 2 and 3 when no fcvt exit is taken (`ndigits >= 0`,
`ilim >= 1` after the `k_check` fix-up): it returns, in shape, the half-even rounding of `x` to
`ilim` digits at the exact decimal exponent `kk` of `x`, where `(kk, ilim)` is `(k, ilim0)`, or
`(k - 1, ilim1)` after the fix-up. -/
theorem bigPathF (x : F64) (uf : x.isFinite = true) (b : Bigint) (be : Int) (bbits : Nat)
    (denorm kc : Bool) (i1 k : Int) (hDn : Normal b)
    (hxv : x.toRat = (b.val : Rat) * pw be) (hK : x.toRat < (10 : Rat) ^ (k + 1))
    (kb1 : (10 : Rat) ^ (k - 1) ≤ x.toRat) (kb2 : kc = false → (10 : Rat) ^ k ≤ x.toRat)
    (hkc : kc = true → k < 0 ∨ 22 < k)
    (ti : i1 = be + bbits - 1) (hbe' : -1074 ≤ be) (hk0 : -324 ≤ k) (hk1 : k ≤ 308)
    (hk2 : 1 ≤ k → -52 ≤ be) (hsm : 0 ≤ be → 0 ≤ k) (mode : Nat) (hm0 : (mode == 0) = false)
    (ilim0 ilim1 nd : Int) (hnd : 0 ≤ nd) (hil0 : 1 ≤ ilim0) (hil1 : kc = true → 1 ≤ ilim1) (sign : Bool) :
    ∃ (r : List Nat × Int) (kk ilim M : Int), bigPathV x mode b be bbits denorm kc (scalesOf bbits i1 k).1
      (scalesOf bbits i1 k).2.1 (scalesOf bbits i1 k).2.2.1 (scalesOf bbits i1 k).2.2.2 k
      ilim0 ilim1 nd sign = some { digits := r.1.reverse, decpt := r.2 + 1, sign } ∧
      AllDig r.1 ∧ (0 < b.val → HeadOK r.1) ∧ Shape kk ilim r ∧ 1 ≤ ilim ∧
      outVal r = (M : Rat) * (10 : Rat) ^ (kk + 1 - ilim) ∧
      IsRoundHalfEven (x.toRat * (10 : Rat) ^ (ilim - 1 - kk)) M ∧
      (10 : Rat) ^ kk ≤ x.toRat ∧ x.toRat < (10 : Rat) ^ (kk + 1) ∧
      ((kk = k ∧ ilim = ilim0) ∨ (kk = k - 1 ∧ ilim = ilim1)) := by
  unfold bigPathV
  by_cases hc : (0 ≤ be && k ≤ Int_max) = true
  · rw [if_pos hc]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨hbe, hk14⟩ := hc
    unfold Int_max at hk14
    have hk00 := hsm hbe
    have hkcf : kc = false := by
      cases kc
      · rfl
      · have := hkc rfl; omega
    have hXK := kb2 hkcf
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk00
    obtain ⟨E, rfl⟩ := Int.eq_ofNat_of_zero_le hbe
    simp only [Int.toNat_natCast]
    obtain ⟨tf', tv'⟩ := tens_exact m (by omega)
    have hD48 : 10 ^ m < 2 ^ 48 := by
      have : 10 ^ m ≤ 10 ^ 14 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hU : x.toRat = ((b.val * 2 ^ E : Nat) : Rat) := by
      rw [hxv, pw_natCast]; push_cast; rfl
    have hUlt : b.val * 2 ^ E < 10 * 10 ^ m := by
      rw [hU, show (m : Int) + 1 = ((m + 1 : Nat) : Int) by omega, Dk.z10_nat] at hK
      have := Rat.natCast_lt_natCast.1 hK
      rw [Nat.pow_succ] at this; omega
    have hDp : (0 : Rat) < ((10 ^ m : Nat) : Rat) := Dk.pos10 m
    have hnz : ¬ (decide (nd < 0) && decide (ilim0 ≤ 0)) = true := by simp; omega
    rw [if_neg hnz]
    obtain ⟨n, hn⟩ : ∃ n : Nat, ilim0 = 1 + n := ⟨(ilim0 - 1).toNat, by omega⟩
    obtain ⟨hd, M, hM1, hM2⟩ := smallIntDigits_val (D := 10 ^ m) ⟨tf', tv'⟩ (Nat.one_le_pow _ _ (by decide))
      hD48 ilim0 n 40 1 x [] (m : Int) (b.val * 2 ^ E)
      (Or.inr ⟨m, by omega, Nat.dvd_mul_left _ _⟩) ⟨uf, hU⟩ hUlt (fun c hc => by simp at hc) rfl hn
    have hsh := smallIntDigits_shape (tens m) ilim0 40 1 x [] (m : Int) rfl (by omega)
    refine ⟨_, (m : Int), ilim0, M, rfl, hd, fun hb0 => smallInt_head ⟨tf', tv'⟩ (Nat.one_le_pow _ _ (by decide))
      hD48 ilim0 40 1 x [] (m : Int) (b.val * 2 ^ E) m (by omega) (Nat.dvd_mul_left _ _) ⟨uf, hU⟩
      (Nat.mul_pos hb0 (Nat.two_pow_pos _)) hUlt ge48_nil, hsh, hil0, hM1, ?_, hXK, hK, Or.inl ⟨rfl, rfl⟩⟩
    have e : ((revVal [] * 10 : Nat) : Rat) = 0 := by simp [revVal]
    rw [e, Rat.zero_add] at hM2
    have hT : ((b.val * 2 ^ E : Nat) : Rat) / ((10 ^ m : Nat) : Rat) * (10 : Rat) ^ ((n : Nat) : Int) =
        x.toRat * (10 : Rat) ^ (ilim0 - 1 - (m : Int)) := by
      rw [hU, show ilim0 - 1 - (m : Int) = -(m : Int) + (n : Int) by omega, t10_add, Dk.z10_neg, Rat.div_def]
      grind
    rw [← hT]; exact hM2
  · rw [if_neg hc]
    obtain ⟨s1, s2, s3, s4, s5, s6⟩ := scales_ok bbits be i1 k b.val ti hbe' hk0 (by omega) hk2
      (by rw [← hxv]; exact hK)
    obtain ⟨r, hr, hd, hh, kk, ilim, M, hsh, hil, hM1, hM2, hcase⟩ := dtoaBigF_val x mode hm0 b be bbits denorm kc
      (scalesOf bbits i1 k).1 (scalesOf bbits i1 k).2.1 (scalesOf bbits i1 k).2.2.1 (scalesOf bbits i1 k).2.2.2 k
      ilim0 ilim1 nd hDn s1 s2 s3 s4 s5 s6 hil0 hil1
    rw [hr]
    have hX : bigX b (scalesOf bbits i1 k).2.2.1 (scalesOf bbits i1 k).2.2.2 (scalesOf bbits i1 k).1
        (scalesOf bbits i1 k).2.1 = x.toRat * (10 : Rat) ^ (-k) := by
      unfold bigX; rw [DF.scales_val bbits be i1 k b.val ti, ← hxv]
    rw [hX] at hM2 hcase
    have hRHE : x.toRat * (10 : Rat) ^ (-k) * (10 : Rat) ^ (k - kk) * (10 : Rat) ^ (ilim - 1) =
        x.toRat * (10 : Rat) ^ (ilim - 1 - kk) := by
      rw [t10_mul_eq, t10_mul_eq]; congr 2; omega
    rw [hRHE] at hM2
    have hpk := t10_pos k
    have hXe : x.toRat = x.toRat * (10 : Rat) ^ (-k) * (10 : Rat) ^ k := by
      rw [Rat.mul_assoc, ← t10_add, show -k + k = 0 by omega, show (10 : Rat) ^ (0 : Int) = 1 from rfl,
        Rat.mul_one]
    refine ⟨r, kk, ilim, M, rfl, hd, hh, hsh, hil, hM1, hM2, ?_⟩
    rcases hcase with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩
    · subst h1
      refine ⟨?_, hK, Or.inl ⟨rfl, h2⟩⟩
      cases hkc' : kc
      · exact kb2 hkc'
      · have := h3 hkc'
        rw [hXe]; have := Rat.mul_le_mul_of_nonneg_right this (Rat.le_of_lt hpk); grind
    · subst h1
      refine ⟨kb1, ?_, Or.inr ⟨rfl, h2⟩⟩
      rw [show k - 1 + 1 = k by omega, hXe]
      have := Rat.mul_lt_mul_of_pos_right h4 hpk; grind

/-! ## Mode 2: `max(1, ndigits)` correctly rounded significant digits -/

theorem abs_isZero (x : F64) : x.abs.isZero = x.isZero := by
  obtain ⟨-, h2, h3⟩ := abs_fields x
  unfold F64.isZero; rw [h2, h3]

theorem digits_sig {y : Rat} {n : Int} {r : List Nat × Int} (sign : Bool) (h : Sig y n r) :
    let out : DtoaOut := { digits := r.1.reverse, decpt := r.2 + 1, sign }
    (∀ c ∈ out.digits, isDigit c = true) ∧ 1 ≤ out.digits.length ∧ (out.digits.length : Int) ≤ n ∧
      (10 : Rat) ^ (out.decpt - 1) ≤ digitsValue out ∧ digitsValue out < (10 : Rat) ^ out.decpt ∧
      ∃ E M : Int, (10 : Rat) ^ E ≤ y ∧ y < (10 : Rat) ^ (E + 1) ∧
        IsRoundHalfEven (y * (10 : Rat) ^ (n - 1 - E)) M ∧ digitsValue out = (M : Rat) * (10 : Rat) ^ (E + 1 - n) := by
  obtain ⟨hd, a, b, c, d, E, M, e1, e2, e3, e4⟩ := h
  simp only [List.length_reverse, digitsValue_eq, show r.2 + 1 - 1 = r.2 by omega]
  exact ⟨fun c hc => hd c (List.mem_reverse.1 hc), a, b, c, d, E, M, e1, e2, e3, e4⟩

end DSig

open DSig DF

/-- Mode 2 of `_Py_dg_dtoa` (what `'%e'` and `'%g'` use) is correctly rounded: for every finite
nonzero `x` and every `ndigits`, with `n = max(ndigits, 1)` (dtoa.c:2213, :2368-2375), the call
returns `sign(x)` and between 1 and `n` ASCII digits; they read `M * 10 ** (E + 1 - n)` with `E`
the decimal exponent of `|x|` (`10 ** E <= |x| < 10 ** (E + 1)`) and `M` the integer nearest
`|x| * 10 ** (n - 1 - E)`, ties to even; the leading digit is not `0`
(`10 ** (decpt - 1) <= value < 10 ** decpt`); and the last digit is not `0` (`NoTrailZero`,
dtoa.c:2201-2203), so the string is the digits of `M` with its trailing zeros cut. -/
def DtoaMode2Correct : Prop :=
  ∀ (x : F64) (nd : Int), x.isFinite = true → x.isZero = false →
    ∃ (out : DtoaOut) (E M : Int), _Py_dg_dtoa x 2 nd = some out ∧ out.sign = x.sign ∧
      (∀ c ∈ out.digits, isDigit c = true) ∧ 1 ≤ out.digits.length ∧
      (out.digits.length : Int) ≤ max nd 1 ∧
      (10 : Rat) ^ E ≤ Rat.abs x.toRat ∧ Rat.abs x.toRat < (10 : Rat) ^ (E + 1) ∧
      IsRoundHalfEven (Rat.abs x.toRat * (10 : Rat) ^ (max nd 1 - 1 - E)) M ∧
      digitsValue out = (M : Rat) * (10 : Rat) ^ (E + 1 - max nd 1) ∧
      (10 : Rat) ^ (out.decpt - 1) ≤ digitsValue out ∧ digitsValue out < (10 : Rat) ^ out.decpt ∧
      NoTrailZero out

open D2 Dt Dk in
/-- Mode 2, every path: `quick2_sig` for the quick path, `bigPathF` for the rest; with
`try_quick = false` (mode 6) the quick path is skipped. -/
theorem mode2_core (tq : Bool) (x : F64) (nd : Int) (hx : x.isFinite = true) (hz0 : x.isZero = false) :
    ∃ (out : DtoaOut) (E M : Int), dtoaVq x 2 tq nd = some out ∧ out.sign = x.sign ∧
      (∀ c ∈ out.digits, isDigit c = true) ∧ 1 ≤ out.digits.length ∧
      (out.digits.length : Int) ≤ max nd 1 ∧
      (10 : Rat) ^ E ≤ Rat.abs x.toRat ∧ Rat.abs x.toRat < (10 : Rat) ^ (E + 1) ∧
      IsRoundHalfEven (Rat.abs x.toRat * (10 : Rat) ^ (max nd 1 - 1 - E)) M ∧
      digitsValue out = (M : Rat) * (10 : Rat) ^ (E + 1 - max nd 1) ∧
      (10 : Rat) ^ (out.decpt - 1) ≤ digitsValue out ∧ digitsValue out < (10 : Rat) ^ out.decpt ∧
      NoTrailZero out := by
  obtain ⟨us, uf, uv⟩ := abs_facts hx
  have hz' : x.abs.isZero = false := by rw [abs_isZero]; exact hz0
  have hexp : (word0 x.abs &&& Exp_mask == Exp_mask) = false := by
    rw [exp_word us]; have := (isFinite_eq _).1 uf; simp [Exp_mask]; omega
  have hn : 1 ≤ max nd 1 := by omega
  have hmax : (if nd ≤ 0 then 1 else nd) = max nd 1 := by split <;> omega
  unfold dtoaVq
  simp only [sign_word, clear_sign, hexp, Bool.false_eq_true, ↓reduceIte]
  rw [if_neg (by simp [hz'])]
  rw [← uv]
  obtain ⟨tf, t1, t2, ti, ti0, ti1⟩ := trip_facts us uf hz'
  obtain ⟨kb1, kb2, hK⟩ := k_bounds uf us hz'
  have hkc := DS.kOf_kc x.abs (tripOf x.abs (d2b x.abs).2.1 (d2b x.abs).2.2).1
    (tripOf x.abs (d2b x.abs).2.1 (d2b x.abs).2.2).2.1
  obtain ⟨hDn, hDv, -⟩ := d2bSpec_proven x.abs uf
  obtain ⟨hD1, -, hD3, hD4⟩ := hDv hz'
  have hbe := be_ge uf us hz'
  have hk308 := (DQ.k_margin uf us hz').2
  have hQ := fun k kc => quick2_sig x.abs uf us hz' k kc
  generalize hT : tripOf x.abs (d2b x.abs).2.1 (d2b x.abs).2.2 = T at tf t1 t2 ti ti0 ti1 kb1 kb2 hK hkc hk308 hQ ⊢
  obtain ⟨d2', i1, denorm⟩ := T
  simp only at tf t1 t2 ti ti0 ti1 kb1 kb2 hK hkc hk308 hQ ⊢
  obtain ⟨ku1, ku2⟩ := k_up x.abs tf t1 t2 ti0 ti1
  have hknn : 0 ≤ i1 → 1 ≤ x.abs.toRat → 0 ≤ (kOf x.abs d2' i1).1 := fun h0 h1 =>
    k_nonneg uf h1 tf t1 t2 h0 ti1
  generalize hKK : kOf x.abs d2' i1 = KK at kb1 kb2 hK hkc hk308 hQ ku1 ku2 hknn ⊢
  obtain ⟨k, kc⟩ := KK
  simp only at kb1 kb2 hK hkc hk308 hQ ku1 ku2 hknn ⊢
  have hk0 : -324 ≤ k := by
    apply Int.not_lt.1; intro hc
    have a1 := Dk.ten_le (show k + 1 ≤ -324 by omega)
    have a2 : (10 : Rat) ^ (-324 : Int) < pw (-1074) := by decide +kernel
    have := D2.pw_le_toRat uf us hz'
    grind
  have hL : limitsOf 2 nd k = (max nd 1, max nd 1, max nd 1) := by
    simp only [limitsOf, show ((2 : Nat) == 2) = true from rfl, ↓reduceIte, hmax]
  rw [hL]
  simp only
  generalize hDD : d2b x.abs = D at hDn hD1 hD3 hD4 hbe ti ⊢
  obtain ⟨b, be, bbits⟩ := D
  simp only at hDn hD1 hD3 hD4 hbe ti ⊢
  have hbb53 : bbits ≤ 53 := by have := bbits_le uf us hz'; rw [hDD] at this; exact this
  have hk2 : 1 ≤ k → -52 ≤ be := by
    intro h; have := mt ku2 (by omega); omega
  have hx0 : 0 ≤ x.abs.toRat := by rw [toRat_of_finite uf, us]; exact mantVal_nonneg x.abs
  rw [abs_of_nonneg hx0] at hD1
  have hbe' : -1074 ≤ be := by
    have : -1074 ≤ x.abs.lsbExp := by unfold F64.lsbExp; omega
    omega
  have hbb : 1 ≤ bbits := by
    rcases Nat.eq_zero_or_pos bbits with h | h
    · subst h; simp at hD4; omega
    · exact h
  have hsm : 0 ≤ be → 0 ≤ k := by
    intro h
    apply hknn (by omega)
    obtain ⟨E, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [← hD1, pw_natCast]
    have hb1 : 1 ≤ b.val := Nat.le_trans (Nat.one_le_two_pow) hD3
    have : 1 ≤ b.val * 2 ^ E := Nat.le_trans hb1 (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    exact_mod_cast this
  obtain ⟨r0, kk, ilim, M0, hr0, hd0, hh0, hsh0, hil0, hv0, hM0, e1, e2, hcase⟩ :=
    bigPathF x.abs uf b be bbits denorm kc i1 k hDn hD1.symm hK kb1 kb2 hkc ti hbe' hk0 hk308 hk2 hsm
      2 rfl (max nd 1) (max nd 1) (max nd 1) (by omega) hn (fun _ => hn) x.sign
  have hil : ilim = max nd 1 := by rcases hcase with ⟨-, h⟩ | ⟨-, h⟩ <;> exact h
  subst hil
  have hS0 := digits_sig x.sign (sig_of1 hn hd0 hsh0 hv0 hM0 e1 e2)
  have fin : ∀ r : List Nat × Int, Sig x.abs.toRat (max nd 1) r → HeadOK r.1 →
      ∃ (out : DtoaOut) (E M : Int), some { digits := r.1.reverse, decpt := r.2 + 1, sign := x.sign } = some out ∧
        out.sign = x.sign ∧ (∀ c ∈ out.digits, isDigit c = true) ∧ 1 ≤ out.digits.length ∧
        (out.digits.length : Int) ≤ max nd 1 ∧
        (10 : Rat) ^ E ≤ x.abs.toRat ∧ x.abs.toRat < (10 : Rat) ^ (E + 1) ∧
        IsRoundHalfEven (x.abs.toRat * (10 : Rat) ^ (max nd 1 - 1 - E)) M ∧
        digitsValue out = (M : Rat) * (10 : Rat) ^ (E + 1 - max nd 1) ∧
        (10 : Rat) ^ (out.decpt - 1) ≤ digitsValue out ∧ digitsValue out < (10 : Rat) ^ out.decpt ∧
        NoTrailZero out := by
    intro r hS hH
    obtain ⟨a, b, c, d, e, E, M, f, g, h, i⟩ := digits_sig x.sign hS
    exact ⟨_, E, M, rfl, rfl, a, b, c, f, g, h, i, d, e, noTrail_of_head hH _⟩
  have hb0 : 0 < b.val := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hD3
  split
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    split
    · rename_i r hr
      exact fin r (hQ k kc rfl (max nd 1) hn (by unfold Quick_max at hc; omega) r hr)
        (dtoaQuick_head _ _ _ _ _ _ r hr)
    · rw [hr0]; exact fin r0 (sig_of1 hn hd0 hsh0 hv0 hM0 e1 e2) (hh0 hb0)
  · rw [hr0]; exact fin r0 (sig_of1 hn hd0 hsh0 hv0 hM0 e1 e2) (hh0 hb0)

theorem dtoaMode2Correct_proven : DtoaMode2Correct := by
  intro x nd hx hz0
  rw [D2.dtoa_eqVq2]
  exact mode2_core true x nd hx hz0

/-- Mode 6 (dtoa.c:2226-2227, a debugging mode: mode 2 without the floating-point quick path,
:2353-2357), which CPython never calls, returns what `DtoaMode2Correct` says mode 2 returns. -/
def DtoaMode6Correct : Prop :=
  ∀ (x : F64) (nd : Int), x.isFinite = true → x.isZero = false →
    ∃ (out : DtoaOut) (E M : Int), _Py_dg_dtoa x 6 nd = some out ∧ out.sign = x.sign ∧
      (∀ c ∈ out.digits, isDigit c = true) ∧ 1 ≤ out.digits.length ∧
      (out.digits.length : Int) ≤ max nd 1 ∧
      (10 : Rat) ^ E ≤ Rat.abs x.toRat ∧ Rat.abs x.toRat < (10 : Rat) ^ (E + 1) ∧
      IsRoundHalfEven (Rat.abs x.toRat * (10 : Rat) ^ (max nd 1 - 1 - E)) M ∧
      digitsValue out = (M : Rat) * (10 : Rat) ^ (E + 1 - max nd 1) ∧
      (10 : Rat) ^ (out.decpt - 1) ≤ digitsValue out ∧ digitsValue out < (10 : Rat) ^ out.decpt ∧
      NoTrailZero out

theorem dtoaMode6Correct_proven : DtoaMode6Correct := by
  intro x nd hx hz0
  rw [D2.dtoa_eqVq6]
  exact mode2_core false x nd hx hz0

/-! ## Mode 3 for `|x| >= 1`: the digits and `decpt` -/

theorem one_le_exp {a : Int} {v : Rat} (h1 : 1 ≤ v) (h2 : v < (10 : Rat) ^ a) : 1 ≤ a := by
  apply Int.not_lt.1; intro h
  have := Dk.ten_le (show a ≤ 0 by omega)
  have e : (10 : Rat) ^ (0 : Int) = 1 := rfl
  grind

theorem nonneg_exp {a : Int} {v : Rat} (h1 : 1 ≤ v) (h2 : v < (10 : Rat) ^ (a + 1)) : 0 ≤ a := by
  have := one_le_exp h1 h2; omega

/-- A finite double times `10 ** c` is an integer once `c >= 1074`. -/
theorem int_of_large {x : F64} (hx : x.isFinite = true) {c : Int} (hc : 1074 ≤ c) :
    ∃ W : Int, Rat.abs x.toRat * (10 : Rat) ^ c = (W : Rat) := by
  obtain ⟨Z, hZ⟩ := DQR.grid_of hx
  obtain ⟨t, ht⟩ : ∃ t : Nat, c = 1074 + (t : Int) := ⟨(c - 1074).toNat, by omega⟩
  obtain ⟨m, hm⟩ : ∃ m : Nat, Z = m ∨ Z = -(m : Int) := ⟨Z.natAbs, Int.natAbs_eq Z⟩
  have hp := pw_pos (-1074)
  have hm0 : (0 : Rat) ≤ (m : Rat) * pw (-1074) := Rat.mul_nonneg (by exact_mod_cast Nat.zero_le _) (Rat.le_of_lt hp)
  have hab : Rat.abs x.toRat = (m : Rat) * pw (-1074) := by
    rw [hZ]
    rcases hm with h | h
    · rw [h]; push_cast; exact abs_of_nonneg hm0
    · rw [h]
      have e : (((-(m : Int)) : Int) : Rat) * pw (-1074) = -((m : Rat) * pw (-1074)) := by
        push_cast; grind
      rw [e, Rat.abs_neg, abs_of_nonneg hm0]
  refine ⟨((m * 5 ^ 1074 * 10 ^ t : Nat) : Int), ?_⟩
  have e1 : (10 : Rat) ^ (1074 : Int) = ((10 ^ 1074 : Nat) : Rat) := Dk.z10_nat 1074
  rw [hab, ht, t10_add, e1, Dk.z10_nat]
  have e10 : ((10 ^ 1074 : Nat) : Rat) = ((5 ^ 1074 : Nat) : Rat) * ((2 ^ 1074 : Nat) : Rat) := by
    rw [show (10 : Nat) = 5 * 2 from rfl, Nat.mul_pow]; push_cast; rfl
  have e2 : pw (-1074) * ((2 ^ 1074 : Nat) : Rat) = 1 := by
    rw [← pw_natCast, ← pw_add]; rfl
  rw [e10]
  generalize ((2 ^ 1074 : Nat) : Rat) = A at e2
  generalize pw (-1074) = B at e2
  push_cast
  grind

theorem rhe_int {Z M : Int} (h : IsRoundHalfEven (Z : Rat) M) : M = Z :=
  int_pin h (by grind) (by grind)

/-- Mode 3 of `_Py_dg_dtoa` (`'%f'`, `round(x, n)`) for `|x| >= 1` and every `int`
`ndigits >= 0`: the call returns `sign(x)` and ASCII digits that read `M * 10 ** -ndigits` with
`M` the integer nearest `|x| * 10 ** ndigits`, ties to even, and `decpt` is the decimal exponent
of that value plus one (`10 ** (decpt - 1) <= value < 10 ** decpt`), so the integer part is kept:
`decpt >= 1`. Beyond `INT_MAX - 1024` dtoa.c:2385-2388 clamps `ndigits`, which changes nothing:
both roundings are exact there. Refuted on 3.14.7, where `ndigits + k + 1` wrapped. -/
def DtoaFixedKeepsIntegerPart : Prop :=
  ∀ (x : F64) (ndigits : Int), x.isFinite = true → 1 ≤ Rat.abs x.toRat →
    0 ≤ ndigits → ndigits ≤ 2147483647 →
    ∃ (out : DtoaOut) (M : Int), _Py_dg_dtoa x 3 ndigits = some out ∧ out.sign = x.sign ∧
      1 ≤ out.decpt ∧ (∀ c ∈ out.digits, isDigit c = true) ∧
      digitsValue out = (M : Rat) * (10 : Rat) ^ (-ndigits) ∧
      IsRoundHalfEven (Rat.abs x.toRat * (10 : Rat) ^ ndigits) M ∧
      (10 : Rat) ^ (out.decpt - 1) ≤ digitsValue out ∧ digitsValue out < (10 : Rat) ^ out.decpt ∧
      NoTrailZero out

open D2 Dt Dk in
/-- Every path of mode 3 for `|x| >= 1`: the quick path only with the exact `k` (a `k_check`
needs `k >= 23`, so `ilim > Quick_max`), and `bigPathF` for the rest. -/
theorem dtoaFixedKeepsIntegerPart_proven : DtoaFixedKeepsIntegerPart := by
  intro x nd hx h1 hn0 hn1
  obtain ⟨us, uf, uv⟩ := abs_facts hx
  rw [← uv] at h1
  have hz' : x.abs.isZero = false := by
    cases hz : x.abs.isZero
    · rfl
    · rw [toRat_of_isZero hz] at h1; exact absurd h1 (by decide)
  have hexp : (word0 x.abs &&& Exp_mask == Exp_mask) = false := by
    rw [exp_word us]; have := (isFinite_eq _).1 uf; simp [Exp_mask]; omega
  rw [dtoa_eqV3]
  unfold dtoaV
  simp only [sign_word, clear_sign, hexp, Bool.false_eq_true, ↓reduceIte]
  rw [if_neg (by simp [hz'])]
  rw [← uv]
  obtain ⟨tf, t1, t2, ti, ti0, ti1⟩ := trip_facts us uf hz'
  obtain ⟨kb1, kb2, hK⟩ := k_bounds uf us hz'
  have hkc := DS.kOf_kc x.abs (tripOf x.abs (d2b x.abs).2.1 (d2b x.abs).2.2).1
    (tripOf x.abs (d2b x.abs).2.1 (d2b x.abs).2.2).2.1
  obtain ⟨hDn, hDv, -⟩ := d2bSpec_proven x.abs uf
  obtain ⟨hD1, -, hD3, hD4⟩ := hDv hz'
  have hbe := be_ge uf us hz'
  have hk308 := (DQ.k_margin uf us hz').2
  have hlow := DQR.k_low uf us hz'
  have hq10 := DQ.qs_lt10 uf us hz'
  generalize hT : tripOf x.abs (d2b x.abs).2.1 (d2b x.abs).2.2 = T at tf t1 t2 ti ti0 ti1 kb1 kb2 hK hkc hk308 hlow hq10 ⊢
  obtain ⟨d2', i1, denorm⟩ := T
  simp only at tf t1 t2 ti ti0 ti1 kb1 kb2 hK hkc hk308 hlow hq10 ⊢
  obtain ⟨ku1, ku2⟩ := k_up x.abs tf t1 t2 ti0 ti1
  generalize hKK : kOf x.abs d2' i1 = KK at kb1 kb2 hK hkc hk308 hlow hq10 ku1 ku2 ⊢
  obtain ⟨k, kc⟩ := KK
  simp only at kb1 kb2 hK hkc hk308 hlow hq10 ku1 ku2 ⊢
  have hk00 : 0 ≤ k := nonneg_exp h1 hK
  have hkc23 : kc = true → 23 ≤ k := fun h => by have := hkc h; omega
  -- the clamp of dtoa.c:2385-2388
  obtain ⟨hL3, -⟩ := mode3NoWrap_proven nd k (by omega) (by omega) (by omega) (by omega)
  generalize hc : clampNdigits nd = c at hL3
  have hc0 : 0 ≤ c ∧ c ≤ precisionMax ∧ (nd ≤ precisionMax → c = nd) ∧ (precisionMax < nd → c = precisionMax) := by
    rw [← hc]; unfold clampNdigits precisionMax at *
    split
    · omega
    · split <;> omega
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
  have hk2 : 1 ≤ k → -52 ≤ be := by
    intro h; have := mt ku2 (by omega); omega
  have hx0 : 0 ≤ x.abs.toRat := by rw [toRat_of_finite uf, us]; exact mantVal_nonneg x.abs
  rw [abs_of_nonneg hx0] at hD1
  have hbe' : -1074 ≤ be := by
    have : -1074 ≤ x.abs.lsbExp := by unfold F64.lsbExp; omega
    omega
  -- what every path gives, for `c` in place of `ndigits`
  have fin : ∀ (r : List Nat × Int) (M : Int), AllDig r.1 → outVal r = (M : Rat) * (10 : Rat) ^ (-c) →
      IsRoundHalfEven (x.abs.toRat * (10 : Rat) ^ c) M → 1 ≤ outVal r →
      (10 : Rat) ^ r.2 ≤ outVal r → outVal r < (10 : Rat) ^ (r.2 + 1) → HeadOK r.1 →
      ∃ (out : DtoaOut) (M : Int), some { digits := r.1.reverse, decpt := r.2 + 1, sign := x.sign } = some out ∧
        out.sign = x.sign ∧ 1 ≤ out.decpt ∧ (∀ c ∈ out.digits, isDigit c = true) ∧
        digitsValue out = (M : Rat) * (10 : Rat) ^ (-nd) ∧
        IsRoundHalfEven (x.abs.toRat * (10 : Rat) ^ nd) M ∧
        (10 : Rat) ^ (out.decpt - 1) ≤ digitsValue out ∧ digitsValue out < (10 : Rat) ^ out.decpt ∧
        NoTrailZero out := by
    intro r M hd hv hM hv1 hlo hhi hH
    have hdp : 1 ≤ r.2 + 1 := one_le_exp hv1 hhi
    have hdv : digitsValue { digits := r.1.reverse, decpt := r.2 + 1, sign := x.sign } = outVal r := by
      rw [digitsValue_eq]
    have hdd : ∀ c ∈ r.1.reverse, isDigit c = true := fun c hc => hd c (List.mem_reverse.1 hc)
    have e : r.2 + 1 - 1 = r.2 := by omega
    by_cases hcn : nd ≤ precisionMax
    · have hcd := hc0.2.2.1 hcn
      subst hcd
      refine ⟨_, M, rfl, rfl, hdp, hdd, ?_, hM, ?_, ?_, noTrail_of_head hH _⟩
      · rw [hdv]; exact hv
      · simp only; rw [e, hdv]; exact hlo
      · simp only; rw [hdv]; exact hhi
    · -- clamped: both roundings are exact
      have hcm := hc0.2.2.2 (by omega)
      obtain ⟨Wc, hWc⟩ := int_of_large hx (c := c) (by rw [hcm]; unfold precisionMax; omega)
      obtain ⟨Wn, hWn⟩ := int_of_large hx (c := nd) (by unfold precisionMax at hcn; omega)
      rw [← uv] at hWc hWn
      rw [hWc] at hM
      have hMW := rhe_int hM
      refine ⟨_, Wn, rfl, rfl, hdp, hdd, ?_, by rw [hWn]; exact rhe_exact Wn, ?_, ?_, noTrail_of_head hH _⟩
      · rw [hdv, hv, hMW, ← hWc, ← hWn, Rat.mul_assoc, Rat.mul_assoc, ← t10_add, ← t10_add,
          show c + -c = 0 by omega, show nd + -nd = 0 by omega]
      · simp only; rw [e, hdv]; exact hlo
      · simp only; rw [hdv]; exact hhi
  -- the bignum and small-integer paths
  have hsm : 0 ≤ be → 0 ≤ k := fun _ => hk00
  have hb0 : 0 < b.val := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hD3
  obtain ⟨r0, kk, ilim, M0, hr0, hd0, hh0, hsh0, hil0, hv0, hM0, e1, e2, hcase⟩ :=
    bigPathF x.abs uf b be bbits denorm kc i1 k hDn hD1.symm hK kb1 kb2 hkc ti hbe' (by omega) hk308 hk2 hsm
      3 rfl (c + k + 1) (c + k) c hc0.1 (by omega) (fun h => by have := hkc23 h; omega) x.sign
  have hik : ilim - 1 - kk = c := by rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hkk0 : 0 ≤ kk := nonneg_exp h1 e2
  have hY : (10 : Rat) ^ (ilim - 1) ≤ x.abs.toRat * (10 : Rat) ^ (ilim - 1 - kk) := by
    have := Rat.mul_le_mul_of_nonneg_right e1 (Rat.le_of_lt (t10_pos (ilim - 1 - kk)))
    rw [← t10_add, show kk + (ilim - 1 - kk) = ilim - 1 by omega] at this
    exact this
  have hml := m_lower hil0 hY hM0
  obtain ⟨-, -, f3, f4⟩ := sig_fin hil0 hd0 hsh0 hv0 hml
  have hv1 : 1 ≤ outVal r0 := by
    rw [hv0]
    have := Rat.mul_le_mul_of_nonneg_right hml (Rat.le_of_lt (t10_pos (kk + 1 - ilim)))
    rw [← t10_add, show ilim - 1 + (kk + 1 - ilim) = kk by omega] at this
    have h10 : (1 : Rat) ≤ (10 : Rat) ^ kk := by
      have := Dk.ten_le (show (0 : Int) ≤ kk by omega); exact this
    grind
  have big : ∃ (M : Int), bigPathV x.abs 3 b be bbits denorm kc (scalesOf bbits i1 k).1 (scalesOf bbits i1 k).2.1
            (scalesOf bbits i1 k).2.2.1 (scalesOf bbits i1 k).2.2.2 k (c + k + 1) (c + k) c x.sign =
        some { digits := r0.1.reverse, decpt := r0.2 + 1, sign := x.sign } ∧
      AllDig r0.1 ∧ outVal r0 = (M : Rat) * (10 : Rat) ^ (-c) ∧
      IsRoundHalfEven (x.abs.toRat * (10 : Rat) ^ c) M := by
    refine ⟨M0, hr0, hd0, by rw [hv0]; congr 2; omega, by rw [← hik]; exact hM0⟩
  obtain ⟨M1, hb1, hb2, hb3, hb4⟩ := big
  split
  · rename_i hq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
    have hkcf : kc = false := by
      cases kc
      · rfl
      · have := hkc23 rfl; unfold Quick_max at hq; omega
    split
    · -- the quick path, with the exact `k`
      rename_i r hr
      have hHq := dtoaQuick_head _ _ _ _ _ _ r hr
      subst hkcf
      have hlowp := D2.pw_le_toRat uf us hz'
      have x0 : 0 < x.abs.toRat := Rat.not_le.1 fun hc => absurd (Rat.le_trans hlowp hc) (Rat.not_le.2 (pw_pos _))
      have hT10 : x.abs.toRat * (10 : Rat) ^ (-k) < 10 := by
        have := Rat.mul_lt_mul_of_pos_right hK (t10_pos (-k))
        rw [← t10_add, show k + 1 + -k = 1 by omega, t10_one] at this
        exact this
      obtain ⟨qf, qp, qiv, qie2, qie8⟩ := DQR.qs_iv uf x0 (by omega) hk308 (Rat.le_of_lt hT10) hlow
      unfold dtoaQuick at hr
      generalize quickScale x.abs k = Q at qf qp qiv qie2 qie8 hq10 hr
      obtain ⟨u1, ie1⟩ := Q
      simp only at qf qp qiv qie2 qie8 hq10 hr
      obtain ⟨-, -, hu10⟩ := hq10
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hr
      have hn0 : (c + k + 1 == 0) = false := by simp; omega
      have hr' := hr
      simp only [hn0, Bool.false_eq_true, ↓reduceIte] at hr'
      obtain ⟨d1', M, d2', d3'⟩ := DQR.tail_val x.abs c u1 ie1 (c + k + 1) k r qf qp hu10 hx0 qiv qie2 (by omega)
        rfl (by omega) (by unfold Quick_max at hq; omega) (fun h => absurd h (by omega)) hr
      have hsh := quickDigits_shape _ _ (c + k + 1) 1 _ [] k r hr' rfl (by omega)
      have hv' : outVal r = (M : Rat) * (10 : Rat) ^ (k + 1 - (c + k + 1)) := by
        rw [d2']; congr 2; omega
      have hS := sig_of1 (show 1 ≤ c + k + 1 by omega) d1' hsh hv' (by rw [show c + k + 1 - 1 - k = c by omega]; exact d3')
        (kb2 rfl) hK
      obtain ⟨-, -, -, g3, g4, -⟩ := hS
      have hY' : (10 : Rat) ^ (c + k) ≤ x.abs.toRat * (10 : Rat) ^ c := by
        have := Rat.mul_le_mul_of_nonneg_right (kb2 rfl) (Rat.le_of_lt (t10_pos c))
        rw [← t10_add, Int.add_comm] at this; exact this
      have hml' := m_lower (n := c + k + 1) (by omega) (by rw [show c + k + 1 - 1 = c + k by omega]; exact hY') d3'
      have hv1' : 1 ≤ outVal r := by
        rw [d2']
        have := Rat.mul_le_mul_of_nonneg_right hml' (Rat.le_of_lt (t10_pos (-c)))
        rw [← t10_add, show c + k + 1 - 1 + -c = k by omega] at this
        have h10 : (1 : Rat) ≤ (10 : Rat) ^ k := Dk.ten_le (show (0 : Int) ≤ k by omega)
        grind
      have d2'' : outVal r = (M : Rat) * (10 : Rat) ^ (-c) := by rw [d2']
      exact fin r M d1' d2'' d3' hv1' g3 g4 hHq
    · rw [hb1]; exact fin r0 M1 hb2 hb3 hb4 hv1 f3 f4 (hh0 hb0)
  · rw [hb1]; exact fin r0 M1 hb2 hb3 hb4 hv1 f3 f4 (hh0 hb0)


/-- Mode 3 of `_Py_dg_dtoa` (`'%.{p}f'`, `round(x, n)`) for every finite `x` of either sign and
every C `int` `ndigits`: the call returns `sign(x)` and ASCII digits that read
`M * 10 ** -ndigits`, with `M` the integer nearest `|x| * 10 ** ndigits`, ties to even. This
takes in the `ndigits` that `dtoa-fixed-correct` leaves out: above 323 (`'%.400f' % 0.1`, where
`|x| < 1` keeps `ilim = ndigits + k + 1` small enough for the quick path only for subnormals,
and the digit loop stops once `b = 0`), below -308 (no digits: `|x| * 10 ** ndigits < 1/2`,
the fcvt `no_digits` of dtoa.c:2645-2650 or the `ilim == 0` tests of :2444-2452 and
:2504-2509), and beyond the clamp of dtoa.c:2385-2388, where both roundings agree (exact
above `INT_MAX - 1024`, zero below its negative). -/
def DtoaMode3AllNdigits : Prop :=
  ∀ (x : F64) (ndigits : Int), x.isFinite = true → -(2 : Int) ^ 31 ≤ ndigits → ndigits < 2 ^ 31 →
    ∃ (out : DtoaOut) (M : Int), _Py_dg_dtoa x 3 ndigits = some out ∧ out.sign = x.sign ∧
      (∀ c ∈ out.digits, isDigit c = true) ∧ digitsValue out = (M : Rat) * (10 : Rat) ^ (-ndigits) ∧
      IsRoundHalfEven (Rat.abs x.toRat * (10 : Rat) ^ ndigits) M ∧
      (x.isZero = false → NoTrailZero out)

/-- `|x| * 10 ** c` is below one half once `c <= -310`: no finite double reaches `10 ** 309`. -/
theorem tiny_scale {X : Rat} {k c : Int} (h0 : 0 ≤ X) (hK : X < (10 : Rat) ^ (k + 1)) (hk : k ≤ 308)
    (hc : c ≤ -310) : 0 ≤ X * (10 : Rat) ^ c ∧ X * (10 : Rat) ^ c < 1 / 2 := by
  have hp := t10_pos c
  refine ⟨Rat.mul_nonneg h0 (Rat.le_of_lt hp), ?_⟩
  have a1 : X * (10 : Rat) ^ c < (10 : Rat) ^ (k + 1) * (10 : Rat) ^ c := Rat.mul_lt_mul_of_pos_right hK hp
  rw [← t10_add] at a1
  have a2 : (10 : Rat) ^ (k + 1 + c) ≤ (10 : Rat) ^ (-1 : Int) := Dk.ten_le (by omega)
  have a3 : (10 : Rat) ^ (-1 : Int) < 1 / 2 := by decide +kernel
  grind

open D2 Dt Dk in
/-- Mode 3 for every C `int` `ndigits`, every path; with `try_quick = false` (mode 7) the quick
path is skipped. -/
theorem mode3_core (tq : Bool) (x : F64) (nd : Int) (hx : x.isFinite = true) (hn0 : -(2 : Int) ^ 31 ≤ nd)
    (hn1 : nd < 2 ^ 31) :
    ∃ (out : DtoaOut) (M : Int), dtoaVq x 3 tq nd = some out ∧ out.sign = x.sign ∧
      (∀ c ∈ out.digits, isDigit c = true) ∧ digitsValue out = (M : Rat) * (10 : Rat) ^ (-nd) ∧
      IsRoundHalfEven (Rat.abs x.toRat * (10 : Rat) ^ nd) M ∧
      (x.isZero = false → NoTrailZero out) := by
  obtain ⟨us, uf, uv⟩ := abs_facts hx
  have hexp : (word0 x.abs &&& Exp_mask == Exp_mask) = false := by
    rw [exp_word us]; have := (isFinite_eq _).1 uf; simp [Exp_mask]; omega
  unfold dtoaVq
  simp only [sign_word, clear_sign, hexp, Bool.false_eq_true, ↓reduceIte]
  by_cases hz : x.abs.isZero = true
  · rw [if_pos hz]
    refine ⟨_, 0, rfl, rfl, fun c hc => by simp at hc; subst hc; decide, by rw [digitsValue_zero]; simp, ?_,
      fun h => by rw [← abs_isZero, hz] at h; cases h⟩
    rw [← uv, toRat_of_isZero hz, Rat.zero_mul]; exact rhe_exact 0
  rw [if_neg hz]
  have hz' : x.abs.isZero = false := by simpa using hz
  rw [← uv]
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
  have hq' := fun k kc => DQR.dtoaQuickRounds_proven x.abs c uf us hz' k kc
  generalize hT : tripOf x.abs (d2b x.abs).2.1 (d2b x.abs).2.2 = T at tf t1 t2 ti ti0 ti1 kb1 kb2 hK hkc hk308 hq' ⊢
  obtain ⟨d2', i1, denorm⟩ := T
  simp only at tf t1 t2 ti ti0 ti1 kb1 kb2 hK hkc hk308 hq' ⊢
  obtain ⟨ku1, ku2⟩ := k_up x.abs tf t1 t2 ti0 ti1
  have hknn : 0 ≤ i1 → 1 ≤ x.abs.toRat → 0 ≤ (kOf x.abs d2' i1).1 := fun h0 h1 =>
    k_nonneg uf h1 tf t1 t2 h0 ti1
  generalize hKK : kOf x.abs d2' i1 = KK at kb1 kb2 hK hkc hk308 hq' ku1 ku2 hknn ⊢
  obtain ⟨k, kc⟩ := KK
  simp only at kb1 kb2 hK hkc hk308 hq' ku1 ku2 hknn ⊢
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
  -- from the rounding at `c` to the rounding at `ndigits`
  have fin : ∀ (r : List Nat × Int) (M : Int), AllDig r.1 → outVal r = (M : Rat) * (10 : Rat) ^ (-c) →
      IsRoundHalfEven (x.abs.toRat * (10 : Rat) ^ c) M → HeadOK r.1 →
      ∃ (out : DtoaOut) (M : Int), some { digits := r.1.reverse, decpt := r.2 + 1, sign := x.sign } = some out ∧
        out.sign = x.sign ∧ (∀ c ∈ out.digits, isDigit c = true) ∧
        digitsValue out = (M : Rat) * (10 : Rat) ^ (-nd) ∧
        IsRoundHalfEven (x.abs.toRat * (10 : Rat) ^ nd) M ∧
        (x.isZero = false → NoTrailZero out) := by
    intro r M hd hv hM hH
    have hdv : digitsValue { digits := r.1.reverse, decpt := r.2 + 1, sign := x.sign } = outVal r := by
      rw [digitsValue_eq]
    have hdd : ∀ c ∈ r.1.reverse, isDigit c = true := fun c hc => hd c (List.mem_reverse.1 hc)
    by_cases hlo : nd < -precisionMax
    · -- both roundings are 0
      have hcm := hc0.2.2.2.2 hlo
      unfold precisionMax at hcm hlo
      obtain ⟨q0, q1⟩ := tiny_scale hx0 hK hk308 (show c ≤ -310 by omega)
      obtain ⟨p0, p1⟩ := tiny_scale hx0 hK hk308 (show nd ≤ -310 by omega)
      have hM0 : M = 0 := int_pin hM (by push_cast; grind) (by push_cast; grind)
      refine ⟨_, 0, rfl, rfl, hdd, ?_, ?_, fun _ => noTrail_of_head hH _⟩
      · rw [hdv, hv, hM0]; simp
      · unfold IsRoundHalfEven
        refine ⟨?_, fun _ => by decide⟩
        have e0 : x.abs.toRat * (10 : Rat) ^ nd - ((0 : Int) : Rat) = x.abs.toRat * (10 : Rat) ^ nd := by push_cast; grind
        rw [e0, abs_of_nonneg p0]
        exact Rat.le_of_lt p1
    by_cases hhi : precisionMax < nd
    · -- clamped above: both roundings are exact
      have hcm := hc0.2.2.2.1 hhi
      obtain ⟨Wc, hWc⟩ := int_of_large hx (c := c) (by rw [hcm]; unfold precisionMax; omega)
      obtain ⟨Wn, hWn⟩ := int_of_large hx (c := nd) (by unfold precisionMax at hhi; omega)
      rw [← uv] at hWc hWn
      rw [hWc] at hM
      have hMW := rhe_int hM
      refine ⟨_, Wn, rfl, rfl, hdd, ?_, by rw [hWn]; exact rhe_exact Wn, fun _ => noTrail_of_head hH _⟩
      rw [hdv, hv, hMW, ← hWc, ← hWn, Rat.mul_assoc, Rat.mul_assoc, ← t10_add, ← t10_add,
        show c + -c = 0 by omega, show nd + -nd = 0 by omega]
    · have hcd := hc0.2.2.1 (by omega) (by omega)
      subst hcd
      exact ⟨_, M, rfl, rfl, hdd, by rw [hdv]; exact hv, hM, fun _ => noTrail_of_head hH _⟩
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
  obtain ⟨r0, M0, hr0, hd0, hM01, hM02, hH0⟩ := big
  split
  · rename_i hq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
    split
    · rename_i r hr
      obtain ⟨hd, M, hM1, hM2⟩ := hq' k kc rfl hq.2.1 (by unfold Quick_max at hq; omega) r hr
      exact fin r M hd hM1 hM2 (dtoaQuick_head _ _ _ _ _ _ r hr)
    · rw [hr0]; exact fin r0 M0 hd0 hM01 hM02 hH0
  · rw [hr0]; exact fin r0 M0 hd0 hM01 hM02 hH0

theorem dtoaMode3AllNdigits_proven : DtoaMode3AllNdigits := by
  intro x nd hx hn0 hn1
  rw [D2.dtoa_eqVq3]
  exact mode3_core true x nd hx hn0 hn1

/-- Mode 7 (a debugging mode: mode 3 without the floating-point quick path, dtoa.c:2353-2357),
which CPython never calls, returns what `DtoaMode3AllNdigits` says mode 3 returns. -/
def DtoaMode7AllNdigits : Prop :=
  ∀ (x : F64) (ndigits : Int), x.isFinite = true → -(2 : Int) ^ 31 ≤ ndigits → ndigits < 2 ^ 31 →
    ∃ (out : DtoaOut) (M : Int), _Py_dg_dtoa x 7 ndigits = some out ∧ out.sign = x.sign ∧
      (∀ c ∈ out.digits, isDigit c = true) ∧ digitsValue out = (M : Rat) * (10 : Rat) ^ (-ndigits) ∧
      IsRoundHalfEven (Rat.abs x.toRat * (10 : Rat) ^ ndigits) M ∧
      (x.isZero = false → NoTrailZero out)

theorem dtoaMode7AllNdigits_proven : DtoaMode7AllNdigits := by
  intro x nd hx hn0 hn1
  rw [D2.dtoa_eqVq7]
  exact mode3_core false x nd hx hn0 hn1

/-! ## Modes 0 and 1 have no trailing zero

Neither mode strips (the strips of dtoa.c:2484-2485, :2533-2535 and :2785-2786 are on paths
modes 0 and 1 never take), but their statements already rule a last `0` out: the digits with
the last `0` dropped would be a shorter string of the same value. -/

/-- A digit string whose value has a property no string of one digit fewer has does not end in
`0`. -/
theorem noTrail_of_short {out : DtoaOut} (hd : ∀ c ∈ out.digits, isDigit c = true) (P : Rat → Prop)
    (hP : P (digitsValue out))
    (hns : ∀ (M : Nat) (e : Int), M < 10 ^ (out.digits.length - 1) → ¬ P ((M : Rat) * (10 : Rat) ^ e)) :
    NoTrailZero out := by
  obtain ⟨ds, dp, sg⟩ := out
  unfold NoTrailZero
  intro hl
  simp only at hd hP hns hl
  have hv : digitsValue { digits := ds, decpt := dp, sign := sg } = outVal (ds.reverse, dp - 1) := by
    have := digitsValue_eq (ds.reverse, dp - 1) sg
    simp only [List.reverse_reverse, show dp - 1 + 1 = dp by omega] at this
    exact this
  rw [hv] at hP
  rw [← List.head?_reverse] at hl
  have hmem : ∀ c ∈ ds.reverse, isDigit c = true := fun c hc => hd c (List.mem_reverse.1 hc)
  have hlen : ds.length = ds.reverse.length := by simp
  rw [hlen] at hns
  generalize ds.reverse = rs at hl hP hmem hns
  cases rs with
  | nil => simp at hl
  | cons d t =>
    simp only [List.head?_cons, Option.some.injEq] at hl
    subst hl
    have ht : AllDig t := fun c hc => hmem c (List.mem_cons_of_mem _ hc)
    have hlt := revVal_lt t ht
    apply hns (revVal t) (dp - t.length) (by simpa using hlt)
    have e : outVal (48 :: t, dp - 1) = ((revVal t : Nat) : Rat) * (10 : Rat) ^ (dp - (t.length : Int)) := by
      unfold outVal
      simp only [revVal, List.length_cons, Nat.sub_self, Nat.add_zero]
      rw [show dp - 1 + 1 - ((t.length + 1 : Nat) : Int) = dp - (t.length : Int) - 1 by push_cast; omega]
      have h10 : (10 : Rat) ^ (dp - (t.length : Int)) = 10 * (10 : Rat) ^ (dp - (t.length : Int) - 1) := by
        rw [show dp - (t.length : Int) = 1 + (dp - (t.length : Int) - 1) by omega, t10_add, t10_one]
        congr 2; omega
      rw [h10]; push_cast; grind
    rw [← e]; exact hP

/-- Mode 0 (`repr`) returns no last `0`: a consequence of `DtoaShortestRoundTrip`. -/
theorem dtoaMode0_noTrail (x : F64) (hx : x.isFinite = true) (hz : x.isZero = false) :
    ∃ out, _Py_dg_dtoa x 0 0 = some out ∧ NoTrailZero out := by
  obtain ⟨out, h, -, hd, hv, hns⟩ := DS.dtoaShortestRoundTrip_proven x hx hz
  exact ⟨out, h, noTrail_of_short hd (fun v => ofRat v = x.abs) hv hns⟩

/-- Mode 1 returns no last `0`: a consequence of `DtoaMode1Shortest`. -/
theorem dtoaMode1_noTrail (x : F64) (hx : x.isFinite = true) (hz : x.isZero = false) (nd : Int) :
    ∃ out, _Py_dg_dtoa x 1 nd = some out ∧ NoTrailZero out := by
  obtain ⟨out, h, -, hd, hin, -, hns⟩ := DS.dtoaMode1Shortest_proven x hx hz nd
  exact ⟨out, h, noTrail_of_short hd (fun v => DS.InIv x.abs.toRat (DS.loH x.abs) (DS.hiH x.abs) false v) hin
    (fun M e hM => hns M e hM)⟩

end PyLean.Binary64
