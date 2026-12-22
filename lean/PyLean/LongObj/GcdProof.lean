import PyLean.Registry
import PyLean.LongObj.Gcd
import PyLean.LongObj.DivOps
import PyLean.MathInt.Lehmer

/-!
`_PyLong_GCD` with its digit loop returns `gcd(|a|, |b|)` for every pair of ints, with no
`int64_t` overflow anywhere.

The new fact is a bound on the cofactors: after `k >= 1` accepted steps of the inner loop,
`D + B <= x - y` and `A <= y` (from the choice of `q` and the test `s <= t`), so with
`x' = D*x + B*y` and `y' = C*x + A*y` below `2**60`, every cofactor is at most `2**30`
(the comment at :5808-5809 says `PyLong_MASK`). The carries then stay within `2**32` and
the digit loop stores the low `size_a` digits of `A*a - B*b` and `D*b - C*a`, which is
`MathInt.lehmerNew`.
-/

namespace PyLean.LongObj.Gcd

open PyLean PyLean.MathInt PyLean.LongObj

/-! ### The digit loop -/

theorem s64_ok {v : Int} (h1 : -(2 ^ 62) ≤ v) (h2 : v ≤ 2 ^ 62) : s64 v = .ok v := by
  unfold s64; rw [inI64_of (by omega) (by omega)]; rfl

theorem mul_bound (A : Int) (a : Nat) (h1 : -(2 ^ 30) ≤ A) (h2 : A ≤ 2 ^ 30) (ha : a < 2 ^ 30) :
    -(2 ^ 60) ≤ A * a ∧ A * a ≤ 2 ^ 60 := by
  have e1 : A * (a : Int) ≤ 2 ^ 30 * (a : Int) := Int.mul_le_mul_of_nonneg_right h2 (by omega)
  have e2 : -(2 ^ 30) * (a : Int) ≤ A * (a : Int) := Int.mul_le_mul_of_nonneg_right h1 (by omega)
  omega

/-- One digit step of the loop, as values: the stored digit and the shifted carry. -/
theorem emod_step (Z W : Int) (n : Nat) :
    Z % 2 ^ 30 + 2 ^ 30 * ((Z / 2 ^ 30 + W) % 2 ^ (30 * n)) =
      (Z + 2 ^ 30 * W) % 2 ^ (30 * (n + 1)) := by
  have hN : (0 : Int) < 2 ^ (30 * n) := Int.pow_pos (by decide)
  have hMN : (2 : Int) ^ (30 * (n + 1)) = 2 ^ 30 * 2 ^ (30 * n) := by
    rw [← Int.pow_add]; congr 1; omega
  generalize hu : Z / 2 ^ 30 + W = u
  have hZ : Z + 2 ^ 30 * W = Z % 2 ^ 30 + 2 ^ 30 * u := by
    rw [← hu]; omega
  generalize hNv : (2 : Int) ^ (30 * n) = N at *
  rw [hZ, hMN]
  have hu' : u = u % N + N * (u / N) := by
    have := Int.emod_add_ediv_mul u N; rw [Int.mul_comm N]; omega
  have e : Z % 2 ^ 30 + 2 ^ 30 * u = (Z % 2 ^ 30 + 2 ^ 30 * (u % N)) + (2 ^ 30 * N) * (u / N) := by
    conv => lhs; rw [hu']
    grind
  rw [e, Int.add_mul_emod_self_left]
  have r1 : 0 ≤ u % N := Int.emod_nonneg _ (by omega)
  have r2 : u % N < N := Int.emod_lt_of_pos _ hN
  have r3 : 2 ^ 30 * (u % N) ≤ 2 ^ 30 * (N - 1) := Int.mul_le_mul_of_nonneg_left (by omega) (by decide)
  have r4 : (0 : Int) ≤ 2 ^ 30 * (u % N) := Int.mul_nonneg (by decide) r1
  have r5 : 2 ^ 30 * (N - 1) = 2 ^ 30 * N - 2 ^ 30 := by grind
  have k0 : 0 ≤ Z % 2 ^ 30 := Int.emod_nonneg _ (by decide)
  have k1 : Z % 2 ^ 30 < 2 ^ 30 := Int.emod_lt_of_pos _ (by decide)
  generalize Z % 2 ^ 30 = k at *
  generalize 2 ^ 30 * (u % N) = m at *
  generalize (2 : Int) ^ 30 * N = MN at *
  rw [Int.emod_eq_of_lt (by omega) (by omega)]

theorem hcast (x y : Nat) : ((x + 2 ^ 30 * y : Nat) : Int) = (x : Int) + 2 ^ 30 * (y : Int) := by
  omega

theorem lowDigit_cast (c : Int) : (lowDigit c : Int) = c % 2 ^ 30 := by
  unfold lowDigit; omega

/-- The second loop: the low digits of `cc + A*a` and `dc - C*a`. -/
theorem carryTail_spec (A C : Int) (hA1 : -(2 ^ 30) ≤ A) (hA2 : A ≤ 2 ^ 30)
    (hC1 : -(2 ^ 30) ≤ C) (hC2 : C ≤ 2 ^ 30) :
    ∀ (as : List Nat) (cc dc : Int), IsDigits as → -(2 ^ 32) ≤ cc → cc ≤ 2 ^ 32 →
      -(2 ^ 32) ≤ dc → dc ≤ 2 ^ 32 →
      ∃ cs ds, carryTail A C as cc dc = .ok (cs, ds) ∧
        (val cs : Int) = (cc + A * val as) % 2 ^ (30 * as.length) ∧
        (val ds : Int) = (dc - C * val as) % 2 ^ (30 * as.length)
  | [], cc, dc, _, _, _, _, _ => ⟨[], [], rfl, by simp, by simp⟩
  | a :: as, cc, dc, hd, c1, c2, d1, d2 => by
    obtain ⟨ha, hds⟩ := isDigits_cons.1 hd
    obtain ⟨m1, m2⟩ := mul_bound A a hA1 hA2 ha
    obtain ⟨n1, n2⟩ := mul_bound C a hC1 hC2 ha
    obtain ⟨cs, ds, hrun, hc, hdv⟩ := carryTail_spec A C hA1 hA2 hC1 hC2 as
      (sar30 (cc + A * a)) (sar30 (dc - C * a)) hds
      (by unfold sar30; omega) (by unfold sar30; omega) (by unfold sar30; omega)
      (by unfold sar30; omega)
    refine ⟨lowDigit (cc + A * a) :: cs, lowDigit (dc - C * a) :: ds, ?_, ?_, ?_⟩
    · rw [carryTail, s64_ok (v := A * a) (by omega) (by omega)]
      simp only [bind, Except.bind]
      rw [s64_ok (v := cc + A * a) (by omega) (by omega)]
      simp only []
      rw [s64_ok (v := C * a) (by omega) (by omega)]
      simp only []
      rw [s64_ok (v := dc - C * a) (by omega) (by omega)]
      simp only []
      rw [hrun]; rfl
    · simp only [val_cons, List.length_cons]
      rw [hcast]
      rw [lowDigit_cast, hc]
      unfold sar30
      rw [emod_step, hcast]
      congr 1; grind
    · simp only [val_cons, List.length_cons]
      rw [hcast]
      rw [lowDigit_cast, hdv]
      unfold sar30
      have := emod_step (dc - C * a) (-(C * val as)) as.length
      rw [show (dc - C * ↑a) / 2 ^ 30 - C * ↑(val as) = (dc - C * ↑a) / 2 ^ 30 + -(C * ↑(val as))
        by omega, this, hcast]
      congr 1; grind

/-- The whole digit loop: the low `size_a` digits of `cc + A*a - B*b` and `dc + D*b - C*a`. -/
theorem carryLoop_spec (A B C D : Int) (hA1 : -(2 ^ 30) ≤ A) (hA2 : A ≤ 2 ^ 30)
    (hB1 : -(2 ^ 30) ≤ B) (hB2 : B ≤ 2 ^ 30) (hC1 : -(2 ^ 30) ≤ C) (hC2 : C ≤ 2 ^ 30)
    (hD1 : -(2 ^ 30) ≤ D) (hD2 : D ≤ 2 ^ 30) :
    ∀ (as bs : List Nat) (cc dc : Int), IsDigits as → IsDigits bs → bs.length ≤ as.length →
      -(2 ^ 32) ≤ cc → cc ≤ 2 ^ 32 → -(2 ^ 32) ≤ dc → dc ≤ 2 ^ 32 →
      ∃ cs ds, carryLoop A B C D as bs cc dc = .ok (cs, ds) ∧
        (val cs : Int) = (cc + A * val as - B * val bs) % 2 ^ (30 * as.length) ∧
        (val ds : Int) = (dc + D * val bs - C * val as) % 2 ^ (30 * as.length)
  | as, [], cc, dc, ha, _, _, c1, c2, d1, d2 => by
    obtain ⟨cs, ds, h, h1, h2⟩ := carryTail_spec A C hA1 hA2 hC1 hC2 as cc dc ha c1 c2 d1 d2
    refine ⟨cs, ds, by rw [carryLoop]; exact h, by simp [h1], by simp [h2]⟩
  | [], _ :: _, _, _, _, _, hl, _, _, _, _ => by simp at hl
  | a :: as, b :: bs, cc, dc, hda, hdb, hl, c1, c2, d1, d2 => by
    obtain ⟨ha, hdas⟩ := isDigits_cons.1 hda
    obtain ⟨hb, hdbs⟩ := isDigits_cons.1 hdb
    obtain ⟨m1, m2⟩ := mul_bound A a hA1 hA2 ha
    obtain ⟨n1, n2⟩ := mul_bound B b hB1 hB2 hb
    obtain ⟨o1, o2⟩ := mul_bound D b hD1 hD2 hb
    obtain ⟨p1, p2⟩ := mul_bound C a hC1 hC2 ha
    obtain ⟨cs, ds, hrun, hc, hdv⟩ := carryLoop_spec A B C D hA1 hA2 hB1 hB2 hC1 hC2 hD1 hD2 as bs
      (sar30 (cc + (A * a - B * b))) (sar30 (dc + (D * b - C * a))) hdas hdbs
      (by simp at hl; omega)
      (by unfold sar30; omega) (by unfold sar30; omega) (by unfold sar30; omega)
      (by unfold sar30; omega)
    refine ⟨lowDigit (cc + (A * a - B * b)) :: cs, lowDigit (dc + (D * b - C * a)) :: ds, ?_, ?_, ?_⟩
    · rw [carryLoop, s64_ok (v := A * a) (by omega) (by omega)]
      simp only [bind, Except.bind]
      rw [s64_ok (v := B * b) (by omega) (by omega)]
      simp only []
      rw [s64_ok (v := A * a - B * b) (by omega) (by omega)]
      simp only []
      rw [s64_ok (v := cc + (A * a - B * b)) (by omega) (by omega)]
      simp only []
      rw [s64_ok (v := D * b) (by omega) (by omega)]
      simp only []
      rw [s64_ok (v := C * a) (by omega) (by omega)]
      simp only []
      rw [s64_ok (v := D * b - C * a) (by omega) (by omega)]
      simp only []
      rw [s64_ok (v := dc + (D * b - C * a)) (by omega) (by omega)]
      simp only []
      rw [hrun]; rfl
    · simp only [val_cons, List.length_cons]
      rw [hcast]
      rw [lowDigit_cast, hc]
      unfold sar30
      have := emod_step (cc + (A * a - B * b)) (A * val as - B * val bs) as.length
      rw [show (cc + (A * ↑a - B * ↑b)) / 2 ^ 30 + A * ↑(val as) - B * ↑(val bs) =
        (cc + (A * ↑a - B * ↑b)) / 2 ^ 30 + (A * ↑(val as) - B * ↑(val bs)) by omega, this,
        hcast, hcast]
      congr 1; grind
    · simp only [val_cons, List.length_cons]
      rw [hcast]
      rw [lowDigit_cast, hdv]
      have := emod_step (dc + (D * b - C * a)) (D * val bs - C * val as) as.length
      unfold sar30
      rw [show (dc + (D * ↑b - C * ↑a)) / 2 ^ 30 + D * ↑(val bs) - C * ↑(val as) =
        (dc + (D * ↑b - C * ↑a)) / 2 ^ 30 + (D * ↑(val bs) - C * ↑(val as)) by omega, this,
        hcast, hcast]
      congr 1; grind

/-! ### The cofactor bound -/

/-- Invariant of the inner loop for the cofactor bound: the relation to the top bits `xp, yp`
(swapped at each step, as in `MathInt.LInv`), and, after the first step, `D + B <= x - y`
and `A <= y`. -/
def QInv (st : LehmerState) (xp yp : Int) : Prop :=
  st.x = st.A * xp - st.B * yp ∧ st.y = st.D * yp - st.C * xp ∧ st.A * st.D - st.B * st.C = 1 ∧
  1 ≤ st.A ∧ 1 ≤ st.D ∧ 0 ≤ st.B ∧ 0 ≤ st.C ∧ st.C ≤ st.y ∧ st.y ≤ st.x ∧
  0 ≤ xp ∧ xp < 2 ^ 60 ∧ 0 ≤ yp ∧ yp < 2 ^ 60 ∧ st.B ≤ 2 ^ 30 ∧
  (st.k = 0 ∨ (st.D + st.B ≤ st.x - st.y ∧ st.A ≤ st.y))

theorem sq_bound (u v P : Int) (hu : 0 ≤ u) (huv : u ≤ v) (h : u * v ≤ P) (hP : P < 2 ^ 60) :
    u ≤ 2 ^ 30 := by
  by_cases hc : u ≤ 2 ^ 30
  · exact hc
  have h1 : (2 ^ 30 + 1 : Int) * (2 ^ 30 + 1) ≤ u * v :=
    Int.mul_le_mul (by omega) (by omega) (by decide) (by omega)
  have : (2 ^ 30 + 1 : Int) * (2 ^ 30 + 1) = 1152921506754330625 := by decide
  omega

theorem inverse_rel (st : LehmerState) (xp yp : Int)
    (hx : st.x = st.A * xp - st.B * yp) (hy : st.y = st.D * yp - st.C * xp)
    (hdet : st.A * st.D - st.B * st.C = 1) :
    xp = st.D * st.x + st.B * st.y ∧ yp = st.C * st.x + st.A * st.y := by
  constructor
  · have : (st.A * st.D - st.B * st.C) * xp = xp := by rw [hdet, Int.one_mul]
    rw [hx, hy]; grind
  · have : (st.A * st.D - st.B * st.C) * yp = yp := by rw [hdet, Int.one_mul]
    rw [hx, hy]; grind

theorem inner_q : ∀ (fuel : Nat) (st st' : LehmerState) (xp yp : Int), QInv st xp yp →
    lehmerInner fuel st = .ok st' → ∃ xp' yp', QInv st' xp' yp' := by
  intro fuel
  induction fuel with
  | zero => intro st st' xp yp _ h; simp [lehmerInner] at h
  | succ f ih =>
    intro st st' xp yp hq h
    obtain ⟨hx, hy, hdet, hA, hD, hB, hC, hCy, hyx, hxp0, hxp, hyp0, hyp, hB30, hk⟩ := hq
    have hq0 : QInv st xp yp :=
      ⟨hx, hy, hdet, hA, hD, hB, hC, hCy, hyx, hxp0, hxp, hyp0, hyp, hB30, hk⟩
    obtain ⟨exp, eyp⟩ := inverse_rel st xp yp hx hy hdet
    simp only [lehmerInner] at h
    split at h
    · cases h
    split at h
    · cases h; exact ⟨xp, yp, hq0⟩
    rename_i hyc0
    split at h
    · cases h
    split at h
    · cases h; exact ⟨xp, yp, hq0⟩
    rename_i hrej
    split at h
    · cases h
    have hyc : 1 ≤ st.y - st.C := by omega
    have hnum : 0 ≤ st.x + (st.A - 1) := by omega
    have htd : (st.x + (st.A - 1)).tdiv (st.y - st.C) = (st.x + (st.A - 1)) / (st.y - st.C) :=
      Int.tdiv_eq_ediv_of_nonneg hnum
    rw [htd] at h hrej
    generalize hqd : (st.x + (st.A - 1)) / (st.y - st.C) = q at h hrej
    have hq2 : st.x + st.A - 1 < (q + 1) * (st.y - st.C) := by
      rw [← hqd]
      have := Int.lt_mul_ediv_self_add (x := st.x + (st.A - 1)) (show 0 < st.y - st.C by omega)
      grind
    have hq1 : 1 ≤ q := by
      rw [← hqd]; exact (Int.le_ediv_iff_mul_le (by omega)).mpr (by omega)
    have hqC : 0 ≤ q * st.C := Int.mul_nonneg (by omega) hC
    have hqD : st.D ≤ q * st.D := by
      have := Int.mul_le_mul_of_nonneg_right hq1 (show 0 ≤ st.D by omega); omega
    have e2 : (q + 1) * (st.y - st.C) = q * st.y - q * st.C + st.y - st.C := by grind
    have hacc : st.B + q * st.D ≤ st.x - q * st.y := by omega
    -- C <= 2^30 at the current state, so B' = C is bounded
    have hC30 : st.C ≤ 2 ^ 30 := by
      have h1 : st.C * st.x ≤ yp := by
        have := Int.mul_nonneg (show 0 ≤ st.A by omega) (show 0 ≤ st.y by omega); omega
      exact sq_bound st.C st.x yp hC (by omega) h1 hyp
    apply ih _ st' yp xp _ h
    dsimp only [QInv]
    refine ⟨hy, by rw [hx, hy]; grind, by grind, hD, by omega, hC, by omega, hacc, by omega,
      hyp0, hyp, hxp0, hxp, hC30, Or.inr ⟨by omega, by omega⟩⟩

/-- After at least one accepted step, every cofactor is at most `2**30`. -/
theorem cofactor_bound (st : LehmerState) (xp yp : Int) (hq : QInv st xp yp) (hk : st.k ≠ 0) :
    st.A ≤ 2 ^ 30 ∧ st.B ≤ 2 ^ 30 ∧ st.C ≤ 2 ^ 30 ∧ st.D ≤ 2 ^ 30 := by
  obtain ⟨hx, hy, hdet, hA, hD, hB, hC, hCy, hyx, hxp0, hxp, hyp0, hyp, hB30, hk'⟩ := hq
  obtain ⟨exp, eyp⟩ := inverse_rel st xp yp hx hy hdet
  rcases hk' with h0 | ⟨hDB, hAy⟩
  · exact absurd h0 hk
  have f1 := Int.mul_nonneg (show 0 ≤ st.B by omega) (show 0 ≤ st.y by omega)
  have f2 := Int.mul_nonneg (show 0 ≤ st.A by omega) (show 0 ≤ st.y by omega)
  have f3 := Int.mul_nonneg (show 0 ≤ st.C by omega) (show 0 ≤ st.x by omega)
  have f4 := Int.mul_nonneg (show 0 ≤ st.D by omega) (show 0 ≤ st.x by omega)
  refine ⟨sq_bound st.A st.y yp (by omega) hAy (by omega) hyp, hB30,
    sq_bound st.C st.x yp hC (by omega) (by omega) hyp,
    sq_bound st.D st.x xp (by omega) (by omega) (by omega) hxp⟩

/-! ### One outer pass -/

theorem lehmerNewD_eq (st : LehmerState) (a b : Nat) (hba : b ≤ a)
    (hA : 0 ≤ st.A) (hB : 0 ≤ st.B) (hC : 0 ≤ st.C) (hD : 0 ≤ st.D)
    (h : st.A ≤ 2 ^ 30 ∧ st.B ≤ 2 ^ 30 ∧ st.C ≤ 2 ^ 30 ∧ st.D ≤ 2 ^ 30) :
    lehmerNewD st a b = .ok (lehmerNew st a b) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hl : (digitsOf b).length ≤ (digitsOf a).length := by
    rw [length_digitsOf, length_digitsOf]; exact digitCount_mono hba
  unfold lehmerNewD lehmerNew
  by_cases hp : st.k % 2 = 1
  · simp only [hp, ite_true]
    obtain ⟨cs, ds, hrun, hc, hd⟩ := carryLoop_spec (-st.B) (-st.A) (-st.D) (-st.C)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (digitsOf a) (digitsOf b) 0 0 (digitsOf_digits a) (digitsOf_digits b) hl
      (by decide) (by decide) (by decide) (by decide)
    simp only [hrun, bind, Except.bind, pure, Except.pure, val_normalize]
    rw [val_digitsOf, val_digitsOf, length_digitsOf, Int.zero_add] at hc hd
    rw [← hc, ← hd]; simp
  · simp only [hp, ite_false]
    obtain ⟨cs, ds, hrun, hc, hd⟩ := carryLoop_spec st.A st.B st.C st.D
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (digitsOf a) (digitsOf b) 0 0 (digitsOf_digits a) (digitsOf_digits b) hl
      (by decide) (by decide) (by decide) (by decide)
    simp only [hrun, bind, Except.bind, pure, Except.pure, val_normalize]
    rw [val_digitsOf, val_digitsOf, length_digitsOf, Int.zero_add] at hc hd
    rw [← hc, ← hd]; simp

/-- On `0 <= b <= a`, one pass with the digit loop is the pass of `MathInt.lehmerOuterStep`. -/
theorem outerStepD_eq (a b : Nat) (hba : b ≤ a) : outerStepD a b = lehmerOuterStep a b := by
  unfold outerStepD lehmerOuterStep
  by_cases hsa : digitCount a ≤ 2
  · rw [if_pos hsa, if_pos hsa]
  rw [if_neg hsa, if_neg hsa]
  by_cases hsb : digitCount b = 0
  · rw [if_pos hsb, if_pos hsb]
  rw [if_neg hsb, if_neg hsb]
  -- the top 60 bits, as in `MathInt.lehmerOuterStep_spec`
  have hx60 : a >>> lehmerShift a < 2 ^ 60 := by
    unfold lehmerShift
    generalize hnb : bitLength (a >>> (30 * (digitCount a - 1))) = nb
    have h1 : a >>> (30 * (digitCount a - 1)) < 2 ^ nb := by rw [← hnb]; exact lt_two_pow_bitLength' _
    rw [Nat.shiftRight_eq_div_pow] at h1 ⊢
    have h2 : a < 2 ^ nb * 2 ^ (30 * (digitCount a - 1)) :=
      (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mp h1
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
    have e : 2 ^ 60 * 2 ^ (30 * (digitCount a - 3) + nb) = 2 ^ nb * 2 ^ (30 * (digitCount a - 1)) := by
      rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    omega
  have hyx0 : b >>> lehmerShift a ≤ a >>> lehmerShift a := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]; exact Nat.div_le_div_right hba
  generalize a >>> lehmerShift a = x0 at *
  generalize b >>> lehmerShift a = y0 at *
  have hinit : QInv ⟨(x0 : Int), (y0 : Int), 1, 0, 0, 1, 0⟩ x0 y0 := by
    dsimp only [QInv]
    refine ⟨by simp, by simp, by decide, by decide, by decide, by decide, by decide, by omega,
      by omega, by omega, by omega, by omega, by omega, by decide, Or.inl rfl⟩
  cases hrun : lehmerInner lehmerInnerFuel ⟨(x0 : Int), (y0 : Int), 1, 0, 0, 1, 0⟩ with
  | error e => rfl
  | ok st =>
    dsimp only
    by_cases hk : st.k = 0
    · rw [if_pos hk, if_pos hk]
    rw [if_neg hk, if_neg hk]
    obtain ⟨xp, yp, hq⟩ := inner_q _ _ _ _ _ hinit hrun
    have hb := cofactor_bound st xp yp hq hk
    obtain ⟨-, -, -, hA, hD, hB, hC, -⟩ := hq
    rw [lehmerNewD_eq st a b hba (by omega) hB hC (by omega) hb]

theorem outerD_spec : ∀ (fuel a b : Nat), b ≤ a → b < fuel → outerD fuel a b = .ok (Nat.gcd a b) := by
  intro fuel
  induction fuel with
  | zero => intro a b _ h; omega
  | succ f ih =>
    intro a b hba hf
    rw [outerD, outerStepD_eq a b hba]
    rcases lehmerOuterStep_spec a b hba with h | ⟨c, d, h, hdc, hdb, hg⟩
    · rw [h]
    · rw [h]; dsimp only; rw [ih c d hdc (by omega), hg]

/-- `_PyLong_GCD`, longobject.c:5746-5951, digit loop included: for every pair of ints the
result is `gcd(|a|, |b|)`, and no `int64_t` intermediate overflows (the model returns the C
undefined-behaviour error otherwise). -/
def GcdDigitsExact : Prop := ∀ a b : Int, pyLongGCDD a b = .ok (Int.gcd a b)

theorem gcdDigitsExact_proven : GcdDigitsExact := by
  intro a b
  unfold pyLongGCDD
  split
  · rw [gcdSimple_eq]
  · dsimp only
    by_cases h : a.natAbs < b.natAbs
    · simp only [h, ite_true]
      rw [outerD_spec _ _ _ (by omega) (by omega), Nat.gcd_comm]; rfl
    · simp only [h, ite_false]
      rw [outerD_spec _ _ _ (by omega) (by omega)]; rfl

end PyLean.LongObj.Gcd

namespace PyLean.LongObj

open PyLean.Registry

def entriesGcd : List Entry := [
  { id := "longobj-gcd-digits", pyFile := "Objects/longobject.c", pyFns := ["_PyLong_GCD"]
    statement := "For every pair of ints, _PyLong_GCD, its digit loop included, returns gcd(|a|, |b|), and no int64_t (stwodigits) intermediate overflows: not in Lehmer's inner loop and not in the signed carries of the digit loop."
    source := "math.gcd docs; comment at longobject.c:5808-5809 (\"A, B, C, D never grow larger than PyLong_MASK\")", status := .proven
    prop := ``Gcd.GcdDigitsExact, thm := some ``Gcd.gcdDigitsExact_proven
    notes := "Gcd.pyLongGCDD mirrors :5746-5951: the two-digit shortcut :5756-5760, long_abs and the swap :5763-5775, the outer loop :5782-5907 with size_b == 0 :5788-5799, the top-bit extraction :5800-5806 as a shift, Lehmer's inner loop :5810-5821 (MathInt.lehmerInner, every intermediate checked), the Euclidean step :5823-5832, the sign swap :5838-5841, and the digit loop :5875-5897 as written (Gcd.carryLoop/carryTail: A*a, B*b, their difference and the carry sum each checked to fit int64_t, the masked store, the arithmetic right shift), long_normalize :5905-5906, then the simple: tail :5911-5943 (MathInt.gcdSimple). New proof facts: after k >= 1 steps D + B <= x - y and A <= y, so every cofactor is at most 2**30 (cofactor_bound); the carries stay within 2**32 and the loop stores the low size_a digits of A*a - B*b and D*b - C*a (carryLoop_spec), which is MathInt.lehmerNew. c and d may share storage with a and b (:5842-5871); each iteration reads index i before writing it. MemoryError from long_alloc is out of scope. Wrong functions rejected on 3.15.2 (simulated in Python, math.gcd gives 822845997 on a=333939885599776789835467321539009731361519241018762107819253509843816183, b=326163248029958873962680598082351039911155696393075663841139808): a digit loop without carry propagation (never terminates there), a logical instead of arithmetic carry shift (gives 1), no sign swap for odd k (gives 1); also a signed result (math.gcd(-12, 18) is 6) and gcd(0, 0) = 1 (it is 0). Difftest fn gcd (math.gcd) 3 seeds." }
]

end PyLean.LongObj
