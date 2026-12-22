import PyLean.MathInt.FltRemainder
import PyLean.MathInt.FltSumprod
import PyLean.Binary64.ComplexAnnexG
import PyLean.MathInt.FltMinMax

/-!
# Error-free transformations over binary64

The rounding facts `dl_fast_sum`, `dl_sum`, `dl_mul` (Modules/mathmodule.c:95-124) and the
`fsum` partials loop (:1309-1320) rely on, proved from the exact model `F64` (`ofRat` is round
to nearest, ties to even). Everything is stated on values: `rnd q` is the value `ofRat q`
rounds `q` to, and `Rep binary64 q` says `q` is a binary64 number (no exponent ceiling).

* `round_onGrid`: rounding keeps a value on a grid `2 ^ k` with `k >= -1074`.
* `add_err`: the rounding error of a sum of two floats is a float, no larger than either.
* `fts`: Dekker's Fast2Sum: with `|b| <= |a|`, `fl(a + b) - a` is a float.
* `twoSumQ`: Knuth's 6-operation TwoSum is exact when `|a| + |b|` is below the overflow limit.
* `mul_err`: the error of a product is a float when the exponents do not underflow.
-/

namespace PyLean.MathInt

open PyLean PyLean.Binary64 PyLean.Binary64.F64

/-! ## Grids -/

/-- `q` is an integer multiple of `2 ^ k`. -/
def OnGrid (k : Int) (q : Rat) : Prop := ∃ z : Int, q = (z : Rat) * pw k

theorem onGrid_add {k : Int} {p q : Rat} (hp : OnGrid k p) (hq : OnGrid k q) : OnGrid k (p + q) := by
  obtain ⟨a, rfl⟩ := hp
  obtain ⟨b, rfl⟩ := hq
  exact ⟨a + b, by push_cast; grind⟩

theorem onGrid_neg {k : Int} {p : Rat} (hp : OnGrid k p) : OnGrid k (-p) := by
  obtain ⟨a, rfl⟩ := hp
  exact ⟨-a, by push_cast; grind⟩

theorem onGrid_sub {k : Int} {p q : Rat} (hp : OnGrid k p) (hq : OnGrid k q) : OnGrid k (p - q) := by
  rw [Rat.sub_eq_add_neg]; exact onGrid_add hp (onGrid_neg hq)

theorem onGrid_zero (k : Int) : OnGrid k 0 := ⟨0, by simp⟩

theorem onGrid_mono {k k' : Int} {q : Rat} (h : k' ≤ k) (hq : OnGrid k q) : OnGrid k' q := by
  obtain ⟨a, rfl⟩ := hq
  refine ⟨a * ((2 ^ (k - k').toNat : Nat) : Int), ?_⟩
  have e : pw k = ((2 ^ (k - k').toNat : Nat) : Rat) * pw k' := by
    rw [← pw_natCast, ← pw_add]; congr 1; omega
  rw [e]; push_cast; grind

theorem natAbs_rat (z : Int) : Rat.abs (z : Rat) = ((z.natAbs : Nat) : Rat) := by
  rcases Int.natAbs_eq z with h | h
  · rw [h]; simp only [Int.natAbs_natCast]
    rw [show ((z.natAbs : Int) : Rat) = ((z.natAbs : Nat) : Rat) from rfl]
    exact abs_of_nonneg Rat.natCast_nonneg
  · rw [h]; simp only [Int.natAbs_neg, Int.natAbs_natCast]
    push_cast
    rw [abs_neg]; exact abs_of_nonneg Rat.natCast_nonneg

theorem pw_53 (k : Int) : pw (53 + k) = (9007199254740992 : Rat) * pw k := by
  rw [pw_add, show (53 : Int) = ((53 : Nat) : Int) from rfl, pw_natCast]; simp

/-- A value on a grid `2 ^ k` (`k >= -1074`) below `2 ^ (53 + k)` in magnitude is a float. -/
theorem rep_of_onGrid {k : Int} {q : Rat} (hk : -1074 ≤ k) (hg : OnGrid k q)
    (hb : Rat.abs q < pw (53 + k)) : Rep binary64 q := by
  obtain ⟨z, rfl⟩ := hg
  rw [abs_mul_pos _ (pw_pos k), natAbs_rat, pw_53] at hb
  have hz : z.natAbs < 2 ^ 53 := by
    have h1 : ((z.natAbs : Nat) : Rat) < 9007199254740992 :=
      Rat.lt_of_mul_lt_mul_right hb (Rat.le_of_lt (pw_pos k))
    have h2 : ((z.natAbs : Nat) : Rat) < ((2 ^ 53 : Nat) : Rat) := by
      rw [show ((2 ^ 53 : Nat) : Rat) = 9007199254740992 by simp]; exact h1
    exact Rat.natCast_lt_natCast.1 h2
  refine ⟨z.natAbs, k, hz, by simp [Fmt.etiny, binary64]; omega, ?_⟩
  rcases Int.natAbs_eq z with h | h
  · left; conv => lhs; rw [h]
    rfl
  · right; conv => lhs; rw [h]
    push_cast; grind

/-- A float of the format, its grid and its magnitude. -/
theorem rep_dest {q : Rat} (h : Rep binary64 q) :
    ∃ (M : Nat) (E : Int), M < 2 ^ 53 ∧ -1074 ≤ E ∧ OnGrid E q ∧ Rat.abs q = (M : Rat) * pw E := by
  obtain ⟨M, E, hM, hE, hq⟩ := h
  have hE' : -1074 ≤ E := by simpa [Fmt.etiny, binary64] using hE
  have h0 : 0 ≤ (M : Rat) * pw E := Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (pw_pos _))
  refine ⟨M, E, hM, hE', ?_, ?_⟩
  · rcases hq with rfl | rfl
    · exact ⟨M, rfl⟩
    · exact ⟨-(M : Int), by push_cast; grind⟩
  · rcases hq with rfl | rfl
    · exact abs_of_nonneg h0
    · rw [abs_neg]; exact abs_of_nonneg h0

theorem mant_lt_pw {M : Nat} {E : Int} (hM : M < 2 ^ 53) : (M : Rat) * pw E < pw (53 + E) := by
  rw [pw_53]
  have h1 : (M : Rat) < 9007199254740992 := by
    have : (M : Rat) < ((2 ^ 53 : Nat) : Rat) := Rat.natCast_lt_natCast.2 hM
    rwa [show ((2 ^ 53 : Nat) : Rat) = 9007199254740992 by simp] at this
  exact Rat.mul_lt_mul_of_pos_right h1 (pw_pos E)

theorem rep_onGrid {q : Rat} (h : Rep binary64 q) : OnGrid (-1074) q := by
  obtain ⟨M, E, _, hE, hg, _⟩ := rep_dest h
  exact onGrid_mono hE hg

theorem float_rep_val {x : F64} (hf : x.isFinite = true) : Rep binary64 x.toRat := toRat_rep hf

theorem abs_sub_ge (a b : Rat) : Rat.abs a - Rat.abs b ≤ Rat.abs (a - b) := by
  rw [abs_eq_ite a, abs_eq_ite b, abs_eq_ite (a - b)]
  split <;> split <;> split <;> grind

theorem abs_add_le (a b : Rat) : Rat.abs (a + b) ≤ Rat.abs a + Rat.abs b := by
  rw [abs_eq_ite a, abs_eq_ite b, abs_eq_ite (a + b)]
  split <;> split <;> split <;> grind

theorem rnd_finite_iff (q : Rat) : (ofRat q).isFinite = true ↔ Rat.abs q < overflowLimit :=
  ofRat_isFinite q

/-- A float below the overflow limit rounds to itself. -/
theorem rnd_exact {q : Rat} (h : Rep binary64 q) (hl : Rat.abs q < overflowLimit) : rnd q = q :=
  ofRat_exact h hl

theorem rnd_nearest {q y : Rat} (hf : (ofRat q).isFinite = true) (hy : Rep binary64 y) :
    Rat.abs (q - rnd q) ≤ Rat.abs (q - y) := ofRat_nearest_rep q hf hy

theorem rnd_rep {q : Rat} (hf : (ofRat q).isFinite = true) : Rep binary64 (rnd q) := toRat_rep hf

theorem rnd_lt_lim {q : Rat} (hf : (ofRat q).isFinite = true) : Rat.abs (rnd q) < overflowLimit :=
  abs_toRat_lt hf

/-! ## Rounding keeps a grid -/

/-- Rounding a multiple of `2 ^ k` (`k >= -1074`) gives a multiple of `2 ^ k`: either the result's
own grid is at least as coarse, or the value already has at most 53 bits there and is exact. -/
theorem round_onGrid {k : Int} {q : Rat} (hk : -1074 ≤ k) (hg : OnGrid k q)
    (hf : (ofRat q).isFinite = true) : OnGrid k (rnd q) := by
  by_cases hle : k ≤ (ofRat q).lsbExp
  · apply onGrid_mono hle
    refine ⟨if (ofRat q).sign then -((ofRat q).mant : Int) else ((ofRat q).mant : Int), ?_⟩
    unfold rnd; rw [toRat_of_finite hf]
    split <;> push_cast <;> grind
  · have hrep : Rep binary64 q := by
      apply rep_of_onGrid hk hg
      apply Classical.byContradiction
      intro hge
      have hge' : pw (53 + k) ≤ Rat.abs q := Rat.not_lt.1 hge
      -- the float `±2 ^ (53 + k)` on the side of `q`
      have hF : Rep binary64 (if q < 0 then -pw (53 + k) else pw (53 + k)) := by
        have e : pw (53 + k) = ((2 ^ 52 : Nat) : Rat) * pw (k + 1) := by
          rw [← pw_natCast, ← pw_add]; congr 1; omega
        have hr : Rep binary64 (pw (53 + k)) := by
          rw [e]; exact rep_of_grid (by decide) (by omega)
        split
        · exact rep_neg hr
        · exact hr
      have hn := rnd_nearest hf hF
      -- the rounded value is below `2 ^ (52 + k)`
      have hr : Rat.abs (rnd q) < pw (52 + k) := by
        unfold rnd
        rw [toRat_abs_val hf]
        have h1 := mant_lt_pw (E := (ofRat q).lsbExp) (mant_lt (ofRat q))
        have h2 : pw (53 + (ofRat q).lsbExp) ≤ pw (52 + k) := pw_le (by omega)
        grind
      have hpk : pw (52 + k) < pw (53 + k) := pw_lt (by omega)
      have hlow := abs_sub_ge q (rnd q)
      have hd : Rat.abs (q - (if q < 0 then -pw (53 + k) else pw (53 + k))) = Rat.abs q - pw (53 + k) := by
        rw [abs_eq_ite q] at hge' ⊢
        split
        · rename_i hq
          simp only [hq, ↓reduceIte] at hge'
          rw [abs_eq_ite]; split <;> grind
        · rename_i hq
          simp only [hq, ↓reduceIte] at hge'
          rw [abs_eq_ite]; split <;> grind
      rw [hd] at hn
      grind
    have hl : Rat.abs q < overflowLimit := (ofRat_isFinite q).1 hf
    rw [rnd_exact hrep hl]; exact hg

/-! ## The error of a sum -/

/-- `d` is on every grid both `P` and `Q` are on, and no larger than either: a float. -/
theorem small_rep {P Q d : Rat} (hP : Rep binary64 P) (hQ : Rep binary64 Q)
    (hg : ∀ k, -1074 ≤ k → OnGrid k P → OnGrid k Q → OnGrid k d)
    (h1 : Rat.abs d ≤ Rat.abs P) (h2 : Rat.abs d ≤ Rat.abs Q) : Rep binary64 d := by
  obtain ⟨Mp, Ep, hMp, hEp, gp, ap⟩ := rep_dest hP
  obtain ⟨Mq, Eq, hMq, hEq, gq, aq⟩ := rep_dest hQ
  rcases Int.le_total Ep Eq with h | h
  · have gd := hg Ep hEp gp (onGrid_mono h gq)
    apply rep_of_onGrid hEp gd
    have := mant_lt_pw (E := Ep) hMp
    rw [← ap] at this
    grind
  · have gd := hg Eq hEq (onGrid_mono h gp) gq
    apply rep_of_onGrid hEq gd
    have := mant_lt_pw (E := Eq) hMq
    rw [← aq] at this
    grind

/-- The rounding error of `P + Q` is a float, no larger than `|P|` or `|Q|`. -/
theorem add_err {P Q : Rat} (hP : Rep binary64 P) (hQ : Rep binary64 Q)
    (hf : (ofRat (P + Q)).isFinite = true) :
    Rep binary64 (P + Q - rnd (P + Q)) ∧ Rat.abs (P + Q - rnd (P + Q)) ≤ Rat.abs P ∧
      Rat.abs (P + Q - rnd (P + Q)) ≤ Rat.abs Q := by
  have b1 : Rat.abs (P + Q - rnd (P + Q)) ≤ Rat.abs Q := by
    have := rnd_nearest hf hP
    rwa [show P + Q - P = Q by grind] at this
  have b2 : Rat.abs (P + Q - rnd (P + Q)) ≤ Rat.abs P := by
    have := rnd_nearest hf hQ
    rwa [show P + Q - Q = P by grind] at this
  refine ⟨small_rep hP hQ (fun k hk gp gq => ?_) b2 b1, b2, b1⟩
  have gs := onGrid_add gp gq
  exact onGrid_sub gs (round_onGrid hk gs hf)

/-- Sterbenz's lemma on values. -/
theorem sterbenzQ {P Q : Rat} (hP : Rep binary64 P) (hQ : Rep binary64 Q) (h0 : 0 ≤ Q)
    (h1 : Q ≤ P) (h2 : P ≤ 2 * Q) : Rep binary64 (P - Q) := by
  apply small_rep hP hQ (fun k _ gp gq => onGrid_sub gp gq)
  · rw [abs_of_nonneg (by grind), abs_of_nonneg (by grind)]; grind
  · rw [abs_of_nonneg (by grind), abs_of_nonneg (by grind)]; grind

theorem rep_two_mul {A : Rat} (h : Rep binary64 A) : Rep binary64 (2 * A) := by
  obtain ⟨M, E, hM, hE, hA⟩ := h
  refine ⟨M, E + 1, hM, by simp [Fmt.etiny, binary64] at hE ⊢; omega, ?_⟩
  rw [pw_succ]
  rcases hA with rfl | rfl
  · left; grind
  · right; grind

/-! ## Fast2Sum -/

theorem fts_pos {A B : Rat} (hA : Rep binary64 A) (hB : Rep binary64 B) (hA0 : 0 < A)
    (hBA : Rat.abs B ≤ A) (hf : (ofRat (A + B)).isFinite = true) :
    Rep binary64 (rnd (A + B) - A) ∧ Rat.abs (rnd (A + B) - A) ≤ A := by
  have hS := rnd_rep hf
  have hn : ∀ y, Rep binary64 y → Rat.abs (A + B - rnd (A + B)) ≤ Rat.abs (A + B - y) :=
    fun y hy => rnd_nearest hf hy
  generalize rnd (A + B) = S at hS hn ⊢
  by_cases hB0 : 0 ≤ B
  · rw [abs_of_nonneg hB0] at hBA
    -- `A <= S <= 2A`
    have hS1 : A ≤ S := by
      apply Classical.byContradiction; intro h
      have := hn A hA
      rw [abs_of_nonneg (show 0 ≤ A + B - S by grind), abs_of_nonneg (show 0 ≤ A + B - A by grind)] at this
      grind
    have hS2 : S ≤ 2 * A := by
      apply Classical.byContradiction; intro h
      have := hn (2 * A) (rep_two_mul hA)
      rw [abs_of_nonpos (show A + B - S ≤ 0 by grind), abs_of_nonpos (show A + B - 2 * A ≤ 0 by grind)] at this
      grind
    exact ⟨sterbenzQ hS hA (Rat.le_of_lt hA0) hS1 hS2,
      by rw [abs_of_nonneg (by grind)]; grind⟩
  · have hBn : B < 0 := Rat.not_le.1 hB0
    rw [abs_of_nonpos (Rat.le_of_lt hBn)] at hBA
    by_cases hhalf : A ≤ 2 * -B
    · -- `A + B` is exact
      have hq : Rep binary64 (A + B) := by
        have := sterbenzQ hA (rep_neg hB) (by grind) hBA hhalf
        rwa [show A - -B = A + B by grind] at this
      have hl : Rat.abs (A + B) < overflowLimit := (ofRat_isFinite _).1 hf
      have hSe : S = A + B := by
        have := hn (A + B) hq
        rw [Rat.sub_self, abs_of_nonneg (a := 0) (by decide)] at this
        have := abs_le_zero this
        grind
      subst hSe
      refine ⟨by rw [show A + B - A = B by grind]; exact hB, ?_⟩
      rw [show A + B - A = B by grind, abs_of_nonpos (Rat.le_of_lt hBn)]; exact hBA
    · have hlt : 2 * -B < A := Rat.not_le.1 hhalf
      -- `S <= A`
      have hS2 : S ≤ A := by
        apply Classical.byContradiction; intro h
        have := hn A hA
        rw [abs_of_nonpos (show A + B - S ≤ 0 by grind), abs_of_nonpos (show A + B - A ≤ 0 by grind)] at this
        grind
      by_cases hrh : Rep binary64 (A / 2)
      · have hS1 : A / 2 ≤ S := by
          apply Classical.byContradiction; intro h
          have := hn (A / 2) hrh
          rw [abs_of_nonneg (show 0 ≤ A + B - S by grind), abs_of_nonneg (show 0 ≤ A + B - A / 2 by grind)] at this
          grind
        have := sterbenzQ hA hS (by grind) hS2 (by grind)
        refine ⟨by rw [show S - A = -(A - S) by grind]; exact rep_neg this, ?_⟩
        rw [abs_of_nonpos (by grind)]; grind
      · -- `A` is on the bottom grid, and so is the exact `A + B`
        obtain ⟨M, E, hM, hE, gA, aA⟩ := rep_dest hA
        have hE' : E = -1074 := by
          apply Classical.byContradiction; intro hne
          apply hrh
          rw [abs_of_nonneg (Rat.le_of_lt hA0)] at aA
          have : A / 2 = (M : Rat) * pw (E - 1) := by
            rw [aA]
            have := pw_succ (E - 1)
            rw [show E - 1 + 1 = E by omega] at this
            rw [this]; grind
          rw [this]; exact rep_of_grid hM (by omega)
        subst hE'
        have gq : OnGrid (-1074) (A + B) := onGrid_add gA (rep_onGrid hB)
        have hAlt : A < pw (53 + -1074) := by
          rw [abs_of_nonneg (Rat.le_of_lt hA0)] at aA
          rw [aA]; exact mant_lt_pw hM
        have hq : Rep binary64 (A + B) :=
          rep_of_onGrid (by decide) gq (by rw [abs_of_nonneg (by grind)]; grind)
        have hSe : S = A + B := by
          have := hn (A + B) hq
          rw [Rat.sub_self, abs_of_nonneg (a := 0) (by decide)] at this
          have := abs_le_zero this
          grind
        subst hSe
        refine ⟨by rw [show A + B - A = B by grind]; exact hB, ?_⟩
        rw [show A + B - A = B by grind, abs_of_nonpos (Rat.le_of_lt hBn)]; grind

/-- Fast2Sum (Dekker): with `|B| <= |A|`, `fl(A + B) - A` is a float no larger than `|A|`. -/
theorem fts {A B : Rat} (hA : Rep binary64 A) (hB : Rep binary64 B) (hBA : Rat.abs B ≤ Rat.abs A)
    (hf : (ofRat (A + B)).isFinite = true) :
    Rep binary64 (rnd (A + B) - A) ∧ Rat.abs (rnd (A + B) - A) ≤ Rat.abs A := by
  have tri : A < 0 ∨ A = 0 ∨ 0 < A := by grind
  rcases tri with h | h | h
  · have hf' : (ofRat (-A + -B)).isFinite = true := by
      rw [ofRat_isFinite] at hf ⊢
      rw [show -A + -B = -(A + B) by grind, abs_neg]; exact hf
    have := fts_pos (rep_neg hA) (rep_neg hB) (by grind) (by rw [abs_neg]; rw [abs_of_nonpos (Rat.le_of_lt h)] at hBA; exact hBA) hf'
    rw [show -A + -B = -(A + B) by grind, rnd_neg] at this
    rw [abs_of_nonpos (Rat.le_of_lt h)]
    refine ⟨?_, ?_⟩
    · have := rep_neg this.1; rwa [show -(-rnd (A + B) - -A) = rnd (A + B) - A by grind] at this
    · have h2 := this.2
      rw [show -rnd (A + B) - -A = -(rnd (A + B) - A) by grind, abs_neg] at h2
      exact h2
  · subst h
    have hB0 : B = 0 := by
      rw [abs_of_nonneg (a := 0) (by decide)] at hBA
      exact abs_le_zero hBA
    subst hB0
    simp only [Rat.add_zero, rnd_zero, Rat.sub_self]
    exact ⟨rep_zero, by rw [abs_of_nonneg (a := 0) (by decide)]; exact Rat.le_refl⟩
  · have := fts_pos hA hB h (by rw [abs_of_nonneg (Rat.le_of_lt h)] at hBA; exact hBA) hf
    rw [abs_of_nonneg (Rat.le_of_lt h)]; exact this

/-! ## TwoSum -/

/-- In TwoSum with `|A| < |B|`, a rounded sum smaller than `|A|` means the sum was exact. -/
theorem exact_of_small {A B : Rat} (hA : Rep binary64 A) (hB : Rep binary64 B)
    (hab : Rat.abs A < Rat.abs B) (hf : (ofRat (A + B)).isFinite = true)
    (hSA : Rat.abs (rnd (A + B)) < Rat.abs A) : Rep binary64 (A + B) := by
  have n1 := rnd_nearest hf hB
  have n2 := rnd_nearest hf (rep_neg hA)
  generalize rnd (A + B) = S at n1 n2 hSA
  rw [show A + B - B = A by grind] at n1
  rw [show A + B - -A = 2 * A + B by grind] at n2
  have hmix : (0 < A ∧ B < 0 ∧ -B ≤ 2 * A) ∨ (A < 0 ∧ 0 < B ∧ B ≤ 2 * -A) := by
    rw [abs_eq_ite A] at hab hSA n1
    rw [abs_eq_ite B] at hab
    rw [abs_eq_ite S] at hSA
    rw [abs_eq_ite (A + B - S)] at n1 n2
    rw [abs_eq_ite (2 * A + B)] at n2
    split at hab <;> split at hab <;> split at hSA <;> split at n1 <;> split at n2 <;> grind
  rcases hmix with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · have := sterbenzQ (rep_neg hB) hA (Rat.le_of_lt h1) (by
      rw [abs_of_nonneg (Rat.le_of_lt h1), abs_of_nonpos (Rat.le_of_lt h2)] at hab; grind) h3
    have := rep_neg this
    rwa [show -(-B - A) = A + B by grind] at this
  · have := sterbenzQ hB (rep_neg hA) (by grind) (by
      rw [abs_of_nonpos (Rat.le_of_lt h1), abs_of_nonneg (Rat.le_of_lt h2)] at hab; grind) h3
    rwa [show B - -A = A + B by grind] at this

theorem fin_of {q : Rat} (h : Rat.abs q < overflowLimit) : (ofRat q).isFinite = true :=
  (ofRat_isFinite q).2 h

/-- Knuth's TwoSum on values (mathmodule.c:105-113): with `S = fl(A + B)` finite and
`Z = fl(S - A)` finite, every later step stays finite and `fl(fl(A - W) + fl(B - Z)) = A + B - S`
exactly, where `W = fl(S - Z)`. -/
theorem twoSumG {A B : Rat} (hA : Rep binary64 A) (hB : Rep binary64 B)
    (lA : Rat.abs A < overflowLimit) (lB : Rat.abs B < overflowLimit)
    (fS : (ofRat (A + B)).isFinite = true) (fZ : (ofRat (rnd (A + B) - A)).isFinite = true) :
    (ofRat (rnd (A + B) - rnd (rnd (A + B) - A))).isFinite = true ∧
    (ofRat (A - rnd (rnd (A + B) - rnd (rnd (A + B) - A)))).isFinite = true ∧
    (ofRat (B - rnd (rnd (A + B) - A))).isFinite = true ∧
    (ofRat (rnd (A - rnd (rnd (A + B) - rnd (rnd (A + B) - A))) +
      rnd (B - rnd (rnd (A + B) - A)))).isFinite = true ∧
    rnd (rnd (A - rnd (rnd (A + B) - rnd (rnd (A + B) - A))) + rnd (B - rnd (rnd (A + B) - A)))
      = A + B - rnd (A + B) := by
  have a0 := abs_nonneg A
  have b0 := abs_nonneg B
  have hq : Rat.abs (A + B) < overflowLimit := (ofRat_isFinite _).1 fS
  obtain ⟨eR, eA, eB⟩ := add_err hA hB fS
  have hSrep := rnd_rep fS
  have hSl := rnd_lt_lim fS
  generalize hS : rnd (A + B) = S at eR eA eB hSrep hSl fZ ⊢
  by_cases hab : Rat.abs B ≤ Rat.abs A
  · obtain ⟨r1, b1⟩ := fts hA hB hab fS
    rw [hS] at r1 b1
    have hZ : rnd (S - A) = S - A := rnd_exact r1 (by grind)
    rw [hZ, show S - (S - A) = A by grind, rnd_exact hA lA, Rat.sub_self, rnd_zero,
      show B - (S - A) = A + B - S by grind, rnd_exact eR (by grind), Rat.zero_add,
      rnd_exact eR (by grind)]
    exact ⟨fin_of lA, fin_of (by rw [abs_of_nonneg (a := 0) (by decide)]; exact overflowLimit_pos),
      fin_of (by grind), fin_of (by grind), rfl⟩
  · have hba : Rat.abs A < Rat.abs B := Rat.not_le.1 hab
    have e1 : S - A = B + -(A + B - S) := by grind
    have fZ' : (ofRat (B + -(A + B - S))).isFinite = true := by rw [← e1]; exact fZ
    obtain ⟨r2, b2⟩ := fts hB (rep_neg eR) (by rw [abs_neg]; grind) fZ'
    rw [← e1] at r2 b2
    have hZrep := rnd_rep fZ
    generalize hZ : rnd (S - A) = Z at r2 b2 hZrep ⊢
    -- `S - Z` is exact
    have hi : Rep binary64 (S - Z) ∧ Rat.abs (S - Z) < overflowLimit := by
      by_cases hAS : Rat.abs A ≤ Rat.abs S
      · have fZ'' : (ofRat (S + -A)).isFinite = true := by rw [← Rat.sub_eq_add_neg]; exact fZ
        obtain ⟨r3, b3⟩ := fts hSrep (rep_neg hA) (by rw [abs_neg]; exact hAS) fZ''
        rw [← Rat.sub_eq_add_neg, hZ] at r3 b3
        refine ⟨by have := rep_neg r3; rwa [show -(Z - S) = S - Z by grind] at this, ?_⟩
        rw [show S - Z = -(Z - S) by grind, abs_neg]; grind
      · have hex := exact_of_small hA hB hba fS (by rw [hS]; exact Rat.not_le.1 hAS)
        have hSe : S = A + B := by rw [← hS]; exact rnd_exact hex hq
        rw [hSe, show A + B - A = B by grind, rnd_exact hB lB] at hZ
        rw [← hZ, hSe, show A + B - B = A by grind]
        exact ⟨hA, lA⟩
    obtain ⟨hWr, hWl⟩ := hi
    rw [rnd_exact hWr hWl]
    -- `A - (S - Z)` is the error of `S - A`
    have fZ'' : (ofRat (S + -A)).isFinite = true := by rw [← Rat.sub_eq_add_neg]; exact fZ
    obtain ⟨e4, _, b4⟩ := add_err hSrep (rep_neg hA) fZ''
    rw [← Rat.sub_eq_add_neg, hZ] at e4 b4
    rw [abs_neg] at b4
    have v1r : Rep binary64 (A - (S - Z)) := by
      have := rep_neg e4; rwa [show -(S - A - Z) = A - (S - Z) by grind] at this
    have v1l : Rat.abs (A - (S - Z)) < overflowLimit := by
      rw [show A - (S - Z) = -(S - A - Z) by grind, abs_neg]; grind
    have v2r : Rep binary64 (B - Z) := by
      have := rep_neg r2; rwa [show -(Z - B) = B - Z by grind] at this
    have v2l : Rat.abs (B - Z) < overflowLimit := by
      rw [show B - Z = -(Z - B) by grind, abs_neg]; grind
    rw [rnd_exact v1r v1l, rnd_exact v2r v2l, show A - (S - Z) + (B - Z) = A + B - S by grind,
      rnd_exact eR (by grind)]
    exact ⟨fin_of hWl, fin_of v1l, fin_of v2l, fin_of (by grind), rfl⟩

/-- With `|B| <= |A|`, `Z = fl(S - A)` is exact, hence finite. -/
theorem twoSum_z_fin {A B : Rat} (hA : Rep binary64 A) (hB : Rep binary64 B)
    (lA : Rat.abs A < overflowLimit) (hab : Rat.abs B ≤ Rat.abs A)
    (fS : (ofRat (A + B)).isFinite = true) : (ofRat (rnd (A + B) - A)).isFinite = true := by
  obtain ⟨_, b1⟩ := fts hA hB hab fS
  exact fin_of (by grind)

/-- `Z = fl(S - A)` is finite when `|A| + |B|` is below the overflow limit. -/
theorem twoSum_z_fin_lim {A B : Rat} (hA : Rep binary64 A) (hB : Rep binary64 B)
    (hl : Rat.abs A + Rat.abs B < overflowLimit) :
    (ofRat (A + B)).isFinite = true ∧ (ofRat (rnd (A + B) - A)).isFinite = true := by
  have a0 := abs_nonneg A
  have b0 := abs_nonneg B
  have hq : Rat.abs (A + B) < overflowLimit := by have := abs_add_le A B; grind
  have fS := fin_of hq
  obtain ⟨eR, eA, eB⟩ := add_err hA hB fS
  refine ⟨fS, fin_of ?_⟩
  have e1 : rnd (A + B) - A = B + -(A + B - rnd (A + B)) := by grind
  rw [e1]; have := abs_add_le B (-(A + B - rnd (A + B))); rw [abs_neg] at this; grind

theorem twoSumQ {A B : Rat} (hA : Rep binary64 A) (hB : Rep binary64 B)
    (hl : Rat.abs A + Rat.abs B < overflowLimit) :
    (ofRat (A + B)).isFinite = true ∧
    (ofRat (rnd (A + B) - A)).isFinite = true ∧
    (ofRat (rnd (A + B) - rnd (rnd (A + B) - A))).isFinite = true ∧
    (ofRat (A - rnd (rnd (A + B) - rnd (rnd (A + B) - A)))).isFinite = true ∧
    (ofRat (B - rnd (rnd (A + B) - A))).isFinite = true ∧
    (ofRat (rnd (A - rnd (rnd (A + B) - rnd (rnd (A + B) - A))) +
      rnd (B - rnd (rnd (A + B) - A)))).isFinite = true ∧
    rnd (rnd (A - rnd (rnd (A + B) - rnd (rnd (A + B) - A))) + rnd (B - rnd (rnd (A + B) - A)))
      = A + B - rnd (A + B) := by
  have a0 := abs_nonneg A
  have b0 := abs_nonneg B
  obtain ⟨fS, fZ⟩ := twoSum_z_fin_lim hA hB hl
  exact ⟨fS, fZ, twoSumG hA hB (by grind) (by grind) fS fZ⟩

/-! ## Products -/

/-- A value below `2 ^ (53 + E)` is within `2 ^ E` of a float (its truncation to the grid
`2 ^ E`). -/
theorem trunc_cand {q : Rat} {E : Int} (hE : -1074 ≤ E) (hq : Rat.abs q < pw (53 + E)) :
    ∃ y, Rep binary64 y ∧ Rat.abs (q - y) < pw E := by
  have hp := pw_pos E
  have hpi : pw E * (pw E)⁻¹ = 1 := pw_mul_inv E
  have hpi0 : 0 < (pw E)⁻¹ := Rat.inv_pos.2 hp
  generalize ht : Rat.abs q * (pw E)⁻¹ = t
  have ht0 : 0 ≤ t := by rw [← ht]; exact Rat.mul_nonneg (abs_nonneg _) (Rat.le_of_lt hpi0)
  have hqt : Rat.abs q = t * pw E := by rw [← ht, Rat.mul_assoc, Rat.mul_comm _ (pw E), hpi, Rat.mul_one]
  have hf1 := Rat.floor_le t
  have hf2 := Rat.lt_floor_add_one t
  generalize t.floor = N at hf1 hf2
  have hN0 : (0 : Rat) ≤ (N : Rat) * pw E ∨ N < 0 := by
    by_cases h : 0 ≤ N
    · left; exact Rat.mul_nonneg (by exact_mod_cast h) (Rat.le_of_lt hp)
    · right; omega
  have hN : 0 ≤ N := by
    rcases hN0 with h | h
    · by_cases h' : 0 ≤ N
      · exact h'
      · exfalso
        have : (N : Rat) < 0 := by exact_mod_cast (show N < 0 by omega)
        have := Rat.mul_lt_mul_of_pos_right this hp
        rw [Rat.zero_mul] at this; grind
    · exfalso
      have h1 : ((N : Int) : Rat) ≤ ((-1 : Int) : Rat) := Rat.intCast_le_intCast.2 (by omega)
      have : ((-1 : Int) : Rat) = -1 := by simp
      grind
  have hNr : (0 : Rat) ≤ (N : Rat) := by exact_mod_cast hN
  have hNE : 0 ≤ (N : Rat) * pw E := Rat.mul_nonneg hNr (Rat.le_of_lt hp)
  have hle : (N : Rat) * pw E ≤ Rat.abs q := by
    rw [hqt]; exact Rat.mul_le_mul_of_nonneg_right hf1 (Rat.le_of_lt hp)
  have hlt : Rat.abs q < (N : Rat) * pw E + pw E := by
    rw [hqt]
    have := Rat.mul_lt_mul_of_pos_right hf2 hp
    grind
  refine ⟨if q < 0 then -((N : Rat) * pw E) else (N : Rat) * pw E, ?_, ?_⟩
  · have hr : Rep binary64 ((N : Rat) * pw E) :=
      rep_of_onGrid hE ⟨N, rfl⟩ (by rw [abs_of_nonneg hNE]; grind)
    split
    · exact rep_neg hr
    · exact hr
  · rw [abs_eq_ite q] at hle hlt
    split
    · rename_i hq0
      simp only [hq0, ↓reduceIte] at hle hlt
      rw [abs_eq_ite]; split <;> grind
    · rename_i hq0
      simp only [hq0, ↓reduceIte] at hle hlt
      rw [abs_eq_ite]; split <;> grind

/-- The exact product of two finite floats is on the grid of the sum of their exponents and has
at most 106 bits there. -/
theorem mul_grid {x y : F64} (fx : x.isFinite = true) (fy : y.isFinite = true) :
    OnGrid (x.lsbExp + y.lsbExp) (x.toRat * y.toRat) ∧
      Rat.abs (x.toRat * y.toRat) < pw (53 + (53 + (x.lsbExp + y.lsbExp))) := by
  have hm : (x.mant : Rat) * pw x.lsbExp * ((y.mant : Rat) * pw y.lsbExp) =
      ((x.mant * y.mant : Nat) : Rat) * pw (x.lsbExp + y.lsbExp) := by
    rw [pw_add]; push_cast; grind
  have h0 : 0 ≤ ((x.mant * y.mant : Nat) : Rat) * pw (x.lsbExp + y.lsbExp) :=
    Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (pw_pos _))
  have hb : ((x.mant * y.mant : Nat) : Rat) * pw (x.lsbExp + y.lsbExp) <
      pw (53 + (53 + (x.lsbExp + y.lsbExp))) := by
    have hlt : x.mant * y.mant < 2 ^ 106 := by
      have := mant_lt x; have := mant_lt y
      calc x.mant * y.mant < 2 ^ 53 * 2 ^ 53 := Nat.mul_lt_mul'' (by omega) (by omega)
        _ = 2 ^ 106 := by rw [← Nat.pow_add]
    have e : pw (53 + (53 + (x.lsbExp + y.lsbExp))) = ((2 ^ 106 : Nat) : Rat) * pw (x.lsbExp + y.lsbExp) := by
      rw [← pw_natCast, ← pw_add]; congr 1; omega
    rw [e]
    exact Rat.mul_lt_mul_of_pos_right (Rat.natCast_lt_natCast.2 hlt) (pw_pos _)
  rw [toRat_of_finite fx, toRat_of_finite fy]
  split <;> split
  · rw [show -((x.mant : Rat) * pw x.lsbExp) * -((y.mant : Rat) * pw y.lsbExp) =
      (x.mant : Rat) * pw x.lsbExp * ((y.mant : Rat) * pw y.lsbExp) by grind, hm]
    exact ⟨⟨(x.mant * y.mant : Nat), rfl⟩, by rw [abs_of_nonneg h0]; exact hb⟩
  · rw [show -((x.mant : Rat) * pw x.lsbExp) * ((y.mant : Rat) * pw y.lsbExp) =
      -((x.mant : Rat) * pw x.lsbExp * ((y.mant : Rat) * pw y.lsbExp)) by grind, hm]
    exact ⟨onGrid_neg ⟨(x.mant * y.mant : Nat), rfl⟩, by rw [abs_neg, abs_of_nonneg h0]; exact hb⟩
  · rw [show (x.mant : Rat) * pw x.lsbExp * -((y.mant : Rat) * pw y.lsbExp) =
      -((x.mant : Rat) * pw x.lsbExp * ((y.mant : Rat) * pw y.lsbExp)) by grind, hm]
    exact ⟨onGrid_neg ⟨(x.mant * y.mant : Nat), rfl⟩, by rw [abs_neg, abs_of_nonneg h0]; exact hb⟩
  · rw [hm]
    exact ⟨⟨(x.mant * y.mant : Nat), rfl⟩, by rw [abs_of_nonneg h0]; exact hb⟩

/-- The rounding error of a product of two finite floats is a float when the sum of their
exponents does not fall below the subnormal grid. -/
theorem mul_err {x y : F64} (fx : x.isFinite = true) (fy : y.isFinite = true)
    (hk : -1074 ≤ x.lsbExp + y.lsbExp) (hf : (ofRat (x.toRat * y.toRat)).isFinite = true) :
    Rep binary64 (x.toRat * y.toRat - rnd (x.toRat * y.toRat)) := by
  obtain ⟨g, b⟩ := mul_grid fx fy
  obtain ⟨c, hc, hcb⟩ := trunc_cand (E := 53 + (x.lsbExp + y.lsbExp)) (by omega) b
  have hn := rnd_nearest hf hc
  apply rep_of_onGrid hk (onGrid_sub g (round_onGrid hk g hf))
  grind

/-! ## Float operations as rounded values -/

theorem add_facts {a b : F64} (fa : a.isFinite = true) (fb : b.isFinite = true) :
    (F64.add a b).toRat = rnd (a.toRat + b.toRat) ∧
    (F64.add a b).isFinite = (ofRat (a.toRat + b.toRat)).isFinite := by
  rw [add_of_finite fa fb]
  split
  · rename_i h; rw [h, rnd_zero, zero_toRat, ofRat_zero_finite, zero_isFinite]; exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

theorem fma_facts {a b c : F64} (fa : a.isFinite = true) (fb : b.isFinite = true)
    (fc : c.isFinite = true) :
    (F64.fma a b c).toRat = rnd (a.toRat * b.toRat + c.toRat) ∧
    (F64.fma a b c).isFinite = (ofRat (a.toRat * b.toRat + c.toRat)).isFinite := by
  simp only [F64.fma, isNaN_false_of_finite fa, isNaN_false_of_finite fb, isNaN_false_of_finite fc,
    isInf_false_of_finite fa, isInf_false_of_finite fb, isInf_false_of_finite fc, Bool.or_false,
    Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i h; rw [h, rnd_zero, zero_toRat, ofRat_zero_finite, zero_isFinite]; exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-- An operation whose rounded value is finite. -/
theorem op_exact {r : F64} {q : Rat} (hv : r.toRat = rnd q) (hfin : r.isFinite = (ofRat q).isFinite)
    (hr : Rep binary64 q) (hl : Rat.abs q < overflowLimit) : r.isFinite = true ∧ r.toRat = q :=
  ⟨by rw [hfin]; exact fin_of hl, by rw [hv]; exact rnd_exact hr hl⟩

/-! ## `dl_fast_sum`, `dl_sum`, `dl_mul` -/

/-- `dl_fast_sum` with the `F64` operations, whose NaNs are all the canonical quiet NaN; the
model `dl_fast_sum` (x86 NaN rules) differs from it only in which NaN (`NE` below). -/
def dl_fast_sumI (a b : F64) : DoubleLength :=
  let x := F64.add a b
  let y := F64.add (F64.sub a x) b
  ⟨x, y⟩

/-- `dl_sum` with the `F64` operations; see `dl_fast_sumI`. -/
def dl_sumI (a b : F64) : DoubleLength :=
  let x := F64.add a b
  let z := F64.sub x a
  let y := F64.add (F64.sub a (F64.sub x z)) (F64.sub b z)
  ⟨x, y⟩


/-- `dl_fast_sumI(a, b)` (mathmodule.c:95-103) under its `assert(fabs(a) >= fabs(b))`: `hi` is
`a + b` rounded; when `a` is finite, `b` is too, and either `hi` is finite and `lo` is the exact
rounding error (`hi + lo == a + b` in exact arithmetic), or `hi` overflowed and `lo` is `-hi`;
when `a` is infinite, `lo` is a NaN. -/
def DlFastSumExactI : Prop :=
  ∀ a b : F64, a.isNaN = false → b.isNaN = false → F64.le (F64.abs b) (F64.abs a) = true →
    (dl_fast_sumI a b).hi = F64.add a b ∧
    (a.isFinite = true →
      b.isFinite = true ∧
      ((dl_fast_sumI a b).hi.isFinite = true → (dl_fast_sumI a b).lo.isFinite = true ∧
        (dl_fast_sumI a b).hi.toRat + (dl_fast_sumI a b).lo.toRat = a.toRat + b.toRat) ∧
      ((dl_fast_sumI a b).hi.isFinite = false → (dl_fast_sumI a b).lo = F64.neg (dl_fast_sumI a b).hi)) ∧
    (a.isInf = true → (dl_fast_sumI a b).lo.isNaN = true)

/-- `dl_sumI(a, b)` (mathmodule.c:105-113, Knuth's TwoSum) on finite doubles with
`|a| + |b|` below the overflow limit: `hi` is `a + b` rounded, `lo` is finite and
`hi + lo == a + b` exactly. -/
def DlSumExactI : Prop :=
  ∀ a b : F64, a.isFinite = true → b.isFinite = true →
    Rat.abs a.toRat + Rat.abs b.toRat < overflowLimit →
    (dl_sumI a b).hi = F64.add a b ∧ (dl_sumI a b).hi.isFinite = true ∧
      (dl_sumI a b).lo.isFinite = true ∧
      (dl_sumI a b).hi.toRat + (dl_sumI a b).lo.toRat = a.toRat + b.toRat

/-- The broad reading: whenever `a + b` does not overflow, `dl_sumI`'s `lo` is finite. Refuted:
`dl_sumI(-3 * 2**970, DBL_MAX)` rounds `a + b` to the even neighbour `(2**53 - 2) * 2**971`, and
`z = x - a` lands exactly on the overflow threshold `DBL_MAX + 2**970`, which rounds to `inf`, so
`lo` is `inf - inf`, a NaN. -/
def DlSumFiniteLo : Prop :=
  ∀ a b : F64, a.isFinite = true → b.isFinite = true → (F64.add a b).isFinite = true →
    (dl_sum a b).lo.isFinite = true

/-- `dl_mul(x, y)` (mathmodule.c:117-124, the fma version compiled by default) on finite
doubles: `hi` is `x * y` rounded; if it is finite then `lo` is finite and is the rounded
`x * y - hi`, which is exact (`hi + lo == x * y`) exactly when that error is a double, in
particular whenever the exponents of the two lowest set bits of `x` and `y` sum to at least
`-1074` (no underflow); if `hi` overflowed, `lo` is `-hi`. -/
def DlMulExact : Prop :=
  ∀ x y : F64, x.isFinite = true → y.isFinite = true →
    (dl_mul x y).hi = F64.mul x y ∧
    ((dl_mul x y).hi.isFinite = true →
      (dl_mul x y).lo.isFinite = true ∧
      (dl_mul x y).lo.toRat = rnd (x.toRat * y.toRat - (dl_mul x y).hi.toRat) ∧
      ((dl_mul x y).hi.toRat + (dl_mul x y).lo.toRat = x.toRat * y.toRat ↔
        Rep binary64 (x.toRat * y.toRat - (dl_mul x y).hi.toRat)) ∧
      (-1074 ≤ x.lsbExp + y.lsbExp →
        (dl_mul x y).hi.toRat + (dl_mul x y).lo.toRat = x.toRat * y.toRat)) ∧
    ((dl_mul x y).hi.isFinite = false → (dl_mul x y).lo = F64.neg (dl_mul x y).hi)

theorem abs_le_of_le {a b : F64} (fa : a.isFinite = true) (fb : b.isFinite = true)
    (h : F64.le (F64.abs b) (F64.abs a) = true) : Rat.abs b.toRat ≤ Rat.abs a.toRat := by
  rw [le_of_finite (by rw [abs_isFinite]; exact fb) (by rw [abs_isFinite]; exact fa)] at h
  rw [abs_toRat, abs_toRat] at h
  exact of_decide_eq_true h

theorem nonfinite_inf {r : F64} (hn : r.isNaN = false) (hf : r.isFinite = false) : r.isInf = true := by
  rcases classify r with h | h | h
  · rw [h] at hf; cases hf
  · exact h
  · rw [h] at hn; cases hn

theorem dlFastSumExactI_proven : DlFastSumExactI := by
  intro a b na nb hle
  refine ⟨rfl, fun fa => ?_, fun ia => ?_⟩
  · have fb : b.isFinite = true := by
      cases hb : b.isFinite
      · exfalso
        have ib := nonfinite_inf nb hb
        have : F64.le (F64.abs b) (F64.abs a) = false := by
          have i1 : (F64.abs b).isInf = true := by rw [abs_isInf]; exact ib
          have s1 : (F64.abs b).sign = false := by
            unfold F64.abs; split
            · rename_i hs; rw [(neg_fields b).1, hs]; rfl
            · rename_i hs; simpa using hs
          have f2 : (F64.abs a).isFinite = true := by rw [abs_isFinite]; exact fa
          simp [F64.le, F64.lt, F64.eq, i1, s1, isNaN_false_of_finite f2, isInf_false_of_finite f2,
            abs_isNaN, nb]
        rw [this] at hle; cases hle
      · rfl
    have hab := abs_le_of_le fa fb hle
    refine ⟨fb, fun fx => ?_, fun fx => ?_⟩
    · simp only [dl_fast_sumI] at fx ⊢
      obtain ⟨x1, x2⟩ := add_facts fa fb
      have fS : (ofRat (a.toRat + b.toRat)).isFinite = true := by rw [← x2]; exact fx
      obtain ⟨r1, b1⟩ := fts (toRat_rep fa) (toRat_rep fb) hab fS
      obtain ⟨eR, _, eB⟩ := add_err (toRat_rep fa) (toRat_rep fb) fS
      have la := abs_toRat_lt fa
      have lb := abs_toRat_lt fb
      generalize hx : F64.add a b = x at x1 x2 fx
      obtain ⟨s1, s2, _⟩ := sub_facts fa fx
      rw [x1] at s1 s2
      have vr : Rep binary64 (a.toRat - rnd (a.toRat + b.toRat)) := by
        have := rep_neg r1; rwa [show -(rnd (a.toRat + b.toRat) - a.toRat) = a.toRat - rnd (a.toRat + b.toRat) by grind] at this
      have vl : Rat.abs (a.toRat - rnd (a.toRat + b.toRat)) < overflowLimit := by
        rw [show a.toRat - rnd (a.toRat + b.toRat) = -(rnd (a.toRat + b.toRat) - a.toRat) by grind, abs_neg]
        grind
      obtain ⟨fd, vd⟩ := op_exact s1 s2 vr vl
      obtain ⟨y1, y2⟩ := add_facts fd fb
      rw [vd, show a.toRat - rnd (a.toRat + b.toRat) + b.toRat = a.toRat + b.toRat - rnd (a.toRat + b.toRat) by grind] at y1 y2
      obtain ⟨fy, vy⟩ := op_exact y1 y2 eR (by grind)
      refine ⟨fy, ?_⟩
      rw [vy, x1]; grind
    · simp only [dl_fast_sumI]
      have nx : (F64.add a b).isNaN = false := by
        rw [add_of_finite fa fb]; split
        · exact isNaN_false_of_finite (zero_isFinite _)
        · exact ofRat_isNaN _
      have ix := nonfinite_inf nx fx
      have hs : F64.sub a (F64.add a b) = F64.neg (F64.add a b) := by
        unfold F64.sub; exact add_fin_inf fa (by rw [neg_isInf]; exact ix)
      rw [hs]
      exact add_inf_fin (by rw [neg_isInf]; exact ix) fb
  · simp only [dl_fast_sumI]
    apply add_nan_l
    unfold F64.sub
    by_cases hx : (F64.add a b).isNaN = true
    · exact add_nan_r (by rw [neg_isNaN]; exact hx)
    · have hx' : (F64.add a b).isNaN = false := by simpa using hx
      have e : F64.add a b = a := by
        have : ¬ (b.isInf && a.sign != b.sign) = true := by
          intro h; apply hx; simp [F64.add, na, nb, ia, h, qnan_isNaN]
        simp [F64.add, na, nb, ia, this]
      rw [e]
      simp [F64.add, na, ia, neg_isNaN, neg_isInf, (neg_fields a).1, qnan_isNaN]

theorem dlSumExactI_proven : DlSumExactI := by
  intro a b fa fb hl
  obtain ⟨f1, f2, f3, f4, f5, f6, hy⟩ := twoSumQ (toRat_rep fa) (toRat_rep fb) hl
  simp only [dl_sumI]
  obtain ⟨x1, x2⟩ := add_facts fa fb
  have fx : (F64.add a b).isFinite = true := by rw [x2]; exact f1
  generalize F64.add a b = x at x1 x2 fx
  obtain ⟨z1, z2, _⟩ := sub_facts fx fa
  rw [x1] at z1 z2
  have fz : (F64.sub x a).isFinite = true := by rw [z2]; exact f2
  generalize F64.sub x a = z at z1 z2 fz
  obtain ⟨w1, w2, _⟩ := sub_facts fx fz
  rw [x1, z1] at w1 w2
  have fw : (F64.sub x z).isFinite = true := by rw [w2]; exact f3
  generalize F64.sub x z = w at w1 w2 fw
  obtain ⟨v1, v2, _⟩ := sub_facts fa fw
  rw [w1] at v1 v2
  have fv : (F64.sub a w).isFinite = true := by rw [v2]; exact f4
  obtain ⟨u1, u2, _⟩ := sub_facts fb fz
  rw [z1] at u1 u2
  have fu : (F64.sub b z).isFinite = true := by rw [u2]; exact f5
  obtain ⟨y1, y2⟩ := add_facts fv fu
  rw [v1, u1] at y1 y2
  refine ⟨by simp, fx, by rw [y2]; exact f6, ?_⟩
  rw [y1, hy, x1]; grind

/-- `a = -3 * 2**970`, `b = DBL_MAX`. -/
def tsA : F64 := F64.ofBits 0xfca8000000000000
def tsB : F64 := F64.ofBits 0x7fefffffffffffff

theorem dlSumFiniteLo_refuted : ¬DlSumFiniteLo := by
  intro h
  have := h tsA tsB (by decide +kernel) (by decide +kernel) (by decide +kernel)
  revert this; decide +kernel

theorem dlMulExact_proven : DlMulExact := by
  intro x y fx fy
  refine ⟨rfl, fun fz => ?_, fun fz => ?_⟩
  · simp only [dl_mul] at fz ⊢
    obtain ⟨m1, m2, _⟩ := mul_facts fx fy
    have fq : (ofRat (x.toRat * y.toRat)).isFinite = true := by rw [← m2]; exact fz
    generalize hz : F64.mul x y = z at m1 m2 fz
    have fnz : z.neg.isFinite = true := by rw [neg_isFinite]; exact fz
    obtain ⟨f1, f2⟩ := fma_facts fx fy fnz
    rw [toRat_neg, ← Rat.sub_eq_add_neg] at f1 f2
    -- the error is below `|x * y|` (0 is a float), so it does not overflow
    have hn := rnd_nearest fq rep_zero
    rw [show x.toRat * y.toRat - 0 = x.toRat * y.toRat by grind, ← m1] at hn
    have hl : Rat.abs (x.toRat * y.toRat - z.toRat) < overflowLimit := by
      have := (ofRat_isFinite _).1 fq; grind
    have ffin : (F64.fma x y z.neg).isFinite = true := by rw [f2]; exact fin_of hl
    refine ⟨ffin, f1, ⟨fun h => ?_, fun h => ?_⟩, fun hk => ?_⟩
    · have : z.toRat + (F64.fma x y z.neg).toRat - z.toRat = x.toRat * y.toRat - z.toRat := by
        rw [h]
      rw [show z.toRat + (F64.fma x y z.neg).toRat - z.toRat = (F64.fma x y z.neg).toRat by grind] at this
      rw [← this]; exact toRat_rep ffin
    · rw [f1, rnd_exact h hl]; grind
    · have he := mul_err fx fy hk fq
      rw [← m1] at he
      rw [f1, rnd_exact he hl]; grind
  · simp only [dl_mul] at fz ⊢
    have nz : (F64.mul x y).isNaN = false := (mul_facts fx fy).2.2
    have iz := nonfinite_inf nz fz
    simp [F64.fma, isNaN_false_of_finite fx, isNaN_false_of_finite fy, isInf_false_of_finite fx,
      isInf_false_of_finite fy, neg_isNaN, nz, neg_isInf, iz]

/-! ## Every input of `dl_sumI` and `dl_mul` -/

theorem inf_notNaN {x : F64} (h : x.isInf = true) : x.isNaN = false := by
  simp only [F64.isInf, F64.isNaN, Bool.and_eq_true, beq_iff_eq] at h ⊢
  simp [h.2]

theorem sub_nan_l {x y : F64} (h : x.isNaN = true) : (F64.sub x y).isNaN = true := add_nan_l h
theorem sub_nan_r {x y : F64} (h : y.isNaN = true) : (F64.sub x y).isNaN = true :=
  add_nan_r (by rw [neg_isNaN]; exact h)

theorem add_inf_negself {z : F64} (h : z.isInf = true) : (F64.add z z.neg).isNaN = true := by
  simp [F64.add, inf_notNaN h, neg_isNaN, neg_isInf, h, (neg_fields z).1, qnan_isNaN]

theorem sub_inf_self {z : F64} (h : z.isInf = true) : (F64.sub z z).isNaN = true :=
  add_inf_negself h

theorem sub_inf_fin {x y : F64} (hx : x.isInf = true) (hy : y.isFinite = true) : F64.sub x y = x :=
  add_inf_fin hx (by rw [neg_isFinite]; exact hy)

theorem sub_fin_inf {x y : F64} (hx : x.isFinite = true) (hy : y.isInf = true) : F64.sub x y = y.neg :=
  add_fin_inf hx (by rw [neg_isInf]; exact hy)

theorem add_finite_notNaN {a b : F64} (fa : a.isFinite = true) (fb : b.isFinite = true) :
    (F64.add a b).isNaN = false := by
  rw [add_of_finite fa fb]; split
  · exact isNaN_false_of_finite (zero_isFinite _)
  · exact ofRat_isNaN _

/-- `a + b` with an infinite operand and a non-NaN result is that operand. -/
theorem add_inf_l_res {a b : F64} (ha : a.isInf = true) (hn : (F64.add a b).isNaN = false) :
    F64.add a b = a := by
  have na := inf_notNaN ha
  by_cases nb : b.isNaN = true
  · rw [add_nan_r nb] at hn; cases hn
  · have nb' : b.isNaN = false := by simpa using nb
    have : ¬ (b.isInf && a.sign != b.sign) = true := by
      intro h; rw [show F64.add a b = qnan by simp [F64.add, na, nb', ha, h]] at hn
      rw [qnan_isNaN] at hn; cases hn
    simp [F64.add, na, nb', ha, this]

/-- `dl_sumI(a, b)` (mathmodule.c:105-113) on every pair of doubles. `hi` is `a + b` rounded.
When `a`, `b`, `hi = a + b` and `z = hi - a` are all finite, `lo` is finite and
`hi + lo == a + b` exactly (Knuth's TwoSum); `z` is finite in particular when `|b| <= |a|`, and
both `hi` and `z` are finite when `|a| + |b|` is below the overflow limit. In every other case
(a NaN or infinite input, an overflowing `hi`, or an overflowing `z` such as
`dl_sumI(-3 * 2**970, DBL_MAX)`) `lo` is a NaN. -/
def DlSumWholeI : Prop :=
  ∀ a b : F64,
    (dl_sumI a b).hi = F64.add a b ∧
    (a.isFinite = true → b.isFinite = true → (F64.add a b).isFinite = true →
      (F64.sub (F64.add a b) a).isFinite = true →
      (dl_sumI a b).lo.isFinite = true ∧
        (dl_sumI a b).hi.toRat + (dl_sumI a b).lo.toRat = a.toRat + b.toRat) ∧
    (¬ (a.isFinite = true ∧ b.isFinite = true ∧ (F64.add a b).isFinite = true ∧
        (F64.sub (F64.add a b) a).isFinite = true) → (dl_sumI a b).lo.isNaN = true) ∧
    (a.isFinite = true → b.isFinite = true → Rat.abs b.toRat ≤ Rat.abs a.toRat →
      (F64.add a b).isFinite = true → (F64.sub (F64.add a b) a).isFinite = true) ∧
    (a.isFinite = true → b.isFinite = true → Rat.abs a.toRat + Rat.abs b.toRat < overflowLimit →
      (F64.add a b).isFinite = true ∧ (F64.sub (F64.add a b) a).isFinite = true)

theorem dlSumWholeI_proven : DlSumWholeI := by
  intro a b
  refine ⟨rfl, fun fa fb fx fz => ?_, fun hnot => ?_, fun fa fb hab fx => ?_, fun fa fb hl => ?_⟩
  · obtain ⟨x1, x2⟩ := add_facts fa fb
    have fS : (ofRat (a.toRat + b.toRat)).isFinite = true := by rw [← x2]; exact fx
    obtain ⟨z1, z2, _⟩ := sub_facts fx fa
    rw [x1] at z1 z2
    have fZ : (ofRat (rnd (a.toRat + b.toRat) - a.toRat)).isFinite = true := by rw [← z2]; exact fz
    obtain ⟨f3, f4, f5, f6, hy⟩ := twoSumG (toRat_rep fa) (toRat_rep fb) (abs_toRat_lt fa)
      (abs_toRat_lt fb) fS fZ
    simp only [dl_sumI]
    generalize F64.add a b = x at x1 x2 fx z1 z2 fz
    generalize F64.sub x a = z at z1 z2 fz
    obtain ⟨w1, w2, _⟩ := sub_facts fx fz
    rw [x1, z1] at w1 w2
    have fw : (F64.sub x z).isFinite = true := by rw [w2]; exact f3
    generalize F64.sub x z = w at w1 w2 fw
    obtain ⟨v1, v2, _⟩ := sub_facts fa fw
    rw [w1] at v1 v2
    have fv : (F64.sub a w).isFinite = true := by rw [v2]; exact f4
    obtain ⟨u1, u2, _⟩ := sub_facts fb fz
    rw [z1] at u1 u2
    have fu : (F64.sub b z).isFinite = true := by rw [u2]; exact f5
    obtain ⟨y1, y2⟩ := add_facts fv fu
    rw [v1, u1] at y1 y2
    refine ⟨by rw [y2]; exact f6, ?_⟩
    rw [y1, hy, x1]; grind
  · simp only [dl_sumI]
    -- `w = x - z` is a NaN, or `z` overflowed with `x` finite
    by_cases fin4 : a.isFinite = true ∧ b.isFinite = true ∧ (F64.add a b).isFinite = true
    · obtain ⟨fa, fb, fx⟩ := fin4
      have fz : (F64.sub (F64.add a b) a).isFinite = false := by
        cases h : (F64.sub (F64.add a b) a).isFinite
        · rfl
        · exact absurd ⟨fa, fb, fx, h⟩ hnot
      have iz : (F64.sub (F64.add a b) a).isInf = true :=
        nonfinite_inf (sub_facts fx fa).2.2 fz
      generalize F64.sub (F64.add a b) a = z at fz iz
      rw [sub_fin_inf fx iz, sub_fin_inf fa (by rw [neg_isInf]; exact iz), neg_neg,
        sub_fin_inf fb iz]
      exact add_inf_negself iz
    · apply add_nan_l
      apply sub_nan_r
      -- the NaN reaches `w`
      by_cases nx : (F64.add a b).isNaN = true
      · exact sub_nan_l nx
      · have nx' : (F64.add a b).isNaN = false := by simpa using nx
        by_cases fx : (F64.add a b).isFinite = true
        · exfalso; apply fin4
          refine ⟨?_, ?_, fx⟩
          · cases fa : a.isFinite
            · rcases classify a with h | h | h
              · rw [h] at fa; cases fa
              · rw [add_inf_l_res h nx'] at fx; rw [fx] at fa; cases fa
              · rw [add_nan_l h] at nx'; cases nx'
            · rfl
          · cases fb : b.isFinite
            · rcases classify b with h | h | h
              · rw [h] at fb; cases fb
              · exfalso
                have : (F64.add a b).isFinite = false := by
                  rcases classify a with h' | h' | h'
                  · rw [add_fin_inf h' h]; exact (by cases hh : b.isFinite <;> simp_all)
                  · exact add_nonfin_l (by cases hh : a.isFinite <;> simp_all [isInf_false_of_finite])
                  · rw [add_nan_l h'] at nx'; cases nx'
                rw [this] at fx; cases fx
              · rw [add_nan_r h] at nx'; cases nx'
            · rfl
        · have fx' : (F64.add a b).isFinite = false := by simpa using fx
          have ix := nonfinite_inf nx' fx'
          -- `z = x - a` is `x` (finite `a`) or a NaN (`a == x` infinite)
          rcases classify a with ha | ha | ha
          · rw [sub_inf_fin ix ha]; exact sub_inf_self ix
          · rw [add_inf_l_res ha nx']
            have : (F64.sub a a).isNaN = true := sub_inf_self ha
            exact sub_nan_r this
          · rw [add_nan_l ha] at nx'; cases nx'
  · obtain ⟨x1, x2⟩ := add_facts fa fb
    have fS : (ofRat (a.toRat + b.toRat)).isFinite = true := by rw [← x2]; exact fx
    obtain ⟨z1, z2, _⟩ := sub_facts fx fa
    rw [z2, x1]
    exact twoSum_z_fin (toRat_rep fa) (toRat_rep fb) (abs_toRat_lt fa) hab fS
  · obtain ⟨fS, fZ⟩ := twoSum_z_fin_lim (toRat_rep fa) (toRat_rep fb) hl
    obtain ⟨x1, x2⟩ := add_facts fa fb
    have fx : (F64.add a b).isFinite = true := by rw [x2]; exact fS
    obtain ⟨z1, z2, _⟩ := sub_facts fx fa
    rw [x1] at z2
    exact ⟨fx, by rw [z2]; exact fZ⟩

/-- `dl_mul` with an infinite or NaN operand: `lo` is a NaN. -/
def DlMulNonFinite : Prop :=
  ∀ x y : F64, (x.isFinite = false ∨ y.isFinite = false) → (dl_mul x y).lo.isNaN = true

theorem dlMulNonFinite_proven : DlMulNonFinite := by
  intro x y h
  simp only [dl_mul]
  by_cases nz : (F64.mul x y).isNaN = true
  · simp [F64.fma, neg_isNaN, nz, qnan_isNaN]
  · have nz' : (F64.mul x y).isNaN = false := by simpa using nz
    have nx : x.isNaN = false := by
      cases hx : x.isNaN
      · rfl
      · simp [F64.mul, hx, qnan_isNaN] at nz'
    have ny : y.isNaN = false := by
      cases hy : y.isNaN
      · rfl
      · simp [F64.mul, hy, qnan_isNaN] at nz'
    have hinf : x.isInf = true ∨ y.isInf = true := by
      rcases h with h | h
      · left; exact nonfinite_inf nx h
      · right; exact nonfinite_inf ny h
    -- `x * y` is the infinity of sign `s`, `-(x * y)` the other one
    have hm : F64.mul x y = F64.inf (x.sign != y.sign) ∧ x.isZero = false ∧ y.isZero = false := by
      rcases hinf with hi | hi
      · by_cases hz : y.isZero = true
        · simp [F64.mul, nx, ny, hi, hz, qnan_isNaN] at nz'
        · have hz' : y.isZero = false := by simpa using hz
          refine ⟨by simp [F64.mul, nx, ny, hi, hz'], ?_, hz'⟩
          cases h2 : x.isZero
          · rfl
          · have := isFinite_of_isZero h2; rw [isInf_false_of_finite this] at hi; cases hi
      · by_cases hz : x.isZero = true
        · have : x.isInf = false := isInf_false_of_finite (isFinite_of_isZero hz)
          simp [F64.mul, nx, ny, hi, hz, this, qnan_isNaN] at nz'
        · have hz' : x.isZero = false := by simpa using hz
          refine ⟨?_, hz', ?_⟩
          · cases hxi : x.isInf
            · simp [F64.mul, nx, ny, hi, hz', hxi]
            · have h2 : y.isZero = false := by
                cases h2 : y.isZero
                · rfl
                · have := isFinite_of_isZero h2; rw [isInf_false_of_finite this] at hi; cases hi
              simp [F64.mul, nx, ny, hxi, h2]
          · cases h2 : y.isZero
            · rfl
            · have := isFinite_of_isZero h2; rw [isInf_false_of_finite this] at hi; cases hi
    obtain ⟨hm, hxz, hyz⟩ := hm
    rw [hm, neg_inf]
    rcases hinf with hi | hi <;>
    · cases sx : x.sign <;> cases sy : y.sign <;>
        simp [F64.fma, nx, ny, hi, hxz, hyz, sx, sy, inf_isNaN, inf_isInf, (inf_bits _).2, qnan_isNaN]

/-! ## The model, with the platform's NaN rules

`dl_sum` and `dl_fast_sum` use `x86Add`/`x86Sub`: equal to `F64.add`/`F64.sub` except that a
NaN result is the quieted NaN operand or the default NaN `0xfff8000000000000` instead of the
canonical one. `NE r s`: equal, or both NaNs. -/

def NE (r s : F64) : Prop := r = s ∨ (r.isNaN = true ∧ s.isNaN = true)

theorem NE.refl (r : F64) : NE r r := Or.inl rfl

theorem NE.nan {r s : F64} (h : NE r s) : r.isNaN = s.isNaN := by
  rcases h with rfl | ⟨a, b⟩
  · rfl
  · rw [a, b]

theorem NE.eq {r s : F64} (h : NE r s) (hs : s.isNaN = false) : r = s := by
  rcases h with h | ⟨_, b⟩
  · exact h
  · rw [b] at hs; cases hs

theorem defaultNaN_isNaN : defaultNaN.isNaN = true := by decide +kernel

theorem ne_add {a a' b b' : F64} (ha : NE a a') (hb : NE b b') :
    NE (x86Add a b) (F64.add a' b') := by
  unfold x86Add
  cases na : a.isNaN
  · have e := ha.eq (by rw [← ha.nan]; exact na); subst e
    cases nb : b.isNaN
    · have e := hb.eq (by rw [← hb.nan]; exact nb); subst e
      simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · exact Or.inr ⟨defaultNaN_isNaN, by assumption⟩
      · exact Or.inl rfl
    · simp only [Bool.false_eq_true, ↓reduceIte, nb]
      exact Or.inr ⟨quietNaN_isNaN nb, add_nan_r (by rw [← hb.nan]; exact nb)⟩
  · simp only [↓reduceIte, na]
    exact Or.inr ⟨quietNaN_isNaN na, add_nan_l (by rw [← ha.nan]; exact na)⟩

theorem ne_sub {a a' b b' : F64} (ha : NE a a') (hb : NE b b') :
    NE (x86Sub a b) (F64.sub a' b') := by
  unfold x86Sub
  cases na : a.isNaN
  · have e := ha.eq (by rw [← ha.nan]; exact na); subst e
    cases nb : b.isNaN
    · have e := hb.eq (by rw [← hb.nan]; exact nb); subst e
      simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · exact Or.inr ⟨defaultNaN_isNaN, by assumption⟩
      · exact Or.inl rfl
    · simp only [Bool.false_eq_true, ↓reduceIte, nb]
      exact Or.inr ⟨quietNaN_isNaN nb, sub_nan_r (by rw [← hb.nan]; exact nb)⟩
  · simp only [↓reduceIte, na]
    exact Or.inr ⟨quietNaN_isNaN na, sub_nan_l (by rw [← ha.nan]; exact na)⟩

theorem dl_sum_ne (a b : F64) :
    NE (dl_sum a b).hi (dl_sumI a b).hi ∧ NE (dl_sum a b).lo (dl_sumI a b).lo := by
  have hx := ne_add (NE.refl a) (NE.refl b)
  have hz := ne_sub hx (NE.refl a)
  exact ⟨hx, ne_add (ne_sub (NE.refl a) (ne_sub hx hz)) (ne_sub (NE.refl b) hz)⟩

theorem dl_fast_sum_ne (a b : F64) :
    NE (dl_fast_sum a b).hi (dl_fast_sumI a b).hi ∧ NE (dl_fast_sum a b).lo (dl_fast_sumI a b).lo := by
  have hx := ne_add (NE.refl a) (NE.refl b)
  exact ⟨hx, ne_add (ne_sub (NE.refl a) hx) (NE.refl b)⟩

/-- `dl_fast_sum(a, b)` (mathmodule.c:95-103) under its `assert(fabs(a) >= fabs(b))`: `hi` is
`a + b` (C addition); when `a` is finite, `b` is too, and either `hi` is finite and `lo` is the
exact rounding error (`hi + lo == a + b` in exact arithmetic), or `hi` overflowed and `lo` is
`-hi`; when `a` is infinite, `lo` is a NaN. -/
def DlFastSumExact : Prop :=
  ∀ a b : F64, a.isNaN = false → b.isNaN = false → F64.le (F64.abs b) (F64.abs a) = true →
    (dl_fast_sum a b).hi = x86Add a b ∧
    (a.isFinite = true →
      b.isFinite = true ∧
      ((dl_fast_sum a b).hi.isFinite = true → (dl_fast_sum a b).lo.isFinite = true ∧
        (dl_fast_sum a b).hi.toRat + (dl_fast_sum a b).lo.toRat = a.toRat + b.toRat) ∧
      ((dl_fast_sum a b).hi.isFinite = false → (dl_fast_sum a b).lo = F64.neg (dl_fast_sum a b).hi)) ∧
    (a.isInf = true → (dl_fast_sum a b).lo.isNaN = true)

theorem dlFastSumExact_proven : DlFastSumExact := by
  intro a b na nb hle
  obtain ⟨h1, h2, h3⟩ := dlFastSumExactI_proven a b na nb hle
  obtain ⟨eh, el⟩ := dl_fast_sum_ne a b
  refine ⟨rfl, fun fa => ?_, fun ia => by rw [el.nan]; exact h3 ia⟩
  obtain ⟨fb, c1, c2⟩ := h2 fa
  have hiI : (dl_fast_sumI a b).hi.isNaN = false := by rw [h1]; exact add_finite_notNaN fa fb
  have hh := eh.eq hiI
  refine ⟨fb, fun hf => ?_, fun hf => ?_⟩
  · rw [hh] at hf ⊢
    obtain ⟨lf, lv⟩ := c1 hf
    rw [el.eq (isNaN_false_of_finite lf)]; exact ⟨lf, lv⟩
  · rw [hh] at hf ⊢
    have lv := c2 hf
    have : (dl_fast_sumI a b).lo.isNaN = false := by rw [lv, neg_isNaN]; exact hiI
    rw [el.eq this]; exact lv

/-- `dl_sum(a, b)` (mathmodule.c:105-113, Knuth's TwoSum) on finite doubles with
`|a| + |b|` below the overflow limit: `hi` is `a + b` rounded, `lo` is finite and
`hi + lo == a + b` exactly. -/
def DlSumExact : Prop :=
  ∀ a b : F64, a.isFinite = true → b.isFinite = true →
    Rat.abs a.toRat + Rat.abs b.toRat < overflowLimit →
    (dl_sum a b).hi = F64.add a b ∧ (dl_sum a b).hi.isFinite = true ∧
      (dl_sum a b).lo.isFinite = true ∧
      (dl_sum a b).hi.toRat + (dl_sum a b).lo.toRat = a.toRat + b.toRat

theorem dlSumExact_proven : DlSumExact := by
  intro a b fa fb hb
  obtain ⟨h1, h2, h3, h4⟩ := dlSumExactI_proven a b fa fb hb
  obtain ⟨eh, el⟩ := dl_sum_ne a b
  rw [eh.eq (isNaN_false_of_finite h2), el.eq (isNaN_false_of_finite h3)]
  exact ⟨h1, h2, h3, h4⟩

/-- `dl_sum(a, b)` (mathmodule.c:105-113) on every pair of doubles. `hi` is `a + b` (C
addition). When `a`, `b`, `fl(a + b)` and `z = fl(a + b) - a` are all finite, `lo` is finite
and `hi + lo == a + b` exactly (Knuth's TwoSum); `z` is finite in particular when
`|b| <= |a|`, and both are finite when `|a| + |b|` is below the overflow limit. In every other
case (a NaN or infinite input, an overflowing `hi`, or an overflowing `z` such as
`dl_sum(-3 * 2**970, DBL_MAX)`) `lo` is a NaN. -/
def DlSumWhole : Prop :=
  ∀ a b : F64,
    (dl_sum a b).hi = x86Add a b ∧
    (a.isFinite = true → b.isFinite = true → (F64.add a b).isFinite = true →
      (F64.sub (F64.add a b) a).isFinite = true →
      (dl_sum a b).lo.isFinite = true ∧
        (dl_sum a b).hi.toRat + (dl_sum a b).lo.toRat = a.toRat + b.toRat) ∧
    (¬ (a.isFinite = true ∧ b.isFinite = true ∧ (F64.add a b).isFinite = true ∧
        (F64.sub (F64.add a b) a).isFinite = true) → (dl_sum a b).lo.isNaN = true) ∧
    (a.isFinite = true → b.isFinite = true → Rat.abs b.toRat ≤ Rat.abs a.toRat →
      (F64.add a b).isFinite = true → (F64.sub (F64.add a b) a).isFinite = true) ∧
    (a.isFinite = true → b.isFinite = true → Rat.abs a.toRat + Rat.abs b.toRat < overflowLimit →
      (F64.add a b).isFinite = true ∧ (F64.sub (F64.add a b) a).isFinite = true)

theorem dlSumWhole_proven : DlSumWhole := by
  intro a b
  obtain ⟨h1, h2, h3, h4, h5⟩ := dlSumWholeI_proven a b
  obtain ⟨eh, el⟩ := dl_sum_ne a b
  refine ⟨rfl, fun fa fb fs fz => ?_, fun hn => by rw [el.nan]; exact h3 hn, h4, h5⟩
  obtain ⟨lf, lv⟩ := h2 fa fb fs fz
  have hf : (dl_sumI a b).hi.isFinite = true := by rw [h1]; exact fs
  rw [eh.eq (isNaN_false_of_finite hf), el.eq (isNaN_false_of_finite lf)]
  exact ⟨lf, lv⟩

end PyLean.MathInt
