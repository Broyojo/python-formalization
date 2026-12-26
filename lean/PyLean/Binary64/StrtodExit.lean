import PyLean.Binary64.StrtodStep

/-!
The exits of one pass of the correction loop taken when `|tdv - srv|` is at most half an ulp
(dtoa.c:1870-1977): each returns the correctly rounded value, or hands `bigcomp` a double such
that it or its successor is the answer.
-/

namespace PyLean.Binary64
open F64

namespace DStr
open Dt

/-- A result on the scaled side: a scaled double, or infinity when there is no scaling. -/
def Res (S : Nat) (rv x : F64) : Prop := Sc S rv x ∨ (S = 0 ∧ rv = F64.inf false ∧ x = F64.inf false)

/-- The range the approximations stay in. -/
def XB (S : Nat) (x : F64) : Prop := (S = 0 → pw (-870) ≤ x.toRat) ∧ (S = 106 → x.toRat < pw (-400))

/-- `v` is the value to round: `tdv` itself, or, when digits were cut off after the 18th, a value
above it by less than one part in `10 ** 17`. -/
def Target (nd bcnd : Nat) (T v : Rat) : Prop :=
  (nd = bcnd ∧ v = T) ∨ (nd < bcnd ∧ T < v ∧ v ≤ T + T / 100000000000000000)

/-- What a final step must satisfy. -/
def Good (S nd bcnd : Nat) (T v : Rat) : Step → Prop
  | .cont _ _ => False
  | .exit .ovfl => overflowLimit < T
  | .exit .undfl => T ≤ overflowLimit ∧ ofRat v = zero false
  | .exit (.ret _) => False
  | .brk rv b => T ≤ overflowLimit ∧ ((b = nd ∧ Res S rv (ofRat v)) ∨
      (b = bcnd ∧ nd < b ∧ ∃ x, Sc S rv x ∧ x.toRat < v ∧ v ≤ x.toRat + 5 / 2 * DS.hiH x))

/-! ## The word tests -/

theorem frac_zero_test {rv : F64} (hs : rv.sign = false) :
    (word1 rv == 0 && (word0 rv &&& Bndry_mask) == 0) = decide (rv.frac = 0) := by
  obtain ⟨w1, w2, -, -⟩ := word_fields hs
  rw [show Bndry_mask = Frac_mask from rfl, w1, w2]
  have := frac_lt rv
  by_cases h : rv.frac = 0
  · simp [h]
  · simp only [h, decide_false, Bool.and_eq_false_iff, beq_eq_false_iff_ne]; omega

theorem frac_zero_test' {rv : F64} (hs : rv.sign = false) :
    ((word0 rv &&& Bndry_mask) == 0 && word1 rv == 0) = decide (rv.frac = 0) := by
  rw [Bool.and_comm]; exact frac_zero_test hs

theorem frac_ne_test {rv : F64} (hs : rv.sign = false) :
    (word1 rv != 0 || (word0 rv &&& Bndry_mask) != 0) = decide (rv.frac ≠ 0) := by
  have := frac_zero_test hs
  have h2 : (word1 rv != 0 || (word0 rv &&& Bndry_mask) != 0) =
      !(word1 rv == 0 && (word0 rv &&& Bndry_mask) == 0) := by
    simp only [bne, Bool.not_and]
  rw [h2, this]; simp

/-! ## Facts about `x` from `rv` -/

theorem Sc.nonpow {S : Nat} {rv x : F64} (h : Sc S rv x) (hf : rv.frac ≠ 0) :
    ¬ (x.frac = 0 ∧ 2 ≤ x.bexp) := by
  rintro ⟨h1, h2⟩
  rcases h.cases with rfl | rfl
  · obtain rfl := h.eq0; exact hf h1
  · exact hf ((h.normal106 (by omega)).2.trans h1)

/-- `rv` is a power of two: then so is `x`, and it is even unless it is the least double. -/
theorem Sc.pow {S : Nat} {rv x : F64} (h : Sc S rv x) (hf : rv.frac = 0) (hz : x.isZero = false) :
    (1 ≤ x.bexp ∧ x.frac = 0 ∧ rv.bexp = x.bexp + S) ∨
    (S = 106 ∧ x.bexp = 0 ∧ 55 ≤ rv.bexp ∧ rv.bexp ≤ 106 ∧ x.mant = 2 ^ (rv.bexp - 55)) := by
  rcases h.cases with rfl | rfl
  · obtain rfl := h.eq0; have := h.bexp0; left; exact ⟨by omega, hf, by omega⟩
  · by_cases hx : 1 ≤ x.bexp
    · have := h.normal106 hx; left; exact ⟨hx, this.2.symm.trans hf, this.1⟩
    · right
      have hx0 : x.bexp = 0 := by omega
      have hfr : x.frac ≠ 0 := fun hc => by
        rw [(isZero_eq x).2 ⟨hx0, hc⟩] at hz; exact absurd hz (by decide)
      obtain ⟨e1, e2, e3⟩ := h.sub106 hx0 hfr
      refine ⟨rfl, hx0, e1, e2, ?_⟩
      rw [mant_sub hx0]
      rw [hf, Nat.add_zero, show 2 ^ 52 = 2 ^ (rv.bexp - 55) * 2 ^ (107 - rv.bexp) by
        rw [← Nat.pow_add]; congr 1; omega] at e3
      exact (Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) e3).symm

theorem loH_nonpow {x : F64} (h : ¬ (x.frac = 0 ∧ 2 ≤ x.bexp)) : DS.loH x = DS.hiH x := by
  unfold DS.loH DS.hiH; rw [ite_eq_right h]

theorem loH_pow {x : F64} (h : x.frac = 0 ∧ 2 ≤ x.bexp) : 2 * DS.loH x = DS.hiH x := by
  unfold DS.loH DS.hiH; rw [ite_eq_left h, DS.pw_sub1 (x.lsbExp - 1)]
  congr 2; omega

theorem x_le (x : F64) (hf : x.isFinite = true) (hs : x.sign = false) :
    x.toRat + DS.hiH x ≤ 18014398509481984 * DS.hiH x := by
  have h := DS.hiH_eq x
  rw [DS.toRat_pos_eq hf hs, ← h]
  have hm : (x.mant : Rat) ≤ 9007199254740991 := by
    have := mant_lt x
    have : x.mant ≤ 9007199254740991 := by omega
    exact_mod_cast this
  have hp := hiH_pos x
  have := Rat.mul_le_mul_of_nonneg_right hm (Rat.le_of_lt hp)
  have e : (x.mant : Rat) * (2 * DS.hiH x) = 2 * ((x.mant : Rat) * DS.hiH x) := by grind
  rw [e]; grind

/-! ## Moving one double up or down -/

theorem lsb_XB {x : F64} (h : Sc 106 rv x) (hb : XB 106 x) : pw x.lsbExp ≤ pw (-452) := by
  have : x.bexp < 623 := bexp_lt_of_val h.xf h.xs (k := 623) (hb.2 rfl) (by omega)
  apply pw_le
  unfold F64.lsbExp; omega

theorem fits_up {S : Nat} {rv x : F64} (h : Sc S rv x) (hb : XB S x)
    (hl : S = 0 → x.toRat + pw x.lsbExp < overflowLimit) : Fits S (x.toRat + pw x.lsbExp) := by
  have hp := pw_pos x.lsbExp
  rcases h.cases with rfl | rfl
  · left
    have := hb.1 rfl
    have h2 : pw (-900) ≤ pw (-870) := pw_le (by omega)
    exact ⟨rfl, by grind, hl rfl⟩
  · right
    have h1 := hb.2 rfl
    have h2 := lsb_XB h hb
    have h3 : pw (-452) ≤ pw (-400) := pw_le (by omega)
    have h4 : 2 * pw (-400) ≤ pw (-301) := by rw [← pw_succ]; exact pw_le (by omega)
    refine ⟨rfl, by grind, ?_⟩
    by_cases hx : 1 ≤ x.bexp
    · left
      have := val_ge_of_bexp h.xf h.xs hx
      have h5 : pw (-1022) ≤ pw ((x.bexp : Int) - 1023) := pw_le (by omega)
      have := pw_pos (-1077); grind
    · right
      refine ⟨x.mant + 1, mant_lt x, ?_⟩
      rw [DS.toRat_pos_eq h.xf h.xs, lsb_sub (by omega), cast_succ]; grind

theorem fits_dn {S : Nat} {rv x : F64} (h : Sc S rv x) (hb : XB S x) (hz : x.isZero = false)
    (hn : ¬ (x.frac = 0 ∧ 2 ≤ x.bexp)) : Fits S (x.toRat - pw x.lsbExp) := by
  have hp := pw_pos x.lsbExp
  rcases h.cases with rfl | rfl
  · left
    have h1 := hb.1 rfl
    refine ⟨rfl, ?_, ?_⟩
    · have hx := h.bexp0
      have hm : (2 : Rat) ≤ (x.mant : Rat) := by
        have := mant_ge (x := x) (by omega)
        have : 2 ≤ x.mant := by omega
        exact_mod_cast this
      have h3 := Rat.mul_le_mul_of_nonneg_right hm (Rat.le_of_lt hp)
      rw [← DS.toRat_pos_eq h.xf h.xs] at h3
      have h2 : 2 * pw (-900) ≤ pw (-870) := by rw [← pw_succ]; exact pw_le (by omega)
      grind
    · have := abs_toRat_lt h.xf
      rw [abs_of_nonneg (toRat_nonneg h.xf h.xs)] at this; grind
  · right
    have h1 := hb.2 rfl
    have h4 : pw (-400) ≤ pw (-301) := pw_le (by omega)
    refine ⟨rfl, by grind, ?_⟩
    by_cases hx : 2 ≤ x.bexp
    · left
      have hfr : x.frac ≠ 0 := fun hc => hn ⟨hc, hx⟩
      have e : x.toRat - pw x.lsbExp = ((x.mant - 1 : Nat) : Rat) * pw x.lsbExp := by
        rw [DS.toRat_pos_eq h.xf h.xs, DS.natCast_pred (mant_pos_of_not_zero hz)]; grind
      have h5 : ((2 ^ 52 : Nat) : Rat) ≤ ((x.mant - 1 : Nat) : Rat) := by
        have := mant_normal (x := x) (by omega)
        have : 2 ^ 52 ≤ x.mant - 1 := by omega
        exact_mod_cast this
      have h6 := Rat.mul_le_mul_of_nonneg_right h5 (Rat.le_of_lt hp)
      rw [← e, ← pw_natCast, ← pw_add] at h6
      have h7 : pw (-1022) ≤ pw (((52 : Nat) : Int) + x.lsbExp) := pw_le (by have := lsbExp_ge x; omega)
      have := pw_pos (-1077); grind
    · right
      refine ⟨x.mant - 1, by have := mant_lt x; omega, ?_⟩
      rw [DS.toRat_pos_eq h.xf h.xs, lsb_sub (by omega), DS.natCast_pred (mant_pos_of_not_zero hz)]; grind

theorem fits_half {S : Nat} {rv x : F64} (h : Sc S rv x) (hb : XB S x)
    (hn : x.frac = 0 ∧ 2 ≤ x.bexp) : Fits S (x.toRat - DS.hiH x) := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := pred_pow h.xf h.xs hn
  have hp := hiH_pos x
  have hx2 : 2 * DS.hiH x ≤ x.toRat := by
    rw [DS.hiH_eq, DS.toRat_pos_eq h.xf h.xs]
    have h1 : (1 : Rat) ≤ (x.mant : Rat) := by
      have := mant_ge (x := x) (by omega)
      have : 1 ≤ x.mant := by omega
      exact_mod_cast this
    have := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt (pw_pos x.lsbExp)); grind
  rcases h.cases with rfl | rfl
  · left
    have h1 := hb.1 rfl
    refine ⟨rfl, ?_, ?_⟩
    · have h2 : 2 * pw (-900) ≤ pw (-870) := by rw [← pw_succ]; exact pw_le (by omega)
      grind
    · have := abs_toRat_lt h.xf
      rw [abs_of_nonneg (toRat_nonneg h.xf h.xs)] at this; grind
  · right
    have h1 := hb.2 rfl
    have h4 : pw (-400) ≤ pw (-301) := pw_le (by omega)
    refine ⟨rfl, by grind, Or.inl ?_⟩
    rw [← g3, DS.toRat_pos_eq g1 g2, g4, g5]
    have h5 : ((2 ^ 52 : Nat) : Rat) ≤ ((2 ^ 53 - 1 : Nat) : Rat) := by decide +kernel
    have h6 := Rat.mul_le_mul_of_nonneg_right h5 (Rat.le_of_lt (pw_pos (x.lsbExp - 1)))
    rw [← pw_natCast, ← pw_add] at h6
    have h7 : pw (-1022) ≤ pw (((52 : Nat) : Int) + (x.lsbExp - 1)) := pw_le (by
      rw [lsb_normal (by omega)]; omega)
    have := pw_pos (-1077); grind

theorem Fits.nonneg {S : Nat} {q : Rat} (h : Fits S q) : 0 ≤ q := by
  rcases h with ⟨-, h, -⟩ | ⟨-, -, h | ⟨N, -, rfl⟩⟩
  · exact Rat.le_trans (Rat.le_of_lt (pw_pos _)) h
  · have : pw (-1077) ≤ pw (-1022) := pw_le (by omega)
    grind
  · exact grid_nonneg _ _

/-- A double with the scaled value of `q` is the scaled form of `q` rounded. -/
theorem sc_exact {S : Nat} {q : Rat} {y : F64} (hq : Fits S q) (h0 : 0 < q) (hf : y.isFinite = true)
    (hv : y.toRat = q * pw S) : Sc S y (ofRat q) := by
  have hp := Rat.mul_pos h0 (pw_pos S)
  have := ofRat_sc hq
  rw [ite_eq_right (Rat.ne_of_gt hp), ← hv, ofRat_toRat hf (not_zero_of_pos (by rw [hv]; exact hp))] at this
  exact this

theorem add_sulp {S : Nat} {rv x : F64} (h : Sc S rv x) (hb : XB S x) :
    Res S (F64.add rv (sulp rv S)) (ofRat (x.toRat + pw x.lsbExp)) := by
  have hu := sulp_hasVal h
  by_cases hl : S = 0 → x.toRat + pw x.lsbExp < overflowLimit
  · exact Or.inl (add_sc h hu (fits_up h hb hl))
  · have hS : S = 0 := by omega
    subst hS
    have hl : overflowLimit ≤ x.toRat + pw x.lsbExp := Rat.not_lt.1 (fun hc => hl (fun _ => hc))
    obtain rfl := h.eq0
    right
    refine ⟨rfl, ?_, ofRat_inf hl⟩
    rw [show ((0 : Nat) : Int) = 0 from rfl, pw_zero, Rat.mul_one] at hu
    rw [add_of_finite h.rf hu.1, hu.2, ite_eq_right (Rat.ne_of_gt (DS.lt_le overflowLimit_pos hl)), ofRat_inf hl]

theorem sub_sulp {S : Nat} {rv x : F64} (h : Sc S rv x) (hb : XB S x) (hz : x.isZero = false)
    (hn : ¬ (x.frac = 0 ∧ 2 ≤ x.bexp)) :
    Sc S (F64.sub rv (sulp rv S)) (ofRat (x.toRat - pw x.lsbExp)) :=
  sub_sc h (sulp_hasVal h) (fits_dn h hb hz hn)

/-- `word0(&rv) = (L - Exp_msk1) | Bndry_mask1; word1(&rv) = 0xffffffff`, dtoa.c:1958-1960: the
double before a power of two. -/
theorem drop_sc {S : Nat} {rv x : F64} (h : Sc S rv x) (hb : XB S x) (hn : x.frac = 0 ∧ 2 ≤ x.bexp) :
    Sc S (mkWords ((((word0 rv &&& Exp_mask) + 2 ^ 32 - Exp_msk1) % 2 ^ 32) ||| Bndry_mask) 0xffffffff)
      (ofRat (x.toRat - DS.hiH x)) := by
  have hB : rv.bexp = x.bexp + S ∧ rv.bexp < 2047 := by
    refine ⟨?_, bexp_of_fin h.rf⟩
    rcases h.cases with rfl | rfl
    · obtain rfl := h.eq0; rfl
    · exact (h.normal106 (by omega)).1
  have hw : mkWords ((((word0 rv &&& Exp_mask) + 2 ^ 32 - Exp_msk1) % 2 ^ 32) ||| Bndry_mask) 0xffffffff =
      ofBits ((rv.bexp - 1) * 2 ^ 52 + (2 ^ 52 - 1)) := by
    rw [exp_word h.rs]
    have e1 : (rv.bexp * 2 ^ 20 + 2 ^ 32 - Exp_msk1) % 2 ^ 32 = 2 ^ 20 * (rv.bexp - 1) := by
      unfold Exp_msk1; omega
    rw [e1, show Bndry_mask = 2 ^ 20 - 1 from rfl, or_add (by decide)]
    unfold mkWords; exact congrArg ofBits (by omega)
  rw [hw]
  obtain ⟨m1, m2, m3⟩ := mk_fields (B := rv.bexp - 1) (f := 2 ^ 52 - 1) (by omega) (by decide)
  have hf := fin_of_bexp (x := ofBits ((rv.bexp - 1) * 2 ^ 52 + (2 ^ 52 - 1))) (by omega)
  obtain ⟨g1, g2, g3, g4, g5⟩ := pred_pow h.xf h.xs hn
  have hv : (ofBits ((rv.bexp - 1) * 2 ^ 52 + (2 ^ 52 - 1))).toRat = (x.toRat - DS.hiH x) * pw S := by
    rw [← g3, DS.toRat_pos_eq hf m1, DS.toRat_pos_eq g1 g2, g4, g5, mant_normal (by omega), m3,
      lsb_normal (by omega), m2, Rat.mul_assoc, ← pw_add, lsb_normal (x := x) (by omega),
      show 2 ^ 52 + (2 ^ 52 - 1) = 2 ^ 53 - 1 from by decide]
    exact congrArg (((2 ^ 53 - 1 : Nat) : Rat) * ·) (congrArg pw (by omega))
  refine sc_exact (fits_half h hb hn) ?_ hf hv
  rw [← g3]; exact toRat_pos g1 g2 (by
    cases hc : (ofRat (x.toRat - DS.hiH x)).isZero
    · rfl
    · rw [mant_eq_zero_of_zero hc] at g5; omega)

/-- The boundary case of dtoa.c:1926-1940: `rv` is all ones above its last place, so the next
double is a power of two. -/
theorem carry_sc {S : Nat} {rv x : F64} (h : Sc S rv x) (hb : XB S x)
    (h1 : (word0 rv &&& Bndry_mask) = Bndry_mask) (h2 : word1 rv = word1Top rv S) :
    Res S (mkWords ((word0 rv &&& Exp_mask) + Exp_msk1) 0) (ofRat (x.toRat + pw x.lsbExp)) ∧
      x.mant % 2 = 1 := by
  obtain ⟨w1, w2, w3, w4⟩ := word_fields h.rs
  rw [show Bndry_mask = Frac_mask from rfl, w2] at h1
  have h1 : rv.frac / 2 ^ 32 = 2 ^ 20 - 1 := h1
  have hfl := frac_lt rv
  have hBu := bexp_of_fin h.rf
  have hz : x.isZero = false := by
    cases hc : x.isZero
    · rfl
    · exfalso
      have hv := h.val
      rw [toRat_of_isZero hc, Rat.zero_mul] at hv
      have := (isZero_eq rv).1 (isZero_of_val0 h.rf hv)
      omega
  -- the significand of `rv` ends in `107 - bexp` zeros after a run of ones
  have key : 1 ≤ rv.bexp ∧ ((x.mant + 1 : Nat) : Rat) * pw x.lsbExp * pw S = pw ((rv.bexp : Int) + 1 - 1023) ∧
      x.mant % 2 = 1 := by
    have full : 1 ≤ x.bexp → rv.bexp = x.bexp + S → rv.frac = x.frac → word1Top rv S = 0xffffffff →
        1 ≤ rv.bexp ∧ ((x.mant + 1 : Nat) : Rat) * pw x.lsbExp * pw S = pw ((rv.bexp : Int) + 1 - 1023) ∧
          x.mant % 2 = 1 := by
      intro hx e1 e2 e3
      rw [w1, e3] at h2
      have hm : x.mant + 1 = 2 ^ 53 := by rw [mant_normal hx, ← e2]; omega
      refine ⟨by omega, ?_, by omega⟩
      rw [hm, ← pw_natCast, ← pw_add, ← pw_add, lsb_normal hx]; congr 1; omega
    rcases h.cases with rfl | rfl
    · obtain rfl := h.eq0
      have := h.bexp0
      exact full (by omega) (by omega) rfl (by simp [word1Top])
    · by_cases hx : 1 ≤ x.bexp
      · obtain ⟨e1, e2⟩ := h.normal106 hx
        refine full hx e1 e2 ?_
        unfold word1Top
        rw [w3]
        have : ¬ rv.bexp * 2 ^ 20 ≤ 2 * P * Exp_msk1 := by unfold P Exp_msk1; omega
        simp [this]
      · have hx0 : x.bexp = 0 := by omega
        have hfr : x.frac ≠ 0 := fun hc => by
          rw [(isZero_eq x).2 ⟨hx0, hc⟩] at hz; exact absurd hz (by decide)
        obtain ⟨e1, e2, e3⟩ := h.sub106 hx0 hfr
        have ht : word1Top rv 106 = 0xffffffff &&& ((0xffffffff * 2 ^ (107 - rv.bexp)) % 2 ^ 32) := by
          unfold word1Top
          rw [w3]
          have : rv.bexp * 2 ^ 20 ≤ 2 * P * Exp_msk1 := by unfold P Exp_msk1; omega
          have e : rv.bexp * 2 ^ 20 / 2 ^ Exp_shift = rv.bexp := by unfold Exp_shift; omega
          have c : ((106 : Nat) != 0 && decide (rv.bexp * 2 ^ 20 ≤ 2 * P * Exp_msk1)) = true := by simp [this]
          simp only [c, ↓reduceIte, e]
          rw [show 2 * P + 1 = 107 by decide]
        rw [w1, ht] at h2
        have hxl := frac_lt x
        have hR : (x.mant + 1) * 2 ^ (107 - rv.bexp) = 2 ^ 53 ∧ x.mant % 2 = 1 := by
          rw [mant_sub hx0]
          have hsplit : rv.frac = rv.frac % 2 ^ 32 + 2 ^ 32 * (rv.frac / 2 ^ 32) := by omega
          rw [h1] at hsplit
          have cases : ∀ t, t < 53 → 1 ≤ t → 107 - rv.bexp = t →
              (x.frac + 1) * 2 ^ (107 - rv.bexp) = 2 ^ 53 ∧ x.frac % 2 = 1 := by
            intro t ht1 ht2 ht
            rw [ht] at h2 e3 ⊢
            rw [h2] at hsplit
            have : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨
              t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 ∨ t = 19 ∨ t = 20 ∨ t = 21 ∨ t = 22 ∨
              t = 23 ∨ t = 24 ∨ t = 25 ∨ t = 26 ∨ t = 27 ∨ t = 28 ∨ t = 29 ∨ t = 30 ∨ t = 31 ∨ t = 32 ∨ t = 33 ∨
              t = 34 ∨ t = 35 ∨ t = 36 ∨ t = 37 ∨ t = 38 ∨ t = 39 ∨ t = 40 ∨ t = 41 ∨ t = 42 ∨ t = 43 ∨ t = 44 ∨
              t = 45 ∨ t = 46 ∨ t = 47 ∨ t = 48 ∨ t = 49 ∨ t = 50 ∨ t = 51 ∨ t = 52 := by omega
            clear h2 ht h1 w1 w2 w3 w4
            rcases this with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
              h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
              h | h | h | h <;> subst h <;> simp at hsplit e3 ⊢ <;> omega
          exact cases _ (by omega) (by omega) rfl
        refine ⟨by omega, ?_, hR.2⟩
        have : ((x.mant + 1 : Nat) : Rat) * ((2 ^ (107 - rv.bexp) : Nat) : Rat) = ((2 ^ 53 : Nat) : Rat) := by
          rw [← Rat.natCast_mul, hR.1]
        rw [lsb_sub (by omega)]
        rw [← pw_natCast, ← pw_natCast] at this
        have e : pw ((rv.bexp : Int) + 1 - 1023) = pw (53 : Nat) * pw ((rv.bexp : Int) - 1075) := by
          rw [← pw_add]; congr 1; omega
        rw [e, ← this, Rat.mul_assoc, Rat.mul_assoc, ← pw_add, ← pw_add]
        congr 2; omega
  obtain ⟨k1, k2, k3⟩ := key
  refine ⟨?_, k3⟩
  have hval : (x.toRat + pw x.lsbExp) * pw S = pw ((rv.bexp : Int) + 1 - 1023) := by
    rw [← k2, DS.toRat_pos_eq h.xf h.xs, cast_succ]; grind
  have hw : mkWords ((word0 rv &&& Exp_mask) + Exp_msk1) 0 = ofBits ((rv.bexp + 1) * 2 ^ 52 + 0) := by
    rw [exp_word h.rs]; unfold mkWords Exp_msk1; exact congrArg ofBits (by omega)
  rw [hw]
  by_cases ht : rv.bexp + 1 < 2047
  · left
    obtain ⟨m1, m2, m3⟩ := mk_fields (B := rv.bexp + 1) (f := 0) (by omega) (by decide)
    have hf := fin_of_bexp (x := ofBits ((rv.bexp + 1) * 2 ^ 52 + 0)) (by omega)
    have hpos : 0 < x.toRat + pw x.lsbExp := by
      have := toRat_nonneg h.xf h.xs; have := pw_pos x.lsbExp; grind
    refine sc_exact (fits_up h hb ?_) hpos hf ?_
    · intro hS; subst hS
      rw [show ((0 : Nat) : Int) = 0 from rfl, pw_zero, Rat.mul_one] at hval
      rw [hval]
      exact DS.lt_le' (pw_le (by omega)) pw1023_lt_limit
    · rw [hval, DS.toRat_pos_eq hf m1, mant_normal (by omega), m3, lsb_normal (by omega), m2,
        Nat.add_zero, ← pw_natCast, ← pw_add]
      congr 1; omega
  · have hB : rv.bexp = 2046 := by omega
    have hS : S = 0 := by
      rcases h.cases with rfl | rfl
      · rfl
      · exfalso
        have hu := h.bexp106
        by_cases hx : 1 ≤ x.bexp
        · have := (h.normal106 hx).1; omega
        · by_cases hf0 : x.frac = 0
          · have := (h.zero106 (by omega) hf0).1; omega
          · have := (h.sub106 (by omega) hf0).2.1; omega
    subst hS
    right
    refine ⟨rfl, by rw [hB]; decide +kernel, ofRat_inf ?_⟩
    rw [show ((0 : Nat) : Int) = 0 from rfl, pw_zero, Rat.mul_one] at hval
    rw [hval, hB]
    exact Rat.le_of_lt limit_lt_1024

/-! ## The pass when the error is at most half an ulp -/

theorem le_limit {x : F64} (hf : x.isFinite = true) (hs : x.sign = false) {T : Rat}
    (h : T ≤ x.toRat + DS.hiH x) : T ≤ overflowLimit := Rat.le_trans h (DS.upper_lim hf hs).1

/-- The digits cut off are worth less than a fifth of half an ulp. -/
theorem trunc_small {x : F64} (hf : x.isFinite = true) (hs : x.sign = false) {T : Rat}
    (h : T ≤ x.toRat + DS.hiH x) : T / 100000000000000000 ≤ DS.hiH x / 5 := by
  have := x_le x hf hs
  have hp := hiH_pos x
  have : T ≤ 18014398509481984 * DS.hiH x := Rat.le_trans h this
  have e : T / 100000000000000000 = T * (1 / 100000000000000000) := by rw [Rat.div_def, Rat.div_def, Rat.one_mul]
  rw [e]; grind

theorem dHalf_sulp {S : Nat} {rv x : F64} (h : Sc S rv x) :
    HasVal (F64.mul dHalf (sulp rv S)) (DS.hiH x * pw S) := by
  have hu := sulp_hasVal h
  have hl := lsbExp_ge x
  have hl2 : x.lsbExp ≤ 971 := lsbExp_le x h.xf
  have e : ((1 : Nat) : Rat) * pw (-1) * (pw x.lsbExp * pw S) = ((1 : Nat) : Rat) * pw (x.lsbExp - 1 + S) := by
    rw [show x.lsbExp - 1 + (S : Int) = -1 + (x.lsbExp + S) by omega, pw_add, pw_add]; grind
  have hr : DS.hiH x * pw S = ((1 : Nat) : Rat) * pw (-1) * (pw x.lsbExp * pw S) := by
    rw [e]; unfold DS.hiH; rw [← pw_add]; simp [Rat.one_mul]
  rw [hr]
  refine mul_hasVal dHalf_hasVal hu (N := 1) (by decide) ?_ ?_ e
  · rcases h.cases with rfl | rfl
    · obtain rfl := h.eq0
      have := h.bexp0; rw [lsb_normal (by omega)]; omega
    · omega
  · rcases h.cases with rfl | rfl
    · omega
    · have := h.bexp106; unfold F64.lsbExp; omega

theorem step_le {S nd bcnd : Nat} {rv x : F64} {T v : Rat} {dsign : Bool} {delta bs : Bigint} {odd : Bool}
    (h : Sc S rv x) (hb : XB S x) (ok : IntsOK x T dsign delta bs) (hodd : odd = (x.mant % 2 == 1))
    (hT : 0 < T) (hle : Rat.abs (x.toRat - T) ≤ DS.hiH x) (hv : Target nd bcnd T v) :
    Good S nd bcnd T v (stepRest nd S bcnd rv dsign delta bs odd) := by
  obtain ⟨c1, c2, c3⟩ := ok.cmp_h
  have hsg := ok.sg
  have hp := hiH_pos x
  have hh := DS.hiH_eq x
  have a1 := DS.abs_sub_ge (a := x.toRat) (b := T)
  have a2 := DS.abs_sub_ge' (a := x.toRat) (b := T)
  have hTl : T ≤ overflowLimit := le_limit h.xf h.xs (by grind)
  have hts := trunc_small h.xf h.xs (T := T) (by grind)
  have tz := frac_zero_test h.rs
  have tz' := frac_zero_test' h.rs
  have tn := frac_ne_test h.rs
  obtain ⟨w1, w2, w3, w4⟩ := word_fields h.rs
  have hi0 : cmp delta bs ≤ 0 := by
    apply Int.not_lt.1; intro hc; have := c3.1 hc; grind
  have texp : decide ((word0 rv &&& Exp_mask) ≤ (2 * P + 1) * Exp_msk1) = decide (rv.bexp ≤ 107) := by
    rw [w3]; unfold P Exp_msk1; apply decide_eq_decide.2; omega
  -- below a value at or above `x`, or off a power of two, the half gap is half an ulp
  have here : ∀ w : Rat, x.toRat - DS.hiH x < w → w < x.toRat + DS.hiH x →
      (w < x.toRat → ¬ (x.frac = 0 ∧ 2 ≤ x.bexp)) → 0 ≤ w → ofRat w = x := by
    intro w h1 h2 h3 h0
    by_cases hw : x.toRat ≤ w
    · exact round_hi h.xf h.xs hw (Or.inl h2)
    · have hw := Rat.not_le.1 hw
      have hz : x.isZero = false := not_zero_of_pos (by grind)
      apply DS.inI_ofRat h.xf h.xs hz
      exact ⟨Or.inl (by rw [loH_nonpow (h3 hw)]; exact h1), Or.inl h2⟩
  unfold stepRest
  simp only []
  rcases hv with ⟨rfl, rfl⟩ | ⟨hlt, hv1, hv2⟩
  · -- all the digits are in `tdv`
    have hnl : (nd < nd) = False := by simp
    simp only [hnl, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have e1 : (dsign || word1 rv != 0 || (word0 rv &&& Bndry_mask) != 0 ||
        decide ((word0 rv &&& Exp_mask) ≤ (2 * P + 1) * Exp_msk1)) =
        (dsign || decide (rv.frac ≠ 0) || decide (rv.bexp ≤ 107)) := by
      rw [texp, Bool.or_assoc dsign, tn]
    have keep : ofRat v = x → Good S nd nd v v (.brk rv nd) := fun hx =>
      ⟨hTl, Or.inl ⟨rfl, Or.inl (by rw [hx]; exact h)⟩⟩
    by_cases hlt0 : cmp delta bs < 0
    · have hd := c1.1 hlt0
      simp only [hlt0, ↓reduceIte, e1]
      split
      · rename_i hg
        apply keep
        apply here v (by grind) (by grind) ?_ (Rat.le_of_lt hT)
        intro hvx hn
        have hds : dsign = false := by
          cases hc : dsign
          · rfl
          · have := hsg.1 hc; grind
        simp only [hds, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at hg
        rcases hg with hg | hg
        · exact h.nonpow hg hn
        · rcases h.cases with rfl | rfl
          · obtain rfl := h.eq0
            have : 150 ≤ rv.bexp := bexp_ge_of_val h.xf h.xs (k := 150) (by omega)
              (Rat.le_trans (pw_le (by omega)) (hb.1 rfl))
            omega
          · have := (h.normal106 (by omega)).1; omega
      · rename_i hg
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true] at hg
        obtain ⟨⟨g1, g2⟩, g3⟩ := hg
        have hge : v ≤ x.toRat := Rat.not_lt.1 (fun hc => by rw [hsg.2 hc] at g1; exact absurd g1 (by decide))
        have hz : x.isZero = false := not_zero_of_pos (by grind)
        have hpow : x.frac = 0 ∧ 2 ≤ x.bexp := by
          rcases h.pow (by omega) hz with ⟨k1, k2, k3⟩ | ⟨rfl, k1, k2, k3, k4⟩
          · refine ⟨k2, ?_⟩
            rcases h.cases with rfl | rfl
            · have := h.bexp0; omega
            · omega
          · omega
        have hlo := loH_pow hpow
        have heven : x.mant % 2 = 0 := by rw [mant_normal (by omega), hpow.1]
        obtain ⟨M, hM, m1, m2⟩ := ok.ex
        split
        · rename_i hz0
          -- an exact result
          apply keep
          have hzv : delta.val = 0 := isZero_val (by unfold Bigint.isZero; exact hz0)
          rw [hzv] at m1
          have : Rat.abs (x.toRat - v) = 0 := by
            have h5 : Rat.abs (x.toRat - v) * M = 0 * M := by
              rw [Rat.zero_mul, Rat.mul_comm, ← m1]; rfl
            exact mul_right_cancel' (Rat.ne_of_gt hM) h5
          have : v = x.toRat := by grind
          rw [this]; exact ofRat_toRat h.xf hz
        · have hs2 := lshiftValue_proven delta 1 ok.nd.limbs
          have hn2 := lshift_normal ok.nd 1
          have hc2 := (cmpSpec_proven _ bs hn2 ok.nb).2.2
          have habs : Rat.abs (x.toRat - v) = x.toRat - v := abs_of_nonneg (by grind)
          have hiff : 0 < cmp (lshift delta 1) bs ↔ DS.hiH x < 2 * (x.toRat - v) := by
            rw [hc2, hs2, ← Rat.natCast_lt_natCast, m2, Rat.natCast_mul, m1, habs]
            have e : M * (x.toRat - v) * ((2 ^ 1 : Nat) : Rat) = M * (2 * (x.toRat - v)) := by
              have : ((2 ^ 1 : Nat) : Rat) = 2 := rfl
              rw [this]; grind
            rw [e]
            exact ⟨fun h => Rat.lt_of_mul_lt_mul_left h (Rat.le_of_lt hM),
              fun h => Rat.mul_lt_mul_of_pos_left h hM⟩
          split
          · rename_i hc
            have hc := hiff.1 hc
            unfold dropDown
            simp only [texp, g3, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            refine ⟨hTl, Or.inl ⟨rfl, Or.inl ?_⟩⟩
            obtain ⟨p1, p2, p3, p4, p5⟩ := pred_pow h.xf h.xs hpow
            have := drop_sc h hb hpow
            rw [show ofRat v = ofRat (x.toRat - DS.hiH x) from
              round_hi p1 p2 (by rw [p3]; grind) (Or.inl (by
                rw [p3]; have := DS.hiH_eq (ofRat (x.toRat - DS.hiH x)); rw [p4] at this
                have e : pw (x.lsbExp - 1) = DS.hiH x := rfl
                rw [e] at this; grind))]
            exact this
          · rename_i hc
            have hc := Rat.not_lt.1 (fun hh => hc (hiff.2 hh))
            apply keep
            apply DS.inI_ofRat h.xf h.xs hz
            refine ⟨?_, Or.inl (by grind)⟩
            by_cases hq : x.toRat - DS.loH x < v
            · exact Or.inl hq
            · right; exact ⟨by grind, even_iff.2 heven⟩
    · have hz0 : cmp delta bs = 0 := by omega
      have hd := c2.1 hz0
      have e0 : (cmp delta bs == 0) = true := by rw [hz0]; rfl
      simp only [hlt0, ↓reduceIte, e0, tz']
      cases hds : dsign
      · -- `tdv` is half an ulp below `x`
        have hge : v ≤ x.toRat := Rat.not_lt.1 (fun hc => by rw [hsg.2 hc] at hds; exact absurd hds (by decide))
        rw [abs_of_nonneg (by grind)] at hd
        have hve : v = x.toRat - DS.hiH x := by grind
        have hz : x.isZero = false := not_zero_of_pos (by grind)
        simp only [Bool.false_eq_true, ↓reduceIte]
        split
        · rename_i hf0
          have hf0 : rv.frac = 0 := by simpa using hf0
          unfold dropDown
          simp only [texp]
          by_cases hs107 : (S != 0 && decide (rv.bexp ≤ 107)) = true
          · simp only [hs107, ↓reduceIte]
            obtain ⟨hs0, hs1⟩ := Bool.and_eq_true_iff.1 hs107
            have hS : S = 106 := by rcases h.cases with rfl | rfl; exact absurd hs0 (by decide); rfl
            subst hS
            have hs1 : rv.bexp ≤ 107 := by simpa using hs1
            have hnp : ¬ (x.frac = 0 ∧ 2 ≤ x.bexp) := by
              rintro ⟨-, k⟩; have := (h.normal106 (by omega)).1; omega
            rw [w3]
            by_cases h55 : (P + 2) * Exp_msk1 < rv.bexp * 2 ^ 20
            · simp only [h55, ↓reduceIte]
              apply keep
              apply DS.inI_ofRat h.xf h.xs hz
              refine ⟨Or.inr ⟨by rw [loH_nonpow hnp]; exact hve, even_iff.2 ?_⟩, Or.inl (by grind)⟩
              rcases h.pow hf0 hz with ⟨k1, k2, k3⟩ | ⟨-, k1, k2, k3, k4⟩
              · rw [mant_normal k1, k2]
              · rw [k4]
                have : 55 < rv.bexp := by unfold P Exp_msk1 at h55; omega
                rw [show rv.bexp - 55 = rv.bexp - 56 + 1 by omega, Nat.pow_succ]; omega
            · have hnl : (nd < nd) = False := by simp
              simp only [h55, hnl, ↓reduceIte]
              refine ⟨hTl, ?_⟩
              -- `x` is the least double and `tdv` half of it
              have hm1 : x.mant = 1 ∧ x.bexp = 0 := by
                rcases h.pow hf0 hz with ⟨k1, k2, k3⟩ | ⟨-, k1, k2, k3, k4⟩
                · unfold P Exp_msk1 at h55; omega
                · have : rv.bexp = 55 := by unfold P Exp_msk1 at h55; omega
                  rw [this] at k4; exact ⟨k4, k1⟩
              have hx : x.toRat = pw (-1074) := by
                rw [DS.toRat_pos_eq h.xf h.xs, hm1.1, lsb_sub (by omega)]; simp [Rat.one_mul]
              have hhx : DS.hiH x = pw (-1075) := by unfold DS.hiH; rw [lsb_sub (by omega)]; rfl
              have h2 : pw (-1074) = 2 * pw (-1075) := by rw [← pw_succ]; exact congrArg pw (by decide)
              apply round_hi (zero_isFinite _) (zero_sign _)
              · rw [zero_toRat]; exact Rat.le_of_lt hT
              · right
                have : DS.hiH (zero false) = pw (-1075) := by decide +kernel
                rw [zero_toRat, this]
                exact ⟨by grind, by decide +kernel⟩
          · have hs107 : (S != 0 && decide (rv.bexp ≤ 107)) = false := by simpa using hs107
            simp only [hs107, Bool.false_eq_true, ↓reduceIte]
            have hpow : x.frac = 0 ∧ 2 ≤ x.bexp := by
              rcases h.cases with rfl | rfl
              · obtain rfl := h.eq0; have := h.bexp0; exact ⟨hf0, by omega⟩
              · have hb7 : 107 < rv.bexp := by simpa using hs107
                rcases h.pow hf0 hz with ⟨k1, k2, k3⟩ | ⟨-, k1, k2, k3, k4⟩
                · exact ⟨k2, by omega⟩
                · omega
            refine ⟨hTl, Or.inl ⟨rfl, Or.inl ?_⟩⟩
            rw [hve]; exact drop_sc h hb hpow
        · rename_i hf0
          have hf0 : rv.frac ≠ 0 := by simpa using hf0
          have hnp := h.nonpow hf0
          rw [hodd]
          by_cases ho : x.mant % 2 = 1
          · have e3 : (x.mant % 2 == 1) = true := by simp [ho]
            simp only [e3, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have hs := sub_sulp h hb hz hnp
            obtain ⟨p1, p2, p3, p4, p5⟩ := pred_facts h.xf h.xs hz hnp
            have hr : ofRat v = ofRat (x.toRat - pw x.lsbExp) := by
              apply round_hi p1 p2 (by rw [p3]; grind)
              right
              refine ⟨?_, by omega⟩
              rw [p3]; unfold DS.hiH; rw [p4]; have : pw (x.lsbExp - 1) = DS.hiH x := rfl
              rw [this]; grind
            split
            · rename_i hzr
              refine ⟨hTl, ?_⟩
              rw [hr]
              have hv0 := hs.val
              rw [toRat_of_isZero hzr] at hv0
              have : (ofRat (x.toRat - pw x.lsbExp)).toRat = 0 :=
                mul_right_cancel' (pw_ne S) (by rw [← hv0, Rat.zero_mul])
              rw [eq_zero_of_isZero (isZero_of_val0 p1 this), p2]
            · exact ⟨hTl, Or.inl ⟨rfl, Or.inl (by rw [hr]; exact hs)⟩⟩
          · have e3 : (x.mant % 2 == 1) = false := by simp; omega
            simp only [e3, Bool.not_false, ↓reduceIte]
            apply keep
            apply DS.inI_ofRat h.xf h.xs hz
            exact ⟨Or.inr ⟨by rw [loH_nonpow hnp]; exact hve, even_iff.2 (by omega)⟩, Or.inl (by grind)⟩
      · -- `tdv` is half an ulp above `x`
        have hlt := hsg.1 hds
        rw [abs_of_nonpos (by grind)] at hd
        have hve : v = x.toRat + DS.hiH x := by grind
        simp only [↓reduceIte]
        have up : x.mant % 2 = 1 → ofRat v = ofRat (x.toRat + pw x.lsbExp) := fun ho =>
          round_succ h.xf h.xs (Or.inr ⟨hve, ho⟩) (by grind)
        split
        · rename_i hc
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          obtain ⟨k1, k2⟩ := carry_sc h hb hc.1 hc.2
          exact ⟨hTl, Or.inl ⟨rfl, by rw [up k2]; exact k1⟩⟩
        · rw [hodd]
          by_cases ho : x.mant % 2 = 1
          · have e3 : (x.mant % 2 == 1) = true := by simp [ho]
            simp only [e3, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            exact ⟨hTl, Or.inl ⟨rfl, by rw [up ho]; exact add_sulp h hb⟩⟩
          · have e3 : (x.mant % 2 == 1) = false := by simp; omega
            simp only [e3, Bool.not_false, ↓reduceIte]
            exact keep (round_hi h.xf h.xs (Rat.le_of_lt hlt) (Or.inr ⟨hve, by omega⟩))
  · -- digits were cut off
    have hv3 : v ≤ T + DS.hiH x / 5 := by grind
    have e0 : (decide (nd < bcnd) && decide (cmp delta bs ≤ 0)) = true := by simp [hlt, hi0]
    simp only [e0, ↓reduceIte]
    cases hds : dsign
    · have hge : T ≤ x.toRat := Rat.not_lt.1 (fun hc => by rw [hsg.2 hc] at hds; exact absurd hds (by decide))
      have hz : x.isZero = false := not_zero_of_pos (by grind)
      have last : ¬ (x.frac = 0 ∧ 2 ≤ x.bexp) → Good S nd bcnd T v (.brk rv nd) := by
        intro hn
        exact ⟨hTl, Or.inl ⟨rfl, Or.inl (by
          rw [here v (by grind) (by grind) (fun _ => hn) (by grind)]; exact h)⟩⟩
      simp only [Bool.false_eq_true, ↓reduceIte, tz]
      by_cases hf0 : rv.frac = 0
      · simp only [hf0, decide_true, ↓reduceIte, w4]
        by_cases hj : (2 : Int) ≤ (rv.bexp : Int) - (S : Int)
        · simp only [hj, ↓reduceIte]
          have hpow : x.frac = 0 ∧ 2 ≤ x.bexp := by
            rcases h.pow hf0 hz with ⟨k1, k2, k3⟩ | ⟨rfl, k1, k2, k3, k4⟩
            · exact ⟨k2, by omega⟩
            · omega
          refine ⟨hTl, Or.inr ⟨rfl, hlt, _, sub_sc h (dHalf_sulp h) (fits_half h hb hpow), ?_⟩⟩
          obtain ⟨p1, p2, p3, p4, p5⟩ := pred_pow h.xf h.xs hpow
          have hq : 2 * DS.hiH (ofRat (x.toRat - DS.hiH x)) = DS.hiH x := by rw [DS.hiH_eq, p4]; rfl
          rw [p3]
          exact ⟨by grind, by grind⟩
        · have hnp : ¬ (x.frac = 0 ∧ 2 ≤ x.bexp) := by
            rintro ⟨k1, k2⟩
            rcases h.cases with rfl | rfl
            · obtain rfl := h.eq0; omega
            · have := (h.normal106 (by omega)).1; omega
          have hb7 : rv.bexp ≤ 107 := by rcases h.cases with rfl | rfl <;> omega
          have hneg : ((-1 : Int) < 0) = True := by simp
          simp only [hj, hneg, ↓reduceIte, texp, hb7, decide_true, Bool.or_true]
          exact last hnp
      · have hneg : ((-1 : Int) < 0) = True := by simp
        have tn' : (false || word1 rv != 0 || (word0 rv &&& Bndry_mask) != 0) = true := by
          rw [Bool.false_or, tn]; simpa using hf0
        simp only [hf0, decide_false, Bool.false_eq_true, hneg, ↓reduceIte, tn', Bool.true_or]
        exact last (h.nonpow hf0)
    · have hltx := hsg.1 hds
      simp only [↓reduceIte]
      exact ⟨hTl, Or.inr ⟨rfl, hlt, x, h, by grind, by grind⟩⟩

end DStr
end PyLean.Binary64
