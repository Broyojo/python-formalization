import PyLean.Binary64.StrtodExit

/-!
The adjustment of dtoa.c:1978-2055: `rv` moves by `aadj` ulps, where `aadj` is `|tdv - srv|` in
ulps up to `2 ** -31`, and the sum is rounded like the unscaled one.
-/

namespace PyLean.Binary64
open F64

namespace DStr
open Dt

/-- dtoa.c:2040-2055, "Can we stop now?". -/
def finishUp (scale nd bcnd : Nat) (dsign : Bool) (rv' : F64) (y : Nat) (aadj : F64) : Step :=
  let z := word0 rv' &&& Exp_mask
  if bcnd == nd && scale == 0 && y == z then
    let L := aadj.truncInt
    let a := F64.sub aadj (F64.ofInt L)
    if dsign || word1 rv' != 0 || (word0 rv' &&& Bndry_mask) != 0 then
      if F64.lt a (F64.ofRat (mkRat 4999999 10000000)) ||
          F64.gt a (F64.ofRat (mkRat 5000001 10000000)) then .brk rv' bcnd
      else .cont rv' bcnd
    else if F64.lt a (F64.div (F64.ofRat (mkRat 4999999 10000000)) d2) then .brk rv' bcnd
    else .cont rv' bcnd
  else .cont rv' bcnd

/-- dtoa.c:2006-2055: apply the adjustment. -/
def adjustCore (rv : F64) (scale nd bcnd : Nat) (dsign : Bool) (aadj aadj1 : F64) : Step :=
  let y := word0 rv &&& Exp_mask
  if y == Exp_msk1 * (1024 + Bias - 1) then
    let rv0 := rv
    let rv1 := setWord0 rv (word0 rv + 2 ^ 32 - P * Exp_msk1)
    let adj := F64.mul aadj1 (ulpD rv1)
    let rv2 := F64.add rv1 adj
    if Exp_msk1 * (1024 + Bias - P) ≤ (word0 rv2 &&& Exp_mask) then
      if word0 rv0 == Big0 && word1 rv0 == Big1 then .exit .ovfl
      else .cont (mkWords Big0 Big1) bcnd
    else finishUp scale nd bcnd dsign (setWord0 rv2 (word0 rv2 + P * Exp_msk1)) y aadj
  else
    let (aadj', aadj1') : F64 × F64 :=
      if scale != 0 && decide (y ≤ 2 * P * Exp_msk1) then
        let (a2, a12) : F64 × F64 :=
          if F64.le aadj (F64.ofInt 0x7fffffff) then
            let z0 := (aadj.truncInt).toNat
            let z := if z0 ≤ 0 then 1 else z0
            let a := F64.ofInt z
            (a, if dsign then a else a.neg)
          else (aadj, aadj1)
        let a3 := setWord0 a12 (word0 a12 + (2 * P + 1) * Exp_msk1 + 2 ^ 32 - y)
        (a2, a3)
      else (aadj, aadj1)
    let adj := F64.mul aadj1' (ulpD rv)
    finishUp scale nd bcnd dsign (F64.add rv adj) y aadj'

theorem adjustStep_eq (rv : F64) (scale nd bcnd : Nat) (dsign : Bool) (delta bs : Bigint) :
    adjustStep rv scale nd bcnd dsign delta bs =
      if F64.le (ratio delta bs) d2 then
        if dsign then adjustCore rv scale nd bcnd dsign d1 d1
        else if word1 rv != 0 || (word0 rv &&& Bndry_mask) != 0 then
          if word1 rv == 1 && word0 rv == 0 then
            if nd < bcnd then .brk rv bcnd else .exit .undfl
          else adjustCore rv scale nd bcnd dsign d1 dm1
        else
          let a := if F64.lt (ratio delta bs) d1 then dHalf else F64.mul (ratio delta bs) dHalf
          adjustCore rv scale nd bcnd dsign a a.neg
      else
        let a := F64.mul (ratio delta bs) dHalf
        adjustCore rv scale nd bcnd dsign a (if dsign then a else a.neg) := rfl

/-! ## Exact operations -/

theorem hasVal_ofRat {q : Rat} (h : Rep binary64 q) (hl : Rat.abs q < overflowLimit) : HasVal (ofRat q) q :=
  ⟨(ofRat_isFinite q).2 hl, ofRat_exact h hl⟩

theorem mul_exact {a b : F64} {qa qb : Rat} (ha : HasVal a qa) (hb : HasVal b qb)
    (h : Rep binary64 (qa * qb)) (hl : Rat.abs (qa * qb) < overflowLimit) : HasVal (F64.mul a b) (qa * qb) := by
  rw [mul_of_finite ha.1 hb.1, ha.2, hb.2]
  split
  · rename_i h0; rw [h0]; exact hasVal_zero _
  · exact hasVal_ofRat h hl

theorem abs_nonneg_val {x : F64} (hf : x.isFinite = true) : Rat.abs x.toRat = (x.mant : Rat) * pw x.lsbExp := by
  have h0 := mantVal_nonneg x
  rw [toRat_of_finite hf]
  split
  · rw [abs_neg, abs_of_nonneg h0]
  · exact abs_of_nonneg h0

theorem lsb_le_abs {x : F64} (hf : x.isFinite = true) :
    4503599627370496 * pw x.lsbExp ≤ Rat.abs x.toRat + pw (-1000) := by
  have hp := pw_pos x.lsbExp
  rw [abs_nonneg_val hf]
  rcases mant_canon x with h | h
  · have h1 : (4503599627370496 : Rat) ≤ (x.mant : Rat) := by exact_mod_cast h
    have := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt hp)
    have := pw_pos (-1000); grind
  · have h1 := mantVal_nonneg x
    have h2 : (4503599627370496 : Rat) * pw x.lsbExp = pw (((52 : Nat) : Int) + x.lsbExp) := by
      rw [pw_add, pw_natCast]; rfl
    have h3 : pw (((52 : Nat) : Int) + x.lsbExp) ≤ pw (-1000) := pw_le (by omega)
    grind

/-! ## `ratio` -/

/-- `ratio(delta, bs)` is the error in half ulps, `r`, up to a tiny relative error. -/
theorem ratio_near {x : F64} {T : Rat} {dsign : Bool} {delta bs : Bigint} (ok : IntsOK x T dsign delta bs)
    {r : Rat} (hr : r * DS.hiH x = Rat.abs (x.toRat - T)) (h1 : 1 < r) (h2 : r < pw 1000) :
    (ratio delta bs).isFinite = true ∧ (ratio delta bs).sign = false ∧
    Rat.abs ((ratio delta bs).toRat - r) ≤ r / 1125899906842624 := by
  obtain ⟨M, hM, m1, m2⟩ := ok.ex
  have hp := hiH_pos x
  have hbs : (0 : Rat) < (bs.val : Rat) := by rw [m2]; exact Rat.mul_pos hM hp
  have hdr : (delta.val : Rat) = r * (bs.val : Rat) := by rw [m1, m2, ← hr]; grind
  have hrp : (0 : Rat) < r := by grind
  have hq : (delta.val : Rat) / (bs.val : Rat) = r := by
    rw [hdr, Rat.mul_div_cancel (Rat.ne_of_gt hbs)]
  have hlt : bs.val < delta.val := by
    have : (bs.val : Rat) < (delta.val : Rat) := by
      rw [hdr]; have := Rat.mul_lt_mul_of_pos_right h1 hbs; rwa [Rat.one_mul] at this
    exact_mod_cast this
  have hbn : 0 < bs.val := by exact_mod_cast hbs
  have hub : delta.val < 2 ^ 1023 * bs.val := by
    have h3 : r < ((2 ^ 1023 : Nat) : Rat) := by
      rw [← pw_natCast]; exact DS.lt_le h2 (pw_le (by omega))
    have := Rat.mul_lt_mul_of_pos_right h3 hbs
    rw [← hdr, ← Rat.natCast_mul] at this
    exact Rat.natCast_lt_natCast.1 this
  have hlb : bs.val < 2 ^ 1023 * delta.val :=
    Nat.lt_of_lt_of_le hlt (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
  obtain ⟨f, e⟩ := ratioBound_proven delta bs ok.nd ok.nb (by omega) (by omega) hub hlb
  rw [hq] at e
  generalize ratio delta bs = q at *
  have hl := lsb_le_abs f
  have hp3 : pw (-1000) ≤ 1 / 1267650600228229401496703205376 := by
    have : pw (-1000) ≤ pw (-100) := pw_le (by omega)
    have e : pw (-100) = 1 / 1267650600228229401496703205376 := by decide +kernel
    rwa [e] at this
  have hsign : q.sign = false := by
    cases hc : q.sign
    · rfl
    · exfalso
      have hv := toRat_of_finite f
      rw [hc] at hv
      simp only [↓reduceIte] at hv
      have h0 := mantVal_nonneg q
      rw [abs_of_nonpos (by grind)] at e hl
      grind
  refine ⟨f, hsign, ?_⟩
  have h0 := toRat_nonneg f hsign
  rw [abs_of_nonneg h0] at hl
  have a1 := DS.abs_sub_ge (a := q.toRat) (b := r)
  have hq2 : q.toRat ≤ 2 * r := by grind
  refine Rat.le_trans e ?_
  have e3 : r / 1125899906842624 = r * (1 / 1125899906842624) := by rw [Rat.div_def, Rat.div_def, Rat.one_mul]
  rw [e3]; grind

/-! ## The step length -/

/-- The sign of the move. -/
def sg (d : Bool) : Rat := if d then 1 else -1

/-- `aadj` in ulps against the error `d` in ulps: one ulp when the error is at most (about) one,
except below a power of two, and otherwise the error itself, up to `2 ** -31`. -/
def Alpha (rv : F64) (dsign : Bool) (α d : Rat) : Prop :=
  (α = 1 ∧ (dsign = true ∨ rv.frac ≠ 0) ∧ d ≤ 1 + 1 / 2147483648) ∨
  (dsign = false ∧ rv.frac = 0 ∧ 1 / 2 ≤ α ∧ α ≤ 1 ∧ Rat.abs (α - d) ≤ 1 / 2147483648) ∨
  (1 < α ∧ Rat.abs (α - d) ≤ 1 / 2147483648)

theorem mul_half {q : F64} (hf : q.isFinite = true) (hs : q.sign = false) (h : 1 / 2 ≤ q.toRat) :
    HasVal (F64.mul q dHalf) (q.toRat / 2) := by
  have e : q.toRat * (((1 : Nat) : Rat) * pw (-1)) = (q.mant : Rat) * pw (q.lsbExp - 1) := by
    rw [DS.toRat_pos_eq hf hs, show q.lsbExp - 1 = q.lsbExp + -1 by omega, pw_add]
    have : ((1 : Nat) : Rat) = 1 := rfl
    rw [this]; grind
  have e2 : q.toRat * (((1 : Nat) : Rat) * pw (-1)) = q.toRat / 2 := by
    have : ((1 : Nat) : Rat) * pw (-1) = 1 / 2 := by decide +kernel
    rw [this]; grind
  rw [← e2]
  have hb : 1000 ≤ q.bexp := bexp_ge_of_val hf hs (k := 1000) (by omega)
    (Rat.le_trans (show pw (((1000 : Nat) : Int) - 1023) ≤ 1 / 2 by decide +kernel) h)
  have := lsb_normal (x := q) (by omega)
  have := lsbExp_le q hf
  exact mul_hasVal ⟨hf, rfl⟩ dHalf_hasVal (mant_lt q) (by omega) (by omega) e

theorem dm1_neg : dm1 = d1.neg := by decide +kernel

theorem alpha_spec {S nd bcnd : Nat} {rv x : F64} {T : Rat} {dsign : Bool} {delta bs : Bigint}
    (h : Sc S rv x) (ok : IntsOK x T dsign delta bs) (hT : 0 < T) {d : Rat}
    (hd : d * pw x.lsbExp = Rat.abs (x.toRat - T)) (h1 : 1 / 2 < d) (h2 : d ≤ 4096) :
    ∃ (a : F64) (α : Rat), HasVal a α ∧ Alpha rv dsign α d ∧
      adjustStep rv S nd bcnd dsign delta bs =
        adjustCore rv S nd bcnd dsign a (if dsign then a else a.neg) := by
  have hh := DS.hiH_eq x
  obtain ⟨r1, r2, r3⟩ := ratio_near ok (r := 2 * d) (by rw [← hd, ← hh]; grind) (by grind)
    (DS.lt_le' (show 2 * d ≤ 8192 by grind) (by decide +kernel))
  rw [adjustStep_eq]
  generalize ratio delta bs = q at *
  have a1 := DS.abs_sub_ge (a := q.toRat) (b := 2 * d)
  have a2 := DS.abs_sub_ge' (a := q.toRat) (b := 2 * d)
  have r4 : 2 * d / 1125899906842624 ≤ 1 / 100000000000 := by
    have : 2 * d / 1125899906842624 = 2 * d * (1 / 1125899906842624) := by
      rw [Rat.div_def, Rat.div_def, Rat.one_mul]
    rw [this]; grind
  have hle : F64.le q d2 = decide (q.toRat ≤ 2) := by rw [le_of_finite r1 d2_hasVal.1, d2_hasVal.2]
  have hhalf := mul_half r1 r2 (by grind)
  rw [hle]
  by_cases hq : q.toRat ≤ 2
  · simp only [hq, decide_true, ↓reduceIte]
    cases hds : dsign
    · simp only [Bool.false_eq_true, ↓reduceIte, frac_ne_test h.rs]
      by_cases hf0 : rv.frac = 0
      · simp only [hf0, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [lt_hasVal ⟨r1, rfl⟩ d1_hasVal]
        by_cases hq1 : q.toRat < 1
        · simp only [hq1, decide_true, ↓reduceIte]
          refine ⟨dHalf, 1 / 2, ?_, Or.inr (Or.inl ⟨rfl, hf0, Rat.le_refl, by decide +kernel, ?_⟩), rfl⟩
          · have := dHalf_hasVal
            rwa [show ((1 : Nat) : Rat) * pw (-1) = 1 / 2 by decide +kernel] at this
          · rw [abs_of_nonpos (by grind)]; grind
        · simp only [hq1, decide_false, Bool.false_eq_true, ↓reduceIte]
          refine ⟨_, _, hhalf, Or.inr (Or.inl ⟨rfl, hf0, by grind, by grind, ?_⟩), rfl⟩
          rw [abs_eq_ite]; split <;> grind
      · simp only [hf0, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
        have hnt : (word1 rv == 1 && word0 rv == 0) = false := by
          have hz : 0 < x.toRat := by
            have hn := ok.sg
            have : ¬ x.toRat < T := fun hc => by rw [hn.2 hc] at hds; exact absurd hds (by decide)
            grind
          have hb : 55 ≤ rv.bexp := by
            rcases h.cases with rfl | rfl
            · obtain rfl := h.eq0; have := h.bexp0; omega
            · by_cases hx : 1 ≤ x.bexp
              · have := (h.normal106 hx).1; omega
              · by_cases hz0 : x.frac = 0
                · exact absurd (h.zero106 (by omega) hz0).2 hf0
                · exact (h.sub106 (by omega) hz0).1
          have := (word_parts rv).1
          rw [h.rs] at this
          simp only [Bool.false_eq_true, ↓reduceIte] at this
          have : (word0 rv == 0) = false := by simp; omega
          rw [this, Bool.and_false]
        simp only [hnt, Bool.false_eq_true, ↓reduceIte, dm1_neg]
        exact ⟨d1, 1, d1_hasVal, Or.inl ⟨rfl, Or.inr hf0, by grind⟩, rfl⟩
    · simp only [↓reduceIte]
      exact ⟨d1, 1, d1_hasVal, Or.inl ⟨rfl, Or.inl rfl, by grind⟩, rfl⟩
  · simp only [hq, decide_false, Bool.false_eq_true, ↓reduceIte]
    refine ⟨_, _, hhalf, Or.inr (Or.inr ⟨by grind, ?_⟩), rfl⟩
    rw [abs_eq_ite]; split <;> grind

end DStr
end PyLean.Binary64
