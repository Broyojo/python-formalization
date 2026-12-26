import PyLean.Binary64.StrtodExit

/-!
The adjustment of dtoa.c:1978-2063: `rv` moves by `aadj` ulps, where `aadj` is `|tdv - srv|` in
ulps up to `2 ** -31`, and the sum is rounded like the unscaled one.
-/

namespace PyLean.Binary64
open F64

namespace DStr
open Dt

/-- dtoa.c:2043-2057, "Can we stop now?". -/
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

/-- dtoa.c:2007-2063: apply the adjustment. -/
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

/-! ## Applying the step -/

/-- Adding `j` to the exponent field multiplies by `2 ** j`. -/
theorem setWord0_scale {y : F64} {w : Nat} {j : Int} (hb : 1 ≤ y.bexp) (hu : y.bexp < 2047)
    (hb1 : 1 ≤ (y.bexp : Int) + j) (hb2 : (y.bexp : Int) + j < 2047)
    (hw : ((w % 2 ^ 32 : Nat) : Int) = (word0 y : Int) + j * 2 ^ 20) :
    (setWord0 y w).isFinite = true ∧ (setWord0 y w).sign = y.sign ∧
    ((setWord0 y w).bexp : Int) = y.bexp + j ∧ (setWord0 y w).frac = y.frac ∧
    (setWord0 y w).toRat = y.toRat * pw j := by
  obtain ⟨p1, p2, p3⟩ := word_parts y
  have hfl := frac_lt y
  obtain ⟨k, hk⟩ : ∃ k : Nat, (k : Int) = y.bexp + j := ⟨((y.bexp : Int) + j).toNat, by omega⟩
  have hbits : (setWord0 y w).bits = (if y.sign then 2 ^ 63 else 0) + k * 2 ^ 52 + y.frac := by
    unfold setWord0 mkWords
    have e : w % 2 ^ 32 = (if y.sign then 2 ^ 31 else 0) + k * 2 ^ 20 + y.frac / 2 ^ 32 := by
      split at p1 <;> split <;> first | omega | contradiction
    rw [e, p2, bits_ofBits]
    split <;> omega
  generalize setWord0 y w = c at *
  have c1 : c.sign = y.sign := by
    unfold F64.sign at *; rw [hbits]
    split
    · rename_i h; rw [h]; simp; omega
    · rename_i h
      simp only [Bool.not_eq_true] at h; rw [h]; simp; omega
  have c2 : c.bexp = k := by
    show (c.bits / 2 ^ 52) % 2048 = k; rw [hbits]; split <;> omega
  have c3 : c.frac = y.frac := by
    show c.bits % 2 ^ 52 = _; rw [hbits]; split <;> omega
  have cf : c.isFinite = true := fin_of_bexp (by omega)
  refine ⟨cf, c1, by omega, c3, ?_⟩
  rw [toRat_of_finite cf, toRat_of_finite (fin_of_bexp hu), c1, mant_normal (x := c) (by omega), mant_normal hb, c3,
    lsb_normal (x := c) (by omega), lsb_normal hb, show (c.bexp : Int) - 1075 = (y.bexp : Int) - 1075 + j by omega,
    pw_add]
  split <;> grind

theorem rep_shift {a : F64} (hf : a.isFinite = true) {l : Int} (h : -1074 ≤ a.lsbExp + l) :
    Rep binary64 (a.toRat * pw l) := by
  have h1 := rep_nat (N := a.mant) (Nat.le_of_lt (mant_lt a)) h
  have e : ((a.mant : Nat) : Rat) * pw (a.lsbExp + l) = (a.mant : Rat) * pw a.lsbExp * pw l := by
    rw [pw_add, Rat.mul_assoc]
  rw [toRat_of_finite hf]
  split
  · rw [Rat.neg_mul, ← e]; exact rep_neg h1
  · rw [← e]; exact h1

theorem sg_abs (d : Bool) (q : Rat) (hq : 0 ≤ q) : Rat.abs (sg d * q) = q := by
  cases d
  · rw [show sg false * q = -q by unfold sg; simp only [Bool.false_eq_true, ↓reduceIte]; grind, abs_neg, abs_of_nonneg hq]
  · rw [show sg true * q = q by unfold sg; simp only [↓reduceIte]; grind, abs_of_nonneg hq]

theorem aadj1_hasVal {a : F64} {α : Rat} (h : HasVal a α) (d : Bool) :
    HasVal (if d then a else a.neg) (sg d * α) := by
  cases d
  · have := neg_hasVal h
    rw [show sg false * α = -α by unfold sg; simp only [Bool.false_eq_true, ↓reduceIte]; grind]; exact this
  · rw [show sg true * α = α by unfold sg; simp only [↓reduceIte]; grind]; exact h

/-- `adj.d = aadj1 * ulp(&rv)` is exact. -/
theorem adj_hasVal {a u : F64} {α : Rat} {l : Int} (ha : HasVal a α) (h1 : 1 / 2 ≤ α) (h2 : α ≤ 5000) (d : Bool)
    (hu : HasVal u (pw l)) (hl : -1000 ≤ l) (hl2 : l ≤ 975) :
    HasVal (F64.mul (if d then a else a.neg) u) (sg d * α * pw l) := by
  have hs := aadj1_hasVal ha d
  have hp := pw_pos l
  have haa : a.sign = false := by
    cases hc : a.sign
    · rfl
    · have := Dk.toRat_nonpos_of_sign ha.1 hc; rw [ha.2] at this; grind
  have hb : 1022 ≤ a.bexp := bexp_ge_of_val ha.1 haa (k := 1022) (by omega) (by
    rw [ha.2]; exact Rat.le_trans (by decide +kernel) h1)
  have hbb : (if d then a else a.neg).lsbExp = a.lsbExp := by
    cases d
    · simp only [Bool.false_eq_true, ↓reduceIte]; unfold F64.lsbExp; rw [(neg_fields a).2.1]
    · rfl
  refine mul_exact hs hu ?_ ?_
  · have := rep_shift hs.1 (l := l) (by rw [hbb, lsb_normal (by omega)]; omega)
    rwa [hs.2] at this
  · rw [abs_mul_pos _ hp, sg_abs d α (by grind)]
    have h3 := Rat.mul_le_mul_of_nonneg_right h2 (Rat.le_of_lt hp)
    have h4 : pw l ≤ pw 975 := pw_le hl2
    have h5 : 5000 * pw 975 < overflowLimit := by decide +kernel
    grind

theorem ofRat_zero_false {q : Rat} : (if q = 0 then zero false else ofRat q) = ofRat q := by
  split
  · rename_i h; rw [h, ofRat_zero]
  · rfl

theorem finishUp_scaled {nd bcnd y : Nat} {dsign : Bool} {rv aadj : F64} :
    finishUp 106 nd bcnd dsign rv y aadj = .cont rv bcnd := by
  unfold finishUp; simp

/-- The scaled case with `rv / 2 ** 106` normal. -/
theorem core_scaled {nd bcnd : Nat} {rv x a : F64} {α : Rat} {d : Bool} (h : Sc 106 rv x) (hx : 1 ≤ x.bexp)
    (ha : HasVal a α) (h1 : 1 / 2 ≤ α) (h2 : α ≤ 5000)
    (hf : Fits 106 (x.toRat + sg d * α * pw x.lsbExp)) :
    ∃ rv', adjustCore rv 106 nd bcnd d a (if d then a else a.neg) = .cont rv' bcnd ∧
      Sc 106 rv' (ofRat (x.toRat + sg d * α * pw x.lsbExp)) := by
  obtain ⟨b1, -⟩ := h.normal106 hx
  have hu := h.bexp106
  unfold adjustCore
  simp only [exp_word h.rs, finishUp_scaled]
  have c1 : (rv.bexp * 2 ^ 20 == Exp_msk1 * (1024 + Bias - 1)) = false := by
    apply beq_eq_false_iff_ne.2; unfold Exp_msk1 Bias; omega
  have c2 : ((106 : Nat) != 0 && decide (rv.bexp * 2 ^ 20 ≤ 2 * P * Exp_msk1)) = false := by
    have : ¬ rv.bexp * 2 ^ 20 ≤ 2 * P * Exp_msk1 := by unfold P Exp_msk1; omega
    rw [decide_eq_false this]; rfl
  simp only [c1, c2, Bool.false_eq_true, ↓reduceIte]
  refine ⟨_, rfl, add_sc h ?_ hf⟩
  have hl := lsb_normal (x := rv) (by omega)
  have := adj_hasVal ha h1 h2 d (ulpD_hasVal h.rs (by omega) h.rf) (by omega) (by omega)
  rwa [show pw rv.lsbExp = pw x.lsbExp * pw (106 : Nat) by
    rw [← pw_add, hl, lsb_normal hx]; congr 1; omega, ← Rat.mul_assoc] at this

/-- The scaled case with `rv / 2 ** 106` subnormal: the step is a whole number of ulps. -/
theorem core_sub {nd bcnd : Nat} {rv x a : F64} {α : Rat} {d : Bool} (h : Sc 106 rv x) (hx : x.bexp = 0)
    (hz : x.isZero = false) (ha : HasVal a α) (h1 : 1 / 2 ≤ α) (h2 : α ≤ 5000) :
    ∃ k : Nat, 1 ≤ k ∧ ((k : Rat) ≤ α ∧ α < (k : Rat) + 1 ∨ k = 1 ∧ α < 1) ∧
      (d = true ∨ k ≤ x.mant → ∃ rv', adjustCore rv 106 nd bcnd d a (if d then a else a.neg) = .cont rv' bcnd ∧
        Sc 106 rv' (ofRat (x.toRat + sg d * k * pw x.lsbExp))) := by
  have hfr : x.frac ≠ 0 := fun hc => by
    rw [(isZero_eq x).2 ⟨hx, hc⟩] at hz; exact absurd hz (by decide)
  obtain ⟨b1, b2, -⟩ := h.sub106 hx hfr
  have htr := truncInt_of_nonneg ha (by grind)
  have hf1 := Rat.floor_le α
  have hf2 := Rat.lt_floor_add_one α
  have hf0 : 0 ≤ α.floor := Rat.le_floor_iff.2 (by simpa using (by grind : (0 : Rat) ≤ α))
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hf0
  rw [hn] at hf1 hf2 htr
  have hf1 : (n : Rat) ≤ α := by exact_mod_cast hf1
  have hf2 : α < (n : Rat) + 1 := by
    rw [show ((n : Int) + 1 : Int) = ((n + 1 : Nat) : Int) by omega, Rat.intCast_natCast] at hf2
    exact_mod_cast hf2
  have hn5 : n ≤ 5000 := by
    have : (n : Rat) ≤ ((5000 : Nat) : Rat) := Rat.le_trans hf1 h2
    exact_mod_cast this
  generalize hk : (if n ≤ 0 then 1 else n) = k
  have hk1 : 1 ≤ k ∧ k ≤ 5000 := by rw [← hk]; split <;> omega
  refine ⟨k, hk1.1, ?_, ?_⟩
  · rw [← hk]
    split
    · right; have : n = 0 := by omega
      subst this; exact ⟨rfl, by have : ((0 : Nat) : Rat) = 0 := rfl; grind⟩
    · left; exact ⟨hf1, hf2⟩
  intro hdk
  have hkv := ofInt_hasVal (n := (k : Int)) (by omega)
  rw [Rat.intCast_natCast] at hkv
  have hkr : (1 : Rat) ≤ (k : Rat) := by exact_mod_cast hk1.1
  have hkr2 : (k : Rat) ≤ 5000 := by exact_mod_cast hk1.2
  have hk1v := aadj1_hasVal hkv d
  have hks : (F64.ofInt (k : Int)).sign = false := by
    cases hc : (F64.ofInt (k : Int)).sign
    · rfl
    · have := Dk.toRat_nonpos_of_sign hkv.1 hc; rw [hkv.2] at this; grind
  have hkb : 1023 ≤ (F64.ofInt (k : Int)).bexp := bexp_ge_of_val hkv.1 hks (k := 1023) (by omega) (by
    rw [hkv.2]; exact Rat.le_trans (by decide +kernel) hkr)
  have hkb2 : (F64.ofInt (k : Int)).bexp < 1036 := bexp_lt_of_val hkv.1 hks (k := 1036) (by
    rw [hkv.2]; exact DS.lt_le' hkr2 (by decide +kernel)) (by omega)
  unfold adjustCore
  simp only [exp_word h.rs, finishUp_scaled]
  have c1 : (rv.bexp * 2 ^ 20 == Exp_msk1 * (1024 + Bias - 1)) = false := by
    apply beq_eq_false_iff_ne.2; unfold Exp_msk1 Bias; omega
  have c2 : ((106 : Nat) != 0 && decide (rv.bexp * 2 ^ 20 ≤ 2 * P * Exp_msk1)) = true := by
    have : rv.bexp * 2 ^ 20 ≤ 2 * P * Exp_msk1 := by unfold P Exp_msk1; omega
    rw [decide_eq_true this]; rfl
  have c3 : F64.le a (F64.ofInt 0x7fffffff) = true := by
    have := ofInt_hasVal (n := 0x7fffffff) (by decide)
    rw [le_of_finite ha.1 this.1, ha.2, this.2]
    simp only [decide_eq_true_eq]
    exact Rat.le_trans h2 (by decide +kernel)
  simp only [c1, c2, c3, Bool.false_eq_true, ↓reduceIte, htr, Int.toNat_natCast, hk]
  generalize ha1 : (if d = true then F64.ofInt (k : Int) else (F64.ofInt (k : Int)).neg) = a1 at *
  have ha1b : a1.bexp = (F64.ofInt (k : Int)).bexp := by
    rw [← ha1]; split
    · rfl
    · exact (neg_fields _).2.1
  have hwl := word0_lt a1
  have hwb : word0 a1 < 2 ^ 31 + 1040 * 2 ^ 20 + 2 ^ 20 ∧ 2 ^ 20 ≤ word0 a1 := by
    obtain ⟨p1, -, p3⟩ := word_parts a1
    rw [ha1b] at p1; split at p1 <;> omega
  obtain ⟨s1, s2, s3, s4, s5⟩ := setWord0_scale (y := a1)
    (w := word0 a1 + (2 * P + 1) * Exp_msk1 + 2 ^ 32 - rv.bexp * 2 ^ 20) (j := 107 - (rv.bexp : Int))
    (by omega) (by omega) (by omega) (by omega) (by unfold P Exp_msk1; omega)
  generalize setWord0 a1 (word0 a1 + (2 * P + 1) * Exp_msk1 + 2 ^ 32 - rv.bexp * 2 ^ 20) = a3 at *
  rw [hk1v.2] at s5
  have hl := lsb_normal (x := rv) (by omega)
  have hxl := lsb_sub (x := x) (by omega)
  have e : sg d * (k : Rat) * pw (107 - (rv.bexp : Int)) * pw rv.lsbExp = sg d * (k : Rat) * pw x.lsbExp * pw (106 : Nat) := by
    rw [Rat.mul_assoc, ← pw_add, Rat.mul_assoc _ (pw x.lsbExp), ← pw_add, hl, hxl]; congr 2; omega
  have hs := frac_lt x
  have hm : x.mant < 2 ^ 52 := by rw [mant_sub hx]; exact hs
  have hadj : HasVal (F64.mul a3 (ulpD rv)) (sg d * (k : Rat) * pw x.lsbExp * pw (106 : Nat)) := by
    rw [← e, ← s5]
    refine mul_exact ⟨s1, rfl⟩ (ulpD_hasVal h.rs (by omega) h.rf) ?_ ?_
    · refine rep_shift s1 ?_
      rw [lsb_normal (x := a3) (by omega)]; omega
    · rw [s5, e, Rat.mul_assoc (sg d * (k : Rat)), ← pw_add, abs_mul_pos _ (pw_pos _), sg_abs d _ (by grind), hxl]
      have h3 := Rat.mul_le_mul_of_nonneg_right hkr2 (Rat.le_of_lt (pw_pos (-1074 + ((106 : Nat) : Int))))
      exact DS.lt_le' h3 (by decide +kernel)
  refine ⟨_, rfl, add_sc h hadj ?_⟩
  -- the sum is a multiple of the least double
  obtain ⟨N, hN, hNv⟩ : ∃ N : Nat, N ≤ 2 ^ 53 ∧ x.toRat + sg d * (k : Rat) * pw x.lsbExp = (N : Rat) * pw (-1074) := by
    rw [DS.toRat_pos_eq h.xf h.xs, hxl]
    cases d
    · have hkm : k ≤ x.mant := by simpa using hdk
      refine ⟨x.mant - k, by omega, ?_⟩
      have : ((x.mant - k : Nat) : Rat) + (k : Rat) = (x.mant : Rat) := by
        rw [← Rat.natCast_add]; congr 1; omega
      unfold sg; simp only [Bool.false_eq_true, ↓reduceIte]; grind
    · refine ⟨x.mant + k, by omega, ?_⟩
      rw [Rat.natCast_add]
      unfold sg; simp only [↓reduceIte]; grind
  refine Or.inr ⟨rfl, ?_, Or.inr ⟨N, hN, hNv⟩⟩
  rw [hNv]
  have h3 : (N : Rat) ≤ ((2 ^ 53 : Nat) : Rat) := by exact_mod_cast hN
  have h4 := Rat.mul_le_mul_of_nonneg_right h3 (Rat.le_of_lt (pw_pos (-1074)))
  rw [← pw_natCast, ← pw_add] at h4
  exact DS.lt_le' h4 (pw_lt (by omega))

/-! ## No scaling -/

theorem fits0 {q : Rat} (h1 : pw (-900) ≤ q) (h2 : q < overflowLimit) : Fits 0 q := Or.inl ⟨rfl, h1, h2⟩

/-- Below the last binade. -/
theorem core_plain {nd bcnd : Nat} {x a : F64} {α : Rat} {d : Bool} (h : Sc 0 x x) (hb : XB 0 x)
    (hx : x.bexp < 2046) (ha : HasVal a α) (h1 : 1 / 2 ≤ α) (h2 : α ≤ 5000)
    (hf : Fits 0 (x.toRat + sg d * α * pw x.lsbExp)) :
    Sc 0 (ofRat (x.toRat + sg d * α * pw x.lsbExp)) (ofRat (x.toRat + sg d * α * pw x.lsbExp)) ∧
    adjustCore x 0 nd bcnd d a (if d then a else a.neg) =
      finishUp 0 nd bcnd d (ofRat (x.toRat + sg d * α * pw x.lsbExp)) (x.bexp * 2 ^ 20) a := by
  have hb2 : 150 ≤ x.bexp := bexp_ge_of_val h.xf h.xs (k := 150) (by omega)
    (Rat.le_trans (pw_le (by omega)) (hb.1 rfl))
  have hl := lsb_normal (x := x) (by omega)
  have hadj := adj_hasVal ha h1 h2 d (ulpD_hasVal h.rs (by omega) h.rf) (by omega) (by omega)
  have hadd : F64.add x (F64.mul (if d then a else a.neg) (ulpD x)) =
      ofRat (x.toRat + sg d * α * pw x.lsbExp) := by
    rw [add_of_finite h.rf hadj.1, h.rs, Bool.false_and, hadj.2, ofRat_zero_false]
  constructor
  · have := ofRat_sc hf
    rwa [show ((0 : Nat) : Int) = 0 from rfl, pw_zero, Rat.mul_one, ofRat_zero_false] at this
  · unfold adjustCore
    simp only [exp_word h.rs]
    have c1 : (x.bexp * 2 ^ 20 == Exp_msk1 * (1024 + Bias - 1)) = false := by
      apply beq_eq_false_iff_ne.2; unfold Exp_msk1 Bias; omega
    have c2 : ((0 : Nat) != 0 && decide (x.bexp * 2 ^ 20 ≤ 2 * P * Exp_msk1)) = false := by simp
    simp only [c1, c2, Bool.false_eq_true, ↓reduceIte, hadd]

theorem maxFinite_facts : maxFinite.isFinite = true ∧ maxFinite.sign = false ∧ maxFinite.isZero = false ∧
    maxFinite.mant = 2 ^ 53 - 1 ∧ maxFinite.lsbExp = 971 ∧ mkWords Big0 Big1 = maxFinite ∧
    maxFinite.toRat + DS.hiH maxFinite = overflowLimit ∧ word0 maxFinite = Big0 ∧ word1 maxFinite = Big1 := by
  decide +kernel

def pow971 : F64 := ofBits (1994 * 2 ^ 52)

theorem pow971_facts : pow971.isFinite = true ∧ pow971.sign = false ∧ pow971.isZero = false ∧
    pow971.toRat = pw 971 ∧ DS.loH pow971 = pw 917 ∧ pow971.mant % 2 = 0 ∧
    overflowLimit * pw (-53) = pw 971 - pw 917 := by decide +kernel

theorem max_iff (x : F64) : (word0 x == Big0 && word1 x == Big1) = decide (x = maxFinite) := by
  have h := maxFinite_facts
  by_cases hx : x = maxFinite
  · rw [hx, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2]; decide
  · simp only [hx, decide_false, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
    rcases Decidable.em (word0 x = Big0) with h0 | h0
    · right; intro h1
      apply hx
      have e1 : x.bits = maxFinite.bits := by
        have a1 : word0 x = word0 maxFinite := by rw [h0, h.2.2.2.2.2.2.2.1]
        have a2 : word1 x = word1 maxFinite := by rw [h1, h.2.2.2.2.2.2.2.2]
        unfold word0 at a1; unfold word1 at a2; omega
      rw [← ofBits_bits x, e1, ofBits_bits]
    · exact Or.inl h0

/-- In the last binade the sum is formed `2 ** 53` lower, and a sum that rounds past the range
is caught there (dtoa.c:2011-2027). -/
theorem core_top {nd bcnd : Nat} {x a : F64} {α : Rat} {d : Bool} (h : Sc 0 x x)
    (hx : x.bexp = 2046) (ha : HasVal a α) (h1 : 1 / 2 ≤ α) (h2 : α ≤ pw 60) (hda : d = true ∨ α ≤ 5000) :
    (overflowLimit ≤ x.toRat + sg d * α * pw x.lsbExp →
      adjustCore x 0 nd bcnd d a (if d then a else a.neg) =
        if x = maxFinite then .exit .ovfl else .cont maxFinite bcnd) ∧
    (x.toRat + sg d * α * pw x.lsbExp < overflowLimit →
      Sc 0 (ofRat (x.toRat + sg d * α * pw x.lsbExp)) (ofRat (x.toRat + sg d * α * pw x.lsbExp)) ∧
      adjustCore x 0 nd bcnd d a (if d then a else a.neg) =
        finishUp 0 nd bcnd d (ofRat (x.toRat + sg d * α * pw x.lsbExp)) (x.bexp * 2 ^ 20) a) := by
  have hl : x.lsbExp = 971 := by rw [lsb_normal (by omega), hx]; rfl
  obtain ⟨p1, -, p3⟩ := word_parts x
  rw [h.xs, hx] at p1
  simp only [Bool.false_eq_true, ↓reduceIte] at p1
  -- the lowered `rv`
  obtain ⟨s1, s2, s3, s4, s5⟩ := setWord0_scale (y := x) (w := word0 x + 2 ^ 32 - P * Exp_msk1) (j := -53)
    (by omega) (by omega) (by omega) (by omega) (by unfold P Exp_msk1; omega)
  have hval0 := val_ge_of_bexp h.xf h.xs (by omega)
  rw [hx] at hval0
  have hval0 : pw 1023 ≤ x.toRat := hval0
  have hval1 : x.toRat < pw 1024 := lt_trans' (by have := abs_toRat_lt h.xf; rwa [abs_of_nonneg (toRat_nonneg h.xf h.xs)] at this) limit_lt_1024
  have hsa : sg d * α * pw x.lsbExp * pw (-53) = sg d * α * pw 918 := by
    rw [hl, Rat.mul_assoc, ← pw_add]; rfl
  have hadj : HasVal (F64.mul (if d then a else a.neg) (ulpD (setWord0 x (word0 x + 2 ^ 32 - P * Exp_msk1))))
      (sg d * α * pw 918) := by
    have hu := ulpD_hasVal (s2.trans h.xs) (by omega) s1
    rw [lsb_normal (by omega), show ((setWord0 x (word0 x + 2 ^ 32 - P * Exp_msk1)).bexp : Int) - 1075 = 918 by omega] at hu
    have hs := aadj1_hasVal ha d
    have haa : a.sign = false := by
      cases hc : a.sign
      · rfl
      · have := Dk.toRat_nonpos_of_sign ha.1 hc; rw [ha.2] at this; grind
    have hb : 1022 ≤ a.bexp := bexp_ge_of_val ha.1 haa (k := 1022) (by omega) (by
      rw [ha.2]; exact Rat.le_trans (by decide +kernel) h1)
    have hbb : (if d then a else a.neg).lsbExp = a.lsbExp := by
      cases d
      · simp only [Bool.false_eq_true, ↓reduceIte]; unfold F64.lsbExp; rw [(neg_fields a).2.1]
      · rfl
    refine mul_exact hs hu ?_ ?_
    · have := rep_shift hs.1 (l := 918) (by rw [hbb, lsb_normal (by omega)]; omega)
      rwa [hs.2] at this
    · rw [abs_mul_pos _ (pw_pos _), sg_abs d α (by grind)]
      have := Rat.mul_le_mul_of_nonneg_right h2 (Rat.le_of_lt (pw_pos 918))
      rw [← pw_add] at this
      exact DS.lt_le' this (lt_trans' (pw_lt (by omega)) pw1023_lt_limit)
  generalize hrv1 : setWord0 x (word0 x + 2 ^ 32 - P * Exp_msk1) = rv1 at *
  have hadd : F64.add rv1 (F64.mul (if d then a else a.neg) (ulpD rv1)) =
      ofRat ((x.toRat + sg d * α * pw x.lsbExp) * pw (-53)) := by
    rw [add_of_finite s1 hadj.1, s2, h.xs, Bool.false_and, hadj.2, s5, ofRat_zero_false, Rat.add_mul, hsa]
  -- the exact sum is at least half of the last binade
  have hT0 : pw 1022 ≤ x.toRat + sg d * α * pw x.lsbExp := by
    have h22 : pw 1023 = 2 * pw 1022 := by rw [← pw_succ]; exact congrArg pw (by decide)
    have hp := pw_pos x.lsbExp
    rcases Bool.eq_false_or_eq_true d with rfl | rfl
    · have : 0 ≤ sg true * α * pw x.lsbExp := by
        unfold sg; simp only [↓reduceIte, Rat.one_mul]; exact Rat.mul_nonneg (by grind) (Rat.le_of_lt hp)
      have := pw_pos 1022; grind
    · have ha5 : α ≤ 5000 := by simpa using hda
      have h3 := Rat.mul_le_mul_of_nonneg_right ha5 (Rat.le_of_lt hp)
      have h4 : 5000 * pw x.lsbExp ≤ pw 1022 := by rw [hl]; decide +kernel
      have e : sg false * α * pw x.lsbExp = -(α * pw x.lsbExp) := by
        unfold sg; simp only [Bool.false_eq_true, ↓reduceIte]; grind
      rw [e]; grind
  have hTu : x.toRat + sg d * α * pw x.lsbExp < pw 1040 := by
    have hp := pw_pos x.lsbExp
    have h3 := Rat.mul_le_mul_of_nonneg_right h2 (Rat.le_of_lt hp)
    rw [hl, ← pw_add] at h3
    have h4 : pw (60 + 971) + pw 1024 < pw 1040 := by decide +kernel
    have h5 : sg d * α * pw x.lsbExp ≤ α * pw 971 := by
      have := Rat.mul_nonneg (show 0 ≤ α by grind) (Rat.le_of_lt hp)
      rw [hl] at this ⊢
      unfold sg; split <;> grind
    grind
  unfold adjustCore
  simp only [exp_word h.rs, hrv1, hadd, max_iff, decide_eq_true_eq, maxFinite_facts.2.2.2.2.2.1]
  have c1 : (x.bexp * 2 ^ 20 == Exp_msk1 * (1024 + Bias - 1)) = true := by
    rw [hx]; decide
  simp only [c1, ↓reduceIte]
  generalize x.toRat + sg d * α * pw x.lsbExp = q at *
  have hqp : 0 < q := DS.lt_le (pw_pos _) hT0
  have hqs : 0 < q * pw (-53) := Rat.mul_pos hqp (pw_pos _)
  have hqu : q * pw (-53) < pw 987 := by
    have := Rat.mul_lt_mul_of_pos_right hTu (pw_pos (-53)); rwa [← pw_add] at this
  have f2 : (ofRat (q * pw (-53))).isFinite = true := by
    rw [ofRat_isFinite, abs_of_nonneg (Rat.le_of_lt hqs)]
    exact lt_trans' hqu (lt_trans' (pw_lt (by omega)) pw1023_lt_limit)
  have sg2 := sign_ofRat (Rat.le_of_lt hqs)
  have etop : Exp_msk1 * (1024 + Bias - P) = 1994 * 2 ^ 20 := by decide
  rw [exp_word sg2, etop]
  constructor
  · intro hge
    have hy : pw 971 ≤ (ofRat (q * pw (-53))).toRat := by
      by_cases hc : pw 971 ≤ q * pw (-53)
      · exact ofRat_mono_rep f2 (rep_pw (by omega)) hc
      · have hc := Rat.not_le.1 hc
        obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := pow971_facts
        have k := Rat.mul_le_mul_of_nonneg_right hge (Rat.le_of_lt (pw_pos (-53)))
        rw [g7] at k
        have : ofRat (q * pw (-53)) = pow971 := by
          apply DS.inI_ofRat g1 g2 g3
          have := hiH_pos pow971
          unfold DS.InI DS.InIv
          rw [g4, g5]
          refine ⟨?_, Or.inl (by grind)⟩
          by_cases hq : pw 971 - pw 917 < q * pw (-53)
          · exact Or.inl hq
          · right; exact ⟨by grind, even_iff.2 g6⟩
        rw [this, g4]; exact Rat.le_refl
    have : 1994 ≤ (ofRat (q * pw (-53))).bexp := bexp_ge_of_val f2 sg2 (k := 1994) (by omega) hy
    have c : 1994 * 2 ^ 20 ≤ (ofRat (q * pw (-53))).bexp * 2 ^ 20 := by omega
    simp only [c, ↓reduceIte]
  · intro hlt
    obtain ⟨-, k2⟩ := shift_ofRat hqp (j := -53) (Rat.le_trans (pw_le (by omega)) hT0) (by
        have := Rat.mul_le_mul_of_nonneg_right hT0 (Rat.le_of_lt (pw_pos (-53)))
        rw [← pw_add] at this; exact Rat.le_trans (pw_le (by omega)) this)
      (lt_trans' hqu (pw_lt (by omega))) (by omega) (by omega) hlt
    have hfit : Fits 0 q := fits0 (Rat.le_trans (pw_le (by omega)) hT0) hlt
    have hsc := ofRat_sc hfit
    rw [show ((0 : Nat) : Int) = 0 from rfl, pw_zero, Rat.mul_one, ofRat_zero_false] at hsc
    refine ⟨hsc, ?_⟩
    have hxq := abs_toRat_lt hsc.xf
    rw [abs_of_nonneg (toRat_nonneg hsc.xf hsc.xs)] at hxq
    have hlt2 : (ofRat (q * pw (-53))).toRat < pw (((1994 : Nat) : Int) - 1023) := by
      rw [k2]
      have := Rat.mul_lt_mul_of_pos_right (lt_trans' hxq limit_lt_1024) (pw_pos (-53))
      rw [← pw_add] at this; exact this
    have hb := bexp_lt_of_val f2 sg2 hlt2 (by omega)
    have hb2 : 900 ≤ (ofRat (q * pw (-53))).bexp := bexp_ge_of_val f2 sg2 (k := 900) (by omega) (by
      refine Rat.le_trans ?_ (ofRat_mono_rep f2 (rep_pw (e := 900) (by omega)) ?_)
      · exact pw_le (by omega)
      · have := Rat.mul_le_mul_of_nonneg_right hT0 (Rat.le_of_lt (pw_pos (-53)))
        rw [← pw_add] at this; exact Rat.le_trans (pw_le (by omega)) this)
    have c : ¬ 1994 * 2 ^ 20 ≤ (ofRat (q * pw (-53))).bexp * 2 ^ 20 := by omega
    simp only [c, ↓reduceIte]
    obtain ⟨q1, -, q3⟩ := word_parts (ofRat (q * pw (-53)))
    rw [sg2] at q1
    simp only [Bool.false_eq_true, ↓reduceIte] at q1
    obtain ⟨t1, t2, t3, t4, t5⟩ := setWord0_scale (y := ofRat (q * pw (-53)))
      (w := word0 (ofRat (q * pw (-53))) + P * Exp_msk1) (j := 53)
      (by omega) (by omega) (by omega) (by omega) (by unfold P Exp_msk1; omega)
    have : setWord0 (ofRat (q * pw (-53))) (word0 (ofRat (q * pw (-53))) + P * Exp_msk1) = ofRat q := by
      have h0 := toRat_pos f2 sg2 (by
        cases hz : (ofRat (q * pw (-53))).isZero
        · rfl
        · have := (isZero_eq _).1 hz; omega)
      refine toRat_inj t1 hsc.xf (not_zero_of_pos (by rw [t5]; exact Rat.mul_pos h0 (pw_pos _))) ?_
      rw [t5, k2]; exact pw_cancel _ (-53)
    rw [this]

/-! ## "Can we stop now?" -/

theorem tol_hasVal : ∃ c1 c2 c3 : Rat, HasVal (F64.ofRat (mkRat 4999999 10000000)) c1 ∧
    HasVal (F64.ofRat (mkRat 5000001 10000000)) c2 ∧
    HasVal (F64.div (F64.ofRat (mkRat 4999999 10000000)) d2) c3 ∧
    c1 ≤ 49999991 / 100000000 ∧ 50000009 / 100000000 ≤ c2 ∧ c3 ≤ 24999996 / 100000000 := by
  refine ⟨_, _, _, ⟨?_, rfl⟩, ⟨?_, rfl⟩, ⟨?_, rfl⟩, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The early exit of dtoa.c:2043-2057 is taken only when the new `rv` is the correctly rounded
value of `tdv`. `d` is the error before the step and `α` the step, in ulps. -/
theorem finishUp_ok {nd bcnd : Nat} {x aadj : F64} {T α d : Rat} {ds : Bool}
    (h : Sc 0 x x) (ha : HasVal aadj α) (h1 : 1 / 2 ≤ α) (h2 : α ≤ 5000) (hd1 : 1 / 2 < d)
    (hdown : ds = true → 1 ≤ α)
    (hal : (α = 1 ∧ d ≤ 1 + 1 / 2147483648) ∨ Rat.abs (α - d) ≤ 1 / 2147483648)
    (hT : T = x.toRat + sg ds * d * pw x.lsbExp)
    (hs : Sc 0 (ofRat (x.toRat + sg ds * α * pw x.lsbExp)) (ofRat (x.toRat + sg ds * α * pw x.lsbExp))) :
    finishUp 0 nd bcnd ds (ofRat (x.toRat + sg ds * α * pw x.lsbExp)) (x.bexp * 2 ^ 20) aadj =
        .cont (ofRat (x.toRat + sg ds * α * pw x.lsbExp)) bcnd ∨
    (bcnd = nd ∧ T ≤ overflowLimit ∧ ofRat T = ofRat (x.toRat + sg ds * α * pw x.lsbExp) ∧
      finishUp 0 nd bcnd ds (ofRat (x.toRat + sg ds * α * pw x.lsbExp)) (x.bexp * 2 ^ 20) aadj =
        .brk (ofRat (x.toRat + sg ds * α * pw x.lsbExp)) bcnd) := by
  have hb0 := h.bexp0
  have hin0 : DS.InI (ofRat (x.toRat + sg ds * α * pw x.lsbExp)) (x.toRat + sg ds * α * pw x.lsbExp) :=
    DS.ofRat_inI hs.xf hs.xs (by
      cases hc : (ofRat (x.toRat + sg ds * α * pw x.lsbExp)).isZero
      · rfl
      · have := (isZero_eq _).1 hc; have := hs.bexp0; omega) rfl
  generalize ofRat (x.toRat + sg ds * α * pw x.lsbExp) = x' at *
  have hb0' := hs.bexp0
  unfold finishUp
  simp only [exp_word hs.xs, Bool.or_assoc, frac_ne_test hs.xs]
  by_cases hc : (bcnd == nd && ((0 : Nat) == 0) && x.bexp * 2 ^ 20 == x'.bexp * 2 ^ 20) = true
  case neg => left; simp only [hc, Bool.false_eq_true, ↓reduceIte]
  simp only [hc, ↓reduceIte]
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨hnd, -⟩, hbe⟩ := hc
  have hbe : x'.bexp = x.bexp := by omega
  have hle : x'.lsbExp = x.lsbExp := by rw [lsb_normal (by omega), lsb_normal (by omega), hbe]
  have hp := pw_pos x.lsbExp
  have hhi : DS.hiH x' = pw x.lsbExp / 2 := by have := DS.hiH_eq x'; rw [hle] at this; grind
  have hlo2 := DS.loH_le x'
  rw [hle] at hlo2
  have hXv := DS.toRat_pos_eq h.xf h.xs
  have hXv' := DS.toRat_pos_eq hs.xf hs.xs
  rw [hle] at hXv'
  -- the integer the exact step was rounded to
  have hround : Rat.abs ((x.mant : Rat) + sg ds * α - (x'.mant : Rat)) ≤ 1 / 2 := by
    refine Rat.le_of_mul_le_mul_right (c := pw x.lsbExp) ?_ hp
    rw [← abs_mul_pos _ hp]
    have e : ((x.mant : Rat) + sg ds * α - (x'.mant : Rat)) * pw x.lsbExp =
        x.toRat + sg ds * α * pw x.lsbExp - x'.toRat := by rw [hXv, hXv']; grind
    rw [e]
    obtain ⟨i1, i2⟩ := hin0
    rw [hhi] at i2
    rw [abs_eq_ite]
    split
    · rcases i1 with i1 | i1 <;> grind
    · rcases i2 with i2 | i2 <;> grind
  have haa : aadj.sign = false := by
    cases hc : aadj.sign
    · rfl
    · have := Dk.toRat_nonpos_of_sign ha.1 hc; rw [ha.2] at this; grind
  have hav : α = (aadj.mant : Rat) * pw aadj.lsbExp := by rw [← ha.2]; exact DS.toRat_pos_eq ha.1 haa
  obtain ⟨B, b1, b2, b3, b4⟩ := trunc_frac (y := aadj) (N := aadj.mant) (e := aadj.lsbExp)
    (by rw [← hav]; exact ha) (mant_lt _) (lsbExp_ge _)
    (by rw [← hav]; exact DS.lt_le' h2 (by decide +kernel))
  rw [← hav] at b2 b3 b4
  rw [b1]
  obtain ⟨c1, c2, c3, t1, t2, t3, t4, t5, t6⟩ := tol_hasVal
  rw [lt_hasVal b4 t1, gt_hasVal b4 t2, lt_hasVal b4 t3]
  -- in ulps, `tdv - rv'`
  have hfin : ∀ lo : Rat, lo * pw x.lsbExp = DS.loH x' →
      -lo < (x.mant : Rat) + sg ds * d - (x'.mant : Rat) →
      (x.mant : Rat) + sg ds * d - (x'.mant : Rat) < 1 / 2 → T ≤ overflowLimit ∧ ofRat T = x' := by
    intro lo hl k1 k2
    have e : ((x.mant : Rat) + sg ds * d - (x'.mant : Rat)) * pw x.lsbExp = T - x'.toRat := by
      rw [hT, hXv, hXv']; grind
    have m1 := Rat.mul_lt_mul_of_pos_right k1 hp
    have m2 := Rat.mul_lt_mul_of_pos_right k2 hp
    rw [e] at m1 m2
    have m1 : -(lo * pw x.lsbExp) < T - x'.toRat := by rwa [Rat.neg_mul] at m1
    rw [hl] at m1
    refine ⟨le_limit hs.xf hs.xs (by rw [hhi]; grind), ?_⟩
    refine DS.inI_ofRat hs.xf hs.xs ?_ ⟨Or.inl (by grind), Or.inl (by rw [hhi]; grind)⟩
    cases hc : x'.isZero
    · rfl
    · have := (isZero_eq _).1 hc; omega
  -- the signed number of ulps moved
  obtain ⟨k, hk⟩ : ∃ k : Int, (k : Rat) = sg ds * ((x'.mant : Rat) - (x.mant : Rat)) := by
    cases ds
    · refine ⟨(x.mant : Int) - x'.mant, ?_⟩
      rw [Rat.intCast_sub, Rat.intCast_natCast, Rat.intCast_natCast]
      unfold sg; simp only [Bool.false_eq_true, ↓reduceIte]; grind
    · refine ⟨(x'.mant : Int) - x.mant, ?_⟩
      rw [Rat.intCast_sub, Rat.intCast_natCast, Rat.intCast_natCast]
      unfold sg; simp only [↓reduceIte]; grind
  have hsg : sg ds = 1 ∨ sg ds = -1 := by unfold sg; split <;> simp
  have hr2 : Rat.abs (α - (k : Rat)) ≤ 1 / 2 := by
    rw [hk]
    rcases hsg with hg | hg <;> rw [hg] at hround ⊢
    · rwa [show α - 1 * ((x'.mant : Rat) - x.mant) = x.mant + 1 * α - x'.mant by grind]
    · rwa [show α - -1 * ((x'.mant : Rat) - x.mant) = -(x.mant + -1 * α - x'.mant) by grind, abs_neg]
  have a1 := DS.abs_sub_ge (a := α) (b := (k : Rat))
  have a2 := DS.abs_sub_ge' (a := α) (b := (k : Rat))
  have hkB : k = B ∨ k = (B : Int) + 1 := by
    have h3 : ¬ k ≤ (B : Int) - 1 := by
      intro hc
      have : (k : Rat) ≤ (((B : Int) - 1 : Int) : Rat) := Rat.intCast_le_intCast.2 hc
      rw [Rat.intCast_sub, Rat.intCast_natCast] at this
      have : (k : Rat) ≤ (B : Rat) - 1 := this
      grind
    have h4 : ¬ (B : Int) + 2 ≤ k := by
      intro hc
      have : (((B : Int) + 2 : Int) : Rat) ≤ (k : Rat) := Rat.intCast_le_intCast.2 hc
      rw [Rat.intCast_add, Rat.intCast_natCast] at this
      have : (B : Rat) + 2 ≤ (k : Rat) := this
      grind
    omega
  have hkBr : (k : Rat) = B ∨ (k : Rat) = (B : Rat) + 1 := by
    rcases hkB with h | h
    · left; rw [h, Rat.intCast_natCast]
    · right; rw [h, Rat.intCast_add, Rat.intCast_natCast]; rfl
  -- what `d` says once `α` is within `lo` of `k`
  have hdk : ∀ lo : Rat, lo ≤ 499999911 / 1000000000 → Rat.abs (α - (k : Rat)) ≤ lo →
      Rat.abs (d - (k : Rat)) < 1 / 2 ∧ (k : Rat) - d ≥ -(lo + 1 / 2147483648) ∧
        (ds = false → d - k ≤ lo + 1 / 2147483648) := by
    intro lo hl0 hl
    rcases hal with ⟨e1, e2⟩ | e
    · -- a whole ulp: no fraction, so `k = 1`
      have hB1 : B = 1 := by
        rw [e1] at b2 b3
        have q1 : B ≤ 1 := by
          have : (B : Rat) ≤ ((1 : Nat) : Rat) := b2
          exact_mod_cast this
        have q2 : ¬ B ≤ 0 := fun hc => by
          have : B = 0 := by omega
          subst this
          have : ((0 : Nat) : Rat) = 0 := rfl
          grind
        omega
      have hk1 : (k : Rat) = 1 := by
        rw [hB1] at hkBr
        have : ((1 : Nat) : Rat) = 1 := rfl
        rcases hkBr with h | h
        · rw [h]; rfl
        · grind
      have := abs_nonneg (α - (k : Rat))
      refine ⟨?_, by grind, fun _ => by grind⟩
      rw [hk1, abs_eq_ite]; split <;> grind
    · have g1 := DS.abs_sub_ge (a := α) (b := d)
      have g2 := DS.abs_sub_ge' (a := α) (b := d)
      refine ⟨?_, by grind, fun _ => by grind⟩
      rw [abs_eq_ite]; split <;> grind
  have hconv : (x.mant : Rat) + sg ds * d - (x'.mant : Rat) = sg ds * (d - (k : Rat)) := by
    rw [hk]; rcases hsg with hg | hg <;> rw [hg] <;> grind
  have hlohalf : ¬ (x'.frac = 0 ∧ 2 ≤ x'.bexp) → 1 / 2 * pw x.lsbExp = DS.loH x' := by
    intro hn; rw [loH_nonpow hn, hhi]; grind
  have hloq : (x'.frac = 0 ∧ 2 ≤ x'.bexp) → 1 / 4 * pw x.lsbExp = DS.loH x' := by
    intro hn; have := loH_pow hn; rw [hhi] at this; grind
  rw [hconv] at hfin
  by_cases hb1 : (ds || decide (x'.frac ≠ 0)) = true
  · simp only [hb1, ↓reduceIte]
    by_cases hb2 : (decide (α - (B : Rat) < c1) || decide (c2 < α - (B : Rat))) = true
    · simp only [hb2, ↓reduceIte]
      right
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hb2
      have hl : Rat.abs (α - (k : Rat)) ≤ 499999911 / 1000000000 := by
        rw [abs_eq_ite]
        rcases hb2 with hb2 | hb2 <;> rcases hkBr with hk | hk <;> rw [hk] at a1 a2 ⊢ <;> split <;> grind
      obtain ⟨g1, -, -⟩ := hdk _ Rat.le_refl hl
      have hnp : ¬ (x'.frac = 0 ∧ 2 ≤ x'.bexp) := by
        rintro ⟨n1, -⟩
        have hds : ds = true := by
          simp only [n1, ne_eq, not_true_eq_false, decide_false, Bool.or_false] at hb1; exact hb1
        have hα := hdown hds
        have hm1 : x'.mant ≤ x.mant := by
          rw [mant_normal (by omega), n1, mant_normal (by omega)]; omega
        have hm2 : (x'.mant : Rat) ≤ (x.mant : Rat) := by exact_mod_cast hm1
        rw [hds] at hk
        have : (k : Rat) ≤ 0 := by rw [hk]; unfold sg; simp only [↓reduceIte]; grind
        grind
      have g3 := DS.abs_sub_ge (a := d) (b := (k : Rat))
      have g4 := DS.abs_sub_ge' (a := d) (b := (k : Rat))
      obtain ⟨f1, f2⟩ := hfin (1 / 2) (hlohalf hnp) (by rcases hsg with hg | hg <;> rw [hg] <;> grind)
        (by rcases hsg with hg | hg <;> rw [hg] <;> grind)
      exact ⟨hnd, f1, f2, trivial⟩
    · left; simp only [hb2, Bool.false_eq_true, ↓reduceIte]
  · simp only [hb1, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true, ne_eq, Decidable.not_not] at hb1
    obtain ⟨hds, hf0⟩ := hb1
    by_cases hb2 : α - (B : Rat) < c3
    · simp only [hb2, decide_true, ↓reduceIte]
      right
      have hkB : (k : Rat) = B := by
        rcases hkBr with h | h
        · exact h
        · grind
      have hl : Rat.abs (α - (k : Rat)) ≤ 24999996 / 100000000 := by
        rw [hkB, abs_of_nonneg (by grind)]; grind
      obtain ⟨g1, g2, g5⟩ := hdk _ (by decide +kernel) hl
      have g5 := g5 hds
      have g4 := DS.abs_sub_ge' (a := d) (b := (k : Rat))
      have hsf : sg ds = -1 := by rw [hds]; rfl
      obtain ⟨f1, f2⟩ := hfin (1 / 4) (hloq ⟨hf0, by omega⟩) (by rw [hsf]; grind) (by rw [hsf]; grind)
      exact ⟨hnd, f1, f2, trivial⟩
    · left; simp only [hb2, decide_false, Bool.false_eq_true, ↓reduceIte]

end DStr
end PyLean.Binary64
