import PyLean.Binary64.StrtodAdjust

/-!
The correction loop of `_Py_dg_strtod` (dtoa.c:1744-2064) ends within a few passes and ends well.
From an approximation within 2048 ulps, one pass leaves an error of about one ulp, the next about
half an ulp, the next at most half an ulp, and then `step_le` applies.
-/

namespace PyLean.Binary64
open F64

namespace DStr
open Dt

/-- `srv` is within `c` ulps of `tdv`. -/
def Near (c : Rat) (x : F64) (T : Rat) : Prop := Rat.abs (x.toRat - T) ≤ c * pw x.lsbExp

/-- The range of `tdv` for each scale. -/
def TB (S : Nat) (T : Rat) : Prop := (S = 0 → pw (-860) ≤ T) ∧ (S = 106 → T < pw (-500)) ∧ 0 < T

/-- What keeps `srv` a double as `rv` moves down: a zero `srv` is already the answer, and a normal
`srv` under scaling stays normal, since `tdv` is not below `2 ** -1022` (or the error is already at
most half an ulp). -/
structure SInv (S : Nat) (x : F64) (T : Rat) : Prop where
  zero : x.isZero = true → T ≤ DS.hiH x
  dmin : S = 106 → pw (-1022) ≤ T ∨ x.toRat < pw (-1022) ∨ Rat.abs (x.toRat - T) ≤ DS.hiH x

theorem lsb_small_pos {x : F64} (hf : x.isFinite = true) (hs : x.sign = false) :
    4503599627370496 * pw x.lsbExp ≤ x.toRat + pw (-1000) := by
  have := lsb_le_abs hf
  rwa [abs_of_nonneg (toRat_nonneg hf hs)] at this

theorem near_XB {S : Nat} {rv x : F64} {T : Rat} (h : Sc S rv x) (ht : TB S T) (hn : Near 2048 x T) : XB S x := by
  have h1 := lsb_small_pos h.xf h.xs
  have a1 := DS.abs_sub_ge (a := x.toRat) (b := T)
  have a2 := DS.abs_sub_ge' (a := x.toRat) (b := T)
  have hp := pw_pos x.lsbExp
  unfold Near at hn
  constructor
  · intro hS
    have h2 := ht.1 hS
    have h3 : 1024 * pw (-870) = pw (-860) := by
      have := (pw_add (10 : Nat) (-870)).symm
      rw [pw_natCast] at this; exact this
    have h4 : pw (-1000) < pw (-870) := pw_lt (by omega)
    grind
  · intro hS
    have h2 := ht.2.1 hS
    have h3 : 1024 * pw (-500) ≤ pw (-400) := by
      have := (pw_add (10 : Nat) (-500)).symm
      rw [pw_natCast] at this
      rw [show (1024 : Rat) = ((2 ^ 10 : Nat) : Rat) from rfl, this]; exact pw_le (by omega)
    have h4 : pw (-1000) < pw (-500) := pw_lt (by omega)
    grind

/-- Rounding `q` moves it by at most half an ulp of the result. -/
theorem round_err {q : Rat} (h0 : 0 < q) (hz : (ofRat q).isZero = false) (hf : (ofRat q).isFinite = true) :
    Rat.abs ((ofRat q).toRat - q) ≤ DS.hiH (ofRat q) := by
  have hin := DS.ofRat_inI hf (sign_ofRat (Rat.le_of_lt h0)) hz rfl
  have hl := DS.loH_le_hiH (ofRat q)
  obtain ⟨i1, i2⟩ := hin
  rw [abs_eq_ite]
  split
  · rcases i2 with i2 | i2 <;> grind
  · rcases i1 with i1 | i1 <;> grind

/-- A step of a few thousand ulps from a normal double lands at most one binade lower. -/
theorem ulp_shrink {x : F64} {q : Rat} (hf : x.isFinite = true) (hs : x.sign = false)
    (hf' : (ofRat q).isFinite = true) (hq0 : 0 ≤ q) (h : x.toRat - 5000 * pw x.lsbExp ≤ q) :
    pw x.lsbExp ≤ 2 * pw (ofRat q).lsbExp := by
  rw [← pw_succ]
  apply pw_le
  rcases mant_canon x with hm | hm
  case inr => have := lsbExp_ge (ofRat q); omega
  apply Int.not_lt.1
  intro hlt
  have hp := pw_pos x.lsbExp
  have h1 : (4503599627370496 : Rat) ≤ (x.mant : Rat) := by exact_mod_cast hm
  have h2 := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt hp)
  rw [← DS.toRat_pos_eq hf hs] at h2
  have h3 : ((2 ^ 51 : Nat) : Rat) * pw x.lsbExp ≤ q := by
    have : ((2 ^ 51 : Nat) : Rat) = 2251799813685248 := rfl
    rw [this]; grind
  have h4 := ofRat_mono_rep hf' (rep_nat (by decide) (lsbExp_ge x)) h3
  rw [DS.toRat_pos_eq hf' (sign_ofRat hq0)] at h4
  have hl1 : pw (ofRat q).lsbExp ≤ pw (x.lsbExp - 2) := pw_le (by omega)
  have hl2 : pw x.lsbExp = 4 * pw (x.lsbExp - 2) := by
    rw [DS.pw_sub1 x.lsbExp, DS.pw_sub1 (x.lsbExp - 1), show x.lsbExp - 1 - 1 = x.lsbExp - 2 by omega]; grind
  have hm2 : ((ofRat q).mant : Rat) < ((2 ^ 53 : Nat) : Rat) := by exact_mod_cast mant_lt _
  have h5 := Rat.mul_lt_mul_of_pos_right hm2 (pw_pos (ofRat q).lsbExp)
  have h6 := Rat.mul_le_mul_of_nonneg_left hl1 (Rat.natCast_nonneg (a := 2 ^ 53))
  have c1 : ((2 ^ 53 : Nat) : Rat) = 9007199254740992 := rfl
  have c2 : ((2 ^ 51 : Nat) : Rat) = 2251799813685248 := rfl
  rw [c1] at h5 h6
  rw [c2] at h4
  grind

theorem hiH_mono {x y : F64} (hxf : x.isFinite = true) (hxs : x.sign = false) (hyf : y.isFinite = true)
    (hys : y.sign = false) (h : x.toRat ≤ y.toRat) : DS.hiH x ≤ DS.hiH y := by
  apply pw_le
  have : ¬ y.lsbExp < x.lsbExp := by
    intro hlt
    rcases mant_canon x with hm | hm
    · rw [DS.toRat_pos_eq hxf hxs, DS.toRat_pos_eq hyf hys] at h
      have h1 : ((2 ^ 52 : Nat) : Rat) ≤ (x.mant : Rat) := by exact_mod_cast hm
      have h2 := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt (pw_pos x.lsbExp))
      have h3 : (y.mant : Rat) < ((2 ^ 53 : Nat) : Rat) := by exact_mod_cast mant_lt y
      have h4 := Rat.mul_lt_mul_of_pos_right h3 (pw_pos y.lsbExp)
      rw [← pw_natCast, ← pw_add] at h2 h4
      have h5 : pw (((53 : Nat) : Int) + y.lsbExp) ≤ pw (((52 : Nat) : Int) + x.lsbExp) := pw_le (by omega)
      grind
    · have := lsbExp_ge y; omega
  omega

/-- What a pass that goes round again leaves: progress towards half an ulp, or the largest double
with `tdv` above it. -/
def Prog (S : Nat) (x : F64) (T : Rat) (x' : F64) : Prop :=
  SInv S x' T ∧ ((S = 0 ∧ x' = maxFinite ∧ x'.toRat < T) ∨
    (Near (1 + 1 / 1048576) x' T ∧
      (Near (1 + 1 / 1048576) x T → Near (1 / 2 + 1 / 1048576) x' T) ∧
      (Near (1 / 2 + 1 / 1048576) x T → Near (1 / 2) x' T)))

theorem near_half {x : F64} {T : Rat} : Near (1 / 2) x T ↔ Rat.abs (x.toRat - T) ≤ DS.hiH x := by
  unfold Near
  rw [show 1 / 2 * pw x.lsbExp = DS.hiH x by rw [← DS.hiH_eq]; grind]

theorem prog_half {S : Nat} {x x' : F64} {T : Rat} (hT : 0 < T) (h : Rat.abs (x'.toRat - T) ≤ DS.hiH x') : Prog S x T x' := by
  have hh := DS.hiH_eq x'
  have hp := hiH_pos x'
  refine ⟨⟨fun hz => ?_, fun _ => Or.inr (Or.inr h)⟩, Or.inr ⟨?_, fun _ => ?_, fun _ => near_half.2 h⟩⟩
  · rw [toRat_of_isZero hz] at h
    have := DS.abs_sub_ge' (a := (0 : Rat)) (b := T); grind
  · unfold Near; grind
  · unfold Near; grind

/-- One pass when the error is more than half an ulp: `ovfl`, the early stop, or progress. -/
theorem step_gt {S nd bcnd : Nat} {rv x : F64} {T v : Rat} {ds : Bool} {delta bs : Bigint} {odd : Bool}
    (h : Sc S rv x) (ht : TB S T) (hn : Near 2048 x T) (hi : SInv S x T) (ok : IntsOK x T ds delta bs)
    (hgt : DS.hiH x < Rat.abs (x.toRat - T)) (hv : Target nd bcnd T v) :
    Good S nd bcnd T v (stepRest nd S bcnd rv ds delta bs odd) ∨
    ∃ rv' x', stepRest nd S bcnd rv ds delta bs odd = .cont rv' bcnd ∧ Sc S rv' x' ∧ Prog S x T x' := by
  have hb := near_XB h ht hn
  have hT := ht.2.2
  have hp := pw_pos x.lsbExp
  have hh := DS.hiH_eq x
  have hX0 := toRat_nonneg h.xf h.xs
  have hz : x.isZero = false := by
    cases hc : x.isZero
    · rfl
    · have := hi.zero hc
      rw [toRat_of_isZero hc, abs_of_nonpos (by grind)] at hgt; grind
  have hXp := toRat_pos h.xf h.xs hz
  -- the error in ulps
  obtain ⟨d, hd⟩ : ∃ d : Rat, d * pw x.lsbExp = Rat.abs (x.toRat - T) :=
    ⟨_, Rat.div_mul_cancel (pw_ne x.lsbExp)⟩
  have hd1 : 1 / 2 < d := by
    refine Rat.lt_of_mul_lt_mul_right (c := pw x.lsbExp) ?_ (Rat.le_of_lt hp); grind
  have hd2 : d ≤ 2048 := by
    refine Rat.le_of_mul_le_mul_right (c := pw x.lsbExp) ?_ hp; rw [hd]; exact hn
  have hTd : T = x.toRat + sg ds * d * pw x.lsbExp := by
    rw [Rat.mul_assoc, hd]
    cases hds : ds
    · have : ¬ x.toRat < T := fun hc => by rw [ok.sg.2 hc] at hds; exact absurd hds (by decide)
      rw [abs_of_nonneg (by grind)]; unfold sg; simp only [Bool.false_eq_true, ↓reduceIte]; grind
    · have := ok.sg.1 hds
      rw [abs_of_nonpos (by grind)]; unfold sg; simp only [↓reduceIte]; grind
  -- the pass is `adjustStep`
  have hred : stepRest nd S bcnd rv ds delta bs odd = adjustStep rv S nd bcnd ds delta bs := by
    have hc := ok.cmp_h.2.2.2 hgt
    unfold stepRest
    have c1 : ¬ cmp delta bs ≤ 0 := by omega
    have c2 : ¬ cmp delta bs < 0 := by omega
    have c3 : (cmp delta bs == 0) = false := by simp; omega
    simp only [c1, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, c2, c3]
  obtain ⟨a, α, ha, hal, hadj⟩ := alpha_spec (nd := nd) (bcnd := bcnd) h ok hT hd hd1 (by grind)
  rw [hred, hadj]
  have hα1 : 1 / 2 ≤ α := by rcases hal with h | h | h <;> grind
  have hdα : (α = 1 ∧ d ≤ 1 + 1 / 2147483648) ∨ Rat.abs (α - d) ≤ 1 / 2147483648 := by
    rcases hal with h | h | h
    · exact Or.inl ⟨h.1, h.2.2⟩
    · exact Or.inr h.2.2.2.2
    · exact Or.inr h.2
  have hα2 : α ≤ 5000 := by
    rcases hdα with h | h
    · grind
    · have := DS.abs_sub_ge (a := α) (b := d); grind
  have hdown : ds = true → 1 ≤ α := by
    intro hds; rcases hal with h | h | h
    · grind
    · rw [hds] at h; exact absurd h.1 (by decide)
    · grind
  have hsg : (ds = true ∧ sg ds = 1) ∨ (ds = false ∧ sg ds = -1) := by
    cases ds
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  -- the exact step goes to `x ± ulp` or within `2 ** -31` ulps of `tdv`
  have hstep : (α = 1 ∧ d ≤ 1 + 1 / 2147483648 ∧ (ds = true ∨ ¬ (x.frac = 0 ∧ 2 ≤ x.bexp))) ∨
      Rat.abs (x.toRat + sg ds * α * pw x.lsbExp - T) ≤ 1 / 2147483648 * pw x.lsbExp := by
    have conv : Rat.abs (α - d) ≤ 1 / 2147483648 →
        Rat.abs (x.toRat + sg ds * α * pw x.lsbExp - T) ≤ 1 / 2147483648 * pw x.lsbExp := by
      intro h3
      have e : x.toRat + sg ds * α * pw x.lsbExp - T = sg ds * (α - d) * pw x.lsbExp := by rw [hTd]; grind
      rw [e, abs_mul_pos _ hp]
      refine Rat.mul_le_mul_of_nonneg_right ?_ (Rat.le_of_lt hp)
      rcases hsg with ⟨-, hg⟩ | ⟨-, hg⟩ <;> rw [hg]
      · rwa [Rat.one_mul]
      · rwa [show -1 * (α - d) = -(α - d) by grind, abs_neg]
    rcases hal with h3 | h3 | h3
    · left
      refine ⟨h3.1, h3.2.2, ?_⟩
      rcases h3.2.1 with h4 | h4
      · exact Or.inl h4
      · exact Or.inr (h.nonpow h4)
    · exact Or.inr (conv h3.2.2.2.2)
    · exact Or.inr (conv h3.2)
  -- progress when the new double is the rounded exact step
  have prog : ∀ (_ : Fits S (x.toRat + sg ds * α * pw x.lsbExp)) (_ : S = 0 ∨ 1 ≤ x.bexp),
      Sc S (if (x.toRat + sg ds * α * pw x.lsbExp) * pw S = 0 then zero false else
        ofRat ((x.toRat + sg ds * α * pw x.lsbExp) * pw S)) (ofRat (x.toRat + sg ds * α * pw x.lsbExp)) →
      Prog S x T (ofRat (x.toRat + sg ds * α * pw x.lsbExp)) := by
    intro hfit hnorm hsc
    have hf' := hsc.xf
    have hs' := hsc.xs
    rcases hstep with ⟨e1, e2, e3⟩ | hcl
    · -- a whole ulp, landing within half an ulp
      apply prog_half hT
      rw [e1, Rat.mul_one] at hf' hs' ⊢
      rcases hsg with ⟨hds, hg⟩ | ⟨hds, hg⟩
      · rw [hg, Rat.one_mul] at hf' hs' ⊢
        have hlim : x.toRat + pw x.lsbExp < overflowLimit := by
          have := (ofRat_isFinite _).1 hf'
          rwa [abs_of_nonneg (by grind)] at this
        obtain ⟨g1, g2, g3, -, -⟩ := succ_facts h.xf h.xs hlim
        have hm : DS.hiH x ≤ DS.hiH (ofRat (x.toRat + pw x.lsbExp)) := pw_le (by omega)
        refine Rat.le_trans ?_ hm
        rw [g2, hTd, hg, abs_eq_ite]
        have k1 := Rat.mul_lt_mul_of_pos_right hd1 hp
        have k2 := Rat.mul_le_mul_of_nonneg_right e2 (Rat.le_of_lt hp)
        split <;> grind
      · have hnp := e3.resolve_left (by rw [hds]; decide)
        obtain ⟨p1, p2, p3, p4, p5⟩ := pred_facts h.xf h.xs hz hnp
        have e : x.toRat + sg ds * pw x.lsbExp = x.toRat - pw x.lsbExp := by rw [hg]; grind
        rw [e]
        have hm : DS.hiH (ofRat (x.toRat - pw x.lsbExp)) = DS.hiH x := by unfold DS.hiH; rw [p4]
        rw [p3, hm, hTd, hg, abs_eq_ite]
        have k1 := Rat.mul_lt_mul_of_pos_right hd1 hp
        have k2 := Rat.mul_le_mul_of_nonneg_right e2 (Rat.le_of_lt hp)
        split <;> grind
    · -- the exact step is `tdv` up to `2 ** -31` ulps
      have k5 := Rat.mul_le_mul_of_nonneg_right hα2 (Rat.le_of_lt hp)
      have k6 := Rat.mul_le_mul_of_nonneg_right hα1 (Rat.le_of_lt hp)
      have hq1 : x.toRat - 5000 * pw x.lsbExp ≤ x.toRat + sg ds * α * pw x.lsbExp := by
        rcases hsg with ⟨-, hg⟩ | ⟨-, hg⟩ <;> rw [hg] <;> grind
      have hq0 := hfit.nonneg
      have hsh := ulp_shrink h.xf h.xs hf' hq0 hq1
      have hqpos : pw (-1023) ≤ x.toRat + sg ds * α * pw x.lsbExp := by
        rcases hfit with ⟨-, h3, -⟩ | ⟨h106, -, h3⟩
        · exact Rat.le_trans (pw_le (by omega)) h3
        · have hx1 : 1 ≤ x.bexp := by rcases hnorm with h | h; omega; exact h
          have h4 : pw (-1022) = 2 * pw (-1023) := by rw [← pw_succ]; exact congrArg pw (by decide)
          have h5 := pw_le (show (-1077 : Int) ≤ -1023 by omega)
          rcases h3 with h3 | ⟨N, hN, h3⟩
          · grind
          · -- also a multiple of the least double: use `tdv` instead
            have hX := val_ge_of_bexp h.xf h.xs hx1
            have hX2 : pw (-1022) ≤ x.toRat := Rat.le_trans (pw_le (by omega)) hX
            have hT2 : pw (-1022) ≤ T := by
              rcases hi.dmin h106 with h | h | h
              · exact h
              · exact absurd hX2 (Rat.not_le.2 h)
              · exact absurd h (Rat.not_le.2 hgt)
            have a1 := DS.abs_sub_ge' (a := x.toRat + sg ds * α * pw x.lsbExp) (b := T)
            have hls := lsb_small_pos h.xf h.xs
            have h1 : (4503599627370496 : Rat) ≤ (x.mant : Rat) := by exact_mod_cast mant_ge hx1
            have h2 := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt hp)
            rw [← DS.toRat_pos_eq h.xf h.xs] at h2
            grind
      have hq' : 0 < x.toRat + sg ds * α * pw x.lsbExp := DS.lt_le (pw_pos _) hqpos
      have hz' : (ofRat (x.toRat + sg ds * α * pw x.lsbExp)).isZero = false :=
        not_zero_of_pos (DS.lt_le (pw_pos _) (ofRat_mono_rep hf' (rep_pw (by omega)) hqpos))
      have hre := round_err hq' hz' hf'
      have hhx := DS.hiH_eq (ofRat (x.toRat + sg ds * α * pw x.lsbExp))
      have hnear := ofRat_nearest_rep _ hf' (DS.rep_down h.xf h.xs hz).1
      generalize hq : x.toRat + sg ds * α * pw x.lsbExp = q at *
      generalize ofRat q = x' at *
      have b1 := DS.abs_sub_ge (a := q) (b := T)
      have b2 := DS.abs_sub_ge' (a := q) (b := T)
      have b3 := DS.abs_sub_ge (a := x'.toRat) (b := q)
      have b4 := DS.abs_sub_ge' (a := x'.toRat) (b := q)
      have hp' := hiH_pos x'
      refine ⟨⟨fun hc => by rw [hc] at hz'; exact absurd hz' (by decide), fun h106 => ?_⟩, Or.inr ⟨?_, fun _ => ?_, fun h3 => ?_⟩⟩
      · have hx1 : 1 ≤ x.bexp := by rcases hnorm with h | h; omega; exact h
        have hX2 : pw (-1022) ≤ x.toRat := Rat.le_trans (pw_le (by omega)) (val_ge_of_bexp h.xf h.xs hx1)
        rcases hi.dmin h106 with h | h | h
        · exact Or.inl h
        · exact absurd hX2 (Rat.not_le.2 h)
        · exact absurd h (Rat.not_le.2 hgt)
      · unfold Near; rw [abs_eq_ite]; split <;> grind
      · unfold Near; rw [abs_eq_ite]; split <;> grind
      · -- already near half an ulp: then `x` is a power of two and the step is to its predecessor
        have hd3 : d ≤ 1 / 2 + 1 / 1048576 := by
          refine Rat.le_of_mul_le_mul_right (c := pw x.lsbExp) ?_ hp; rw [hd]; exact h3
        rcases hal with ⟨g1, g2, g3⟩ | ⟨g1, g2, g3, g4, g5⟩ | ⟨g1, g2⟩
        · -- `α = 1` and yet close to `d`: impossible
          exfalso
          have hx : q - T = sg ds * (1 - d) * pw x.lsbExp := by rw [← hq, hTd, g1]; grind
          have k1 := Rat.mul_le_mul_of_nonneg_right hd3 (Rat.le_of_lt hp)
          rw [hx] at b1 b2 hcl
          rcases hsg with ⟨-, hg⟩ | ⟨-, hg⟩ <;> rw [hg] at b1 b2 <;> grind
        · rcases h.pow g2 hz with ⟨k1, k2, k3⟩ | ⟨k0, k1, -⟩
          · by_cases hbx : 2 ≤ x.bexp
            · have hlo := loH_pow ⟨k2, hbx⟩
              rw [show x.toRat - 2 * DS.loH x = x.toRat - DS.hiH x by rw [hlo]] at hnear
              have hsf : sg ds = -1 := by rw [g1]; rfl
              have g6 := DS.abs_sub_ge (a := α) (b := d)
              have g7 := Rat.mul_le_mul_of_nonneg_right (show α ≤ 1 / 2 + 1 / 500000 by grind) (Rat.le_of_lt hp)
              have hq2 : q = x.toRat - α * pw x.lsbExp := by rw [← hq, hsf]; grind
              have hq3 : Rat.abs (q - (x.toRat - DS.hiH x)) ≤ 1 / 500000 * pw x.lsbExp := by
                rw [hq2, abs_eq_ite]; split <;> grind
              have b5 := DS.abs_sub_ge (a := q) (b := x'.toRat)
              have b6 := DS.abs_sub_ge' (a := q) (b := x'.toRat)
              rw [near_half, abs_eq_ite]; split <;> grind
            · -- `x = 2 ** -1022` and `tdv` is not below it
              exfalso
              have hx1 : x.bexp = 1 := by omega
              have h106 : S = 106 := by
                rcases h.cases with rfl | rfl
                · have := h.bexp0; omega
                · rfl
              have hxv : x.toRat = pw (-1022) := by
                rw [DS.toRat_pos_eq h.xf h.xs, mant_normal k1, k2, lsb_sub (by omega), Nat.add_zero,
                  ← pw_natCast, ← pw_add]; exact congrArg pw (by decide)
              rcases hi.dmin h106 with h | h | h
              · rw [hTd, g1] at h
                have : sg false = -1 := rfl
                rw [this] at h
                have := Rat.mul_lt_mul_of_pos_right hd1 hp
                grind
              · rw [hxv] at h; exact absurd h (by grind)
              · exact absurd h (Rat.not_le.2 hgt)
          · rcases hnorm with h | h <;> omega
        · exfalso
          have := DS.abs_sub_ge (a := α) (b := d); grind
  -- the normal range for `T'` in the scaled case
  rcases h.cases with rfl | rfl
  · -- no scaling
    obtain rfl := h.eq0
    have hbx := h.bexp0
    have hbx2 := bexp_of_fin h.xf
    have hlow : pw (-900) ≤ rv.toRat + sg ds * α * pw rv.lsbExp := by
      have h1 := lsb_small_pos h.xf h.xs
      have h2 := hb.1 rfl
      have h3 : 2 * pw (-900) ≤ pw (-870) := by rw [← pw_succ]; exact pw_le (by omega)
      have h4 : pw (-1000) < pw (-900) := pw_lt (by omega)
      have k5 := Rat.mul_le_mul_of_nonneg_right hα2 (Rat.le_of_lt hp)
      have k6 := Rat.mul_le_mul_of_nonneg_right hα1 (Rat.le_of_lt hp)
      rcases hsg with ⟨-, hg⟩ | ⟨-, hg⟩ <;> rw [hg] <;> grind
    -- finish once the sum is in range
    have fin : rv.toRat + sg ds * α * pw rv.lsbExp < overflowLimit →
        adjustCore rv 0 nd bcnd ds a (if ds then a else a.neg) =
          finishUp 0 nd bcnd ds (ofRat (rv.toRat + sg ds * α * pw rv.lsbExp)) (rv.bexp * 2 ^ 20) a →
        Good 0 nd bcnd T v (adjustCore rv 0 nd bcnd ds a (if ds then a else a.neg)) ∨
        ∃ rv' x', adjustCore rv 0 nd bcnd ds a (if ds then a else a.neg) = .cont rv' bcnd ∧ Sc 0 rv' x' ∧
          Prog 0 rv T x' := by
      intro hlt he
      have hfit := fits0 hlow hlt
      have hsc := ofRat_sc hfit
      have hsc0 := hsc
      rw [show ((0 : Nat) : Int) = 0 from rfl, pw_zero, Rat.mul_one, ofRat_zero_false] at hsc
      rw [he]
      rcases finishUp_ok (nd := nd) (bcnd := bcnd) h ha hα1 hα2 hd1 hdown hdα hTd hsc with hc | ⟨c1, c2, c3, c4⟩
      · right; exact ⟨_, _, hc, hsc, prog hfit (Or.inl rfl) hsc0⟩
      · left
        rw [c4]
        have hvT : v = T := by
          rcases hv with h | h
          · exact h.2
          · omega
        exact ⟨c2, Or.inl ⟨c1, Or.inl (by rw [hvT, c3]; exact hsc)⟩⟩
    by_cases htop : rv.bexp = 2046
    · obtain ⟨t1, t2⟩ := core_top (nd := nd) (bcnd := bcnd) h htop ha hα1
        (Rat.le_trans hα2 (by decide +kernel)) (Or.inr hα2)
      by_cases hlt : rv.toRat + sg ds * α * pw rv.lsbExp < overflowLimit
      · exact fin hlt (t2 hlt).2
      · have hge := Rat.not_lt.1 hlt
        have hXl := abs_toRat_lt h.xf
        rw [abs_of_nonneg hX0] at hXl
        have hds : ds = true := by
          rcases hsg with ⟨h1, -⟩ | ⟨-, hg⟩
          · exact h1
          · rw [hg] at hge
            have k6 := Rat.mul_le_mul_of_nonneg_right hα1 (Rat.le_of_lt hp); grind
        have hsgt : sg ds = 1 := by rw [hds]; rfl
        obtain ⟨m1, m2, m3, m4, m5, m6, m7, -, -⟩ := maxFinite_facts
        rw [t1 hge]
        by_cases hm : rv = maxFinite
        · left
          simp only [hm, ↓reduceIte]
          show overflowLimit < T
          rw [← m7, ← hm, hTd, hsgt]
          have := Rat.mul_lt_mul_of_pos_right hd1 hp; grind
        · right
          simp only [hm, ↓reduceIte]
          have hmsc : Sc 0 maxFinite maxFinite :=
            ⟨m1, m2, m1, m2, by rw [show ((0 : Nat) : Int) = 0 from rfl, pw_zero, Rat.mul_one],
              Or.inl ⟨rfl, by decide +kernel⟩⟩
          refine ⟨_, _, rfl, hmsc, ⟨fun hc => by rw [m3] at hc; exact absurd hc (by decide), fun hc => by omega⟩,
            Or.inl ⟨rfl, rfl, ?_⟩⟩
          rcases hstep with ⟨e1, -, -⟩ | hcl
          · exfalso
            rw [hsgt, e1, Rat.one_mul, Rat.one_mul] at hge
            obtain ⟨n1, n2, -⟩ := top_of_succ h.xf h.xs hge
            apply hm
            refine toRat_inj h.xf m1 hz ?_
            rw [DS.toRat_pos_eq h.xf h.xs, DS.toRat_pos_eq m1 m2, n1, n2, m4, m5]
          · have b1 := DS.abs_sub_ge (a := rv.toRat + sg ds * α * pw rv.lsbExp) (b := T)
            have hl : rv.lsbExp = 971 := by rw [lsb_normal (by omega), htop]; rfl
            have hhm : DS.hiH maxFinite = pw 970 := by unfold DS.hiH; rw [m5]; rfl
            have h71 : pw 971 = 2 * pw 970 := by rw [← pw_succ]; exact congrArg pw (by decide)
            have h70 := pw_pos 970
            rw [hl, h71] at hcl
            grind
    · obtain ⟨s1, s2⟩ := core_plain (nd := nd) (bcnd := bcnd) h hb (by omega) ha hα1 hα2 (fits0 hlow (by
        have h1 := val_lt_of_bexp h.xf h.xs (k := 2046) (by omega)
        have h1 : rv.toRat < pw 1023 := h1
        have k5 := Rat.mul_le_mul_of_nonneg_right hα2 (Rat.le_of_lt hp)
        have k6 := Rat.mul_le_mul_of_nonneg_right hα1 (Rat.le_of_lt hp)
        have k7 : 5000 * pw rv.lsbExp ≤ 5000 * pw 970 :=
          Rat.mul_le_mul_of_nonneg_left (pw_le (by rw [lsb_normal (by omega)]; omega)) (by decide +kernel)
        have k8 : pw 1023 + 5000 * pw 970 < overflowLimit := by decide +kernel
        rcases hsg with ⟨-, hg⟩ | ⟨-, hg⟩ <;> rw [hg] <;> grind))
      refine fin ?_ s2
      have := abs_toRat_lt s1.xf
      have h5 := (ofRat_isFinite _).1 s1.xf
      rwa [abs_of_nonneg (Rat.le_trans (Rat.le_of_lt (pw_pos _)) hlow)] at h5
  · right
    by_cases hx : 1 ≤ x.bexp
    · -- `srv` normal
      have hX2 : pw (-1022) ≤ x.toRat := Rat.le_trans (pw_le (by omega)) (val_ge_of_bexp h.xf h.xs hx)
      have hT2 : pw (-1022) ≤ T := by
        rcases hi.dmin rfl with h | h | h
        · exact h
        · exact absurd hX2 (Rat.not_le.2 h)
        · exact absurd h (Rat.not_le.2 hgt)
      have hfit : Fits 106 (x.toRat + sg ds * α * pw x.lsbExp) := by
        rcases hstep with ⟨e1, e2, e3⟩ | hcl
        · rw [e1]
          rcases hsg with ⟨hds, hg⟩ | ⟨hds, hg⟩
          · rw [hg, Rat.one_mul, Rat.one_mul]; exact fits_up h hb (by omega)
          · have hnp := e3.resolve_left (by rw [hds]; decide)
            rw [hg, show x.toRat + -1 * 1 * pw x.lsbExp = x.toRat - pw x.lsbExp by grind]
            exact fits_dn h hb hz hnp
        · have b1 := DS.abs_sub_ge (a := x.toRat + sg ds * α * pw x.lsbExp) (b := T)
          have b2 := DS.abs_sub_ge' (a := x.toRat + sg ds * α * pw x.lsbExp) (b := T)
          have h1 := ht.2.1 rfl
          have h2 := lsb_XB h hb
          have h3 : pw (-452) + pw (-500) < pw (-301) := by decide +kernel
          refine Or.inr ⟨rfl, by grind, Or.inl ?_⟩
          by_cases hl : x.lsbExp ≤ -1047
          · have : pw x.lsbExp ≤ pw (-1047) := pw_le hl
            have h30 : pw (-1047) = 1073741824 * pw (-1077) := by
              rw [show (1073741824 : Rat) = ((2 ^ 30 : Nat) : Rat) from rfl, ← pw_natCast, ← pw_add]
              exact congrArg pw (by decide)
            grind
          · have h1 : (4503599627370496 : Rat) ≤ (x.mant : Rat) := by exact_mod_cast mant_ge hx
            have h2 := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt hp)
            rw [← DS.toRat_pos_eq h.xf h.xs] at h2
            have h5 : pw (-1046) ≤ pw x.lsbExp := pw_le (by omega)
            have h6 : pw (-1022) = 16777216 * pw (-1046) := by
              rw [show (16777216 : Rat) = ((2 ^ 24 : Nat) : Rat) from rfl, ← pw_natCast, ← pw_add]
              exact congrArg pw (by decide)
            have k5 := Rat.mul_le_mul_of_nonneg_right hα2 (Rat.le_of_lt hp)
            have k6 := Rat.mul_le_mul_of_nonneg_right hα1 (Rat.le_of_lt hp)
            have := pw_pos (-1077)
            have := pw_pos (-1046)
            rcases hsg with ⟨-, hg⟩ | ⟨-, hg⟩ <;> rw [hg] <;> grind
      obtain ⟨rv', r1, r2⟩ := core_scaled (nd := nd) (bcnd := bcnd) (d := ds) h hx ha hα1 hα2 hfit
      exact ⟨rv', _, r1, r2, prog hfit (Or.inr hx) (ofRat_sc hfit)⟩
    · -- `srv` subnormal: a whole number of ulps
      have hx0 : x.bexp = 0 := by omega
      have hl := lsb_sub (x := x) (by omega)
      obtain ⟨k, k1, k2, k3⟩ := core_sub (nd := nd) (bcnd := bcnd) (d := ds) h hx0 hz ha hα1 hα2
      have hkr : (1 : Rat) ≤ (k : Rat) := by exact_mod_cast k1
      have hdd : -(1 + 1 / 2147483648) ≤ (k : Rat) - d ∧ (k : Rat) - d ≤ 1 / 2147483648 ∨
          ((k : Rat) = 1 ∧ d ≤ 1 + 1 / 2147483648) := by
        have hk1 : ((1 : Nat) : Rat) = 1 := rfl
        rcases k2 with ⟨q1, q2⟩ | ⟨q1, q2⟩
        · rcases hdα with ⟨g1, g2⟩ | g
          · right; rw [g1] at q1; exact ⟨by grind, g2⟩
          · have := DS.abs_sub_ge (a := α) (b := d); have := DS.abs_sub_ge' (a := α) (b := d)
            left; constructor <;> grind
        · right; subst q1
          rcases hdα with ⟨g1, g2⟩ | g
          · exact ⟨hk1, g2⟩
          · have := DS.abs_sub_ge' (a := α) (b := d); exact ⟨hk1, by grind⟩
      have hXv := DS.toRat_pos_eq h.xf h.xs
      have hkm : ds = true ∨ k ≤ x.mant := by
        rcases hsg with ⟨hds, -⟩ | ⟨hds, hg⟩
        · exact Or.inl hds
        · right
          have hdm : d < (x.mant : Rat) := by
            refine Rat.lt_of_mul_lt_mul_right (c := pw x.lsbExp) ?_ (Rat.le_of_lt hp)
            rw [← hXv]; rw [hTd, hg] at hT; grind
          have hm1 : (1 : Rat) ≤ (x.mant : Rat) := by exact_mod_cast mant_pos_of_not_zero hz
          have : (k : Rat) < ((x.mant + 1 : Nat) : Rat) := by rw [cast_succ]; rcases hdd with h | h <;> grind
          have : k < x.mant + 1 := by exact_mod_cast this
          omega
      obtain ⟨rv', r1, r2⟩ := k3 hkm
      refine ⟨rv', _, r1, r2, ?_⟩
      -- the new `srv` is exact
      have hk5 : (k : Rat) ≤ 5000 := by
        rcases k2 with h | ⟨h, -⟩
        · grind
        · rw [h]; decide +kernel
      have hkn : k ≤ 5000 := by
        have : (k : Rat) ≤ ((5000 : Nat) : Rat) := hk5
        exact_mod_cast this
      have hxl := frac_lt x
      have hmm := mant_sub hx0
      obtain ⟨N, hN, hNv⟩ : ∃ N : Nat, N ≤ 2 ^ 53 ∧ x.toRat + sg ds * (k : Rat) * pw x.lsbExp = (N : Rat) * pw (-1074) := by
        rw [hXv, hl]
        rcases hsg with ⟨hds, hg⟩ | ⟨hds, hg⟩ <;> rw [hg]
        · exact ⟨x.mant + k, by omega, by rw [Rat.natCast_add]; grind⟩
        · have hkm := hkm.resolve_left (by rw [hds]; decide)
          refine ⟨x.mant - k, by omega, ?_⟩
          have : ((x.mant - k : Nat) : Rat) + (k : Rat) = (x.mant : Rat) := by
            rw [← Rat.natCast_add]; congr 1; omega
          grind
      have hval : (ofRat (x.toRat + sg ds * (k : Rat) * pw x.lsbExp)).toRat = x.toRat + sg ds * (k : Rat) * pw x.lsbExp := by
        have hf := (ofRat_isFinite _).1 r2.xf
        rw [hNv] at hf ⊢
        exact ofRat_exact (rep_nat hN (by omega)) hf
      have hf' := r2.xf
      have hs' := r2.xs
      generalize ofRat (x.toRat + sg ds * (k : Rat) * pw x.lsbExp) = x' at *
      have hul : pw x.lsbExp ≤ pw x'.lsbExp := pw_le (by rw [hl]; exact lsbExp_ge x')
      have hh' := DS.hiH_eq x'
      have hdiff : x'.toRat - T = sg ds * ((k : Rat) - d) * pw x.lsbExp := by rw [hval, hTd]; grind
      have m1 := Rat.mul_lt_mul_of_pos_right hd1 hp
      rcases hdd with ⟨q1, q2⟩ | ⟨q1, q2⟩
      · have n1 := Rat.mul_le_mul_of_nonneg_right q1 (Rat.le_of_lt hp)
        have n2 := Rat.mul_le_mul_of_nonneg_right q2 (Rat.le_of_lt hp)
        have hnear : Near (1 + 1 / 1048576) x' T := by
          unfold Near; rw [hdiff, abs_eq_ite]
          rcases hsg with ⟨-, hg⟩ | ⟨-, hg⟩ <;> rw [hg] <;> split <;> grind
        -- from about one ulp a whole step is at most half an ulp off
        have hclose : Near (1 + 1 / 1048576) x T → Near (1 / 2) x' T := by
          intro h3
          have hd3 : d ≤ 1 + 1 / 1048576 := by
            refine Rat.le_of_mul_le_mul_right (c := pw x.lsbExp) ?_ hp; rw [hd]; exact h3
          have n3 := Rat.mul_le_mul_of_nonneg_right hd3 (Rat.le_of_lt hp)
          have n4 := Rat.mul_le_mul_of_nonneg_right hkr (Rat.le_of_lt hp)
          unfold Near; rw [hdiff, abs_eq_ite]
          rcases hsg with ⟨-, hg⟩ | ⟨-, hg⟩ <;> rw [hg] <;> split <;> grind
        refine ⟨⟨fun hc => ?_, fun _ => ?_⟩, Or.inr ⟨hnear, fun h3 => ?_, fun h3 => hclose ?_⟩⟩
        · -- a zero `srv` leaves `tdv` below half an ulp
          have hx'0 := toRat_of_isZero hc
          have hds : sg ds = -1 := by
            rcases hsg with ⟨-, hg⟩ | ⟨-, hg⟩
            · exfalso; rw [hx'0, hg] at hval
              have := Rat.mul_le_mul_of_nonneg_right hkr (Rat.le_of_lt hp); grind
            · exact hg
          rw [hx'0, hds] at hdiff
          grind
        · by_cases hc : x'.toRat < pw (-1022)
          · exact Or.inr (Or.inl hc)
          · have hc := Rat.not_lt.1 hc
            have hXlt : x.toRat < pw (-1022) := val_lt_of_bexp h.xf h.xs (k := 1) (by omega)
            have hds : sg ds = 1 := by
              rcases hsg with ⟨-, hg⟩ | ⟨-, hg⟩
              · exact hg
              · exfalso; rw [hg] at hval
                have := Rat.mul_le_mul_of_nonneg_right hkr (Rat.le_of_lt hp); grind
            rw [hds, Rat.one_mul] at hdiff
            by_cases hT2 : pw (-1022) ≤ T
            · exact Or.inl hT2
            · right; right
              have hT2 := Rat.not_le.1 hT2
              rw [abs_of_nonneg (by grind)]; grind
        · have := hclose h3; unfold Near at this ⊢; grind
        · unfold Near at h3 ⊢; grind
      · -- exactly one ulp
        apply prog_half hT
        have n2 := Rat.mul_le_mul_of_nonneg_right q2 (Rat.le_of_lt hp)
        rw [hdiff, q1, abs_eq_ite]
        rcases hsg with ⟨-, hg⟩ | ⟨-, hg⟩ <;> rw [hg] <;> split <;> grind

end DStr
end PyLean.Binary64
