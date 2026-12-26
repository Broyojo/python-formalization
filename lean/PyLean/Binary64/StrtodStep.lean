import PyLean.Binary64.StrtodScale

/-!
One pass of the correction loop of `_Py_dg_strtod` (dtoa.c:1744-2063), up to `ratio`: the
Bigints `delta` and `bs` compare `|tdv - srv|` with half an ulp exactly, and every exit taken
when the error is at most half an ulp returns the correctly rounded value.
-/

namespace PyLean.Binary64
open F64

namespace DStr
open Dt

/-! ## Neighbours of a double -/

theorem ofRat_inf {q : Rat} (h : overflowLimit ≤ q) : ofRat q = F64.inf false := by
  have hq : 0 < q := DS.lt_le overflowLimit_pos h
  have hi : (ofRat q).isInf = true := (ofRat_isInf q).2 (by rw [abs_of_nonneg (Rat.le_of_lt hq)]; exact h)
  rw [eq_inf_of_isInf hi, sign_ofRat (Rat.le_of_lt hq)]

theorem even_iff {m : Nat} : (m % 2 == 0) = true ↔ m % 2 = 0 := by simp

theorem hiH_pos (x : F64) : 0 < DS.hiH x := pw_pos _

theorem round_hi {x : F64} (hf : x.isFinite = true) (hs : x.sign = false) {v : Rat} (h0 : x.toRat ≤ v)
    (h : v < x.toRat + DS.hiH x ∨ (v = x.toRat + DS.hiH x ∧ x.mant % 2 = 0)) : ofRat v = x := by
  cases hz : x.isZero
  · apply DS.inI_ofRat hf hs hz
    refine ⟨Or.inl ?_, ?_⟩
    · have := DS.loH_pos x; grind
    · rcases h with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h.1, even_iff.2 h.2⟩
  · have hx := toRat_of_isZero hz
    have hb := (isZero_eq x).1 hz
    have hh : DS.hiH x = pw (-1075) := by unfold DS.hiH; rw [lsb_sub (by omega)]; rfl
    rw [hx] at h0 h
    rw [hh, Rat.zero_add] at h
    have hv : v ≤ pw (-1075) := by rcases h with h | h; exact Rat.le_of_lt h; rw [h.1]; exact Rat.le_refl
    have hxz : x = zero false := by rw [eq_zero_of_isZero hz, hs]
    by_cases hv0 : v = 0
    · rw [hv0, ofRat_zero, hxz]
    · have hvp : 0 < v := by grind
      have hlim : pw (-1075) < overflowLimit := lt_trans' (pw_lt (by omega)) pw1023_lt_limit
      have f : (ofRat v).isFinite = true := by
        rw [ofRat_isFinite, abs_of_nonneg h0]; exact DS.lt_le' hv hlim
      have s := sign_ofRat h0
      have hz : (ofRat v).isZero = true := by
        cases hc : (ofRat v).isZero
        · exfalso
          have hin := DS.ofRat_inI f s hc rfl
          have hpos := toRat_pos f s hc
          have hrep : pw (-1074) ≤ (ofRat v).toRat := by
            rw [DS.toRat_pos_eq f s]
            have h1 : (1 : Rat) ≤ ((ofRat v).mant : Rat) := by exact_mod_cast mant_pos_of_not_zero hc
            have h2 := DS.mul_le_mul' h1 (pw_le (lsbExp_ge (ofRat v))) (Rat.le_of_lt (pw_pos _)) (by grind)
            rwa [Rat.one_mul] at h2
          have hn := ofRat_nearest_rep v f rep_zero
          have h1 := pw_succ (-1075)
          have h1 : pw (-1074) = 2 * pw (-1075) := h1
          have h2 := DS.abs_sub_ge' (a := v) (b := (ofRat v).toRat)
          rw [show v - 0 = v by grind, abs_of_nonneg h0] at hn
          -- only the exact tie is left, and then the result would have to be even
          have he : v = pw (-1075) ∧ (ofRat v).toRat = pw (-1074) := by constructor <;> grind
          obtain ⟨hm, -⟩ := of_val f s (N := 1) (e := -1074) (by decide) (Or.inr rfl) (by omega)
            (by rw [he.2]; simp [Rat.one_mul])
          have ht := ofRat_tie v f (y := zero false) (zero_isFinite _) (by
            rw [he.2, zero_toRat, he.1, show pw (-1075) - 0 = pw (-1075) by grind,
              abs_of_nonneg (Rat.le_of_lt (pw_pos _)), abs_of_nonpos (by grind)]; grind) (by
            rw [zero_toRat, he.2]; exact Ne.symm (pw_ne _))
          omega
        · rfl
      rw [eq_zero_of_isZero hz, s, hxz]

/-- The double after `x` is `x + ulp x`. -/
theorem succ_facts {x : F64} (hf : x.isFinite = true) (hs : x.sign = false)
    (hlim : x.toRat + pw x.lsbExp < overflowLimit) :
    (ofRat (x.toRat + pw x.lsbExp)).isFinite = true ∧
    (ofRat (x.toRat + pw x.lsbExp)).toRat = x.toRat + pw x.lsbExp ∧
    x.lsbExp ≤ (ofRat (x.toRat + pw x.lsbExp)).lsbExp ∧
    DS.hiH x ≤ DS.loH (ofRat (x.toRat + pw x.lsbExp)) ∧
    (x.mant % 2 = 1 → (ofRat (x.toRat + pw x.lsbExp)).mant % 2 = 0) := by
  have h0 := toRat_nonneg hf hs
  have hp := pw_pos x.lsbExp
  have hnn : 0 ≤ x.toRat + pw x.lsbExp := by grind
  have f : (ofRat (x.toRat + pw x.lsbExp)).isFinite = true := by
    rw [ofRat_isFinite, abs_of_nonneg hnn]; exact hlim
  have s := sign_ofRat hnn
  have hr := DS.rep_up hf hs
  rw [DS.hiH_eq] at hr
  have hv := ofRat_exact hr (by rw [abs_of_nonneg hnn]; exact hlim)
  generalize ofRat (x.toRat + pw x.lsbExp) = y at *
  have hval : y.toRat = ((x.mant + 1 : Nat) : Rat) * pw x.lsbExp := by
    rw [hv, DS.toRat_pos_eq hf hs, cast_succ]; grind
  have hm := mant_lt x
  have hge := lsbExp_ge x
  refine ⟨f, hv, ?_⟩
  by_cases hc : x.mant + 1 < 2 ^ 53
  · obtain ⟨g1, g2⟩ := of_val f s hc (by rcases mant_canon x with h | h; left; omega; right; exact h) hge hval
    refine ⟨by omega, ?_, fun h => by omega⟩
    unfold DS.loH DS.hiH
    have : ¬ (y.frac = 0 ∧ 2 ≤ y.bexp) := by
      rintro ⟨k1, k2⟩
      rw [mant_normal (by omega), k1] at g1
      rw [lsb_normal (by omega)] at g2
      rcases mant_canon x with h | h <;> omega
    rw [ite_eq_right this, g2]; exact Rat.le_refl
  · have e : ((x.mant + 1 : Nat) : Rat) * pw x.lsbExp = ((2 ^ 52 : Nat) : Rat) * pw (x.lsbExp + 1) := by
      rw [show x.mant + 1 = 2 ^ 52 * 2 by omega, Rat.natCast_mul, pw_succ]; grind
    obtain ⟨g1, g2⟩ := of_val f s (N := 2 ^ 52) (e := x.lsbExp + 1) (by decide) (Or.inl (Nat.le_refl _))
      (by omega) (by rw [hval, e])
    refine ⟨by omega, ?_, fun _ => by rw [g1]⟩
    unfold DS.loH DS.hiH
    split
    · rw [g2]; exact pw_le (by omega)
    · rw [g2]; exact pw_le (by omega)

theorem limit_eq : overflowLimit = ((2 ^ 54 - 1 : Nat) : Rat) * pw 970 := rfl

/-- `x + ulp x` leaves the range only from the largest double. -/
theorem top_of_succ {x : F64} (hf : x.isFinite = true) (hs : x.sign = false)
    (hlim : overflowLimit ≤ x.toRat + pw x.lsbExp) :
    x.mant = 2 ^ 53 - 1 ∧ x.lsbExp = 971 ∧ x.toRat + DS.hiH x = overflowLimit := by
  have hv : x.toRat + pw x.lsbExp = ((x.mant + 1 : Nat) : Rat) * pw x.lsbExp := by
    rw [DS.toRat_pos_eq hf hs, cast_succ]; grind
  have hm := mant_lt x
  have hle := lsbExp_le x hf
  have key : x.lsbExp = 971 := by
    apply Int.not_lt.1 |> fun h => Int.le_antisymm hle (h ?_)
    intro hlt
    have h1 : ((x.mant + 1 : Nat) : Rat) ≤ ((2 ^ 53 : Nat) : Rat) := by exact_mod_cast hm
    have h2 := DS.mul_le_mul' h1 (pw_le (show x.lsbExp ≤ 970 by omega)) (Rat.le_of_lt (pw_pos _)) Rat.natCast_nonneg
    rw [← hv] at h2
    have h3 : ((2 ^ 53 : Nat) : Rat) * pw 970 < overflowLimit := by decide +kernel
    exact Rat.not_le.2 h3 (Rat.le_trans hlim h2)
  rw [hv, key] at hlim
  have hm2 : x.mant = 2 ^ 53 - 1 := by
    have : ((2 ^ 54 - 1 : Nat) : Rat) * pw 970 ≤ ((2 * (x.mant + 1) : Nat) : Rat) * pw 970 := by
      rw [← limit_eq]
      refine Rat.le_trans hlim ?_
      rw [show (971 : Int) = 970 + 1 from rfl, pw_succ, Rat.natCast_mul]
      have : ((2 : Nat) : Rat) = 2 := rfl
      grind
    have := Rat.le_of_mul_le_mul_right this (pw_pos _)
    have : 2 ^ 54 - 1 ≤ 2 * (x.mant + 1) := by exact_mod_cast this
    omega
  refine ⟨hm2, key, ?_⟩
  unfold DS.hiH
  rw [DS.toRat_pos_eq hf hs, key, hm2]; decide +kernel

/-- At or past the midpoint, and not past `x + ulp x` by more than a quarter ulp, a value rounds
like `x + ulp x` (to infinity from the largest double). -/
theorem round_succ {x : F64} (hf : x.isFinite = true) (hs : x.sign = false) {v : Rat}
    (h1 : x.toRat + DS.hiH x < v ∨ (v = x.toRat + DS.hiH x ∧ x.mant % 2 = 1))
    (h2 : v ≤ x.toRat + 5 / 2 * DS.hiH x) : ofRat v = ofRat (x.toRat + pw x.lsbExp) := by
  have hh := DS.hiH_eq x
  have hp := hiH_pos x
  by_cases hlim : x.toRat + pw x.lsbExp < overflowLimit
  · obtain ⟨g1, g2, g3, g4, g5⟩ := succ_facts hf hs hlim
    have s := sign_ofRat (q := x.toRat + pw x.lsbExp) (by have := toRat_nonneg hf hs; grind)
    generalize ofRat (x.toRat + pw x.lsbExp) = y at *
    have hz : y.isZero = false := not_zero_of_pos (by have := toRat_nonneg hf hs; grind)
    have hhi : DS.hiH x ≤ DS.hiH y := pw_le (by omega)
    apply DS.inI_ofRat g1 s hz
    unfold DS.InI DS.InIv
    rw [g2]
    refine ⟨?_, Or.inl (by grind)⟩
    rcases h1 with h1 | ⟨h1, ho⟩
    · left; grind
    · by_cases hq : x.toRat + pw x.lsbExp - DS.loH y < v
      · exact Or.inl hq
      · right; exact ⟨by grind, even_iff.2 (g5 ho)⟩
  · have hlim := Rat.not_lt.1 hlim
    obtain ⟨-, -, k⟩ := top_of_succ hf hs hlim
    rw [ofRat_inf hlim, ofRat_inf]
    rw [← k]
    rcases h1 with h1 | h1
    · exact Rat.le_of_lt h1
    · rw [h1.1]; exact Rat.le_refl

/-- Off a power of two, the double before `x` is `x - ulp x`, with the same exponent. -/
theorem pred_facts {x : F64} (hf : x.isFinite = true) (hs : x.sign = false) (hz : x.isZero = false)
    (hn : ¬ (x.frac = 0 ∧ 2 ≤ x.bexp)) :
    (ofRat (x.toRat - pw x.lsbExp)).isFinite = true ∧ (ofRat (x.toRat - pw x.lsbExp)).sign = false ∧
    (ofRat (x.toRat - pw x.lsbExp)).toRat = x.toRat - pw x.lsbExp ∧
    (ofRat (x.toRat - pw x.lsbExp)).lsbExp = x.lsbExp ∧
    (ofRat (x.toRat - pw x.lsbExp)).mant + 1 = x.mant := by
  have hmp := mant_pos_of_not_zero hz
  have hval : x.toRat - pw x.lsbExp = ((x.mant - 1 : Nat) : Rat) * pw x.lsbExp := by
    rw [DS.toRat_pos_eq hf hs, DS.natCast_pred hmp]; grind
  have hm := mant_lt x
  have hv := ofRat_grid_pos (N := x.mant - 1) (e := x.lsbExp) (by omega) (lsbExp_ge x) (lsbExp_le x hf)
  have s := sign_ofRat (grid_nonneg (x.mant - 1) x.lsbExp)
  rw [hval]
  obtain ⟨g1, g2⟩ := of_val hv.1 s (N := x.mant - 1) (by omega) (by
    by_cases hb : 2 ≤ x.bexp
    · left; rw [mant_normal (by omega)] at *; have : x.frac ≠ 0 := fun h => hn ⟨h, hb⟩; omega
    · right; exact lsb_sub (by omega)) (lsbExp_ge x) hv.2
  exact ⟨hv.1, s, hv.2, g2, by omega⟩

/-- At a power of two the double before `x` is half an ulp lower. -/
theorem pred_pow {x : F64} (hf : x.isFinite = true) (hs : x.sign = false)
    (hn : x.frac = 0 ∧ 2 ≤ x.bexp) :
    (ofRat (x.toRat - DS.hiH x)).isFinite = true ∧ (ofRat (x.toRat - DS.hiH x)).sign = false ∧
    (ofRat (x.toRat - DS.hiH x)).toRat = x.toRat - DS.hiH x ∧
    (ofRat (x.toRat - DS.hiH x)).lsbExp = x.lsbExp - 1 ∧
    (ofRat (x.toRat - DS.hiH x)).mant = 2 ^ 53 - 1 := by
  have hval : x.toRat - DS.hiH x = ((2 ^ 53 - 1 : Nat) : Rat) * pw (x.lsbExp - 1) := by
    rw [DS.toRat_pos_eq hf hs, mant_normal (by omega), hn.1, DS.pw_sub1 x.lsbExp, DS.natCast_pred (by decide)]
    unfold DS.hiH
    have : ((2 ^ 53 : Nat) : Rat) = 2 * ((2 ^ 52 + 0 : Nat) : Rat) := by decide +kernel
    grind
  have hl := lsb_normal (x := x) (by omega)
  have hu := lsbExp_le x hf
  have hv := ofRat_grid_pos (N := 2 ^ 53 - 1) (e := x.lsbExp - 1) (by decide) (by omega) (by omega)
  have s := sign_ofRat (grid_nonneg (2 ^ 53 - 1) (x.lsbExp - 1))
  rw [hval]
  obtain ⟨g1, g2⟩ := of_val hv.1 s (N := 2 ^ 53 - 1) (by decide) (Or.inl (by decide)) (by omega) hv.2
  exact ⟨hv.1, s, hv.2, g2, g1⟩

/-! ## The Bigints of one pass -/

/-- `delta` (with its sign), `bs` and `odd` of dtoa.c:1761-1869. -/
def stepInts (bd0 : Bigint) (e : Int) (scale : Nat) (rv : F64) : Bigint × Bigint × Bool :=
  let bb0 := (sd2b rv scale).1
  let bbe := (sd2b rv scale).2
  let odd := bb0.x0 % 2 == 1
  let (bb2a, bb5, bd2a, bd5) : Int × Nat × Int × Nat :=
    if 0 ≤ e then (0, 0, e, e.toNat) else (-e, (-e).toNat, 0, 0)
  let (bb2b, bd2b) : Int × Int := if 0 ≤ bbe then (bb2a + bbe, bd2a) else (bb2a, bd2a - bbe)
  let bs2a := bb2b
  let bb2c := bb2b + 1
  let bd2c := bd2b + 1
  let i0 := min (min bb2c bd2c) bs2a
  let (bb2, bd2, bs2) : Int × Int × Int :=
    if 0 < i0 then (bb2c - i0, bd2c - i0, bs2a - i0) else (bb2c, bd2c, bs2a)
  let bs1 := if 0 < bb5 then pow5mult (i2b 1) bb5 else i2b 1
  let bb1 := if 0 < bb5 then mult bs1 bb0 else bb0
  let bb := if 0 < bb2 then lshift bb1 bb2.toNat else bb1
  let bd1 := if 0 < bd5 then pow5mult bd0 bd5 else bd0
  let bd := if 0 < bd2 then lshift bd1 bd2.toNat else bd1
  let bs := if 0 < bs2 then lshift bs1 bs2.toNat else bs1
  (diff bb bd, bs, odd)

/-- dtoa.c:1866-2063: everything after `diff`. -/
def stepRest (nd scale bcnd : Nat) (rv : F64) (dsign : Bool) (delta bs : Bigint) (odd : Bool) : Step :=
  let i1 := cmp delta bs
  let early : Step ⊕ (Int × Nat) :=
    if nd < bcnd && i1 ≤ 0 then
      if dsign then .inl (.brk rv bcnd)
      else if word1 rv == 0 && (word0 rv &&& Bndry_mask) == 0 then
        let j := (word0 rv &&& Exp_mask) / 2 ^ Exp_shift
        if 2 ≤ (j : Int) - scale then
          .inl (.brk (F64.sub rv (F64.mul dHalf (sulp rv scale))) bcnd)
        else .inr (-1, nd)
      else .inr (-1, nd)
    else .inr (i1, bcnd)
  match early with
  | .inl st => st
  | .inr (i, bcnd) =>
    if i < 0 then
      if dsign || word1 rv != 0 || (word0 rv &&& Bndry_mask) != 0
          || decide ((word0 rv &&& Exp_mask) ≤ (2 * P + 1) * Exp_msk1) then .brk rv bcnd
      else if delta.x0 == 0 && delta.wds ≤ 1 then .brk rv bcnd
      else
        let delta' := lshift delta 1
        if 0 < cmp delta' bs then dropDown rv scale nd bcnd else .brk rv bcnd
    else if i == 0 then
      let afterBoundary : Step :=
        if !odd then .brk rv bcnd
        else if dsign then .brk (F64.add rv (sulp rv scale)) bcnd
        else
          let r := F64.sub rv (sulp rv scale)
          if r.isZero then
            if nd < bcnd then .brk r bcnd else .exit .undfl
          else .brk r bcnd
      if dsign then
        if (word0 rv &&& Bndry_mask) == Bndry_mask && word1 rv == word1Top rv scale then
          .brk (mkWords ((word0 rv &&& Exp_mask) + Exp_msk1) 0) bcnd
        else afterBoundary
      else if (word0 rv &&& Bndry_mask) == 0 && word1 rv == 0 then
        dropDown rv scale nd bcnd
      else afterBoundary
    else adjustStep rv scale nd bcnd dsign delta bs

theorem strtodStep_eq (bd0 : Bigint) (e : Int) (nd scale bcnd : Nat) (rv : F64) :
    strtodStep bd0 e nd scale bcnd rv =
      stepRest nd scale bcnd rv (stepInts bd0 e scale rv).1.sign
        { (stepInts bd0 e scale rv).1 with sign := false } (stepInts bd0 e scale rv).2.1
        (stepInts bd0 e scale rv).2.2 := rfl

theorem p5_cond {b : Bigint} (hb : Normal b) {k : Nat} (hk : k < 1024) :
    (if 0 < k then pow5mult b k else b).val = b.val * 5 ^ k ∧
      Normal (if 0 < k then pow5mult b k else b) := by
  split
  · exact ⟨pow5multValue_proven b k hk, pow5mult_normal hb hk⟩
  · have : k = 0 := by omega
    subst this; exact ⟨by simp, hb⟩

theorem sh_cond {b : Bigint} (hb : Normal b) {k : Int} (hk : 0 ≤ k) :
    (if 0 < k then lshift b k.toNat else b).val = b.val * 2 ^ k.toNat ∧
      Normal (if 0 < k then lshift b k.toNat else b) := by
  split
  · exact ⟨lshiftValue_proven b _ hb.limbs, lshift_normal hb _⟩
  · have : k = 0 := by omega
    subst this; exact ⟨by simp, hb⟩

/-- What the Bigints of a pass mean: with `M` a positive scale factor, `delta = M * |tdv - srv|`,
`bs = M * ulp / 2`, and `delta->sign` says whether `srv < tdv`. -/
structure IntsOK (x : F64) (T : Rat) (dsign : Bool) (delta bs : Bigint) : Prop where
  nd : Normal delta
  nb : Normal bs
  ex : ∃ M : Rat, 0 < M ∧ (delta.val : Rat) = M * Rat.abs (x.toRat - T) ∧ (bs.val : Rat) = M * DS.hiH x
  sg : dsign = true ↔ x.toRat < T

theorem five_pos (n : Nat) : (0 : Rat) < ((5 ^ n : Nat) : Rat) := natCast_pos' (Nat.pow_pos (by omega))

theorem five_z (n : Nat) : (5 : Rat) ^ (n : Int) = ((5 ^ n : Nat) : Rat) := by
  rw [Rat.zpow_natCast]; push_cast; rfl

theorem ten_split (e : Int) : (10 : Rat) ^ e = (5 : Rat) ^ e * pw e := by
  have hn : ∀ n : Nat, (10 : Rat) ^ (n : Int) = (5 : Rat) ^ (n : Int) * pw n := by
    intro n
    rw [Dk.z10_nat, five_z, pw_natCast, ← Rat.natCast_mul, ← Nat.mul_pow]
  rcases Int.le_total 0 e with h | h
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
    exact hn n
  · obtain ⟨n, hn'⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -e by omega)
    have : e = -(n : Int) := by omega
    subst this
    have h10 := hn n
    rw [Rat.zpow_neg, Rat.zpow_neg, pw_neg, h10]
    have h5 : (5 : Rat) ^ (n : Int) ≠ 0 := by rw [five_z]; exact Rat.ne_of_gt (five_pos n)
    apply Rat.inv_eq_of_mul_eq_one
    have k1 := Rat.mul_inv_cancel _ h5
    have k2 := pw_mul_inv n
    grind

theorem diff_ok {bb bd : Bigint} (hb : Normal bb) (hd : Normal bd) {M X T : Rat} (hM : 0 < M)
    (h1 : (bb.val : Rat) = M * X) (h2 : (bd.val : Rat) = M * T) :
    Normal { diff bb bd with sign := false } ∧
    ((({ diff bb bd with sign := false } : Bigint).val : Nat) : Rat) = M * Rat.abs (X - T) ∧
    ((diff bb bd).sign = true ↔ X < T) := by
  obtain ⟨v1, v2⟩ := diffValue_proven bb bd hb hd
  have hlt : bb.val < bd.val ↔ X < T := by
    rw [← Rat.natCast_lt_natCast, h1, h2]
    exact ⟨fun h => Rat.lt_of_mul_lt_mul_left h (Rat.le_of_lt hM), fun h => Rat.mul_lt_mul_of_pos_left h hM⟩
  have hnorm : Normal (diff bb bd) := by
    by_cases h : bd.val ≤ bb.val
    · exact DS.diff_normal hb hd h
    · -- `diff` swaps its arguments and only sets the sign
      have h' : bb.val < bd.val := by omega
      obtain ⟨c1, -, -⟩ := cmpSpec_proven bb bd hb hd
      obtain ⟨-, -, c3⟩ := cmpSpec_proven bd bb hd hb
      have hc := c1.2 h'
      have hc' := c3.2 h'
      have := DS.diff_normal hd hb (Nat.le_of_lt h')
      have e : (diff bb bd).x = (diff bd bb).x := by
        unfold diff
        have a1 : (cmp bb bd == 0) = false := by simp; omega
        have a2 : (cmp bd bb == 0) = false := by simp; omega
        have a3 : ¬ cmp bd bb < 0 := by omega
        simp only [a1, a2, a3, hc, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by rw [e]; exact this.limbs, by rw [e]; exact this.ne, by
        have := this.top; unfold Bigint.wds Bigint.top at *; rw [e]; exact this⟩
  refine ⟨⟨hnorm.limbs, hnorm.ne, hnorm.top⟩, ?_, v2.trans hlt⟩
  show ((diff bb bd).val : Rat) = _
  by_cases h : bb.val < bd.val
  · have hx := hlt.1 h
    rw [abs_of_nonpos (by grind)]
    have : (diff bb bd).val + bb.val = bd.val := by omega
    have : ((diff bb bd).val : Rat) + bb.val = bd.val := by exact_mod_cast this
    rw [h1, h2] at this; grind
  · have hx : T ≤ X := Rat.not_lt.1 (fun hc => h (hlt.2 hc))
    rw [abs_of_nonneg (by grind)]
    have : (diff bb bd).val + bd.val = bb.val := by omega
    have : ((diff bb bd).val : Rat) + bd.val = bb.val := by exact_mod_cast this
    rw [h1, h2] at this; grind

theorem stepInts_ok {S : Nat} {rv x : F64} (h : Sc S rv x) {bd0 : Bigint} (hbd : Normal bd0) {e : Int}
    (he1 : -1000 ≤ e) (he2 : e ≤ 1000) :
    IntsOK x ((bd0.val : Rat) * (10 : Rat) ^ e) (stepInts bd0 e S rv).1.sign
      { (stepInts bd0 e S rv).1 with sign := false } (stepInts bd0 e S rv).2.1 ∧
    (stepInts bd0 e S rv).2.2 = (x.mant % 2 == 1) := by
  obtain ⟨s1, s2, s3⟩ := sd2b_sc h
  unfold stepInts
  simp only []
  rw [s2, x0_parity, s1]
  generalize hB : (sd2b rv S).1 = B at *
  -- the exponents
  obtain ⟨bb2a, bb5, bd2a, bd5, hq, q1, q2, q3, q4, q5, q6⟩ : ∃ (bb2a : Int) (bb5 : Nat) (bd2a : Int) (bd5 : Nat),
      (if 0 ≤ e then ((0 : Int), (0 : Nat), e, e.toNat) else (-e, (-e).toNat, 0, 0)) = (bb2a, bb5, bd2a, bd5) ∧
      0 ≤ bb2a ∧ 0 ≤ bd2a ∧ bd2a - bb2a = e ∧ (bd5 : Int) - bb5 = e ∧ bb5 < 1024 ∧ bd5 < 1024 := by
    by_cases h0 : 0 ≤ e
    · exact ⟨0, 0, e, e.toNat, by simp [h0], by omega, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨-e, (-e).toNat, 0, 0, by simp [h0], by omega, by omega, by omega, by omega, by omega, by omega⟩
  rw [hq]; simp only []
  obtain ⟨bb2b, bd2b, hr, r1, r2, r3⟩ : ∃ (bb2b bd2b : Int),
      (if 0 ≤ x.lsbExp then (bb2a + x.lsbExp, bd2a) else (bb2a, bd2a - x.lsbExp)) = (bb2b, bd2b) ∧
      0 ≤ bb2b ∧ 0 ≤ bd2b ∧ bd2b - bb2b = e - x.lsbExp := by
    by_cases h0 : 0 ≤ x.lsbExp
    · exact ⟨bb2a + x.lsbExp, bd2a, by rw [ite_eq_left h0], by omega, by omega, by omega⟩
    · exact ⟨bb2a, bd2a - x.lsbExp, by rw [ite_eq_right h0], by omega, by omega, by omega⟩
  rw [hr]; simp only []
  obtain ⟨bb2, bd2, bs2, ht, t1, t2, t3, t4, t5⟩ : ∃ (bb2 bd2 bs2 : Int),
      (if 0 < min (min (bb2b + 1) (bd2b + 1)) bb2b then
        (bb2b + 1 - min (min (bb2b + 1) (bd2b + 1)) bb2b, bd2b + 1 - min (min (bb2b + 1) (bd2b + 1)) bb2b,
          bb2b - min (min (bb2b + 1) (bd2b + 1)) bb2b) else (bb2b + 1, bd2b + 1, bb2b)) = (bb2, bd2, bs2) ∧
      0 ≤ bb2 ∧ 0 ≤ bd2 ∧ 0 ≤ bs2 ∧ bb2 = bs2 + 1 ∧ bd2 - bb2 = e - x.lsbExp := by
    by_cases h0 : 0 < min (min (bb2b + 1) (bd2b + 1)) bb2b
    · exact ⟨_, _, _, ite_eq_left h0, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨_, _, _, ite_eq_right h0, by omega, by omega, by omega, by omega, by omega⟩
  rw [ht]; simp only []
  -- the values
  obtain ⟨u1, u2⟩ := p5_cond i2b1_normal q5
  obtain ⟨w1, w2⟩ := p5_cond hbd q6
  rw [DS.i2b1_val, Nat.one_mul] at u1
  generalize hbs1 : (if 0 < bb5 then pow5mult (i2b 1) bb5 else i2b 1) = bs1 at *
  generalize (if 0 < bd5 then pow5mult bd0 bd5 else bd0) = bd1 at *
  have hbb1 : (if 0 < bb5 then mult bs1 B else B).val = x.mant * 5 ^ bb5 ∧
      Normal (if 0 < bb5 then mult bs1 B else B) := by
    split
    · exact ⟨by rw [multValue_proven, u1, s1, Nat.mul_comm], mult_normal u2 s3⟩
    · have : bb5 = 0 := by omega
      subst this; exact ⟨by rw [s1]; simp, s3⟩
  generalize (if 0 < bb5 then mult bs1 B else B) = bb1 at *
  obtain ⟨a1, a2⟩ := sh_cond hbb1.2 t1
  obtain ⟨b1, b2⟩ := sh_cond w2 t2
  obtain ⟨c1, c2⟩ := sh_cond u2 t3
  generalize (if 0 < bb2 then lshift bb1 bb2.toNat else bb1) = bb at *
  generalize (if 0 < bd2 then lshift bd1 bd2.toNat else bd1) = bd at *
  generalize (if 0 < bs2 then lshift bs1 bs2.toNat else bs1) = bs at *
  rw [hbb1.1] at a1
  rw [w1] at b1
  rw [u1] at c1
  have pcast : ∀ k : Int, 0 ≤ k → ((2 ^ k.toNat : Nat) : Rat) = pw k := by
    intro k hk; rw [← pw_natCast]; congr 1; omega
  refine ⟨?_, by simp⟩
  have hM : (0 : Rat) < ((5 ^ bb5 : Nat) : Rat) * pw (bb2 - x.lsbExp) := Rat.mul_pos (five_pos _) (pw_pos _)
  have e1 : (bb.val : Rat) = ((5 ^ bb5 : Nat) : Rat) * pw (bb2 - x.lsbExp) * x.toRat := by
    rw [a1, Rat.natCast_mul, Rat.natCast_mul, pcast _ t1, DS.toRat_pos_eq h.xf h.xs,
      show pw bb2 = pw (bb2 - x.lsbExp) * pw x.lsbExp by rw [← pw_add]; congr 1; omega]
    grind
  have e2 : (bd.val : Rat) = ((5 ^ bb5 : Nat) : Rat) * pw (bb2 - x.lsbExp) *
      ((bd0.val : Rat) * (10 : Rat) ^ e) := by
    rw [b1, Rat.natCast_mul, Rat.natCast_mul, pcast _ t2, ten_split,
      show pw bd2 = pw (bb2 - x.lsbExp) * pw e by rw [← pw_add]; congr 1; omega]
    have : ((5 ^ bd5 : Nat) : Rat) = ((5 ^ bb5 : Nat) : Rat) * (5 : Rat) ^ e := by
      rw [← five_z, ← five_z, ← Rat.zpow_add (by decide +kernel)]; congr 1; omega
    rw [this]; grind
  have e3 : (bs.val : Rat) = ((5 ^ bb5 : Nat) : Rat) * pw (bb2 - x.lsbExp) * DS.hiH x := by
    rw [c1, Rat.natCast_mul, pcast _ t3, Rat.mul_assoc]
    unfold DS.hiH
    rw [← pw_add]; congr 2; omega
  obtain ⟨d1, d2, d3⟩ := diff_ok a2 b2 hM e1 e2
  exact ⟨d1, c2, ⟨_, hM, d2, e3⟩, d3⟩

/-- `cmp(delta, bs)` compares the error with half an ulp. -/
theorem IntsOK.cmp_h {x : F64} {T : Rat} {dsign : Bool} {delta bs : Bigint} (h : IntsOK x T dsign delta bs) :
    (cmp delta bs < 0 ↔ Rat.abs (x.toRat - T) < DS.hiH x) ∧
    (cmp delta bs = 0 ↔ Rat.abs (x.toRat - T) = DS.hiH x) ∧
    (0 < cmp delta bs ↔ DS.hiH x < Rat.abs (x.toRat - T)) := by
  obtain ⟨M, hM, h1, h2⟩ := h.ex
  obtain ⟨c1, c2, c3⟩ := cmpSpec_proven delta bs h.nd h.nb
  refine ⟨c1.trans ?_, c2.trans ?_, c3.trans ?_⟩
  · rw [← Rat.natCast_lt_natCast, h1, h2]
    exact ⟨fun h => Rat.lt_of_mul_lt_mul_left h (Rat.le_of_lt hM), fun h => Rat.mul_lt_mul_of_pos_left h hM⟩
  · rw [← Rat.natCast_inj, h1, h2]
    exact ⟨fun h => mul_right_cancel' (Rat.ne_of_gt hM) (by rw [Rat.mul_comm, h, Rat.mul_comm]), fun h => by rw [h]⟩
  · rw [← Rat.natCast_lt_natCast, h1, h2]
    exact ⟨fun h => Rat.lt_of_mul_lt_mul_left h (Rat.le_of_lt hM), fun h => Rat.mul_lt_mul_of_pos_left h hM⟩

end DStr
end PyLean.Binary64
