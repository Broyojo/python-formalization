import PyLean.Binary64.DtoaFixed

/-!
`_Py_dg_dtoa` in mode 0 (`repr(float)`) returns the shortest digit string that rounds
back to `x` (`DtoaShortestRoundTrip`).

* The rounding interval (`InI`): a rational `v` rounds to the finite positive double
  `x` exactly when it lies within half the gap below and half the gap above `x`, the
  endpoints included only when the significand of `x` is even (`inI_ofRat`,
  `ofRat_inI`). The gap below is half as wide at a power of two (`loH`).
* `noShort_step`: if neither the truncation nor the round-up of `x` at the `i`-th digit
  lies in the interval, no string of at most `i` digits does.
* `shortestDigits_val`: the loop of dtoa.c:2686-2753 keeps `b / S` the rest of `x` and
  `mlo / S`, `mhi / S` the two half gaps in units of the current digit, stops within
  18 digits, and returns a value in the interval no shorter string reaches.
* `Near`, `near_down`, `near_up`: at the last digit the loop returns the closest to `x` of the
  strings of that length in the interval, ties to the even digit (dtoa.c:2691-2733). `tieOK_of`
  rules out, for a double, the branches of :2697-2705 and :2716-2718 that would break this.
* `small0_val`: the small-integer loop (dtoa.c:2501-2541) in mode 0 is exact.
* The `k` estimate is at most one too large (`k_low`), so after the `k_check` fix-up
  `10 ** k <= x`.
-/

namespace PyLean.Binary64
open F64

namespace DS

/-! ## The rounding interval of a double -/

/-- Half the gap to the next double below a positive `x`: a quarter unit in the last place
at a power of two with a normal predecessor, half a unit otherwise. -/
def loH (x : F64) : Rat := if x.frac = 0 ∧ 2 ≤ x.bexp then pw (x.lsbExp - 2) else pw (x.lsbExp - 1)

/-- Half the gap to the next double above `x`. -/
def hiH (x : F64) : Rat := pw (x.lsbExp - 1)

/-- `v` lies in the interval `[X - lo, X + hi]`, its endpoints included only when `ev`. -/
def InIv (X lo hi : Rat) (ev : Bool) (v : Rat) : Prop :=
  (X - lo < v ∨ (v = X - lo ∧ ev = true)) ∧ (v < X + hi ∨ (v = X + hi ∧ ev = true))

/-- The rounding interval of `x` under round half to even. -/
def InI (x : F64) (v : Rat) : Prop := InIv x.toRat (loH x) (hiH x) (x.mant % 2 == 0) v

theorem pw_sub1 (e : Int) : pw e = 2 * pw (e - 1) := by
  rw [← pw_succ]; congr 1; omega

theorem loH_pos (x : F64) : 0 < loH x := by unfold loH; split <;> exact pw_pos _

theorem loH_le (x : F64) : 2 * loH x ≤ pw x.lsbExp := by
  unfold loH
  split
  · rw [pw_sub1 x.lsbExp, pw_sub1 (x.lsbExp - 1), show x.lsbExp - 1 - 1 = x.lsbExp - 2 by omega]
    have := pw_pos (x.lsbExp - 2); grind
  · rw [pw_sub1 x.lsbExp]; exact Rat.le_refl

theorem hiH_eq (x : F64) : 2 * hiH x = pw x.lsbExp := by unfold hiH; rw [pw_sub1 x.lsbExp]

theorem toRat_pos_eq {x : F64} (hf : x.isFinite = true) (hs : x.sign = false) :
    x.toRat = (x.mant : Rat) * pw x.lsbExp := by
  rw [toRat_of_finite hf, hs]; simp

theorem natCast_pred {n : Nat} (h : 1 ≤ n) : ((n - 1 : Nat) : Rat) = (n : Rat) - 1 := by
  have : ((n - 1 : Nat) : Rat) + 1 = (n : Rat) := by exact_mod_cast (show n - 1 + 1 = n by omega)
  grind

theorem nat_mul_pw_lt {a b : Nat} {e : Int} (h : (a : Rat) * pw e < (b : Rat) * pw e) : a < b := by
  have := Rat.lt_of_mul_lt_mul_right h (Rat.le_of_lt (pw_pos e))
  exact_mod_cast this

/-- Every number of the format other than a finite positive `x` is at least the gap above or
the gap below away from it. -/
theorem gap {x : F64} (hf : x.isFinite = true) (hs : x.sign = false) (hz : x.isZero = false)
    {y : Rat} (hy : Rep binary64 y) :
    y = x.toRat ∨ x.toRat + 2 * hiH x ≤ y ∨ y ≤ x.toRat - 2 * loH x := by
  rw [hiH_eq, toRat_pos_eq hf hs]
  have hm := mant_pos_of_not_zero hz
  have hml := mant_lt x
  have hc := mant_canon x
  have hle := loH_le x
  have hlp := loH_pos x
  have hpe := pw_pos x.lsbExp
  have hX1 : pw x.lsbExp ≤ (x.mant : Rat) * pw x.lsbExp := by
    have : (1 : Rat) ≤ (x.mant : Rat) := by exact_mod_cast hm
    have := Rat.mul_le_mul_of_nonneg_right this (Rat.le_of_lt hpe); simpa using this
  obtain ⟨M, E, hM, hE, hyy⟩ := hy
  have hE' : -1074 ≤ E := by simpa [Fmt.etiny, binary64] using hE
  have hM' : M < 2 ^ 53 := hM
  have hyp : 0 ≤ (M : Rat) * pw E := Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (pw_pos E))
  rcases hyy with rfl | rfl
  · generalize hX : (x.mant : Rat) * pw x.lsbExp = X at hX1
    have htri : (M : Rat) * pw E < X ∨ (M : Rat) * pw E = X ∨ X < (M : Rat) * pw E := by
      by_cases h1 : (M : Rat) * pw E < X
      · exact Or.inl h1
      · by_cases h2 : (M : Rat) * pw E = X
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Rat.lt_of_le_of_ne (Rat.not_lt.1 h1) (Ne.symm h2)))
    rcases htri with hlt | heq | hgt
    · right; right
      by_cases hEe : x.lsbExp ≤ E
      · obtain ⟨t, ht⟩ := grid_multiple (M := M) hEe
        rw [ht] at hlt ⊢
        rw [← hX] at hlt ⊢
        have := nat_mul_pw_lt hlt
        have e1 : (x.mant : Rat) * pw x.lsbExp - pw x.lsbExp = ((x.mant - 1 : Nat) : Rat) * pw x.lsbExp := by
          rw [natCast_pred (by omega)]; grind
        have : (t : Rat) ≤ ((x.mant - 1 : Nat) : Rat) := by exact_mod_cast (show t ≤ x.mant - 1 by omega)
        have := Rat.mul_le_mul_of_nonneg_right this (Rat.le_of_lt hpe)
        grind
      · have hEe' : E < x.lsbExp := by omega
        have hcan : 2 ^ 52 ≤ x.mant := by rcases hc with h | h <;> omega
        by_cases hsp : x.frac = 0 ∧ 2 ≤ x.bexp
        · have hl2 : 2 * loH x = pw (x.lsbExp - 1) := by
            unfold loH; rw [if_pos hsp, pw_sub1 (x.lsbExp - 1), show x.lsbExp - 1 - 1 = x.lsbExp - 2 by omega]
          have hmx : x.mant = 2 ^ 52 := by unfold F64.mant; have := hsp.1; split <;> omega
          rw [hl2]
          rw [← hX, hmx] at hlt ⊢
          by_cases hE1 : x.lsbExp - 1 ≤ E
          · obtain ⟨t, ht⟩ := grid_multiple (M := M) hE1
            rw [ht] at hlt ⊢
            have e2 : ((2 ^ 52 : Nat) : Rat) * pw x.lsbExp = ((2 ^ 53 : Nat) : Rat) * pw (x.lsbExp - 1) := by
              rw [pw_sub1 x.lsbExp]; push_cast; grind
            rw [e2] at hlt ⊢
            have := nat_mul_pw_lt hlt
            have : (t : Rat) ≤ ((2 ^ 53 - 1 : Nat) : Rat) := by exact_mod_cast (show t ≤ 2 ^ 53 - 1 by omega)
            have := Rat.mul_le_mul_of_nonneg_right this (Rat.le_of_lt (pw_pos (x.lsbExp - 1)))
            have e3 : ((2 ^ 53 - 1 : Nat) : Rat) = ((2 ^ 53 : Nat) : Rat) - 1 := by
              exact natCast_pred (by decide)
            rw [e3] at this
            grind
          · have hfs := finer_small (f := binary64) (by decide) hM (show E < x.lsbExp - 1 by omega)
            have e4 : pw (x.lsbExp - 1 + ((binary64.p - 1 : Nat) : Int)) = ((2 ^ 52 : Nat) : Rat) * pw (x.lsbExp - 1) := by
              rw [show x.lsbExp - 1 + ((binary64.p - 1 : Nat) : Int) = ((52 : Nat) : Int) + (x.lsbExp - 1) by
                simp [binary64]; omega, pw_add, pw_natCast]
            rw [e4] at hfs
            have e2 : ((2 ^ 52 : Nat) : Rat) * pw x.lsbExp = 2 * ((2 ^ 52 : Nat) : Rat) * pw (x.lsbExp - 1) := by
              rw [pw_sub1 x.lsbExp]; grind
            rw [e2]
            have hp1 := pw_pos (x.lsbExp - 1)
            have h52 : (1 : Rat) ≤ ((2 ^ 52 : Nat) : Rat) := by decide
            have := Rat.mul_le_mul_of_nonneg_right h52 (Rat.le_of_lt hp1)
            grind
        · have hmx : 2 ^ 52 < x.mant ∨ x.lsbExp = -1074 := by
            unfold F64.mant F64.lsbExp at *
            have := frac_lt x
            split <;> split at hcan <;> (try omega)
          rcases hmx with hmx | hmx
          · have hfs := finer_small (f := binary64) (by decide) hM hEe'
            have e4 : pw (x.lsbExp + ((binary64.p - 1 : Nat) : Int)) = ((2 ^ 52 : Nat) : Rat) * pw x.lsbExp := by
              rw [show x.lsbExp + ((binary64.p - 1 : Nat) : Int) = ((52 : Nat) : Int) + x.lsbExp by
                simp [binary64]; omega, pw_add, pw_natCast]
            rw [e4] at hfs
            rw [← hX]
            have : ((2 ^ 52 : Nat) : Rat) ≤ ((x.mant - 1 : Nat) : Rat) := by exact_mod_cast (show 2 ^ 52 ≤ x.mant - 1 by omega)
            have := Rat.mul_le_mul_of_nonneg_right this (Rat.le_of_lt hpe)
            have e1 : (x.mant : Rat) * pw x.lsbExp - pw x.lsbExp = ((x.mant - 1 : Nat) : Rat) * pw x.lsbExp := by
              rw [natCast_pred (by omega)]; grind
            grind
          · omega
    · left; rw [heq]
    · right; left
      have hEe : x.lsbExp ≤ E := by
        apply Int.not_lt.1; intro hEe'
        have hcan : 2 ^ 52 ≤ x.mant := by rcases hc with h | h <;> omega
        have hfs := finer_small (f := binary64) (by decide) hM hEe'
        have e4 : pw (x.lsbExp + ((binary64.p - 1 : Nat) : Int)) = ((2 ^ 52 : Nat) : Rat) * pw x.lsbExp := by
          rw [show x.lsbExp + ((binary64.p - 1 : Nat) : Int) = ((52 : Nat) : Int) + x.lsbExp by
            simp [binary64]; omega, pw_add, pw_natCast]
        rw [e4] at hfs
        have : ((2 ^ 52 : Nat) : Rat) ≤ (x.mant : Rat) := by exact_mod_cast hcan
        have := Rat.mul_le_mul_of_nonneg_right this (Rat.le_of_lt hpe)
        rw [← hX] at hgt
        grind
      obtain ⟨t, ht⟩ := grid_multiple (M := M) hEe
      rw [ht] at hgt ⊢
      rw [← hX] at hgt ⊢
      have := nat_mul_pw_lt hgt
      have : ((x.mant + 1 : Nat) : Rat) ≤ (t : Rat) := by exact_mod_cast (show x.mant + 1 ≤ t by omega)
      have := Rat.mul_le_mul_of_nonneg_right this (Rat.le_of_lt hpe)
      push_cast at this
      grind
  · right; right
    have : (0 : Rat) ≤ (x.mant : Rat) * pw x.lsbExp - 2 * loH x := by grind
    grind

theorem loH_le_hiH (x : F64) : loH x ≤ hiH x := by
  unfold loH hiH; split
  · exact pw_le (by omega)
  · exact Rat.le_refl

/-- A finite double whose value is `N * 2 ** g`, `N` odd and the pair canonical, has an odd
significand. -/
theorem mant_odd {z : F64} (hf : z.isFinite = true) {N : Nat} {g : Int} (hN : N % 2 = 1)
    (hN53 : N < 2 ^ 53) (hg : -1074 ≤ g) (hc : 2 ^ 52 ≤ N ∨ g = -1074)
    (hv : z.toRat = (N : Rat) * pw g) : z.mant % 2 = 1 := by
  have hpos : 0 < z.toRat := by
    rw [hv]; exact Rat.mul_pos (natCast_pos' (by omega)) (pw_pos g)
  have hs : z.sign = false := by
    cases h : z.sign
    · rfl
    · have := Dk.toRat_nonpos_of_sign hf h; grind
  rw [toRat_pos_eq hf hs] at hv
  have c1 := mant_canon z
  have l1 := lsbExp_ge z
  have m1 := mant_lt z
  have he : z.lsbExp = g := by
    by_cases hlt : z.lsbExp < g
    · rcases hc with hc | hc
      · exact absurd hlt (canon_no_lt m1 hc hv)
      · omega
    · by_cases hgt : g < z.lsbExp
      · rcases c1 with c1 | c1
        · exact absurd hgt (canon_no_lt hN53 c1 hv.symm)
        · omega
      · omega
  rw [he] at hv
  have h5 : (z.mant : Rat) * pw g * (pw g)⁻¹ = (N : Rat) * pw g * (pw g)⁻¹ := by rw [hv]
  rw [Rat.mul_assoc, Rat.mul_assoc, pw_mul_inv, Rat.mul_one, Rat.mul_one] at h5
  have := Rat.natCast_inj.1 h5
  omega

theorem abs_sub_ge {a b : Rat} : a - b ≤ Rat.abs (a - b) := by
  by_cases h : 0 ≤ a - b
  · rw [abs_of_nonneg h]; exact Rat.le_refl
  · rw [abs_of_nonpos (by grind)]; grind

theorem abs_sub_ge' {a b : Rat} : b - a ≤ Rat.abs (a - b) := by
  by_cases h : 0 ≤ a - b
  · rw [abs_of_nonneg h]; grind
  · rw [abs_of_nonpos (by grind)]; grind

theorem upper_lim {x : F64} (hf : x.isFinite = true) (hs : x.sign = false) :
    x.toRat + hiH x ≤ overflowLimit ∧ (x.mant % 2 = 0 → x.toRat + hiH x < overflowLimit) := by
  rw [toRat_pos_eq hf hs]
  have hml := mant_lt x
  have hl := lsbExp_le x hf
  have e1 : (x.mant : Rat) * pw x.lsbExp + hiH x = ((2 * x.mant + 1 : Nat) : Rat) * pw (x.lsbExp - 1) := by
    unfold hiH; rw [pw_sub1 x.lsbExp]; push_cast; grind
  have hlim : overflowLimit = ((2 ^ 54 - 1 : Nat) : Rat) * pw 970 := rfl
  have hp : pw (x.lsbExp - 1) ≤ pw 970 := pw_le (by omega)
  have hp0 := pw_pos (x.lsbExp - 1)
  rw [e1, hlim]
  constructor
  · have a1 : ((2 * x.mant + 1 : Nat) : Rat) ≤ ((2 ^ 54 - 1 : Nat) : Rat) := by
      exact_mod_cast (show 2 * x.mant + 1 ≤ 2 ^ 54 - 1 by omega)
    have := Rat.mul_le_mul_of_nonneg_right a1 (Rat.le_of_lt hp0)
    have := Rat.mul_le_mul_of_nonneg_left hp (Rat.natCast_nonneg (a := 2 ^ 54 - 1))
    exact Rat.le_trans ‹_› this
  · intro hev
    have a1 : ((2 * x.mant + 1 : Nat) : Rat) < ((2 ^ 54 - 1 : Nat) : Rat) := by
      exact_mod_cast (show 2 * x.mant + 1 < 2 ^ 54 - 1 by omega)
    have := Rat.mul_lt_mul_of_pos_right a1 hp0
    have := Rat.mul_le_mul_of_nonneg_left hp (Rat.natCast_nonneg (a := 2 ^ 54 - 1))
    grind

/-- The double above `x` is `x + 2 * hiH x`, and it is a number of the format. -/
theorem rep_up {x : F64} (hf : x.isFinite = true) (hs : x.sign = false) :
    Rep binary64 (x.toRat + 2 * hiH x) := by
  rw [hiH_eq, toRat_pos_eq hf hs]
  have hml := mant_lt x
  have hl := lsbExp_ge x
  by_cases h : x.mant + 1 < 2 ^ 53
  · have := Dk.rep_dy (x.mant + 1) x.lsbExp h hl
    have e : (x.mant : Rat) * pw x.lsbExp + pw x.lsbExp = ((x.mant + 1 : Nat) : Rat) * pw x.lsbExp := by
      push_cast; rw [Rat.add_mul, Rat.one_mul]
    rw [e]; exact this
  · have hm : x.mant + 1 = 2 ^ 53 := by omega
    have := Dk.rep_dy (2 ^ 52) (x.lsbExp + 1) (by decide) (by omega)
    have e : (x.mant : Rat) * pw x.lsbExp + pw x.lsbExp = ((2 ^ 52 : Nat) : Rat) * pw (x.lsbExp + 1) := by
      have : (x.mant : Rat) + 1 = ((2 ^ 53 : Nat) : Rat) := by exact_mod_cast hm
      rw [pw_succ]; push_cast at this ⊢; grind
    rw [e]; exact this

/-- The double below a nonzero `x` is `x - 2 * loH x`: a number of the format, and when the
significand of `x` is even, a nonzero one with an odd significand in canonical form. -/
theorem rep_down {x : F64} (hf : x.isFinite = true) (hs : x.sign = false) (hz : x.isZero = false) :
    Rep binary64 (x.toRat - 2 * loH x) ∧ (x.mant % 2 = 0 → ∃ (N : Nat) (g : Int), N % 2 = 1 ∧
      N < 2 ^ 53 ∧ -1074 ≤ g ∧ (2 ^ 52 ≤ N ∨ g = -1074) ∧ x.toRat - 2 * loH x = (N : Rat) * pw g) := by
  rw [toRat_pos_eq hf hs]
  have hm := mant_pos_of_not_zero hz
  have hml := mant_lt x
  have hl := lsbExp_ge x
  have hc := mant_canon x
  have hfl := frac_lt x
  unfold loH
  split
  · rename_i hsp
    have hmx : x.mant = 2 ^ 52 := by unfold F64.mant; split <;> omega
    have hl2 : -1073 ≤ x.lsbExp := by unfold F64.lsbExp; omega
    have e : (x.mant : Rat) * pw x.lsbExp - 2 * pw (x.lsbExp - 2) = ((2 ^ 53 - 1 : Nat) : Rat) * pw (x.lsbExp - 1) := by
      rw [hmx, pw_sub1 x.lsbExp, pw_sub1 (x.lsbExp - 1), show x.lsbExp - 1 - 1 = x.lsbExp - 2 by omega,
        natCast_pred (by decide)]
      push_cast; grind
    rw [e]
    exact ⟨Dk.rep_dy _ _ (by decide) (by omega), fun _ => ⟨2 ^ 53 - 1, x.lsbExp - 1, by decide, by decide,
      by omega, Or.inl (by decide), rfl⟩⟩
  · rename_i hsp
    have e : (x.mant : Rat) * pw x.lsbExp - 2 * pw (x.lsbExp - 1) = ((x.mant - 1 : Nat) : Rat) * pw x.lsbExp := by
      rw [← pw_sub1, natCast_pred (by omega)]; grind
    rw [e]
    refine ⟨Dk.rep_dy _ _ (by omega) hl, fun hev => ⟨x.mant - 1, x.lsbExp, by omega, by omega, hl, ?_, rfl⟩⟩
    by_cases hb : x.bexp = 0
    · right; unfold F64.lsbExp; rw [hb]; rfl
    · have hmx : x.mant = 2 ^ 52 + x.frac := by unfold F64.mant; simp [hb]
      by_cases hb1 : x.bexp = 1
      · right; unfold F64.lsbExp; rw [hb1]; rfl
      · left; omega

/-- Inside the rounding interval, `ofRat` gives `x` back. -/
theorem inI_ofRat {x : F64} (hf : x.isFinite = true) (hs : x.sign = false) (hz : x.isZero = false)
    {v : Rat} (h : InI x v) : ofRat v = x := by
  have hlo := loH_pos x
  have hlh := loH_le_hiH x
  have hle := loH_le x
  have hhi := hiH_eq x
  obtain ⟨ul1, ul2⟩ := upper_lim hf hs
  have hX : pw x.lsbExp ≤ x.toRat := by
    rw [toRat_pos_eq hf hs]
    have : (1 : Rat) ≤ (x.mant : Rat) := by exact_mod_cast mant_pos_of_not_zero hz
    have := Rat.mul_le_mul_of_nonneg_right this (Rat.le_of_lt (pw_pos x.lsbExp)); simpa using this
  generalize hev : (x.mant % 2 == 0) = ev at h
  unfold InI InIv at h
  rw [hev] at h
  obtain ⟨hL, hU⟩ := h
  have hv0 : 0 < v := by rcases hL with h | ⟨h, _⟩ <;> grind
  have hvlim : v < overflowLimit := by
    rcases hU with h | ⟨h, he⟩
    · grind
    · rw [h]; apply ul2; rw [← hev] at he; simpa using he
  have hfin : (ofRat v).isFinite = true := (ofRat_isFinite v).2 (by rw [abs_of_nonneg (Rat.le_of_lt hv0)]; exact hvlim)
  have near := ofRat_nearest v hfin hf
  rcases gap hf hs hz (toRat_rep hfin) with hg | hg | hg
  · exact (toRat_inj hf hfin hz hg.symm).symm
  · exfalso
    have a1 := abs_sub_ge' (a := v) (b := (ofRat v).toRat)
    by_cases hvx : x.toRat ≤ v
    · rw [abs_of_nonneg (show 0 ≤ v - x.toRat by grind)] at near
      have hvh : v ≤ x.toRat + hiH x := by rcases hU with h | ⟨h, _⟩ <;> grind
      have ht : v = x.toRat + hiH x := by grind
      have hevT : ev = true := by rcases hU with h | ⟨_, h⟩ <;> grind
      have heq : Rat.abs (v - (ofRat v).toRat) = Rat.abs (v - x.toRat) := by
        rw [abs_of_nonneg (show 0 ≤ v - x.toRat by grind)]
        rw [abs_of_nonpos (show v - (ofRat v).toRat ≤ 0 by grind)]; grind
      have hpar := ofRat_tie v hfin hf heq (by grind)
      have hyv : (ofRat v).toRat = x.toRat + 2 * hiH x := by grind
      rw [hiH_eq, toRat_pos_eq hf hs] at hyv
      rw [← hev] at hevT
      simp only [beq_iff_eq] at hevT
      have hml := mant_lt x
      have hc := mant_canon x
      have := mant_odd hfin (N := x.mant + 1) (g := x.lsbExp) (by omega) (by omega) (lsbExp_ge x)
        (by omega) (by rw [hyv]; push_cast; grind)
      omega
    · rw [abs_of_nonpos (show v - x.toRat ≤ 0 by grind)] at near
      have : x.toRat - v ≤ loH x := by rcases hL with h | ⟨h, _⟩ <;> grind
      grind
  · exfalso
    have a1 := abs_sub_ge (a := v) (b := (ofRat v).toRat)
    by_cases hvx : v ≤ x.toRat
    · rw [abs_of_nonpos (show v - x.toRat ≤ 0 by grind)] at near
      have hvh : x.toRat - loH x ≤ v := by rcases hL with h | ⟨h, _⟩ <;> grind
      have ht : v = x.toRat - loH x := by grind
      have hevT : ev = true := by rcases hL with h | ⟨_, h⟩ <;> grind
      have heq : Rat.abs (v - (ofRat v).toRat) = Rat.abs (v - x.toRat) := by
        rw [abs_of_nonpos (show v - x.toRat ≤ 0 by grind)]
        rw [abs_of_nonneg (show 0 ≤ v - (ofRat v).toRat by grind)]; grind
      have hpar := ofRat_tie v hfin hf heq (by grind)
      have hyv : (ofRat v).toRat = x.toRat - 2 * loH x := by grind
      rw [← hev] at hevT
      simp only [beq_iff_eq] at hevT
      obtain ⟨N, g, h1, h2, h3, h4, h5⟩ := (rep_down hf hs hz).2 hevT
      have := mant_odd hfin h1 h2 h3 h4 (by rw [hyv, h5])
      omega
    · rw [abs_of_nonneg (show 0 ≤ v - x.toRat by grind)] at near
      have : v - x.toRat ≤ hiH x := by rcases hU with h | ⟨h, _⟩ <;> grind
      grind

/-- A rational that `ofRat` sends to `x` lies in the rounding interval. -/
theorem ofRat_inI {x : F64} (hf : x.isFinite = true) (hs : x.sign = false) (hz : x.isZero = false)
    {v : Rat} (h : ofRat v = x) : InI x v := by
  have hlo := loH_pos x
  have hlh := loH_le_hiH x
  have hle := loH_le x
  have hhi := hiH_eq x
  have hfin : (ofRat v).isFinite = true := by rw [h]; exact hf
  have hX : pw x.lsbExp ≤ x.toRat := by
    rw [toRat_pos_eq hf hs]
    have : (1 : Rat) ≤ (x.mant : Rat) := by exact_mod_cast mant_pos_of_not_zero hz
    have := Rat.mul_le_mul_of_nonneg_right this (Rat.le_of_lt (pw_pos x.lsbExp)); simpa using this
  have hXl := abs_toRat_lt hf
  rw [abs_of_nonneg (show 0 ≤ x.toRat by grind)] at hXl
  obtain ⟨rd, rdo⟩ := rep_down hf hs hz
  have ru := rep_up hf hs
  have nd := ofRat_nearest_rep v hfin rd
  have nu := ofRat_nearest_rep v hfin ru
  rw [h] at nd nu
  unfold InI InIv
  constructor
  · by_cases h1 : x.toRat - loH x < v
    · exact Or.inl h1
    · right
      have h1' : v ≤ x.toRat - loH x := Rat.not_lt.1 h1
      rw [abs_of_nonpos (show v - x.toRat ≤ 0 by grind)] at nd
      have hveq : v = x.toRat - loH x := by
        by_cases hz2 : x.toRat - 2 * loH x ≤ v
        · rw [abs_of_nonneg (show 0 ≤ v - (x.toRat - 2 * loH x) by grind)] at nd; grind
        · rw [abs_of_nonpos (show v - (x.toRat - 2 * loH x) ≤ 0 by grind)] at nd; grind
      refine ⟨hveq, ?_⟩
      -- a tie with the double below: ties to even
      have hz0 : 0 ≤ x.toRat - 2 * loH x := by grind
      have hdl : Rat.abs (x.toRat - 2 * loH x) < overflowLimit := by
        rw [abs_of_nonneg hz0]; grind
      have hdf := (ofRat_isFinite _).2 hdl
      have hdv := ofRat_exact rd hdl
      have heq : Rat.abs (v - (ofRat v).toRat) = Rat.abs (v - (ofRat (x.toRat - 2 * loH x)).toRat) := by
        rw [h, hdv, abs_of_nonpos (show v - x.toRat ≤ 0 by grind),
          abs_of_nonneg (show 0 ≤ v - (x.toRat - 2 * loH x) by grind)]; grind
      have := ofRat_tie v hfin hdf heq (by rw [hdv, h]; grind)
      rw [h] at this
      simpa using this
  · by_cases h1 : v < x.toRat + hiH x
    · exact Or.inl h1
    · right
      have h1' : x.toRat + hiH x ≤ v := Rat.not_lt.1 h1
      rw [abs_of_nonneg (show 0 ≤ v - x.toRat by grind)] at nu
      have hveq : v = x.toRat + hiH x := by
        by_cases hz2 : x.toRat + 2 * hiH x ≤ v
        · rw [abs_of_nonneg (show 0 ≤ v - (x.toRat + 2 * hiH x) by grind)] at nu; grind
        · rw [abs_of_nonpos (show v - (x.toRat + 2 * hiH x) ≤ 0 by grind)] at nu; grind
      refine ⟨hveq, ?_⟩
      have hvl : v < overflowLimit := by
        have := (ofRat_isFinite v).1 hfin
        rw [abs_of_nonneg (show 0 ≤ v by grind)] at this; exact this
      -- the double above is finite: otherwise `v` would be the overflow limit
      have hul : Rat.abs (x.toRat + 2 * hiH x) < overflowLimit := by
        rw [abs_of_nonneg (show 0 ≤ x.toRat + 2 * hiH x by grind)]
        rw [hhi, toRat_pos_eq hf hs]
        rw [hveq, toRat_pos_eq hf hs] at hvl
        unfold hiH at hvl
        have hml := mant_lt x
        have hl := lsbExp_le x hf
        have hlim : overflowLimit = ((2 ^ 54 - 1 : Nat) : Rat) * pw 970 := rfl
        rw [hlim] at hvl ⊢
        have hp0 := pw_pos (x.lsbExp - 1)
        have e1 : (x.mant : Rat) * pw x.lsbExp + pw (x.lsbExp - 1) = ((2 * x.mant + 1 : Nat) : Rat) * pw (x.lsbExp - 1) := by
          rw [pw_sub1 x.lsbExp]; push_cast; grind
        have e2 : (x.mant : Rat) * pw x.lsbExp + pw x.lsbExp = ((2 * x.mant + 2 : Nat) : Rat) * pw (x.lsbExp - 1) := by
          rw [pw_sub1 x.lsbExp]; push_cast; grind
        rw [e1] at hvl
        rw [e2]
        by_cases hE : x.lsbExp ≤ 970
        · have hp : pw (x.lsbExp - 1) ≤ pw 969 := pw_le (by omega)
          have h970 : pw 970 = 2 * pw 969 := by rw [← pw_succ]; rfl
          have a1 : ((2 * x.mant + 2 : Nat) : Rat) ≤ ((2 ^ 54 : Nat) : Rat) := by
            exact_mod_cast (show 2 * x.mant + 2 ≤ 2 ^ 54 by omega)
          have := Rat.mul_le_mul_of_nonneg_right a1 (Rat.le_of_lt hp0)
          have := Rat.mul_le_mul_of_nonneg_left hp (Rat.natCast_nonneg (a := 2 ^ 54))
          have hp9 := pw_pos 969
          have e3 : ((2 ^ 54 - 1 : Nat) : Rat) * pw 970 = ((2 ^ 54 : Nat) : Rat) * pw 969 + (((2 ^ 54 - 2 : Nat) : Rat)) * pw 969 := by
            rw [h970]; push_cast; grind
          have : (0 : Rat) < (((2 ^ 54 - 2 : Nat) : Rat)) * pw 969 := Rat.mul_pos (by decide) hp9
          grind
        · have hE' : x.lsbExp = 971 := by omega
          rw [hE', show (971 : Int) - 1 = 970 by rfl] at hvl ⊢
          have hp9 := pw_pos 970
          have := Rat.lt_of_mul_lt_mul_right hvl (Rat.le_of_lt hp9)
          have h2 : 2 * x.mant + 1 < 2 ^ 54 - 1 := by exact_mod_cast this
          have a1 : ((2 * x.mant + 2 : Nat) : Rat) < ((2 ^ 54 - 1 : Nat) : Rat) := by
            exact_mod_cast (show 2 * x.mant + 2 < 2 ^ 54 - 1 by omega)
          exact Rat.mul_lt_mul_of_pos_right a1 hp9
      have hdf := (ofRat_isFinite _).2 hul
      have hdv := ofRat_exact ru hul
      have heq : Rat.abs (v - (ofRat v).toRat) = Rat.abs (v - (ofRat (x.toRat + 2 * hiH x)).toRat) := by
        rw [h, hdv, abs_of_nonneg (show 0 ≤ v - x.toRat by grind),
          abs_of_nonpos (show v - (x.toRat + 2 * hiH x) ≤ 0 by grind)]; grind
      have := ofRat_tie v hfin hdf heq (by rw [hdv, h]; grind)
      rw [h] at this
      simpa using this

/-! ## No shorter string -/

theorem inIv_below {X lo hi : Rat} {ev : Bool} {v y : Rat} (hhi : 0 < hi) (hv : InIv X lo hi ev v)
    (h1 : v ≤ y) (h2 : y ≤ X) : InIv X lo hi ev y := by
  obtain ⟨hL, -⟩ := hv
  refine ⟨?_, Or.inl (by grind)⟩
  rcases hL with h | ⟨h, he⟩
  · left; grind
  · by_cases hy : y = v
    · right; exact ⟨by rw [hy, h], he⟩
    · left; have := Rat.lt_of_le_of_ne h1 (Ne.symm hy); grind

theorem inIv_above {X lo hi : Rat} {ev : Bool} {v y : Rat} (hlo : 0 < lo) (hv : InIv X lo hi ev v)
    (h1 : X ≤ y) (h2 : y ≤ v) : InIv X lo hi ev y := by
  obtain ⟨-, hU⟩ := hv
  refine ⟨Or.inl (by grind), ?_⟩
  rcases hU with h | ⟨h, he⟩
  · left; grind
  · by_cases hy : y = v
    · right; exact ⟨by rw [hy, h], he⟩
    · left; have := Rat.lt_of_le_of_ne h2 hy; grind

theorem lt_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c := by grind

theorem mul_le_mul' {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) (hc : 0 ≤ c) (hb : 0 ≤ b) :
    a * c ≤ b * d :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h1 hc) (Rat.mul_le_mul_of_nonneg_left h2 hb)

theorem lt_le' {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c := by grind

theorem t10_nat_pos (d : Nat) : (0 : Rat) < ((10 ^ d : Nat) : Rat) := Dk.pos10 d

/-- A multiple `M * 10 ** e` with `e` at least the exponent `c` of the unit is a whole number of
units. -/
theorem grid10 (M : Nat) {e c : Int} (h : c ≤ e) :
    (M : Rat) * (10 : Rat) ^ e = ((M * 10 ^ (e - c).toNat : Nat) : Rat) * (10 : Rat) ^ c := by
  rw [DF.t10_eq (show e = ((e - c).toNat : Int) + c by omega), DF.t10_add, Dk.z10_nat]
  push_cast; grind

/-- No string of at most `i` digits lies strictly between the truncation `W * u` of `X` at the
`i`-th digit (`u = 10 ** (k + 1 - i)`) and the round-up `(W + 1) * u`. -/
theorem grid_split {X : Rat} {W : Nat} {ρ : Rat} {k : Int} {i : Nat} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hX : X = ((W : Rat) + ρ) * (10 : Rat) ^ (k + 1 - i)) (hK : (10 : Rat) ^ k ≤ X)
    (M : Nat) (e : Int) (hM : M < 10 ^ i) :
    ((M : Rat) * (10 : Rat) ^ e ≤ X → (M : Rat) * (10 : Rat) ^ e ≤ (W : Rat) * (10 : Rat) ^ (k + 1 - i)) ∧
    (X < (M : Rat) * (10 : Rat) ^ e → ((W : Rat) + 1) * (10 : Rat) ^ (k + 1 - i) ≤ (M : Rat) * (10 : Rat) ^ e) := by
  generalize hu : (10 : Rat) ^ (k + 1 - i) = u at hX ⊢
  have hu0 : 0 < u := by rw [← hu]; exact DF.t10_pos _
  -- `10 ** k = 10 ** (i - 1) * u`, so `W >= 10 ** (i - 1)` when `i >= 1`
  have hsmall : e ≤ k - i → (M : Rat) * (10 : Rat) ^ e < (10 : Rat) ^ k := by
    intro he
    have h1 : (M : Rat) < ((10 ^ i : Nat) : Rat) := by exact_mod_cast hM
    have h2 := Rat.mul_lt_mul_of_pos_right h1 (DF.t10_pos e)
    rw [← Dk.z10_nat, ← DF.t10_add] at h2
    exact lt_le h2 (Dk.ten_le (by omega))
  constructor
  · intro hvx
    by_cases he : k + 1 - i ≤ e
    · rw [grid10 M he, hu] at hvx ⊢
      rw [hX] at hvx
      generalize M * 10 ^ (e - (k + 1 - i)).toNat = N at hvx ⊢
      have h1 := Rat.le_of_mul_le_mul_right hvx hu0
      have : N ≤ W := by
        have : (N : Rat) < (W : Rat) + 1 := by grind
        have : (N : Rat) < ((W + 1 : Nat) : Rat) := by push_cast; exact this
        have := Rat.natCast_lt_natCast.1 this; omega
      exact Rat.mul_le_mul_of_nonneg_right (by exact_mod_cast this) (Rat.le_of_lt hu0)
    · have h1 := hsmall (by omega)
      by_cases hi0 : i = 0
      · subst hi0
        have : M = 0 := by simpa using hM
        subst this
        have : ((0 : Nat) : Rat) * (10 : Rat) ^ e = 0 := by simp
        rw [this]
        exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt hu0)
      · have e10 : (10 : Rat) ^ k = ((10 ^ (i - 1) : Nat) : Rat) * u := by
          rw [← hu, ← Dk.z10_nat, ← DF.t10_add]; congr 1; omega
        rw [e10, hX] at hK
        have hW : 10 ^ (i - 1) ≤ W := by
          have := Rat.le_of_mul_le_mul_right hK hu0
          have : ((10 ^ (i - 1) : Nat) : Rat) < ((W + 1 : Nat) : Rat) := by push_cast; grind
          have := Rat.natCast_lt_natCast.1 this; omega
        have : ((10 ^ (i - 1) : Nat) : Rat) * u ≤ (W : Rat) * u :=
          Rat.mul_le_mul_of_nonneg_right (by exact_mod_cast hW) (Rat.le_of_lt hu0)
        rw [e10] at h1
        exact Rat.le_of_lt (lt_le h1 this)
  · intro hvx'
    by_cases he : k + 1 - i ≤ e
    · rw [grid10 M he, hu] at hvx' ⊢
      generalize M * 10 ^ (e - (k + 1 - i)).toNat = N at hvx' ⊢
      rw [hX] at hvx'
      have h1 := Rat.lt_of_mul_lt_mul_right hvx' (Rat.le_of_lt hu0)
      have hN : W + 1 ≤ N := by
        have : (W : Rat) < (N : Rat) := by grind
        have := Rat.natCast_lt_natCast.1 this; omega
      exact Rat.mul_le_mul_of_nonneg_right (by exact_mod_cast hN) (Rat.le_of_lt hu0)
    · have := hsmall (by omega)
      grind

/-- If neither the truncation `W * u` of `X` at the `i`-th digit (`u = 10 ** (k + 1 - i)`) nor
the round-up `(W + 1) * u` lies in the interval, no string of at most `i` digits does. -/
theorem noShort_step {X lo hi : Rat} {ev : Bool} (hlo : 0 < lo) (hhi : 0 < hi) {W : Nat} {ρ : Rat}
    {k : Int} {i : Nat} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hX : X = ((W : Rat) + ρ) * (10 : Rat) ^ (k + 1 - i)) (hK : (10 : Rat) ^ k ≤ X)
    (hw : ¬ InIv X lo hi ev ((W : Rat) * (10 : Rat) ^ (k + 1 - i)))
    (hw1 : ¬ InIv X lo hi ev (((W : Rat) + 1) * (10 : Rat) ^ (k + 1 - i))) :
    ∀ (M : Nat) (e : Int), M < 10 ^ i → ¬ InIv X lo hi ev ((M : Rat) * (10 : Rat) ^ e) := by
  intro M e hM hv
  obtain ⟨g1, g2⟩ := grid_split hρ0 hρ1 hX hK M e hM
  have hu0 := DF.t10_pos (k + 1 - (i : Int))
  by_cases hvx : (M : Rat) * (10 : Rat) ^ e ≤ X
  · refine hw (inIv_below hhi hv (g1 hvx) ?_)
    rw [hX]; exact Rat.mul_le_mul_of_nonneg_right (show (W : Rat) ≤ (W : Rat) + ρ by grind) (Rat.le_of_lt hu0)
  · refine hw1 (inIv_above hlo hv ?_ (g2 (Rat.not_le.1 hvx)))
    rw [hX]; exact Rat.mul_le_mul_of_nonneg_right (by grind) (Rat.le_of_lt hu0)

/-! ## The closest string -/

/-- `v` is the member of the interval closest to `X` among the values of at most `n` digits, and
when another one is equally close, `P` (the last digit of `v` is even). -/
def Near (X lo hi : Rat) (ev : Bool) (v : Rat) (n : Nat) (P : Prop) : Prop :=
  ∀ (M : Nat) (e : Int), M < 10 ^ n → InIv X lo hi ev ((M : Rat) * (10 : Rat) ^ e) →
    Rat.abs (v - X) < Rat.abs ((M : Rat) * (10 : Rat) ^ e - X) ∨ v = (M : Rat) * (10 : Rat) ^ e ∨
    (Rat.abs (v - X) = Rat.abs ((M : Rat) * (10 : Rat) ^ e - X) ∧ P)

/-- The head of the reversed digits, the last digit, is even. -/
def HeadEven (s : List Nat) : Prop := ∀ c, s.head? = some c → c % 2 = 0

/-- `Near` for a loop result `(reversed digits, k)`. -/
def NearR (X lo hi : Rat) (ev : Bool) (r : List Nat × Int) : Prop :=
  Near X lo hi ev (DF.outVal r) r.1.length (HeadEven r.1)

/-- The truncation is the closest when the round-up is outside the interval, or the rest is below
one half, or it is one half and `P`. -/
theorem near_down {X lo hi : Rat} {ev : Bool} (hlo : 0 < lo) {W : Nat} {ρ : Rat} {k : Int} {i n : Nat}
    {P : Prop} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hX : X = ((W : Rat) + ρ) * (10 : Rat) ^ (k + 1 - i))
    (hK : (10 : Rat) ^ k ≤ X) (hn : n ≤ i)
    (h : InIv X lo hi ev (((W : Rat) + 1) * (10 : Rat) ^ (k + 1 - i)) → ρ < 1 / 2 ∨ (ρ = 1 / 2 ∧ P)) :
    Near X lo hi ev ((W : Rat) * (10 : Rat) ^ (k + 1 - i)) n P := by
  intro M e hM hv
  obtain ⟨g1, g2⟩ := grid_split hρ0 hρ1 hX hK M e (Nat.lt_of_lt_of_le hM (Nat.pow_le_pow_right (by decide) hn))
  have hu0 := DF.t10_pos (k + 1 - (i : Int))
  generalize (10 : Rat) ^ (k + 1 - (i : Int)) = u at *
  generalize (M : Rat) * (10 : Rat) ^ e = w at *
  have hX2 : X = (W : Rat) * u + ρ * u := by rw [hX]; grind
  have hr0 : 0 ≤ ρ * u := Rat.mul_nonneg hρ0 (Rat.le_of_lt hu0)
  have hr1 : ρ * u < u := by have := Rat.mul_lt_mul_of_pos_right hρ1 hu0; grind
  rw [abs_of_nonpos (show (W : Rat) * u - X ≤ 0 by grind)]
  by_cases hvx : w ≤ X
  · have := g1 hvx
    rw [abs_of_nonpos (show w - X ≤ 0 by grind)]
    by_cases he : (W : Rat) * u = w
    · exact Or.inr (Or.inl he)
    · left; have := Rat.lt_of_le_of_ne this (Ne.symm he); grind
  · have hg := g2 (Rat.not_le.1 hvx)
    have hU := h (inIv_above hlo hv (by grind) hg)
    rw [abs_of_nonneg (show 0 ≤ w - X by grind)]
    rcases hU with h | ⟨h, hP⟩
    · left; have := Rat.mul_lt_mul_of_pos_right h hu0; grind
    · by_cases he : ((W : Rat) + 1) * u = w
      · right; right; refine ⟨?_, hP⟩; rw [← he, hX2, h]; grind
      · left; have := Rat.lt_of_le_of_ne hg he; rw [h] at hX2; grind

/-- The round-up is the closest when the truncation is outside the interval, or the rest is above
one half, or it is one half and `P`. -/
theorem near_up {X lo hi : Rat} {ev : Bool} (hhi : 0 < hi) {W : Nat} {ρ : Rat} {k : Int} {i n : Nat}
    {P : Prop} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hX : X = ((W : Rat) + ρ) * (10 : Rat) ^ (k + 1 - i))
    (hK : (10 : Rat) ^ k ≤ X) (hn : n ≤ i)
    (h : InIv X lo hi ev ((W : Rat) * (10 : Rat) ^ (k + 1 - i)) → 1 / 2 < ρ ∨ (ρ = 1 / 2 ∧ P)) :
    Near X lo hi ev (((W : Rat) + 1) * (10 : Rat) ^ (k + 1 - i)) n P := by
  intro M e hM hv
  obtain ⟨g1, g2⟩ := grid_split hρ0 hρ1 hX hK M e (Nat.lt_of_lt_of_le hM (Nat.pow_le_pow_right (by decide) hn))
  have hu0 := DF.t10_pos (k + 1 - (i : Int))
  generalize (10 : Rat) ^ (k + 1 - (i : Int)) = u at *
  generalize (M : Rat) * (10 : Rat) ^ e = w at *
  have hX2 : X = (W : Rat) * u + ρ * u := by rw [hX]; grind
  have hr0 : 0 ≤ ρ * u := Rat.mul_nonneg hρ0 (Rat.le_of_lt hu0)
  have hr1 : ρ * u < u := by have := Rat.mul_lt_mul_of_pos_right hρ1 hu0; grind
  rw [abs_of_nonneg (show 0 ≤ ((W : Rat) + 1) * u - X by grind)]
  by_cases hvx : w ≤ X
  · have hg := g1 hvx
    have hD := h (inIv_below hhi hv hg (by grind))
    rw [abs_of_nonpos (show w - X ≤ 0 by grind)]
    rcases hD with h | ⟨h, hP⟩
    · left; have := Rat.mul_lt_mul_of_pos_right h hu0; grind
    · by_cases he : (W : Rat) * u = w
      · right; right; refine ⟨?_, hP⟩; rw [← he, hX2, h]; grind
      · left; have := Rat.lt_of_le_of_ne hg (Ne.symm he); rw [h] at hX2; grind
  · have hg := g2 (Rat.not_le.1 hvx)
    rw [abs_of_nonneg (show 0 ≤ w - X by grind)]
    by_cases he : ((W : Rat) + 1) * u = w
    · exact Or.inr (Or.inl he)
    · left; have := Rat.lt_of_le_of_ne hg he; grind

/-- What the loop's choice of the last digit needs from a double, beyond the interval: the cases
in which dtoa.c:2697-2705 would keep the truncation at a tie whatever its parity (`c`), or round a
first digit 9 up to the upper endpoint although the truncation is as close (`a`), or break a tie
of a first digit 9 to `1`, an odd digit (`b`), never arise (`tieOK_of`). -/
structure TieOK (X lo hi : Rat) (ev : Bool) : Prop where
  le : lo ≤ hi
  a : ev = true → ∀ k : Int, (10 : Rat) ^ k ≤ lo + hi → X + hi = (10 : Rat) ^ (k + 1) → False
  b : ∀ k : Int, (10 : Rat) ^ k ≤ 2 * hi → 2 * X = 19 * (10 : Rat) ^ k → False
  c : ∀ (W : Nat) (k : Int), 2 * hi = (10 : Rat) ^ k → 2 * X = ((2 * W + 1 : Nat) : Rat) * (10 : Rat) ^ k → False

/-- `A * 10 ** n = B * 2 ** m` with `n >= 1` makes 5 divide `B`. -/
theorem five_dvd {A B n m : Nat} (hn : 1 ≤ n) (h : A * 10 ^ n = B * 2 ^ m) : B % 5 = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have h5 : 5 ∣ B * 2 ^ m := by
    rw [← h, Nat.pow_succ]
    exact ⟨A * 10 ^ n * 2, by rw [← Nat.mul_assoc]; omega⟩
  have hc : Nat.Coprime 5 (2 ^ m) := Nat.Coprime.pow_right m (by decide)
  exact Nat.mod_eq_zero_of_dvd (hc.dvd_of_dvd_mul_right h5)

/-- `N * 2 ** -t = B * 10 ** -n` cleared of denominators. -/
theorem clear_den {N B t n : Nat} (h : (N : Rat) * pw (-(t : Int)) = (B : Rat) * (10 : Rat) ^ (-(n : Int))) :
    N * 10 ^ n = B * 2 ^ t := by
  rw [pw_neg, pw_natCast, Dk.z10_neg] at h
  have h2 : ((2 ^ t : Nat) : Rat) ≠ 0 := Rat.ne_of_gt (by exact_mod_cast Nat.two_pow_pos t)
  have h10 : ((10 ^ n : Nat) : Rat) ≠ 0 := Rat.ne_of_gt (Dk.pos10 n)
  have e1 := Rat.inv_mul_cancel _ h2
  have e2 := Rat.inv_mul_cancel _ h10
  have : ((N * 10 ^ n : Nat) : Rat) = ((B * 2 ^ t : Nat) : Rat) := by
    rw [Rat.natCast_mul, Rat.natCast_mul]
    generalize ((2 ^ t : Nat) : Rat) = p at *
    generalize ((10 ^ n : Nat) : Rat) = q at *
    calc (N : Rat) * q = (N : Rat) * p⁻¹ * (p * q) := by grind
      _ = (B : Rat) * q⁻¹ * (p * q) := by rw [h]
      _ = (B : Rat) * p := by grind
  exact_mod_cast this

/-- A finite positive double satisfies `TieOK`: in `a` and `b` its significand would be at most
9, so `x` would be subnormal and `10 ** k` tiny, and clearing denominators makes 5 divide a power
of two (or 19 times one); in `c`, `2 * mant` would be odd. -/
theorem tieOK_of {x : F64} (hf : x.isFinite = true) (hs : x.sign = false) (ev : Bool) :
    TieOK x.toRat (loH x) (hiH x) ev := by
  have hX := toRat_pos_eq hf hs
  have h2 := hiH_eq x
  have hle := loH_le_hiH x
  have hc := mant_canon x
  have hp := pw_pos x.lsbExp
  have hsm : pw (-1074) < 1 := by decide +kernel
  have hneg : ∀ k : Int, (10 : Rat) ^ k ≤ pw (-1074) → k ≤ -1 := by
    intro k h
    apply Int.not_lt.1; intro hk
    have := Dk.ten_le (show 0 ≤ k by omega)
    have e : (10 : Rat) ^ (0 : Int) = 1 := by simp
    grind
  refine ⟨hle, fun _ k h1 h3 => ?_, fun k h1 h3 => ?_, fun W k h1 h3 => ?_⟩
  · have h4 : (10 : Rat) ^ k ≤ pw x.lsbExp := by grind
    have e10 : (10 : Rat) ^ (k + 1) = 10 * (10 : Rat) ^ k := by
      rw [DF.t10_succ]; congr 2; omega
    have hm : x.mant < 10 := by
      have : (x.mant : Rat) * pw x.lsbExp < ((10 : Nat) : Rat) * pw x.lsbExp := by push_cast; grind
      exact nat_mul_pw_lt this
    have hl : x.lsbExp = -1074 := by rcases hc with h | h <;> omega
    rw [hl] at h4
    have hk := hneg k h4
    have hhalf : hiH x = pw (-1075) := by unfold hiH; rw [hl]; rfl
    have hv : ((2 * x.mant + 1 : Nat) : Rat) * pw (-((1075 : Nat) : Int)) =
        ((1 : Nat) : Rat) * (10 : Rat) ^ (-(((-(k + 1)).toNat : Nat) : Int)) := by
      rw [show -(((-(k + 1)).toNat : Nat) : Int) = k + 1 by omega, ← h3, hX, hl, hhalf,
        pw_sub1 (-1074)]
      show _ * pw (-1075) = _
      push_cast
      grind
    have hk1 : k + 1 ≠ 0 := by
      intro h
      have := Dk.ten_le (show (-1 : Int) ≤ k by omega)
      have : pw (-1074) < (10 : Rat) ^ (-1 : Int) := by decide +kernel
      grind
    have := five_dvd (by omega) (clear_den hv)
    omega
  · have h4 : (10 : Rat) ^ k ≤ pw x.lsbExp := by grind
    have hm : 2 * x.mant < 20 := by
      have : ((2 * x.mant : Nat) : Rat) * pw x.lsbExp < ((20 : Nat) : Rat) * pw x.lsbExp := by
        push_cast; grind
      exact nat_mul_pw_lt this
    have hl : x.lsbExp = -1074 := by rcases hc with h | h <;> omega
    rw [hl] at h4
    have hk := hneg k h4
    have hv : ((2 * x.mant : Nat) : Rat) * pw (-((1074 : Nat) : Int)) =
        ((19 : Nat) : Rat) * (10 : Rat) ^ (-(((-k).toNat : Nat) : Int)) := by
      rw [show -(((-k).toNat : Nat) : Int) = k by omega]
      have e19 : ((19 : Nat) : Rat) = 19 := rfl
      have e2 : ((2 * x.mant : Nat) : Rat) = 2 * (x.mant : Rat) := by rw [Rat.natCast_mul]; rfl
      rw [e19, ← h3, hX, hl, e2, Rat.mul_assoc]
      rfl
    have := five_dvd (by omega) (clear_den hv)
    omega
  · rw [← h1, h2, hX] at h3
    have h5 : ((2 * x.mant : Nat) : Rat) * pw x.lsbExp = ((2 * W + 1 : Nat) : Rat) * pw x.lsbExp := by
      rw [← h3]; push_cast; grind
    have h6 : ((2 * x.mant : Nat) : Rat) = ((2 * W + 1 : Nat) : Rat) := by
      have := congrArg (· * (pw x.lsbExp)⁻¹) h5
      simp only [Rat.mul_assoc, pw_mul_inv, Rat.mul_one] at this
      exact this
    have := Rat.natCast_inj.1 h6
    omega

/-! ## Bigint comparisons in the loop -/

open Dt in
theorem cmp_empty {b a : Bigint} (hb : b.x = []) (ha : Normal a) : cmp b a < 0 := by
  have hw : b.wds = 0 := by unfold Bigint.wds; rw [hb]; rfl
  have hSw : 0 < a.wds := List.length_pos_iff.2 ha.ne
  unfold cmp
  have : ((b.wds : Int) - a.wds != 0) = true := by simp; omega
  simp only [this, ↓reduceIte]; omega

theorem diffLoop_limbs : ∀ (a b : List Nat) (br : Nat), Limbs32 (diffLoop a b br)
  | [], _, _ => fun d hd => by simp [diffLoop] at hd
  | _ :: as, [], _ => by
    intro d hd
    simp only [diffLoop, List.mem_cons] at hd
    rcases hd with h | h
    · rw [h]; exact Nat.mod_lt _ (by decide)
    · exact diffLoop_limbs as [] _ d h
  | _ :: as, _ :: bs, _ => by
    intro d hd
    simp only [diffLoop, List.mem_cons] at hd
    rcases hd with h | h
    · rw [h]; exact Nat.mod_lt _ (by decide)
    · exact diffLoop_limbs as bs _ d h

open Dt in
/-- `diff(a, b)` with `b <= a` is a normalized Bigint. -/
theorem diff_normal {a b : Bigint} (ha : Normal a) (hb : Normal b) (h : b.val ≤ a.val) :
    Normal (diff a b) := by
  obtain ⟨c1, c2, c3⟩ := cmpSpec_proven a b ha hb
  have hv := (diffValue_proven a b ha hb).1
  unfold diff at hv ⊢
  by_cases h0 : cmp a b = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte]
    exact ⟨by intro d hd; simp at hd; omega, by simp, Or.inl rfl⟩
  · have h0' : (cmp a b == 0) = false := by simpa using h0
    have hgt : b.val < a.val := by
      rcases Nat.lt_or_eq_of_le h with h1 | h1
      · exact h1
      · exact absurd (c2.2 h1.symm) h0
    have hneg : ¬ cmp a b < 0 := fun hc => by have := c1.1 hc; omega
    simp only [h0', Bool.false_eq_true, ↓reduceIte, hneg] at hv ⊢
    have hn := trimHigh_normal (diffLoop_limbs a.x b.x 0) (x := diffLoop a.x b.x 0) (by
      have : (({ sign := false, x := trimHigh (diffLoop a.x b.x 0) } : Bigint)).val ≠ 0 := by omega
      rw [← trimHigh_val]; exact this)
    exact ⟨hn.limbs, hn.ne, hn.top⟩

/-! ## The shortest-digits loop -/

/-- No string of fewer than `n + 1` digits, `M * 10 ** e` with `M < 10 ** n`, lies in the
interval. -/
def NoShortV (X lo hi : Rat) (ev : Bool) (n : Nat) : Prop :=
  ∀ (M : Nat) (e : Int), M < 10 ^ n → ¬ InIv X lo hi ev ((M : Rat) * (10 : Rat) ^ e)

theorem noShortV_mono {X lo hi : Rat} {ev : Bool} {n m : Nat} (h : NoShortV X lo hi ev n) (hm : m ≤ n) :
    NoShortV X lo hi ev m :=
  fun M e hM => h M e (Nat.lt_of_lt_of_le hM (Nat.pow_le_pow_right (by decide) hm))

theorem divmul_lt {a b Sv u : Rat} (hS : 0 < Sv) (hu : 0 < u) : a / Sv * u < b / Sv * u ↔ a < b := by
  have hp : 0 < (Sv)⁻¹ * u := Rat.mul_pos (Rat.inv_pos.2 hS) hu
  rw [Rat.div_def, Rat.div_def, Rat.mul_assoc, Rat.mul_assoc]
  constructor
  · intro h; exact Rat.lt_of_mul_lt_mul_right h (Rat.le_of_lt hp)
  · intro h; exact Rat.mul_lt_mul_of_pos_right h hp

theorem divmul_eq {a b Sv u : Rat} (hS : 0 < Sv) (hu : 0 < u) : a / Sv * u = b / Sv * u ↔ a = b := by
  have hp : 0 < (Sv)⁻¹ * u := Rat.mul_pos (Rat.inv_pos.2 hS) hu
  rw [Rat.div_def, Rat.div_def, Rat.mul_assoc, Rat.mul_assoc]
  constructor
  · intro h
    rcases Rat.mul_eq_zero.1 (show (a - b) * ((Sv)⁻¹ * u) = 0 by grind) with h1 | h1
    · grind
    · exact absurd h1 (Rat.ne_of_gt hp)
  · intro h; rw [h]

/-- With `X = (W + B / S) * u`, `lo = L / S * u`, the truncation `W * u` lies in the interval
exactly when `B < L`, or `B = L` and the endpoints count. -/
theorem w_in {X lo hi u : Rat} {ev : Bool} {W B L Sv : Nat} (hS : 0 < Sv) (hu : 0 < u) (hhi : 0 < hi)
    (hX : X = ((W : Rat) + (B : Rat) / (Sv : Rat)) * u) (hlo : lo = (L : Rat) / (Sv : Rat) * u) :
    InIv X lo hi ev ((W : Rat) * u) ↔ (B < L ∨ (B = L ∧ ev = true)) := by
  have hSv : (0 : Rat) < (Sv : Rat) := by exact_mod_cast hS
  have e1 : X - lo = (W : Rat) * u + ((B : Rat) / (Sv : Rat) * u - (L : Rat) / (Sv : Rat) * u) := by
    rw [hX, hlo]; grind
  have hB0 : 0 ≤ (B : Rat) / (Sv : Rat) * u :=
    Rat.mul_nonneg (by rw [Rat.div_def]; exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.2 hSv))) (Rat.le_of_lt hu)
  have hWX : (W : Rat) * u ≤ X := by rw [hX]; grind
  have hlt := divmul_lt (a := (B : Rat)) (b := (L : Rat)) hSv hu
  have heq := divmul_eq (a := (B : Rat)) (b := (L : Rat)) hSv hu
  unfold InIv
  rw [e1]
  constructor
  · rintro ⟨h1, -⟩
    rcases h1 with h1 | ⟨h1, he⟩
    · left; have : (B : Rat) / (Sv : Rat) * u < (L : Rat) / (Sv : Rat) * u := by grind
      exact_mod_cast hlt.1 this
    · right; refine ⟨?_, he⟩
      have : (B : Rat) / (Sv : Rat) * u = (L : Rat) / (Sv : Rat) * u := by grind
      exact_mod_cast heq.1 this
  · intro h
    refine ⟨?_, Or.inl (by grind)⟩
    rcases h with h | ⟨h, he⟩
    · left; have := hlt.2 (by exact_mod_cast h); grind
    · right; refine ⟨?_, he⟩; rw [h]; grind

/-- With `X = (W + B / S) * u`, `hi = H / S * u` and `B < S`, the round-up `(W + 1) * u` lies
in the interval exactly when `S < H + B`, or `S = H + B` and the endpoints count. -/
theorem u_in {X lo hi u : Rat} {ev : Bool} {W B H Sv : Nat} (hS : 0 < Sv) (hu : 0 < u) (hlo0 : 0 < lo)
    (hB : B < Sv) (hX : X = ((W : Rat) + (B : Rat) / (Sv : Rat)) * u) (hhi : hi = (H : Rat) / (Sv : Rat) * u) :
    InIv X lo hi ev (((W : Rat) + 1) * u) ↔ (Sv < H + B ∨ (Sv = H + B ∧ ev = true)) := by
  have hSv : (0 : Rat) < (Sv : Rat) := by exact_mod_cast hS
  have hSne : (Sv : Rat) ≠ 0 := Rat.ne_of_gt hSv
  have e1 : ((W : Rat) + 1) * u = X + ((Sv : Rat) / (Sv : Rat) * u - (B : Rat) / (Sv : Rat) * u) := by
    rw [hX, Rat.div_def (Sv : Rat), Rat.mul_inv_cancel _ hSne]; grind
  have hBS : (B : Rat) / (Sv : Rat) * u < (Sv : Rat) / (Sv : Rat) * u := (divmul_lt hSv hu).2 (by exact_mod_cast hB)
  have hlt := divmul_lt (a := (Sv : Rat)) (b := ((H + B : Nat) : Rat)) hSv hu
  have heq := divmul_eq (a := (Sv : Rat)) (b := ((H + B : Nat) : Rat)) hSv hu
  have eHB : ((H + B : Nat) : Rat) / (Sv : Rat) * u = (H : Rat) / (Sv : Rat) * u + (B : Rat) / (Sv : Rat) * u := by
    push_cast; rw [Rat.div_def, Rat.div_def, Rat.div_def]; grind
  rw [eHB] at hlt heq
  unfold InIv
  rw [e1, hhi]
  constructor
  · rintro ⟨-, h1⟩
    rcases h1 with h1 | ⟨h1, he⟩
    · left; have := hlt.1 (by grind); exact_mod_cast this
    · right; refine ⟨?_, he⟩; have := heq.1 (by grind); exact_mod_cast this
  · intro h
    refine ⟨Or.inl (by grind), ?_⟩
    rcases h with h | ⟨h, he⟩
    · left; have := hlt.2 (by exact_mod_cast h); grind
    · right; refine ⟨?_, he⟩; have := heq.2 (by exact_mod_cast h); grind

theorem revVal_cons (d : Nat) (s : List Nat) : DF.revVal (d :: s) = 10 * DF.revVal s + (d - 48) := rfl

theorem revVal_lt10 : ∀ s : List Nat, DF.AllDig s → DF.revVal s < 10 ^ s.length
  | [], _ => by simp [DF.revVal]
  | d :: s, h => by
    have hd := h d (by simp)
    simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq] at hd
    have := revVal_lt10 s (fun c hc => h c (by simp [hc]))
    simp only [DF.revVal, List.length_cons, Nat.pow_succ]
    omega

open Dt D2 in
/-- The shortest-digits loop of dtoa.c:2686-2753. Entering a step with digits `s` written,
`X = (10 * s + b / S) * u` (`u = 10 ** (k - len s)`, the unit of the next digit), the half
gaps `lo = mlo / S * u` and `hi = mhi / S * u`, no string of `len s` digits or fewer in the
interval, and `S <= mlo * 10 ** n`: the loop returns within `n + 1` more steps a digit string
in the interval, of at most `len s + 1` digits, so that no shorter string is in it, and the
closest to `X` of those as short, ties to the even last digit (`NearR`). -/
theorem shortestDigits_val {S : Bigint} (hS : Normal S) (h27 : 2 ^ 27 ≤ S.top) (h28 : S.top < 2 ^ 28)
    (ev : Bool) {X lo hi : Rat} (hlo : 0 < lo) (hhi : 0 < hi) (hT : TieOK X lo hi ev) (k : Int)
    (hK : (10 : Rat) ^ k ≤ X) :
    ∀ (fuel n : Nat) (b mlo mhi : Bigint) (s : List Nat), n < fuel →
    Limbs32 b.x → (b.wds ≤ 1 ∨ b.top ≠ 0) → b.val < 10 * S.val → Normal mlo → Normal mhi →
    DF.AllDig s →
    X = (((DF.revVal s * 10 : Nat) : Rat) + (b.val : Rat) / (S.val : Rat)) * (10 : Rat) ^ (k - s.length) →
    lo = (mlo.val : Rat) / (S.val : Rat) * (10 : Rat) ^ (k - s.length) →
    hi = (mhi.val : Rat) / (S.val : Rat) * (10 : Rat) ^ (k - s.length) →
    S.val ≤ mlo.val * 10 ^ n → NoShortV X lo hi ev s.length →
    ∃ r, shortestDigits S ev fuel b mlo mhi s k = some r ∧ DF.AllDig r.1 ∧
      InIv X lo hi ev (DF.outVal r) ∧ NoShortV X lo hi ev (r.1.length - 1) ∧ NearR X lo hi ev r := by
  have hSpos : 0 < S.val := val_pos_of_top hS.limbs (by omega)
  have hSR : (0 : Rat) < (S.val : Rat) := by exact_mod_cast hSpos
  intro fuel
  induction fuel with
  | zero => intro n _ _ _ _ hf; omega
  | succ f ih =>
    intro n b mlo mhi s hf hl ht hb hmlo hmhi hs hX hLo hHi hn hns
    have hq := quoremSpec_proven b S hl ht hS h27 h28 hb
    unfold shortestDigits
    generalize quorem b S = r at hq ⊢
    obtain ⟨q, b1⟩ := r
    obtain ⟨hq1, hv, hl1, ht1⟩ := hq
    simp only at hq1 hv hl1 ht1 ⊢
    have hq10 : q < 10 := by rw [hq1]; exact (Nat.div_lt_iff_lt_mul hSpos).2 (by omega)
    have hB1 : b1.val < S.val := by rw [hv]; exact Nat.mod_lt _ hSpos
    have hdig : isDigit (q + 48) = true := by simp [isDigit]; omega
    have hs' := DF.allDig_cons hdig hs
    have hrv : DF.revVal ((q + 48) :: s) = DF.revVal s * 10 + q := by rw [revVal_cons]; omega
    generalize hu : (10 : Rat) ^ (k - s.length) = u at hX hLo hHi
    have hu0 : 0 < u := by rw [← hu]; exact DF.t10_pos _
    have hsplit := DF.div_split b.val S.val hSpos
    rw [← hq1, ← hv] at hsplit
    have hX' : X = (((DF.revVal s * 10 + q : Nat) : Rat) + (b1.val : Rat) / (S.val : Rat)) * u := by
      rw [hX, hsplit]; push_cast; grind
    have hmlo0 : 0 < mlo.val := Nat.pos_of_ne_zero fun h => by
      rw [h] at hLo; simp at hLo; grind
    have hWin := w_in (ev := ev) hSpos hu0 hhi hX' hLo
    have hUin := u_in (ev := ev) hSpos hu0 hlo hB1 hX' hHi
    -- the values of the three possible results
    have ov : ∀ d, DF.outVal (d :: s, k) = ((DF.revVal (d :: s) : Nat) : Rat) * u := by
      intro d; simp only [DF.outVal, List.length_cons]; rw [← hu]
      congr 1; exact DF.t10_eq (by push_cast; omega)
    have oW : DF.outVal ((q + 48) :: s, k) = ((DF.revVal s * 10 + q : Nat) : Rat) * u := by
      rw [ov, hrv]
    have oU : q < 9 → DF.outVal ((q + 48 + 1) :: s, k) = (((DF.revVal s * 10 + q : Nat) : Rat) + 1) * u := by
      intro h9; rw [ov, revVal_cons]
      have : (q + 48 + 1 - 48 : Nat) = q + 1 := by omega
      rw [this]; push_cast; grind
    have h57 : isDigit 57 = true := by decide
    have oR : q = 9 → DF.outVal (bumpUp (57 :: s) k) = (((DF.revVal s * 10 + q : Nat) : Rat) + 1) * u := by
      intro h9
      rw [DF.bumpUp_val (57 :: s) k (by simp) (DF.allDig_cons h57 hs), ← hu, revVal_cons]
      simp only [List.length_cons]
      rw [DF.t10_eq (show k + 1 - ((s.length + 1 : Nat) : Int) = k - s.length by push_cast; omega)]
      push_cast; rw [h9]; grind
    have lR := bumpUp_ok (57 :: s) k (by simp) (DF.allDig_cons h57 hs)
    simp only [List.length_cons] at lR
    -- the closest of the two candidates, by `2 * b` against `S`
    have hρ0 : (0 : Rat) ≤ (b1.val : Rat) / (S.val : Rat) := by
      rw [Rat.div_def]; exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.2 hSR))
    have hρ1 : (b1.val : Rat) / (S.val : Rat) < 1 := by
      rw [Rat.div_lt_iff hSR, Rat.one_mul]; exact_mod_cast hB1
    have hu' : u = (10 : Rat) ^ (k + 1 - ((s.length + 1 : Nat) : Int)) := by
      rw [← hu]; exact DF.t10_eq (by push_cast; omega)
    have hlt2 : 2 * b1.val < S.val → (b1.val : Rat) / (S.val : Rat) < 1 / 2 := by
      intro h
      have h' : ((2 * b1.val : Nat) : Rat) < (S.val : Rat) := by exact_mod_cast h
      push_cast at h'
      rw [Rat.div_lt_iff hSR]; grind
    have hgt2 : S.val < 2 * b1.val → 1 / 2 < (b1.val : Rat) / (S.val : Rat) := by
      intro h
      have h' : (S.val : Rat) < ((2 * b1.val : Nat) : Rat) := by exact_mod_cast h
      push_cast at h'
      rw [Rat.lt_div_iff hSR]; grind
    have heq2 : 2 * b1.val = S.val → (b1.val : Rat) / (S.val : Rat) = 1 / 2 := by
      intro h
      have h' : ((2 * b1.val : Nat) : Rat) = (S.val : Rat) := by exact_mod_cast h
      push_cast at h'
      have := Rat.mul_inv_cancel _ (Rat.ne_of_gt hSR)
      rw [Rat.div_def]; grind
    have nW' : (InIv X lo hi ev ((((DF.revVal s * 10 + q : Nat) : Rat) + 1) * u) →
          2 * b1.val < S.val ∨ (2 * b1.val = S.val ∧ q % 2 = 0)) →
        NearR X lo hi ev ((q + 48) :: s, k) := by
      intro h
      unfold NearR; rw [oW]
      rw [hu'] at hX' h ⊢
      exact near_down hlo hρ0 hρ1 hX' hK (by simp) (fun hi => (h hi).elim (fun h => Or.inl (hlt2 h))
        (fun h => Or.inr ⟨heq2 h.1, fun c hc => by simp at hc; omega⟩))
    have nU' : q < 9 → (InIv X lo hi ev (((DF.revVal s * 10 + q : Nat) : Rat) * u) →
          S.val < 2 * b1.val ∨ (2 * b1.val = S.val ∧ q % 2 = 1)) →
        NearR X lo hi ev ((q + 48 + 1) :: s, k) := by
      intro h9 h
      unfold NearR; rw [oU h9]
      rw [hu'] at hX' h ⊢
      exact near_up hhi hρ0 hρ1 hX' hK (by simp) (fun hi => (h hi).elim (fun h => Or.inl (hgt2 h))
        (fun h => Or.inr ⟨heq2 h.1, fun c hc => by simp at hc; omega⟩))
    have nR' : q = 9 → (InIv X lo hi ev (((DF.revVal s * 10 + q : Nat) : Rat) * u) → S.val < 2 * b1.val) →
        NearR X lo hi ev (bumpUp (57 :: s) k) := by
      intro h9 h
      unfold NearR; rw [oR h9]
      rw [hu'] at hX' h ⊢
      exact near_up hhi hρ0 hρ1 hX' hK lR.2 (fun hi => Or.inl (hgt2 (h hi)))
    -- a digit 9 rounded up is a shorter string, so it happens only at the first digit
    have hnil : q = 9 → InIv X lo hi ev ((((DF.revVal s * 10 + q : Nat) : Rat) + 1) * u) → s = [] := by
      intro h9 hU
      apply Classical.byContradiction; intro hne
      have hl0 : 0 < s.length := List.length_pos_iff.2 hne
      have hrl := revVal_lt10 s hs
      have hu10 : (10 : Rat) ^ (k + 1 - (s.length : Int)) = 10 * u := by
        rw [DF.t10_succ, ← hu]; exact congrArg _ (DF.t10_eq (by omega))
      have hval : (((DF.revVal s * 10 + q : Nat) : Rat) + 1) * u =
          ((DF.revVal s + 1 : Nat) : Rat) * (10 : Rat) ^ (k + 1 - (s.length : Int)) := by
        rw [hu10, h9]; push_cast; grind
      rw [hval] at hU
      by_cases hc : DF.revVal s + 1 < 10 ^ s.length
      · exact hns _ _ hc hU
      · rw [show DF.revVal s + 1 = 10 ^ s.length by omega, ← Dk.z10_nat, ← DF.t10_add] at hU
        refine hns 1 ((s.length : Int) + (k + 1 - (s.length : Int))) ?_ (by simpa using hU)
        exact Nat.one_lt_pow (by omega) (by decide)
    -- at a first digit 9 the two candidates are never equally close
    have hnoTie : q = 9 → S.val < mhi.val + b1.val → 2 * b1.val = S.val → False := by
      intro h9 h1 h2
      have hs0 := hnil h9 (hUin.2 (Or.inl h1))
      subst hs0
      simp only [List.length_nil, Int.natCast_zero, Int.sub_zero] at hu
      have h3 : ((S.val : Nat) : Rat) ≤ ((2 * mhi.val : Nat) : Rat) := by exact_mod_cast (show S.val ≤ 2 * mhi.val by omega)
      have h4 := Rat.mul_le_mul_of_nonneg_right h3 (Rat.le_of_lt (Rat.mul_pos (Rat.inv_pos.2 hSR) hu0))
      have hc := Rat.mul_inv_cancel _ (Rat.ne_of_gt hSR)
      apply hT.b k
      · rw [hu, hHi, Rat.div_def]; push_cast at h4; grind
      · rw [hu, hX', heq2 h2, h9]; simp only [DF.revVal]; push_cast; grind
    -- finishing: a result in the interval, of at most `len s + 1` digits
    have fin : ∀ r : List Nat × Int, DF.AllDig r.1 → r.1.length ≤ s.length + 1 →
        InIv X lo hi ev (DF.outVal r) → NearR X lo hi ev r →
        ∃ r', some r = some r' ∧ DF.AllDig r'.1 ∧ InIv X lo hi ev (DF.outVal r') ∧
          NoShortV X lo hi ev (r'.1.length - 1) ∧ NearR X lo hi ev r' :=
      fun r h1 h2 h3 h4 => ⟨r, rfl, h1, h3, noShortV_mono hns (by omega), h4⟩
    have finW : InIv X lo hi ev (((DF.revVal s * 10 + q : Nat) : Rat) * u) →
        NearR X lo hi ev ((q + 48) :: s, k) →
        ∃ r', some ((q + 48) :: s, k) = some r' ∧ DF.AllDig r'.1 ∧ InIv X lo hi ev (DF.outVal r') ∧
          NoShortV X lo hi ev (r'.1.length - 1) ∧ NearR X lo hi ev r' := fun h h' =>
      fin _ hs' (by simp) (by rw [oW]; exact h) h'
    have finU : q < 9 → InIv X lo hi ev ((((DF.revVal s * 10 + q : Nat) : Rat) + 1) * u) →
        NearR X lo hi ev ((q + 48 + 1) :: s, k) →
        ∃ r', some ((q + 48 + 1) :: s, k) = some r' ∧ DF.AllDig r'.1 ∧ InIv X lo hi ev (DF.outVal r') ∧
          NoShortV X lo hi ev (r'.1.length - 1) ∧ NearR X lo hi ev r' := fun h9 h h' =>
      fin _ (DF.allDig_cons (by simp [isDigit]; omega) hs) (by simp) (by rw [oU h9]; exact h) h'
    have finR : q = 9 → InIv X lo hi ev ((((DF.revVal s * 10 + q : Nat) : Rat) + 1) * u) →
        NearR X lo hi ev (bumpUp (57 :: s) k) →
        ∃ r', some (bumpUp (57 :: s) k) = some r' ∧ DF.AllDig r'.1 ∧ InIv X lo hi ev (DF.outVal r') ∧
          NoShortV X lo hi ev (r'.1.length - 1) ∧ NearR X lo hi ev r' := fun h9 h h' =>
      fin _ lR.1 lR.2 (by rw [oR h9]; exact h) h'
    -- `j1`: `0 < j1` exactly when the round-up is strictly inside, and `j1 = 0` only at the endpoint
    have hdl := diffValue_proven S mhi hS hmhi
    by_cases hemp : b1.x = []
    · -- `b` is zero with no limbs: `j < 0`, and `j1 = 0` cannot happen
      have hb10 : b1.val = 0 := by unfold Bigint.val; rw [hemp]; rfl
      have hj : cmp b1 mlo < 0 := cmp_empty hemp hmlo
      have hz : b1.isZero = true := by simp [Bigint.isZero, Bigint.x0, Bigint.wds, hemp]
      have hj1 : (if (diff S mhi).sign then (1 : Int) else cmp b1 (diff S mhi)) ≠ 0 := by
        split
        · decide
        · rename_i hsg
          have : mhi.val ≤ S.val := by
            apply Nat.not_lt.1; intro c; exact hsg (hdl.2.2 c)
          exact Int.ne_of_lt (cmp_empty hemp (diff_normal hS hmhi this))
      have hW : InIv X lo hi ev (((DF.revVal s * 10 + q : Nat) : Rat) * u) := hWin.2 (Or.inl (by omega))
      generalize (if (diff S mhi).sign then (1 : Int) else cmp b1 (diff S mhi)) = j1 at hj1 ⊢
      generalize cmp b1 mlo = j at hj ⊢
      have c1 : (j1 == 0 && ev) = false := by simp; intro h; exact absurd h hj1
      have c2 : (decide (j < 0) || (j == 0 && ev)) = true := by simp [hj]
      simp only [c1, c2, hz, Bool.false_eq_true, ↓reduceIte]
      exact finW hW (nW' fun _ => Or.inl (by omega))
    · have hb1n : Normal b1 := ⟨hl1, hemp, by
        rcases ht1 with h | h
        · left; have := List.length_pos_iff.2 hemp; unfold Bigint.wds at *; omega
        · right; exact h⟩
      obtain ⟨j_lt, j_eq, j_gt⟩ := cmpSpec_proven b1 mlo hb1n hmlo
      have hJ1 : ∀ j1 : Int, (if (diff S mhi).sign then (1 : Int) else cmp b1 (diff S mhi)) = j1 →
          (0 < j1 ↔ S.val < mhi.val + b1.val) ∧ (j1 = 0 ↔ S.val = mhi.val + b1.val) := by
        intro j1 hj1
        subst hj1
        split
        · rename_i hsg
          have := hdl.2.1 hsg
          refine ⟨⟨fun _ => by omega, fun _ => by decide⟩, ⟨fun h => absurd h (by decide), fun h => by omega⟩⟩
        · rename_i hsg
          have hle : mhi.val ≤ S.val := by
            apply Nat.not_lt.1; intro c; exact hsg (hdl.2.2 c)
          obtain ⟨d1, d2, d3⟩ := cmpSpec_proven b1 (diff S mhi) hb1n (diff_normal hS hmhi hle)
          have hdv : (diff S mhi).val = S.val - mhi.val := by
            have := hdl.1; rw [Nat.min_eq_right hle, Nat.max_eq_left hle] at this; omega
          rw [hdv] at d1 d2 d3
          exact ⟨⟨fun h => by have := d3.1 h; omega, fun h => d3.2 (by omega)⟩,
            ⟨fun h => by have := d2.1 h; omega, fun h => d2.2 (by omega)⟩⟩
      obtain ⟨j1_gt, j1_eq⟩ := hJ1 _ rfl
      generalize (if (diff S mhi).sign then (1 : Int) else cmp b1 (diff S mhi)) = j1 at j1_gt j1_eq ⊢
      generalize cmp b1 mlo = j at j_lt j_eq j_gt ⊢
      split
      · -- `j1 == 0` with even: the round-up is the upper endpoint
        rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        have hS1 := j1_eq.1 hc.1
        have hU := hUin.2 (Or.inr ⟨hS1, hc.2⟩)
        split
        · rename_i h9
          have h9' : q = 9 := by simp at h9; omega
          refine finR h9' hU (nR' h9' fun hD => ?_)
          -- `x + hi` would be `10 ** (k + 1)` with `9 * 10 ** k` in the interval
          exfalso
          have hs0 := hnil h9' hU
          subst hs0
          simp only [List.length_nil, Int.natCast_zero, Int.sub_zero] at hu
          have hD' : b1.val ≤ mlo.val := by rcases hWin.1 hD with h | h <;> omega
          have h3 : ((S.val : Nat) : Rat) ≤ ((mlo.val + mhi.val : Nat) : Rat) := by
            exact_mod_cast (show S.val ≤ mlo.val + mhi.val by omega)
          have h4 := Rat.mul_le_mul_of_nonneg_right h3 (Rat.le_of_lt (Rat.mul_pos (Rat.inv_pos.2 hSR) hu0))
          have hcc := Rat.mul_inv_cancel _ (Rat.ne_of_gt hSR)
          have h5 : (S.val : Rat) = (mhi.val : Rat) + (b1.val : Rat) := by exact_mod_cast hS1
          apply hT.a hc.2 k
          · rw [hu, hLo, hHi, Rat.div_def, Rat.div_def]; push_cast at h4; grind
          · have e10 : (10 : Rat) ^ (k + 1) = 10 * u := by
              rw [DF.t10_succ, ← hu]; congr 2; omega
            rw [e10, hHi, hX', h9', Rat.div_def, Rat.div_def]; simp only [DF.revVal]; push_cast
            have : (S.val : Rat) * (S.val : Rat)⁻¹ * u = ((mhi.val : Rat) + (b1.val : Rat)) * (S.val : Rat)⁻¹ * u := by
              rw [← h5]
            grind
        · rename_i h9
          have h9' : q < 9 := by simp at h9; omega
          split
          · rename_i hj
            have := j_gt.1 hj
            exact finU h9' hU (nU' h9' fun hD => by rcases hWin.1 hD with h | h <;> omega)
          · rename_i hj
            have hD : b1.val < mlo.val ∨ (b1.val = mlo.val ∧ ev = true) := by
              rcases Int.lt_or_eq_of_le (Int.not_lt.1 hj) with h | h
              · left; exact j_lt.1 h
              · right; exact ⟨j_eq.1 h, hc.2⟩
            refine finW (hWin.2 hD) (nW' fun _ => ?_)
            -- `b <= mlo <= mhi = S - b`; `b = S - b` would put `x` halfway with a gap of one unit
            have hlh : mlo.val ≤ mhi.val := by
              have h1 := hT.le
              rw [hLo, hHi] at h1
              apply Nat.not_lt.1; intro h2
              have := (divmul_lt hSR hu0).2 (show ((mhi.val : Nat) : Rat) < ((mlo.val : Nat) : Rat) by exact_mod_cast h2)
              grind
            by_cases h2 : 2 * b1.val = S.val
            · exfalso
              have hcc := Rat.mul_inv_cancel _ (Rat.ne_of_gt hSR)
              have h3 : 2 * (mhi.val : Rat) = (S.val : Rat) := by
                exact_mod_cast (show 2 * mhi.val = S.val by omega)
              apply hT.c (DF.revVal s * 10 + q) (k - s.length)
              · rw [hu, hHi, Rat.div_def]
                have : 2 * (mhi.val : Rat) * (S.val : Rat)⁻¹ * u = (S.val : Rat) * (S.val : Rat)⁻¹ * u := by rw [h3]
                grind
              · rw [hu, hX', heq2 h2]; push_cast; grind
            · left; omega
      · rename_i hc0
        split
        · -- the truncation is inside
          rename_i hc
          have hW : InIv X lo hi ev (((DF.revVal s * 10 + q : Nat) : Rat) * u) := by
            apply hWin.2
            simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at hc
            rcases hc with h | ⟨h, he⟩
            · left; exact j_lt.1 h
            · right; exact ⟨j_eq.1 h, he⟩
          split
          · rename_i hz
            have hz0 : b1.val = 0 := isZero_val hz
            exact finW hW (nW' fun _ => Or.inl (by omega))
          · split
            · rename_i hj1
              have hU := hUin.2 (Or.inl (j1_gt.1 hj1))
              obtain ⟨-, k_eq, k_gt⟩ := cmpSpec_proven (lshift b1 1) S (lshift_normal hb1n _) hS
              have hsv : (lshift b1 1).val = b1.val * 2 := by
                rw [lshiftValue_proven _ _ hb1n.limbs]
              obtain ⟨k_lt, -, -⟩ := cmpSpec_proven (lshift b1 1) S (lshift_normal hb1n _) hS
              rw [hsv] at k_eq k_gt k_lt
              generalize cmp (lshift b1 1) S = j2 at k_eq k_gt k_lt ⊢
              split
              · rename_i hj2
                simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at hj2
                have h2 : S.val < 2 * b1.val ∨ (2 * b1.val = S.val ∧ q % 2 = 1) := by
                  rcases hj2 with h | ⟨h, ho⟩
                  · left; have := k_gt.1 h; omega
                  · right; have := k_eq.1 h; omega
                split
                · rename_i h9
                  have h9' : q = 9 := by simp at h9; omega
                  refine finR h9' hU (nR' h9' fun _ => ?_)
                  rcases h2 with h | ⟨h, -⟩
                  · exact h
                  · exact (hnoTie h9' (j1_gt.1 hj1) h).elim
                · rename_i h9
                  have h9' : q < 9 := by simp at h9; omega
                  exact finU h9' hU (nU' h9' fun _ => h2)
              · rename_i hj2
                simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq, not_or,
                  not_and] at hj2
                refine finW hW (nW' fun _ => ?_)
                rcases Int.lt_or_eq_of_le (Int.not_lt.1 hj2.1) with h | h
                · left; have := k_lt.1 h; omega
                · right; have := k_eq.1 h; have := hj2.2 h; omega
            · rename_i hj1
              refine finW hW (nW' fun hU => ?_)
              exfalso
              simp only [Bool.and_eq_true, beq_iff_eq, not_and] at hc0
              rcases hUin.1 hU with h | ⟨h, he⟩
              · exact hj1 (j1_gt.2 h)
              · exact hc0 (j1_eq.2 h) he
        · rename_i hc
          split
          · rename_i hj1
            have hU := hUin.2 (Or.inl (j1_gt.1 hj1))
            have nD : ¬ InIv X lo hi ev (((DF.revVal s * 10 + q : Nat) : Rat) * u) := by
              simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq, not_or,
                not_and] at hc
              rw [hWin]; intro h
              rcases h with h | ⟨h, he⟩
              · exact hc.1 (j_lt.2 h)
              · exact hc.2 (j_eq.2 h) he
            split
            · rename_i h9
              have h9' : q = 9 := by simp at h9; omega
              exact finR h9' hU (nR' h9' fun h => absurd h nD)
            · rename_i h9
              have h9' : q < 9 := by simp at h9; omega
              exact finU h9' hU (nU' h9' fun h => absurd h nD)
          · -- neither is inside: one more digit
            rename_i hj1
            simp only [Bool.and_eq_true, beq_iff_eq, not_and] at hc0
            simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq, not_or,
              not_and] at hc
            have nW : ¬ InIv X lo hi ev (((DF.revVal s * 10 + q : Nat) : Rat) * u) := by
              rw [hWin]; intro h
              rcases h with h | ⟨h, he⟩
              · exact hc.1 (j_lt.2 h)
              · exact hc.2 (j_eq.2 h) he
            have nU : ¬ InIv X lo hi ev ((((DF.revVal s * 10 + q : Nat) : Rat) + 1) * u) := by
              rw [hUin]; intro h
              rcases h with h | ⟨h, he⟩
              · exact hj1 (j1_gt.2 h)
              · exact hc0 (j1_eq.2 h) he
            have hge : mlo.val ≤ b1.val := by
              apply Nat.not_lt.1; intro h; exact hc.1 (j_lt.2 h)
            obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := by
              rcases n with _ | n'
              · simp at hn; omega
              · exact ⟨n', rfl⟩
            rw [hu'] at nW nU hX'
            have hns' := noShort_step hlo hhi hρ0 hρ1 hX' hK nW nU
            obtain ⟨sl, st⟩ := multadd_shape hl1 ht1
            have hu10 : u = 10 * (10 : Rat) ^ (k - ((q + 48) :: s).length) := by
              rw [← hu, List.length_cons, DF.t10_succ (k - s.length)]
              exact congrArg _ (DF.t10_eq (by push_cast; omega))
            obtain ⟨r, hr, hd, hin, hns2, hnr⟩ := ih n' (multadd b1 10 0) (multadd mlo 10 0) (multadd mhi 10 0)
              ((q + 48) :: s) (by omega) sl st (by rw [multadd_val]; omega)
              (multadd_normal hmlo (by decide) (by decide)) (multadd_normal hmhi (by decide) (by decide)) hs'
              (by rw [hX', ← hu', hu10, multadd_val, hrv]; push_cast; rw [Rat.div_def, Rat.div_def]; grind)
              (by rw [hLo, hu10, multadd_val]; push_cast; rw [Rat.div_def, Rat.div_def]; grind)
              (by rw [hHi, hu10, multadd_val]; push_cast; rw [Rat.div_def, Rat.div_def]; grind)
              (by rw [multadd_val]; rw [Nat.pow_succ] at hn; grind)
              (by simp only [List.length_cons]; exact hns')
            exact ⟨r, hr, hd, hin, hns2, hnr⟩

/-! ## Entering the loop -/

open Dt in
/-- The loop entered with `b / S * 10 ** k = X` and the two half gaps, `10 ** k <= X`, and
`X < 2 ** 54 * hi <= 2 ** 55 * lo` (a double has 53 bits, and the gap below is at least half
the gap above): it returns within its fuel of 40, as `S <= mlo * 10 ** 17`. -/
theorem loop_entry {S b mlo mhi : Bigint} (hS : Normal S) (h27 : 2 ^ 27 ≤ S.top) (h28 : S.top < 2 ^ 28)
    (ev : Bool) {X lo hi : Rat} (hlo : 0 < lo) (hhi : 0 < hi) (hT : TieOK X lo hi ev) (k : Int)
    (hK : (10 : Rat) ^ k ≤ X) (hb : Normal b) (hbS : b.val < 10 * S.val) (hmlo : Normal mlo) (hmhi : Normal mhi)
    (hX : X = (b.val : Rat) / (S.val : Rat) * (10 : Rat) ^ k)
    (hL : lo = (mlo.val : Rat) / (S.val : Rat) * (10 : Rat) ^ k)
    (hH : hi = (mhi.val : Rat) / (S.val : Rat) * (10 : Rat) ^ k)
    (hXhi : X < ((2 ^ 54 : Nat) : Rat) * hi) (hlohi : hi ≤ 2 * lo) (hXlo : lo < X) :
    ∃ r, shortestDigits S ev 40 b mlo mhi [] k = some r ∧ DF.AllDig r.1 ∧
      InIv X lo hi ev (DF.outVal r) ∧ NoShortV X lo hi ev (r.1.length - 1) ∧ NearR X lo hi ev r := by
  have hSpos : 0 < S.val := val_pos_of_top hS.limbs (by omega)
  have hSR : (0 : Rat) < (S.val : Rat) := by exact_mod_cast hSpos
  have hp := DF.t10_pos k
  have h17 : S.val ≤ mlo.val * 10 ^ 17 := by
    have a1 : (10 : Rat) ^ k < ((10 ^ 17 : Nat) : Rat) * lo := by
      have : ((2 ^ 54 : Nat) : Rat) * hi ≤ ((2 ^ 54 : Nat) : Rat) * (2 * lo) :=
        Rat.mul_le_mul_of_nonneg_left hlohi (by decide)
      have : ((2 ^ 54 : Nat) : Rat) * (2 * lo) ≤ ((10 ^ 17 : Nat) : Rat) * lo := by
        rw [← Rat.mul_assoc]
        exact Rat.mul_le_mul_of_nonneg_right (by exact_mod_cast (show 2 ^ 54 * 2 ≤ 10 ^ 17 by decide)) (Rat.le_of_lt hlo)
      grind
    rw [hL] at a1
    have e : ((10 ^ 17 : Nat) : Rat) * ((mlo.val : Rat) / (S.val : Rat) * (10 : Rat) ^ k) =
        ((mlo.val * 10 ^ 17 : Nat) : Rat) / (S.val : Rat) * (10 : Rat) ^ k := by
      push_cast; rw [Rat.div_def, Rat.div_def]; grind
    rw [e] at a1
    have a2 : (S.val : Rat) / (S.val : Rat) * (10 : Rat) ^ k < ((mlo.val * 10 ^ 17 : Nat) : Rat) / (S.val : Rat) * (10 : Rat) ^ k := by
      rw [Rat.div_def (S.val : Rat), Rat.mul_inv_cancel _ (Rat.ne_of_gt hSR), Rat.one_mul]; exact a1
    have := (divmul_lt hSR hp).1 a2
    have := Rat.natCast_lt_natCast.1 this
    omega
  have hns0 : NoShortV X lo hi ev ([] : List Nat).length := by
    intro M e hM hv
    have hM0 : M = 0 := by simpa using hM
    subst hM0
    obtain ⟨hL', -⟩ := hv
    simp at hL'
    grind
  exact shortestDigits_val hS h27 h28 ev hlo hhi hT k hK 40 17 b mlo mhi [] (by omega) hb.limbs
    (by rcases hb.top with h | h <;> omega) hbS hmlo hmhi (fun c hc => by simp at hc)
    (by simp [DF.revVal]; rw [Rat.zero_add]; exact hX) (by simpa using hL) (by simpa using hH) h17 hns0

theorem i2b1_val : (i2b 1).val = 1 := by decide

theorem ratio2 (A Bn : Nat) (a c : Int) (ha : 0 ≤ a) (hc : 0 ≤ c) (hB : 0 < Bn) :
    ((A * 2 ^ a.toNat : Nat) : Rat) / ((Bn * 2 ^ c.toNat : Nat) : Rat) = (A : Rat) * pw (a - c) / (Bn : Rat) := by
  have e1 : ((2 ^ a.toNat : Nat) : Rat) = pw a := by rw [← pw_natCast]; congr 1; omega
  have e2 : ((2 ^ c.toNat : Nat) : Rat) = pw c := by rw [← pw_natCast]; congr 1; omega
  have hBR : (Bn : Rat) ≠ 0 := Rat.ne_of_gt (by exact_mod_cast hB)
  rw [Rat.natCast_mul, Rat.natCast_mul, e1, e2, pw_sub, Rat.div_def, Rat.div_def, Rat.inv_mul_rev]
  grind

open Dt D2 in
/-- The multiple-precision path, dtoa.c:2543-2753, in modes 0 and 1 (`leftright`, `ilim = -1`):
`b / S`, `mlo / S` and `mhi / S` start as `x / 10 ** k` and the two half gaps over `10 ** k`
(the half unit `2 ** (be - i)` of dtoa.c:2546-2551, halved below at a power of two,
:2596-2607), through the `k_check` fix-up (:2631-2642), and the loop returns the shortest
string in the interval; its endpoints count only when `mode != 1 && !(word1(&u) & 1)`
(:2697, :2706-2707). -/
theorem dtoaBigLR_val (u : F64) (m : Nat) (hm : m = 0 ∨ m = 1) (b0 : Bigint) (be : Int) (bbits : Nat) (denorm kc : Bool)
    (b20 s20 : Int) (b5 s5 : Nat) (k0 : Int) (hb0 : Normal b0)
    (hb20 : 0 ≤ b20) (hs20 : 0 ≤ s20) (hs5 : s5 ≤ 1000) (hb5 : b5 < 1024)
    {X lo hi : Rat} (hT : ∀ ev, TieOK X lo hi ev)
    (hI : ∀ i0 : Int, (if denorm = true then be + ((Bias : Int) + ((P : Int) - 1) - 1 + 1)
        else 1 + (P : Int) - bbits) = i0 →
      1 ≤ i0 ∧ hi = pw (be - i0) ∧
      ∀ sc : Bool, (word1 u == 0 && (word0 u &&& Bndry_mask) == 0 &&
          (word0 u &&& (Exp_mask &&& 0xffefffff)) != 0) = sc →
        lo = pw (be - i0 - (if sc = true then 1 else 0)))
    (hsc : ((5 ^ b5 : Nat) : Rat) * pw (b20 - s20) / ((5 ^ s5 : Nat) : Rat) = pw be * (10 : Rat) ^ (-k0))
    (hX : X = (b0.val : Rat) * pw be)
    (hK1 : X < (10 : Rat) ^ (k0 + 1)) (hK0 : (10 : Rat) ^ (k0 - 1) ≤ X)
    (hKc : kc = false → (10 : Rat) ^ k0 ≤ X)
    (hXhi : X < ((2 ^ 54 : Nat) : Rat) * hi) (hlohi : hi ≤ 2 * lo) (hXlo : lo < X) :
    ∃ r, dtoaBigG u m true b0 be bbits denorm kc b20 s20 b5 s5 k0 (-1) (-1) 0 = some r ∧ DF.AllDig r.1 ∧
      InIv X lo hi (m != 1 && word1 u % 2 == 0) (DF.outVal r) ∧
      NoShortV X lo hi (m != 1 && word1 u % 2 == 0) (r.1.length - 1) ∧
      NearR X lo hi (m != 1 && word1 u % 2 == 0) r := by
  have hf : (m == 3 || m == 5) = false := by rcases hm with rfl | rfl <;> rfl
  unfold dtoaBigG
  simp only [hf, Bool.or_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and, Bool.and_false, Nat.sub_self,
    bne_self_eq_false]
  generalize hI0 : (if denorm = true then be + ((Bias : Int) + ((P : Int) - 1) - 1 + 1)
    else 1 + (P : Int) - bbits) = i0
  obtain ⟨hi01, hhi, hlo⟩ := hI i0 hI0
  generalize hSC : (word1 u == 0 && (word0 u &&& Bndry_mask) == 0 &&
    (word0 u &&& (Exp_mask &&& 0xffefffff)) != 0) = sc
  have hlo' := hlo sc hSC
  clear hlo hI hI0 hSC
  have hlo0 : 0 < lo := by rw [hlo']; exact pw_pos _
  have hhi0 : 0 < hi := by rw [hhi]; exact pw_pos _
  have hT : ∀ T : Int × Int × Int, (if (decide (0 < b20) && decide (0 < s20 + i0)) = true then
        (b20 + i0 - min b20 (s20 + i0), b20 - min b20 (s20 + i0), s20 + i0 - min b20 (s20 + i0))
        else (b20 + i0, b20, s20 + i0)) = T →
      0 ≤ T.1 ∧ 0 ≤ T.2.1 ∧ 0 ≤ T.2.2 ∧ T.1 - T.2.2 = b20 - s20 ∧ T.2.1 - T.2.2 = b20 - s20 - i0 := by
    intro T h; subst h; split <;> simp <;> omega
  generalize hTT : (if (decide (0 < b20) && decide (0 < s20 + i0)) = true then
        (b20 + i0 - min b20 (s20 + i0), b20 - min b20 (s20 + i0), s20 + i0 - min b20 (s20 + i0))
        else (b20 + i0, b20, s20 + i0)) = T
  obtain ⟨t1, t2, t3, t4, t5⟩ := hT T hTT
  obtain ⟨b22, m21, s22⟩ := T
  simp only at t1 t2 t3 t4 t5
  clear hTT hT
  have hBMf : ∀ BM : Bigint × Bigint, (if 0 < b5 then
      ((if 0 < b5 then (mult (pow5mult (i2b 1) b5) b0, pow5mult (i2b 1) b5) else (b0, i2b 1)).fst,
        (if 0 < b5 then (mult (pow5mult (i2b 1) b5) b0, pow5mult (i2b 1) b5) else (b0, i2b 1)).snd)
      else (b0, i2b 1)) = BM →
      Normal BM.1 ∧ BM.1.val = b0.val * 5 ^ b5 ∧ Normal BM.2 ∧ BM.2.val = 5 ^ b5 := by
    intro BM h; subst h
    split
    · rename_i h5
      simp only [h5, ↓reduceIte]
      have hp5 := pow5multValue_proven (i2b 1) b5 hb5
      rw [i2b1_val, Nat.one_mul] at hp5
      refine ⟨mult_normal (pow5mult_normal i2b1_normal hb5) hb0, ?_, pow5mult_normal i2b1_normal hb5, hp5⟩
      rw [multValue_proven, hp5, Nat.mul_comm]
    · rename_i h5
      have : b5 = 0 := by omega
      subst this
      exact ⟨hb0, by simp, i2b1_normal, by simp [i2b1_val]⟩
  generalize hBM : (if 0 < b5 then
      ((if 0 < b5 then (mult (pow5mult (i2b 1) b5) b0, pow5mult (i2b 1) b5) else (b0, i2b 1)).fst,
        (if 0 < b5 then (mult (pow5mult (i2b 1) b5) b0, pow5mult (i2b 1) b5) else (b0, i2b 1)).snd)
      else (b0, i2b 1)) = BM
  obtain ⟨hb1n, hb1v, hm1n, hm1v⟩ := hBMf BM hBM
  obtain ⟨b1, mhi1⟩ := BM
  simp only at hb1n hb1v hm1n hm1v
  clear hBM hBMf
  have hBSf : ∀ BS : Int × Int, (if sc = true then (b22 + 1, s22 + 1) else (b22, s22)) = BS →
      0 ≤ BS.1 ∧ 0 ≤ BS.2 ∧ BS.1 - BS.2 = b22 - s22 ∧ BS.2 = s22 + (if sc = true then 1 else 0) := by
    intro BS h; subst h; cases sc <;> simp <;> omega
  generalize hBS : (if sc = true then (b22 + 1, s22 + 1) else (b22, s22)) = BS
  obtain ⟨u1, u2, u3, u4⟩ := hBSf BS hBS
  obtain ⟨b23, s23⟩ := BS
  simp only at u1 u2 u3 u4
  clear hBS hBSf
  obtain ⟨hS1n, h27, h28, hS1v⟩ := S_norm s5 (by omega) s23 u2
  generalize (if 0 < s23 + (dshift (if 0 < s5 then pow5mult (i2b 1) s5 else i2b 1) s23 : Int)
      then lshift (if 0 < s5 then pow5mult (i2b 1) s5 else i2b 1)
        (s23 + (dshift (if 0 < s5 then pow5mult (i2b 1) s5 else i2b 1) s23 : Int)).toNat
      else (if 0 < s5 then pow5mult (i2b 1) s5 else i2b 1)) = S1 at hS1n h27 h28 hS1v ⊢
  generalize dshift (if 0 < s5 then pow5mult (i2b 1) s5 else i2b 1) s23 = D at hS1v ⊢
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
  have hSpos : 0 < S1.val := by rw [hS1v]; exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.two_pow_pos _)
  have hSR : (0 : Rat) < (S1.val : Rat) := by exact_mod_cast hSpos
  have h5pos : 0 < 5 ^ s5 := Nat.pow_pos (by decide)
  have hp10 := DF.t10_pos k0
  -- `b2 / S1 = X / 10 ** k0`
  have hX2 : (b2.val : Rat) / (S1.val : Rat) * (10 : Rat) ^ k0 = X := by
    rw [hb2v, hS1v, hb1v, ratio2 _ _ _ _ (by omega) (by omega) h5pos,
      show b23 + (D : Int) - (s23 + (D : Int)) = b20 - s20 by omega, hX]
    have e : ((b0.val * 5 ^ b5 : Nat) : Rat) * pw (b20 - s20) / ((5 ^ s5 : Nat) : Rat) =
        (b0.val : Rat) * (((5 ^ b5 : Nat) : Rat) * pw (b20 - s20) / ((5 ^ s5 : Nat) : Rat)) := by
      push_cast; rw [Rat.div_def, Rat.div_def]; grind
    rw [e, hsc]
    have : (10 : Rat) ^ (-k0) * (10 : Rat) ^ k0 = 1 := by rw [← DF.t10_add, show -k0 + k0 = (0 : Int) by omega]; simp
    grind
  have hb2lt : b2.val < 10 * S1.val := by
    have a1 : (b2.val : Rat) / (S1.val : Rat) * (10 : Rat) ^ k0 < ((10 * S1.val : Nat) : Rat) / (S1.val : Rat) * (10 : Rat) ^ k0 := by
      rw [hX2]
      have e : ((10 * S1.val : Nat) : Rat) / (S1.val : Rat) * (10 : Rat) ^ k0 = (10 : Rat) ^ (k0 + 1) := by
        have := Rat.mul_inv_cancel _ (Rat.ne_of_gt hSR)
        rw [DF.t10_add, DF.t10_one]; push_cast
        rw [Rat.div_def]; grind
      rw [e]; exact hK1
    exact Rat.natCast_lt_natCast.1 ((divmul_lt hSR hp10).1 a1)
  -- the `k_check` fix-up
  have hQ : ∀ Q : Bigint × Bigint × Int × Int,
      (if (kc && decide (cmp b2 S1 < 0)) = true then (multadd b2 10 0, multadd mhi1 10 0, k0 - 1, -1)
        else (b2, mhi1, k0, -1)) = Q →
      Normal Q.1 ∧ Q.1.val < 10 * S1.val ∧ Normal Q.2.1 ∧
      (Q.1.val : Rat) / (S1.val : Rat) * (10 : Rat) ^ Q.2.2.1 = X ∧
      (Q.2.1.val : Rat) * (10 : Rat) ^ Q.2.2.1 = (mhi1.val : Rat) * (10 : Rat) ^ k0 ∧
      (10 : Rat) ^ Q.2.2.1 ≤ X ∧ Q.2.2.2 = -1 := by
    intro Q hQ; subst hQ
    obtain ⟨c1, c2, c3⟩ := cmpSpec_proven b2 S1 hb2n hS1n
    split
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have hlt := c1.1 h.2
      refine ⟨multadd_normal hb2n (by decide) (by decide), by rw [multadd_val]; omega,
        multadd_normal hm1n (by decide) (by decide), ?_, ?_, hK0, rfl⟩
      · rw [multadd_val, ← hX2, DF.t10_succ k0]; push_cast; rw [Rat.div_def, Rat.div_def]; grind
      · rw [multadd_val, DF.t10_succ k0]; push_cast; grind
    · rename_i h
      refine ⟨hb2n, hb2lt, hm1n, hX2, rfl, ?_, rfl⟩
      cases hkc : kc
      · exact hKc hkc
      · rw [hkc] at h
        simp only [Bool.true_and, decide_eq_true_eq] at h
        have hge : S1.val ≤ b2.val := by
          apply Nat.not_lt.1; intro c; exact h (c1.2 c)
        rw [← hX2]
        have : (S1.val : Rat) / (S1.val : Rat) * (10 : Rat) ^ k0 ≤ (b2.val : Rat) / (S1.val : Rat) * (10 : Rat) ^ k0 := by
          rw [Rat.div_def, Rat.div_def, Rat.mul_assoc, Rat.mul_assoc]
          exact Rat.mul_le_mul_of_nonneg_right (by exact_mod_cast hge)
            (Rat.le_of_lt (Rat.mul_pos (Rat.inv_pos.2 hSR) hp10))
        rw [Rat.div_def (S1.val : Rat), Rat.mul_inv_cancel _ (Rat.ne_of_gt hSR), Rat.one_mul] at this
        exact this
  generalize hQQ : (if (kc && decide (cmp b2 S1 < 0)) = true then (multadd b2 10 0, multadd mhi1 10 0, k0 - 1, -1)
        else (b2, mhi1, k0, -1)) = Q
  obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := hQ Q hQQ
  obtain ⟨b3, mhi2, k, ilim⟩ := Q
  simp only at q1 q2 q3 q4 q5 q6 q7 ⊢
  rw [shortestDigitsG_neg _ _ ilim (by omega)]
  clear hQQ hQ
  have hm3n : Normal (if 0 < m21 + (D : Int) then lshift mhi2 (m21 + (D : Int)).toNat else mhi2) := by
    split
    · exact lshift_normal q3 _
    · exact q3
  have hm3v : (if 0 < m21 + (D : Int) then lshift mhi2 (m21 + (D : Int)).toNat else mhi2).val =
      mhi2.val * 2 ^ (m21 + (D : Int)).toNat := by
    split
    · exact lshiftValue_proven _ _ q3.limbs
    · rename_i h; rw [show (m21 + (D : Int)).toNat = 0 by omega]; simp
  generalize (if 0 < m21 + (D : Int) then lshift mhi2 (m21 + (D : Int)).toNat else mhi2) = mhi3 at hm3n hm3v ⊢
  have hm4n : Normal (if sc = true then lshift mhi3 1 else mhi3) := by
    split
    · exact lshift_normal hm3n _
    · exact hm3n
  have hm4v : (if sc = true then lshift mhi3 1 else mhi3).val = mhi3.val * 2 ^ (if sc = true then 1 else 0) := by
    split
    · exact lshiftValue_proven _ _ hm3n.limbs
    · simp
  generalize (if sc = true then lshift mhi3 1 else mhi3) = mhi4 at hm4n hm4v ⊢
  -- `mlo / S1 * 10 ** k` is the half gap below, `mhi / S1 * 10 ** k` the one above
  have hpw : pw (m21 - s23) = pw (b20 - s20) * pw (-i0 - (if sc = true then 1 else 0)) := by
    rw [← pw_add]; congr 1; omega
  have hLv : lo = (mhi3.val : Rat) / (S1.val : Rat) * (10 : Rat) ^ k := by
    rw [hm3v, hS1v, ratio2 _ _ _ _ (by omega) (by omega) h5pos,
      show m21 + (D : Int) - (s23 + (D : Int)) = m21 - s23 by omega, hpw, hlo']
    have e : (mhi2.val : Rat) * (pw (b20 - s20) * pw (-i0 - (if sc = true then 1 else 0))) /
        ((5 ^ s5 : Nat) : Rat) * (10 : Rat) ^ k =
        ((mhi2.val : Rat) * (10 : Rat) ^ k) * pw (b20 - s20) / ((5 ^ s5 : Nat) : Rat) *
          pw (-i0 - (if sc = true then 1 else 0)) := by
      rw [Rat.div_def, Rat.div_def]; grind
    rw [e, q5, hm1v]
    have e2 : ((5 ^ b5 : Nat) : Rat) * (10 : Rat) ^ k0 * pw (b20 - s20) / ((5 ^ s5 : Nat) : Rat) =
        (((5 ^ b5 : Nat) : Rat) * pw (b20 - s20) / ((5 ^ s5 : Nat) : Rat)) * (10 : Rat) ^ k0 := by
      rw [Rat.div_def, Rat.div_def]; grind
    rw [e2, hsc]
    have : (10 : Rat) ^ (-k0) * (10 : Rat) ^ k0 = 1 := by rw [← DF.t10_add, show -k0 + k0 = (0 : Int) by omega]; simp
    have e3 : pw (be - i0 - (if sc = true then 1 else 0)) = pw be * pw (-i0 - (if sc = true then 1 else 0)) := by
      rw [← pw_add]; congr 1; omega
    rw [e3]; grind
  have hHv : hi = (mhi4.val : Rat) / (S1.val : Rat) * (10 : Rat) ^ k := by
    rw [hm4v, hhi]
    have e : pw (be - i0) = pw (be - i0 - (if sc = true then 1 else 0)) * ((2 ^ (if sc = true then 1 else 0) : Nat) : Rat) := by
      cases sc
      · simp
      · simp only [↓reduceIte]; rw [pw_sub1 (be - i0)]; push_cast; grind
    rw [e, ← hlo', hLv]; push_cast; rw [Rat.div_def, Rat.div_def]; grind
  exact loop_entry hS1n h27 h28 _ hlo0 hhi0 (hT _) k q6 q1 q2 hm3n hm4n q4.symm hLv hHv hXhi hlohi hXlo

/-! ## The `k` estimate is at most one too large -/

open Dk in
/-- Above the top of the binade: `2 ^ i < 10 ^ m` gives `i * C3 <= m + 1/50`, from the two
rational bounds on `log10 2` (`nat_lb`, `nat_ub`). -/
theorem top_bound {m i : Int} (hi0 : -1100 ≤ i) (hi1 : i ≤ 1100) (h : pw i < (10 : Rat) ^ m) :
    (i : Rat) * q3 ≤ m + 1 / 50 := by
  unfold q3
  have r0 := intR_le hi0
  have r1 := intR_le hi1
  push_cast at r0 r1
  by_cases hi : 0 ≤ i
  · obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    by_cases hm : m ≤ 0
    · exfalso
      have h1 : (10 : Rat) ^ m ≤ (10 : Rat) ^ (0 : Int) := ten_le hm
      have h2 : (1 : Rat) ≤ pw (a : Int) := by
        rw [pw_natCast]; have : 1 ≤ 2 ^ a := Nat.one_le_two_pow; exact_mod_cast this
      have : (10 : Rat) ^ (0 : Int) = 1 := by simp
      grind
    · obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ m by omega)
      rw [z10_nat, pw_natCast] at h
      have := nat_lb (Rat.natCast_lt_natCast.1 h)
      have h5 : ((59 * a + 1 : Int) : Rat) ≤ ((196 * b : Int) : Rat) := intR_le (by omega)
      push_cast at h5 r0 r1 ⊢
      by_cases hb : (b : Rat) ≤ 340
      · grind
      · grind
  · obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -i by omega)
    have hi' : i = -(a : Int) := by omega
    subst hi'
    by_cases hm : 0 ≤ m
    · have := intR_le hm
      push_cast at this ⊢
      grind
    · obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -m by omega)
      have hm' : m = -(b : Int) := by omega
      subst hm'
      rw [z10_neg, pw_neg, pw_natCast] at h
      have p1 := pos10 b
      have p2 := pos2 a
      have h1 := inv_lt_inv' p2 p1 h
      have := nat_ub (Rat.natCast_lt_natCast.1 h1)
      have h5 : ((485 * b + 1 : Int) : Rat) ≤ ((146 * a : Int) : Rat) := intR_le (by omega)
      push_cast at h5 r0 r1 ⊢
      grind

open Dk D2 in
/-- The `k` of dtoa.c:2320-2330 is at most one above `floor(log10(u))`: `10 ** (k - 1) <= u`,
and `10 ** k <= u` when the `tens[k]` check ran (`k_check` false). The estimate `ds` is the
tangent of `log10` at `1.5`, so it overshoots by at most `0.0314` plus rounding. -/
theorem k_low {u : F64} (hf : u.isFinite = true) {d : F64} (hd : d.isFinite = true)
    (hd1 : 1 ≤ d.toRat) (hd2 : d.toRat < 2) {i : Int} (hi0 : -1100 ≤ i) (hi1 : i ≤ 1100)
    (hb : pw i ≤ u.toRat) :
    (10 : Rat) ^ ((kOf u d i).1 - 1) ≤ u.toRat ∧ ((kOf u d i).2 = false → (10 : Rat) ^ (kOf u d i).1 ≤ u.toRat) := by
  obtain ⟨f, l, u'⟩ := ds_range hd hd1 hd2 hi0 hi1
  obtain ⟨-, -, hn⟩ := ds_near hd hd1 hd2 hi0 hi1
  have hk1 := k1_floor f l u'
  have hfl := Rat.floor_le (dsF d i).toRat
  have hlow : (10 : Rat) ^ ((dsF d i).toRat.floor - 1) ≤ u.toRat := by
    apply Rat.not_lt.1; intro hc
    have hp : pw i < (10 : Rat) ^ ((dsF d i).toRat.floor - 1) := lt_le' hb hc
    have ht := top_bound hi0 hi1 hp
    have r0 := intR_le hi0
    push_cast at ht
    unfold dsE q1 q2 q3 at hn
    unfold q3 at ht
    grind
  unfold kOf
  simp only
  rw [hk1]
  generalize (dsF d i).toRat.floor = K at hlow
  split
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have hk : K ≤ 22 := by have := hc.2; unfold Ten_pmax at this; omega
    obtain ⟨t1, t2⟩ := tens_exact K.toNat (by omega)
    rw [lt_of_finite hf t1, t2]
    split
    · rename_i hl
      simp only [decide_eq_true_eq] at hl
      have : (10 : Rat) ^ (K - 1 - 1) ≤ (10 : Rat) ^ (K - 1) := ten_le (by omega)
      exact ⟨by grind, fun _ => hlow⟩
    · rename_i hl
      simp only [decide_eq_true_eq] at hl
      have hge : (10 : Rat) ^ K ≤ u.toRat := by
        rw [show K = ((K.toNat : Nat) : Int) by omega, z10_nat]; exact Rat.not_lt.1 hl
      exact ⟨hlow, fun _ => hge⟩
  · exact ⟨hlow, fun h => by simp at h⟩

/-! ## The small-integer loop in mode 0 -/

open D2 in
/-- The small-integer loop of dtoa.c:2510-2539 with `ilim = -1` (mode 0): every operation is
exact (`u`, `ds` hold integers `0 < U < 10 * D`, `D < 2 ** 48`), and it stops at the first zero
rest, within the fuel when `D` divides `U * 10 ** m` for some `m` below it. The result reads
`(10 * s + U / D) * 10 ** (k - len s)` exactly and its last digit is not `0`. -/
theorem smallInt0 {ds : F64} {D : Nat} (hd : HasVal ds (D : Rat)) (hD1 : 1 ≤ D) (hD48 : D < 2 ^ 48) :
    ∀ (fuel i : Nat) (u : F64) (s : List Nat) (k : Int) (U m : Nat),
    m < fuel → D ∣ U * 10 ^ m → HasVal u (U : Rat) → 0 < U → U < 10 * D → DF.AllDig s →
    s.length + 1 = i →
    ∃ (d : Nat) (rest : List Nat), (smallIntDigits ds (-1) fuel i u s k).1 = d :: rest ∧ d ≠ 48 ∧
      (d :: rest).length ≤ s.length + m + 1 ∧
      (smallIntDigits ds (-1) fuel i u s k).2 = k ∧ DF.AllDig (d :: rest) ∧
      DF.outVal (smallIntDigits ds (-1) fuel i u s k) =
        (((DF.revVal s * 10 : Nat) : Rat) + (U : Rat) / (D : Rat)) * (10 : Rat) ^ (k - s.length) := by
  have hDpos : 0 < D := by omega
  intro fuel
  induction fuel with
  | zero => intro i u s k U m hm; omega
  | succ f ih =>
    intro i u s k U m hm hdv hu hU0 hU hs hi
    simp only [smallIntDigits]
    rw [smallInt_step hu hd hD1 hD48 hU]
    have hL : U / D < 10 := (Nat.div_lt_iff_lt_mul hDpos).2 (by omega)
    have hsplit := DF.div_split U D hDpos
    have hB1 : U % D < D := Nat.mod_lt _ hDpos
    have hdm := Nat.div_add_mod U D
    generalize hLL : U / D = L at hL hsplit hdm ⊢
    generalize hBB : U % D = B1 at hsplit hB1 hdm
    have hLD : HasVal (F64.mul (F64.ofInt (L : Int)) ds) ((L : Rat) * (D : Rat)) :=
      mul_hasVal (nat_hasVal_ofInt L (by omega)) hd (N := L * D) (e := 0)
        (by have := Nat.mul_le_mul_right D (show L ≤ 9 by omega); omega) (by decide)
        (by decide) (by rw [pw_zero, Rat.mul_one]; push_cast; rfl)
    have h1 : HasVal (F64.sub u (F64.mul (F64.ofInt (L : Int)) ds)) ((B1 : Nat) : Rat) := by
      have := sub_hasVal hu hLD (N := B1) (e := 0) (by omega) (by decide) (by decide) (by
        rw [pw_zero, Rat.mul_one]
        have : B1 + L * D = U := by rw [Nat.mul_comm] at hdm; omega
        have : ((B1 : Nat) : Rat) + (L : Rat) * (D : Rat) = (U : Rat) := by exact_mod_cast this
        grind)
      obtain ⟨a, b⟩ := this
      refine ⟨a, ?_⟩
      rw [b]
      have : B1 + L * D = U := by rw [Nat.mul_comm] at hdm; omega
      have : ((B1 : Nat) : Rat) + (L : Rat) * (D : Rat) = (U : Rat) := by exact_mod_cast this
      grind
    have hdig : isDigit (48 + (L : Int).toNat) = true := by simp [isDigit]; omega
    have hs' := DF.allDig_cons hdig hs
    have hrv : DF.revVal ((48 + (L : Int).toNat) :: s) = DF.revVal s * 10 + L := by
      simp only [DF.revVal]; omega
    rw [isZero_of_hasVal h1]
    by_cases hz : B1 = 0
    · have hz' : decide (((B1 : Nat) : Rat) = 0) = true := by simp [hz]
      simp only [hz', ↓reduceIte]
      have hL1 : 1 ≤ L := by
        rcases Nat.eq_zero_or_pos L with h | h
        · rw [h, hz] at hdm; omega
        · exact h
      refine ⟨48 + (L : Int).toNat, s, rfl, by omega, by simp, by trivial, hs', ?_⟩
      simp only [DF.outVal, List.length_cons]
      rw [hrv, hsplit, hz, DF.t10_eq (show k + 1 - ((s.length + 1 : Nat) : Int) = k - s.length by push_cast; omega)]
      have z : ((0 : Nat) : Rat) / (D : Rat) = 0 := by rw [Rat.div_def]; simp
      rw [z]
      all_goals (push_cast; try grind)
    · have hz' : decide (((B1 : Nat) : Rat) = 0) = false := by
        simp only [decide_eq_false_iff_not]; exact_mod_cast hz
      have hii : ((i : Int) == -1) = false := by simp only [beq_eq_false_iff_ne, ne_eq]; omega
      simp only [hz', hii, Bool.false_eq_true, ↓reduceIte]
      have h10 := mul_hasVal h1 (nat_hasVal_ofInt 10 (by decide)) (N := 10 * B1) (e := 0)
        (by omega) (by decide) (by decide) (by rw [pw_zero, Rat.mul_one]; push_cast; grind)
      have h10' : HasVal ((u.sub ((ofInt (L : Int)).mul ds)).mul (ofInt 10)) (((B1 * 10 : Nat) : Rat)) := by
        obtain ⟨t1, t2⟩ := h10
        exact ⟨t1, by
          have t2' : ((u.sub ((ofInt (L : Int)).mul ds)).mul (ofInt 10)).toRat = ((B1 : Nat) : Rat) * ((10 : Nat) : Rat) := t2
          rw [t2']; push_cast; rfl⟩
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := by
        cases m with
        | zero =>
          exfalso; apply hz
          simp only [Nat.pow_zero, Nat.mul_one] at hdv
          rw [← hBB]; exact Nat.mod_eq_zero_of_dvd hdv
        | succ m => exact ⟨m, rfl⟩
      have hf' : D ∣ (B1 * 10) * 10 ^ m' := by
          have e : U * 10 ^ (m' + 1) = D * (L * 10 ^ (m' + 1)) + (B1 * 10) * 10 ^ m' := by
            rw [← hdm, Nat.pow_succ]
            simp only [Nat.add_mul, Nat.mul_assoc]
            rw [Nat.mul_comm 10 (10 ^ m')]
          rw [e] at hdv
          exact (Nat.dvd_add_right (Nat.dvd_mul_right _ _)).1 hdv
      obtain ⟨d, rest, h1r, h2r, h2l, h3r, h4r, h5r⟩ := ih (i + 1) _ ((48 + (L : Int).toNat) :: s) k (B1 * 10) m'
        (by omega) hf' h10' (by omega) (by omega) hs' (by simp; omega)
      refine ⟨d, rest, h1r, h2r, by simp at h2l ⊢; omega, h3r, h4r, ?_⟩
      rw [h5r, hrv, hsplit]
      simp only [List.length_cons]
      rw [DF.t10_eq (show k - s.length = 1 + (k - ((s.length + 1 : Nat) : Int)) by push_cast; omega), DF.t10_add,
        DF.t10_one]
      push_cast
      rw [Rat.div_def, Rat.div_def]
      grind

/-- An exact value `W * 10 ** t` with a last digit `W % 10` that is not `0`, `t >= 0`, and both
half gaps below `1`: no string shorter than `W` lies in the interval. -/
theorem exact_short {X lo hi : Rat} {ev : Bool} (hlo : 0 < lo) (hhi : 0 < hi) (hlo1 : lo < 1)
    (hhi1 : hi < 1) {W L : Nat} {t K : Int} (ht : 0 ≤ t) (hW : W % 10 ≠ 0) (hK : K = t + L - 1)
    (hX : X = (W : Rat) * (10 : Rat) ^ t) (hXK : (10 : Rat) ^ K ≤ X) (hXlo : lo < X) :
    NoShortV X lo hi ev (L - 1) := by
  by_cases hL : L ≤ 1
  · intro M e hM hv
    have hM0 : M = 0 := by rw [show L - 1 = 0 by omega] at hM; simpa using hM
    subst hM0
    obtain ⟨hL', -⟩ := hv
    simp at hL'; grind
  · have h1t : (1 : Rat) ≤ (10 : Rat) ^ t := by
      have := Dk.ten_le ht; simpa using this
    have hu : (10 : Rat) ^ (K + 1 - ((L - 1 : Nat) : Int)) = 10 * (10 : Rat) ^ t := by
      rw [DF.t10_succ]; exact congrArg _ (DF.t10_eq (by push_cast; omega))
    have hρ0 : (0 : Rat) ≤ ((W % 10 : Nat) : Rat) / 10 := by
      rw [Rat.div_def]; exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.2 (by decide)))
    have hρ1 : ((W % 10 : Nat) : Rat) / 10 < 1 := by
      rw [Rat.div_lt_iff (by decide), Rat.one_mul]
      have : W % 10 < 10 := Nat.mod_lt _ (by decide)
      exact_mod_cast this
    have hdm := Nat.div_add_mod W 10
    have hXW : X = (((W / 10 : Nat) : Rat) + ((W % 10 : Nat) : Rat) / 10) * (10 : Rat) ^ (K + 1 - ((L - 1 : Nat) : Int)) := by
      rw [hu, hX]
      have : (W : Rat) = 10 * ((W / 10 : Nat) : Rat) + ((W % 10 : Nat) : Rat) := by exact_mod_cast hdm.symm
      rw [this, Rat.div_def]; grind
    have hr1 : (1 : Rat) ≤ ((W % 10 : Nat) : Rat) := by exact_mod_cast (show 1 ≤ W % 10 by omega)
    have hr9 : ((W % 10 : Nat) : Rat) ≤ 9 := by exact_mod_cast (show W % 10 ≤ 9 by omega)
    apply noShort_step hlo hhi hρ0 hρ1 hXW hXK
    · intro hv
      obtain ⟨hL', -⟩ := hv
      rw [hXW, hu] at hL'
      rcases hL' with h | ⟨h, -⟩
      · rw [Rat.div_def] at h
        have : ((W % 10 : Nat) : Rat) * 10⁻¹ * (10 * (10 : Rat) ^ t) = ((W % 10 : Nat) : Rat) * (10 : Rat) ^ t := by
          rw [← Rat.mul_assoc, Rat.mul_assoc _ 10⁻¹, Rat.inv_mul_cancel _ (by decide), Rat.mul_one]
        have : (1 : Rat) * 1 ≤ ((W % 10 : Nat) : Rat) * (10 : Rat) ^ t :=
          mul_le_mul' hr1 h1t (by decide) Rat.natCast_nonneg
        grind
      · rw [Rat.div_def] at h
        have : ((W % 10 : Nat) : Rat) * 10⁻¹ * (10 * (10 : Rat) ^ t) = ((W % 10 : Nat) : Rat) * (10 : Rat) ^ t := by
          rw [← Rat.mul_assoc, Rat.mul_assoc _ 10⁻¹, Rat.inv_mul_cancel _ (by decide), Rat.mul_one]
        have : (1 : Rat) * 1 ≤ ((W % 10 : Nat) : Rat) * (10 : Rat) ^ t :=
          mul_le_mul' hr1 h1t (by decide) Rat.natCast_nonneg
        grind
    · intro hv
      obtain ⟨-, hU'⟩ := hv
      rw [hXW, hu] at hU'
      have e1 : ((W % 10 : Nat) : Rat) * 10⁻¹ * (10 * (10 : Rat) ^ t) = ((W % 10 : Nat) : Rat) * (10 : Rat) ^ t := by
        rw [← Rat.mul_assoc, Rat.mul_assoc _ 10⁻¹, Rat.inv_mul_cancel _ (by decide), Rat.mul_one]
      have e2 : (10 - ((W % 10 : Nat) : Rat)) * (10 : Rat) ^ t ≥ 1 * 1 :=
        mul_le_mul' (by grind) h1t (by decide) (by grind)
      rcases hU' with h | ⟨h, -⟩
      · rw [Rat.div_def] at h; grind
      · rw [Rat.div_def] at h; grind

/-! ## The whole call -/

/-- `ROUND_BIASED` is off, so the endpoints count when the last bit of `x` is even
(dtoa.c:2697 and :2707, `word1(&u) & 1`): the low word and the whole significand have the same parity. -/
theorem ev_word (x : F64) : (word1 x % 2 == 0) = (x.mant % 2 == 0) := by
  obtain ⟨-, h2, -⟩ := word_parts x
  have e : x.frac % 2 ^ 32 % 2 = x.mant % 2 := by
    rw [Nat.mod_mod_of_dvd _ (by decide)]
    unfold F64.mant; split <;> omega
  rw [h2, e]

/-- The `spec_case` test of dtoa.c:2599-2601: the significand is a power of two and the
exponent is above the bottom normal binade. -/
theorem sc_word {x : F64} (hs : x.sign = false) :
    (word1 x == 0 && (word0 x &&& Bndry_mask) == 0 && (word0 x &&& (Exp_mask &&& 0xffefffff)) != 0) =
      decide (x.frac = 0 ∧ 2 ≤ x.bexp) := by
  obtain ⟨h1, h2, h3⟩ := word_parts x
  simp only [hs, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at h1
  have hb := bexp_lt x
  have hf := frac_lt x
  have hm : (Exp_mask &&& 0xffefffff : Nat) = 2 ^ 31 - 2 ^ 21 := by decide
  have hlt : word0 x < 2 ^ 31 := by omega
  rw [hm, land_high_mask hlt (by omega), show Bndry_mask = Frac_mask from rfl, frac_word, h2]
  have q1 : (x.frac % 2 ^ 32 = 0 ∧ x.frac / 2 ^ 32 = 0) ↔ x.frac = 0 := by omega
  have q2 : word0 x / 2 ^ 21 * 2 ^ 21 ≠ 0 ↔ 2 ≤ x.bexp := by omega
  by_cases a : x.frac = 0 <;> by_cases c : 2 ≤ x.bexp
  · have : word0 x / 2 ^ 21 * 2 ^ 21 ≠ 0 := q2.2 c
    simp [a, c, this]
  · have : word0 x / 2 ^ 21 * 2 ^ 21 = 0 := by omega
    simp [a, c, this]
  · have : ¬ (x.frac % 2 ^ 32 = 0 ∧ x.frac / 2 ^ 32 = 0) := fun h => a (q1.1 h)
    simp only [a, false_and, decide_false]
    by_cases d : x.frac % 2 ^ 32 = 0
    · have : x.frac / 2 ^ 32 ≠ 0 := fun h => this ⟨d, h⟩
      simp [d, this]
    · simp [d]
  · have : ¬ (x.frac % 2 ^ 32 = 0 ∧ x.frac / 2 ^ 32 = 0) := fun h => a (q1.1 h)
    simp only [a, false_and, decide_false]
    by_cases d : x.frac % 2 ^ 32 = 0
    · have : x.frac / 2 ^ 32 ≠ 0 := fun h => this ⟨d, h⟩
      simp [d, this]
    · simp [d]

open D2 in
/-- `denorm` of dtoa.c:2279-2319 is set exactly for subnormals, and `i1 = bexp - Bias` otherwise. -/
theorem trip_den {u : F64} (us : u.sign = false) (be : Int) (bbits : Nat) :
    (tripOf u be bbits).2.2 = decide (u.bexp = 0) ∧
      (u.bexp ≠ 0 → (tripOf u be bbits).2.1 = (u.bexp : Int) - Bias) := by
  unfold tripOf
  rw [Dk.i0_eq us]
  by_cases hb : u.bexp = 0
  · simp [hb]
  · have hb' : (u.bexp != 0) = true := by simp [hb]
    simp only [hb', ↓reduceIte]
    simp [hb]

open D2 in
theorem kc_aux (k1 : Int) (c : Bool) :
    (if (0 ≤ k1 && k1 ≤ Ten_pmax) = true then (if c = true then k1 - 1 else k1, false) else (k1, true)).2 = true →
    (if (0 ≤ k1 && k1 ≤ Ten_pmax) = true then (if c = true then k1 - 1 else k1, false) else (k1, true)).1 < 0 ∨
    22 < (if (0 ≤ k1 && k1 ≤ Ten_pmax) = true then (if c = true then k1 - 1 else k1, false) else (k1, true)).1 := by
  split
  · intro h; simp at h
  · rename_i hc
    intro _
    simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, Int.not_le] at hc
    unfold Ten_pmax at hc
    simp only
    omega

open D2 in
theorem kOf_kc (u d : F64) (i : Int) :
    (kOf u d i).2 = true → (kOf u d i).1 < 0 ∨ 22 < (kOf u d i).1 := by
  unfold kOf
  exact kc_aux _ _

theorem x_lt_hi {x : F64} (hf : x.isFinite = true) (hs : x.sign = false) :
    x.toRat < ((2 ^ 54 : Nat) : Rat) * hiH x := by
  have h2 := hiH_eq x
  rw [toRat_pos_eq hf hs]
  have hml := mant_lt x
  have e : ((2 ^ 54 : Nat) : Rat) * hiH x = ((2 ^ 53 : Nat) : Rat) * pw x.lsbExp := by
    rw [← h2]; push_cast; grind
  rw [e]
  exact Rat.mul_lt_mul_of_pos_right (by exact_mod_cast hml) (pw_pos _)

theorem hi_le_lo (x : F64) : hiH x ≤ 2 * loH x := by
  unfold loH hiH
  split
  · rw [pw_sub1 (x.lsbExp - 1), show x.lsbExp - 1 - 1 = x.lsbExp - 2 by omega]; exact Rat.le_refl
  · have := pw_pos (x.lsbExp - 1); grind

theorem lo_lt_x {x : F64} (hf : x.isFinite = true) (hs : x.sign = false) (hz : x.isZero = false) :
    loH x < x.toRat := by
  have h1 := loH_le_hiH x
  have h2 := hiH_eq x
  have h3 : 0 < hiH x := by unfold hiH; exact pw_pos _
  have hm : (1 : Rat) ≤ (x.mant : Rat) := by exact_mod_cast mant_pos_of_not_zero hz
  have h4 : pw x.lsbExp ≤ (x.mant : Rat) * pw x.lsbExp := by
    have := Rat.mul_le_mul_of_nonneg_right hm (Rat.le_of_lt (pw_pos x.lsbExp)); grind
  rw [toRat_pos_eq hf hs]
  grind

theorem lsb_small {x : F64} (hf : x.isFinite = true) (hs : x.sign = false)
    (hx : x.toRat < ((2 ^ 53 : Nat) : Rat)) : x.lsbExp ≤ 0 := by
  apply Int.not_lt.1; intro h
  rw [toRat_pos_eq hf hs] at hx
  have hb : x.bexp ≠ 0 := by unfold F64.lsbExp at h; intro e; rw [e] at h; simp at h
  have hm : 2 ^ 52 ≤ x.mant := by unfold F64.mant; simp [hb]
  have p1 : pw 1 ≤ pw x.lsbExp := pw_le (by omega)
  have p2 : pw 1 = ((2 : Nat) : Rat) := by decide +kernel
  have : ((2 ^ 52 : Nat) : Rat) * ((2 : Nat) : Rat) ≤ (x.mant : Rat) * pw x.lsbExp :=
    mul_le_mul' (by exact_mod_cast hm) (by rw [← p2]; exact p1) (by exact_mod_cast Nat.zero_le 2)
      Rat.natCast_nonneg
  have e : ((2 ^ 52 : Nat) : Rat) * ((2 : Nat) : Rat) = ((2 ^ 53 : Nat) : Rat) := by
    rw [← Rat.natCast_mul]
  grind

/-- The tail of `_Py_dg_dtoa` from dtoa.c:2501 on in the `leftright` modes 0 and 1: the
small-integer loop or the bignum path, with `ilim = ilim1 = -1` and `ndigits = 0`. -/
def bigPathVLR (u' : F64) (mode : Nat) (b : Bigint) (be : Int) (bbits : Nat) (denorm k_check : Bool)
    (b2 s2 : Int) (b5 s5 : Nat) (k : Int) (sign : Bool) : Option DtoaOut :=
  let finish (r : List Nat × Int) : Option DtoaOut :=
    some { digits := r.1.reverse, decpt := r.2 + 1, sign }
  if 0 ≤ be && k ≤ Int_max then
    let ds' := tens k.toNat
    if (0 : Int) < 0 && (-1 : Int) ≤ 0 then
      if (-1 : Int) < 0 || F64.le u' (F64.mul (F64.ofInt 5) ds') then
        finish ([], -1 - 0)
      else finish ([49], k + 1)
    else finish (smallIntDigits ds' (-1) 40 1 u' [] k)
  else
    match dtoaBigG u' mode true b be bbits denorm k_check b2 s2 b5 s5 k (-1) (-1) 0 with
    | none => none
    | some r => finish r

open D2 in
/-- `_Py_dg_dtoa` in modes 0 and 1, with the helpers of `dtoaV`: `ilim = -1` keeps the quick
path out (dtoa.c:2401). -/
def dtoaVLR (dd : F64) (mode : Nat) : Option DtoaOut :=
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
    bigPathVLR u mode b be bbits denorm k_check (scalesOf bbits i1 k).1 (scalesOf bbits i1 k).2.1
      (scalesOf bbits i1 k).2.2.1 (scalesOf bbits i1 k).2.2.2 k sign

theorem dtoa_eqLR (dd : F64) (nd : Int) (m : Nat) (hm : m = 0 ∨ m = 1) :
    _Py_dg_dtoa dd m nd = dtoaVLR dd m := by
  rcases hm with rfl | rfl <;> rfl

open D2 Dt Dk in
/-- `_Py_dg_dtoa(x, mode, ndigits, ...)` in modes 0 and 1 (dtoa.c:2197-2814), for every finite
nonzero `x` of either sign (dtoa.c:2251-2258 strips the sign first): it returns the sign of `x`
and digits whose value is in the rounding interval of `|x|`, its endpoints included only in
mode 0 with an even significand, no string of fewer digits is in that interval, and of those as
short in it the digits are the closest to `|x|`, ties to the even last digit. -/
theorem shortest_core (x0 : F64) (m : Nat) (hm : m = 0 ∨ m = 1) (hx0 : x0.isFinite = true)
    (hz0 : x0.isZero = false) (nd : Int) :
    ∃ r : List Nat × Int, _Py_dg_dtoa x0 m nd =
        some { digits := r.1.reverse, decpt := r.2 + 1, sign := x0.sign } ∧ DF.AllDig r.1 ∧
      InIv x0.abs.toRat (loH x0.abs) (hiH x0.abs) (m != 1 && x0.abs.mant % 2 == 0) (DF.outVal r) ∧
      NoShortV x0.abs.toRat (loH x0.abs) (hiH x0.abs) (m != 1 && x0.abs.mant % 2 == 0)
        (r.1.length - 1) ∧
      NearR x0.abs.toRat (loH x0.abs) (hiH x0.abs) (m != 1 && x0.abs.mant % 2 == 0) r := by
  obtain ⟨hs, hx, -⟩ := abs_facts hx0
  have hz' : x0.abs.isZero = false := by
    obtain ⟨-, h2, h3⟩ := abs_fields x0
    unfold F64.isZero at hz0 ⊢; rw [h2, h3]; exact hz0
  have hexp : (word0 x0.abs &&& Exp_mask == Exp_mask) = false := by
    rw [exp_word hs]; have := (isFinite_eq _).1 hx; simp [Exp_mask]; omega
  rw [dtoa_eqLR x0 nd m hm]
  unfold dtoaVLR
  simp only [sign_word, clear_sign, hexp, Bool.false_eq_true, ↓reduceIte]
  rw [if_neg (by simp [hz'])]
  generalize x0.sign = sg
  generalize x0.abs = x at hs hx hz' hexp ⊢
  clear hx0 hz0
  have uf := hx
  have us := hs
  obtain ⟨tf, t1, t2, ti, ti0, ti1⟩ := trip_facts us uf hz'
  obtain ⟨hden, hi1n⟩ := trip_den us (d2b x).2.1 (d2b x).2.2
  have hK := k_ns uf us hz'
  have hlow := pw_le_toRat uf us hz'
  obtain ⟨hDn, hDv, -⟩ := d2bSpec_proven x uf
  obtain ⟨hD1, -, hD3, hD4⟩ := hDv hz'
  have hbe := be_ge uf us hz'
  have hbb53 := bbits_le uf us hz'
  have hx0 : 0 ≤ x.toRat := by rw [toRat_of_finite uf, us]; exact mantVal_nonneg x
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
  generalize hT : tripOf x (d2b x).2.1 (d2b x).2.2 = T at tf t1 t2 ti ti0 ti1 hK hden hi1n hpw ⊢
  obtain ⟨d2', i1, denorm⟩ := T
  simp only at tf t1 t2 ti ti0 ti1 hK hden hi1n hpw ⊢
  obtain ⟨ku1, ku2⟩ := k_up x tf t1 t2 ti0 ti1
  obtain ⟨hkl0, hklc⟩ := k_low uf tf t1 t2 ti0 ti1 hpw
  have hkc := kOf_kc x d2' i1
  have hknn : 0 ≤ i1 → 1 ≤ x.toRat → 0 ≤ (kOf x d2' i1).1 := fun h0 h1 =>
    k_nonneg uf h1 tf t1 t2 h0 ti1
  generalize hKK : kOf x d2' i1 = KK at hK ku1 ku2 hkl0 hklc hkc hknn ⊢
  obtain ⟨k, kc⟩ := KK
  simp only at hK ku1 ku2 hkl0 hklc hkc hknn ⊢
  generalize hDD : d2b x = D at hDn hD1 hD3 hD4 hbe ti hbb53 hbb ⊢
  obtain ⟨b, be, bbits⟩ := D
  simp only at hDn hD1 hD3 hD4 hbe ti hbb53 hbb ⊢
  have hhi0 : 0 < hiH x := by unfold hiH; exact pw_pos _
  have hlo0 := loH_pos x
  have hXlo := lo_lt_x uf us hz'
  unfold bigPathVLR
  split
  · -- the small-integer path (dtoa.c:2501-2541)
    rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨hbe0, hk14⟩ := hc
    unfold Int_max at hk14
    obtain ⟨E, rfl⟩ := Int.eq_ofNat_of_zero_le hbe0
    have hU : x.toRat = ((b.val * 2 ^ E : Nat) : Rat) := by
      rw [← hD1, pw_natCast]; push_cast; rfl
    have hb1 : 1 ≤ b.val := Nat.le_trans Nat.one_le_two_pow hD3
    have hU1 : 1 ≤ b.val * 2 ^ E := Nat.le_trans hb1 (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    have h1 : 1 ≤ x.toRat := by rw [hU]; exact_mod_cast hU1
    have hk00 := hknn (by omega) h1
    have hkcf : kc = false := by
      cases kc
      · rfl
      · have := hkc rfl; omega
    have hXK := hklc hkcf
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk00
    have hn : ¬ (decide ((0 : Int) < 0) && decide ((-1 : Int) ≤ 0)) = true := by decide
    rw [if_neg hn]
    simp only [Int.toNat_natCast]
    obtain ⟨tf', tv'⟩ := tens_exact m (by omega)
    have hD48 : 10 ^ m < 2 ^ 48 := by
      have : 10 ^ m ≤ 10 ^ 14 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hUlt : b.val * 2 ^ E < 10 * 10 ^ m := by
      rw [hU, show (m : Int) + 1 = ((m + 1 : Nat) : Int) by omega, Dk.z10_nat] at hK
      have := Rat.natCast_lt_natCast.1 hK
      rw [Nat.pow_succ] at this; omega
    obtain ⟨d, rest, h1r, h2r, hlen, h3r, h4r, h5r⟩ := smallInt0 (D := 10 ^ m) ⟨tf', tv'⟩
      (Nat.one_le_pow _ _ (by decide)) hD48 40 1 x [] (m : Int) (b.val * 2 ^ E) m (by omega)
      (Nat.dvd_mul_left _ _) ⟨uf, hU⟩ (by omega) hUlt (fun c hc => by simp at hc) rfl
    generalize hR : smallIntDigits (tens m) (-1) 40 1 x [] (m : Int) = r at h1r h3r h5r
    have hDp : (0 : Rat) < ((10 ^ m : Nat) : Rat) := Dk.pos10 m
    have hv : DF.outVal r = x.toRat := by
      rw [h5r, hU]
      simp only [DF.revVal, Nat.zero_mul, List.length_nil, Int.natCast_zero, Int.sub_zero, Dk.z10_nat]
      have := Rat.inv_mul_cancel _ (Rat.ne_of_gt hDp)
      push_cast
      rw [Rat.div_def]
      grind
    refine ⟨r, rfl, by rw [h1r]; exact h4r, ?_, ?_, ?_⟩
    · rw [hv]; exact ⟨Or.inl (by grind), Or.inl (by grind)⟩
    · have hxs : x.toRat < ((2 ^ 53 : Nat) : Rat) := by
        rw [hU]; exact_mod_cast (show b.val * 2 ^ E < 2 ^ 53 by
          have : 10 * 10 ^ m ≤ 10 * 10 ^ 14 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
          omega)
      have hls := lsb_small uf us hxs
      have p1 : pw (x.lsbExp - 1) ≤ pw (-1) := pw_le (by omega)
      have p2 : pw (-1) < 1 := by decide +kernel
      have hhi1 : hiH x < 1 := by unfold hiH; grind
      have hlo1 : loH x < 1 := by have := loH_le_hiH x; grind
      have hdig := h4r d (by simp)
      simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq] at hdig
      have hW : DF.revVal (d :: rest) % 10 ≠ 0 := by rw [revVal_cons]; omega
      have hX : x.toRat = (DF.revVal (d :: rest) : Rat) * (10 : Rat) ^ ((m : Int) + 1 - ((d :: rest).length : Int)) := by
        rw [← hv]; unfold DF.outVal; rw [h1r, h3r]
      rw [h1r]
      simp only [List.length_cons, List.length_nil] at hlen
      exact exact_short hlo0 hhi0 hlo1 hhi1 (W := DF.revVal (d :: rest)) (L := (d :: rest).length)
        (K := (m : Int)) (by simp only [List.length_cons]; omega) hW (by omega) hX hXK hXlo
    · -- the digits read `x` exactly, so anything else is farther
      intro M e _ _
      rw [hv, Rat.sub_self, abs_of_nonneg Rat.le_refl]
      generalize (M : Rat) * (10 : Rat) ^ e = w
      by_cases hw : x.toRat = w
      · exact Or.inr (Or.inl hw)
      · left
        by_cases h0 : 0 ≤ w - x.toRat
        · rw [abs_of_nonneg h0]; exact Rat.lt_of_le_of_ne h0 (fun h => hw (by grind))
        · rw [abs_of_nonpos (by grind)]; grind
  · -- the bignum path (dtoa.c:2543-2787)
    rename_i hc
    have hk0 : -324 ≤ k := by
      apply Int.not_lt.1; intro hc'
      have a1 := Dk.ten_le (show k + 1 ≤ -324 by omega)
      have a2 : (10 : Rat) ^ (-324 : Int) < pw (-1074) := by decide +kernel
      grind
    have hk2 : 1 ≤ k → -52 ≤ be := by
      intro h; have := mt ku2 (by omega); omega
    have hbe' : -1074 ≤ be := by
      have : -1074 ≤ x.lsbExp := by unfold F64.lsbExp; omega
      omega
    have hx' : (b.val : Rat) * pw be < (10 : Rat) ^ (k + 1) := by rw [hD1]; exact hK
    obtain ⟨s1, s2, s3, s4, s5, s6⟩ := scales_ok bbits be i1 k b.val ti hbe' hk0 ku1 hk2 hx'
    have hsc : ((5 ^ (scalesOf bbits i1 k).2.2.1 : Nat) : Rat) *
        pw ((scalesOf bbits i1 k).1 - (scalesOf bbits i1 k).2.1) / ((5 ^ (scalesOf bbits i1 k).2.2.2 : Nat) : Rat) =
        pw be * (10 : Rat) ^ (-k) := by
      have := DF.scales_val bbits be i1 k 1 ti
      rw [Nat.one_mul] at this
      rw [this]; simp
    have hI : ∀ i0 : Int, (if denorm = true then be + ((Bias : Int) + ((P : Int) - 1) - 1 + 1)
        else 1 + (P : Int) - bbits) = i0 →
        1 ≤ i0 ∧ hiH x = pw (be - i0) ∧
        ∀ sc : Bool, (word1 x == 0 && (word0 x &&& Bndry_mask) == 0 &&
            (word0 x &&& (Exp_mask &&& 0xffefffff)) != 0) = sc →
          loH x = pw (be - i0 - (if sc = true then 1 else 0)) := by
      intro i0 hi0
      unfold Bias P at hi0
      by_cases hb0 : x.bexp = 0
      · have hdn : denorm = true := by rw [hden]; simp [hb0]
        rw [hdn] at hi0; simp only [↓reduceIte] at hi0
        have hl : x.lsbExp = -1074 := by unfold F64.lsbExp; simp [hb0]
        refine ⟨by omega, ?_, ?_⟩
        · unfold hiH; congr 1; omega
        · intro sc hsc'
          rw [sc_word us] at hsc'
          subst hsc'
          have hc : ¬ (x.frac = 0 ∧ 2 ≤ x.bexp) := by omega
          unfold loH
          rw [decide_eq_false hc, if_neg hc, if_neg (by decide)]; congr 1; omega
      · have hdn : denorm = false := by rw [hden]; simp [hb0]
        rw [hdn] at hi0; simp only [Bool.false_eq_true, ↓reduceIte] at hi0
        have h1 := hi1n hb0
        unfold Bias at h1
        have hl : x.lsbExp = (x.bexp : Int) - 1075 := by
          unfold F64.lsbExp; rw [Nat.max_def]; split <;> omega
        refine ⟨by omega, ?_, ?_⟩
        · unfold hiH; congr 1; omega
        · intro sc hsc'
          rw [sc_word us] at hsc'
          subst hsc'
          unfold loH
          by_cases hc : x.frac = 0 ∧ 2 ≤ x.bexp
          · rw [decide_eq_true hc, if_pos hc, if_pos rfl]; congr 1; omega
          · rw [decide_eq_false hc, if_neg hc, if_neg (by decide)]; congr 1; omega
    obtain ⟨r, hr, hd, hin, hns, hnr⟩ := dtoaBigLR_val x m hm b be bbits denorm kc (scalesOf bbits i1 k).1
      (scalesOf bbits i1 k).2.1 (scalesOf bbits i1 k).2.2.1 (scalesOf bbits i1 k).2.2.2 k hDn s1 s2 s4 s5
      (X := x.toRat) (lo := loH x) (hi := hiH x) (tieOK_of uf us) hI hsc hD1.symm hK hkl0 hklc (x_lt_hi uf us)
      (hi_le_lo x) hXlo
    rw [hr]
    rw [ev_word] at hin hns hnr
    exact ⟨r, rfl, hd, hin, hns, hnr⟩

/-- `NearR` read off the `DtoaOut` that `finish` builds. -/
theorem closest_of_near {X lo hi : Rat} {ev : Bool} {I : Rat → Prop} {r : List Nat × Int} (sg : Bool)
    (hI : ∀ v, I v → InIv X lo hi ev v) (h : NearR X lo hi ev r) :
    ClosestAccepted X I { digits := r.1.reverse, decpt := r.2 + 1, sign := sg } := by
  intro M e hM hv
  simp only [List.length_reverse] at hM
  rw [DF.digitsValue_eq]
  rcases h M e hM (hI _ hv) with h | h | ⟨h, h'⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · refine Or.inr (Or.inr ⟨h, fun c hc => h' c ?_⟩)
    simpa using hc

open D2 Dt Dk in
/-- `_Py_dg_dtoa(x, mode, ndigits, ...)` (dtoa.c:2197-2814, the `repr` of a float) for `mode` 0 or
outside 0-9, every `ndigits` and every finite nonzero `x`: `ShortestResult`. -/
theorem dtoaShortestRoundTrip_proven : DtoaShortestRoundTrip := by
  intro x mode nd hx hz hmode
  have h0 : _Py_dg_dtoa x mode nd = _Py_dg_dtoa x ((0 : Nat) : Int) nd := by
    by_cases h : mode = 0
    · rw [h]; rfl
    · exact dtoa_mode_outside x mode nd (by omega)
  obtain ⟨hs, hxa, -⟩ := abs_facts hx
  have hz' : x.abs.isZero = false := by
    obtain ⟨-, h2, h3⟩ := abs_fields x
    unfold F64.isZero at hz ⊢; rw [h2, h3]; exact hz
  obtain ⟨r, hr, hd, hin, hns, hnr⟩ := shortest_core x 0 (Or.inl rfl) hx hz nd
  simp only [show ((0 : Nat) != 1) = true from rfl, Bool.true_and] at hin hns hnr
  refine ⟨_, h0.trans hr, rfl, fun c hc => hd c (List.mem_reverse.1 hc), ?_, ?_, ?_⟩
  · rw [DF.digitsValue_eq]; exact inI_ofRat hxa hs hz' hin
  · intro M e hM heq
    simp only [List.length_reverse] at hM
    exact hns M e hM (ofRat_inI hxa hs hz' heq)
  · exact closest_of_near x.sign (fun v hv => ofRat_inI hxa hs hz' hv) hnr

/-- The result of mode 1 for a finite nonzero `x`: the sign of `x` and ASCII digits whose value is
strictly inside the rounding interval of `|x|` (`InIv ... false`: no endpoint, whatever the
parity of the significand), so they read back as `|x|`; no string of fewer digits is strictly
inside that interval; and of the strings of that length strictly inside it, the digits are the
closest to `|x|`, a tie going to the even last digit (`ClosestAccepted`). -/
def Mode1Result (x : F64) (out : DtoaOut) : Prop :=
  out.sign = x.sign ∧ (∀ c ∈ out.digits, isDigit c = true) ∧
    InIv x.abs.toRat (loH x.abs) (hiH x.abs) false (digitsValue out) ∧
    ofRat (digitsValue out) = x.abs ∧
    NoShortV x.abs.toRat (loH x.abs) (hiH x.abs) false (out.digits.length - 1) ∧
    ClosestAccepted x.abs.toRat (InIv x.abs.toRat (loH x.abs) (hiH x.abs) false) out

/-- Mode 1 of `_Py_dg_dtoa` (dtoa.c:2210-2212: "like 0, but with Steele & White stopping
rule"), which CPython never calls, returns `Mode1Result` for every finite nonzero `x` and every
`ndigits` (mode 1 ignores it, dtoa.c:2363-2367). -/
def DtoaMode1Shortest : Prop :=
  ∀ x : F64, x.isFinite = true → x.isZero = false → ∀ nd : Int,
    ∃ out, _Py_dg_dtoa x 1 nd = some out ∧ Mode1Result x out

open D2 Dt Dk in
theorem dtoaMode1Shortest_proven : DtoaMode1Shortest := by
  intro x hx hz nd
  obtain ⟨hs, hxa, -⟩ := abs_facts hx
  have hz' : x.abs.isZero = false := by
    obtain ⟨-, h2, h3⟩ := abs_fields x
    unfold F64.isZero at hz ⊢; rw [h2, h3]; exact hz
  obtain ⟨r, hr, hd, hin, hns, hnr⟩ := shortest_core x 1 (Or.inr rfl) hx hz nd
  simp only [show ((1 : Nat) != 1) = false from rfl, Bool.false_and] at hin hns hnr
  have hv : digitsValue { digits := r.1.reverse, decpt := r.2 + 1, sign := x.sign } = DF.outVal r := by
    rw [DF.digitsValue_eq]
  refine ⟨_, hr, rfl, fun c hc => hd c (List.mem_reverse.1 hc), ?_, ?_, ?_, ?_⟩
  · rw [hv]; exact hin
  · rw [hv]
    apply inI_ofRat hxa hs hz'
    obtain ⟨h1, h2⟩ := hin
    unfold InI InIv
    simp only [Bool.false_eq_true, and_false, or_false] at h1 h2
    exact ⟨Or.inl h1, Or.inl h2⟩
  · unfold NoShortV
    intro M e hM
    simp only [List.length_reverse] at hM
    exact hns M e hM
  · exact closest_of_near x.sign (fun v hv => hv) hnr

end DS

end PyLean.Binary64
