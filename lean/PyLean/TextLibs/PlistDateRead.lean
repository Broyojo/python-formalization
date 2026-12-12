import PyLean.TextLibs.PlistDate
import PyLean.MathInt.FltRemainder

/-!
What `timedelta(seconds=f)` (the reader's token 0x33, :587-595) does with a double `f`, in exact
rational terms.

`delta_new_impl` (Modules/_datetimemodule.c:2832-2932) with only `seconds` calls `accum`
(:2733-2811): `modf` splits `f` exactly into its integral part `I` and fraction `F`, `I * 10**6`
is added as an int, then `1e6 * F` is computed **in double arithmetic** (one rounding), split
again by `modf`, its integral part added and its fraction kept as `leftover_us`; a nonzero
leftover is rounded to the nearest integer, ties to even with respect to the running sum
(:2887-2922). The result, in microseconds, is therefore

  `roundHalfEven(I * 10**6 + fl(10**6 * F))`

where `fl` is rounding to the nearest double (ties to even). The rounding of the product is
observable: `timedelta(seconds=0.0054025)` is 5402 microseconds on 3.15.2, while the exact value of
that double times 10**6 lies above 5402.5 (measured; 1018 of 557066 sampled doubles differ from
the exactly rounded value, all at |f| < 0.01). The microseconds of a date read back therefore
depend on `f`'s precision: a datetime near 2001 keeps them, one in 2300 can move by one, one in
the year 9000 can lose them.
-/

namespace PyLean.TextLibs.Plist

open PyLean PyLean.TextLibs PyLean.Binary64 PyLean.Binary64.F64

/-! ## Rounding a rational -/

/-- Python's round-half-to-even of a rational, to an integer. -/
def roundHalfEven (q : Rat) : Int :=
  let n := q.floor
  if q - n < mkRat 1 2 then n
  else if mkRat 1 2 < q - n then n + 1
  else if n % 2 = 0 then n else n + 1

/-- `timedelta(seconds=f)` in microseconds, for a finite double `f`: its integral part (toward
zero) times 10**6, plus the double nearest 10**6 times its fraction, rounded half to even. -/
def secondsToUs (f : F64) : Int :=
  roundHalfEven ((f.truncInt * 1000000 : Int) +
    (F64.ofRat (1000000 * (f.toRat - (f.truncInt : Rat)))).toRat)

theorem half_pos : (0 : Rat) < mkRat 1 2 := by decide

theorem floor_unique {q : Rat} {n : Int} (h1 : (n : Rat) ≤ q) (h2 : q < (n : Rat) + 1) :
    q.floor = n := by
  have a1 := Rat.floor_le q
  have a2 := Rat.lt_floor_add_one q
  have b1 : (n : Rat) < (q.floor : Rat) + 1 := by grind
  have b2 : (q.floor : Rat) < (n : Rat) + 1 := by grind
  have c1 : (n : Rat) < ((q.floor + 1 : Int) : Rat) := by rw [Rat.intCast_add]; exact b1
  have c2 : (q.floor : Rat) < ((n + 1 : Int) : Rat) := by rw [Rat.intCast_add]; exact b2
  have d1 := Rat.intCast_lt_intCast.1 c1
  have d2 := Rat.intCast_lt_intCast.1 c2
  omega

/-- `roundHalfEven` of a rational between `n` and `n + 1`. -/
theorem rhe_of_between {q : Rat} {n : Int} (h1 : (n : Rat) ≤ q) (h2 : q < (n : Rat) + 1) :
    roundHalfEven q = if q - n < mkRat 1 2 then n
      else if mkRat 1 2 < q - n then n + 1 else if n % 2 = 0 then n else n + 1 := by
  unfold roundHalfEven
  rw [floor_unique h1 h2]

theorem rhe_int (n : Int) : roundHalfEven (n : Rat) = n := by
  rw [rhe_of_between (n := n) (Rat.le_refl) (by grind)]
  rw [if_pos (by rw [Rat.sub_self]; exact half_pos)]

theorem cast1 : ((1 : Int) : Rat) = 1 := rfl

theorem rzero_sub (a : Rat) : 0 - a = -a := by grind

theorem one_lt_limit : (1 : Rat) < overflowLimit := by
  have := pw_natAbs_le_limit
  have h : (1 : Rat) ≤ ((2 ^ 53 : Nat) : Rat) := by
    have : ((1 : Nat) : Rat) ≤ ((2 ^ 53 : Nat) : Rat) := Rat.natCast_le_natCast.2 (by decide)
    simpa using this
  grind

/-- `x + w` where `w` rounds a leftover `L` (`0 < |L| < 1`) is `roundHalfEven (x + L)` exactly
when `w` is the nearest integer, ties going to make `x + w` even. -/
theorem rhe_shift (x : Int) (L : Rat) (w : Int) (hL1 : -1 < L) (hL2 : L < 1)
    (hpos : 0 < L → (L < mkRat 1 2 → w = 0) ∧ (mkRat 1 2 < L → w = 1) ∧
      (L = mkRat 1 2 → w = if x % 2 = 0 then 0 else 1))
    (hneg : L < 0 → (-mkRat 1 2 < L → w = 0) ∧ (L < -mkRat 1 2 → w = -1) ∧
      (L = -mkRat 1 2 → w = if x % 2 = 0 then 0 else -1)) (hz : L ≠ 0) :
    x + w = roundHalfEven ((x : Rat) + L) := by
  have hh : (0 : Rat) < mkRat 1 2 := half_pos
  have hh1 : mkRat 1 2 + mkRat 1 2 = (1 : Rat) := by decide +kernel
  by_cases hp : 0 < L
  · obtain ⟨a, b, c⟩ := hpos hp
    rw [rhe_of_between (n := x) (by grind) (by grind)]
    have e : (x : Rat) + L - x = L := by grind
    rw [e]
    by_cases h1 : L < mkRat 1 2
    · rw [if_pos h1, a h1]; omega
    · rw [if_neg h1]
      by_cases h2 : mkRat 1 2 < L
      · rw [if_pos h2, b h2]
      · rw [if_neg h2]
        have h3 : L = mkRat 1 2 := by grind
        rw [c h3]; split <;> omega
  · have hn : L < 0 := by grind
    obtain ⟨a, b, c⟩ := hneg hn
    have c1 : ((x - 1 : Int) : Rat) = (x : Rat) - 1 := by rw [Rat.intCast_sub, cast1]
    rw [rhe_of_between (n := x - 1) (by rw [c1]; grind) (by rw [c1]; grind)]
    have e : (x : Rat) + L - ((x - 1 : Int) : Rat) = L + 1 := by rw [c1]; grind
    rw [e]
    by_cases h1 : -mkRat 1 2 < L
    · rw [if_neg (by grind), if_pos (by grind), a h1]; omega
    · by_cases h2 : L < -mkRat 1 2
      · rw [if_pos (by grind), b h2]; omega
      · have h3 : L = -mkRat 1 2 := by grind
        rw [if_neg (by grind), if_neg (by grind), c h3]
        split <;> split <;> omega

/-! ## The rounding of the leftover, :2887-2922 -/

def fhalf : F64 := F64.ofRat (mkRat 1 2)

theorem fhalf_facts : fhalf.isFinite = true ∧ fhalf.toRat = mkRat 1 2 ∧ fhalf.isZero = false ∧
    fhalf.sign = false := by decide +kernel

theorem wholeUs_eq (x : Int) (L : F64) : wholeUs x L =
    (if F64.eq (F64.abs (F64.sub (F64.roundAway L) L)) fhalf then
      F64.sub (F64.mul (F64.ofInt 2) (F64.roundAway (F64.mul (F64.add L (F64.ofInt (x % 2))) fhalf)))
        (F64.ofInt (x % 2))
    else F64.roundAway L).truncInt := rfl

/-- At a tie the formula of :2915-2918 makes `x + whole` even. -/
theorem wholeUs_half (x : Int) : wholeUs x fhalf = if x % 2 = 0 then 0 else 1 := by
  rw [wholeUs_eq]
  have h : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases h with h | h <;> rw [h] <;> decide +kernel

theorem wholeUs_neghalf (x : Int) : wholeUs x fhalf.neg = if x % 2 = 0 then 0 else -1 := by
  rw [wholeUs_eq]
  have h : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases h with h | h <;> rw [h] <;> decide +kernel

/-- C `round` of a finite nonzero `L` with `|L| < 1`: the signed zero below one half, else ±1. -/
theorem roundAway_small {L : F64} (hf : L.isFinite = true) (hz : L.isZero = false)
    (h1 : -1 < L.toRat) (h2 : L.toRat < 1) :
    (Rat.abs L.toRat < mkRat 1 2 → F64.roundAway L = F64.zero L.sign) ∧
    (mkRat 1 2 ≤ Rat.abs L.toRat → F64.roundAway L = F64.ofInt (if L.sign then -1 else 1)) := by
  have hn := isNaN_false_of_finite hf
  have e : F64.roundAway L = ofIntS L.sign
      (if L.sign then -((if L.sign then -L.toRat else L.toRat) + mkRat 1 2).floor
        else ((if L.sign then -L.toRat else L.toRat) + mkRat 1 2).floor) := by
    simp [F64.roundAway, hn, hf, hz]
  have hs := MathInt.toRat_neg_iff_sign hf hz
  have ha : (if L.sign then -L.toRat else L.toRat) = Rat.abs L.toRat := by
    rw [abs_eq_ite]
    cases hL : L.sign
    · have : ¬ L.toRat < 0 := by rw [hs]; simp [hL]
      simp [this]
    · have : L.toRat < 0 := by rw [hs]; exact hL
      simp [this]
  rw [ha] at e
  have hab := abs_nonneg L.toRat
  have hlt : Rat.abs L.toRat < 1 := by rw [abs_eq_ite]; split <;> grind
  have hh : (0 : Rat) < mkRat 1 2 := half_pos
  have hh1 : mkRat 1 2 + mkRat 1 2 = (1 : Rat) := by decide +kernel
  have c0 : ((0 : Int) : Rat) = 0 := rfl
  refine ⟨fun hsm => ?_, fun hbg => ?_⟩
  · have hfl : (Rat.abs L.toRat + mkRat 1 2).floor = 0 :=
      floor_unique (by rw [c0]; grind) (by rw [c0]; grind)
    rw [e, hfl]
    simp [ofIntS]
  · have hfl : (Rat.abs L.toRat + mkRat 1 2).floor = 1 :=
      floor_unique (by rw [cast1]; grind) (by rw [cast1]; grind)
    rw [e, hfl]
    cases L.sign <;> simp [ofIntS]

theorem ofInt_pm1 (s : Bool) : (F64.ofInt (if s then -1 else 1)).isFinite = true ∧
    (F64.ofInt (if s then -1 else 1)).toRat = (if s then -1 else 1 : Int) ∧
    (F64.ofInt (if s then -1 else 1)).sign = s := by
  cases s <;> decide +kernel

/-- `x + whole_us` is the leftover added to `x`, rounded half to even, for every nonzero finite
leftover of magnitude below 1. -/
theorem wholeUs_spec (x : Int) {L : F64} (hf : L.isFinite = true) (hz0 : L.toRat ≠ 0)
    (h1 : -1 < L.toRat) (h2 : L.toRat < 1) :
    x + wholeUs x L = roundHalfEven ((x : Rat) + L.toRat) := by
  have hz : L.isZero = false := by
    cases h : L.isZero
    · rfl
    · exact absurd (toRat_of_isZero h) hz0
  have hs := MathInt.toRat_neg_iff_sign hf hz
  obtain ⟨ra, rb⟩ := roundAway_small hf hz h1 h2
  obtain ⟨hff, hfv, hfz, hfs⟩ := fhalf_facts
  have hh : (0 : Rat) < mkRat 1 2 := half_pos
  -- the general step: `whole` finite with integer value `w`, `w - L` exact and not a half
  have step : ∀ (W : F64) (w : Int), F64.roundAway L = W → W.isFinite = true → W.toRat = w →
      Rep binary64 ((w : Rat) - L.toRat) → Rat.abs ((w : Rat) - L.toRat) < 1 →
      Rat.abs ((w : Rat) - L.toRat) ≠ mkRat 1 2 → wholeUs x L = w := by
    intro W w hW hWf hWv hrep hlt1 hne
    obtain ⟨sv, sf, _⟩ := MathInt.sub_facts hWf hf
    have hlim : Rat.abs ((w : Rat) - L.toRat) < overflowLimit :=
      by have := one_lt_limit; grind
    rw [hWv] at sv sf
    have hv : (F64.sub W L).toRat = (w : Rat) - L.toRat := by rw [sv]; exact ofRat_exact hrep hlim
    have hfin : (F64.sub W L).isFinite = true := by rw [sf]; exact (ofRat_isFinite _).2 hlim
    have habsf : (F64.abs (F64.sub W L)).isFinite = true := by rw [MathInt.abs_isFinite]; exact hfin
    have heq : F64.eq (F64.abs (F64.sub W L)) fhalf = false := by
      rw [eq_of_finite habsf hff, MathInt.abs_toRat, hv, hfv]
      exact decide_eq_false hne
    rw [wholeUs_eq, hW, heq]
    exact truncInt_of_int hWv
  have hh1 : mkRat 1 2 + mkRat 1 2 = (1 : Rat) := by decide +kernel
  have c0 : ((0 : Int) : Rat) = 0 := rfl
  apply rhe_shift x L.toRat _ h1 h2 _ _ hz0
  · intro hp
    have hsg : L.sign = false := by
      cases h : L.sign
      · rfl
      · rw [← hs] at h; exact absurd h (Rat.not_lt.2 (Rat.le_of_lt hp))
    have habs : Rat.abs L.toRat = L.toRat := abs_of_nonneg (Rat.le_of_lt hp)
    refine ⟨fun hlt => ?_, fun hgt => ?_, fun heq => ?_⟩
    · have hW := ra (by rw [habs]; exact hlt)
      apply step _ 0 hW (zero_isFinite _) (zero_toRat _)
      · rw [c0, rzero_sub]; exact rep_neg (toRat_rep hf)
      · rw [c0, rzero_sub, abs_neg, habs]; exact h2
      · rw [c0, rzero_sub, abs_neg, habs]; intro h; rw [h] at hlt; exact Rat.lt_irrefl hlt
    · have hW := rb (by rw [habs]; exact Rat.le_of_lt hgt)
      rw [hsg] at hW
      obtain ⟨of, ov, os⟩ := ofInt_pm1 false
      simp only [Bool.false_eq_true, ite_false] at hW of ov os
      apply step _ 1 hW of ov
      · rw [cast1]
        have := MathInt.sterbenz of hf os hsg (by rw [ov, cast1]; exact Rat.le_of_lt h2)
          (by rw [ov, cast1]; grind)
        rwa [ov, cast1] at this
      · rw [cast1, abs_of_nonneg (by grind)]; grind
      · rw [cast1, abs_of_nonneg (by grind)]; grind
    · have hL : L = fhalf := toRat_inj hf hff hz (by rw [heq, hfv])
      rw [hL, wholeUs_half]
  · intro hn
    have hsg : L.sign = true := by rw [← hs]; exact hn
    have habs : Rat.abs L.toRat = -L.toRat := abs_of_nonpos (Rat.le_of_lt hn)
    refine ⟨fun hlt => ?_, fun hgt => ?_, fun heq => ?_⟩
    · have hW := ra (by rw [habs]; grind)
      apply step _ 0 hW (zero_isFinite _) (zero_toRat _)
      · rw [c0, rzero_sub]; exact rep_neg (toRat_rep hf)
      · rw [c0, rzero_sub, abs_neg, habs]; grind
      · rw [c0, rzero_sub, abs_neg, habs]; intro h; grind
    · have hW := rb (by rw [habs]; grind)
      rw [hsg] at hW
      obtain ⟨of, ov, os⟩ := ofInt_pm1 false
      simp only [Bool.false_eq_true, ite_false] at of ov os
      simp only [ite_true] at hW
      obtain ⟨of', ov', _⟩ := ofInt_pm1 true
      simp only [ite_true] at of' ov'
      have hnf : L.neg.isFinite = true := by rw [neg_isFinite]; exact hf
      have hns : L.neg.sign = false := by rw [(neg_fields L).1, hsg]; rfl
      have hnv : L.neg.toRat = -L.toRat := toRat_neg L
      apply step _ (-1) hW of' ov'
      · have := MathInt.sterbenz of hnf os hns (by rw [ov, cast1, hnv]; grind)
          (by rw [ov, cast1, hnv]; grind)
        rw [ov, cast1, hnv] at this
        have e : (((-1 : Int)) : Rat) - L.toRat = -(1 - -L.toRat) := by
          rw [show ((-1 : Int) : Rat) = -1 from rfl]; grind
        rw [e]; exact rep_neg this
      · rw [show ((-1 : Int) : Rat) = -1 from rfl, abs_of_nonpos (by grind)]; grind
      · rw [show ((-1 : Int) : Rat) = -1 from rfl, abs_of_nonpos (by grind)]; grind
    · have hL : L = fhalf.neg := by
        apply toRat_inj hf (by rw [neg_isFinite]; exact hff) hz
        rw [toRat_neg, hfv, heq]
      rw [hL, wholeUs_neghalf]

/-! ## `accum` and `delta_new_impl` on a finite double -/

theorem trunc_facts {f : F64} (hf : f.isFinite = true) :
    (F64.trunc f).isFinite = true ∧ (F64.trunc f).toRat = (f.truncInt : Rat) := by
  by_cases hz : f.isZero = true
  · have e : F64.trunc f = f := by simp [F64.trunc, isNaN_false_of_finite hf, hz]
    have h0 : f.truncInt = 0 := truncInt_of_int (t := 0) (by rw [toRat_of_isZero hz]; rfl)
    rw [e, h0, toRat_of_isZero hz]; exact ⟨hf, rfl⟩
  · exact trunc_value hf (by simpa using hz)

/-- The fraction `x - trunc(x)` of a finite double is exact and below 1 in magnitude. -/
theorem frac_facts {f : F64} (hf : f.isFinite = true) :
    (F64.sub f (F64.trunc f)).isFinite = true ∧
    (F64.sub f (F64.trunc f)).toRat = f.toRat - (f.truncInt : Rat) ∧
    -1 < f.toRat - (f.truncInt : Rat) ∧ f.toRat - (f.truncInt : Rat) < 1 := by
  obtain ⟨tf, tv⟩ := trunc_facts hf
  obtain ⟨sv, sf, _⟩ := MathInt.sub_facts hf tf
  rw [tv] at sv sf
  obtain ⟨tb1, tb2⟩ := trunc_bounds hf
  have hb : -1 < f.toRat - (f.truncInt : Rat) ∧ f.toRat - (f.truncInt : Rat) < 1 := by
    by_cases hp : 0 < f.toRat
    · have := tb1 hp; constructor <;> grind
    · by_cases hn : f.toRat < 0
      · have := tb2 hn; constructor <;> grind
      · have h0 : f.toRat = 0 := by grind
        have : f.truncInt = 0 := truncInt_of_int (t := 0) (by rw [h0]; rfl)
        rw [h0, this]; constructor <;> decide +kernel
  have hlim : Rat.abs (f.toRat - (f.truncInt : Rat)) < overflowLimit := by
    have := one_lt_limit
    rw [abs_eq_ite]; split <;> grind
  exact ⟨by rw [sf]; exact (ofRat_isFinite _).2 hlim,
    by rw [sv]; exact ofRat_exact (MathInt.frac_rep hf) hlim, hb.1, hb.2⟩

theorem modf_finite {f : F64} (hf : f.isFinite = true) : modf f = (F64.sub f (F64.trunc f), F64.trunc f) := by
  simp [modf, isNaN_false_of_finite hf, isInf_false_of_finite hf]

theorem long_trunc {f : F64} (hf : f.isFinite = true) : longFromDouble (F64.trunc f) = .ok f.truncInt := by
  obtain ⟨tf, tv⟩ := trunc_facts hf
  simp [longFromDouble, isNaN_false_of_finite tf, isInf_false_of_finite tf, truncInt_of_int tv]

theorem f1e6_facts : (F64.ofInt 1000000).isFinite = true ∧ (F64.ofInt 1000000).toRat = 1000000 := by
  decide +kernel

/-- `timedelta(seconds=f)` for a finite double `f` is the timedelta of `secondsToUs f`
microseconds (with `microseconds_to_delta_ex`'s range checks). -/
theorem delta_finite {f : F64} (hf : f.isFinite = true) :
    deltaFromSeconds f = Datetime.usToDeltaC (secondsToUs f) := by
  obtain ⟨ff, fv, fb1, fb2⟩ := frac_facts hf
  have z0 : (F64.zero false).isFinite = true := zero_isFinite false
  have hacc : accumSeconds f = (if f.toRat - (f.truncInt : Rat) = 0 then
      .ok (0 + f.truncInt * 1000000, F64.zero false)
      else
        let D := F64.mul (F64.ofInt 1000000) (F64.sub f (F64.trunc f))
        .ok (0 + f.truncInt * 1000000 + D.truncInt,
          F64.add (F64.zero false) (F64.sub D (F64.trunc D)))) := by
    have heq : F64.eq (F64.sub f (F64.trunc f)) (F64.zero false) =
        decide (f.toRat - (f.truncInt : Rat) = 0) := by
      rw [eq_of_finite ff z0, fv, zero_toRat]
    by_cases h0 : f.toRat - (f.truncInt : Rat) = 0
    · simp only [accumSeconds, modf_finite hf, long_trunc hf, bind, Except.bind, heq, h0,
        decide_true, ite_true, pure, Except.pure]
    · obtain ⟨mf, mv⟩ := f1e6_facts
      obtain ⟨dv, dfin, dnan⟩ := MathInt.mul_facts mf ff
      have hlim : Rat.abs (1000000 * (f.toRat - (f.truncInt : Rat))) < overflowLimit := by
        have := pw_natAbs_le_limit
        have c : ((2 ^ 53 : Nat) : Rat) = 9007199254740992 := by simp
        rw [c] at this
        rw [abs_eq_ite]; split <;> grind
      have Df : (F64.mul (F64.ofInt 1000000) (F64.sub f (F64.trunc f))).isFinite = true := by
        rw [dfin, mv, fv]; exact (ofRat_isFinite _).2 hlim
      simp only [accumSeconds, modf_finite hf, long_trunc hf, bind, Except.bind, heq, h0,
        decide_false, Bool.false_eq_true, ite_false, modf_finite Df, long_trunc Df, pure, Except.pure]
  unfold deltaFromSeconds
  rw [hacc]
  unfold secondsToUs
  by_cases h0 : f.toRat - (f.truncInt : Rat) = 0
  · rw [if_pos h0]
    simp only [bind, Except.bind]
    rw [show F64.ne (F64.zero false) (F64.zero false) = false by decide +kernel]
    simp only [Bool.false_eq_true, ite_false]
    rw [h0, Rat.mul_zero, ofRat_zero, zero_toRat, Rat.add_zero, rhe_int, Int.zero_add]
  · rw [if_neg h0]
    simp only [bind, Except.bind]
    obtain ⟨mf, mv⟩ := f1e6_facts
    obtain ⟨dv, dfin, _⟩ := MathInt.mul_facts mf ff
    have hlim : Rat.abs (1000000 * (f.toRat - (f.truncInt : Rat))) < overflowLimit := by
      have := pw_natAbs_le_limit
      have c : ((2 ^ 53 : Nat) : Rat) = 9007199254740992 := by simp
      rw [c] at this
      rw [abs_eq_ite]; split <;> grind
    generalize hD : F64.mul (F64.ofInt 1000000) (F64.sub f (F64.trunc f)) = D at dv dfin
    have Df : D.isFinite = true := by rw [dfin, mv, fv]; exact (ofRat_isFinite _).2 hlim
    have hDv : D.toRat = (F64.ofRat (1000000 * (f.toRat - (f.truncInt : Rat)))).toRat := by
      rw [dv, mv, fv]
    obtain ⟨gf, gv, gb1, gb2⟩ := frac_facts Df
    -- leftover_us = 0.0 + fracpart
    obtain ⟨lv, lfin, _⟩ := MathInt.sub_facts z0 (by rw [neg_isFinite]; exact gf)
    have hL : (F64.add (F64.zero false) (F64.sub D (F64.trunc D))).isFinite = true ∧
        (F64.add (F64.zero false) (F64.sub D (F64.trunc D))).toRat = D.toRat - (D.truncInt : Rat) := by
      rw [add_of_finite z0 gf, zero_toRat, Rat.zero_add, gv]
      split
      · rename_i h; exact ⟨zero_isFinite _, by rw [zero_toRat, h]⟩
      · have hl2 : Rat.abs (D.toRat - (D.truncInt : Rat)) < overflowLimit := by
          have := one_lt_limit; rw [abs_eq_ite]; split <;> grind
        rw [← gv]
        exact ⟨(ofRat_isFinite _).2 (by rw [gv]; exact hl2), ofRat_exact (toRat_rep gf) (by rw [gv]; exact hl2)⟩
    obtain ⟨Lf, Lv⟩ := hL
    have hne : F64.ne (F64.add (F64.zero false) (F64.sub D (F64.trunc D))) (F64.zero false) =
        !decide (D.toRat - (D.truncInt : Rat) = 0) := by
      unfold F64.ne; rw [eq_of_finite Lf z0, Lv, zero_toRat]
    rw [hne, ← hDv]
    have c6 : ((f.truncInt * 1000000 : Int) : Rat) = (f.truncInt : Rat) * 1000000 := by
      rw [Rat.intCast_mul]; rfl
    by_cases hz : D.toRat - (D.truncInt : Rat) = 0
    · simp only [hz, decide_true, Bool.not_true, Bool.false_eq_true, ite_false]
      have : D.toRat = (D.truncInt : Rat) := by grind
      rw [this, ← Rat.intCast_add, rhe_int, Int.zero_add]
    · simp only [hz, decide_false, Bool.not_false, ite_true]
      have := wholeUs_spec (0 + f.truncInt * 1000000 + D.truncInt) Lf (by rw [Lv]; exact hz)
        (by rw [Lv]; exact gb1) (by rw [Lv]; exact gb2)
      rw [this, Lv]
      congr 2
      rw [Int.zero_add, Rat.intCast_add, c6]
      grind

/-! ## `epoch + timedelta(seconds=f)` -/

/-- The datetime `datetime(2001, 1, 1) + timedelta(microseconds=x)` as microseconds since the
epoch, with each refusal: the day count beyond a C `int` (`microseconds_to_delta_ex`), beyond
`timedelta`'s 999999999 days, and outside `datetime.min..datetime.max`. -/
def epochPlusUs (x : Int) : Py Int :=
  let d := x / 86400000000
  if ¬ Datetime.fitsCInt d then .error (.overflowError "Python int too large to convert to C int")
  else if ¬ (-999999999 ≤ d ∧ d ≤ 999999999) then
    .error (.overflowError s!"days={d}; must have magnitude <= 999999999")
  else if x < dtMinUs ∨ dtMaxUs < x then .error (.overflowError "date value out of range")
  else .ok x

theorem epoch_all (x : Int) : (Datetime.usToDeltaC x >>= epochPlus) = epochPlusUs x := by
  by_cases hr : x < dtMinUs ∨ dtMaxUs < x
  · rw [Datetime.usToDeltaC_eq]
    unfold epochPlusUs
    by_cases h1 : Datetime.fitsCInt (x / 86400000000)
    · rw [if_pos h1, if_neg (by simpa using h1)]
      unfold Datetime.mkDeltaN Datetime.MAX_DELTA_DAYS
      by_cases h2 : -999999999 ≤ x / 86400000000 ∧ x / 86400000000 ≤ 999999999
      · rw [if_pos h2, if_neg (by simpa using h2), if_pos hr]
        simp only [dtMinUs, dtMaxUs] at hr
        have e1 : epochOrdinal = 730486 := rfl
        have e2 : maxOrdinal = 3652059 := rfl
        simp only [bind, Except.bind, epochPlus, e1, e2]
        rw [if_pos (by omega), if_neg (by omega), if_pos (by omega)]
      · rw [if_neg h2, if_pos (by simpa using h2)]
        rfl
    · rw [if_neg h1, if_pos (by simpa using h1)]
      rfl
  · have h1 : dtMinUs ≤ x := by omega
    have h2 : x ≤ dtMaxUs := by omega
    rw [epoch_whole x h1 h2]
    simp only [dtMinUs, dtMaxUs] at h1 h2
    unfold epochPlusUs Datetime.fitsCInt
    rw [if_neg (by omega), if_neg (by omega), if_neg hr]

/-- The token-0x33 computation, :588-595, for every double: NaN and the infinities are refused by
`PyLong_FromDouble`, every finite `f` gives `epochPlusUs (secondsToUs f)`. -/
theorem date_read (f : F64) : (deltaFromSeconds f >>= epochPlus) =
    if f.isNaN then .error (.valueError "cannot convert float NaN to integer")
    else if f.isInf then .error (.overflowError "cannot convert float infinity to integer")
    else epochPlusUs (secondsToUs f) := by
  rcases classify f with hf | hi | hn
  · rw [isNaN_false_of_finite hf, isInf_false_of_finite hf, delta_finite hf, epoch_all]
    simp only [Bool.false_eq_true, ite_false]
  · have hn := not_nan_of_inf hi
    simp [deltaFromSeconds, accumSeconds, modf, longFromDouble, hi, hn, bind, Except.bind]
  · simp [deltaFromSeconds, accumSeconds, modf, longFromDouble, hn, bind, Except.bind]

end PyLean.TextLibs.Plist
