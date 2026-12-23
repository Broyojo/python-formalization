import PyLean.MathInt.FltHypot
import PyLean.MathInt.FltLanczos
import PyLean.MathInt.FltFsumWhole
import PyLean.MathInt.FltTriple
import PyLean.Binary64.Exact

/-!
# `vector_norm` (Modules/mathmodule.c:1896-1945): the whole body

`vector_norm(n, vec, max, found_nan)` returns `max` for an infinite `max`, a NaN when a NaN was
found, `max` when `max == 0.0` or `n <= 1`; rescales a vector whose `max` has `frexp` exponent
below `-1023` by `1/DBL_MIN` and recurses once; and otherwise scales every coordinate by
`scale = ldexp(1.0, -max_e)`, squares it with `dl_mul`, accumulates the high parts into `csum`
(started at 1.0) with `dl_fast_sum` and the low parts into `frac1`, `frac2`, then takes the square
root and applies one differential correction.

`VectorNormWhole` pins every branch, the asserts of :1922-1923, :1926-1930 (`0.5 <= max*scale <
1.0`, `fabs(x) < 1.0` after scaling, `pr.hi <= 1.0`), that the `csum` accumulation is lossless
(`csum + sum(sm.lo) == 1.0 + sum(pr.hi)` exactly, with `1 <= csum <= 2**62` so it never
overflows, for any number of coordinates), and the returned value as the rounded operations of
:1936-1944 applied to `csum` and the left-to-right rounded sums `frac1` of the `pr.lo` and
`frac2` of the `sm.lo`.
-/

namespace PyLean.MathInt

open PyLean PyLean.Binary64 PyLean.Binary64.F64

/-- One iteration of the loop at mathmodule.c:1924-1935 on `(csum, frac1, frac2)`. -/
def normStep (scale : F64) (s : F64 × F64 × F64) (x : F64) : F64 × F64 × F64 :=
  let (csum, frac1, frac2) := s
  let x := F64.mul x scale
  let pr := dl_mul x x
  let sm := dl_fast_sum csum pr.hi
  (sm.hi, F64.add frac1 pr.lo, F64.add frac2 sm.lo)

/-- mathmodule.c:1936-1944 from the loop's `(csum, frac1, frac2)`. -/
def normFinish (s : F64 × F64 × F64) (scale : F64) : F64 :=
  let (csum, frac1, frac2) := s
  let h := F64.sqrt (F64.add (F64.sub csum c1) (F64.add frac1 frac2))
  let pr := dl_mul (F64.neg h) h
  let sm := dl_fast_sum csum pr.hi
  let csum := sm.hi
  let frac1 := F64.add frac1 pr.lo
  let frac2 := F64.add frac2 sm.lo
  let x := F64.add (F64.sub csum c1) (F64.add frac1 frac2)
  let h := F64.add h (F64.div x (F64.mul c2 h))
  F64.div h scale

/-- The squared coordinate `pr = dl_mul(x*scale, x*scale)`, its high and low parts. -/
def sqHi (scale v : F64) : F64 := (dl_mul (F64.mul v scale) (F64.mul v scale)).hi
def sqLo (scale v : F64) : F64 := (dl_mul (F64.mul v scale) (F64.mul v scale)).lo

/-- The `csum` chain of `dl_fast_sum` over the high parts: the final `csum` and the `sm.lo` of
each step. -/
def csumLoop : F64 → List F64 → F64 × List F64
  | c, [] => (c, [])
  | c, h :: hs =>
    let sm := dl_fast_sum c h
    let r := csumLoop sm.hi hs
    (r.1, sm.lo :: r.2)

/-- `vector_norm` (mathmodule.c:1896-1945), the model with recursion fuel, for every input.
The documented preconditions (the comment at :1798-1803 and the assert at :1926) are used only
where stated: `max` is `fabs` of the largest coordinate (finite, every coordinate finite with
`fabs(x) <= max`), and `found_nan` says whether a NaN occurs. -/
def VectorNormWhole : Prop :=
  ∀ (fuel : Nat) (vec : List F64) (max : F64) (found_nan : Bool),
  (max.isInf = true → vector_norm fuel vec max found_nan = max) ∧
  (max.isInf = false → found_nan = true → vector_norm fuel vec max found_nan = cNaN) ∧
  (max.isFinite = true → (max.toRat = 0 ∨ vec.length ≤ 1) → vector_norm fuel vec max false = max) ∧
  (max.isFinite = true → 0 < max.toRat → 2 ≤ vec.length →
    (∀ v ∈ vec, v.isFinite = true ∧ Rat.abs v.toRat ≤ max.toRat) →
    -- :1913-1920, `max_e < -1023`: divide everything by `DBL_MIN` (exactly) and recurse once
    (max.toRat < pw (-1024) → ∀ k : Nat,
      vector_norm (k + 1) vec max false =
        F64.mul DBL_MIN (vector_norm k (vec.map (fun v => F64.div v DBL_MIN))
          (F64.div max DBL_MIN) false) ∧
      (F64.div max DBL_MIN).isFinite = true ∧
      (F64.div max DBL_MIN).toRat = max.toRat * pw 1022 ∧
      pw (-1024) ≤ (F64.div max DBL_MIN).toRat ∧
      (∀ v ∈ vec, (F64.div v DBL_MIN).isFinite = true ∧
        (F64.div v DBL_MIN).toRat = v.toRat * pw 1022)) ∧
    -- :1921-1944
    (pw (-1024) ≤ max.toRat →
      let e := (F64.frexp max).2
      let s := F64.ldexp c1 (-e)
      s.isFinite = true ∧ s.toRat = pw (-e) ∧
      (F64.mul max s).toRat = max.toRat * pw (-e) ∧
      1 / 2 ≤ (F64.mul max s).toRat ∧ (F64.mul max s).toRat < 1 ∧
      (∀ v ∈ vec, Rat.abs (F64.mul v s).toRat < 1 ∧ (sqHi s v).isFinite = true ∧
        0 ≤ (sqHi s v).toRat ∧ (sqHi s v).toRat ≤ 1 ∧ (sqLo s v).isFinite = true) ∧
      (csumLoop c1 (vec.map (sqHi s))).1.isFinite = true ∧
      1 ≤ (csumLoop c1 (vec.map (sqHi s))).1.toRat ∧
      (csumLoop c1 (vec.map (sqHi s))).1.toRat ≤ pw 62 ∧
      (∀ l ∈ (csumLoop c1 (vec.map (sqHi s))).2, l.isFinite = true) ∧
      (csumLoop c1 (vec.map (sqHi s))).1.toRat + qsum (csumLoop c1 (vec.map (sqHi s))).2 =
        1 + qsum (vec.map (sqHi s)) ∧
      vector_norm fuel vec max false =
        normFinish ((csumLoop c1 (vec.map (sqHi s))).1,
          (vec.map (sqLo s)).foldl F64.add c0,
          (csumLoop c1 (vec.map (sqHi s))).2.foldl F64.add c0) s))

/-! ## The loop, split into its three accumulators -/

theorem core_eq (vec : List F64) (e : Int) :
    vectorNormCore vec e =
      normFinish (vec.foldl (normStep (F64.ldexp c1 (-e))) (c1, c0, c0)) (F64.ldexp c1 (-e)) := rfl

theorem fold_split (s : F64) : ∀ (vec : List F64) (c f1 f2 : F64),
    vec.foldl (normStep s) (c, f1, f2) =
      ((csumLoop c (vec.map (sqHi s))).1, (vec.map (sqLo s)).foldl F64.add f1,
        (csumLoop c (vec.map (sqHi s))).2.foldl F64.add f2)
  | [], c, f1, f2 => rfl
  | v :: vs, c, f1, f2 => by
    simp only [List.foldl_cons, List.map_cons, csumLoop]
    exact fold_split s vs _ _ _

/-! ## The lossless accumulation -/

theorem rnd_2p62 : rnd (pw 62 + 1) = pw 62 := by decide +kernel

theorem csumLoop_exact : ∀ (hs : List F64) (c : F64), c.isFinite = true → 1 ≤ c.toRat →
    c.toRat ≤ pw 62 → (∀ h ∈ hs, h.isFinite = true ∧ 0 ≤ h.toRat ∧ h.toRat ≤ 1) →
    (csumLoop c hs).1.isFinite = true ∧ 1 ≤ (csumLoop c hs).1.toRat ∧
      (csumLoop c hs).1.toRat ≤ pw 62 ∧ (∀ l ∈ (csumLoop c hs).2, l.isFinite = true) ∧
      (csumLoop c hs).1.toRat + qsum (csumLoop c hs).2 = c.toRat + qsum hs
  | [], c, fc, h1, h2, _ => ⟨fc, h1, h2, (fun _ h => by cases h), rfl⟩
  | y :: hs, c, fc, h1, h2, hh => by
    obtain ⟨fh, h0, hl⟩ := hh y (by simp)
    have hle : F64.le (F64.abs y) (F64.abs c) = true := by
      rw [le_of_finite (by rw [abs_isFinite]; exact fh) (by rw [abs_isFinite]; exact fc), abs_toRat,
        abs_toRat, abs_of_nonneg h0, abs_of_nonneg (by grind)]
      simp; grind
    obtain ⟨d1, d2, -⟩ := dlFastSumExact_proven c y (isNaN_false_of_finite fc)
      (isNaN_false_of_finite fh) hle
    obtain ⟨-, d3, -⟩ := d2 fc
    rw [x86Add_fin fc fh] at d1
    obtain ⟨a1, a2⟩ := add_facts fc fh
    have fS : (ofRat (c.toRat + y.toRat)).isFinite = true := by
      apply fin_of; rw [abs_of_nonneg (by grind)]
      have : pw 62 + 1 < overflowLimit := by decide +kernel
      grind
    have fc' : (ofRat c.toRat).isFinite = true := fin_of (abs_toRat_lt fc)
    have fP : (ofRat (pw 62 + 1)).isFinite = true := by decide +kernel
    have lo1 : c.toRat ≤ rnd (c.toRat + y.toRat) := by
      have := ofRat_mono (show c.toRat ≤ c.toRat + y.toRat by grind) fc' fS
      rwa [ofRat_exact (toRat_rep fc) (abs_toRat_lt fc)] at this
    have hi1 : rnd (c.toRat + y.toRat) ≤ pw 62 := by
      have := ofRat_mono (show c.toRat + y.toRat ≤ pw 62 + 1 by grind) fS fP
      rw [show (ofRat (pw 62 + 1)).toRat = pw 62 from rnd_2p62] at this
      exact this
    have fhi : (dl_fast_sum c y).hi.isFinite = true := by rw [d1, a2]; exact fS
    have vhi : (dl_fast_sum c y).hi.toRat = rnd (c.toRat + y.toRat) := by rw [d1, a1]
    obtain ⟨flo, hex⟩ := d3 fhi
    obtain ⟨r1, r2, r3, r4, r5⟩ := csumLoop_exact hs _ fhi (by rw [vhi]; grind) (by rw [vhi]; exact hi1)
      (fun x hx => hh x (by simp [hx]))
    simp only [csumLoop]
    refine ⟨r1, r2, r3, fun l hl => ?_, ?_⟩
    · rcases List.mem_cons.1 hl with h' | h'
      · subst h'; exact flo
      · exact r4 l h'
    · rw [qsum_cons, qsum_cons]; grind

/-! ## Scaling -/

theorem c1_hasVal : HasVal c1 1 := by unfold HasVal; decide +kernel

theorem scale_val {e : Int} (h1 : -1023 ≤ e) (h2 : e ≤ 1024) :
    (F64.ldexp c1 (-e)).isFinite = true ∧ (F64.ldexp c1 (-e)).toRat = pw (-e) := by
  by_cases he : 0 ≤ e
  · have := ldexp_hasVal c1_hasVal (n := -e) (by omega) (by omega) (N := 1) (e := -e) (by decide)
      (by omega) (by omega) (by simp)
    rw [Rat.one_mul] at this; exact this
  · have := ldexp_hasVal c1_hasVal (n := -e) (by omega) (by omega) (N := 2 ^ 52) (e := -e - 52)
      (by decide) (by omega) (by omega)
      (by rw [Rat.one_mul, show pw (-e) = pw (52 + (-e - 52)) from congrArg pw (by omega), pw_add,
            show pw 52 = ((2 ^ 52 : Nat) : Rat) by decide +kernel])
    rw [Rat.one_mul] at this; exact this

theorem sq_le_one {q : Rat} (h : Rat.abs q < 1) : 0 ≤ q * q ∧ q * q ≤ 1 := by
  rw [abs_eq_ite] at h
  by_cases hq : 0 ≤ q
  · have := Rat.mul_le_mul_of_nonneg_left (show q ≤ 1 by split at h <;> grind) hq
    exact ⟨Rat.mul_nonneg hq hq, by grind⟩
  · have hq' : 0 ≤ -q := by grind
    have := Rat.mul_le_mul_of_nonneg_left (show -q ≤ 1 by split at h <;> grind) hq'
    have e : q * q = -q * -q := by grind
    exact ⟨by rw [e]; exact Rat.mul_nonneg hq' hq', by rw [e]; grind⟩

theorem dblmin_facts : DBL_MIN.isFinite = true ∧ DBL_MIN.toRat = pw (-1022) ∧
    DBL_MIN.isZero = false := by decide +kernel

theorem vectorNormWhole_proven : VectorNormWhole := by
  intro fuel vec max fn
  refine ⟨fun hi => ?_, fun hi hn => ?_, fun hf hz => ?_, fun hf hpos hlen hvec => ?_⟩
  · cases fuel <;> simp [vector_norm, hi]
  · cases fuel <;> simp [vector_norm, hi, hn]
  · have hi : max.isInf = false := isInf_false_of_finite hf
    have hc : (isZeroC max || decide (vec.length ≤ 1)) = true := by
      rcases hz with h | h
      · rw [isZeroC_eq, (isZero_iff_toRat hf).2 h]; rfl
      · simp [h]
    cases fuel <;> simp only [vector_norm, hi, hc, Bool.false_eq_true, ↓reduceIte]
  · have hi : max.isInf = false := isInf_false_of_finite hf
    have hz : max.isZero = false := by
      cases h : max.isZero
      · rfl
      · rw [toRat_of_isZero h] at hpos; exact absurd hpos (by decide)
    have hc : (isZeroC max || decide (vec.length ≤ 1)) = false := by
      rw [isZeroC_eq, hz]; simp; omega
    obtain ⟨eb1, eb2⟩ := frexp_exp_bounds hf hz
    have habs : Rat.abs max.toRat = max.toRat := abs_of_nonneg (Rat.le_of_lt hpos)
    rw [habs] at eb1 eb2
    refine ⟨fun hsmall k => ?_, fun hbig => ?_⟩
    · -- subnormal `max`
      have he : (F64.frexp max).2 < -1023 := by
        by_cases h : (F64.frexp max).2 < -1023
        · exact h
        · have := pw_le (show (-1024 : Int) ≤ (F64.frexp max).2 - 1 by omega); grind
      obtain ⟨df, dv, dz⟩ := dblmin_facts
      have hdiv : ∀ v : F64, v.isFinite = true → Rat.abs v.toRat ≤ max.toRat →
          (F64.div v DBL_MIN).isFinite = true ∧ (F64.div v DBL_MIN).toRat = v.toRat * pw 1022 := by
        intro v fv hv
        obtain ⟨q1, q2⟩ := div_facts fv df dz
        have e1 : v.toRat / DBL_MIN.toRat = v.toRat * pw 1022 := by
          rw [dv, Rat.div_def, ← pw_neg]; rfl
        rw [e1] at q1 q2
        have hb : Rat.abs (v.toRat * pw 1022) < pw (53 + (-52)) := by
          rw [abs_mul_pos _ (pw_pos _)]
          have : max.toRat * pw 1022 < pw (-1024) * pw 1022 :=
            Rat.mul_lt_mul_of_pos_right hsmall (pw_pos _)
          rw [← pw_add] at this
          have := Rat.mul_le_mul_of_nonneg_right hv (Rat.le_of_lt (pw_pos 1022))
          have : pw (-2) ≤ pw (53 + -52) := pw_le (by omega)
          grind
        have hg : OnGrid (-52) (v.toRat * pw 1022) := by
          obtain ⟨z, hz⟩ := rep_onGrid (toRat_rep fv)
          exact ⟨z, by rw [hz, Rat.mul_assoc, ← pw_add]; rfl⟩
        have hrep := rep_of_onGrid (by omega) hg hb
        have hlim : Rat.abs (v.toRat * pw 1022) < overflowLimit := by
          have := lim_pw (k := 53 + (-52)) (by omega)
          rw [abs_of_nonneg (Rat.le_of_lt (pw_pos _))] at this; grind
        exact ⟨by rw [q2]; exact fin_of hlim, by rw [q1]; exact ofRat_exact hrep hlim⟩
      obtain ⟨mf, mv⟩ := hdiv max hf (by rw [habs]; exact Rat.le_refl)
      refine ⟨?_, mf, mv, ?_, fun v hv => hdiv v (hvec v hv).1 (hvec v hv).2⟩
      · simp only [vector_norm, hi, hc, Bool.false_eq_true, ↓reduceIte, he]
      · rw [mv]
        have := abs_toRat_ge_tiny hf hz
        rw [habs] at this
        have := Rat.mul_le_mul_of_nonneg_right this (Rat.le_of_lt (pw_pos 1022))
        rw [← pw_add] at this
        have : pw (-1024) ≤ pw (-1074 + 1022) := pw_le (by omega)
        grind
    · -- the scaled loop
      obtain ⟨_, _, hp3, hp4, he1, he2⟩ := frexp_parts hf hz
      have hvn : vector_norm fuel vec max false = vectorNormCore vec (F64.frexp max).2 := by
        have hne : ¬ (F64.frexp max).2 < -1023 := by
          intro h; have := pw_le (show (F64.frexp max).2 ≤ -1024 by omega); grind
        cases fuel <;> simp only [vector_norm, hi, hc, Bool.false_eq_true, ↓reduceIte, hne]
      rw [hvn, core_eq]
      dsimp only
      generalize hE : (F64.frexp max).2 = e at eb1 eb2 hp3 hp4 he1 he2 ⊢
      have hge : -1023 ≤ e := by
        by_cases h : -1023 ≤ e
        · exact h
        · have := pw_le (show e ≤ -1024 by omega); grind
      obtain ⟨sf, sv⟩ := scale_val hge he2
      have fm := (frexp_parts hf hz).1
      have hM : (F64.mul max (F64.ldexp c1 (-e))).toRat = max.toRat * pw (-e) ∧
          (F64.mul max (F64.ldexp c1 (-e))).isFinite = true := by
        have hr : Rep binary64 (max.toRat * pw (-e)) := by rw [← hp4]; exact toRat_rep fm
        have hl : Rat.abs (max.toRat * pw (-e)) < overflowLimit := by
          rw [← hp4]; exact abs_toRat_lt fm
        obtain ⟨f1, v1⟩ := mul_exact hf sf (by rw [sv]; exact hr) (by rw [sv]; exact hl)
        exact ⟨by rw [v1, sv], f1⟩
      have hMb : 1 / 2 ≤ max.toRat * pw (-e) ∧ max.toRat * pw (-e) < 1 := by
        have k1 : pw (e - 1) * pw (-e) = 1 / 2 := by rw [← pw_add]; rw [show e - 1 + -e = -1 by omega]; decide +kernel
        have k2 : pw e * pw (-e) = 1 := by rw [← pw_add]; rw [show e + -e = 0 by omega]; exact pw_zero
        have := Rat.mul_le_mul_of_nonneg_right eb1 (Rat.le_of_lt (pw_pos (-e)))
        have := Rat.mul_lt_mul_of_pos_right eb2 (pw_pos (-e))
        grind
      generalize hS : F64.ldexp c1 (-e) = s at sf sv hM ⊢
      -- each coordinate
      have hco : ∀ v ∈ vec, Rat.abs (F64.mul v s).toRat < 1 ∧ (sqHi s v).isFinite = true ∧
          0 ≤ (sqHi s v).toRat ∧ (sqHi s v).toRat ≤ 1 ∧ (sqLo s v).isFinite = true := by
        intro v hv
        obtain ⟨fv, av⟩ := hvec v hv
        obtain ⟨m1, m2, _⟩ := mul_facts fv sf
        rw [sv] at m1 m2
        have hr : Rep binary64 (max.toRat * pw (-e)) := by rw [← hp4]; exact toRat_rep fm
        have hl : Rat.abs (max.toRat * pw (-e)) < overflowLimit := by rw [← hp4]; exact abs_toRat_lt fm
        have hb1 : -(max.toRat * pw (-e)) ≤ v.toRat * pw (-e) ∧ v.toRat * pw (-e) ≤ max.toRat * pw (-e) := by
          rw [abs_eq_ite] at av
          have hp := pw_pos (-e)
          constructor
          · have : -max.toRat ≤ v.toRat := by split at av <;> grind
            have := Rat.mul_le_mul_of_nonneg_right this (Rat.le_of_lt hp)
            grind
          · have : v.toRat ≤ max.toRat := by split at av <;> grind
            exact Rat.mul_le_mul_of_nonneg_right this (Rat.le_of_lt hp)
        obtain ⟨xf, xl, xh⟩ := op_between m1 m2 (rep_neg hr) hr (by rw [abs_neg]; exact hl) hl hb1.1 hb1.2
        have xa : Rat.abs (F64.mul v s).toRat < 1 := by
          rw [abs_eq_ite]; split <;> grind
        obtain ⟨q0, q1⟩ := sq_le_one xa
        obtain ⟨p1, p2, _⟩ := mul_facts xf xf
        obtain ⟨hf1, hl1, hu1⟩ := op_between p1 p2 rep0 (rep_pw (k := 0) (by omega)) lim0
          (lim_pw (by omega)) q0 (by rw [pw_zero]; exact q1)
        rw [pw_zero] at hu1
        have hsq : sqHi s v = F64.mul (F64.mul v s) (F64.mul v s) := rfl
        obtain ⟨-, hlo, -⟩ := dlMulExact_proven _ _ xf xf
        refine ⟨xa, by rw [hsq]; exact hf1, by rw [hsq]; exact hl1, by rw [hsq]; exact hu1, ?_⟩
        exact (hlo (by rw [show (dl_mul (F64.mul v s) (F64.mul v s)).hi = sqHi s v from rfl, hsq]; exact hf1)).1
      have hc1 : c1.isFinite = true ∧ c1.toRat = 1 := by decide +kernel
      obtain ⟨r1, r2, r3, r4, r5⟩ := csumLoop_exact (vec.map (sqHi s)) c1 hc1.1 (by rw [hc1.2]; exact Rat.le_refl)
        (by rw [hc1.2]; exact Rat.le_of_lt (by decide +kernel)) (by
          intro h hh
          obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hh
          obtain ⟨_, a, b, c, _⟩ := hco v hv
          exact ⟨a, b, c⟩)
      rw [hc1.2] at r5
      refine ⟨sf, sv, hM.1, by rw [hM.1]; exact hMb.1, by rw [hM.1]; exact hMb.2, hco, r1, r2, r3, r4,
        r5, ?_⟩
      rw [fold_split]

end PyLean.MathInt
