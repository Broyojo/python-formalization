import PyLean.MathInt.FltEft
import PyLean.MathInt.FltSumprodProps

/-!
# Triple-length arithmetic and the float path of `math.sumprod`

`tl_fma` (Modules/mathmodule.c:171-180) adds the exact product `x*y` (from `dl_mul`) to a
running `(hi, lo, tiny)` with three `dl_sum`s; `tl_to_d` (:182-187) folds the total back to one
double. Using the error-free transformations of `FltEft`:

* `TlFmaWhole`: on every input, the new `hi` is `hi + fl(x*y)` in C arithmetic; when all three
  `dl_sum`s are exact (`TwoSumOk`), `new.hi + new.lo + r1.lo + r2.lo == hi + lo + pr.hi + pr.lo`
  exactly, `new.lo = fl(fl(lo + pr.lo) + sm.lo)` and `tiny` gains `r1.lo` then `r2.lo` by C
  addition; otherwise `tiny` is a NaN (and `lo` too when the first `dl_sum` fails), whether or not
  `hi` is finite. (`TlFmaExact` is the lemma for the bounded case.)
* `TlToDWhole`: on every input, `tl_to_d` is `(tiny + l) + h` with `h + l == hi + lo` exactly when
  `dl_sum(lo, hi)` is exact, and a NaN (the x86-64 default NaN) otherwise.
* `SumprodFloatPath`: `math_sumprod_impl` (:2137-2347) keeps the triple-length total over the
  float/float, float/int and int/float pairs while every new `hi` is finite and returns
  `0 + tl_to_d(total)` (`PyNumber_Add` with the int start); at a non-finite `hi` (:2284) or a pair
  it does not take it hands `0 + tl_to_d(total)` to the generic loop, which restarts at that pair;
  with the hypotheses of `TlFmaExact` at every step the total satisfies
  `hi + lo + sum(es) == sum(x_i*y_i)` exactly and `tiny` is the left-to-right float sum of `es`.
* `SumprodFloatNoNaN` (refuted): the `isfinite(new_flt_total.hi)` check (:2284) does not keep
  the path finite: `sumprod([-3 * 2**970, DBL_MAX], [1.0, 1.0])` is `nan`.
-/

namespace PyLean.MathInt

open PyLean PyLean.Binary64 PyLean.Binary64.F64

theorem rnd_abs_le {q : Rat} (hf : (ofRat q).isFinite = true) : Rat.abs (rnd q) ≤ 2 * Rat.abs q := by
  have hn := rnd_nearest hf rep_zero
  rw [show q - 0 = q by grind] at hn
  have := abs_sub_ge (rnd q) q
  rw [show rnd q - q = -(q - rnd q) by grind, abs_neg] at this
  grind

theorem err_le {q : Rat} (hf : (ofRat q).isFinite = true) : Rat.abs (q - rnd q) ≤ Rat.abs q := by
  have hn := rnd_nearest hf rep_zero
  rwa [show q - 0 = q by grind] at hn

/-- A lemma for the bounded case (used by `SumprodFloatPath`; the statement over every input is
`TlFmaWhole` below): `tl_fma(x, y, total)` for finite doubles and a finite `total.hi`, `total.lo`, when the
product's error is a double (the exponents of the lowest set bits of `x` and `y` sum to at least
`-1074`) and `|hi| + 2|lo| + 4|x*y|` is below the overflow limit: the new `hi` is
`fl(hi + fl(x*y))`, the new `hi` and `lo` are finite, and for two finite doubles `e1`, `e2`
(the errors `r1.lo`, `r2.lo`) `new.hi + new.lo + e1 + e2 == hi + lo + x*y` exactly and
`new.tiny == (tiny + e1) + e2` in C arithmetic. -/
def TlFmaExact : Prop :=
  ∀ (x y : F64) (T : TripleLength), x.isFinite = true → y.isFinite = true →
    T.hi.isFinite = true → T.lo.isFinite = true →
    -1074 ≤ x.lsbExp + y.lsbExp →
    Rat.abs T.hi.toRat + 2 * Rat.abs T.lo.toRat + 4 * Rat.abs (x.toRat * y.toRat) < overflowLimit →
    (tl_fma x y T).hi = F64.add T.hi (F64.mul x y) ∧
    (tl_fma x y T).hi.isFinite = true ∧ (tl_fma x y T).lo.isFinite = true ∧
    ∃ e1 e2 : F64, e1.isFinite = true ∧ e2.isFinite = true ∧
      (tl_fma x y T).hi.toRat + (tl_fma x y T).lo.toRat + e1.toRat + e2.toRat =
        T.hi.toRat + T.lo.toRat + x.toRat * y.toRat ∧
      (tl_fma x y T).tiny = x86Add (x86Add T.tiny e1) e2

theorem tlFmaExact_proven : TlFmaExact := by
  intro x y T fx fy fh fl hk hb
  have a1 := abs_nonneg T.hi.toRat
  have a2 := abs_nonneg T.lo.toRat
  have a3 := abs_nonneg (x.toRat * y.toRat)
  have hxy : Rat.abs (x.toRat * y.toRat) < overflowLimit := by grind
  obtain ⟨m1, m2, _⟩ := mul_facts fx fy
  have fq := fin_of hxy
  have fz : (F64.mul x y).isFinite = true := by rw [m2]; exact fq
  obtain ⟨_, hmul, _⟩ := dlMulExact_proven x y fx fy
  obtain ⟨fzz, vzz, _, hex⟩ := hmul fz
  have hpr := hex hk
  -- bounds on the two halves of the product
  have bz : Rat.abs (F64.mul x y).toRat ≤ 2 * Rat.abs (x.toRat * y.toRat) := by
    rw [m1]; exact rnd_abs_le fq
  have bzz : Rat.abs (dl_mul x y).lo.toRat ≤ Rat.abs (x.toRat * y.toRat) := by
    have : (dl_mul x y).lo.toRat = x.toRat * y.toRat - (F64.mul x y).toRat := by
      have : (dl_mul x y).hi = F64.mul x y := rfl
      rw [this] at hpr; grind
    rw [this, m1]; exact err_le fq
  have hhi : (dl_mul x y).hi = F64.mul x y := rfl
  have fz' : (dl_mul x y).hi.isFinite = true := by rw [hhi]; exact fz
  -- `sm = dl_sum(total.hi, pr.hi)`
  obtain ⟨esm, fsm, fsml, vsm⟩ := dlSumExact_proven T.hi (dl_mul x y).hi fh fz'
    (by rw [hhi]; grind)
  -- `r1 = dl_sum(total.lo, pr.lo)`
  obtain ⟨er1, fr1, fr1l, vr1⟩ := dlSumExact_proven T.lo (dl_mul x y).lo fl fzz (by grind)
  -- bounds for `r2`
  have bsml : Rat.abs (dl_sum T.hi (dl_mul x y).hi).lo.toRat ≤ Rat.abs (F64.mul x y).toRat := by
    have hs : (dl_sum T.hi (dl_mul x y).hi).hi = F64.add T.hi (dl_mul x y).hi := esm
    obtain ⟨s1, s2⟩ := add_facts fh fz'
    have fS : (ofRat (T.hi.toRat + (dl_mul x y).hi.toRat)).isFinite = true := by
      rw [← s2, ← hs]; exact fsm
    obtain ⟨_, _, eB⟩ := add_err (toRat_rep fh) (toRat_rep fz') fS
    have : (dl_sum T.hi (dl_mul x y).hi).lo.toRat =
        T.hi.toRat + (dl_mul x y).hi.toRat - rnd (T.hi.toRat + (dl_mul x y).hi.toRat) := by
      rw [← s1, ← hs]; grind
    rw [this, ← hhi]; exact eB
  have br1 : Rat.abs (dl_sum T.lo (dl_mul x y).lo).hi.toRat ≤
      2 * (Rat.abs T.lo.toRat + Rat.abs (x.toRat * y.toRat)) := by
    have hs : (dl_sum T.lo (dl_mul x y).lo).hi = F64.add T.lo (dl_mul x y).lo := er1
    obtain ⟨s1, s2⟩ := add_facts fl fzz
    have fS : (ofRat (T.lo.toRat + (dl_mul x y).lo.toRat)).isFinite = true := by
      rw [← s2, ← hs]; exact fr1
    have := rnd_abs_le fS
    have := abs_add_le T.lo.toRat (dl_mul x y).lo.toRat
    rw [hs, s1]; grind
  obtain ⟨_, fr2, fr2l, vr2⟩ := dlSumExact_proven (dl_sum T.lo (dl_mul x y).lo).hi
    (dl_sum T.hi (dl_mul x y).hi).lo fr1 fsml (by grind)
  refine ⟨esm, fsm, fr2, (dl_sum T.lo (dl_mul x y).lo).lo, (dl_sum (dl_sum T.lo (dl_mul x y).lo).hi
    (dl_sum T.hi (dl_mul x y).hi).lo).lo, fr1l, fr2l, ?_, rfl⟩
  simp only [tl_fma]
  rw [hhi] at hpr vsm
  grind

/-! ## `tl_fma` and `tl_to_d` on every input -/

/-- The condition of `DlSumWhole` under which `dl_sum(a, b)` is exact: `a`, `b`, `fl(a + b)` and
`z = fl(fl(a + b) - a)` (mathmodule.c:110) are all finite. -/
def TwoSumOk (a b : F64) : Prop :=
  a.isFinite = true ∧ b.isFinite = true ∧ (F64.add a b).isFinite = true ∧
    (F64.sub (F64.add a b) a).isFinite = true

/-- `sm = dl_sum(total.hi, pr.hi)`, mathmodule.c:176. -/
def tlSm (x y : F64) (T : TripleLength) : DoubleLength := dl_sum T.hi (dl_mul x y).hi
/-- `r1 = dl_sum(total.lo, pr.lo)`, mathmodule.c:177. -/
def tlR1 (x y : F64) (T : TripleLength) : DoubleLength := dl_sum T.lo (dl_mul x y).lo
/-- `r2 = dl_sum(r1.hi, sm.lo)`, mathmodule.c:178. -/
def tlR2 (x y : F64) (T : TripleLength) : DoubleLength := dl_sum (tlR1 x y T).hi (tlSm x y T).lo

theorem x86Add_fin {a b : F64} (fa : a.isFinite = true) (fb : b.isFinite = true) :
    x86Add a b = F64.add a b :=
  (ne_add (NE.refl a) (NE.refl b)).eq (add_finite_notNaN fa fb)

theorem x86Add_nan_l {a b : F64} (h : a.isNaN = true) : (x86Add a b).isNaN = true := by
  rw [(ne_add (NE.refl a) (NE.refl b)).nan]; exact add_nan_l h

theorem x86Add_nan_r {a b : F64} (h : b.isNaN = true) : (x86Add a b).isNaN = true := by
  rw [(ne_add (NE.refl a) (NE.refl b)).nan]; exact add_nan_r h

theorem not_twoSumOk_of_nan_r {a b : F64} (h : b.isNaN = true) : ¬ TwoSumOk a b := by
  intro ⟨_, fb, _⟩; rw [isNaN_false_of_finite fb] at h; cases h

/-- `tl_fma(x, y, total)` (mathmodule.c:171-180) on every input. With `pr = dl_mul(x, y)` and
`sm`, `r1`, `r2` the three `dl_sum`s of :176-178:

* the new `hi` is `total.hi + fl(x*y)` in C arithmetic, whatever the inputs;
* when all three `dl_sum`s are in their exact case (`TwoSumOk`), the new `hi` and `lo` and the two
  errors `e1 = r1.lo`, `e2 = r2.lo` that go to `tiny` are finite, `hi = fl(total.hi + pr.hi)`,
  `lo = fl(fl(total.lo + pr.lo) + sm.lo)`, each `dl_sum` is exact, so
  `new.hi + new.lo + e1 + e2 == total.hi + total.lo + pr.hi + pr.lo` exactly, and
  `new.tiny == (total.tiny + e1) + e2` in C arithmetic;
* when any of the three is not (a non-finite input, an overflowing sum, or the overflowing
  `z = x - a` of `dl_sum(-3 * 2**970, DBL_MAX)`), `new.tiny` is a NaN, and if it is the first
  (`sm`), `new.lo` is a NaN too, though `new.hi` may be finite: the case `math_sumprod`'s
  `isfinite(new_flt_total.hi)` check (:2284) lets through;
* the exact case holds in particular for finite `x`, `y`, `total.hi`, `total.lo` when the product's
  error is a double (lowest-set-bit exponents of `x` and `y` sum to at least `-1074`, so
  `pr.hi + pr.lo == x*y`, `DlMulExact`) and `|hi| + 2|lo| + 4|x*y|` is below the overflow limit.

`pr.hi` is `fl(x*y)` and `pr.lo` the rounded `x*y - pr.hi` (`DlMulExact`). -/
def TlFmaWhole : Prop :=
  ∀ (x y : F64) (T : TripleLength),
    (tl_fma x y T).hi = x86Add T.hi (F64.mul x y) ∧
    (TwoSumOk T.hi (dl_mul x y).hi → TwoSumOk T.lo (dl_mul x y).lo →
      TwoSumOk (tlR1 x y T).hi (tlSm x y T).lo →
      (tl_fma x y T).hi.isFinite = true ∧ (tl_fma x y T).lo.isFinite = true ∧
      (tlSm x y T).lo.isFinite = true ∧ (tlR1 x y T).lo.isFinite = true ∧
      (tlR2 x y T).lo.isFinite = true ∧
      (tl_fma x y T).hi = F64.add T.hi (F64.mul x y) ∧
      (tlR1 x y T).hi = F64.add T.lo (dl_mul x y).lo ∧
      (tl_fma x y T).lo = F64.add (tlR1 x y T).hi (tlSm x y T).lo ∧
      (tl_fma x y T).hi.toRat + (tlSm x y T).lo.toRat = T.hi.toRat + (F64.mul x y).toRat ∧
      (tlR1 x y T).hi.toRat + (tlR1 x y T).lo.toRat = T.lo.toRat + (dl_mul x y).lo.toRat ∧
      (tl_fma x y T).lo.toRat + (tlR2 x y T).lo.toRat =
        (tlR1 x y T).hi.toRat + (tlSm x y T).lo.toRat ∧
      (tl_fma x y T).hi.toRat + (tl_fma x y T).lo.toRat + (tlR1 x y T).lo.toRat +
          (tlR2 x y T).lo.toRat =
        T.hi.toRat + T.lo.toRat + (F64.mul x y).toRat + (dl_mul x y).lo.toRat ∧
      (tl_fma x y T).tiny = x86Add (x86Add T.tiny (tlR1 x y T).lo) (tlR2 x y T).lo) ∧
    (¬ (TwoSumOk T.hi (dl_mul x y).hi ∧ TwoSumOk T.lo (dl_mul x y).lo ∧
        TwoSumOk (tlR1 x y T).hi (tlSm x y T).lo) → (tl_fma x y T).tiny.isNaN = true) ∧
    (¬ TwoSumOk T.hi (dl_mul x y).hi → (tl_fma x y T).lo.isNaN = true) ∧
    (x.isFinite = true → y.isFinite = true → T.hi.isFinite = true → T.lo.isFinite = true →
      -1074 ≤ x.lsbExp + y.lsbExp →
      Rat.abs T.hi.toRat + 2 * Rat.abs T.lo.toRat + 4 * Rat.abs (x.toRat * y.toRat) < overflowLimit →
      TwoSumOk T.hi (dl_mul x y).hi ∧ TwoSumOk T.lo (dl_mul x y).lo ∧
        TwoSumOk (tlR1 x y T).hi (tlSm x y T).lo ∧
        (F64.mul x y).toRat + (dl_mul x y).lo.toRat = x.toRat * y.toRat)

theorem tl_fma_eq (x y : F64) (T : TripleLength) :
    tl_fma x y T = ⟨(tlSm x y T).hi, (tlR2 x y T).hi,
      x86Add (x86Add T.tiny (tlR1 x y T).lo) (tlR2 x y T).lo⟩ := rfl

/-- The sufficient condition of `TlFmaWhole` (the bounds of `TlFmaExact`). -/
theorem tlFma_ok_of_bound (x y : F64) (T : TripleLength) (fx : x.isFinite = true)
    (fy : y.isFinite = true) (fh : T.hi.isFinite = true) (fl : T.lo.isFinite = true)
    (hk : -1074 ≤ x.lsbExp + y.lsbExp)
    (hb : Rat.abs T.hi.toRat + 2 * Rat.abs T.lo.toRat + 4 * Rat.abs (x.toRat * y.toRat) < overflowLimit) :
    TwoSumOk T.hi (dl_mul x y).hi ∧ TwoSumOk T.lo (dl_mul x y).lo ∧
      TwoSumOk (tlR1 x y T).hi (tlSm x y T).lo ∧
      (F64.mul x y).toRat + (dl_mul x y).lo.toRat = x.toRat * y.toRat := by
  have W := dlSumWhole_proven
  have a1 := abs_nonneg T.hi.toRat
  have a2 := abs_nonneg T.lo.toRat
  have a3 := abs_nonneg (x.toRat * y.toRat)
  have hxy : Rat.abs (x.toRat * y.toRat) < overflowLimit := by grind
  obtain ⟨m1, m2, _⟩ := mul_facts fx fy
  have fq := fin_of hxy
  have fz : (F64.mul x y).isFinite = true := by rw [m2]; exact fq
  obtain ⟨_, hmul, _⟩ := dlMulExact_proven x y fx fy
  obtain ⟨fzz, vzz, _, hex⟩ := hmul fz
  have hpr := hex hk
  have bz : Rat.abs (F64.mul x y).toRat ≤ 2 * Rat.abs (x.toRat * y.toRat) := by
    rw [m1]; exact rnd_abs_le fq
  have bzz : Rat.abs (dl_mul x y).lo.toRat ≤ Rat.abs (x.toRat * y.toRat) := by
    have : (dl_mul x y).lo.toRat = x.toRat * y.toRat - (F64.mul x y).toRat := by
      have : (dl_mul x y).hi = F64.mul x y := rfl
      rw [this] at hpr; grind
    rw [this, m1]; exact err_le fq
  have hhi : (dl_mul x y).hi = F64.mul x y := rfl
  have fz' : (dl_mul x y).hi.isFinite = true := by rw [hhi]; exact fz
  have b1 : Rat.abs T.hi.toRat + Rat.abs (dl_mul x y).hi.toRat < overflowLimit := by
    rw [hhi]; grind
  have b2 : Rat.abs T.lo.toRat + Rat.abs (dl_mul x y).lo.toRat < overflowLimit := by grind
  obtain ⟨esm, fsm, fsml, vsm⟩ := dlSumExact_proven T.hi (dl_mul x y).hi fh fz' b1
  obtain ⟨er1, fr1, fr1l, vr1⟩ := dlSumExact_proven T.lo (dl_mul x y).lo fl fzz b2
  have bsml : Rat.abs (dl_sum T.hi (dl_mul x y).hi).lo.toRat ≤ Rat.abs (F64.mul x y).toRat := by
    have hs : (dl_sum T.hi (dl_mul x y).hi).hi = F64.add T.hi (dl_mul x y).hi := esm
    obtain ⟨s1, s2⟩ := add_facts fh fz'
    have fS : (ofRat (T.hi.toRat + (dl_mul x y).hi.toRat)).isFinite = true := by
      rw [← s2, ← hs]; exact fsm
    obtain ⟨_, _, eB⟩ := add_err (toRat_rep fh) (toRat_rep fz') fS
    have : (dl_sum T.hi (dl_mul x y).hi).lo.toRat =
        T.hi.toRat + (dl_mul x y).hi.toRat - rnd (T.hi.toRat + (dl_mul x y).hi.toRat) := by
      rw [← s1, ← hs]; grind
    rw [this, ← hhi]; exact eB
  have br1 : Rat.abs (dl_sum T.lo (dl_mul x y).lo).hi.toRat ≤
      2 * (Rat.abs T.lo.toRat + Rat.abs (x.toRat * y.toRat)) := by
    have hs : (dl_sum T.lo (dl_mul x y).lo).hi = F64.add T.lo (dl_mul x y).lo := er1
    obtain ⟨s1, s2⟩ := add_facts fl fzz
    have fS : (ofRat (T.lo.toRat + (dl_mul x y).lo.toRat)).isFinite = true := by
      rw [← s2, ← hs]; exact fr1
    have := rnd_abs_le fS
    have := abs_add_le T.lo.toRat (dl_mul x y).lo.toRat
    rw [hs, s1]; grind
  have b3 : Rat.abs (dl_sum T.lo (dl_mul x y).lo).hi.toRat +
      Rat.abs (dl_sum T.hi (dl_mul x y).hi).lo.toRat < overflowLimit := by grind
  exact ⟨⟨fh, fz', (W _ _).2.2.2.2 fh fz' b1⟩, ⟨fl, fzz, (W _ _).2.2.2.2 fl fzz b2⟩,
    ⟨fr1, fsml, (W _ _).2.2.2.2 fr1 fsml b3⟩, by rw [← hhi]; exact hpr⟩

theorem tlFmaWhole_proven : TlFmaWhole := by
  intro x y T
  have W := dlSumWhole_proven
  have hhi : (dl_mul x y).hi = F64.mul x y := rfl
  refine ⟨rfl, fun o1 o2 o3 => ?_, fun hn => ?_, fun hn => ?_, fun fx fy fh fl hk hb =>
    tlFma_ok_of_bound x y T fx fy fh fl hk hb⟩
  · obtain ⟨f1a, f1b, f1c, f1d⟩ := o1
    obtain ⟨f2a, f2b, f2c, f2d⟩ := o2
    obtain ⟨f3a, f3b, f3c, f3d⟩ := o3
    obtain ⟨l1, v1⟩ : (tlSm x y T).lo.isFinite = true ∧
        (tlSm x y T).hi.toRat + (tlSm x y T).lo.toRat = T.hi.toRat + (F64.mul x y).toRat :=
      (W T.hi (dl_mul x y).hi).2.1 f1a f1b f1c f1d
    obtain ⟨l2, v2⟩ : (tlR1 x y T).lo.isFinite = true ∧
        (tlR1 x y T).hi.toRat + (tlR1 x y T).lo.toRat = T.lo.toRat + (dl_mul x y).lo.toRat :=
      (W T.lo (dl_mul x y).lo).2.1 f2a f2b f2c f2d
    obtain ⟨l3, v3⟩ : (tlR2 x y T).lo.isFinite = true ∧
        (tlR2 x y T).hi.toRat + (tlR2 x y T).lo.toRat =
          (tlR1 x y T).hi.toRat + (tlSm x y T).lo.toRat :=
      (W (tlR1 x y T).hi (tlSm x y T).lo).2.1 f3a f3b f3c f3d
    have h1 : (tlSm x y T).hi = F64.add T.hi (F64.mul x y) :=
      (W T.hi (dl_mul x y).hi).1.trans (x86Add_fin f1a f1b)
    have h2 : (tlR1 x y T).hi = F64.add T.lo (dl_mul x y).lo :=
      (W T.lo (dl_mul x y).lo).1.trans (x86Add_fin f2a f2b)
    have h3 : (tlR2 x y T).hi = F64.add (tlR1 x y T).hi (tlSm x y T).lo :=
      (W (tlR1 x y T).hi (tlSm x y T).lo).1.trans (x86Add_fin f3a f3b)
    rw [tl_fma_eq]
    refine ⟨by rw [h1]; exact f1c, by rw [h3]; exact f3c, l1, l2, l3, h1, h2, h3, v1, v2, v3,
      by grind, rfl⟩
  · rw [tl_fma_eq]
    by_cases o1 : TwoSumOk T.hi (dl_mul x y).hi
    · by_cases o2 : TwoSumOk T.lo (dl_mul x y).lo
      · have o3 : ¬ TwoSumOk (tlR1 x y T).hi (tlSm x y T).lo := fun o3 => hn ⟨o1, o2, o3⟩
        exact x86Add_nan_r ((W _ _).2.2.1 o3)
      · exact x86Add_nan_l (x86Add_nan_r ((W _ _).2.2.1 o2))
    · have n1 : (tlSm x y T).lo.isNaN = true := (W _ _).2.2.1 o1
      exact x86Add_nan_r ((W _ _).2.2.1 (not_twoSumOk_of_nan_r n1))
  · rw [tl_fma_eq]
    have n1 : (tlSm x y T).lo.isNaN = true := (W _ _).2.2.1 hn
    rw [show (tlR2 x y T).hi = x86Add (tlR1 x y T).hi (tlSm x y T).lo from
      (W (tlR1 x y T).hi (tlSm x y T).lo).1]
    exact x86Add_nan_r n1

/-- `DN r`: `r` is not a NaN, or is the x86-64 default NaN `0xfff8000000000000`. -/
def DN (r : F64) : Prop := r.isNaN = false ∨ r = defaultNaN

theorem quietNaN_default : quietNaN defaultNaN = defaultNaN := by decide +kernel

theorem dn_x86Add {a b : F64} (ha : DN a) (hb : DN b) : DN (x86Add a b) := by
  unfold x86Add
  split
  · rename_i h; rcases ha with h' | h'
    · rw [h'] at h; cases h
    · rw [h', quietNaN_default]; exact Or.inr rfl
  · split
    · rename_i _ h; rcases hb with h' | h'
      · rw [h'] at h; cases h
      · rw [h', quietNaN_default]; exact Or.inr rfl
    · simp only
      split
      · exact Or.inr rfl
      · rename_i h; exact Or.inl (by simpa using h)

theorem dn_x86Sub {a b : F64} (ha : DN a) (hb : DN b) : DN (x86Sub a b) := by
  unfold x86Sub
  split
  · rename_i h; rcases ha with h' | h'
    · rw [h'] at h; cases h
    · rw [h', quietNaN_default]; exact Or.inr rfl
  · split
    · rename_i _ h; rcases hb with h' | h'
      · rw [h'] at h; cases h
      · rw [h', quietNaN_default]; exact Or.inr rfl
    · simp only
      split
      · exact Or.inr rfl
      · rename_i h; exact Or.inl (by simpa using h)

theorem dn_dl_sum {a b : F64} (ha : DN a) (hb : DN b) : DN (dl_sum a b).lo ∧ DN (dl_sum a b).hi := by
  have hx := dn_x86Add ha hb
  have hz := dn_x86Sub hx ha
  exact ⟨dn_x86Add (dn_x86Sub ha (dn_x86Sub hx hz)) (dn_x86Sub hb hz), hx⟩

theorem dn_nan {r : F64} (h : DN r) (hn : r.isNaN = true) : r = defaultNaN := by
  rcases h with h | h
  · rw [h] at hn; cases hn
  · exact h

/-- `tl_to_d(total)` (mathmodule.c:182-187) on every input. With `last = dl_sum(total.lo,
total.hi)`:

* when that `dl_sum` is in its exact case (`TwoSumOk total.lo total.hi`), `last.hi` is the finite
  `fl(lo + hi)`, `last.lo` is finite with `last.hi + last.lo == hi + lo` exactly, and the result is
  `(tiny + last.lo) + last.hi` in C arithmetic: `tiny` is added to the small half first;
* otherwise (a NaN or infinite `lo` or `hi`, `lo + hi` overflowing, or `z` overflowing) the result is
  a NaN; it is the x86-64 default NaN (sign bit set) whenever `tiny`, `lo` and `hi` are each a
  non-NaN or that default NaN, as `math_sumprod` hands it over in the
  `sumprod([-3 * 2.0**970, DBL_MAX], [1.0, 1.0])` case (a NaN `lo`, a finite `hi`);
* the exact case holds in particular for finite `lo` and `hi` with `|lo| + |hi|` below the overflow
  limit. -/
def TlToDWhole : Prop :=
  ∀ T : TripleLength,
    (TwoSumOk T.lo T.hi →
      (dl_sum T.lo T.hi).hi = F64.add T.lo T.hi ∧ (dl_sum T.lo T.hi).hi.isFinite = true ∧
      (dl_sum T.lo T.hi).lo.isFinite = true ∧
      (dl_sum T.lo T.hi).hi.toRat + (dl_sum T.lo T.hi).lo.toRat = T.hi.toRat + T.lo.toRat ∧
      tl_to_d T = x86Add (x86Add T.tiny (dl_sum T.lo T.hi).lo) (dl_sum T.lo T.hi).hi) ∧
    (¬ TwoSumOk T.lo T.hi → (tl_to_d T).isNaN = true) ∧
    (¬ TwoSumOk T.lo T.hi → DN T.tiny → DN T.lo → DN T.hi → tl_to_d T = defaultNaN) ∧
    (T.lo.isFinite = true → T.hi.isFinite = true →
      Rat.abs T.lo.toRat + Rat.abs T.hi.toRat < overflowLimit → TwoSumOk T.lo T.hi)

theorem tlToDWhole_proven : TlToDWhole := by
  intro T
  have W := dlSumWhole_proven T.lo T.hi
  refine ⟨fun o => ?_, fun o => ?_, fun o dt dl dh => ?_, fun fl fh hb => ⟨fl, fh, W.2.2.2.2 fl fh hb⟩⟩
  · obtain ⟨fa, fb, fc, fd⟩ := o
    obtain ⟨l, v⟩ := W.2.1 fa fb fc fd
    have h1 : (dl_sum T.lo T.hi).hi = F64.add T.lo T.hi := by rw [W.1, x86Add_fin fa fb]
    exact ⟨h1, by rw [h1]; exact fc, l, by grind, rfl⟩
  · exact x86Add_nan_l (x86Add_nan_r (W.2.2.1 o))
  · obtain ⟨dlo, dhi⟩ := dn_dl_sum dl dh
    exact dn_nan (dn_x86Add (dn_x86Add dt dlo) dhi) (x86Add_nan_l (x86Add_nan_r (W.2.2.1 o)))

/-! ## The float path of `math_sumprod_impl` -/

/-- The triple-length total after the pairs of `xs` and `ys`, from `T`. -/
def tlFold : TripleLength → List F64 → List F64 → TripleLength
  | T, x :: xs, y :: ys => tlFold (tl_fma x y T) xs ys
  | T, _, _ => T

/-- Every new `hi` along the way is finite (the check at mathmodule.c:2284). -/
def tlHiOk : TripleLength → List F64 → List F64 → Prop
  | T, x :: xs, y :: ys => (tl_fma x y T).hi.isFinite = true ∧ tlHiOk (tl_fma x y T) xs ys
  | _, _, _ => True

/-- The hypotheses of `TlFmaExact` at every step. -/
def tlCond : TripleLength → List F64 → List F64 → Prop
  | T, x :: xs, y :: ys =>
    (x.isFinite = true ∧ y.isFinite = true ∧ -1074 ≤ x.lsbExp + y.lsbExp ∧
      Rat.abs T.hi.toRat + 2 * Rat.abs T.lo.toRat + 4 * Rat.abs (x.toRat * y.toRat) < overflowLimit) ∧
    tlCond (tl_fma x y T) xs ys
  | _, _, _ => True

/-- The sum of the products, exactly. -/
def dotQ : List F64 → List F64 → Rat
  | x :: xs, y :: ys => x.toRat * y.toRat + dotQ xs ys
  | _, _ => 0

/-- The float path on two lists of exact floats of the same nonzero length (a lemma for
`SumprodFloatPath`).

* While every new `hi` is finite, the result is `0 + tl_to_d(total)` (`PyNumber_Add` of the
  int start and the float total, mathmodule.c:2293-2310) with `total` the `tl_fma` fold.
* When the hypotheses of `TlFmaExact` hold at every step, the fold's `hi` and `lo` are finite and
  `hi + lo + sum(es) == sum(p_i * q_i)` exactly for finite doubles `es` whose left-to-right float
  sum starting at `0.0` is `tiny`. -/
def SumprodFloatExact : Prop :=
  ∀ xs ys : List F64, xs.length = ys.length → xs ≠ [] →
    (tlHiOk tl_zero xs ys →
      math_sumprod (.ok ⟨xs.map .float, none⟩) (.ok ⟨ys.map .float, none⟩) =
        pyAddX (.int 0) (.float (tl_to_d (tlFold tl_zero xs ys)))) ∧
    (tlCond tl_zero xs ys →
      (tlFold tl_zero xs ys).hi.isFinite = true ∧ (tlFold tl_zero xs ys).lo.isFinite = true ∧
      ∃ es : List F64, (∀ e ∈ es, e.isFinite = true) ∧
        (tlFold tl_zero xs ys).hi.toRat + (tlFold tl_zero xs ys).lo.toRat +
          (es.map (·.toRat)).sum = dotQ xs ys ∧
        (tlFold tl_zero xs ys).tiny = es.foldl x86Add c0)

theorem spFinish_flt (st : SpState) (hu : st.intUse = false) (hf : st.fltOn = true) :
    spFinish st = if st.fltUse then pyAddX st.total (.float (tl_to_d st.fltTotal)) else .ok st.total := by
  unfold spFinish
  cases hi : st.intOn <;> cases hu2 : st.fltUse <;>
    simp only [hi, hu, hf, hu2, finInt, finFlt, Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
      bind, Except.bind] <;>
    (try cases pyAddX st.total (.float (tl_to_d st.fltTotal))) <;> rfl

theorem spLoop_flt : ∀ (xs ys : List F64) (st : SpState), xs.length = ys.length →
    st.intUse = false → st.fltOn = true → tlHiOk st.fltTotal xs ys →
    spLoop none none st (xs.map .float) (ys.map .float) =
      if st.fltUse || !xs.isEmpty then pyAddX st.total (.float (tl_to_d (tlFold st.fltTotal xs ys)))
      else .ok st.total
  | [], [], st, _, hu, hf, _ => by
    simp only [List.map_nil, spLoop, List.isEmpty_nil, Bool.not_true, Bool.or_false]
    rw [spFinish_flt st hu hf]; rfl
  | x :: xs, y :: ys, st, hl, hu, hf, ⟨hok, hrest⟩ => by
    have hst : spStep st (.float x) (.float y) =
        .ok { st with intOn := false, fltTotal := tl_fma x y st.fltTotal, fltUse := true } := by
      unfold spStep
      cases hi : st.intOn
      · simp only [Bool.false_eq_true, ↓reduceIte, spFlt, hf, fltOperands, hok]
        cases st; simp_all
      · simp only [↓reduceIte, intStep, finInt, hu, Bool.false_eq_true, pure, Except.pure, bind,
          Except.bind, spFlt, hf, fltOperands, hok]
    simp only [List.map_cons, spLoop, hst, bind, Except.bind]
    rw [spLoop_flt xs ys { st with intOn := false, fltTotal := tl_fma x y st.fltTotal, fltUse := true }
      (by simpa using hl) hu hf hrest]
    simp [tlFold]
  | [], _ :: _, _, hl, _, _, _ => by simp at hl
  | _ :: _, [], _, hl, _, _, _ => by simp at hl

theorem tlCond_fold : ∀ (xs ys : List F64) (T : TripleLength) (es0 : List F64),
    T.hi.isFinite = true → T.lo.isFinite = true → (∀ e ∈ es0, e.isFinite = true) →
    T.tiny = es0.foldl x86Add c0 → tlCond T xs ys →
    (tlFold T xs ys).hi.isFinite = true ∧ (tlFold T xs ys).lo.isFinite = true ∧
      ∃ es : List F64, (∀ e ∈ es, e.isFinite = true) ∧
        (tlFold T xs ys).hi.toRat + (tlFold T xs ys).lo.toRat + (es.map (·.toRat)).sum =
          T.hi.toRat + T.lo.toRat + (es0.map (·.toRat)).sum + dotQ xs ys ∧
        (tlFold T xs ys).tiny = es.foldl x86Add c0
  | x :: xs, y :: ys, T, es0, fh, fl, fe, ht, ⟨⟨fx, fy, hk, hb⟩, hrest⟩ => by
    obtain ⟨_, fh', fl', e1, e2, f1, f2, v, vt⟩ := tlFmaExact_proven x y T fx fy fh fl hk hb
    have fe' : ∀ e ∈ es0 ++ [e1, e2], e.isFinite = true := by
      intro e he; simp only [List.mem_append, List.mem_cons, List.not_mem_nil] at he
      rcases he with h | h | h | h
      · exact fe e h
      · rw [h]; exact f1
      · rw [h]; exact f2
      · exact absurd h (by simp)
    have ht' : (tl_fma x y T).tiny = (es0 ++ [e1, e2]).foldl x86Add c0 := by
      rw [vt, List.foldl_append, ← ht]; rfl
    obtain ⟨a, b, es, c, d, e⟩ := tlCond_fold xs ys (tl_fma x y T) (es0 ++ [e1, e2]) fh' fl' fe' ht' hrest
    refine ⟨a, b, es, c, ?_, e⟩
    simp only [tlFold, dotQ]
    rw [d]
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil]
    grind
  | [], _, T, es0, fh, fl, fe, ht, _ => by
    refine ⟨fh, fl, es0, fe, ?_, ht⟩
    simp only [tlFold, dotQ]; grind
  | _ :: _, [], T, es0, fh, fl, fe, ht, _ => by
    refine ⟨fh, fl, es0, fe, ?_, ht⟩
    simp only [tlFold, dotQ]; grind

theorem sumprodFloatExact_proven : SumprodFloatExact := by
  intro xs ys hl hne
  refine ⟨fun hok => ?_, fun hc => ?_⟩
  · have := spLoop_flt xs ys SpState.init hl rfl rfl hok
    have hne' : xs.isEmpty = false := by cases xs <;> simp_all
    simp only [hne', Bool.not_false, Bool.or_true, ↓reduceIte] at this
    simp only [math_sumprod, bind, Except.bind]
    exact this
  · have := tlCond_fold xs ys tl_zero [] (by decide +kernel) (by decide +kernel) (by simp)
      (by rfl) hc
    obtain ⟨a, b, es, c, d, e⟩ := this
    refine ⟨a, b, es, c, ?_, e⟩
    rw [d]
    have : tl_zero.hi.toRat = 0 ∧ tl_zero.lo.toRat = 0 := by decide +kernel
    rw [this.1, this.2]; simp only [List.map_nil, List.sum_nil]; grind

/-! ## Mixed pairs and the hand-over to the generic loop -/

/-- A pair the float path takes, mathmodule.c:2256-2282: two exact floats (:2259-2261); an exact
float and an exact `int` or a `bool` (`PyLong_CheckExact(q_i) || PyBool_Check(q_i)`, :2262) whose
`PyLong_AsDouble` succeeds (:2267-2272); or an exact `int` or `bool` and an exact float
(:2273-2279). `x`, `y` are `flt_p`, `flt_q`. -/
def FltPair (p q : Arg) (x y : F64) : Prop :=
  (p = .float x ∧ q = .float y) ∨
  (p = .float x ∧ ∃ n, q.intVal = some n ∧ PyLong_AsDouble n = .ok y) ∨
  (q = .float y ∧ ∃ n, p.intVal = some n ∧ PyLong_AsDouble n = .ok x)

/-- Pairs the float path takes, with their doubles. -/
def FltPairs : List Arg → List Arg → List F64 → List F64 → Prop
  | [], [], [], [] => True
  | p :: ps, q :: qs, x :: xs, y :: ys => FltPair p q x y ∧ FltPairs ps qs xs ys
  | _, _, _, _ => False

theorem fltOperands_iff (p q : Arg) (x y : F64) :
    fltOperands p q = some (x, y) ↔ FltPair p q x y := by
  cases p <;> cases q <;> simp only [fltOperands, FltPair, Arg.intVal, reduceCtorEq, false_and,
    and_false, or_false, false_or, Arg.float.injEq, Option.some.injEq, Prod.mk.injEq,
    exists_eq_left', exists_false]
  all_goals first
    | (constructor <;> intro h <;> first | exact h | exact ⟨h.1, h.2⟩)
    | (rename_i a k
       cases hk : PyLong_AsDouble k <;> simp [hk, eq_comm] <;> exact And.comm)
    | (rename_i k a
       cases hk : PyLong_AsDouble k <;> simp [hk, eq_comm] <;> exact And.comm)
    | (rename_i a b
       cases hk : PyLong_AsDouble (if b = true then 1 else 0) <;> simp [hk, eq_comm] <;> exact And.comm)
    | (rename_i b a
       cases hk : PyLong_AsDouble (if b = true then 1 else 0) <;> simp [hk, eq_comm] <;> exact And.comm)
    | simp

theorem fltPair_intStep {p q : Arg} {x y : F64} (h : FltPair p q x y) (t : Int) :
    intStep t p q = none := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, _⟩ | ⟨hq, _⟩
  · rfl
  · cases q <;> rfl
  · subst hq; cases p <;> rfl

/-- The state after the float path took pairs with doubles `xs`, `ys`. -/
def afterFlt (st : SpState) : List F64 → List F64 → SpState
  | [], _ => st
  | x :: xs, ys => { st with intOn := false, fltTotal := tlFold st.fltTotal (x :: xs) ys, fltUse := true }

theorem spStep_fltPair {st : SpState} {p q : Arg} {x y : F64} (h : FltPair p q x y)
    (hu : st.intUse = false) (hf : st.fltOn = true)
    (hok : (tl_fma x y st.fltTotal).hi.isFinite = true) :
    spStep st p q = .ok { st with intOn := false, fltTotal := tl_fma x y st.fltTotal, fltUse := true } := by
  have ho := (fltOperands_iff p q x y).2 h
  obtain ⟨total, intOn, intTotal, intUse, fltOn, fltTotal, fltUse⟩ := st
  simp only at hu hf hok
  subst hu hf
  cases intOn
  · simp [spStep, spFlt, ho, hok]
  · simp [spStep, fltPair_intStep h, finInt, spFlt, ho, hok, bind, Except.bind, pure, Except.pure]

theorem spLoop_prefix (pe qe : Option PyExc) (rp rq : List Arg) :
    ∀ (ps qs : List Arg) (xs ys : List F64) (st : SpState), FltPairs ps qs xs ys →
    st.intUse = false → st.fltOn = true → tlHiOk st.fltTotal xs ys →
    spLoop pe qe st (ps ++ rp) (qs ++ rq) = spLoop pe qe (afterFlt st xs ys) rp rq
  | [], [], [], [], st, _, _, _, _ => rfl
  | p :: ps, q :: qs, x :: xs, y :: ys, st, ⟨hp, hps⟩, hu, hf, ⟨hok, hrest⟩ => by
    rw [List.cons_append, List.cons_append, spLoop_cons, spStep_fltPair hp hu hf hok]
    simp only
    rw [spLoop_prefix pe qe rp rq ps qs xs ys
      { st with intOn := false, fltTotal := tl_fma x y st.fltTotal, fltUse := true } hps hu hf hrest]
    cases xs <;> rfl
  | [], [], [], _ :: _, _, h, _, _, _ => by simp [FltPairs] at h
  | [], [], _ :: _, _, _, h, _, _, _ => by simp [FltPairs] at h
  | [], _ :: _, _, _, _, h, _, _, _ => by simp [FltPairs] at h
  | _ :: _, [], _, _, _, h, _, _, _ => by simp [FltPairs] at h
  | _ :: _, _ :: _, [], _, _, h, _, _, _ => by simp [FltPairs] at h
  | _ :: _, _ :: _, _ :: _, [], _, h, _, _, _ => by simp [FltPairs] at h

/-- With both fast paths finalized, `math_sumprod_impl`'s loop is the generic loop
(mathmodule.c:2313-2326). -/
theorem spLoop_off (pe qe : Option PyExc) :
    ∀ (ps qs : List Arg) (st : SpState), st.intOn = false → st.fltOn = false →
    spLoop pe qe st ps qs = genLoop pe qe st.total ps qs
  | [], qs, st, hi, hf => by
    have : spFinish st = .ok st.total := by
      simp [spFinish, hi, hf, pure, Except.pure, bind, Except.bind]
    cases pe <;> cases qs <;> cases qe <;> simp [spLoop, genLoop, this]
  | p :: ps, [], st, _, _ => by cases qe <;> rfl
  | p :: ps, q :: qs, st, hi, hf => by
    rw [spLoop_cons, genLoop_cons]
    have hs : spStep st p q = spGeneric st p q := by simp [spStep, spFlt, hi, hf]
    rw [hs]
    unfold spGeneric genStep
    cases hm : pyMulX p.toRet q.toRet with
    | error e => rfl
    | ok term =>
      cases ha : pyAddX st.total term with
      | error e => simp [bind, Except.bind, ha]
      | ok t =>
        simp only [bind, Except.bind, ha, pure, Except.pure]
        exact spLoop_off pe qe ps qs { st with total := t } hi hf

/-- `finalize_flt_path` (mathmodule.c:2293-2310) and the generic step (:2318-2326) for a pair the
float path does not keep, on a state past the int path. -/
theorem spStep_handover {st : SpState} {p q : Arg} (hu : st.intUse = false) (hf : st.fltOn = true)
    (hint : st.intOn = true → intStep st.intTotal p q = none)
    (hd : spFlt { st with intOn := false } p q =
      (do spGeneric (← finFlt { st with intOn := false }) p q))
    (pe qe : Option PyExc) (rp rq : List Arg) :
    spLoop pe qe st (p :: rp) (q :: rq) =
      (do let t ← (if st.fltUse then pyAddX st.total (.float (tl_to_d st.fltTotal)) else .ok st.total)
          genLoop pe qe t (p :: rp) (q :: rq)) := by
  have hs : spStep st p q = (do spGeneric (← finFlt { st with intOn := false }) p q) := by
    rw [← hd]
    obtain ⟨total, intOn, intTotal, intUse, fltOn, fltTotal, fltUse⟩ := st
    simp only at hu hf hint ⊢
    subst hu hf
    cases intOn
    · simp [spStep]
    · simp [spStep, hint rfl, finInt, bind, Except.bind, pure, Except.pure]
  rw [spLoop_cons, hs]
  have key : ∀ (st2 : SpState), st2.intOn = false → st2.fltOn = false →
      (match spGeneric st2 p q with
       | .error e => .error e
       | .ok st' => spLoop pe qe st' rp rq) = genLoop pe qe st2.total (p :: rp) (q :: rq) := by
    intro st2 h1 h2
    rw [genLoop_cons]
    unfold spGeneric genStep
    cases hm : pyMulX p.toRet q.toRet with
    | error e => rfl
    | ok term =>
      cases ha : pyAddX st2.total term with
      | error e => simp [bind, Except.bind, ha]
      | ok t =>
        simp only [bind, Except.bind, ha, pure, Except.pure]
        exact spLoop_off pe qe rp rq _ h1 h2
  obtain ⟨total, intOn, intTotal, intUse, fltOn, fltTotal, fltUse⟩ := st
  simp only at hu hf ⊢
  subst hu hf
  cases fltUse
  · simp only [finFlt, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, bind, Except.bind]
    exact key _ rfl rfl
  · simp only [finFlt, ↓reduceIte, pure, Except.pure, bind, Except.bind]
    cases hT : pyAddX total (.float (tl_to_d fltTotal)) with
    | error e => rfl
    | ok T => exact key _ rfl rfl

theorem afterFlt_facts (xs ys : List F64) :
    (afterFlt SpState.init xs ys).intUse = false ∧ (afterFlt SpState.init xs ys).fltOn = true ∧
    (afterFlt SpState.init xs ys).total = .int 0 ∧
    (afterFlt SpState.init xs ys).fltTotal = tlFold tl_zero xs ys ∧
    (afterFlt SpState.init xs ys).fltUse = !xs.isEmpty ∧
    (xs ≠ [] → (afterFlt SpState.init xs ys).intOn = false) ∧
    (xs = [] → afterFlt SpState.init xs ys = SpState.init) := by
  cases xs <;> simp [afterFlt, SpState.init, tlFold]

/-- `math.sumprod(p, q)` on the float path (mathmodule.c:2253-2311) and where it hands over to the
generic loop, for iterators that may raise at their end (`pe`, `qe`):

1. pairs the float path takes (`FltPair`: float/float, float/int, int/float, float/bool,
   bool/float, the int converted by `PyLong_AsDouble`), at least one, every new `hi` finite: the
   iterators' error, else `0 + tl_to_d(total)` (`PyNumber_Add` of the int start, :2296-2305) with
   `total` the `tl_fma` fold over the converted doubles;
2. if after such pairs (possibly none) a pair the path takes gives a new `hi` that is not finite
   (the `isfinite(new_flt_total.hi)` check, :2284, "We're finished, overflowed, have a non-float,
   or got a non-finite value", :2294), the total so far, `0 + tl_to_d(total)` (or `0` when no pair
   was taken), is handed to the generic loop `total = total + p_i * q_i`
   (`PyNumber_Multiply`/`PyNumber_Add`, :2318-2326), which then starts at that same pair, with the
   same iteration and length check;
3. likewise for a pair the float path does not take (neither float/float nor a float with an int
   or bool that converts) after at least one pair it took;
4. when the hypotheses of `TlFmaExact` hold at every step of an all-float list, the fold's `hi` and
   `lo` are finite and `hi + lo + sum(es) == sum(p_i * q_i)` exactly, for finite doubles `es`
   whose left-to-right C sum from `0.0` is `tiny`. -/
def SumprodFloatPath : Prop :=
  (∀ (ps qs : List Arg) (xs ys : List F64) (pe qe : Option PyExc),
    FltPairs ps qs xs ys → xs ≠ [] → tlHiOk tl_zero xs ys →
    math_sumprod (.ok ⟨ps, pe⟩) (.ok ⟨qs, qe⟩) =
      match pe, qe with
      | some e, _ => .error e
      | none, some e => .error e
      | none, none => pyAddX (.int 0) (.float (tl_to_d (tlFold tl_zero xs ys)))) ∧
  (∀ (ps qs : List Arg) (xs ys : List F64) (p q : Arg) (x y : F64) (rp rq : List Arg)
      (pe qe : Option PyExc),
    FltPairs ps qs xs ys → tlHiOk tl_zero xs ys → FltPair p q x y →
    (tl_fma x y (tlFold tl_zero xs ys)).hi.isFinite = false →
    math_sumprod (.ok ⟨ps ++ p :: rp, pe⟩) (.ok ⟨qs ++ q :: rq, qe⟩) =
      (do let t ← (if xs.isEmpty then .ok (.int 0)
                   else pyAddX (.int 0) (.float (tl_to_d (tlFold tl_zero xs ys))))
          genLoop pe qe t (p :: rp) (q :: rq))) ∧
  (∀ (ps qs : List Arg) (xs ys : List F64) (p q : Arg) (rp rq : List Arg) (pe qe : Option PyExc),
    FltPairs ps qs xs ys → xs ≠ [] → tlHiOk tl_zero xs ys → (∀ x y, ¬ FltPair p q x y) →
    math_sumprod (.ok ⟨ps ++ p :: rp, pe⟩) (.ok ⟨qs ++ q :: rq, qe⟩) =
      (do let t ← pyAddX (.int 0) (.float (tl_to_d (tlFold tl_zero xs ys)))
          genLoop pe qe t (p :: rp) (q :: rq))) ∧
  (∀ xs ys : List F64, tlCond tl_zero xs ys →
      (tlFold tl_zero xs ys).hi.isFinite = true ∧ (tlFold tl_zero xs ys).lo.isFinite = true ∧
      ∃ es : List F64, (∀ e ∈ es, e.isFinite = true) ∧
        (tlFold tl_zero xs ys).hi.toRat + (tlFold tl_zero xs ys).lo.toRat +
          (es.map (·.toRat)).sum = dotQ xs ys ∧
        (tlFold tl_zero xs ys).tiny = es.foldl x86Add c0)

theorem sumprodFloatPath_proven : SumprodFloatPath := by
  refine ⟨fun ps qs xs ys pe qe hp hne hok => ?_, fun ps qs xs ys p q x y rp rq pe qe hp hok hpq hnf => ?_,
    fun ps qs xs ys p q rp rq pe qe hp hne hok hno => ?_, fun xs ys hc => ?_⟩
  · obtain ⟨hu, hf, ht, hT, hU, hI, _⟩ := afterFlt_facts xs ys
    have h := spLoop_prefix pe qe [] [] ps qs xs ys SpState.init hp rfl rfl hok
    simp only [List.append_nil] at h
    have hfin := spFinish_flt (afterFlt SpState.init xs ys) hu hf
    have hne' : xs.isEmpty = false := by cases xs <;> simp_all
    rw [hU, hne', Bool.not_false, ht, hT] at hfin
    simp only [↓reduceIte] at hfin
    simp only [math_sumprod, bind, Except.bind]
    rw [h]
    cases pe <;> cases qe <;> simp [spLoop, hfin]
  · obtain ⟨hu, hf, ht, hT, hU, hI, hE⟩ := afterFlt_facts xs ys
    have h := spLoop_prefix pe qe (p :: rp) (q :: rq) ps qs xs ys SpState.init hp rfl rfl hok
    simp only [math_sumprod, bind, Except.bind]
    rw [h]
    have ho := (fltOperands_iff p q x y).2 hpq
    rw [spStep_handover hu hf (fun _ => fltPair_intStep hpq _) (by
      simp [spFlt, hf, ho, hT, hnf]) pe qe rp rq]
    rw [hU, ht, hT]
    cases xs <;> simp [bind, Except.bind]
  · obtain ⟨hu, hf, ht, hT, hU, hI, _⟩ := afterFlt_facts xs ys
    have h := spLoop_prefix pe qe (p :: rp) (q :: rq) ps qs xs ys SpState.init hp rfl rfl hok
    simp only [math_sumprod, bind, Except.bind]
    rw [h]
    have ho : fltOperands p q = none := by
      cases hc : fltOperands p q with
      | none => rfl
      | some v => exact absurd ((fltOperands_iff p q v.1 v.2).1 hc) (hno v.1 v.2)
    rw [spStep_handover hu hf (fun h' => by rw [hI hne] at h'; cases h') (by simp [spFlt, hf, ho])
      pe qe rp rq]
    have hne' : xs.isEmpty = false := by cases xs <;> simp_all
    rw [hU, ht, hT, hne']
    rfl
  · have := tlCond_fold xs ys tl_zero [] (by decide +kernel) (by decide +kernel) (by simp)
      (by rfl) hc
    obtain ⟨a, b, es, c, d, e⟩ := this
    refine ⟨a, b, es, c, ?_, e⟩
    rw [d]
    have : tl_zero.hi.toRat = 0 ∧ tl_zero.lo.toRat = 0 := by decide +kernel
    rw [this.1, this.2]; simp only [List.map_nil, List.sum_nil]; grind

/-- The broad reading of the float path: for exact floats, whenever every new `hi` is finite
(the only check, mathmodule.c:2284), `math.sumprod` returns a non-NaN float. Refuted by
`sumprod([-3 * 2**970, DBL_MAX], [1.0, 1.0])`: `hi` is the finite `fl(a + b)`, but `dl_sum`'s
`z = x - a` overflows (`DlSumFiniteLo`), so `lo` is a NaN that `tl_to_d` returns, while the
exact sum rounds to the finite `(2**53 - 2) * 2**971`, which `sum` and `fsum` return. -/
def SumprodFloatNoNaN : Prop :=
  ∀ xs ys : List F64, xs.length = ys.length → xs ≠ [] → (∀ x ∈ xs ++ ys, x.isFinite = true) →
    tlHiOk tl_zero xs ys →
    ∃ r, math_sumprod (.ok ⟨xs.map .float, none⟩) (.ok ⟨ys.map .float, none⟩) = .ok (.float r) ∧
      r.isNaN = false

theorem sumprodFloatNoNaN_refuted : ¬SumprodFloatNoNaN := by
  intro h
  have hok : tlHiOk tl_zero [tsA, tsB] [F64.one, F64.one] := by
    simp only [tlHiOk]; exact ⟨by decide +kernel, by decide +kernel, trivial⟩
  obtain ⟨r, hr, hn⟩ := h [tsA, tsB] [F64.one, F64.one] rfl (by simp)
    (by intro x hx; simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil] at hx
        rcases hx with rfl | rfl | rfl | rfl | h
        all_goals first | decide +kernel | exact absurd h (by simp))
    hok
  have hv := (sumprodFloatExact_proven [tsA, tsB] [F64.one, F64.one] rfl (by simp)).1 hok
  rw [hv] at hr
  have e0 : PyLong_AsDouble 0 = .ok (F64.ofInt 0) := by
    unfold PyLong_AsDouble; simp only [show (F64.ofInt 0).isInf = false by decide +kernel]; rfl
  have e : ∀ V, pyAddX (.int 0) (.float V) = .ok (.float (x86Add (F64.ofInt 0) V)) := by
    intro V; simp only [pyAddX, pyBinX, Ret.num, e0, bind, Except.bind, pure, Except.pure]
  rw [e] at hr
  injection hr with hr
  injection hr with hr
  subst hr
  revert hn
  decide +kernel

end PyLean.MathInt
