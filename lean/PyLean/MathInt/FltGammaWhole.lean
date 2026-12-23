import PyLean.MathInt.FltSinpi
import PyLean.MathInt.FltEft

/-!
# `m_sinpi`, `m_tgamma`, `m_lgamma`: the whole bodies

Modules/mathmodule.c:222-254 (`m_sinpi`), :381-475 (`m_tgamma`), :482-524 (`m_lgamma`) of
CPython 3.15.2, for every C library `L` (`sin`, `cos`, `exp`, `log`, `pow` are parameters; no
hypothesis on them). Each theorem pins the returned value and `errno` on every branch as the
exact sequence of rounded binary64 operations the C body performs, with the exact steps
(`fmod`, `round`, the integer tests `x == floor(x)`, and the error term of `x+g-0.5`) replaced by
what they compute:

* `m_sinpi(x)` is `copysign(1.0, x) * r` with `r` the `sin`/`cos` call picked by
  `n = floor(2*rho + 1/2)` for `rho = |x| mod 2` (exact), at the rounded product of `pi` and
  `rho`, `rho - 1/2`, `1 - rho`, `rho - 3/2` or `rho - 2`.
* `m_tgamma`'s Lanczos branch uses for its correction (:433-447) exactly the rounding error
  `e = fl(absx + g - 0.5) - (absx + g - 0.5)` of `y`, a double, in both branches of :435-446.
-/

namespace PyLean.MathInt

open PyLean PyLean.Binary64 PyLean.Binary64.F64

/-! ## Helpers -/

theorem sub_eq_ofRat {a b : F64} (fa : a.isFinite = true) (fb : b.isFinite = true)
    (sa : a.sign = false) : F64.sub a b = ofRat (a.toRat - b.toRat) := by
  unfold F64.sub
  rw [add_of_finite fa (by rw [neg_isFinite]; exact fb), toRat_neg, sa]
  split
  · rename_i h
    rw [show a.toRat - b.toRat = 0 by grind, ofRat_zero]; rfl
  · rw [Rat.sub_eq_add_neg]

theorem ofRat_sign_nonneg {q : Rat} (h : 0 ≤ q) : (ofRat q).sign = false := by
  by_cases hq : q = 0
  · rw [hq, ofRat_zero]; rfl
  · rw [ofRat_sign hq]; simp; grind

theorem abs_sign_false (x : F64) : (F64.abs x).sign = false := by
  unfold F64.abs; split
  · rename_i hs; rw [(neg_fields x).1, hs]; rfl
  · rename_i hs; simpa using hs

theorem copysign_c1_eq (x : F64) : F64.copysign c1 x = if x.sign then F64.neg c1 else c1 := by
  have h : c1.sign = false := by decide +kernel
  unfold F64.copysign; rw [h]; cases x.sign <;> rfl

/-! ## `m_sinpi` -/

/-- `|x| mod 2`, exactly: the `y = fmod(fabs(x), 2.0)` of mathmodule.c:229. -/
def sinpiRed (x : F64) : Rat := Rat.abs x.toRat - 2 * ((Rat.abs x.toRat / 2).floor : Rat)

/-- The `switch` of mathmodule.c:232-251 for `y = rho` (as a double), `n = floor(2*rho + 1/2)`
(`(int)round(2.0*y)`, :230): the C call, its argument rounded once from the exact reduction,
and `errno` after it. -/
def sinpiCase (L : GammaLibm) (rho : Rat) (e : Errno) : F64 × Errno :=
  match (2 * rho + 1 / 2).floor with
  | 0 => call1 L.sin (F64.mul piG (ofRat rho)) e
  | 1 => call1 L.cos (F64.mul piG (ofRat (rho - 1 / 2))) e
  | 2 => call1 L.sin (F64.mul piG (ofRat (1 - rho))) e
  | 3 => let (c, e) := call1 L.cos (F64.mul piG (ofRat (rho - 3 / 2))) e; (F64.neg c, e)
  | _ => call1 L.sin (F64.mul piG (ofRat (rho - 2))) e

/-- `m_sinpi(x)` (mathmodule.c:222-254) for every finite `x` (its `assert(isfinite(x))`), every
C `sin` and `cos`, and every `errno` on entry: `copysign(1.0, x) * r`, where `r` and `errno` are
those of the call `sinpiCase` picks for `rho = |x| mod 2` (`0 <= rho < 2`); and `pi` is the double
`0x400921fb54442d18`. In particular `m_sinpi(-x) == -m_sinpi(x)` for non-NaN `r`, and
`m_sinpi` depends on `|x|` only modulo 2. -/
def SinpiWhole : Prop :=
  piG = F64.ofBits 0x400921fb54442d18 ∧
  ∀ (L : GammaLibm) (x : F64) (e : Errno), x.isFinite = true →
    0 ≤ sinpiRed x ∧ sinpiRed x < 2 ∧
    m_sinpi L x e =
      (F64.mul (if x.sign then F64.neg c1 else c1) (sinpiCase L (sinpiRed x) e).1,
        (sinpiCase L (sinpiRed x) e).2)

theorem roundToInt_zero : roundToInt (F64.zero false) = 0 := by decide +kernel

theorem sinpiWhole_proven : SinpiWhole := by
  refine ⟨by decide +kernel, fun L x e fx => ?_⟩
  obtain ⟨pf, p3, p4, f1, v1, s1, fh, vh, f15, v15, f2, v2, s2, z2, fq, vq⟩ := consts_sinpi
  have fa : (F64.abs x).isFinite = true := by rw [abs_isFinite]; exact fx
  have va : (F64.abs x).toRat = Rat.abs x.toRat := abs_toRat x
  obtain ⟨fy, vy, hy0, hy2, _, hyeq⟩ := fmod_val fa f2 z2 (by rw [va]; exact abs_nonneg _)
  rw [va, v2, abs_of_nonneg (by decide +kernel : (0 : Rat) ≤ 2)] at vy hy0 hy2 hyeq
  have hred : Rat.abs x.toRat - 2 * ((Rat.abs x.toRat / 2).floor : Rat) = sinpiRed x := rfl
  rw [hred] at vy hy0 hy2 hyeq
  have hy := hyeq (abs_sign_false x)
  refine ⟨hy0, hy2, ?_⟩
  generalize hR : sinpiRed x = R at vy hy0 hy2 hy
  generalize hY : F64.fmod (F64.abs x) c2 = y at fy vy hy
  have ys : y.sign = false := by rw [hy]; exact ofRat_sign_nonneg hy0
  -- `n = (int)round(2.0*y)`
  have hn : roundToInt (F64.mul c2 y) = (2 * R + 1 / 2).floor := by
    by_cases hR0 : R = 0
    · have : F64.mul c2 y = F64.zero false := by
        rw [mul_of_finite f2 fy, vy, hR0]
        simp [s2, ys]
      rw [this, roundToInt_zero, hR0]; decide +kernel
    · have r2y := rep_double (toRat_rep fy)
      obtain ⟨fv, vv⟩ := mul_exact f2 fy (by rw [v2]; exact r2y)
        (by rw [v2, abs_of_nonneg (by grind)]; have := pw_natAbs_le_limit; grind)
      rw [v2, vy] at vv
      rw [roundToInt_pos fv (by rw [vv]; grind) (by rw [vv]; grind), vv]
  have e1 : F64.sub y cHalf = ofRat (R - 1 / 2) := by rw [sub_eq_ofRat fy fh ys, vy, vh]
  have e2 : F64.sub c1 y = ofRat (1 - R) := by rw [sub_eq_ofRat f1 fy s1, vy, v1]
  have e3 : F64.sub y c1p5 = ofRat (R - 3 / 2) := by rw [sub_eq_ofRat fy f15 ys, vy, v15]
  have e4 : F64.sub y c2 = ofRat (R - 2) := by rw [sub_eq_ofRat fy f2 ys, vy, v2]
  unfold m_sinpi sinpiCase
  rw [copysign_c1_eq, hY]
  dsimp only
  rw [hn, e1, e2, e3, e4, hy]
  rfl

/-! ## `m_tgamma` -/

/-- The Lanczos branch of `m_tgamma` (mathmodule.c:448-474) with the correction `z` given:
`r = lanczos_sum(absx)/exp(y)`, `r += z*r`, times `pow(y, absx - 0.5)` (or twice by
`pow(y, absx/2 - 0.25)` from 140 on) for `x > 0`; for `x < 0`
`r = -pi/m_sinpi(absx)/absx*exp(y)/lanczos_sum(absx)`, `r -= z*r`, divided likewise; `ERANGE`
if `r` is infinite, otherwise the `errno` the C calls left. -/
def tgammaLanczosZ (L : GammaLibm) (x absx y z : F64) : F64 × Errno :=
  let (r, e) :=
    if F64.lt x c0 then
      let (s, e) := m_sinpi L absx .zero
      let (ey, e) := call1 L.exp y e
      let r := F64.div (F64.mul (F64.div (F64.div piG.neg s) absx) ey) (lanczos_sum absx)
      let r := F64.sub r (F64.mul z r)
      if F64.lt absx c140 then
        let (p, e) := call2 L.pow y (F64.sub absx cHalf) e
        (F64.div r p, e)
      else
        let (sqrtpow, e) := call2 L.pow y (F64.sub (F64.div absx c2) c0p25) e
        (F64.div (F64.div r sqrtpow) sqrtpow, e)
    else
      let (ey, e) := call1 L.exp y .zero
      let r := F64.div (lanczos_sum absx) ey
      let r := F64.add r (F64.mul z r)
      if F64.lt absx c140 then
        let (p, e) := call2 L.pow y (F64.sub absx cHalf) e
        (F64.mul r p, e)
      else
        let (sqrtpow, e) := call2 L.pow y (F64.sub (F64.div absx c2) c0p25) e
        (F64.mul (F64.mul r sqrtpow) sqrtpow, e)
  (r, if r.isInf then .erange else e)

/-- `y = absx + lanczos_g_minus_half` rounded (:433) and its exact rounding error
`e = y - (absx + g - 0.5)`. -/
def lanczosY (absx : F64) : F64 := F64.add absx lanczos_g_minus_half
def lanczosErr (absx : F64) : Rat :=
  (lanczosY absx).toRat - (absx.toRat + lanczos_g_minus_half.toRat)

/-- `m_tgamma(x)` (mathmodule.c:381-475) called with `errno == 0`, for every C library `L` and
every `x`: the result and `errno` on each branch.

* `nan -> (nan, 0)`, `inf -> (inf, 0)`, `-inf -> (nan, EDOM)`, `+-0 -> (+-inf, EDOM)`;
* an integer `n < 0 -> (nan, EDOM)`; an integer `1 <= n <= 23 -> ((n-1)!, 0)` (the table);
* `0 < |x| < 1e-20 -> (1.0/x, ERANGE iff infinite)`;
* a non-integer `x < -200 -> 0.0/m_sinpi(x)` with `m_sinpi`'s `errno`; `x > 200 -> (inf, ERANGE)`;
* every other finite `x` (`1e-20 <= |x| <= 200`, not an integer `<= 23`): `tgammaLanczosZ` with
  `y = fl(absx + g - 0.5)` and `z = fl(fl(e * g) / y)`, where `e = y - (absx + g - 0.5)` is the
  exact rounding error of `y`, a double (the comment's "e = computed value of x+g-0.5 - exact
  value of x+g-0.5").

The constants are the doubles `g = 0x40181945b9800000`, `g - 0.5 = 0x40161945b9800000`,
`1e-20 = 0x3bc79ca10c924223`, 140 and 200. -/
def TgammaWhole : Prop :=
  lanczos_g = F64.ofBits 0x40181945b9800000 ∧
  lanczos_g_minus_half = F64.ofBits 0x40161945b9800000 ∧
  c1em20 = F64.ofBits 0x3bc79ca10c924223 ∧ c140.toRat = 140 ∧ c200.toRat = 200 ∧
  ∀ L : GammaLibm,
  m_tgamma L (F64.inf false) = (F64.inf false, .zero) ∧
  m_tgamma L (F64.inf true) = (cNaN, .edom) ∧
  ∀ x : F64,
  (x.isNaN = true → m_tgamma L x = (x, .zero)) ∧
  (x.isFinite = true → x.toRat = 0 → m_tgamma L x = (F64.copysign cInf x, .edom)) ∧
  (x.isFinite = true → ∀ n : Int, x.toRat = n → n < 0 → m_tgamma L x = (cNaN, .edom)) ∧
  (x.isFinite = true → ∀ n : Nat, x.toRat = n → 1 ≤ n → n ≤ 23 →
    m_tgamma L x = (F64.ofInt (gfact (n - 1)), .zero)) ∧
  (x.isFinite = true → x.toRat ≠ 0 → Rat.abs x.toRat < c1em20.toRat →
    m_tgamma L x = (F64.div c1 x, if (F64.div c1 x).isInf then .erange else .zero)) ∧
  (x.isFinite = true → (∀ n : Int, x.toRat ≠ n) → x.toRat < -200 →
    m_tgamma L x = (F64.div c0 (m_sinpi L x .zero).1, (m_sinpi L x .zero).2)) ∧
  (x.isFinite = true → 200 < x.toRat → m_tgamma L x = (cInf, .erange)) ∧
  (x.isFinite = true → (∀ n : Int, x.toRat = n → 23 < n) →
    c1em20.toRat ≤ Rat.abs x.toRat → Rat.abs x.toRat ≤ 200 →
    Rep binary64 (lanczosErr (F64.abs x)) ∧
    m_tgamma L x = tgammaLanczosZ L x (F64.abs x) (lanczosY (F64.abs x))
      (F64.div (F64.mul (ofRat (lanczosErr (F64.abs x))) lanczos_g) (lanczosY (F64.abs x))))

theorem gconsts : lanczos_g_minus_half.isFinite = true ∧ lanczos_g_minus_half.toRat = 5524680040776729583740234375 / 10 ^ 27 ∧
    lanczos_g_minus_half.sign = false ∧ c1em20.isFinite = true ∧ 0 < c1em20.toRat ∧ c1em20.toRat < 1 ∧
    c200.isFinite = true ∧ c200.toRat = 200 ∧ c140.isFinite = true ∧ c140.toRat = 140 ∧
    NGAMMA_INTEGRAL.isFinite = true ∧ NGAMMA_INTEGRAL.toRat = 23 := by
  decide +kernel

/-- The error term of `y`, computed either way round at :435-446, is `ofRat e` with `e` the exact
rounding error, a double. -/
theorem lanczos_z0 {a : F64} (fa : a.isFinite = true) (ha0 : 0 < a.toRat) (ha : a.toRat ≤ 200) :
    Rep binary64 (lanczosErr a) ∧
    (if F64.lt lanczos_g_minus_half a then
        F64.sub (F64.sub (lanczosY a) a) lanczos_g_minus_half
      else F64.sub (F64.sub (lanczosY a) lanczos_g_minus_half) a) = ofRat (lanczosErr a) := by
  obtain ⟨gf, gv, gs, -⟩ := gconsts
  generalize hG : lanczos_g_minus_half.toRat = G at gv
  have hG0 : 0 < G := by rw [gv]; decide +kernel
  have hG6 : G < 6 := by rw [gv]; decide +kernel
  clear gv
  have rA := toRat_rep fa
  have rG : Rep binary64 G := by rw [← hG]; exact toRat_rep gf
  have hlimS : Rat.abs (a.toRat + G) < overflowLimit := by
    rw [abs_of_nonneg (by grind)]
    have := pw_natAbs_le_limit; push_cast at this; grind
  have fS := fin_of hlimS
  obtain ⟨y1, y2⟩ := add_facts fa gf
  rw [hG] at y1 y2
  have fy : (lanczosY a).isFinite = true := by unfold lanczosY; rw [y2]; exact fS
  have vy : (lanczosY a).toRat = rnd (a.toRat + G) := y1
  -- `y >= absx` and `y >= g - 0.5` (rounding is monotone)
  have fa' : (ofRat a.toRat).isFinite = true := fin_of (abs_toRat_lt fa)
  have fG' : (ofRat G).isFinite = true := fin_of (by rw [← hG]; exact abs_toRat_lt gf)
  have ya : a.toRat ≤ rnd (a.toRat + G) := by
    have := ofRat_mono (show a.toRat ≤ a.toRat + G by grind) fa' fS
    rwa [ofRat_exact rA (abs_toRat_lt fa)] at this
  have yg : G ≤ rnd (a.toRat + G) := by
    have := ofRat_mono (show G ≤ a.toRat + G by grind) fG' fS
    rwa [ofRat_exact rG (by rw [← hG]; exact abs_toRat_lt gf)] at this
  have ys : (lanczosY a).sign = false := by
    unfold lanczosY
    rw [add_of_finite fa gf, hG]
    simp only [show ¬ (a.toRat + G = 0) by grind, ↓reduceIte]
    exact ofRat_sign_nonneg (by grind)
  obtain ⟨eR, eA, _⟩ := add_err rA rG fS
  have yU : rnd (a.toRat + G) ≤ 1000 := by
    rw [abs_of_nonneg (Rat.le_of_lt ha0), abs_eq_ite] at eA; split at eA <;> grind
  have hbig := pw_natAbs_le_limit
  push_cast at hbig
  have hE : lanczosErr a = rnd (a.toRat + G) - (a.toRat + G) := by
    unfold lanczosErr; rw [vy, hG]
  refine ⟨?_, ?_⟩
  · rw [hE]
    have := rep_neg eR
    rwa [show -(a.toRat + G - rnd (a.toRat + G)) = rnd (a.toRat + G) - (a.toRat + G) by grind] at this
  · rw [lt_of_finite gf fa, hG]
    by_cases hlt : G < a.toRat
    · simp only [hlt, decide_true, ↓reduceIte]
      obtain ⟨r1, _⟩ := fts rA rG (by rw [abs_of_nonneg (by grind), abs_of_nonneg (by grind)]; grind) fS
      have hq : F64.sub (lanczosY a) a = ofRat (rnd (a.toRat + G) - a.toRat) := by
        rw [sub_eq_ofRat fy fa ys, vy]
      have fq : (ofRat (rnd (a.toRat + G) - a.toRat)).isFinite = true :=
        fin_of (by rw [abs_of_nonneg (by grind)]; grind)
      have vq : (ofRat (rnd (a.toRat + G) - a.toRat)).toRat = rnd (a.toRat + G) - a.toRat :=
        ofRat_exact r1 (by rw [abs_of_nonneg (by grind)]; grind)
      rw [hq, sub_eq_ofRat fq gf (ofRat_sign_nonneg (by grind)), vq, hG, hE]
      exact congrArg ofRat (by grind)
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨r1, _⟩ := fts rG rA (by rw [abs_of_nonneg (by grind), abs_of_nonneg (by grind)]; grind)
        (by rw [Rat.add_comm]; exact fS)
      rw [Rat.add_comm G] at r1
      have hq : F64.sub (lanczosY a) lanczos_g_minus_half = ofRat (rnd (a.toRat + G) - G) := by
        rw [sub_eq_ofRat fy gf ys, vy, hG]
      have fq : (ofRat (rnd (a.toRat + G) - G)).isFinite = true :=
        fin_of (by rw [abs_of_nonneg (by grind)]; grind)
      have vq : (ofRat (rnd (a.toRat + G) - G)).toRat = rnd (a.toRat + G) - G :=
        ofRat_exact r1 (by rw [abs_of_nonneg (by grind)]; grind)
      rw [hq, sub_eq_ofRat fq fa (ofRat_sign_nonneg (by grind)), vq, hE]
      exact congrArg ofRat (by grind)

theorem tgammaLanczos_eq (L : GammaLibm) (x a : F64) {z0 : F64}
    (hz : (if F64.lt lanczos_g_minus_half a then
        F64.sub (F64.sub (lanczosY a) a) lanczos_g_minus_half
      else F64.sub (F64.sub (lanczosY a) lanczos_g_minus_half) a) = z0) :
    tgammaLanczos L x a =
      tgammaLanczosZ L x a (lanczosY a) (F64.div (F64.mul z0 lanczos_g) (lanczosY a)) := by
  subst hz; rfl

theorem tgammaWhole_proven : TgammaWhole := by
  obtain ⟨gf, gv, gs, ef, e0, e1, f200, v200, f140, v140, fN, vN⟩ := gconsts
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, v140, v200, fun L => ?_⟩
  have hi : (F64.inf false).isFinite = false ∧ (F64.inf false).isNaN = false ∧
      F64.lt c0 (F64.inf false) = true ∧ (F64.inf true).isFinite = false ∧
      (F64.inf true).isNaN = false ∧ F64.lt c0 (F64.inf true) = false := by decide +kernel
  refine ⟨by simp [m_tgamma, hi], by simp [m_tgamma, hi], fun x => ?_⟩
  refine ⟨fun hn => ?_, fun fx hz => ?_, fun fx n hn hlt => ?_, fun fx n hn h1 h23 => ?_,
    fun fx hz ht => ?_, fun fx hni hlt => ?_, fun fx hgt => ?_, fun fx hint hlo hhi => ?_⟩
  · have hf : x.isFinite = false := by
      cases h : x.isFinite
      · rfl
      · rw [isNaN_false_of_finite h] at hn; cases hn
    simp [m_tgamma, hf, hn]
  · have hzc : isZeroC x = true := by
      rw [isZeroC_eq]; exact (isZero_iff_toRat fx).2 hz
    simp [m_tgamma, fx, hzc]
  · have hzc : isZeroC x = false := by
      rw [isZeroC_eq]; cases h : x.isZero
      · rfl
      · rw [toRat_of_isZero h] at hn; have : n = 0 := by exact_mod_cast hn.symm
        omega
    have he : F64.eq x (F64.floor x) = true := (eq_floor_iff fx).2 ⟨n, hn⟩
    have hl : F64.lt x c0 = true := by
      rw [lt_of_finite fx c0_facts.1, c0_facts.2.2.1, hn]
      simp only [decide_eq_true_eq]; exact_mod_cast hlt
    simp [m_tgamma, fx, hzc, he, hl]
  · obtain ⟨k, hk⟩ : ∃ k : Fin 23, (k : Nat) + 1 = n := ⟨⟨n - 1, by omega⟩, by simp; omega⟩
    obtain ⟨t1, t2, t3, t4, t5, t6⟩ := table_facts k
    rw [hk] at t1 t2 t3 t4 t5 t6
    have hx : x = F64.ofInt n := by
      have h1' := ofInt_small (n := (n : Int)) (by simp; omega)
      apply toRat_inj fx h1'.1
      · cases h : x.isZero
        · rfl
        · rw [toRat_of_isZero h] at hn; have : n = 0 := by exact_mod_cast hn.symm
          omega
      · rw [hn, h1'.2]; rfl
    subst hx
    simp only [m_tgamma, t1, t2, t3, t4, t5, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Bool.and_false, Bool.and_self]
    rw [t6, show n - 1 = (k : Nat) by omega]
  · have hxz : x.isZero = false := by
      cases h : x.isZero
      · rfl
      · exact absurd (toRat_of_isZero h) hz
    have ht' : F64.lt (F64.abs x) c1em20 = true := by
      rw [lt_of_finite (by rw [abs_isFinite]; exact fx) ef, abs_toRat]; simpa using ht
    obtain ⟨h1, h2, _, _⟩ := tiny_facts fx hxz ht'
    simp [m_tgamma, fx, h1, h2, ht']
  · have hzc : isZeroC x = false := by
      rw [isZeroC_eq]; cases h : x.isZero
      · rfl
      · exact absurd (toRat_of_isZero h) (by intro h0; rw [h0] at hlt; grind)
    have he : F64.eq x (F64.floor x) = false := by
      cases h : F64.eq x (F64.floor x)
      · rfl
      · obtain ⟨n, hn⟩ := (eq_floor_iff fx).1 h; exact absurd hn (hni n)
    have fa : (F64.abs x).isFinite = true := by rw [abs_isFinite]; exact fx
    have hax : Rat.abs x.toRat = -x.toRat := by rw [abs_eq_ite]; split <;> grind
    have h1 : F64.lt (F64.abs x) c1em20 = false := by
      rw [lt_of_finite fa ef, abs_toRat, hax]; simp; grind
    have h2 : F64.lt c200 (F64.abs x) = true := by
      rw [lt_of_finite f200 fa, abs_toRat, hax, v200]; simp; grind
    have h3 : F64.lt x c0 = true := by
      rw [lt_of_finite fx c0_facts.1, c0_facts.2.2.1]; simp; grind
    simp [m_tgamma, fx, hzc, he, h1, h2, h3]
  · have hzc : isZeroC x = false := by
      rw [isZeroC_eq]; cases h : x.isZero
      · rfl
      · exact absurd (toRat_of_isZero h) (by intro h0; rw [h0] at hgt; grind)
    have fa : (F64.abs x).isFinite = true := by rw [abs_isFinite]; exact fx
    have hax : Rat.abs x.toRat = x.toRat := abs_of_nonneg (by grind)
    have h0 : F64.lt x c0 = false := by
      rw [lt_of_finite fx c0_facts.1, c0_facts.2.2.1]; simp; grind
    have hle : F64.le x NGAMMA_INTEGRAL = false := by
      rw [le_of_finite fx fN, vN]; simp; grind
    have h1 : F64.lt (F64.abs x) c1em20 = false := by
      rw [lt_of_finite fa ef, abs_toRat, hax]; simp; grind
    have h2 : F64.lt c200 (F64.abs x) = true := by
      rw [lt_of_finite f200 fa, abs_toRat, hax, v200]; simp; grind
    simp [m_tgamma, fx, hzc, h0, hle, h1, h2]
  · have fa : (F64.abs x).isFinite = true := by rw [abs_isFinite]; exact fx
    have va := abs_toRat x
    have hpos : 0 < Rat.abs x.toRat := by grind
    have hzc : isZeroC x = false := by
      rw [isZeroC_eq]; cases h : x.isZero
      · rfl
      · rw [toRat_of_isZero h] at hpos; simp at hpos
    have hc1 : (F64.eq x (F64.floor x) && F64.lt x c0) = false := by
      cases h : F64.eq x (F64.floor x)
      · rfl
      · obtain ⟨n, hn⟩ := (eq_floor_iff fx).1 h
        have := hint n hn
        have h23 : (23 : Rat) < (n : Rat) := by exact_mod_cast this
        rw [lt_of_finite fx c0_facts.1, c0_facts.2.2.1, hn]; simp; grind
    have hc2 : (F64.eq x (F64.floor x) && F64.le x NGAMMA_INTEGRAL) = false := by
      cases h : F64.eq x (F64.floor x)
      · rfl
      · obtain ⟨n, hn⟩ := (eq_floor_iff fx).1 h
        have := hint n hn
        rw [le_of_finite fx fN, vN, hn]; simp
        have : (23 : Rat) < (n : Rat) := by exact_mod_cast this
        grind
    have h1 : F64.lt (F64.abs x) c1em20 = false := by
      rw [lt_of_finite fa ef, va]; simp; grind
    have h2 : F64.lt c200 (F64.abs x) = false := by
      rw [lt_of_finite f200 fa, va, v200]; simp; grind
    obtain ⟨hrep, hz0⟩ := lanczos_z0 fa (by rw [va]; exact hpos) (by rw [va]; exact hhi)
    refine ⟨hrep, ?_⟩
    unfold m_tgamma
    rw [if_neg (by simp [fx]), if_neg (by simp [hzc]), if_neg (by simp [hc1]),
      if_neg (by simp [hc2])]
    dsimp only
    rw [if_neg (by simp [h1]), if_neg (by simp [h2])]
    exact tgammaLanczos_eq L x (F64.abs x) hz0

/-! ## `m_lgamma` -/

/-- `m_lgamma(x)` (mathmodule.c:482-524) called with `errno == 0`, for every C library `L` and
every `x`: `nan -> (nan, 0)`, `+-inf -> (inf, 0)`; an integer `n <= 0 -> (inf, EDOM)`;
`1` and `2 -> (0.0, 0)`; `0 < |x| < 1e-20 -> -log(|x|)` with `log`'s `errno`; every other finite
`x`: `r = log(lanczos_sum(absx)) - g`, `r += (absx - 0.5) * (log(absx + g - 0.5) - 1)`, and for
`x < 0` the reflection `r = logpi - log(fabs(m_sinpi(absx))) - log(absx) - r`, each step rounded
once as written; `ERANGE` if `r` is infinite, otherwise the `errno` the calls left.
`logpi` is the double `0x3ff250d048e7a1bd`. -/
def LgammaWhole : Prop :=
  logpi = F64.ofBits 0x3ff250d048e7a1bd ∧
  ∀ L : GammaLibm,
  m_lgamma L (F64.inf false) = (cInf, .zero) ∧
  m_lgamma L (F64.inf true) = (cInf, .zero) ∧
  ∀ x : F64,
  (x.isNaN = true → m_lgamma L x = (x, .zero)) ∧
  (x.isFinite = true → ∀ n : Int, x.toRat = n → n ≤ 0 → m_lgamma L x = (cInf, .edom)) ∧
  (x.isFinite = true → (x.toRat = 1 ∨ x.toRat = 2) → m_lgamma L x = (c0, .zero)) ∧
  (x.isFinite = true → x.toRat ≠ 0 → Rat.abs x.toRat < c1em20.toRat →
    m_lgamma L x = (F64.neg (L.log (F64.abs x)).1, Errno.zero.after (L.log (F64.abs x)).2)) ∧
  (x.isFinite = true → (∀ n : Int, x.toRat = n → 2 < n) → c1em20.toRat ≤ Rat.abs x.toRat →
    m_lgamma L x =
      let absx := F64.abs x
      let (l1, e) := call1 L.log (lanczos_sum absx) .zero
      let r := F64.sub l1 lanczos_g
      let (l2, e) := call1 L.log (F64.sub (F64.add absx lanczos_g) cHalf) e
      let r := F64.add r (F64.mul (F64.sub absx cHalf) (F64.sub l2 c1))
      let (r, e) :=
        if x.toRat < 0 then
          let (s, e) := m_sinpi L absx e
          let (ls, e) := call1 L.log (F64.abs s) e
          let (la, e) := call1 L.log absx e
          (F64.sub (F64.sub (F64.sub logpi ls) la) r, e)
        else (r, e)
      (r, if r.isInf then .erange else e))

theorem lgammaWhole_proven : LgammaWhole := by
  obtain ⟨gf, gv, gs, ef, e0, e1, -⟩ := gconsts
  have f2 : c2.isFinite = true ∧ c2.toRat = 2 := by decide +kernel
  have hi : (F64.inf false).isFinite = false ∧ (F64.inf false).isNaN = false ∧
      (F64.inf true).isFinite = false ∧ (F64.inf true).isNaN = false := by decide +kernel
  refine ⟨by decide +kernel, fun L => ⟨by simp [m_lgamma, hi], by simp [m_lgamma, hi], fun x => ?_⟩⟩
  refine ⟨fun hn => ?_, fun fx n hn hle => ?_, fun fx h12 => ?_, fun fx hz ht => ?_,
    fun fx hint hlo => ?_⟩
  · have hf : x.isFinite = false := by
      cases h : x.isFinite
      · rfl
      · rw [isNaN_false_of_finite h] at hn; cases hn
    simp [m_lgamma, hf, hn]
  · have he : F64.eq x (F64.floor x) = true := (eq_floor_iff fx).2 ⟨n, hn⟩
    have h2 : F64.le x c2 = true := by
      rw [le_of_finite fx f2.1, f2.2, hn]; simp
      have : (n : Rat) ≤ 0 := by exact_mod_cast hle
      grind
    have h0 : F64.le x c0 = true := by
      rw [le_of_finite fx c0_facts.1, c0_facts.2.2.1, hn]; simp; exact_mod_cast hle
    simp [m_lgamma, fx, he, h2, h0]
  · have he : F64.eq x (F64.floor x) = true := by
      rcases h12 with h | h
      · exact (eq_floor_iff fx).2 ⟨1, by rw [h]; rfl⟩
      · exact (eq_floor_iff fx).2 ⟨2, by rw [h]; rfl⟩
    have h2 : F64.le x c2 = true := by
      rw [le_of_finite fx f2.1, f2.2]; simp; rcases h12 with h | h <;> rw [h] <;> decide
    have h0 : F64.le x c0 = false := by
      rw [le_of_finite fx c0_facts.1, c0_facts.2.2.1]; simp; rcases h12 with h | h <;> rw [h] <;> decide
    simp [m_lgamma, fx, he, h2, h0]
  · have hxz : x.isZero = false := by
      cases h : x.isZero
      · rfl
      · exact absurd (toRat_of_isZero h) hz
    have ht' : F64.lt (F64.abs x) c1em20 = true := by
      rw [lt_of_finite (by rw [abs_isFinite]; exact fx) ef, abs_toRat]; simpa using ht
    obtain ⟨_, h2, _, _⟩ := tiny_facts fx hxz ht'
    simp [m_lgamma, fx, h2, ht', call1]
  · have fa : (F64.abs x).isFinite = true := by rw [abs_isFinite]; exact fx
    have va := abs_toRat x
    have hc : (F64.eq x (F64.floor x) && F64.le x c2) = false := by
      cases h : F64.eq x (F64.floor x)
      · rfl
      · obtain ⟨n, hn⟩ := (eq_floor_iff fx).1 h
        have := hint n hn
        rw [le_of_finite fx f2.1, f2.2, hn]; simp
        have : (2 : Rat) < (n : Rat) := by exact_mod_cast this
        grind
    have h1 : F64.lt (F64.abs x) c1em20 = false := by
      rw [lt_of_finite fa ef, va]; simp; grind
    have hl : F64.lt x c0 = decide (x.toRat < 0) := by
      rw [lt_of_finite fx c0_facts.1, c0_facts.2.2.1]
    simp only [m_lgamma, fx, hc, h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    unfold lgammaLanczos
    rw [hl]
    by_cases hneg : x.toRat < 0 <;> simp [hneg]

end PyLean.MathInt
