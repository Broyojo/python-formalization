import PyLean.Binary64.ComplexAnnexG

/-!
Whole-body statements about `_Py_c_prod`, `_Py_c_quot` and `_Py_rc_quot`
(`Objects/complexobject.c:90-304`, CPython 3.15.2) at binary64, for every pair of inputs:
signed zeros, subnormals, infinities and NaNs of either sign included.

Each result is pinned bit for bit, except for which NaN an arithmetic operation returns,
which IEEE 754 leaves open (§6.2.3) and CPython does not promise (`SameNaN`). The
references are written from the algorithms the source cites, not from the model:

* `cmultd` is C11 Annex G.5.1's `_Cmultd`, read case by case: no recovery unless both
  parts of the plain product are NaN, then the factor with an infinite part is boxed and the
  other factor's NaNs become zeros, and with no infinite part the overflow recovery;
* `smithQuot` is Smith's algorithm (CACM Algorithm 116, cited at :188-193) on `fabs` of the
  divisor's parts, `EDOM` for a zero divisor, and the C11 Annex G.5.2 `_Cdivd` recovery of
  infinities and zeros;
* `smithRcQuot` is the same for a real dividend, with the imaginary part of the dividend
  dropped from the formulas as `_Py_rc_quot` drops it.

The operations `F64.add`, `F64.mul`, `F64.div` are the exact result rounded to nearest even
(`Binary64/Model.lean`), shown to be the IEEE 754 operations by `add_spec`, `mul_spec` and
`div_spec` (`ComplexExact.lean`).
-/

namespace PyLean.Binary64

open F64

/-! ## Equality up to the choice of NaN -/

/-- `x` and `y` are the same double, or both are NaNs. Which NaN an IEEE operation returns is
not specified (IEEE 754 §6.2.3), and CPython makes no promise about it. -/
def SameNaN (x y : F64) : Prop := x = y ∨ (x.isNaN = true ∧ y.isNaN = true)

/-- Both parts agree up to the choice of NaN. -/
def CSame (r s : C) : Prop := SameNaN r.re s.re ∧ SameNaN r.im s.im

theorem cSame_of_eq {r s : C} (h : r = s) : CSame r s := by
  subst h; exact ⟨Or.inl rfl, Or.inl rfl⟩

/-! ## C11 Annex G.5.1 `_Cmultd` -/

/-- Annex G.5.1 "boxes" an infinite factor: each part becomes `±1` if it is infinite and `±0`
otherwise, keeping its sign bit, NaNs included (`copysign(isinf(a) ? 1.0 : 0.0, a)`). -/
def boxPart (t : F64) : F64 := F64.copysign (if t.isInf then F64.one else F64.zero false) t

/-- A NaN part of the other factor becomes a zero with its sign bit (`copysign(0.0, c)`);
anything else is kept. -/
def nanZero (t : F64) : F64 := if t.isNaN then F64.copysign (F64.zero false) t else t

/-- The recomputation `INFINITY * (a*c - b*d)`, `INFINITY * (a*d + b*c)`. -/
def infTimes (a b c d : F64) : C :=
  ⟨F64.mul (F64.inf false) (F64.sub (F64.mul a c) (F64.mul b d)),
   F64.mul (F64.inf false) (F64.add (F64.mul a d) (F64.mul b c))⟩

/-- C11 Annex G.5.1, Example 2, `_Cmultd(z, w)`, read by which factor is infinite: the plain
product `(ac - bd) + (ad + bc)i` unless both of its parts are NaN; then, if `z` has an
infinite part, `z` is boxed and `w` is boxed too when it has one, or has its NaNs made zeros
otherwise; if only `w` has an infinite part, the same the other way round; if neither has but
a partial product overflowed, every NaN part becomes a zero; and the result is the boxed
recomputation times infinity. With no infinite part and no overflow the NaNs stand. -/
def cmultd (z w : C) : C :=
  let a := z.re
  let b := z.im
  let c := w.re
  let d := w.im
  let ac := F64.mul a c
  let bd := F64.mul b d
  let ad := F64.mul a d
  let bc := F64.mul b c
  let x := F64.sub ac bd
  let y := F64.add ad bc
  if !(x.isNaN && y.isNaN) then ⟨x, y⟩
  else if a.isInf || b.isInf then
    if c.isInf || d.isInf then infTimes (boxPart a) (boxPart b) (boxPart c) (boxPart d)
    else infTimes (boxPart a) (boxPart b) (nanZero c) (nanZero d)
  else if c.isInf || d.isInf then infTimes (nanZero a) (nanZero b) (boxPart c) (boxPart d)
  else if ac.isInf || bd.isInf || ad.isInf || bc.isInf then
    infTimes (nanZero a) (nanZero b) (nanZero c) (nanZero d)
  else ⟨x, y⟩

theorem boxPart_eq (t : F64) : boxPart t = boxInf t := rfl

theorem nanZero_eq (t : F64) : nanZero t = nanToZero t := rfl

theorem nanToZero_isInf (t : F64) : (nanToZero t).isInf = t.isInf := by
  unfold nanToZero
  split
  · rename_i h
    have h1 : (F64.copysign d0 t).isInf = false := by
      unfold F64.copysign
      split
      · exact isInf_false_of_finite d0_isFinite
      · rw [neg_isInf]; exact isInf_false_of_finite d0_isFinite
    rw [h1, not_nan_of_inf' h]
  · rfl

theorem copysign_congr {x y y' : F64} (h : y.sign = y'.sign) :
    F64.copysign x y = F64.copysign x y' := by
  unfold F64.copysign; rw [h]

theorem nanToZero_box (t : F64) : nanToZero (boxInf t) = boxInf t := nanToZero_of (box_notNaN t)

theorem box_nanToZero (t : F64) : boxInf (nanToZero t) = boxInf t := by
  cases h : t.isNaN
  · rw [nanToZero_of h]
  · have hi : t.isInf = false := not_nan_of_inf' h
    have e1 : nanToZero t = F64.copysign d0 t := by simp [nanToZero, h]
    have hi' : (F64.copysign d0 t).isInf = false := by rw [← e1, nanToZero_isInf, hi]
    unfold boxInf
    rw [e1, hi', hi]
    simp only [Bool.false_eq_true, ite_false]
    exact copysign_congr (MathInt.copysign_sign d0 t)

/-- The model of `_Py_c_prod` is `cmultd`, exactly. -/
theorem prod_eq_cmultd (z w : C) : _Py_c_prod z w = cmultd z w := by
  obtain ⟨a, b⟩ := z
  obtain ⟨c, d⟩ := w
  simp only [_Py_c_prod, cmultd, boxPart_eq, nanZero_eq, infTimes]
  cases hxy : ((F64.sub (F64.mul a c) (F64.mul b d)).isNaN &&
      (F64.add (F64.mul a d) (F64.mul b c)).isNaN)
  · simp
  · simp only [ite_true, Bool.not_true, Bool.false_eq_true, ite_false]
    cases hz : (a.isInf || b.isInf)
    · simp only [Bool.false_eq_true, ite_false, Bool.false_or]
      cases hw : (c.isInf || d.isInf)
      · simp only [Bool.false_eq_true, ite_false, Bool.not_false, Bool.true_and]
        cases ho : ((F64.mul a c).isInf || (F64.mul b d).isInf || (F64.mul a d).isInf ||
            (F64.mul b c).isInf)
        · simp
        · simp
      · simp only [ite_true]
        rfl
    · simp only [ite_true, Bool.true_or]
      have hw' : ((nanToZero c).isInf || (nanToZero d).isInf) = (c.isInf || d.isInf) := by
        rw [nanToZero_isInf, nanToZero_isInf]
      rw [hw']
      cases hw : (c.isInf || d.isInf)
      · simp
      · simp [nanToZero_box, box_nanToZero]

/-- `_Py_c_prod`, complexobject.c:90-148, for every pair of complex doubles: C11 Annex G.5.1
`_Cmultd` exactly, up to the choice of NaN. -/
def ComplexProdWhole : Prop := ∀ z w : C, CSame (_Py_c_prod z w) (cmultd z w)

theorem complexProdWhole_proven : ComplexProdWhole := fun z w =>
  cSame_of_eq (prod_eq_cmultd z w)

/-! ### Witnesses against wrong products (each checked on 3.15.2 through `_testcapi._py_c_prod`) -/

def e300 : F64 := F64.ofBits 0x7e37e43c8800759c
def e200 : F64 := F64.ofBits 0x6974e718d7d7625a
def em200 : F64 := F64.ofBits 0x16687e92154ef7ac
def five_em201 : F64 := F64.ofBits 0x16587e92154ef7ac
def onePlusUlp : F64 := F64.ofBits 0x3ff0000000000001
def oneMinus2Ulp : F64 := F64.ofBits 0x3feffffffffffffe

/-- `complex(1e300, nan) * complex(1e300, 0)` is `inf+nanj`: only the overflow recovery of
:125-140 reaches it (no part is infinite); a product without it, or without any recovery,
gives `nan+nanj`. -/
theorem cmultd_overflow_witness :
    (cmultd ⟨e300, F64.qnan⟩ ⟨e300, d0⟩).re = F64.inf false ∧
    (cmultd ⟨e300, F64.qnan⟩ ⟨e300, d0⟩).im.isNaN = true := by decide +kernel

/-- `complex(inf, nan) * complex(1, 0)` is `inf+nanj` through the boxing of :101-112 and the
multiplication by `INFINITY` of :142; without recovery it is `nan+nanj`, and a recovery that
recomputes without the factor `INFINITY` gives `1+0j`. -/
theorem cmultd_box_witness :
    (cmultd ⟨F64.inf false, F64.qnan⟩ ⟨d1, d0⟩).re = F64.inf false := by decide +kernel

/-- `complex(1+2**-52, 1) * complex(1-2**-52, 1)` has real part `0.0`: `a*c` and `b*d` are
rounded before the subtraction (`FP_CONTRACT OFF` in `_Cmultd`); a fused `fma(a, c, -b*d)`
gives `-4.930380657631324e-32`. -/
theorem cmultd_unfused_witness :
    (cmultd ⟨onePlusUlp, d1⟩ ⟨oneMinus2Ulp, d1⟩).re = d0 := by decide +kernel

/-! ## Smith's algorithm and C11 Annex G.5.2 -/

/-- Comparisons see only the class, the sign of an infinity and the value of a double. -/
structure SameOrder (u u' : F64) : Prop where
  nan : u.isNaN = u'.isNaN
  inf : u.isInf = u'.isInf
  sign : u.isInf = true → u.sign = u'.sign
  val : u.toRat = u'.toRat

theorem ge_congr {u u' v v' : F64} (hu : SameOrder u u') (hv : SameOrder v v') :
    F64.ge u v = F64.ge u' v' := by
  obtain ⟨un, ui, us, ur⟩ := hu
  obtain ⟨vn, vi, vs, vr⟩ := hv
  unfold F64.ge F64.le F64.lt F64.eq
  rw [un, ui, ur, vn, vi, vr]
  cases hu' : u'.isInf <;> cases hv' : v'.isInf
  · simp
  · rw [vs (vi ▸ hv')]; simp
  · rw [us (ui ▸ hu')]; simp
  · rw [us (ui ▸ hu'), vs (vi ▸ hv')]

theorem toRat_nonfinite {x : F64} (h : x.isFinite = false) : x.toRat = 0 := by
  unfold F64.toRat; simp [h]

theorem absLt_cases (x : F64) : absLt x = x ∨ absLt x = x.neg := by
  unfold absLt; split
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem absLt_isNaN (x : F64) : (absLt x).isNaN = x.isNaN := by
  rcases absLt_cases x with h | h <;> rw [h]; rw [neg_isNaN]

theorem absLt_isInf (x : F64) : (absLt x).isInf = x.isInf := by
  rcases absLt_cases x with h | h <;> rw [h]; rw [neg_isInf]

theorem absLt_isZero (x : F64) : (absLt x).isZero = x.isZero := by
  rcases absLt_cases x with h | h <;> rw [h]; rw [neg_isZero]

/-- `b < 0 ? -b : b` and `fabs(b)` compare alike: they differ only on `-0.0` and on a NaN with
its sign bit set. -/
theorem absLt_sameOrder (x : F64) : SameOrder (absLt x) x.abs := by
  refine ⟨by rw [absLt_isNaN, MathInt.abs_isNaN], by rw [absLt_isInf, MathInt.abs_isInf],
    fun h => ?_, ?_⟩
  · have hi : x.isInf = true := by rw [← absLt_isInf]; exact h
    rw [absLt_inf hi, abs_inf_eq hi]
  · rw [MathInt.abs_toRat]
    rcases classify x with hf | hi | hn
    · exact (absLt_fin hf).2
    · have hxf : x.isFinite = false := by
        cases h : x.isFinite
        · rfl
        · rw [isInf_false_of_finite h] at hi; cases hi
      rw [absLt_inf hi, toRat_nonfinite (inf_isFinite false), toRat_nonfinite hxf]
      rfl
    · rw [absLt_nan hn, toRat_nonfinite (nan_not_finite hn)]
      rfl

theorem ge_absLt (x y : F64) : F64.ge (absLt x) (absLt y) = F64.ge x.abs y.abs :=
  ge_congr (absLt_sameOrder x) (absLt_sameOrder y)

theorem eq_d0_isZero (x : F64) : F64.eq x d0 = x.isZero := by
  cases h : x.isZero
  · exact eq_d0_of_nonzero_any h
  · exact eq_d0_of_zero h

theorem eq_absLt_d0 (x : F64) : F64.eq (absLt x) d0 = x.isZero := by
  rw [eq_d0_isZero, absLt_isZero]

/-- Smith's algorithm (CACM Algorithm 116, cited at complexobject.c:188-193) at binary64 with
C11 Annex G.5.2's recovery, and `EDOM` for a zero divisor: divide numerator and denominator
by the divisor part of larger magnitude (`fabs`), the real one on a tie; a zero divisor gives
`0` and `EDOM`; a NaN divisor part makes both comparisons false and the quotient `nan+nanj`.
When both parts of the quotient are NaN, an infinite dividend over a finite divisor gives the
boxed dividend times the divisor times infinity, and a finite dividend over a divisor with an
infinite part gives zeros signed by the boxed divisor (`_Cdivd`). The flag is `EDOM`. -/
def smithQuot (a b : C) : C × Bool :=
  let c := b.re
  let d := b.im
  let (r, edom) : C × Bool :=
    if F64.ge c.abs d.abs then
      if c.isZero then (⟨d0, d0⟩, true)
      else
        let t := F64.div d c
        let den := F64.add c (F64.mul d t)
        (⟨F64.div (F64.add a.re (F64.mul a.im t)) den,
          F64.div (F64.sub a.im (F64.mul a.re t)) den⟩, false)
    else if F64.ge d.abs c.abs then
      let t := F64.div c d
      let den := F64.add (F64.mul c t) d
      (⟨F64.div (F64.add (F64.mul a.re t) a.im) den,
        F64.div (F64.sub (F64.mul a.im t) a.re) den⟩, false)
    else (⟨F64.qnan, F64.qnan⟩, false)
  if r.re.isNaN && r.im.isNaN then
    if (a.re.isInf || a.im.isInf) && c.isFinite && d.isFinite then
      let x := boxPart a.re
      let y := boxPart a.im
      (⟨F64.mul (F64.inf false) (F64.add (F64.mul x c) (F64.mul y d)),
        F64.mul (F64.inf false) (F64.sub (F64.mul y c) (F64.mul x d))⟩, edom)
    else if (c.isInf || d.isInf) && a.re.isFinite && a.im.isFinite then
      let x := boxPart c
      let y := boxPart d
      (⟨F64.mul d0 (F64.add (F64.mul a.re x) (F64.mul a.im y)),
        F64.mul d0 (F64.sub (F64.mul a.im x) (F64.mul a.re y))⟩, edom)
    else (r, edom)
  else (r, edom)

theorem quot_eq_smith (a b : C) : _Py_c_quot a b = smithQuot a b := by
  simp only [_Py_c_quot, smithQuot, ge_absLt, eq_absLt_d0, absLt_isInf, boxPart_eq]

/-- `_Py_c_quot`, complexobject.c:170-246, for every dividend and divisor: `EDOM` and the
quotient of `smithQuot`, up to the choice of NaN. -/
def ComplexQuotWhole : Prop :=
  ∀ a b : C, (_Py_c_quot a b).2 = (smithQuot a b).2 ∧ CSame (_Py_c_quot a b).1 (smithQuot a b).1

theorem complexQuotWhole_proven : ComplexQuotWhole := fun a b => by
  rw [quot_eq_smith]; exact ⟨rfl, cSame_of_eq rfl⟩

/-- `complex(1, 1) / complex(1e200, 1e200)` is `1e-200+0j`; the textbook formula of the
comment at :172-186 squares the divisor, overflows, and gives `0j`. -/
theorem smith_scale_witness : smithQuot ⟨d1, d1⟩ ⟨e200, e200⟩ = (⟨em200, d0⟩, false) := by
  decide +kernel

/-- `complex(inf, nan) / complex(1, 0)` is `inf+nanj` by the first recovery (:227-234); without
it, `nan+nanj`. `complex(1, 1) / complex(inf, nan)` is `0j` by the second (:235-242), reached
from the NaN branch (:219-222); without it, `nan+nanj`. -/
theorem smith_recovery_witness :
    (smithQuot ⟨F64.inf false, F64.qnan⟩ ⟨d1, d0⟩).1.re = F64.inf false ∧
    smithQuot ⟨d1, d1⟩ ⟨F64.inf false, F64.qnan⟩ = (⟨d0, d0⟩, false) := by decide +kernel

/-- `complex(1, 1) / complex(0.0, -0.0)` sets `EDOM` with `0j` (:200-203); IEEE division would
give infinities. -/
theorem smith_zero_witness : smithQuot ⟨d1, d1⟩ ⟨d0, F64.zero true⟩ = (⟨d0, d0⟩, true) := by
  decide +kernel

/-- Smith's algorithm for a real dividend `a`, as `_Py_rc_quot` writes it: the formulas of
`smithQuot` with the dividend's imaginary part left out (`a / den` and `(-a * t) / den`, not
`(a + 0 * t) / den` and `(0 - a * t) / den`), and only the second recovery, for a finite `a`. -/
def smithRcQuot (a : F64) (b : C) : C × Bool :=
  let c := b.re
  let d := b.im
  let (r, edom) : C × Bool :=
    if F64.ge c.abs d.abs then
      if c.isZero then (⟨d0, d0⟩, true)
      else
        let t := F64.div d c
        let den := F64.add c (F64.mul d t)
        (⟨F64.div a den, F64.div (F64.mul a.neg t) den⟩, false)
    else if F64.ge d.abs c.abs then
      let t := F64.div c d
      let den := F64.add (F64.mul c t) d
      (⟨F64.div (F64.mul a t) den, F64.div a.neg den⟩, false)
    else (⟨F64.qnan, F64.qnan⟩, false)
  if r.re.isNaN && r.im.isNaN && a.isFinite && (c.isInf || d.isInf) then
    (⟨F64.mul d0 (F64.mul a (boxPart c)), F64.mul d0 (F64.mul a.neg (boxPart d))⟩, edom)
  else (r, edom)

theorem rcQuot_eq_smith (a : F64) (b : C) : _Py_rc_quot a b = smithRcQuot a b := by
  simp only [_Py_rc_quot, smithRcQuot, ge_absLt, eq_absLt_d0, absLt_isInf, boxPart_eq]

/-- `_Py_rc_quot`, complexobject.c:265-304, for every float and complex: `EDOM` and the
quotient of `smithRcQuot`, up to the choice of NaN. -/
def ComplexRcQuotWhole : Prop :=
  ∀ (a : F64) (b : C),
    (_Py_rc_quot a b).2 = (smithRcQuot a b).2 ∧ CSame (_Py_rc_quot a b).1 (smithRcQuot a b).1

theorem complexRcQuotWhole_proven : ComplexRcQuotWhole := fun a b => by
  rw [rcQuot_eq_smith]; exact ⟨rfl, cSame_of_eq rfl⟩

/-- `1.0 / complex(1e200, 1e200)` is `5e-201-5e-201j`; the textbook formula gives `0j`. -/
theorem smithRc_scale_witness :
    smithRcQuot d1 ⟨e200, e200⟩ = (⟨five_em201, five_em201.neg⟩, false) := by decide +kernel

/-- `-0.0 / complex(1, 0)` is `complex(-0.0, 0.0)`, where `complex(-0.0, 0.0) / complex(1, 0)`
through `_Py_c_quot` is `0j`, so the real-dividend formulas are not `_Py_c_quot` with a zero
imaginary part. `1.0 / complex(inf, nan)` is `complex(0.0, -0.0)` by the recovery of
:294-301 (without it, `nan+nanj`), and `1.0 / 0j` sets `EDOM`. -/
theorem smithRc_twin_recovery_witness :
    smithRcQuot (F64.zero true) ⟨d1, d0⟩ = (⟨F64.zero true, d0⟩, false) ∧
    smithQuot ⟨F64.zero true, d0⟩ ⟨d1, d0⟩ = (⟨d0, d0⟩, false) ∧
    smithRcQuot d1 ⟨F64.inf false, F64.qnan⟩ = (⟨d0, F64.zero true⟩, false) ∧
    smithRcQuot d1 ⟨d0, d0⟩ = (⟨d0, d0⟩, true) := by decide +kernel

end PyLean.Binary64
