import PyLean.MathInt.CmathLaw

/-! The laws themselves: what Python gets for a complex number z, y being the result of the call. An iff for each says that this is what the body gives, so that a law leaves one result. -/

namespace PyLean.MathInt.Cm

open PyLean PyLean.Binary64 PyLean.Binary64.F64

local infixl:65 " +. " => F64.add
local infixl:65 " -. " => F64.sub
local infixl:70 " *. " => F64.mul
local infixl:70 " /. " => F64.div

def domain : PyExc := .valueError "math domain error"
def range : PyExc := .overflowError "math range error"

/-! ## sqrt -/
/-- s for |x| and |y|: both parts are scaled by 2^53 when they are below 2^-1022, and the root by 2^-27; else by 1/8 and 2. -/
def Root (L : CLib) (ax ay s : F64) : Prop :=
  (F64.lt ax kMin = true ∧ F64.lt ay kMin = true → s = F64.ldexp (F64.sqrt (F64.ldexp ax 53 +. (L.hypot (F64.ldexp ax 53) (F64.ldexp ay 53)).1)) (-27)) ∧
  (¬(F64.lt ax kMin = true ∧ F64.lt ay kMin = true) → s = k2 *. F64.sqrt (ax /. k8 +. (L.hypot (ax /. k8) (ay /. k8)).1))
def SqrtAt (L : CLib) (z : C) (y : Py C) : Prop :=
  (fin z = false → y = .ok (sqrtRule (kind z.re) (kind z.im))) ∧
  (fin z = true → (z.re.isZero = true ∧ z.im.isZero = true → y = .ok ⟨k0, z.im⟩) ∧ (¬(z.re.isZero = true ∧ z.im.isZero = true) → ∀ s, Root L (abs z.re) (abs z.im) s →
    (F64.le k0 z.re = true → y = .ok ⟨s, F64.copysign (abs z.im /. (k2 *. s)) z.im⟩) ∧ (¬F64.le k0 z.re = true → y = .ok ⟨abs z.im /. (k2 *. s), F64.copysign s z.im⟩)))

/-! ## acos, acosh, asinh, asin -/
/-- `log(hypot(x/2, y/2)) + 2 log 2`, the logarithm of |z| without an overflow -/
def logOf (L : CLib) (z : C) : F64 := (L.log (L.hypot (z.re /. k2) (z.im /. k2)).1).1 +. k2 *. kLn2
/-- One of the parts is larger than a quarter of the largest double. -/
def Huge (z : C) : Prop := F64.lt kLarge (abs z.re) = true ∨ F64.lt kLarge (abs z.im) = true
def AcosAt (L : CLib) (z : C) (y : Py C) : Prop :=
  (fin z = false → y = .ok (acosRule (kind z.re) (kind z.im))) ∧
  (fin z = true → (Huge z → y = .ok ⟨(L.atan2 (abs z.im) z.re).1, neg (F64.copysign (logOf L z) z.im)⟩) ∧
    (¬Huge z → ∀ s t, SqrtAt L ⟨k1 -. z.re, neg z.im⟩ (.ok s) → SqrtAt L ⟨k1 +. z.re, z.im⟩ (.ok t) →
      y = .ok ⟨k2 *. (L.atan2 s.re t.re).1, (L.asinh (t.re *. s.im -. t.im *. s.re)).1⟩))
def AcoshAt (L : CLib) (z : C) (y : Py C) : Prop :=
  (fin z = false → y = .ok (acoshRule (kind z.re) (kind z.im))) ∧
  (fin z = true → (Huge z → y = .ok ⟨logOf L z, (L.atan2 z.im z.re).1⟩) ∧
    (¬Huge z → ∀ s t, SqrtAt L ⟨z.re -. k1, z.im⟩ (.ok s) → SqrtAt L ⟨z.re +. k1, z.im⟩ (.ok t) →
      y = .ok ⟨(L.asinh (s.re *. t.re +. s.im *. t.im)).1, k2 *. (L.atan2 s.im t.re).1⟩))
/-- For a huge z the sign of the real part is that of x; it is written in two ways, which differ in the sign of a NaN of the C library only. -/
def AsinhAt (L : CLib) (z : C) (y : Py C) : Prop :=
  (fin z = false → y = .ok (asinhRule (kind z.re) (kind z.im))) ∧
  (fin z = true → (Huge z → (F64.le k0 z.im = true → y = .ok ⟨F64.copysign (logOf L z) z.re, (L.atan2 z.im (abs z.re)).1⟩) ∧
      (¬F64.le k0 z.im = true → y = .ok ⟨neg (F64.copysign (logOf L z) (neg z.re)), (L.atan2 z.im (abs z.re)).1⟩)) ∧
    (¬Huge z → ∀ s t, SqrtAt L ⟨k1 +. z.im, neg z.re⟩ (.ok s) → SqrtAt L ⟨k1 -. z.im, z.re⟩ (.ok t) →
      y = .ok ⟨(L.asinh (s.re *. t.im -. t.re *. s.im)).1, (L.atan2 z.im (s.re *. t.re -. s.im *. t.im)).1⟩))
/-- `-i f(iz)`: f gets -y and x, an exception goes on, and of the answer (a, b) this is (b, -a). -/
def Turned (F : C → Py C → Prop) (z : C) (y : Py C) : Prop := ∀ r, F ⟨neg z.im, z.re⟩ r → (∀ e, r = .error e → y = .error e) ∧ ∀ a b, r = .ok ⟨a, b⟩ → y = .ok ⟨b, neg a⟩

/-! ## atanh -/
/-- `log1p`, which is not asked for a zero -/
def Log1p (L : CLib) (x v : F64) : Prop := (x.isZero = true → v = x) ∧ (¬x.isZero = true → v = (L.log1p x).1)
/-- A z with x >= 0: beyond the root of kLarge 1/z and pi/2; at 1 +- 0i an error; at 1 +- yi with a y below 2^-511 the logarithm of sqrt(y)/sqrt(|y + 2i|); else the formula with log1p. -/
def AtanhRight (L : CLib) (z : C) (y : Py C) : Prop :=
  let ay := abs z.im
  let Far : Prop := F64.lt kRootLarge z.re = true ∨ F64.lt kRootLarge ay = true
  let Near : Prop := F64.eq z.re k1 = true ∧ F64.lt ay kRootMin = true
  (Far → ∀ h, h = (L.hypot (z.re /. k2) (z.im /. k2)).1 → y = .ok ⟨z.re /. k4 /. h /. h, F64.copysign kPi2 z.im⟩) ∧
  (¬Far → Near → (ay.isZero = true → y = .error domain) ∧
    (¬ay.isZero = true → y = .ok ⟨neg (L.log (F64.sqrt ay /. F64.sqrt (L.hypot ay k2).1)).1, F64.copysign ((L.atan2 k2 (neg ay)).1 /. k2) z.im⟩)) ∧
  (¬Far → ¬Near → ∀ m v, m = k1 -. z.re → Log1p L (k4 *. z.re /. (m *. m +. ay *. ay)) v →
    y = .ok ⟨v /. k4, neg (L.atan2 (neg k2 *. z.im) (m *. (k1 +. z.re) -. ay *. ay)).1 /. k2⟩)
/-- For x < 0 it is -atanh(-z). -/
def AtanhAt (L : CLib) (z : C) (y : Py C) : Prop :=
  (fin z = false → y = .ok (atanhRule (kind z.re) (kind z.im))) ∧
  (fin z = true → (¬F64.lt z.re k0 = true → AtanhRight L z y) ∧
    (F64.lt z.re k0 = true → ∀ r, AtanhRight L ⟨neg z.re, neg z.im⟩ r → (∀ e, r = .error e → y = .error e) ∧ ∀ a b, r = .ok ⟨a, b⟩ → y = .ok ⟨neg a, neg b⟩))

/-! ## cosh, sinh, exp, tanh -/
/-- A result with an infinite part is an OverflowError. -/
def Ranged (y : Py C) (r : C) : Prop := (r.re.isInf = true ∨ r.im.isInf = true → y = .error range) ∧ (¬(r.re.isInf = true ∨ r.im.isInf = true) → y = .ok r)
/-- What is special when a part of z is not finite: y infinite is a domain error where Dom holds; an infinite x with a finite y that is not 0 has the value v; all else follows the rule. -/
def NotFinite (rule : Kind → Kind → C) (Dom : Prop) (v : C) (z : C) (y : Py C) : Prop :=
  (z.im.isInf = true ∧ Dom → y = .error domain) ∧ (¬(z.im.isInf = true ∧ Dom) →
    (z.re.isInf = true ∧ z.im.isFinite = true ∧ z.im.isZero = false → y = .ok v) ∧ (¬(z.re.isInf = true ∧ z.im.isFinite = true ∧ z.im.isZero = false) → y = .ok (rule (kind z.re) (kind z.im))))
/-- x is beyond the logarithm of kLarge, as the C library gives it. -/
def Steep (L : CLib) (x : F64) : Prop := F64.lt (L.log kLarge).1 x = true
/-- x without 1 at the side of 0 -/
def nearer (x : F64) : F64 := x -. F64.copysign k1 x
def CoshAt (L : CLib) (z : C) (y : Py C) : Prop :=
  let c := (L.cos z.im).1
  let s := (L.sin z.im).1
  (fin z = false → NotFinite coshRule (z.re.isNaN = false) ⟨F64.copysign kInf c, if F64.lt k0 z.re = true then F64.copysign kInf s else neg (F64.copysign kInf s)⟩ z y) ∧
  (fin z = true → (Steep L (abs z.re) → Ranged y ⟨c *. (L.cosh (nearer z.re)).1 *. kE, s *. (L.sinh (nearer z.re)).1 *. kE⟩) ∧ (¬Steep L (abs z.re) → Ranged y ⟨c *. (L.cosh z.re).1, s *. (L.sinh z.re).1⟩))
def SinhAt (L : CLib) (z : C) (y : Py C) : Prop :=
  let c := (L.cos z.im).1
  let s := (L.sin z.im).1
  (fin z = false → NotFinite sinhRule (z.re.isNaN = false) ⟨if F64.lt k0 z.re = true then F64.copysign kInf c else neg (F64.copysign kInf c), F64.copysign kInf s⟩ z y) ∧
  (fin z = true → (Steep L (abs z.re) → Ranged y ⟨c *. (L.sinh (nearer z.re)).1 *. kE, s *. (L.cosh (nearer z.re)).1 *. kE⟩) ∧ (¬Steep L (abs z.re) → Ranged y ⟨c *. (L.sinh z.re).1, s *. (L.cosh z.re).1⟩))
def ExpAt (L : CLib) (z : C) (y : Py C) : Prop :=
  let c := (L.cos z.im).1
  let s := (L.sin z.im).1
  (fin z = false → NotFinite expRule (z.re.isNaN = false ∧ ¬(z.re.isInf = true ∧ z.re.sign = true)) (if F64.lt k0 z.re = true then ⟨F64.copysign kInf c, F64.copysign kInf s⟩ else ⟨F64.copysign k0 c, F64.copysign k0 s⟩) z y) ∧
  (fin z = true → (Steep L z.re → ∀ l, l = (L.exp (z.re -. k1)).1 → Ranged y ⟨l *. c *. kE, l *. s *. kE⟩) ∧ (¬Steep L z.re → ∀ l, l = (L.exp z.re).1 → Ranged y ⟨l *. c, l *. s⟩))
def TanhAt (L : CLib) (z : C) (y : Py C) : Prop :=
  let c := (L.cos z.im).1
  let s := (L.sin z.im).1
  (fin z = false → NotFinite tanhRule (z.re.isFinite = true) ⟨if F64.lt k0 z.re = true then k1 else neg k1, F64.copysign k0 (k2 *. s *. c)⟩ z y) ∧
  (fin z = true → (Steep L (abs z.re) → y = .ok ⟨F64.copysign k1 z.re, k4 *. s *. c *. (L.exp (neg k2 *. abs z.re)).1⟩) ∧
    (¬Steep L (abs z.re) → ∀ tx ty cx d, tx = (L.tanh z.re).1 → ty = (L.tan z.im).1 → cx = k1 /. (L.cosh z.re).1 → d = k1 +. tx *. ty *. (tx *. ty) →
      y = .ok ⟨tx *. (k1 +. ty *. ty) /. d, ty /. d *. cx *. cx⟩))

/-! ## log -/
/-- The real part of the logarithm of a finite z that is not 0, for |x| and |y|: halves for a large part, both scaled by 2^53 when they are below 2^-1022, log1p of |z|^2 - 1 for a |z| from 0.71 to 1.73, else log of |z|. -/
def LogAbs (L : CLib) (ax ay v : F64) : Prop :=
  let Big : Prop := F64.lt kLarge ax = true ∨ F64.lt kLarge ay = true
  let Tiny : Prop := F64.lt ax kMin = true ∧ F64.lt ay kMin = true
  let h := (L.hypot ax ay).1
  let Unit : Prop := F64.le kLow h = true ∧ F64.le h kHigh = true
  (Big → v = (L.log (L.hypot (ax /. k2) (ay /. k2)).1).1 +. kLn2) ∧
  (¬Big → Tiny → v = (L.log (L.hypot (F64.ldexp ax 53) (F64.ldexp ay 53)).1).1 -. k53 *. kLn2) ∧
  (¬Big → ¬Tiny → (Unit → ∀ a b l, (F64.lt ay ax = true → a = ax ∧ b = ay) → (¬F64.lt ay ax = true → a = ay ∧ b = ax) → Log1p L ((a -. k1) *. (a +. k1) +. b *. b) l → v = l /. k2) ∧ (¬Unit → v = (L.log h).1))
/-- r is the natural logarithm of z, and e says whether z is 0, where the real part is -inf. -/
def LogOf (L : CLib) (z : C) (r : C) (e : Bool) : Prop :=
  (fin z = false → r = logRule (kind z.re) (kind z.im) ∧ e = false) ∧
  (fin z = true → (z.re.isZero = true ∧ z.im.isZero = true → r = ⟨neg kInf, (L.atan2 z.im z.re).1⟩ ∧ e = true) ∧
    (¬(z.re.isZero = true ∧ z.im.isZero = true) → ∀ v, LogAbs L (abs z.re) (abs z.im) v → r = ⟨v, (L.atan2 z.im z.re).1⟩ ∧ e = false))
def Log10At (L : CLib) (z : C) (y : Py C) : Prop := ∀ r e, LogOf L z r e → (e = true → y = .error domain) ∧ (e = false → y = .ok ⟨r.re /. kLn10, r.im /. kLn10⟩)
/-- Without a base the logarithm, and an error for 0. With one the quotient of the two logarithms, and an error when the base is 0 or its logarithm is 0; whether z itself is 0 does not count then. -/
def LogAt (L : CLib) (z : C) (base : Option (Py C)) (y : Py C) : Prop := ∀ r e, LogOf L z r e →
  (base = none → (e = true → y = .error domain) ∧ (e = false → y = .ok r)) ∧
  (∀ x, base = some (.error x) → y = .error x) ∧
  ∀ b, base = some (.ok b) → ∀ q f, LogOf L b q f → (f = true ∨ (q.re.isZero = true ∧ q.im.isZero = true) → y = .error domain) ∧ (¬(f = true ∨ (q.re.isZero = true ∧ q.im.isZero = true)) → y = .ok (_Py_c_quot r q).1)

/-! ## rect -/
def RectAt (L : RectLibm) (r p : F64) (y : Py C) : Prop :=
  (fin ⟨r, p⟩ = false → NotFinite rectRule (r.isNaN = false ∧ r.isZero = false) (if F64.lt k0 r = true then ⟨F64.copysign kInf (L.cos p), F64.copysign kInf (L.sin p)⟩ else ⟨neg (F64.copysign kInf (L.cos p)), neg (F64.copysign kInf (L.sin p))⟩) ⟨r, p⟩ y) ∧
  (fin ⟨r, p⟩ = true → (p.isZero = true → y = .ok ⟨r, r *. p⟩) ∧ (¬p.isZero = true → y = .ok ⟨r *. L.cos p, r *. L.sin p⟩))
end PyLean.MathInt.Cm
