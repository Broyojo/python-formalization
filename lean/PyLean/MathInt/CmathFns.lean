import PyLean.MathInt.CmathModel

/-!
# `Modules/cmathmodule.c`: the functions with special-value tables

CPython 3.15.2. `errno` is a state, because `sqrt` leaves it alone for a zero and `log` looks at it.
The transcendental functions of the C library, `atan2` and `hypot` are parameters: a result and the
`errno` that the call leaves. `fabs`, `copysign`, `sqrt` and `ldexp` are the exact `F64` operations,
as IEEE 754 and C99 Annex F pin them, and each `+ - * /` is rounded to double (no fused operations).
-/

namespace PyLean.MathInt.Cm

open PyLean PyLean.Binary64 PyLean.Binary64.F64

/-- The C library functions of the file. -/
structure CLib where
  cos : CFun1
  sin : CFun1
  tan : CFun1
  cosh : CFun1
  sinh : CFun1
  tanh : CFun1
  exp : CFun1
  log : CFun1
  log1p : CFun1
  asinh : CFun1
  atan2 : CFun2
  hypot : CFun2

/-- C code: `errno` before gives a value and `errno` after. -/
def E (α : Type) := Errno → α × Errno
instance : Monad E where
  pure a := fun e => (a, e)
  bind m k := fun e => k (m e).1 (m e).2
def setErrno (n : Errno) : E Unit := fun _ => ((), n)
def call1 (f : CFun1) (x : F64) : E F64 := fun e => ((f x).1, e.after (f x).2)
def call2 (f : CFun2) (x y : F64) : E F64 := fun e => ((f x y).1, e.after (f x y).2)

/-! ## Constants (:57-90, :149-155) -/
/-- `M_LN2` (:57) -/
def ln2 : F64 := decLit 6931471805599453094 19
/-- `CM_LARGE_DOUBLE`, `DBL_MAX/4.` (:70) -/
def large : F64 := F64.div F64.maxFinite (F64.ofInt 4)
/-- `CM_SQRT_LARGE_DOUBLE` (:71) -/
def sqrtLarge : F64 := F64.sqrt large
/-- `DBL_MIN` -/
def dblMin : F64 := F64.ofBits 0x0010000000000000
/-- `CM_SQRT_DBL_MIN` (:73) -/
def sqrtMin : F64 := F64.sqrt dblMin
/-- `CM_SCALE_UP`, `2*(DBL_MANT_DIG/2) + 1` (:84) -/
def scaleUp : Int := 2 * (53 / 2) + 1
/-- `CM_SCALE_DOWN`, `(-(CM_SCALE_UP+1)/2)` (:88): C divides towards 0 -/
def scaleDown : Int := Int.tdiv (-(scaleUp + 1)) 2
def lit (n : Int) : F64 := F64.ofInt n
def P : F64 := cPi
/-- `0.25*Py_MATH_PI` and so on (:150-152); in a table each stands alone, so the product is what counts -/
def P14 : F64 := F64.mul (decLit 25 2) cPi
def P12 : F64 := F64.mul cHalf cPi
def P34 : F64 := F64.mul (decLit 75 2) cPi
/-- infinity, the NaN, the placeholder, and the zeros -/
def I : F64 := cInf
def mI : F64 := F64.neg cInf
def N : F64 := cN
def U : C := ⟨cU, cU⟩
def Z : F64 := c0
def mZ : F64 := cNZ
def O : F64 := c1
def mO : F64 := F64.neg c1

/-! ## The tables -/
/-- `acos_special_values` (:166-174) -/
def acosTable : List (List C) := [
  [⟨P34, I⟩, ⟨P, I⟩, ⟨P, I⟩, ⟨P, mI⟩, ⟨P, mI⟩, ⟨P34, mI⟩, ⟨N, I⟩],
  [⟨P12, I⟩, U, U, U, U, ⟨P12, mI⟩, ⟨N, N⟩],
  [⟨P12, I⟩, U, ⟨P12, Z⟩, ⟨P12, mZ⟩, U, ⟨P12, mI⟩, ⟨P12, N⟩],
  [⟨P12, I⟩, U, ⟨P12, Z⟩, ⟨P12, mZ⟩, U, ⟨P12, mI⟩, ⟨P12, N⟩],
  [⟨P12, I⟩, U, U, U, U, ⟨P12, mI⟩, ⟨N, N⟩],
  [⟨P14, I⟩, ⟨Z, I⟩, ⟨Z, I⟩, ⟨Z, mI⟩, ⟨Z, mI⟩, ⟨P14, mI⟩, ⟨N, I⟩],
  [⟨N, I⟩, ⟨N, N⟩, ⟨N, N⟩, ⟨N, N⟩, ⟨N, N⟩, ⟨N, mI⟩, ⟨N, N⟩]]
/-- `acosh_special_values` (:212-220) -/
def acoshTable : List (List C) := [
  [⟨I, neg P34⟩, ⟨I, neg P⟩, ⟨I, neg P⟩, ⟨I, P⟩, ⟨I, P⟩, ⟨I, P34⟩, ⟨I, N⟩],
  [⟨I, neg P12⟩, U, U, U, U, ⟨I, P12⟩, ⟨N, N⟩],
  [⟨I, neg P12⟩, U, ⟨Z, neg P12⟩, ⟨Z, P12⟩, U, ⟨I, P12⟩, ⟨N, P12⟩],
  [⟨I, neg P12⟩, U, ⟨Z, neg P12⟩, ⟨Z, P12⟩, U, ⟨I, P12⟩, ⟨N, P12⟩],
  [⟨I, neg P12⟩, U, U, U, U, ⟨I, P12⟩, ⟨N, N⟩],
  [⟨I, neg P14⟩, ⟨I, mZ⟩, ⟨I, mZ⟩, ⟨I, Z⟩, ⟨I, Z⟩, ⟨I, P14⟩, ⟨I, N⟩],
  [⟨I, N⟩, ⟨N, N⟩, ⟨N, N⟩, ⟨N, N⟩, ⟨N, N⟩, ⟨I, N⟩, ⟨N, N⟩]]
/-- `asinh_special_values` (:275-283) -/
def asinhTable : List (List C) := [
  [⟨mI, neg P14⟩, ⟨mI, mZ⟩, ⟨mI, mZ⟩, ⟨mI, Z⟩, ⟨mI, Z⟩, ⟨mI, P14⟩, ⟨mI, N⟩],
  [⟨mI, neg P12⟩, U, U, U, U, ⟨mI, P12⟩, ⟨N, N⟩],
  [⟨mI, neg P12⟩, U, ⟨mZ, mZ⟩, ⟨mZ, Z⟩, U, ⟨mI, P12⟩, ⟨N, N⟩],
  [⟨I, neg P12⟩, U, ⟨Z, mZ⟩, ⟨Z, Z⟩, U, ⟨I, P12⟩, ⟨N, N⟩],
  [⟨I, neg P12⟩, U, U, U, U, ⟨I, P12⟩, ⟨N, N⟩],
  [⟨I, neg P14⟩, ⟨I, mZ⟩, ⟨I, mZ⟩, ⟨I, Z⟩, ⟨I, Z⟩, ⟨I, P14⟩, ⟨I, N⟩],
  [⟨I, N⟩, ⟨N, N⟩, ⟨N, mZ⟩, ⟨N, Z⟩, ⟨N, N⟩, ⟨I, N⟩, ⟨N, N⟩]]
/-- `atanh_special_values` (:344-352) -/
def atanhTable : List (List C) := [
  [⟨mZ, neg P12⟩, ⟨mZ, neg P12⟩, ⟨mZ, neg P12⟩, ⟨mZ, P12⟩, ⟨mZ, P12⟩, ⟨mZ, P12⟩, ⟨mZ, N⟩],
  [⟨mZ, neg P12⟩, U, U, U, U, ⟨mZ, P12⟩, ⟨N, N⟩],
  [⟨mZ, neg P12⟩, U, ⟨mZ, mZ⟩, ⟨mZ, Z⟩, U, ⟨mZ, P12⟩, ⟨mZ, N⟩],
  [⟨Z, neg P12⟩, U, ⟨Z, mZ⟩, ⟨Z, Z⟩, U, ⟨Z, P12⟩, ⟨Z, N⟩],
  [⟨Z, neg P12⟩, U, U, U, U, ⟨Z, P12⟩, ⟨N, N⟩],
  [⟨Z, neg P12⟩, ⟨Z, neg P12⟩, ⟨Z, neg P12⟩, ⟨Z, P12⟩, ⟨Z, P12⟩, ⟨Z, P12⟩, ⟨Z, N⟩],
  [⟨Z, neg P12⟩, ⟨N, N⟩, ⟨N, N⟩, ⟨N, N⟩, ⟨N, N⟩, ⟨Z, P12⟩, ⟨N, N⟩]]
/-- `cosh_special_values` (:425-433) -/
def coshTable : List (List C) := [
  [⟨I, N⟩, U, ⟨I, Z⟩, ⟨I, mZ⟩, U, ⟨I, N⟩, ⟨I, N⟩],
  [⟨N, N⟩, U, U, U, U, ⟨N, N⟩, ⟨N, N⟩],
  [⟨N, Z⟩, U, ⟨O, Z⟩, ⟨O, mZ⟩, U, ⟨N, Z⟩, ⟨N, Z⟩],
  [⟨N, Z⟩, U, ⟨O, mZ⟩, ⟨O, Z⟩, U, ⟨N, Z⟩, ⟨N, Z⟩],
  [⟨N, N⟩, U, U, U, U, ⟨N, N⟩, ⟨N, N⟩],
  [⟨I, N⟩, U, ⟨I, mZ⟩, ⟨I, Z⟩, U, ⟨I, N⟩, ⟨I, N⟩],
  [⟨N, N⟩, ⟨N, N⟩, ⟨N, Z⟩, ⟨N, Z⟩, ⟨N, N⟩, ⟨N, N⟩, ⟨N, N⟩]]
/-- `exp_special_values` (:495-503) -/
def expTable : List (List C) := [
  [⟨Z, Z⟩, U, ⟨Z, mZ⟩, ⟨Z, Z⟩, U, ⟨Z, Z⟩, ⟨Z, Z⟩],
  [⟨N, N⟩, U, U, U, U, ⟨N, N⟩, ⟨N, N⟩],
  [⟨N, N⟩, U, ⟨O, mZ⟩, ⟨O, Z⟩, U, ⟨N, N⟩, ⟨N, N⟩],
  [⟨N, N⟩, U, ⟨O, mZ⟩, ⟨O, Z⟩, U, ⟨N, N⟩, ⟨N, N⟩],
  [⟨N, N⟩, U, U, U, U, ⟨N, N⟩, ⟨N, N⟩],
  [⟨I, N⟩, U, ⟨I, mZ⟩, ⟨I, Z⟩, U, ⟨I, N⟩, ⟨I, N⟩],
  [⟨N, N⟩, ⟨N, N⟩, ⟨N, mZ⟩, ⟨N, Z⟩, ⟨N, N⟩, ⟨N, N⟩, ⟨N, N⟩]]
/-- `log_special_values` (:562-570) -/
def logTable : List (List C) := [
  [⟨I, neg P34⟩, ⟨I, neg P⟩, ⟨I, neg P⟩, ⟨I, P⟩, ⟨I, P⟩, ⟨I, P34⟩, ⟨I, N⟩],
  [⟨I, neg P12⟩, U, U, U, U, ⟨I, P12⟩, ⟨N, N⟩],
  [⟨I, neg P12⟩, U, ⟨mI, neg P⟩, ⟨mI, P⟩, U, ⟨I, P12⟩, ⟨N, N⟩],
  [⟨I, neg P12⟩, U, ⟨mI, mZ⟩, ⟨mI, Z⟩, U, ⟨I, P12⟩, ⟨N, N⟩],
  [⟨I, neg P12⟩, U, U, U, U, ⟨I, P12⟩, ⟨N, N⟩],
  [⟨I, neg P14⟩, ⟨I, mZ⟩, ⟨I, mZ⟩, ⟨I, Z⟩, ⟨I, Z⟩, ⟨I, P14⟩, ⟨I, N⟩],
  [⟨I, N⟩, ⟨N, N⟩, ⟨N, N⟩, ⟨N, N⟩, ⟨N, N⟩, ⟨I, N⟩, ⟨N, N⟩]]
/-- `sinh_special_values` (:686-694) -/
def sinhTable : List (List C) := [
  [⟨I, N⟩, U, ⟨mI, mZ⟩, ⟨mI, Z⟩, U, ⟨I, N⟩, ⟨I, N⟩],
  [⟨N, N⟩, U, U, U, U, ⟨N, N⟩, ⟨N, N⟩],
  [⟨Z, N⟩, U, ⟨mZ, mZ⟩, ⟨mZ, Z⟩, U, ⟨Z, N⟩, ⟨Z, N⟩],
  [⟨Z, N⟩, U, ⟨Z, mZ⟩, ⟨Z, Z⟩, U, ⟨Z, N⟩, ⟨Z, N⟩],
  [⟨N, N⟩, U, U, U, U, ⟨N, N⟩, ⟨N, N⟩],
  [⟨I, N⟩, U, ⟨I, mZ⟩, ⟨I, Z⟩, U, ⟨I, N⟩, ⟨I, N⟩],
  [⟨N, N⟩, ⟨N, N⟩, ⟨N, mZ⟩, ⟨N, Z⟩, ⟨N, N⟩, ⟨N, N⟩, ⟨N, N⟩]]
/-- `sqrt_special_values` (:753-761) -/
def sqrtTable : List (List C) := [
  [⟨I, mI⟩, ⟨Z, mI⟩, ⟨Z, mI⟩, ⟨Z, I⟩, ⟨Z, I⟩, ⟨I, I⟩, ⟨N, I⟩],
  [⟨I, mI⟩, U, U, U, U, ⟨I, I⟩, ⟨N, N⟩],
  [⟨I, mI⟩, U, ⟨Z, mZ⟩, ⟨Z, Z⟩, U, ⟨I, I⟩, ⟨N, N⟩],
  [⟨I, mI⟩, U, ⟨Z, mZ⟩, ⟨Z, Z⟩, U, ⟨I, I⟩, ⟨N, N⟩],
  [⟨I, mI⟩, U, U, U, U, ⟨I, I⟩, ⟨N, N⟩],
  [⟨I, mI⟩, ⟨I, mZ⟩, ⟨I, mZ⟩, ⟨I, Z⟩, ⟨I, Z⟩, ⟨I, I⟩, ⟨I, N⟩],
  [⟨I, mI⟩, ⟨N, N⟩, ⟨N, N⟩, ⟨N, N⟩, ⟨N, N⟩, ⟨I, I⟩, ⟨N, N⟩]]
/-- `tanh_special_values` (:860-868) -/
def tanhTable : List (List C) := [
  [⟨mO, Z⟩, U, ⟨mO, mZ⟩, ⟨mO, Z⟩, U, ⟨mO, Z⟩, ⟨mO, Z⟩],
  [⟨N, N⟩, U, U, U, U, ⟨N, N⟩, ⟨N, N⟩],
  [⟨mZ, N⟩, U, ⟨mZ, mZ⟩, ⟨mZ, Z⟩, U, ⟨mZ, N⟩, ⟨mZ, N⟩],
  [⟨Z, N⟩, U, ⟨Z, mZ⟩, ⟨Z, Z⟩, U, ⟨Z, N⟩, ⟨Z, N⟩],
  [⟨N, N⟩, U, U, U, U, ⟨N, N⟩, ⟨N, N⟩],
  [⟨O, Z⟩, U, ⟨O, mZ⟩, ⟨O, Z⟩, U, ⟨O, Z⟩, ⟨O, Z⟩],
  [⟨N, N⟩, ⟨N, N⟩, ⟨N, mZ⟩, ⟨N, Z⟩, ⟨N, N⟩, ⟨N, N⟩, ⟨N, N⟩]]

/-- `table[special_type(z.real)][special_type(z.imag)]` -/
def pick (t : List (List C)) (z : C) : C := tableAt t (special_type z.re) (special_type z.im)
def fin (z : C) : Bool := z.re.isFinite && z.im.isFinite
/-- `SPECIAL_VALUE(z, table)` in front of the rest of a function (:142-147) -/
def specialValue (t : List (List C)) (z : C) (rest : E C) : E C :=
  if (!z.re.isFinite || !z.im.isFinite) = true then do setErrno .zero; return pick t z else rest
/-- `fabs(z.real) > d || fabs(z.imag) > d` -/
def beyond (d : F64) (z : C) : Bool := F64.lt d (F64.abs z.re) || F64.lt d (F64.abs z.im)

/-! ## The functions -/
/-- `cmath_sqrt_impl` (:770-835). For a zero `errno` stays as it is. -/
def sqrt (L : CLib) (z : C) : E C := specialValue sqrtTable z <|
  if (isZeroC z.re && isZeroC z.im) = true then return ⟨c0, z.im⟩ else do
    let ax := F64.abs z.re
    let ay := F64.abs z.im
    let s ← (if (F64.lt ax dblMin && F64.lt ay dblMin) = true then do
        let ax := F64.ldexp ax scaleUp
        let h ← call2 L.hypot ax (F64.ldexp ay scaleUp)
        return F64.ldexp (F64.sqrt (F64.add ax h)) scaleDown
      else do
        let ax := F64.div ax (lit 8)
        let h ← call2 L.hypot ax (F64.div ay (lit 8))
        return F64.mul c2 (F64.sqrt (F64.add ax h)) : E F64)
    let d := F64.div ay (F64.mul c2 s)
    setErrno .zero
    if F64.ge z.re c0 = true then return ⟨s, F64.copysign d z.im⟩ else return ⟨d, F64.copysign s z.im⟩
/-- `log(hypot(z.real/2., z.imag/2.)) + M_LN2*2.` -/
def logBig (L : CLib) (z : C) : E F64 := do
  let h ← call2 L.hypot (F64.div z.re c2) (F64.div z.im c2)
  let l ← call1 L.log h
  return F64.add l (F64.mul ln2 c2)
/-- `cmath_acos_impl` (:185-209) -/
def acos (L : CLib) (z : C) : E C := specialValue acosTable z <| do
  let r ← (if beyond large z = true then do
      let re ← call2 L.atan2 (F64.abs z.im) z.re
      let l ← logBig L z
      return ⟨re, F64.neg (F64.copysign l z.im)⟩
    else do
      let s1 ← sqrt L ⟨F64.sub c1 z.re, F64.neg z.im⟩
      let s2 ← sqrt L ⟨F64.add c1 z.re, z.im⟩
      let a ← call2 L.atan2 s1.re s2.re
      let b ← call1 L.asinh (F64.sub (F64.mul s2.re s1.im) (F64.mul s2.im s1.re))
      return ⟨F64.mul c2 a, b⟩ : E C)
  setErrno .zero
  return r
/-- `cmath_acosh_impl` (:229-252) -/
def acosh (L : CLib) (z : C) : E C := specialValue acoshTable z <| do
  let r ← (if beyond large z = true then do
      let l ← logBig L z
      let im ← call2 L.atan2 z.im z.re
      return ⟨l, im⟩
    else do
      let s1 ← sqrt L ⟨F64.sub z.re c1, z.im⟩
      let s2 ← sqrt L ⟨F64.add z.re c1, z.im⟩
      let a ← call1 L.asinh (F64.add (F64.mul s1.re s2.re) (F64.mul s1.im s2.im))
      let b ← call2 L.atan2 s1.im s2.re
      return ⟨a, F64.mul c2 b⟩ : E C)
  setErrno .zero
  return r
/-- `cmath_asinh_impl` (:292-320) -/
def asinh (L : CLib) (z : C) : E C := specialValue asinhTable z <| do
  let r ← (if beyond large z = true then do
      let l ← logBig L z
      let re := if F64.ge z.im c0 = true then F64.copysign l z.re else F64.neg (F64.copysign l (F64.neg z.re))
      let im ← call2 L.atan2 z.im (F64.abs z.re)
      return ⟨re, im⟩
    else do
      let s1 ← sqrt L ⟨F64.add c1 z.im, F64.neg z.re⟩
      let s2 ← sqrt L ⟨F64.sub c1 z.im, z.re⟩
      let a ← call1 L.asinh (F64.sub (F64.mul s1.re s2.im) (F64.mul s2.re s1.im))
      let b ← call2 L.atan2 z.im (F64.sub (F64.mul s1.re s2.re) (F64.mul s1.im s2.im))
      return ⟨a, b⟩ : E C)
  setErrno .zero
  return r
/-- `m_log1p` (Modules/_math.h:7-23) -/
def m_log1p (L : CLib) (x : F64) : E F64 := if isZeroC x = true then return x else call1 L.log1p x
/-- `cmath_atanh_impl` (:361-402), where `self` is the call of itself -/
def atanhBody (self : C → E C) (L : CLib) (z : C) : E C := specialValue atanhTable z <|
  if F64.lt z.re c0 = true then do
    let r ← self (_Py_c_neg z)
    return _Py_c_neg r
  else
    let ay := F64.abs z.im
    if (F64.lt sqrtLarge z.re || F64.lt sqrtLarge ay) = true then do
      let h ← call2 L.hypot (F64.div z.re c2) (F64.div z.im c2)
      setErrno .zero
      return ⟨F64.div (F64.div (F64.div z.re (lit 4)) h) h, F64.copysign (F64.div cPi c2) z.im⟩
    else if (F64.eq z.re c1 && F64.lt ay sqrtMin) = true then
      if isZeroC ay = true then do setErrno .edom; return ⟨cInf, z.im⟩
      else do
        let h ← call2 L.hypot ay c2
        let l ← call1 L.log (F64.div (F64.sqrt ay) (F64.sqrt h))
        let a ← call2 L.atan2 c2 (F64.neg ay)
        setErrno .zero
        return ⟨F64.neg l, F64.copysign (F64.div a c2) z.im⟩
    else do
      let m := F64.sub c1 z.re
      let l ← m_log1p L (F64.div (F64.mul (lit 4) z.re) (F64.add (F64.mul m m) (F64.mul ay ay)))
      let a ← call2 L.atan2 (F64.mul (lit (-2)) z.im) (F64.sub (F64.mul m (F64.add c1 z.re)) (F64.mul ay ay))
      setErrno .zero
      return ⟨F64.div l (lit 4), F64.div (F64.neg a) c2⟩
/-- It calls itself once at most: -z.real is positive when z.real < 0. -/
def atanh (L : CLib) : C → E C := atanhBody (atanhBody (fun z => return z) L) L
/-- The values of cosh, sinh, exp, tanh for an infinite real part and a finite other part that is not 0 are those of `inf`, else those of the table; `dom` says when `errno` is `EDOM` -/
def hyperbolic (t : List (List C)) (z : C) (inf : E C) (dom : Bool) (rest : E C) : E C :=
  if (!z.re.isFinite || !z.im.isFinite) = true then do
    let r ← (if (z.re.isInf && z.im.isFinite && !isZeroC z.im) = true then inf else return pick t z : E C)
    if dom = true then setErrno .edom else setErrno .zero
    return r
  else rest
/-- `if (isinf(r.real) || isinf(r.imag)) errno = ERANGE; else errno = 0;` -/
def ranged (r : C) : E C := do
  if (r.re.isInf || r.im.isInf) = true then setErrno .erange else setErrno .zero
  return r
/-- `fabs(z.real) > CM_LOG_LARGE_DOUBLE`, or without the `fabs` for exp -/
def beyondLog (L : CLib) (x : F64) : E Bool := do
  let l ← call1 L.log large
  return F64.lt l x
/-- `cmath_cosh_impl` (:442-490) -/
def cosh (L : CLib) (z : C) : E C := hyperbolic coshTable z
  (do
    let c ← call1 L.cos z.im
    let s ← call1 L.sin z.im
    if F64.lt c0 z.re = true then return ⟨F64.copysign cInf c, F64.copysign cInf s⟩
    else return ⟨F64.copysign cInf c, F64.neg (F64.copysign cInf s)⟩)
  (z.im.isInf && !z.re.isNaN) <| do
  let big ← beyondLog L (F64.abs z.re)
  let c ← call1 L.cos z.im
  let s ← call1 L.sin z.im
  if big = true then do
    let x := F64.sub z.re (F64.copysign c1 z.re)
    let ch ← call1 L.cosh x
    let sh ← call1 L.sinh x
    ranged ⟨F64.mul (F64.mul c ch) cE, F64.mul (F64.mul s sh) cE⟩
  else do
    let ch ← call1 L.cosh z.re
    let sh ← call1 L.sinh z.re
    ranged ⟨F64.mul c ch, F64.mul s sh⟩
/-- `cmath_sinh_impl` (:703-750) -/
def sinh (L : CLib) (z : C) : E C := hyperbolic sinhTable z
  (do
    let c ← call1 L.cos z.im
    let s ← call1 L.sin z.im
    if F64.lt c0 z.re = true then return ⟨F64.copysign cInf c, F64.copysign cInf s⟩
    else return ⟨F64.neg (F64.copysign cInf c), F64.copysign cInf s⟩)
  (z.im.isInf && !z.re.isNaN) <| do
  let big ← beyondLog L (F64.abs z.re)
  let c ← call1 L.cos z.im
  let s ← call1 L.sin z.im
  if big = true then do
    let x := F64.sub z.re (F64.copysign c1 z.re)
    let sh ← call1 L.sinh x
    let ch ← call1 L.cosh x
    ranged ⟨F64.mul (F64.mul c sh) cE, F64.mul (F64.mul s ch) cE⟩
  else do
    let sh ← call1 L.sinh z.re
    let ch ← call1 L.cosh z.re
    ranged ⟨F64.mul c sh, F64.mul s ch⟩
/-- `cmath_exp_impl` (:512-560) -/
def exp (L : CLib) (z : C) : E C := hyperbolic expTable z
  (do
    let c ← call1 L.cos z.im
    let s ← call1 L.sin z.im
    if F64.lt c0 z.re = true then return ⟨F64.copysign cInf c, F64.copysign cInf s⟩
    else return ⟨F64.copysign c0 c, F64.copysign c0 s⟩)
  (z.im.isInf && (z.re.isFinite || (z.re.isInf && F64.lt c0 z.re))) <| do
  let big ← beyondLog L z.re
  if big = true then do
    let l ← call1 L.exp (F64.sub z.re c1)
    let c ← call1 L.cos z.im
    let s ← call1 L.sin z.im
    ranged ⟨F64.mul (F64.mul l c) cE, F64.mul (F64.mul l s) cE⟩
  else do
    let l ← call1 L.exp z.re
    let c ← call1 L.cos z.im
    let s ← call1 L.sin z.im
    ranged ⟨F64.mul l c, F64.mul l s⟩
/-- `cmath_tanh_impl` (:877-939) -/
def tanh (L : CLib) (z : C) : E C := hyperbolic tanhTable z
  (do
    let s ← call1 L.sin z.im
    let c ← call1 L.cos z.im
    let im := F64.copysign c0 (F64.mul (F64.mul c2 s) c)
    if F64.lt c0 z.re = true then return ⟨c1, im⟩ else return ⟨lit (-1), im⟩)
  (z.im.isInf && z.re.isFinite) <| do
  let big ← beyondLog L (F64.abs z.re)
  let r ← (if big = true then do
      let s ← call1 L.sin z.im
      let c ← call1 L.cos z.im
      let x ← call1 L.exp (F64.mul (lit (-2)) (F64.abs z.re))
      return ⟨F64.copysign c1 z.re, F64.mul (F64.mul (F64.mul (lit 4) s) c) x⟩
    else do
      let tx ← call1 L.tanh z.re
      let ty ← call1 L.tan z.im
      let ch ← call1 L.cosh z.re
      let cx := F64.div c1 ch
      let txty := F64.mul tx ty
      let denom := F64.add c1 (F64.mul txty txty)
      return ⟨F64.div (F64.mul tx (F64.add c1 (F64.mul ty ty))) denom, F64.mul (F64.mul (F64.div ty denom) cx) cx⟩ : E C)
  setErrno .zero
  return r
/-- `c_log` (:573-639) -/
def c_log (L : CLib) (z : C) : E C := specialValue logTable z <|
  let ax := F64.abs z.re
  let ay := F64.abs z.im
  let done (re : F64) : E C := do
    let im ← call2 L.atan2 z.im z.re
    setErrno .zero
    return ⟨re, im⟩
  if (F64.lt large ax || F64.lt large ay) = true then do
    let h ← call2 L.hypot (F64.div ax c2) (F64.div ay c2)
    let l ← call1 L.log h
    done (F64.add l ln2)
  else if (F64.lt ax dblMin && F64.lt ay dblMin) = true then
    if (F64.lt c0 ax || F64.lt c0 ay) = true then do
      let h ← call2 L.hypot (F64.ldexp ax 53) (F64.ldexp ay 53)
      let l ← call1 L.log h
      done (F64.sub l (F64.mul (lit 53) ln2))
    else do
      let im ← call2 L.atan2 z.im z.re
      setErrno .edom
      return ⟨F64.neg cInf, im⟩
  else do
    let h ← call2 L.hypot ax ay
    if (F64.le (decLit 71 2) h && F64.le h (decLit 173 2)) = true then do
      let am := if F64.lt ay ax = true then ax else ay
      let an := if F64.lt ay ax = true then ay else ax
      let l ← m_log1p L (F64.add (F64.mul (F64.sub am c1) (F64.add am c1)) (F64.mul an an))
      done (F64.div l c2)
    else do
      let l ← call1 L.log h
      done l
/-- `cmath_log10_impl` (:649-661); the divisions leave `errno` as it is -/
def log10 (L : CLib) (z : C) : E C := do let r ← c_log L z; return ⟨F64.div r.re cLN10, F64.div r.im cLN10⟩
/-- `cmath_cos_impl` (:412-421) and `cmath_sin_impl`, `cmath_tan_impl`, `cmath_asin_impl`, `cmath_atan_impl` (:671-682, :845-856, :261-272, :330-341) -/
def cos (L : CLib) (z : C) : E C := cosh L (mulI z)
def turned (f : C → E C) (z : C) : E C := do let s ← f (mulI z); return mulNegI s
def sin (L : CLib) : C → E C := turned (sinh L)
def tan (L : CLib) : C → E C := turned (tanh L)
def asin (L : CLib) : C → E C := turned (asinh L)
def atan (L : CLib) : C → E C := turned (atanh L)

/-! ## As Python calls them -/
/-- The generated function (clinic/cmathmodule.c.h): the argument is converted, its exception goes on; `errno = 0`; the implementation; then the return converter (:36-46). `before` is what the conversion leaves in `errno`. -/
def protect (f : C → E C) (before : Errno) (arg : Py C) : Py C := match arg with
  | .error x => .error x
  | .ok z => protectedRet ((do setErrno .zero; f z : E C) before).1 ((do setErrno .zero; f z : E C) before).2
/-- `cmath_log_impl` (:956-974). The base is converted after `c_log` of the first argument, and its conversion may leave any `errno`. -/
def log (L : CLib) (x : Py C) (base : Option (Py C × Errno)) : Py C := match x with
  | .error e => .error e
  | .ok x => match (do setErrno .zero; c_log L x : E C) .zero with
    | (lx, e1) => match base with
      | none => if e1 ≠ .zero then .error (cmath_math_error e1) else .ok lx
      | some (.error e, _) => .error e
      | some (.ok y, e2) => match c_log L y e2 with
        | (ly, e3) => match _Py_c_quot lx ly with
          | (q, zdiv) => let e := if zdiv = true then Errno.edom else e3
            if e ≠ .zero then .error (cmath_math_error e) else .ok q

/-! ## `cmath_exec` (:1265-1294) -/
inductive Added where | float (x : F64) | complex (z : C)
  deriving DecidableEq, Repr
/-- `PyModule_Add` for each in turn; it may fail, and then the ones behind it are not added. The list has the calls that were made, the failed one too. -/
def exec (add : String → Option PyExc) : List (String × Added) × Option PyExc := go
    [("pi", .float cPi), ("e", .float cE), ("tau", .float cTau), ("inf", .float cInf), ("infj", .complex ⟨c0, cInf⟩),
     ("nan", .float (F64.abs F64.qnan)), ("nanj", .complex ⟨c0, F64.abs F64.qnan⟩)] []
where
  go : List (String × Added) → List (String × Added) → List (String × Added) × Option PyExc
    | [], done => (done, none)
    | x :: l, done => match add x.1 with
      | some e => (done ++ [x], some e)
      | none => go l (done ++ [x])

end PyLean.MathInt.Cm
