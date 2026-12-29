import PyLean.MathInt.CmathFns
import PyLean.MathInt.CmathProps

/-!
# Laws of the functions of `Modules/cmathmodule.c` with special-value tables

A law says what the Python function gives for each argument. The constants are given by their bits,
the special values by rules on the signs and kinds of the two parts, not by the tables.
-/

namespace PyLean.MathInt.Cm

open PyLean PyLean.Binary64 PyLean.Binary64.F64

/-! ## Constants by their bits -/
/-- pi, e, log 2, log 10 -/
def kPi : F64 := ofBits 0x400921fb54442d18
def kE : F64 := ofBits 0x4005bf0a8b145769
def kLn2 : F64 := ofBits 0x3fe62e42fefa39ef
def kLn10 : F64 := ofBits 0x40026bb1bbb55516
/-- pi/2, pi/4, 3 pi/4 -/
def kPi2 : F64 := ofBits 0x3ff921fb54442d18
def kPi4 : F64 := ofBits 0x3fe921fb54442d18
def k3Pi4 : F64 := ofBits 0x4002d97c7f3321d2
/-- A quarter of the largest double, its root, 2^-1022 and its root 2^-511 -/
def kLarge : F64 := ofBits 0x7fcfffffffffffff
def kRootLarge : F64 := ofBits 0x5fdfffffffffffff
def kMin : F64 := ofBits 0x0010000000000000
def kRootMin : F64 := ofBits 0x2000000000000000
/-- Small whole numbers, 0.71 and 1.73 -/
def k1 : F64 := ofBits 0x3ff0000000000000
def k2 : F64 := ofBits 0x4000000000000000
def k4 : F64 := ofBits 0x4010000000000000
def k8 : F64 := ofBits 0x4020000000000000
def k53 : F64 := ofBits 0x404a800000000000
def kLow : F64 := ofBits 0x3fe6b851eb851eb8
def kHigh : F64 := ofBits 0x3ffbae147ae147ae
/-- 0.0, inf and the NaN -/
def k0 : F64 := zero false
def kInf : F64 := inf false
def kNaN : F64 := qnan

theorem consts : cPi = kPi ∧ cE = kE ∧ ln2 = kLn2 ∧ cLN10 = kLn10 ∧ large = kLarge ∧ sqrtLarge = kRootLarge ∧ dblMin = kMin ∧ sqrtMin = kRootMin ∧ c1 = k1 ∧ c2 = k2 ∧
    lit 4 = k4 ∧ lit 8 = k8 ∧ lit 53 = k53 ∧ lit (-1) = neg k1 ∧ lit (-2) = neg k2 ∧ decLit 71 2 = kLow ∧ decLit 173 2 = kHigh ∧ c0 = k0 ∧ cInf = kInf ∧ scaleUp = 53 ∧ scaleDown = -27 ∧
    F64.div kPi k2 = kPi2 ∧ F64.mul kLn2 k2 = F64.mul k2 kLn2 := by decide +kernel

/-! ## Special values -/
/-- What the tables ask about a number -/
structure Kind where
  nan : Bool
  inf : Bool
  zero : Bool
  neg : Bool
def kind (x : F64) : Kind := ⟨x.isNaN, x.isInf, x.isZero, x.sign⟩
/-- c, which is not negative, with the sign of x -/
def sg (c : F64) (x : Kind) : F64 := if x.neg = true then F64.neg c else c
/-- The angle of a point with an infinite part: 3 pi/4 and pi/4 in the corners, pi/2 for a finite x, pi and 0 for a finite y; the sign is that of y -/
def angle (x y : Kind) : F64 := sg (if x.inf = true then (if y.inf = true then (if x.neg = true then k3Pi4 else kPi4) else if x.neg = true then kPi else k0) else kPi2) y
def acosRule (x y : Kind) : C := ⟨
  if x.nan = true ∨ (y.nan = true ∧ x.zero = false) then kNaN else F64.abs (angle x { y with neg := false }),
  if y.nan = true then (if x.inf = true then kInf else kNaN) else if x.inf = true ∨ y.inf = true then F64.neg (sg kInf y) else kNaN⟩
def acoshRule (x y : Kind) : C := ⟨if x.inf = true ∨ y.inf = true then kInf else kNaN,
  if y.nan = true then (if x.zero = true then kPi2 else kNaN) else if x.nan = true then kNaN else angle x y⟩
def asinhRule (x y : Kind) : C := ⟨
  if x.inf = true ∨ y.inf = true then (if x.nan = true then kInf else sg kInf x) else kNaN,
  if y.nan = true then kNaN else if x.nan = true then (if y.zero = true then sg k0 y else kNaN) else
    if x.inf = true then (if y.inf = true then sg kPi4 y else sg k0 y) else sg kPi2 y⟩
def atanhRule (x y : Kind) : C := ⟨
  if x.nan = true then (if y.inf = true then k0 else kNaN) else if y.nan = true ∧ x.inf = false ∧ x.zero = false then kNaN else sg k0 x,
  if y.nan = true ∨ (x.nan = true ∧ y.inf = false) then kNaN else sg kPi2 y⟩
def coshRule (x y : Kind) : C :=
  if x.inf = true then ⟨kInf, if y.zero = true then sg k0 { x with neg := x.neg != y.neg } else kNaN⟩
  else ⟨kNaN, if x.zero = true ∨ y.zero = true then k0 else kNaN⟩
def sinhRule (x y : Kind) : C :=
  if y.zero = true then ⟨if x.inf = true then sg kInf x else kNaN, sg k0 y⟩
  else ⟨if x.inf = true then kInf else if x.zero = true then k0 else kNaN, kNaN⟩
def expRule (x y : Kind) : C :=
  if x.inf = true ∧ x.neg = true then ⟨k0, if y.zero = true then sg k0 y else k0⟩
  else ⟨if x.inf = true then kInf else kNaN, if y.zero = true then sg k0 y else kNaN⟩
def tanhRule (x y : Kind) : C :=
  if x.inf = true then ⟨sg k1 x, if y.zero = true then sg k0 y else k0⟩
  else ⟨if x.zero = true then sg k0 x else kNaN, if y.zero = true then sg k0 y else kNaN⟩
def logRule (x y : Kind) : C := ⟨if x.inf = true ∨ y.inf = true then kInf else kNaN, if x.nan = true ∨ y.nan = true then kNaN else angle x y⟩
def sqrtRule (x y : Kind) : C :=
  if y.inf = true then ⟨kInf, sg kInf y⟩
  else if x.inf = true then (if x.neg = true then (if y.nan = true then ⟨kNaN, kInf⟩ else ⟨k0, sg kInf y⟩) else ⟨kInf, if y.nan = true then kNaN else sg k0 y⟩)
  else ⟨kNaN, kNaN⟩
def rectRule (r p : Kind) : C :=
  if p.zero = true then ⟨if r.inf = true then sg kInf r else kNaN, if r.inf = true then sg k0 { p with neg := p.neg != r.neg } else k0⟩
  else if r.inf = true then ⟨kInf, kNaN⟩ else if r.zero = true then ⟨k0, k0⟩ else ⟨kNaN, kNaN⟩

def stOf (k : Kind) : ST := if k.nan = true then .nan else if k.inf = true then (if k.neg = true then .ninf else .pinf) else
  if k.zero = true then (if k.neg = true then .nzero else .pzero) else if k.neg = true then .neg else .pos
theorem finite_eq (x : F64) : x.isFinite = (!x.isNaN && !x.isInf) := by
  unfold isFinite isNaN isInf; cases h : x.bexp == 2047 <;> cases g : x.frac == 0 <;> simp_all [bne]
theorem stOf_eq (x : F64) : special_type x = stOf (kind x) := by
  unfold special_type stOf kind
  rw [eq_copysign_c1, isZeroC_eq, finite_eq]
  cases x.isNaN <;> cases x.isInf <;> cases x.isZero <;> cases x.sign <;> rfl
/-- A number is at most one of the three -/
def Kind.ok (k : Kind) : Bool := !(k.nan && k.inf) && !(k.nan && k.zero) && !(k.inf && k.zero)
theorem kind_ok (x : F64) : (kind x).ok = true := by
  unfold Kind.ok kind isNaN isInf isZero
  cases h : x.bexp == 2047 <;> cases g : x.frac == 0 <;> cases i : x.bexp == 0 <;> simp_all
/-- table and rule agree where a part is not finite; the entries with `inf = true` are those that are looked up -/
def agree (t : List (List C)) (rule : Kind → Kind → C) (skip : Bool) : Bool :=
  let bs := [true, false]
  let ks := bs.flatMap fun a => bs.flatMap fun b => bs.flatMap fun c => bs.map fun d => Kind.mk a b c d
  ks.all fun x => ks.all fun y => !(x.ok && y.ok && (x.nan || x.inf || y.nan || y.inf)) || (skip && x.inf && !y.nan && !y.inf && !y.zero) || decide (tableAt t (stOf x) (stOf y) = rule x y)
theorem mem_bs (b : Bool) : b ∈ [true, false] := by cases b <;> simp
theorem of_agree {t rule skip} (h : agree t rule skip = true) {z : C} (hz : fin z = false) (hs : skip = true → ¬(z.re.isInf = true ∧ z.im.isFinite = true ∧ z.im.isZero = false)) : pick t z = rule (kind z.re) (kind z.im) := by
  unfold agree at h
  simp only [List.all_eq_true] at h
  have mem : ∀ k : Kind, k ∈ ([true, false].flatMap fun a => [true, false].flatMap fun b => [true, false].flatMap fun c => [true, false].map fun d => Kind.mk a b c d) := by
    rintro ⟨a, b, c, d⟩; simp only [List.mem_flatMap, List.mem_map]; exact ⟨a, mem_bs a, b, mem_bs b, c, mem_bs c, d, mem_bs d, rfl⟩
  have q := h _ (mem (kind z.re)) _ (mem (kind z.im))
  unfold pick; rw [stOf_eq, stOf_eq]
  have a := kind_ok z.re
  have b := kind_ok z.im
  unfold fin at hz; rw [finite_eq, finite_eq] at hz; rw [finite_eq] at hs
  simp only [a, b, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq] at q
  rcases q with (q | q) | q
  · exfalso; simp only [kind] at q; revert hz q
    cases z.re.isNaN <;> cases z.re.isInf <;> cases z.im.isNaN <;> cases z.im.isInf <;> simp
  · exfalso; simp only [kind, Bool.and_eq_true, Bool.not_eq_true'] at q
    exact hs q.1.1.1.1 ⟨q.1.1.1.2, by simp [q.1.1.2, q.1.2], q.2⟩
  · exact q
theorem acos_agree : agree acosTable acosRule false = true := by decide +kernel
theorem acosh_agree : agree acoshTable acoshRule false = true := by decide +kernel
theorem asinh_agree : agree asinhTable asinhRule false = true := by decide +kernel
theorem atanh_agree : agree atanhTable atanhRule false = true := by decide +kernel
theorem cosh_agree : agree coshTable coshRule true = true := by decide +kernel
theorem sinh_agree : agree sinhTable sinhRule true = true := by decide +kernel
theorem exp_agree : agree expTable expRule true = true := by decide +kernel
theorem tanh_agree : agree tanhTable tanhRule true = true := by decide +kernel
theorem log_agree : agree logTable logRule false = true := by decide +kernel
theorem sqrt_agree : agree sqrtTable sqrtRule false = true := by decide +kernel
theorem rect_agree : agree rect_special_values rectRule true = true := by decide +kernel
end PyLean.MathInt.Cm
