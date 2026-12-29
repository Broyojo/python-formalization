import PyLean.MathInt.CmathIff

/-! The statement for the functions of `Modules/cmathmodule.c`, and functions that it excludes. -/

namespace PyLean.MathInt.Cm

open PyLean PyLean.Binary64 PyLean.Binary64.F64

/-- A function of one complex argument: the C library, the `errno` that the conversion of the argument leaves, and what this conversion gives -/
abbrev Fn := CLib → Errno → Py C → Py C
/-- An exception of the conversion goes on; for a number z the law holds, whatever `errno` was. -/
def LawOf (At : CLib → C → Py C → Prop) (f : Fn) : Prop := ∀ L b arg, (∀ x, arg = .error x → f L b arg = .error x) ∧ ∀ z, arg = .ok z → At L z (f L b arg)
theorem lawOf {At : CLib → C → Py C → Prop} {f : CLib → C → E C} (h : ∀ L z y b, At L z y ↔ y = protect (f L) b (.ok z)) : LawOf At fun L => protect (f L) :=
  fun L b _ => ⟨fun _ q => by rw [q]; rfl, fun z q => by rw [q]; exact (h L z _ b).2 rfl⟩

/-- z is converted before the base; the base may be left out. -/
def LogLaw (f : CLib → Py C → Option (Py C × Errno) → Py C) : Prop := ∀ L x base, (∀ e, x = .error e → f L x base = .error e) ∧ ∀ z, x = .ok z → LogAt L z (base.map (·.1)) (f L x base)
/-- r is converted before phi. -/
def rect (L : RectLibm) (r p : Py F64) : Py C := match r with
  | .error e => .error e
  | .ok r => match p with
    | .error e => .error e
    | .ok p => cmath_rect L r p
def RectLaw (f : RectLibm → Py F64 → Py F64 → Py C) : Prop := ∀ L r p, (∀ e, r = .error e → f L r p = .error e) ∧ (∀ x e, r = .ok x → p = .error e → f L r p = .error e) ∧ ∀ x y, r = .ok x → p = .ok y → RectAt L x y (f L r p)
/-- What the module gets, in this order: tau is twice pi, and the NaN has the sign bit clear. -/
def members : List (String × Added) := [("pi", .float kPi), ("e", .float kE), ("tau", .float (ofBits 0x401921fb54442d18)), ("inf", .float kInf), ("infj", .complex ⟨k0, kInf⟩), ("nan", .float kNaN), ("nanj", .complex ⟨k0, kNaN⟩)]
/-- All are added when none fails; the first that fails is the last one tried, and its exception goes on. -/
def ExecLaw (f : (String → Option PyExc) → List (String × Added) × Option PyExc) : Prop := ∀ add,
  ((∀ x ∈ members, add x.1 = none) → f add = (members, none)) ∧ ∀ a x l e, members = a ++ x :: l → (∀ y ∈ a, add y.1 = none) → add x.1 = some e → f add = (a ++ [x], some e)
theorem exec_go (add l) : ∀ done, exec.go add l done = match l.find? (fun x => (add x.1).isSome) with
    | none => (done ++ l, none)
    | some x => (done ++ l.takeWhile (fun x => (add x.1).isNone) ++ [x], add x.1) := by
  induction l with
  | nil => intro done; simp [exec.go]
  | cons x l ih =>
    intro done; unfold exec.go
    cases h : add x.1 with
    | some e => simp [h, List.find?, List.takeWhile]
    | none => simp only [ih, List.find?, h, Option.isSome_none, List.takeWhile, Option.isNone_none]; split <;> simp
theorem exec_here : ExecLaw exec := by
  intro add
  have e : exec add = exec.go add members [] := by unfold exec; congr 1
  constructor
  · intro h
    rw [e, exec_go]
    have : members.find? (fun x => (add x.1).isSome) = none := by rw [List.find?_eq_none]; intro x m; simp [h x m]
    rw [this]; rfl
  · intro a x l e' m h1 h2
    rw [e, exec_go, m]
    have g : a.find? (fun x => (add x.1).isSome) = none := by rw [List.find?_eq_none]; intro x m; simp [h1 x m]
    have t : (a ++ x :: l).takeWhile (fun x => (add x.1).isNone) = a := by
      rw [List.takeWhile_append_of_pos (fun y m => by simp [h1 y m])]; simp [List.takeWhile, h2]
    rw [List.find?_append, g, t]; simp [List.find?, h2]

def CmathHere : Prop :=
  LawOf SqrtAt (fun L => protect (sqrt L)) ∧ LawOf AcosAt (fun L => protect (acos L)) ∧ LawOf AcoshAt (fun L => protect (acosh L)) ∧
  LawOf AsinhAt (fun L => protect (asinh L)) ∧ LawOf (fun L => Turned (AsinhAt L)) (fun L => protect (asin L)) ∧
  LawOf AtanhAt (fun L => protect (atanh L)) ∧ LawOf (fun L => Turned (AtanhAt L)) (fun L => protect (atan L)) ∧
  LawOf CoshAt (fun L => protect (cosh L)) ∧ LawOf (fun L z => CoshAt L ⟨neg z.im, z.re⟩) (fun L => protect (cos L)) ∧
  LawOf SinhAt (fun L => protect (sinh L)) ∧ LawOf (fun L => Turned (SinhAt L)) (fun L => protect (sin L)) ∧
  LawOf TanhAt (fun L => protect (tanh L)) ∧ LawOf (fun L => Turned (TanhAt L)) (fun L => protect (tan L)) ∧
  LawOf ExpAt (fun L => protect (exp L)) ∧ LawOf Log10At (fun L => protect (log10 L)) ∧ LogLaw log ∧ RectLaw rect ∧ ExecLaw exec
theorem asin_iff {L z y b} : Turned (AsinhAt L) z y ↔ y = protect (asin L) b (.ok z) := turned_iff fun _ _ => asinh_iff
theorem atan_iff {L z y b} : Turned (AtanhAt L) z y ↔ y = protect (atan L) b (.ok z) := turned_iff fun _ _ => atanh_iff
theorem sin_iff {L z y b} : Turned (SinhAt L) z y ↔ y = protect (sin L) b (.ok z) := turned_iff fun _ _ => sinh_iff
theorem tan_iff {L z y b} : Turned (TanhAt L) z y ↔ y = protect (tan L) b (.ok z) := turned_iff fun _ _ => tanh_iff
theorem cos_iff {L z y b} : CoshAt L ⟨neg z.im, z.re⟩ y ↔ y = protect (cos L) b (.ok z) := cosh_iff (b := b)
theorem cmathHere : CmathHere :=
  ⟨lawOf fun _ _ _ _ => sqrt_iff, lawOf fun _ _ _ _ => acos_iff, lawOf fun _ _ _ _ => acosh_iff, lawOf fun _ _ _ _ => asinh_iff, lawOf fun _ _ _ _ => asin_iff, lawOf fun _ _ _ _ => atanh_iff, lawOf fun _ _ _ _ => atan_iff,
   lawOf fun _ _ _ _ => cosh_iff, lawOf fun _ _ _ _ => cos_iff, lawOf fun _ _ _ _ => sinh_iff, lawOf fun _ _ _ _ => sin_iff, lawOf fun _ _ _ _ => tanh_iff, lawOf fun _ _ _ _ => tan_iff, lawOf fun _ _ _ _ => exp_iff, lawOf fun _ _ _ _ => log10_iff,
   fun L x base => ⟨fun _ q => by rw [q]; rfl, fun z q => by rw [q]; exact log_iff.2 rfl⟩,
   fun L r p => ⟨fun _ q => by rw [q]; rfl, fun _ _ q q' => by rw [q, q']; rfl, fun _ _ q q' => by rw [q, q']; exact rect_iff.2 rfl⟩, exec_here⟩

/-! ## Wrong functions -/
/-- An answer as something that can be compared -/
def seen (y : Py C) : Option C × Nat := match y with
  | .ok z => (some z, 0)
  | .error (.valueError t) => (none, if t = "math domain error" then 1 else 2)
  | .error (.overflowError t) => (none, if t = "math range error" then 3 else 4)
  | .error _ => (none, 5)
theorem wrong {At : CLib → C → Py C → Prop} {f g : Fn} (h : ∀ {L z y b}, At L z y ↔ y = g L b (.ok z)) (L z) (d : seen (f L .zero (.ok z)) ≠ seen (g L .zero (.ok z))) : ¬LawOf At f :=
  fun l => d (congrArg seen (h.1 ((l L .zero (.ok z)).2 z rfl)))
/-- A library whose functions can be told apart -/
def toy : CLib where
  cos x := (F64.add x k1, .zero)
  sin x := (F64.mul x k2, .zero)
  tan x := (F64.sub x k4, .zero)
  cosh x := (F64.add x k4, .zero)
  sinh x := (F64.mul x k4, .zero)
  tanh x := (F64.sub x k8, .zero)
  exp x := (F64.add x k8, .zero)
  log x := (F64.mul (F64.div x k8) k8, .zero)
  log1p x := (F64.add x k2, .zero)
  asinh x := (F64.mul x k8, .zero)
  atan2 x y := (F64.add (F64.mul x k4) y, .zero)
  hypot x y := (F64.add (F64.mul x k2) (F64.add y k1), .zero)
/-- The same, but the logarithm is never more than 700, as for doubles -/
def low : CLib := { toy with log := fun _ => (ofBits 0x4085e00000000000, .zero) }
/-- cos and sin that give something infinite -/
def wild : CLib := { toy with cos := fun _ => (kInf, .zero) }
def onArg (h : C → C) (f : Fn) : Fn := fun L b a => f L b (a.map h)
def onRes (h : C → C → C) (f : Fn) : Fn := fun L b a => match a with | .error x => .error x | .ok z => (f L b (.ok z)).map (h z)
def withL (h : CLib → CLib) (f : Fn) : Fn := fun L => f (h L)
/-- The numbers for an error: nothing is raised. -/
def calm (f : Fn) : Fn := fun L b a => match a with | .error x => .error x | .ok z => match f L b (.ok z) with | .ok r => .ok r | .error _ => .ok ⟨kNaN, kNaN⟩
def dropRe (z : C) : C := ⟨F64.abs z.re, z.im⟩
def dropIm (z : C) : C := ⟨z.re, F64.abs z.im⟩
def swap (r : C) : C := ⟨r.im, r.re⟩
def z11 : C := ⟨k1, k2⟩
def m11 : C := ⟨neg k1, neg k2⟩
def big1 : C := ⟨maxFinite, neg k1⟩
def tiny : C := ⟨ofBits 5, ofBits 9⟩
macro "tell" h:term:max g:term:max L:term:max z:term:max : tactic => `(tactic| exact wrong (g := $g) $h $L $z (by decide +kernel))

abbrev pSqrt : Fn := fun L => protect (sqrt L)
/-- The sign of the imaginary part is not looked at, that of the real part, the scaling for subnormal numbers is left out, and a NaN hides an infinite imaginary part. -/
theorem sqrt_wrong1 : ¬LawOf SqrtAt (onArg dropIm pSqrt) := by tell sqrt_iff pSqrt toy m11
theorem sqrt_wrong2 : ¬LawOf SqrtAt (onArg dropRe pSqrt) := by tell sqrt_iff pSqrt toy m11
theorem sqrt_wrong3 : ¬LawOf SqrtAt (fun L b a => match a with
    | .ok z => if F64.lt (abs z.re) kMin = true ∧ F64.lt (abs z.im) kMin = true then
        let s := F64.mul k2 (F64.sqrt (F64.add (F64.div (abs z.re) k8) (L.hypot (F64.div (abs z.re) k8) (F64.div (abs z.im) k8)).1))
        .ok ⟨s, F64.copysign (F64.div (abs z.im) (F64.mul k2 s)) z.im⟩ else pSqrt L b a
    | a => pSqrt L b a) := by tell sqrt_iff pSqrt toy tiny
theorem sqrt_wrong4 : ¬LawOf SqrtAt (onRes (fun z r => if z.re.isNaN = true then ⟨kNaN, kNaN⟩ else r) pSqrt) := by tell sqrt_iff pSqrt toy ⟨kNaN, kInf⟩
abbrev pAcos : Fn := fun L => protect (acos L)
/-- The sign of y; 2 log 2 is forgotten for a huge z; the factor 2 of the angle; pi in the corner. -/
theorem acos_wrong1 : ¬LawOf AcosAt (onArg dropIm pAcos) := by tell acos_iff pAcos toy ⟨neg kInf, neg k1⟩
theorem acos_wrong2 : ¬LawOf AcosAt (onRes (fun z r => if F64.lt kLarge (abs z.re) = true then ⟨r.re, F64.sub r.im (F64.mul k2 kLn2)⟩ else r) pAcos) := by tell acos_iff pAcos low big1
theorem acos_wrong3 : ¬LawOf AcosAt (onRes (fun _ r => ⟨F64.div r.re k2, r.im⟩) pAcos) := by tell acos_iff pAcos toy z11
theorem acos_wrong4 : ¬LawOf AcosAt (onRes (fun z r => if z.re = neg kInf ∧ z.im.isInf = true then ⟨kPi, r.im⟩ else r) pAcos) := by tell acos_iff pAcos toy ⟨neg kInf, kInf⟩
abbrev pAcosh : Fn := fun L => protect (acosh L)
theorem acosh_wrong1 : ¬LawOf AcoshAt (onArg dropRe pAcosh) := by tell acosh_iff pAcosh toy m11
theorem acosh_wrong2 : ¬LawOf AcoshAt (onRes (fun z r => if F64.lt kLarge (abs z.re) = true then ⟨F64.sub r.re (F64.mul k2 kLn2), r.im⟩ else r) pAcosh) := by tell acosh_iff pAcosh low big1
theorem acosh_wrong3 : ¬LawOf AcoshAt (onRes (fun _ r => ⟨r.re, F64.div r.im k2⟩) pAcosh) := by tell acosh_iff pAcosh toy z11
/-- (0, nan) gives two NaNs, as before C11. -/
theorem acosh_wrong4 : ¬LawOf AcoshAt (onRes (fun z r => if z.im.isNaN = true then ⟨r.re, kNaN⟩ else r) pAcosh) := by tell acosh_iff pAcosh toy ⟨k0, kNaN⟩
abbrev pAsinh : Fn := fun L => protect (asinh L)
theorem asinh_wrong1 : ¬LawOf AsinhAt (onArg dropRe pAsinh) := by tell asinh_iff pAsinh toy ⟨neg kInf, k1⟩
theorem asinh_wrong2 : ¬LawOf AsinhAt (onArg dropIm pAsinh) := by tell asinh_iff pAsinh toy m11
theorem asinh_wrong3 : ¬LawOf AsinhAt (onRes (fun z r => if F64.lt kLarge (abs z.re) = true then ⟨F64.sub r.re (F64.mul k2 kLn2), r.im⟩ else r) pAsinh) := by tell asinh_iff pAsinh low big1
abbrev pAsin : Fn := fun L => protect (asin L)
/-- `asinh(iz)` without the turn back; with i in place of -i; the argument not turned. -/
theorem asin_wrong1 : ¬LawOf (fun L => Turned (AsinhAt L)) (onRes (fun _ => mulI) pAsin) := by tell asin_iff pAsin toy ⟨k1, kInf⟩
theorem asin_wrong2 : ¬LawOf (fun L => Turned (AsinhAt L)) (onRes (fun _ r => ⟨neg r.re, neg r.im⟩) pAsin) := by tell asin_iff pAsin toy ⟨k1, kInf⟩
theorem asin_wrong3 : ¬LawOf (fun L => Turned (AsinhAt L)) pAsinh := by tell asin_iff pAsin toy ⟨k1, kInf⟩
abbrev pAtanh : Fn := fun L => protect (atanh L)
/-- No error at 1 and -1; the sign of x; pi/2 for a huge z; the special case near 1 is left out. -/
theorem atanh_wrong1 : ¬LawOf AtanhAt (calm pAtanh) := by tell atanh_iff pAtanh toy ⟨neg k1, k0⟩
theorem atanh_wrong2 : ¬LawOf AtanhAt (onArg dropRe pAtanh) := by tell atanh_iff pAtanh toy ⟨neg k2, k1⟩
theorem atanh_wrong3 : ¬LawOf AtanhAt (onRes (fun z r => if F64.lt kRootLarge (abs z.re) = true then ⟨r.re, k0⟩ else r) pAtanh) := by tell atanh_iff pAtanh toy big1
theorem atanh_wrong4 : ¬LawOf AtanhAt (onArg (fun z => if F64.eq z.re k1 = true ∧ F64.lt (abs z.im) kRootMin = true then ⟨k1, k0⟩ else z) pAtanh) := by tell atanh_iff pAtanh toy ⟨k1, ofBits 7⟩
abbrev pAtan : Fn := fun L => protect (atan L)
theorem atan_wrong1 : ¬LawOf (fun L => Turned (AtanhAt L)) (calm pAtan) := by tell atan_iff pAtan toy ⟨k0, k1⟩
theorem atan_wrong2 : ¬LawOf (fun L => Turned (AtanhAt L)) (onRes (fun _ => mulI) pAtan) := by tell atan_iff pAtan toy ⟨kInf, k1⟩
theorem atan_wrong3 : ¬LawOf (fun L => Turned (AtanhAt L)) pAtanh := by tell atan_iff pAtan toy ⟨k0, k1⟩
/-- The step for a large x, where cosh(x) overflows and the result need not -/
def flat (L : CLib) : CLib := { L with log := fun x => if x = kLarge then (kInf, .zero) else L.log x }
abbrev pCosh : Fn := fun L => protect (cosh L)
/-- No OverflowError; no ValueError for an infinite y; no step for a large x; the sign of sin for x = -inf. -/
theorem cosh_wrong1 : ¬LawOf CoshAt (calm pCosh) := by tell cosh_iff pCosh wild z11
theorem cosh_wrong2 : ¬LawOf CoshAt (fun L b a => if a.toOption.any (fun z => z.im.isInf) = true then .ok ⟨kNaN, k0⟩ else pCosh L b a) := by tell cosh_iff pCosh toy ⟨k0, kInf⟩
theorem cosh_wrong3 : ¬LawOf CoshAt (withL flat pCosh) := by tell cosh_iff pCosh low ⟨ofBits 0x4087000000000000, k1⟩
theorem cosh_wrong4 : ¬LawOf CoshAt (onArg dropRe pCosh) := by tell cosh_iff pCosh toy ⟨neg kInf, k1⟩
abbrev pCos : Fn := fun L => protect (cos L)
theorem cos_wrong1 : ¬LawOf (fun L z => CoshAt L ⟨neg z.im, z.re⟩) (calm pCos) := by tell cos_iff pCos toy ⟨kInf, k0⟩
theorem cos_wrong2 : ¬LawOf (fun L z => CoshAt L ⟨neg z.im, z.re⟩) (onArg (fun z => ⟨z.re, neg z.im⟩) pCos) := by tell cos_iff pCos toy z11
theorem cos_wrong3 : ¬LawOf (fun L z => CoshAt L ⟨neg z.im, z.re⟩) pCosh := by tell cos_iff pCos toy z11
abbrev pSinh : Fn := fun L => protect (sinh L)
theorem sinh_wrong1 : ¬LawOf SinhAt (calm pSinh) := by tell sinh_iff pSinh wild z11
theorem sinh_wrong2 : ¬LawOf SinhAt (withL flat pSinh) := by tell sinh_iff pSinh low ⟨ofBits 0x4087000000000000, k1⟩
theorem sinh_wrong3 : ¬LawOf SinhAt (onArg dropRe pSinh) := by tell sinh_iff pSinh toy ⟨neg kInf, k1⟩
theorem sinh_wrong4 : ¬LawOf SinhAt pCosh := by tell sinh_iff pSinh toy z11
abbrev pSin : Fn := fun L => protect (sin L)
theorem sin_wrong1 : ¬LawOf (fun L => Turned (SinhAt L)) (calm pSin) := by tell sin_iff pSin toy ⟨kInf, k0⟩
theorem sin_wrong2 : ¬LawOf (fun L => Turned (SinhAt L)) (onRes (fun _ => mulI) pSin) := by tell sin_iff pSin toy z11
theorem sin_wrong3 : ¬LawOf (fun L => Turned (SinhAt L)) pSinh := by tell sin_iff pSin toy z11
abbrev pTanh : Fn := fun L => protect (tanh L)
/-- (nan, inf) is an error too, as for cosh; no step for a large x; the sign of x at infinity. -/
theorem tanh_wrong1 : ¬LawOf TanhAt (fun L b a => if a.toOption.any (fun z => z.im.isInf) = true then .error domain else pTanh L b a) := by tell tanh_iff pTanh toy ⟨kInf, kInf⟩
theorem tanh_wrong2 : ¬LawOf TanhAt (withL flat pTanh) := by tell tanh_iff pTanh low ⟨ofBits 0x4087000000000000, k1⟩
theorem tanh_wrong3 : ¬LawOf TanhAt (onArg dropRe pTanh) := by tell tanh_iff pTanh toy ⟨neg kInf, k1⟩
theorem tanh_wrong4 : ¬LawOf TanhAt (calm pTanh) := by tell tanh_iff pTanh toy ⟨k1, kInf⟩
abbrev pTan : Fn := fun L => protect (tan L)
theorem tan_wrong1 : ¬LawOf (fun L => Turned (TanhAt L)) (calm pTan) := by tell tan_iff pTan toy ⟨kInf, k1⟩
theorem tan_wrong2 : ¬LawOf (fun L => Turned (TanhAt L)) (onRes (fun _ => mulI) pTan) := by tell tan_iff pTan toy z11
theorem tan_wrong3 : ¬LawOf (fun L => Turned (TanhAt L)) pTanh := by tell tan_iff pTan toy z11
abbrev pExp : Fn := fun L => protect (exp L)
/-- (-inf, inf) is an error too; no OverflowError; no step for a large x. -/
theorem exp_wrong1 : ¬LawOf ExpAt (fun L b a => if a.toOption.any (fun z => z.im.isInf) = true then .error domain else pExp L b a) := by tell exp_iff pExp toy ⟨neg kInf, kInf⟩
theorem exp_wrong2 : ¬LawOf ExpAt (calm pExp) := by tell exp_iff pExp wild z11
theorem exp_wrong3 : ¬LawOf ExpAt (withL flat pExp) := by tell exp_iff pExp low ⟨ofBits 0x4087000000000000, k1⟩
theorem exp_wrong4 : ¬LawOf ExpAt (onArg dropIm pExp) := by tell exp_iff pExp toy m11
abbrev pLog10 : Fn := fun L => protect (log10 L)
/-- No error for 0; the angle is not divided; the natural logarithm. -/
theorem log10_wrong1 : ¬LawOf Log10At (calm pLog10) := by tell log10_iff pLog10 toy ⟨k0, k0⟩
theorem log10_wrong2 : ¬LawOf Log10At (onRes (fun _ r => ⟨r.re, F64.mul r.im kLn10⟩) pLog10) := by tell log10_iff pLog10 toy z11
theorem log10_wrong3 : ¬LawOf Log10At (fun L => protect (c_log L)) := by tell log10_iff pLog10 toy z11

theorem logWrong {f} (z base) (d : seen (f toy (.ok z) base) ≠ seen (log toy (.ok z) base)) : ¬LogLaw f := fun l => d (congrArg seen (log_iff.1 ((l toy (.ok z) base).2 z rfl)))
/-- The base 0 is no error; the base is not used; the order of the quotient; an error of the base does not go on; the logarithm of a subnormal number is not scaled back; log1p is not used near 1. -/
theorem log_wrong1 : ¬LogLaw (fun L x b => match log L x b with | .error (.valueError _) => .ok ⟨k0, k0⟩ | y => y) := logWrong z11 (some (.ok ⟨k0, k0⟩, .zero)) (by decide +kernel)
theorem log_wrong2 : ¬LogLaw (fun L x _ => log L x none) := logWrong z11 (some (.ok m11, .zero)) (by decide +kernel)
theorem log_wrong3 : ¬LogLaw (fun L x b => match b with | some (y, e) => log L y (some (x, e)) | none => log L x none) := logWrong z11 (some (.ok m11, .zero)) (by decide +kernel)
theorem log_wrong4 : ¬LogLaw (fun L x b => match b with | some (.error _, _) => log L x none | b => log L x b) := logWrong z11 (some (.error domain, .zero)) (by decide +kernel)
theorem log_wrong5 : ¬LogLaw (fun L x b => match x, b with | .ok z, none => if F64.lt (abs z.re) kMin = true ∧ F64.lt (abs z.im) kMin = true then (log L x b).map fun r => ⟨F64.add r.re (F64.mul k53 kLn2), r.im⟩ else log L x b | _, _ => log L x b) := logWrong tiny none (by decide +kernel)
theorem log_wrong6 : ¬LogLaw (fun L => log { L with log1p := fun x => L.log (F64.add x k1) }) := logWrong ⟨ofBits 0x3fc0000000000000, k0⟩ none (by decide +kernel)
/-- An error of z alone, which a base hides: log(0, 2) is none. -/
theorem log_wrong7 : ¬LogLaw (fun L x b => match x with | .ok z => if z.re.isZero = true ∧ z.im.isZero = true then .error domain else log L x b | _ => log L x b) := logWrong ⟨k0, k0⟩ (some (.ok z11, .zero)) (by decide +kernel)

def rToy : RectLibm := ⟨fun x => F64.add x k1, fun x => neg x⟩
theorem rectWrong {f} (r p) (d : seen (f rToy (.ok r) (.ok p)) ≠ seen (rect rToy (.ok r) (.ok p))) : ¬RectLaw f := fun l => d (congrArg seen (rect_iff.1 ((l rToy (.ok r) (.ok p)).2.2 r p rfl rfl)))
/-- No error for an infinite angle; an error for r = 0 too; a wrong entry for r = inf and the angle 0; the sign of r; the error of phi comes first. -/
theorem rect_wrong1 : ¬RectLaw (fun L r p => match rect L r p with | .error (.valueError _) => .ok ⟨kNaN, kNaN⟩ | y => y) := rectWrong k1 kInf (by decide +kernel)
theorem rect_wrong2 : ¬RectLaw (fun L r p => match r, p with | .ok _, .ok y => if y.isInf = true then .error domain else rect L r p | _, _ => rect L r p) := rectWrong k0 kInf (by decide +kernel)
theorem rect_wrong3 : ¬RectLaw (fun L r p => match r, p with | .ok x, .ok y => if x.isInf = true ∧ y.isZero = true then .ok ⟨kInf, kNaN⟩ else rect L r p | _, _ => rect L r p) := rectWrong kInf k0 (by decide +kernel)
theorem rect_wrong4 : ¬RectLaw (fun L r p => rect L (r.map F64.abs) p) := rectWrong (neg kInf) k1 (by decide +kernel)
theorem rect_wrong5 : ¬RectLaw (fun L r p => match p with | .error e => .error e | .ok _ => rect L r p) := fun l => by
  have := (l rToy (.error domain) (.error range)).1 domain rfl; simp [domain, range] at this

theorem execWrong {f} (add : String → Option PyExc) (h : ∀ x ∈ members, add x.1 = none) (d : (f add).1 ≠ members) : ¬ExecLaw f := fun l => d (by rw [(l add).1 h])
/-- One is left out; tau is pi; nan has a sign; the others follow after one that fails. -/
theorem exec_wrong1 : ¬ExecLaw (fun add => ((exec add).1.filter (·.1 ≠ "infj"), (exec add).2)) := execWrong (fun _ => none) (fun _ _ => rfl) (by decide +kernel)
theorem exec_wrong2 : ¬ExecLaw (fun add => ((exec add).1.map fun x => if x.1 = "tau" then ("tau", .float kPi) else x, (exec add).2)) := execWrong (fun _ => none) (fun _ _ => rfl) (by decide +kernel)
theorem exec_wrong3 : ¬ExecLaw (fun add => ((exec add).1.map fun x => if x.1 = "nan" then ("nan", .float (neg kNaN)) else x, (exec add).2)) := execWrong (fun _ => none) (fun _ _ => rfl) (by decide +kernel)
theorem exec_wrong4 : ¬ExecLaw (fun add => ((exec fun _ => none).1, (exec add).2)) := fun l => by
  have q := (l fun n => if n = "e" then some domain else none).2 [members[0]] members[1] (members.drop 2) domain (by decide +kernel) (by decide +kernel) rfl
  exact absurd (congrArg (·.1.length) q) (by decide +kernel)
end PyLean.MathInt.Cm
