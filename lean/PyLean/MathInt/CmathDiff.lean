import PyLean.DiffCore
import PyLean.MathInt.CmathWhole
import PyLean.MathInt.FltDiff

/-! Differential tests of CmathFns.lean. The values of the C library stand in the case, one for each call; a call that is not there is told on stderr, so that the test can ask the platform and run the case again. -/

namespace PyLean.MathInt.Cm

open Lean PyLean PyLean.Diff PyLean.Binary64

abbrev Table := List (String × List Nat × Nat)
def ask (id : String) (t : Table) (n : String) (a : List F64) : F64 × Errno :=
  match t.find? fun x => x.1 == n && x.2.1 == a.map (·.bits) with
  | some x => (F64.ofBits x.2.2, .zero)
  | none => dbgTrace s!"NEED {id} {n} {" ".intercalate (a.map fun x => toString x.bits)}" fun _ => (F64.qnan, .zero)
def libOf (id : String) (t : Table) : CLib :=
  let f n : CFun1 := fun x => ask id t n [x]
  let g n : CFun2 := fun x y => ask id t n [x, y]
  { cos := f "cos", sin := f "sin", tan := f "tan", cosh := f "cosh", sinh := f "sinh", tanh := f "tanh", exp := f "exp", log := f "log", log1p := f "log1p", asinh := f "asinh", atan2 := g "atan2", hypot := g "hypot" }
def getTable (j : Json) : Except String Table := do
  (← (← field j "lib").getArr?).toList.mapM fun x => do
    let a ← x.getArr?
    return (← (a.getD 0 .null).getStr?, ← (← (a.getD 1 .null).getArr?).toList.mapM (·.getNat?), ← (a.getD 2 .null).getNat?)
/-- A number, or the exception of its conversion -/
def getConv {α : Type} (f : List F64 → Option α) (j : Json) : Except String (Py α) := match j.getObjVal? "exc" with
  | .ok c => return .error (.named (← c.getStr?) (← getStr j "msg"))
  | .error _ => do
    let a ← (← field j "v").getArr?
    match f ((← a.toList.mapM (·.getNat?)).map F64.ofBits) with | some z => return .ok z | none => throw "shape"
def cOf : List F64 → Option C | [a, b] => some ⟨a, b⟩ | _ => none
def fOf : List F64 → Option F64 | [a] => some a | _ => none
def encC (z : C) : Json := Json.arr #[encFl z.re, encFl z.im]
def getErrno (j : Json) : Except String Errno := do
  match ← getNat j "errno" with | 0 => return .zero | 33 => return .edom | 34 => return .erange | n => return .other n
def fnOf : String → Option Fn
  | "sqrt" => some fun L => protect (sqrt L) | "acos" => some fun L => protect (acos L) | "acosh" => some fun L => protect (acosh L)
  | "asinh" => some fun L => protect (asinh L) | "asin" => some fun L => protect (asin L) | "atanh" => some fun L => protect (atanh L)
  | "atan" => some fun L => protect (atan L) | "cosh" => some fun L => protect (cosh L) | "cos" => some fun L => protect (cos L)
  | "sinh" => some fun L => protect (sinh L) | "sin" => some fun L => protect (sin L) | "tanh" => some fun L => protect (tanh L)
  | "tan" => some fun L => protect (tan L) | "exp" => some fun L => protect (exp L) | "log10" => some fun L => protect (log10 L)
  | _ => none
def encAdded : String × Added → Json
  | (n, .float x) => Json.arr #[toJson n, encFl x, toJson x.sign]
  | (n, .complex z) => Json.arr #[toJson n, encC z, toJson z.im.sign]
def runCm (fn : String) (j : Json) : Except String Json := do
  if fn = "exec" then return encPy (fun l => Json.arr (l.map encAdded).toArray) (.ok (exec fun _ => none).1 : Py _) else
  let L := libOf (← getStr j "id") (← getTable j)
  match fn with
  | "rect" => return encPy encC (rect ⟨fun x => (L.cos x).1, fun x => (L.sin x).1⟩ (← getConv fOf (← field j "z")) (← getConv fOf (← field j "w")))
  | "log" =>
    let w ← match j.getObjVal? "w" with | .ok w => do let c ← getConv cOf w; pure (some (c, ← getErrno j)) | .error _ => pure none
    return encPy encC (log L (← getConv cOf (← field j "z")) w)
  | _ => match fnOf fn with
    | some f => return encPy encC (f L (← getErrno j) (← getConv cOf (← field j "z")))
    | none => throw s!"unknown cmath fn {fn}"
end PyLean.MathInt.Cm
