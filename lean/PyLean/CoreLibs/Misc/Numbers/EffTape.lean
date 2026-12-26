import PyLean.CoreLibs.Misc.Numbers.Eff
import PyLean.CoreLibs.Misc.Common

/-!
A concrete world for the bodies of `Eff.lean`: a special method of a scripted object writes a line to a log and takes its
outcome, an object or an exception, from a tape. The misc area of difftest/corelibs_diff.py (`"k": "eff"`) runs the mixins
of Lib/numbers.py on objects with the same scripts and compares the outcome and the log; `EffWrong.lean` runs wrong
functions in it.

An object is a number `8 * v + tag`: tag 0 a scripted object whose class defines the special methods in the bits of `v`
(and always `__eq__`, `__add__`, `__radd__`, `__bool__`, `numerator`, `denominator`); 1 and 2 the exact ints `v` and
`-(v + 1)`; 3 the int `v` as an instance of a subclass `ISub`; 4 the float with the bits `v`; 5 the same as an instance of a
subclass `FSub`; 6 a constant.
-/

namespace PyLean.CoreLibs.Misc.Numbers.Eff.Tape

open PyLean PyLean.CoreLibs.Functools.Eff PyLean.Binary64

structure NS where
  tape : List (Py Ref)
  log : List String
  /-- `warnings.simplefilter('error')`; otherwise a warning is a line of the log. -/
  werr : Bool
  deriving DecidableEq

def obj (v : Nat) : Ref := 8 * v
def ofInt : Int → Ref
  | .ofNat n => 8 * n + 1
  | .negSucc n => 8 * n + 2
def ofFloat (x : F64) : Ref := 8 * x.bits + 4
def cNone : Ref := 6
def cNI : Ref := 14
def cTrue : Ref := 22
def cFalse : Ref := 30
/-- The strings `'12'` and `'x'`. -/
def c12 : Ref := 38
def cX : Ref := 46

def kindOf (r : Ref) : Num :=
  if r % 8 = 1 then .int (r / 8 : Nat)
  else if r % 8 = 2 then .int (Int.negSucc (r / 8))
  else if r % 8 = 3 then .intSub (r / 8 : Nat)
  else if r % 8 = 4 then .float (F64.ofBits (r / 8))
  else if r % 8 = 5 then .floatSub (F64.ofBits (r / 8))
  else if r = cTrue then .intSub 1
  else if r = cFalse then .intSub 0
  else .other

def isObj (r : Ref) : Bool := decide (r % 8 = 0)

def short (r : Ref) : String :=
  if r % 8 = 0 then "N" ++ toString (r / 8)
  else if r % 8 = 1 ∨ r % 8 = 2 then "int"
  else if r % 8 = 3 then "ISub"
  else if r % 8 = 4 then "float"
  else if r % 8 = 5 then "FSub"
  else if r = cNone then "NoneType"
  else if r = cNI then "NotImplementedType"
  else if r = cTrue ∨ r = cFalse then "bool"
  else "str"

def full (r : Ref) : String := if r % 8 = 0 ∨ r % 8 = 3 ∨ r % 8 = 5 then "m." ++ short r else short r

def bits : List String := ["__ne__", "__pos__", "__neg__", "__int__", "__index__", "__float__"]

def hasT (r : Ref) (m : String) : Bool :=
  if isObj r then (r / 8).testBit (bits.idxOf m)
  else match kindOf r with
    | .int _ | .intSub _ => true
    | .float _ | .floatSub _ => decide (m ≠ "__index__")
    | .other => false

def note (l : String) : EM NS Unit := fun s => (.ok (), { s with log := l :: s.log })

def pop : EM NS Ref := fun s =>
  match s.tape with
  | [] => (.ok (ofInt 1), s)
  | x :: t => (x, { s with tape := t })

def unscripted {α : Type} : EM NS α := raise (.named "<unscripted>" "")

def cmp0 (r : Ref) (x : Bool) (args : List Ref) : EM NS Ref :=
  if args = [ofInt 0] then pure (if x then cTrue else cFalse) else unscripted

/-- The special methods of the built-in types. -/
def builtinCall (r : Ref) (m : String) (args : List Ref) : EM NS Ref :=
  match kindOf r with
  | .int n | .intSub n =>
    match m with
    | "__ne__" => cmp0 r (decide (n ≠ 0)) args
    | "__pos__" | "__int__" | "__index__" => pure (ofInt n)
    | "__neg__" => pure (ofInt (-n))
    | "__float__" => do let x ← lift (PyLong_AsDouble n); pure (ofFloat x)
    | _ => unscripted
  | .float x | .floatSub x =>
    match m with
    | "__pos__" | "__float__" => pure (ofFloat x)
    | "__neg__" => pure (ofFloat x.neg)
    | "__int__" => do let n ← lift (PyLong_FromDouble x); pure (ofInt n)
    | _ => unscripted
  | .other => unscripted

def intLike (r : Ref) : Option Int := match kindOf r with
  | .int n | .intSub n => some n
  | _ => none

/-- `a + b`: `__add__` of a scripted left side, `__radd__` of a scripted right one, or ints. -/
def addT (a b : Ref) : EM NS Ref :=
  if isObj a || isObj b then do note s!"add {a} {b}"; pop
  else match intLike a, intLike b with
    | some x, some y => pure (ofInt (x + y))
    | _, _ => raise (.typeError "~+")

def world : NWorld NS where
  kind := kindOf
  has r m _ := hasT r m
  call r m args := if isObj r then do note s!"{m} {r} {args}"; pop else builtinCall r m args
  getattr r a :=
    if isObj r then do note s!"get {r} {a}"; pop
    else match intLike r with
      | some n => pure (ofInt (if a = "numerator" then n else 1))
      | none => raise (.named "AttributeError" "~")
  add := addT
  truth r :=
    if isObj r then do note s!"truth {r}"; let x ← pop; pure (decide (x ≠ cFalse))
    else match kindOf r with
      | .int n | .intSub n => pure (decide (n ≠ 0))
      | .float x | .floatSub x => pure (!x.isZero)
      | .other => if r = cNI then raise (.typeError "NotImplemented should not be used in a boolean context")
        else pure (decide (r ≠ cNone))
  tpName r _ := short r
  fullName r _ := full r
  warn t := fun s => if s.werr then (.error (.named "DeprecationWarning" t), s) else note ("warn " ++ t) s
  intText r :=
    if r = c12 then pure 12
    else if r = cX then raise (.valueError "invalid literal for int() with base 10: 'x'")
    else raise (.typeError s!"int() argument must be a string, a bytes-like object or a real number, not '{short r}'")
  floatText r :=
    if r = c12 then pure (F64.ofInt 12)
    else if r = cX then raise (.valueError "could not convert string to float: 'x'")
    else raise (.typeError s!"float() argument must be a string or a real number, not '{short r}'")
  notImplemented := cNI
  bool b := if b then cTrue else cFalse
  zero := ofInt 0
  bool_ni := by intro b; cases b <;> decide
  bool_inj := by decide

/-! ### Difftest -/

open Lean PyLean.Diff PyLean.CoreLibs.Misc

def decOut (j : Json) : Except String (Py Ref) := do
  if let .ok n := j.getNat? then return .ok n
  let a ← j.getArr?
  let m ← (a.getD 1 .null).getStr?
  return .error (match (← (a.getD 0 .null).getStr?) with
    | "ValueError" => .valueError m
    | "TypeError" => .typeError m
    | c => .named c m)

/-- A float: sign and bits, every nan the same. -/
def encF (x : F64) : Json := if x.isNaN then jStr "nan" else toJson x.bits

def runEff (j : Json) : Except String Json := do
  let m ← getStr j "m"
  let x ← getNat j "x"
  let y ← getNat j "y"
  let s0 : NS := ⟨← (← jArr (← field j "tape")).mapM decOut, [], ← getBool j "werr"⟩
  let out {α : Type} (enc : α → Json) (r : Py α × NS) : Json :=
    Json.mkObj [("ok", Json.arr #[encR enc r.1, toJson r.2.log.reverse])]
  let ref (r : Ref) : Json := match kindOf r with
    | .float x => encF x
    | _ => toJson r
  match m with
  | "Complex.__bool__" => return out ref (complexBool world x s0)
  | "bool" => return out jBool (boolOf world (complexBool world) x s0)
  | "Complex.__sub__" => return out ref (complexSub world x y s0)
  | "Complex.__rsub__" => return out ref (complexRsub world x y s0)
  | "Real.__complex__" => return out (fun c => Json.arr #[encF c.1, encF c.2]) (realComplex world x s0)
  | "Real.real" => return out ref (realReal world x s0)
  | "Real.conjugate" => return out ref (realConjugate world x s0)
  | "Integral.numerator" => return out ref (integralNumerator world x s0)
  | "Rational.__float__" => return out encF (rationalFloat world x s0)
  | "Integral.__index__" => return out jInt (integralIndex world x s0)
  | "Integral.__float__" => return out encF (integralFloat world x s0)
  | _ => throw s!"unknown method {m}"

end PyLean.CoreLibs.Misc.Numbers.Eff.Tape
