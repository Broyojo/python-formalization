import PyLean.DiffCore
import PyLean.CoreLibs.Operator.Table

/-! Handler of `operator.table`, for difftest/mend_operator_diff.py: the body in the table line of the named function is run on two
operands, each an `int` or an instance of a class whose methods are scripted. A value is the `str` of the object. -/

namespace PyLean.CoreLibs.Operator.Table

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Operator

def richNames : List (String × RichOp) :=
  [("__lt__", .lt), ("__le__", .le), ("__eq__", .eq), ("__ne__", .ne), ("__gt__", .gt), ("__ge__", .ge)]

/-- `[owner, kind]` of a scripted method, or null: owner `A` or `B`, kind `val`, `ni`, `raise` or `none`. -/
def scriptOf (j : Json) (name : String) : Option (String × String) :=
  match j.getObjVal? name with
  | .ok (.arr #[.str o, .str k]) => some (o, k)
  | _ => none

def runScript (o k name args : String) : Py (Ret String) :=
  let s := s!"{o}.{name}({args})"
  match k with
  | "val" => .ok (.val s)
  | "ni" => .ok .notImplemented
  | "raise" => .error (.valueError s)
  | _ => .error (.typeError "'NoneType' object is not callable")

def clsOf (j : Json) (name : String) (identical : Bool) : Cls String :=
  let own (n : String) : Option (Meth String) := (scriptOf j n).map fun (o, k) =>
    ⟨if k == "none" then 9 else if o == "A" then 1 else 2, fun x y => runScript o k n s!"{x},{y}"⟩
  let bool (b : Bool) : String := if b then "True" else "False"
  let objEq := objectRichcompare identical bool (.ok .notImplemented) (fun _ => .ok true) .eq
  { name := name
    meth := fun n => (own n).or <| (richNames.lookup n).map fun op => ⟨0, fun x y =>
      objectRichcompare identical bool (match own "__eq__" with | some m => m.run x y | none => objEq) (fun _ => .ok true) op⟩
    meth1 := fun n => (scriptOf j n).map fun (o, k) => fun x =>
      match runScript o k n x with
      | .error e => .error e
      | .ok (.val s) => .ok s
      | .ok .notImplemented => .ok "NotImplemented" }

def halves (n : Int) : String :=
  let s := if n < 0 then "-" else ""
  s!"{s}{n.natAbs / 2}.{if n.natAbs % 2 == 0 then "0" else "5"}"

/-- The type `int`, for operands of the test: the right one is positive for `//`, `%` and shifts, and 1 or 2 for `/`. -/
def intTy : Ty String :=
  let two (f : Int → Int → String) : String → String → Py (Ret String) := fun x y =>
    match x.toInt?, y.toInt? with
    | some a, some b => .ok (.val (f a b))
    | _, _ => .ok .notImplemented
  let bits (f : Nat → Nat → Nat) (a b : Int) : String :=
    let m := 2 ^ 80
    let r := f (a.emod m).toNat (b.emod m).toNat
    toString (if r ≥ m / 2 then (r : Int) - m else r)
  let nb : Nb → Option (String → String → Py (Ret String))
    | .or => some (two (bits (· ||| ·)))
    | .xor => some (two (bits (· ^^^ ·)))
    | .and => some (two (bits (· &&& ·)))
    | .lshift => some (two fun a b => toString (a * 2 ^ b.toNat))
    | .rshift => some (two fun a b => toString (a.fdiv (2 ^ b.toNat)))
    | .subtract => some (two fun a b => toString (a - b))
    | .matmul => none
    | .floordiv => some (two fun a b => toString (a.fdiv b))
    | .truediv => some (two fun a b => halves (if b == 1 then 2 * a else a))
    | .mod => some (two fun a b => toString (a.fmod b))
  let one (f : Int → Int) : Option (String → Py String) := some fun x => .ok (toString (f (x.toInt?.getD 0)))
  { name := "int"
    nb := fun s => (nb s).map (⟨100, ·⟩)
    inb := fun _ => none
    un := fun
      | .negative => one (- ·)
      | .positive => one id
      | .absolute => one fun a => a.natAbs
      | .invert => one fun a => -a - 1
    rich := some fun op => two fun a b =>
      let r : Bool := match op with
        | .lt => decide (a < b)
        | .le => decide (a ≤ b)
        | .eq => decide (a = b)
        | .ne => decide (a ≠ b)
        | .gt => decide (a > b)
        | .ge => decide (a ≥ b)
      if r then "True" else "False" }

def runTable (j : Json) : Except String Json := do
  let name ← (← field j "name").getStr?
  let rel ← (← field j "rel").getStr?
  let identical ← (← field j "identical").getBool?
  let x ← (← field j "x").getStr?
  let y ← (← field j "y").getStr?
  let a ← field j "a"
  let b ← field j "b"
  let R : Rel String := ⟨rel == "same", rel != "other", identical, fun b => if b then "True" else "False"⟩
  let na ← (← field j "na").getStr?
  let nb ← (← field j "nb").getStr?
  let A := clsOf a na identical
  let B := clsOf b (if rel == "same" then na else nb) identical
  let foreign : Cls String := ⟨"", fun _ => none, fun _ => none⟩
  let D : Operands String :=
    match a.isNull, b.isNull with
    | true, true => ⟨intTy, intTy, R⟩
    | true, false => ⟨intTy, heapTy B (heapPair foreign B R), R⟩
    | false, true => ⟨heapTy A (heapPair A foreign R), intTy, R⟩
    | false, false => classes A B R
  let two := (binaryTable.map fun l => (l.name, l.body)) ++ (inplaceTable.map fun l => (l.name, l.body)) ++
    compareTable.map fun l => (l.name, l.body)
  let out ← match two.lookup name, (unaryTable.map fun l => (l.name, l.body)).lookup name with
    | some f, _ => pure (f String D x y)
    | none, some f => pure (f String D x)
    | none, none => throw s!"no line for {name}"
  pure (encPy toJson out)

end PyLean.CoreLibs.Operator.Table
