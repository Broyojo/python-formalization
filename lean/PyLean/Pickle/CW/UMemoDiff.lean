import PyLean.Pickle.CW.Diff
import PyLean.Pickle.CW.Heap

/-! The handler of `difftest/pickle_umemo_diff.py`: operations on three unpicklers and their memos. -/

namespace PyLean.Pickle.CW.UM
open Lean PyLean

/-- `__dict__` without `persistent_load`; the generic functions of the test's subclass -/
abbrev Attrs := List (String × Nat)
def noAttr (n : String) : Exc := .py (.named "AttributeError" ("'U' object has no attribute '" ++ n ++ "'"))
def nameOf : Name → String | .str n => n | .other _ => ""
def genGet (n : Name) (a : Option Nat) (s : Attrs) : Except Exc Nat × Option Nat × Attrs :=
  (match s.lookup (nameOf n) with | some v => .ok v | none => if nameOf n = "persistent_load" then .ok 999999 else .error (noAttr (nameOf n)), a, s)
def genSet (n : Name) (v a : Option Nat) (s : Attrs) : Except Exc Unit × Option Nat × Attrs := match v with
  | some v => (.ok (), a, (nameOf n, v) :: s.filter (·.1 ≠ nameOf n))
  | none => if (s.lookup (nameOf n)).isSome then (.ok (), a, s.filter (·.1 ≠ nameOf n)) else (.error (noAttr (nameOf n)), a, s)
def itemsJ (d : List (Nat × Nat)) : Json := toJson (d.map fun e => [e.1, e.2])
def zeroKey : Arg → Bool | .dict l => l.any (·.1 = some 0) | _ => false
def intOf (j : Json) : Option Int := match j with | .num ⟨n, 0⟩ => some n | _ => none

def run (j : Json) : Except String Json := do
  let fresh : Memo := ⟨some (blank 32), 32, 0, none⟩
  let mut h : Memos := fun _ => fresh
  let mut at' : List (Nat × Option Nat × Attrs) := [(0, none, []), (1, none, []), (2, none, [])]
  let mut out : Array Json := #[]
  for op in (← (← j.getObjVal? "ops").getArr?) do
    let k ← (← op.getObjVal? "op").getStr?
    let p ← (← op.getObjVal? "u").getNat?
    let u := h p
    let mut r : Json := .null
    match k with
    | "put" =>
      let i ← (← op.getObjVal? "i").getNat?
      let v ← (← op.getObjVal? "v").getNat?
      if u.size = 0 ∧ i = 0 then r := "skip"
      else match put u i v with
        | .ok w => h := upd h p w; r := okJ (toJson v)
        | .error e => r := excJ e
    | "memoize" =>
      let v ← (← op.getObjVal? "v").getNat?
      if u.size = 0 then r := "skip"
      else match put u u.len v with
        | .ok w => h := upd h p w; r := okJ (toJson v)
        | .error e => r := excJ e
    | "get" =>
      let x := get u (← (← op.getObjVal? "i").getNat?)
      h := upd h p x.2
      r := resJ (x.1.map toJson)
    | "copy" => r := okJ (itemsJ (copy (h (getMemo p).unpickler)))
    | "reduce" => let x := reduce (h (getMemo p).unpickler); r := okJ (Json.arr #[toJson x.1, Json.arr (x.2.map itemsJ).toArray])
    | "clear" => h := clear h (getMemo p); r := okJ .null
    | "set" =>
      let v ← op.getObjVal? "v"
      let a ← match v with
        | .null => pure Arg.delete
        | .str n => pure (.other n)
        | .num ⟨q, _⟩ => pure (.proxy (getMemo q.toNat))
        | .arr l => pure (.dict (l.toList.map fun e => match e with | .arr #[a, b] => (intOf a, b.getNat?.toOption.getD 0) | _ => (none, 0)))
        | _ => throw "set"
      if u.size = 0 ∧ zeroKey a then r := "skip"
      else
        let m := h
        let at0 : UHeap := { cells := fun a => if a < 3 then (m a).arr else none, own := fun q => (if q < 3 then some q else none, (m q).size, (m q).len, (m q).dict), next := 3 }
        let x := setMemoAt put at0 p a
        h := mem x.2
        r := resJ (x.1.map fun _ => .null)
    | "getattr" =>
      let (a, s) := (at'.lookup p).getD (none, [])
      let x := getattr genGet (.str (← (← op.getObjVal? "n").getStr?)) a s
      r := resJ (x.1.map toJson)
    | _ =>
      let (a, s) := (at'.lookup p).getD (none, [])
      let x := setattr genSet (.str (← (← op.getObjVal? "n").getStr?)) (match op.getObjVal? "v" with | .ok (.num ⟨v, _⟩) => some v.toNat | _ => none) a s
      at' := (p, x.2) :: at'.filter (·.1 ≠ p)
      r := resJ (x.1.map fun _ => .null)
    out := out.push (Json.arr (#[r] ++ ((List.range 3).map fun q => Json.arr #[toJson (h q).size, itemsJ (copy (h q))]).toArray))
  return Json.arr out
end PyLean.Pickle.CW.UM
