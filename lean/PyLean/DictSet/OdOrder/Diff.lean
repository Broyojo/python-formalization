import PyLean.DiffCore
import PyLean.DictSet.OdOrder.World

/-! The cases of difftest/dictset_odict_order.py: a program of operations on several ods and dicts of World.lean, with keys that are equal
if they are congruent modulo 10. It answers with the outcome of each operation, and the items of all ods and dicts at the end. -/

namespace PyLean.DictSet.OdObj.Order

open Lean PyLean PyLean.JsonMod PyLean.Diff
open PyLean.JsonMod.DecObj (JM Exn Out raise)

def dfN : Ob Nat → Ob Nat
  | .atom a => .atom (a % 10)
  | a => a
def dfH : Ob Nat → Int
  | .atom a => (a % 10 % 4 : Nat)
  | _ => 0
/-- The entries are looked up from the last to the first; a dict grows with every fifth new key. -/
def dfC : Cfg Nat := ⟨fun a b => decide (dfN a = dfN b), dfH, fun a b => decide (a = b), fun l _ => (List.range l.length).reverse,
  fun d => if d.ents.length % 5 == 0 then some (3 + d.ents.length / 5) else none⟩

/-- See `rebuild` in Copy.lean. -/
def rebuildD (t : Ob Nat) : M Nat (Ob Nat) :=
  match t.toList with
  | [cls, .nil, .none, .none, items] => do
    let y ← (world dfC).call0 cls
    addPairsP (world dfC) 100 y items
    return y
  | _ => raise .fuel

partial def encO : Ob Nat → Json
  | .atom n => toJson n
  | .none => .null
  | .nil => Json.arr #[]
  | .notImpl => "NI"
  | .bool b => toJson b
  | .od _ => "od"
  | a@(.cons _ _) => Json.arr (a.toList.toArray.map encO)
  | _ => "?"

def lawArg (names : Array Nat) (j : Json) : Except String (Ob Nat) := do
  match j with
  | .arr l => return .lst (.ofList (← l.toList.mapM fun p => do
      let a ← p.getArr?
      return .pair (.atom (← a[0]!.getNat?)) (.atom (← a[1]!.getNat?))))
  | j => return .od (names[← j.getNat?]!)

def runOrder (j : Json) : Except String Json := do
  let mut s : S Nat := ⟨fun _ => ⟨false, zeroF, ⟨[], 0, 0⟩⟩, 0, fun _ => {}, 0, ⟨false, none, 0, 0⟩, 0, 0⟩
  let mut names : Array Nat := #[]
  let mut out : Array Json := #[]
  let W := world dfC
  for c in ← (← j.getObjVal? "ops").getArr? do
    let a ← c.getArr?
    let op ← a[0]!.getStr?
    let nat (i : Nat) := a[i]!.getNat?
    let od : Except String (Ob Nat) := return .od (names[← nat 1]!)
    let W1 : Except String _ := return (W.od (← od))
    let listOf (p : M Nat (Option (NewIter (Ob Nat)))) : M Nat (Ob Nat) := do
      match ← p with
      | none => raise .fuel
      | some x => return .ofList (← toEnd dfC (← ofNew x) 100)
    let W0 := world0 dfC
    let p : M Nat (Ob Nat) ← match op with
      | "new" => pure (newOdP W)
      | "dict" => pure (newObj false)
      | "dset" => do
        let i := names[← nat 1]!; let k := .atom (← nat 2); let v := .atom (← nat 3)
        pure (do dictSetD dfC i k v (dfH k); return .none)
      | "ddel" => do
        let i := names[← nat 1]!; let k := Ob.atom (← nat 2)
        pure (do return ((← (odW dfC i 0).ow.dictPop k (dfH k)).getD .none))
      | "set" => do
        let w ← W1; let k := .atom (← nat 2); let v := .atom (← nat 3)
        pure (do setItemP w 100 k v; return .none)
      | "setdefault" => do pure (setdefaultP W 100 (← od) (.atom (← nat 2)) (.atom (← nat 3)))
      | "pop" => do pure (popP (← W1) 100 (.atom (← nat 2)) (a[3]!.getNat?.toOption.map .atom))
      | "move" => do pure (moveP W 100 (← od) (.atom (← nat 2)) (← a[3]!.getBool?))
      | "update" => do pure (updateP W 100 (← od) [← lawArg names a[2]!] none)
      | "copy" => do pure (copyP W 100 (← od))
      | "reduce" => do
        let o ← od
        pure (do rebuildD (← reduceP W o))
      | "cmp" => do pure (richcompareP W 100 (← od) (.od (names[← nat 2]!)) (if ← a[3]!.getBool? then .eq else .ne))
      | "iter" => do
        let o ← od
        let rev ← a[3]!.getBool?
        pure (listOf (match ← nat 2 with
        | 0 => if rev then some <$> odictReversedP W0 o else some <$> odictIterP W0 o
        | 1 => if rev then keysReversedP W0 (some o) else keysIterP W0 (some o)
        | 2 => if rev then itemsReversedP W0 (some o) else itemsIterP W0 (some o)
        | _ => if rev then valuesReversedP W0 (some o) else valuesIterP W0 (some o)))
      | _ => throw s!"op {op}"
    let (r, s') := p s
    s := s'
    match r with
    | .ok r =>
      if let .od i := r then names := names.push i
      out := out.push (encO r)
    | .error (.obj (.cons (.str n) k)) => out := out.push (Json.arr #["raise", n, encO k])
    | .error _ => out := out.push "error"
  let mut dump : Array Json := #[]
  for i in names do
    if (s.obj i).isOd then
      let one (kind : Kind) := match (do toEnd dfC (← ofNew (← iterNewP (world0 dfC) (.od i) kind)) 100 : M Nat (List (Ob Nat))) s with
        | (.ok l, _) => Json.arr (l.toArray.map encO)
        | _ => "error"
      dump := dump.push (Json.arr #[one ⟨true, true, false⟩, one ⟨true, false, true⟩])
    else dump := dump.push (Json.arr ((live (s.obj i).d.ents).toArray.map fun p => Json.arr #[encO p.1, encO p.2]))
  return Json.mkObj [("ok", Json.arr #[Json.arr out, Json.arr dump])]

end PyLean.DictSet.OdObj.Order
