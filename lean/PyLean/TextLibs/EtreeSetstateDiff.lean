import PyLean.DiffCore
import PyLean.TextLibs.EtreeSetstate

/-! Differential-testing cases for `Element.__setstate__` with an exact dict, `difftest/mend3_setstate_diff.py`. An object is its number. -/

namespace PyLean.TextLibs.Setstate

open Lean PyLean PyLean.Diff

def natOf (j : Json) : Except String Nat := do let n ← j.getInt?; pure n.toNat

def resultObj (r : Option PyExc) (l : List (String × Json)) : Json :=
  Json.mkObj [("ok", Json.mkObj (("err", match r with | none => .null | some e => toJson [e.className, e.message]) :: l))]

def run (j : Json) : Except String Json := do
  let objs ← (← field j "objs").getArr?
  let get (i : Nat) (k : String) : Json := ((objs.getD i .null).getObjVal? k).toOption.getD .null
  let E : Env Nat := {
    pyNone := 0
    exactList := fun i => get i "kind" == "list"
    items := fun i => match (get i "items").getArr? with
      | .ok a => some (a.toList.map fun x => (x.getInt?.toOption.getD 0).toNat)
      | .error _ => none
    isElement := fun i => get i "kind" == "elem"
    typeName := fun i => (get i "name").getStr?.toOption.getD ""
    suggest := fun s => match (j.getObjVal? "suggest").toOption.bind fun t => (t.getObjVal? s).toOption with
      | some (.str t) => some t
      | _ => none }
  let init ← (← (← field j "init").getArr?).toList.mapM natOf
  let el : El Nat := { tag := init.getD 0 0, text := (init.getD 1 0, false), tail := (init.getD 2 0, false), attrib := some (init.getD 3 0), children := init.drop 4 }
  let d ← (← (← field j "d").getArr?).toList.mapM fun p => do
    let a ← p.getArr?
    let k : Key := match a.getD 0 .null with
      | .str s => .str s
      | _ => .other
    pure (k, ← natOf (a.getD 1 .null))
  let (e, r) := setstate E el d
  pure (resultObj (match r with | .ok _ => none | .error x => some x) [("tag", toJson e.tag), ("text", toJson [toJson e.text.1, toJson e.text.2]),
    ("tail", toJson [toJson e.tail.1, toJson e.tail.2]), ("attrib", match e.attrib with | none => .null | some a => toJson a), ("children", toJson e.children)])

end PyLean.TextLibs.Setstate
