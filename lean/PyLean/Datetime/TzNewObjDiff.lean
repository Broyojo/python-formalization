import PyLean.Datetime.DiffObj
import PyLean.Datetime.TzNewObj

/-! Difftest handler for the `tzn_new` cases of `difftest/datetime_tznew_diff.py`: `timezone(offset, name)` on scripted objects. -/

namespace PyLean.Datetime.TzNew

open Lean PyLean PyLean.Diff

abbrev Log := List String

/-- A `timedelta` object, or another one: `type` is the name of its type, `isDelta` what `isinstance` finds. -/
inductive Off where
  | td (o : TdObj Log)
  | other (type : String) (isDelta : Py Bool) (truth ge le : Log → Py Bool × Log)

structure Name where
  type : String
  isStr : Py Bool
  exact : Bool

/-- "inh" (not overridden), "t", "f", "n" (`NotImplemented`: the other operand answers with the values) or "r"; each logs its call. -/
def how (j : Json) (key : String) (byVal : Bool) : Except String (Option (Log → Py Bool × Log)) := do
  let r : Option (Py Bool) ← match ← getStr j key with
    | "inh" => pure none
    | "t" => pure (some (.ok true))
    | "f" => pure (some (.ok false))
    | "n" => pure (some (.ok byVal))
    | _ => pure (some (.error (.named "RuntimeError" key)))
  return r.map fun r log => (r, log ++ [key])

def isinst (j : Json) : Except String (Py Bool) := do
  match ← getStr j "is" with
  | "t" => pure (.ok true)
  | "f" => pure (.ok false)
  | _ => pure (.error (.named "RuntimeError" "class"))

def decOff (j : Json) : Except String Off := do
  match j.getObjVal? "td" with
  | .ok v =>
    let d ← decDelta v
    let r : Option (Log → Py String × Log) ← match j.getObjVal? "repr" with
      | .error _ => pure none
      | .ok .null => pure (some fun l => (.error (.named "RuntimeError" "repr"), l ++ ["repr"]))
      | .ok t => do
        let t ← t.getStr?
        if ← getBool j "inhrepr" then pure (some fun l => (.ok t, l)) else pure (some fun l => (.ok t, l ++ ["repr"]))
    return .td ⟨d, ← how j "b" d.bool, ← how j "g" (d.richPy .ge tzMin), ← how j "l" (d.richPy .le tzMax), r⟩
  | .error _ =>
    let f (k : String) : Except String (Log → Py Bool × Log) := return (← how j k true).getD fun l => (.ok true, l)
    return .other (← getStr j "type") (← isinst j) (← f "b") (← f "g") (← f "l")

def world : TzWorld Log Off Name where
  isDelta o l := match o with | .td _ => (.ok true, l) | .other _ i _ _ _ => (i, l)
  isStr n l := (n.isStr, l)
  truth o l := match o with | .td o => tdWorld.truth (some o) l | .other _ _ f _ _ => f l
  minLe o l := match o with | .td o => tdWorld.minLe (some o) l | .other _ _ _ f _ => f l
  leMax o l := match o with | .td o => tdWorld.leMax (some o) l | .other _ _ _ _ f => f l
  repr o l := match o with | .td o => tdWorld.repr (some o) l | .other .. => (.ok "FAKE", l ++ ["repr"])

def worldC : TzCWorld Log Off Name where
  fields o := match o with | .td o => some o.val | .other .. => none
  isStr n := n.exact
  offsetType o := match o with | .td _ => "" | .other t .. => t
  nameType n := n.type
  isUtcOffset _ := false
  utcOffset_zero := by simp
  repr o l := match o with | .td o => tdWorldC.repr (some o) l | .other .. => (.ok "FAKE", l ++ ["repr"])

def run (_fn : String) (j : Json) : Except String Json := do
  let off ← decOff (← field j "off")
  let name ← match j.getObjVal? "name" with
    | .error _ => pure none
    | .ok n => do pure (some (⟨← getStr n "type", ← isinst n, ← getBool n "exact"⟩ : Name))
  let (r, log) := if (← getStr j "impl") = "c" then tzNewObjC worldC off name [] else tzNewObj world off name []
  let enc : TzRes Off Name → Json := fun r => match r with
    | .utc => "utc"
    | .fresh _ n => toJson ["new", if n.isSome then "named" else "none"]
  return .mkObj [("ok", .mkObj [("r", encPy enc r), ("log", toJson log)])]

end PyLean.Datetime.TzNew
