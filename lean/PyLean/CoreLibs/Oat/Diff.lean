import PyLean.DiffCore
import PyLean.CoreLibs.Oat.Real

/-! Difftest of Oat, difftest/corelibs_oat.py -/

namespace PyLean.CoreLibs.Oat.Diff

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt PyLean.CoreLibs.Oat PyLean.CoreLibs.Oat.Real

def nats (j : Json) : Except String (List Nat) := do (← j.getArr?).toList.mapM fun x => x.getNat?
def dec (j : Json) : Except String V := do
  let k ← j.getArrVal? 0 >>= Json.getStr?
  let a := j.getArrVal? 1
  match k with
  | "none" => return .none | "i" => return .i (← a >>= Json.getInt?) | "o" => return .o (← a >>= Json.getNat?) | "k" => return .k (← a >>= Json.getNat?) | "d" => return .d (← a >>= Json.getNat?)
  | "s" => return .s (← a >>= nats) | "ss" => return .ss (← a >>= nats)
  | _ => throw k
def dec? (j : Json) : Except String (Option V) := match j with | .null => return none | j => some <$> dec j
def decAct (j : Json) : Except String Act := do
  match j.getArrVal? 0 with
  | .ok (.str "exc") => return .exc (← j.getArrVal? 1 >>= Json.getStr?)
  | _ => return .val (← dec (← j.getArrVal? 1))
def showDict (l : List (V × V)) : String := "{" ++ ", ".intercalate (l.map fun p => s!"{shows p.1}: {shows p.2}") ++ "}"
def go (j : Json) : Except String Json := do
  let mut C : Array Ob := #[]
  for o in (← (← j.getObjVal? "objs").getArr?) do
    let str (k : String) : Except String String := do (← o.getObjVal? k).getStr?
    let opt (k : String) : Except String (Option Act) := do match ← o.getObjVal? k with | .null => return none | j => some <$> decAct j
    let attrs ← (← (← o.getObjVal? "attrs").getArr?).toList.mapM fun p => do
      let n ← p.getArrVal? 0 >>= nats
      let k ← p.getArrVal? 1 >>= Json.getStr?
      let x ← p.getArrVal? 2
      let c ← if k = "data" then Cl.data <$> decAct x else Cl.plain <$> dec x
      return (n, c)
    let place := match ← str "place" with | "inline" => Place.inline | "managed" => .managed | "computed" => .computed | _ => .nowhere
    let raw := match ← str "raw" with | "usual" => Raw.usual | "cstr" => .cstr | "cget" => .cget | "nothing" => .nothing | _ => .readonly
    C := C.push { cls := ← str "cls", attrs, place, get := ← opt "get", set := ← opt "set", item := ← decAct (← o.getObjVal? "item"), setitem := ← decAct (← o.getObjVal? "setitem"), raw }
  let hook ← decAct (← j.getObjVal? "hook")
  let nd ← (← j.getObjVal? "dicts").getNat?
  let W := world C hook
  let mut s : St := { dicts := Array.replicate (nd + C.size) [], of := (List.range C.size).map (· + nd) }
  for o in (← (← j.getObjVal? "ops").getArr?) do
    let name ← (← o.getArrVal? 0).getStr?
    let args := (← o.getArr?).toList.drop 1
    let v (i : Nat) := dec (args.getD i .null)
    let v? (i : Nat) := dec? (args.getD i .null)
    let b (i : Nat) := nats (args.getD i .null)
    let int (i : Nat) := (args.getD i .null).getInt?
    let sh (p : L X St V) : L X St String := do let v ← p; return shows v
    let yes (p : L X St Bool) : L X St String := do let b ← p; return (if b then "1" else "0")
    let unit (p : L X St Unit) : L X St String := do p; return "0"
    let mut s0 := s
    if name = "setexc" ∨ name = "setstrexc" then
      let r := newEx (← (args.getD 2 .null).getStr?) (Osv.codes "set") s
      s0 := { r.2 with exc := some r.1 }
    if name = "dictptr" ∨ name = "weak" then
      s0 := { s with q := { size := ← int 0, dictOff := ← int 1, basic := ← int 2, item := ← int 3, weakOff := ← int 4, isType := (← int 5) = 1, static := (← int 6) = 1 } }
    let off (p : Int) : String := let d := (p - 4096) % 2 ^ 64; toString (if d < 2 ^ 63 then d else d - 2 ^ 64)
    let one : Except String (L X St String) := do match name with
      | "getstr" => return sh (fns.getString W (← v 0) (← b 1))
      | "hasstre" => return yes (fns.hasStringE W (← v 0) (← b 1))
      | "hasstr" => return yes (fns.hasString W (← v 0) (← b 1))
      | "setstr" => return unit (fns.setString W (← v 0) (← b 1) (← v? 2))
      | "delstr" => return unit (fns.delString W (← v 0) (← b 1))
      | "setstrexc" => return unit (fns.delString W (← v 0) (← b 1))
      | "getid" => return sh (fns.getId W (← v 0) (← b 1))
      | "getref" => return sh (fns.getStackRef W (← v 0) (← v 1))
      | "optstr" => do let x ← v 0; let n ← b 1; return (do let r ← fns.optString W x n; return match r with | none => "0" | some r => "1 " ++ shows r)
      | "hase" => return yes (fns.hasE W (← v 0) (← v 1))
      | "has" => return yes (fns.has W (← v 0) (← v 1))
      | "set" => return unit (fns.set W (← v 0) (← v 1) (← v? 2))
      | "del" => return unit (fns.del W (← v 0) (← v 1))
      | "setexc" => return unit (fns.del W (← v 0) (← v 1))
      | "gget" => return sh (fns.genericGet W (← v 0) (← v 1))
      | "gset" => return unit (fns.genericSet W (← v 0) (← v 1) (← v? 2))
      | "gsetdict" => return unit (fns.genericSetDict W (← v 0) (← v 1) (← v? 2) (← v? 3))
      | "setdict" => return unit (fns.setDict W (← v 0) (← v? 1) none)
      | "dictptr" => return withS fun s => return match fns.dictPtr W .q s with | none => "None" | some p => off p
      | "weak" => return withS fun s => return (let p := fns.weakPtr W .q s; if p = 7 then "static" else off p)
      | _ => throw name
    let p ← one
    match p.run 5000 s0 with
    | none => throw "steps"
    | some (.ok v, s1) => s := { s1 with log := s1.log.push s!"{name} -> {v}" }
    | some (.error (.new c m), s1) => s := { s1 with log := s1.log.push s!"{name} -> new {c}: {m}" }
    | some (.error (.out e), s1) => s := { s1 with log := s1.log.push s!"{name} -> {showEx s1 e}" }
    s := { s with exc := none, q := {} }
  for i in List.range C.size do
    if (C.getD i {}).place ≠ .nowhere then s := { s with log := s.log.push s!"o{i} {showDict (s.dicts.getD (s.of.getD i 0) [])}" }
  for i in List.range nd do s := { s with log := s.log.push s!"d{i} {showDict (s.dicts.getD i [])}" }
  return Json.mkObj [("ok", .arr (s.log.map .str))]
def handler : Handler := fun fn j => if fn = "run" then some (go j) else none
end PyLean.CoreLibs.Oat.Diff
