import PyLean.DiffCore
import PyLean.JsonMod.AnyTape

/-! The cases of the difftests that use `difftest/scripted.py`. A result is the outcome, exceptions included, and the log. -/

namespace PyLean.JsonMod.Any

open Lean PyLean PyLean.JsonMod PyLean.Diff
open PyLean.JsonMod.DecObj (JM Exn Out)

def encS (s : PStr) : Json := Json.arr (s.toArray.map toJson)

partial def encV : V → Json
  | .none => Json.null
  | .bool b => toJson b
  | .int i => Json.mkObj [("i", toJson (toString i))]
  | .str t => Json.mkObj [("s", encS t)]
  | .bytes t => Json.mkObj [("b", encS t)]
  | .flag n => Json.mkObj [("f", toJson n)]
  | .glob s => Json.mkObj [("g", toJson s)]
  | .ext n => Json.mkObj [("e", toJson n)]
  | .tup t => Json.mkObj [("t", Json.arr (t.items.toArray.map encV))]
  | .list t => Json.mkObj [("l", Json.arr (t.items.toArray.map encV))]
  | .bound o n => Json.mkObj [("m", Json.arr #[encV o, toJson n])]
  | .it _ => Json.mkObj [("it", toJson true)]
  | t@(.cons _ _) => Json.arr (t.items.toArray.map encV)
  | .nil => Json.arr #[]

def decS (j : Json) : Except String PStr := do (← j.getArr?).toList.mapM (·.getNat?)

partial def decV (j : Json) : Except String V := do
  match j with
  | .null => return .none
  | .bool b => return .bool b
  | _ =>
    match (← j.getObj?).toList with
    | [("i", v)] => match (← v.getStr?).toInt? with
      | some i => return .int i
      | none => throw "bad int"
    | [("s", v)] => return .str (← decS v)
    | [("b", v)] => return .bytes (← decS v)
    | [("f", v)] => return .flag (← v.getNat?)
    | [("g", v)] => return .glob (← v.getStr?)
    | [("e", v)] => return .ext (← v.getNat?)
    | [("t", v)] => return .tup (.chain (← (← v.getArr?).toList.mapM decV))
    | [("l", v)] => return .list (.chain (← (← v.getArr?).toList.mapM decV))
    | _ => throw "bad value"

def decAct (j : Json) : Except String Act := do
  match (← j.getObj?).toList with
  | [("ret", v)] => return .ret (← decV v)
  | [("stop", v)] => return .stop (← decV v)
  | [("exc", v)] => match (← v.getArr?).toList with
    | [c, m] => return .exc (← c.getStr?) (← m.getStr?)
    | _ => throw "bad exc"
  | [("err", v)] => return .err (← v.getNat?)
  | _ => throw "bad act"

def encExn : Exn V → Json
  | .stop v => Json.mkObj [("stop", encV v)]
  | .decode _ _ => Json.mkObj [("jde", toJson true)]
  | .py e => Json.mkObj [("exc", toJson e.className), ("msg", toJson e.message)]
  | .obj e => Json.mkObj [("err", encV e)]
  | .fuel => Json.mkObj [("fuel", toJson true)]

def encLog (s : St) : Json := Json.arr (s.log.reverse.toArray.map encV)

def outJson {α : Type} (enc : α → Json) (r : Out St V α) : Json :=
  let v := match r.1 with
    | .ok v => Json.mkObj [("ret", enc v)]
    | .error e => encExn e
  Json.mkObj [("ok", Json.arr #[v, encLog r.2])]

def getSt (j : Json) : Except String St := do
  return { tape := ← (← (← field j "tape").getArr?).toList.mapM decAct }

def getV (j : Json) (k : String) : Except String V := do decV (← field j k)
def getS (j : Json) (k : String) : Except String PStr := do decS (← field j k)

end PyLean.JsonMod.Any
