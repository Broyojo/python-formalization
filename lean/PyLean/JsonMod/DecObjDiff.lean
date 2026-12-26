import PyLean.DiffCore
import PyLean.JsonMod.DecObjTape

/-! The cases `obj.*` of `difftest/json_obj_diff.py`. A result is the outcome, exceptions included, and the log. -/

namespace PyLean.JsonMod.DecObj

open Lean PyLean PyLean.JsonMod PyLean.Diff

def encS (s : PStr) : Json := Json.arr (s.toArray.map toJson)

partial def encTV : TV → Json
  | .none => Json.null
  | .int i => Json.mkObj [("i", toJson (toString i))]
  | .bool b => toJson b
  | .str t => Json.mkObj [("s", encS t)]
  | .glob s => Json.mkObj [("g", toJson s)]
  | .ext n => Json.mkObj [("e", toJson n)]
  | .tup a b => Json.mkObj [("t", Json.arr #[encTV a, encTV b])]
  | .list t => Json.mkObj [("l", Json.arr (items t))]
  | .dict t => Json.mkObj [("d", Json.arr (items t))]
  | t => Json.arr (items t)
where items : TV → Array Json
  | .cons a t => #[encTV a] ++ items t
  | _ => #[]

partial def decTV (j : Json) : Except String TV := do
  match j with
  | .null => return .none
  | .bool b => return .bool b
  | _ =>
    match j.getObjVal? "i", j.getObjVal? "s", j.getObjVal? "g", j.getObjVal? "e", j.getObjVal? "t" with
    | .ok i, _, _, _, _ => match (← i.getStr?).toInt? with
      | some i => return .int i
      | none => throw "bad int"
    | _, .ok s, _, _, _ => return .str (← (← s.getArr?).toList.mapM (·.getNat?))
    | _, _, .ok g, _, _ => return .glob (← g.getStr?)
    | _, _, _, .ok e, _ => return .ext (← e.getNat?)
    | _, _, _, _, .ok t => match (← t.getArr?).toList with
      | [a, b] => return .tup (← decTV a) (← decTV b)
      | _ => throw "bad pair"
    | _, _, _, _, _ => throw "bad value"

def decAct (j : Json) : Except String Act := do
  match j.getObjVal? "ret", j.getObjVal? "stop", j.getObjVal? "ve", j.getObjVal? "err" with
  | .ok v, _, _, _ => return .ret (← decTV v)
  | _, .ok v, _, _ => return .stop (← decTV v)
  | _, _, .ok m, _ => return .valueError (← m.getStr?)
  | _, _, _, .ok n => return .err (← n.getNat?)
  | _, _, _, _ => throw "bad act"

def encExn (supp : Bool) : Exn TV → Json
  | .stop v => Json.mkObj [("stop", encTV v)]
  | .decode e b => Json.mkObj ([("jde", Json.arr #[encTV e.msg, encS e.doc, encTV e.pos, toJson (toString e.lineno), encTV e.colno,
      encS e.text])] ++ if supp then [("from_none", toJson b)] else [])
  | .py e => Json.mkObj [("exc", toJson e.className), ("msg", toJson e.message)]
  | .obj e => Json.mkObj [("err", encTV e)]
  | .fuel => Json.mkObj [("fuel", toJson true)]

def outJson {α : Type} (enc : α → Json) (r : Except (Exn TV) α × St) (supp : Bool := true) : Json :=
  let v := match r.1 with
    | .ok v => Json.mkObj [("ret", enc v)]
    | .error e => encExn supp e
  Json.mkObj [("ok", Json.arr #[v, Json.arr (r.2.log.reverse.toArray.map encTV)])]

def encEnd (p : TV × Int) : Json := Json.arr #[encTV p.1, toJson (toString p.2)]

def suggestTable (k : String) : Option String := [("object_hok", "object_hook"), ("stric", "strict")].lookup k

def runObj (fn : String) (j : Json) : Except String Json := do
  let val (k : String) : Except String TV := do decTV (← field j k)
  let str (k : String) : Except String PStr := do return (← (← field j k).getArr?).toList (α := Json) |>.filterMap (·.getNat?.toOption)
  let int (k : String) : Except String Int := do
    match (← getStr j k).toInt? with
    | some i => return i
    | none => throw "bad int"
  let st : St := ⟨← (← (← field j "tape").getArr?).toList.mapM decAct, []⟩
  let W := tape (← getNat j "lim")
  let self : TV := .ext 0
  match fn with
  | "obj.jde_init" => return outJson encTV (jdeInit W self (← val "msg") (← str "s") (← val "pos") st)
  | "obj.jde_reduce" =>
    return outJson (fun (c, m, d, p) => Json.arr #[encTV c, encTV m, encTV d, encTV p]) (jdeReduce W self st)
  | "obj.object" =>
    let s ← str "s"
    return outJson encEnd (jsonObject W (s.length + 1) s (← int "end") (← val "strict") (← val "scan") (← val "ohook") (← val "phook") st)
  | "obj.array" =>
    let s ← str "s"
    return outJson encEnd (jsonArray W (s.length + 1) s (← int "end") (← val "scan") (← val "ahook") st)
  | "obj.raw_decode" =>
    let idx ← match j.getObjVal? "idx" with
      | .ok v => some <$> decTV v
      | .error _ => pure none
    return outJson (fun (a, b) => Json.arr #[encTV a, encTV b]) (rawDecode W self (← str "s") idx st)
  | "obj.decode" => return outJson encTV (decode W self (← str "s") st)
  | "obj.init" =>
    let args ← (← (← field j "args").getArr?).toList.mapM decTV
    let kws ← (← (← field j "kws").getArr?).toList.mapM fun p => do
      match (← p.getArr?).toList with
      | [k, v] => return (← k.getStr?, ← decTV v)
      | _ => throw "bad keyword"
    return outJson encTV (callInit W suggestTable self args kws st)
  | "obj.const" =>
    return Json.mkObj [("ok", match constantsGet (← str "s") with
      | none => toJson "KeyError"
      | some x => toJson (if x.isNaN then "nan" else if x = Binary64.F64.inf false then "inf"
          else if x = Binary64.F64.inf true then "-inf" else "?"))]
  | "obj.real" =>
    let W := real (← getNat j "lim") (← val "strict") (← val "ohook") (← val "phook") (← val "ahook") 40
    return outJson encTV (decode W (.glob "decoder") (← str "s") st) false
  | _ => throw s!"unknown fn {fn}"

end PyLean.JsonMod.DecObj
