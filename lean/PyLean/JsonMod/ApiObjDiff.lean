import PyLean.JsonMod.DecObjDiff
import PyLean.JsonMod.ApiObjTape

/-! The cases `api.*` of `difftest/json_api_diff.py`. A result is the outcome, exceptions included, and the log. -/

namespace PyLean.JsonMod.ApiObj

open Lean PyLean PyLean.JsonMod PyLean.JsonMod.DecObj PyLean.Diff

partial def decV (j : Json) : Except String TV := do
  match j.getObjVal? "b" with
  | .ok b => return bytesTV (← (← b.getArr?).toList.mapM (·.getNat?))
  | .error _ => decTV j

def decA (j : Json) : Except String Act := do
  match j.getObjVal? "ret" with
  | .ok v => return .ret (← decV v)
  | .error _ => decAct j

def suggestKw (k : String) : Option String := [("sort_key", "sort_keys"), ("stric", "strict")].lookup k

def runApi (fn : String) (j : Json) : Except String Json := do
  let kws ← (← (← field j "kws").getArr?).toList.mapM fun p => do
    match (← p.getArr?).toList with
    | [k, v] => return (← k.getStr?, ← decV v)
    | _ => throw "bad keyword"
  let st : St := ⟨← (← (← field j "tape").getArr?).toList.mapM decA, []⟩
  let W := itape (← getNat j "lim") suggestKw
  let x ← decV (← field j "x")
  let fp : TV := .ext 0
  let get (k : String) (d : TV) : TV := (kws.lookup k).getD d
  let rest (ps : List String) := kws.filter fun p => !ps.contains p.1
  let d := dumpDefaults W
  let da : DumpArgs TV := {
    skipkeys := get "skipkeys" d.skipkeys, ensureAscii := get "ensure_ascii" d.ensureAscii
    checkCircular := get "check_circular" d.checkCircular, allowNan := get "allow_nan" d.allowNan, cls := get "cls" d.cls
    indent := get "indent" d.indent, separators := get "separators" d.separators, default := get "default" d.default
    sortKeys := get "sort_keys" d.sortKeys, kw := rest ("cls" :: encParams) }
  let l := loadDefaults W
  let la : LoadArgs TV := {
    cls := get "cls" l.cls, objectHook := get "object_hook" l.objectHook, parseFloat := get "parse_float" l.parseFloat
    parseInt := get "parse_int" l.parseInt, parseConstant := get "parse_constant" l.parseConstant
    objectPairsHook := get "object_pairs_hook" l.objectPairsHook, arrayHook := get "array_hook" l.arrayHook
    kw := rest ("cls" :: initParams.filter (· ≠ "strict")) }
  match fn with
  | "api.dumps" => return outJson encTV (dumps W x da st)
  | "api.dump" => return outJson (fun _ => Json.null) (dump W (st.tape.length + 3) x fp da st)
  | "api.detect" => return outJson encTV (detect W x st)
  | "api.loads" => return outJson encTV (loads W x la st)
  | "api.load" => return outJson encTV (load W fp la st)
  | _ => throw s!"unknown fn {fn}"

end PyLean.JsonMod.ApiObj
