import PyLean.DiffCore
import PyLean.StrSearch.Diff
import PyLean.UnicodeObj.CharmapBuild
import PyLean.UnicodeObj.TranslateAll
import PyLean.UnicodeObj.CodecHandlers
import PyLean.UnicodeObj.CodecCharmapEnc

/-! Difftest handler for the `cmtr` slice (`fn` names start with `cmtr_`): `codecs.charmap_build`
with `EncodingMap.size()` and lookups through `codecs.charmap_encode`, and `str.translate` /
`PyUnicode_Translate` with every kind of table and handler. -/

namespace PyLean.UnicodeObj.CmTrDiff

open Lean PyLean PyLean.Diff PyLean.StrSearch PyLean.UnicodeObj.TrAll PyLean.UnicodeObj.CmBuild

def encStr (s : Str) : Json := toJson s

/-- What the table answers for one key. `lookup`, `key` and `index` raise a `LookupError`. -/
def getItem (j : Json) : Except String MapItem := do
  match ← getStr j "t" with
  | "none" => return .pyNone
  | "int" => return .int (← getInt j "v")
  | "bool" => return .int (if ← getBool j "v" then 1 else 0)
  | "str" => return .str (← getSeq j "s")
  | "bytes" | "float" => return .wrong
  | "lookup" | "key" | "index" | "value" | "sublookup" | "multi" | "subvalue" | "runtime" =>
    match excOfKind (← getStr j "t") with
    | some (e, l) => return .raises e l
    | none => throw "bad exc kind"
  | t => throw s!"bad item {t}"

/-- The table: a `list` gives its items below its length, a dict or a class its keys. -/
def getMapping (j : Json) : Except String Mapping := do
  let arr ← (← field j "table").getArr?
  let items ← arr.toList.mapM fun e => do
    let pair ← e.getArr?
    return (← pair[0]!.getNat?, ← getItem pair[1]!)
  return fun c => (items.lookup c).getD .missing

/-- A scripted handler, as `tr_handler` in the Python side. -/
def getScript (j : Json) : Except String TransCB := do
  let steps ← (← field j "script").getArr?
  let script ← steps.toList.mapM fun st => do
    let t ← getStr st "t"
    if t == "raise" then return fun (_ : Nat) => TransResp.raises (.valueError "boom")
    else if t == "bad" then return fun _ => .bad
    else
      let rep ← getSeq st "rep"
      let pos ← getInt st "pos"
      let rel ← getBool st "rel"
      return fun stop => .ret rep (if rel then stop + pos else pos)
  return fun hist =>
    match script[hist.length - 1]? with
    | some f => f ((hist.getLast?.map (·.stop)).getD 0)
    | none => .raises (.named "RuntimeError" "done")

def lastView (hist : List TransView) : TransView :=
  hist.getLast?.getD { object := [], start := 0, stop := 0, reason := "" }

def replaceCB : TransCB := fun hist =>
  let v := lastView hist
  .ret (List.replicate (v.stop - v.start) 0xFFFD) v.stop

def backslashCB : TransCB := fun hist =>
  let v := lastView hist
  .ret (((v.object.drop v.start).take (v.stop - v.start)).flatMap escapeEncodeChar) v.stop

def refuseCB : TransCB := fun _ =>
  .raises (.typeError "don't know how to handle UnicodeTranslateError in error callback")

/-- `errors` of `PyUnicode_Translate`. The built-in handlers are functions of the last view
(Python/codecs.c): `replace` and `backslashreplace` handle a `UnicodeTranslateError`, the others
refuse it. -/
def getTH (j : Json) : Except String TH := do
  let e ← field j "errors"
  if e.isNull then return .strict
  let name ← e.getStr?
  if name == "strict" then return .strict
  if name == "ignore" then return .ignore
  if name == "replace" then return .named name (some replaceCB)
  if name == "backslashreplace" then return .named name (some backslashCB)
  if ["xmlcharrefreplace", "namereplace", "surrogateescape", "surrogatepass"].contains name then
    return .named name (some refuseCB)
  if name == "script" then return .named "uo_cmtr" (some (← getScript j))
  return .named name none

def run (fn : String) (j : Json) : Except String Json := do
  match fn with
  | "cmtr_build" =>
    let table ← getSeq j "table"
    let probes ← getSeq j "probes"
    let arg : BuildArg := if (j.getObjValAs? String "arg").toOption == some "other" then .other else .str table
    match buildEncodingMapC arg with
    | .error e => return encPy (fun (_ : Unit) => Json.null) (.error e)
    | .ok em =>
      let kind := match em with
        | .dict d => Json.arr #[Json.str "dict",
            Json.arr (d.map fun e => Json.arr #[toJson e.1, toJson e.2]).toArray]
        | .trie t => Json.arr #[Json.str "trie", toJson (encodingMapSize t)]
      let mp : EncMap := match em with
        | .trie t => .trie t
        | .dict d => .map fun c => match d.lookup c with
          | some v => .int v
          | none => .missing
      let pr := probes.map fun p => encPy toJson (charmapEncodeC [p] (some mp) (.std .strict) (fun _ => none) 50)
      return Json.mkObj [("ok", Json.arr #[kind, Json.arr pr.toArray])]
  | "cmtr_tr" =>
    let s ← getSeq j "s"
    let m ← getMapping j
    let fuel := 400
    match ← getStr j "mode" with
    | "translate" => return encPy encStr (translateCharmapX (pureH m) .ignore s fuel)
    | _ =>
      let arg : TrArg := if (← getStr j "arg") == "str" then .str s else .other "int"
      let mp : Option MapH := if (← getBool j "null") then none else some (pureH m)
      return encPy encStr (pyUnicodeTranslateC arg mp (← getTH j) fuel)
  | _ => throw s!"unknown fn {fn}"

def handler : PyLean.Diff.Handler := fun fn j =>
  if fn.startsWith "cmtr_" then some (run fn j) else none

end PyLean.UnicodeObj.CmTrDiff
