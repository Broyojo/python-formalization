import PyLean.TextLibs.Dom.Diff
import PyLean.TextLibs.Dom.BuilderBase

/-! `domb.*` difftest cases, see difftest/textlibs_dom_builder.py -/

namespace PyLean.TextLibs.Dom.Bld

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli PyLean.TextLibs.Dom

def jv : V → Json
  | .none => .null | .bool b => jp [toJson "bool", toJson b] | .int n => jp [toJson "int", toJson n] | .str t => jp [toJson "str", jt t] | .obj n t => jp [toJson "obj", jn n, toJson t]
def rv (j : Json) : Except String V := do
  if j == .null then return .none
  match ← (← ix j 0).getStr? with
  | "bool" => return .bool (← (← ix j 1).getBool?)
  | "int" => return .int (← (← ix j 1).getInt?)
  | "str" => return .str (← rt (← ix j 1))
  | _ => return .obj (← rn (← ix j 1)) (← (← ix j 2).getBool?)
def rerr (j : Json) : Except String E := do return err (← (← ix j 1).getStr?) (← (← ix j 2).getStr?)
/-- A value, or `["exc", class, text]` -/
def rans (f : Json → Except String α) (j : Json) : Except String (Except E α) := do
  if (match j.getArrVal? 0 with | .ok (.str "exc") => true | _ => false) then return .error (← rerr j) else return .ok (← f j)
def jr (f : α → Json) : Except E α → Json | .ok v => jp [toJson "ok", f v] | .error e => je e
def rob (j : Json) : Except String (List (T × V)) := rl (fun p => do return (← rt (← ix p 0), ← rv (← ix p 1))) j
def dump (names : List String) (o : Ob) : Json := jp (names.map fun n => match o (cs n) with | none => jp [] | some v => jp [jv v])
def getters : List (String × Get) := [("DOMBuilder._get_entityResolver", B_get_entityResolver), ("DOMBuilder._get_errorHandler", B_get_errorHandler), ("DOMBuilder._get_filter", B_get_filter),
  ("DOMInputSource._get_byteStream", S_get_byteStream), ("DOMInputSource._get_characterStream", S_get_characterStream), ("DOMInputSource._get_stringData", S_get_stringData), ("DOMInputSource._get_encoding", S_get_encoding),
  ("DOMInputSource._get_publicId", S_get_publicId), ("DOMInputSource._get_systemId", S_get_systemId), ("DOMInputSource._get_baseURI", S_get_baseURI), ("DOMBuilderFilter._get_whatToShow", F_get_whatToShow)]
def putters : List (String × Put) := [("DOMBuilder._set_entityResolver", B_set_entityResolver), ("DOMBuilder._set_errorHandler", B_set_errorHandler), ("DOMBuilder._set_filter", B_set_filter),
  ("DOMInputSource._set_byteStream", S_set_byteStream), ("DOMInputSource._set_characterStream", S_set_characterStream), ("DOMInputSource._set_stringData", S_set_stringData), ("DOMInputSource._set_encoding", S_set_encoding),
  ("DOMInputSource._set_publicId", S_set_publicId), ("DOMInputSource._set_systemId", S_set_systemId), ("DOMInputSource._set_baseURI", S_set_baseURI),
  ("DOMBuilderFilter.acceptNode", F_acceptNode), ("DOMBuilderFilter.startContainer", F_startContainer)]
def jsrc (s : Source) : Json := jp ([s.byteStream, s.characterStream, s.stringData, s.encoding, s.publicId, s.systemId, s.baseURI].map jv)
def optNames : List String := defaults.map fun p => String.ofList (p.1.map Char.ofNat)
def jcall : Call → List Json
  | .attr o n => [jp [toJson "attr", jv o, toJson n]] | .assign n v => [jp [toJson "assign", toJson n, jv v]] | .own n => [jp [toJson "own", toJson n]] | .newResolver => [jp [toJson "newResolver"]]
  | .resolve r p s => [jp [toJson "resolve", jv r, jv p, jv s]] | .urlopen u => [jp [toJson "urlopen", jv u]] | .maker o => [jp [toJson "maker", dump optNames o]] | .parseFile b s => [jp [toJson "parseFile", jv b, jv s]]
  | .buildOpener => [jp [toJson "buildOpener"]] | .getOpener => [jp [toJson "getOpener"]] | .createOpener => [jp [toJson "createOpener"]] | .open_ o s => [jp [toJson "open", jv o, jv s]]
  | .guess s => [jp [toJson "guess", jsrc s]] | .info b => [jp [toJson "info", jv b]] | .getParam i n => [jp [toJson "getParam", jv i, toJson n]]
  | .lower (.str _) => [] | .lower v => [jp [toJson "lower", jv v]]
def rnm (j : Json) : Except String Nm := do if (← (← ix j 0).getStr?) = "text" then return .text (← rl rn (← ix j 1)) else return .other (← rt (← ix j 1))
def rbool (j : Json) : Except String Bool := j.getBool?
/-- What a comparison with 1, 2, 3, 4 gives or raises -/
def rcmp (j : Json) : Except String (Int → Except E Bool) := do
  let l ← rl (rans rbool) j
  return fun k => (l[k.toNat - 1]?).getD (.ok false)
def run (fn : String) (j : Json) : Except String Json := do
  let a ← field j "a"
  let ok (v : Json) : Except String Json := .ok (Json.mkObj [("ok", v)])
  match fn with
  | "domb.access" =>
    let name ← (← ix a 0).getStr?
    let o := look (← rob (← ix a 1))
    let v ← rv (← ix a 2)
    let names ← rl (fun j => j.getStr?) (← ix a 3)
    let r ← (match getters.find? (·.1 = name), putters.find? (·.1 = name) with | some p, _ => .ok (p.2 o) | _, some p => .ok (p.2 v o) | _, _ => .error s!"unknown {name}")
    ok (jp [jr jv r.1, dump names r.2])
  | "domb.new" =>
    let base : Ob := look ((← rl rt (← ix a 1)).map fun n => (n, V.obj 0 true))
    let names ← rl (fun j => j.getStr?) (← ix a 2)
    let jb (b : Builder) : Json := jp [dump names b.options, jp ([b.filter, b.errorHandler, b.entityResolver].map jv)]
    match ← (← ix a 0).getStr? with
    | "builder" => ok (jb (builderInit base ⟨fun _ => none, .none, .none, .none⟩))
    | "source" => ok (dump slots (sourceInit (look (← rob (← ix a 3)))))
    | "createSource" => ok (dump slots createSource)
    | _ => ok (jr jb (createBuilder base (← rv (← ix a 3)) (← rcmp (← ix a 4)) (← rv (← ix a 5))))
  | "domb.fixed" =>
    let o := look (← rob (← ix a 1))
    let names ← rl (fun j => j.getStr?) (← ix a 2)
    let r ← match ← (← ix a 0).getStr? with
      | "getAsync" => .ok (fixed.getAsync o) | "setAsync" => .ok (fixed.setAsync (← rans rbool (← ix a 3)) o) | "abort" => .ok (fixed.abort o) | "load" => .ok (fixed.load .none o) | "loadXML" => .ok (fixed.loadXML .none o)
      | "writer" => .ok (fixed.writer o) | "context" => .ok (fixed.context .none .none (← rv (← ix a 3)) (← rcmp (← ix a 4)) o) | s => .error s
    ok (jp [jr jv r.1, dump names r.2])
  | "domb.feature" =>
    let base : Ob := look ((← rl rt (← ix a 0)).map fun n => (n, V.obj 0 true))
    let gone ← rl rt (← ix a 1)
    let mut o : Ob := fun n => if n ∈ gone then none else newOptions base n
    let mut out := []
    for s in ← ls (← ix a 2) do
      let name ← rnm (← ix s 1)
      match ← (← ix s 0).getStr? with
      | "set" =>
        let (r, o') := setFeature name (← rans rbool (← ix s 2)) o
        o := o'; out := jp [jr jv r, dump optNames o] :: out
      | "can" => out := jr (toJson ·) (canSetFeature name (← rans rbool (← ix s 2))) :: out
      | "has" => out := jr (toJson ·) (supportsFeature o name) :: out
      | "get" => out := jr jv (getFeature o name) :: out
      | "xform" => out := jr (fun t => jp (t.map jn)) (xform name) :: out
      | _ => o := o.set (← rl rn (← ix s 1 >>= (ix · 1))) (← rv (← ix s 2)); out := .null :: out
    ok (jp out.reverse)
  | "domb.save" =>
    let nodes := (← (← ls (← ix a 0)).mapM rnd).toArray
    let h : H := ⟨fun i => nodes.getD i {}, nodes.size⟩
    ok (jr jt (saveXML fuelD (← rn (← ix a 1)) (← ro rn (← ix a 2)) h).1)
  | _ =>
    let answers := (← (← ls (← ix a 0)).mapM (rans rv)).toArray
    let arg (i : Nat) : Except String V := do rv (← ix a i)
    let b : Builder := ⟨(newOptions fun _ => none).set (cs "comments") (← arg 1), ← arg 2, ← arg 3, ← arg 4⟩
    let hits ← (← ls (← ix a 6)).mapM fun j => do return (← rn (← ix j 0), ← (← ix j 1).getStr?, ← rv (← ix j 2))
    let nf ← rl (fun j => do return (← rt (← ix j 0), ← rt (← ix j 1))) (← ix a 7)
    -- a call changes the builder where the case says so
    let w : World Builder := {
      ans := fun b0 l c => (
        let b := (hits.filter fun h => h.1 = l.length).foldl (fun b h => match h.2.1 with
          | "filter" => { b with filter := h.2.2 } | "errorHandler" => { b with errorHandler := h.2.2 } | "entityResolver" => { b with entityResolver := h.2.2 } | n => { b with options := b.options.set (cs n) h.2.2 }) b0
        match c with
        | .lower (.str t) => (.ok (.str (lower t)), b0) | _ => (answers.getD l.length (.ok .none), b)),
      nfkc := fun t => ((nf.find? fun p => p.1 = t).map (·.2)).getD t,
      ipk := fun t => if t = cs "::1" then some false else if t = cs "1.2.3.4" then some true else none }
    let fin {α : Type} (f : α → Json) (r : Except E α × Builder × Log) : Except String Json :=
      ok (jp [jr f r.1, jp [dump optNames r.2.1.options, jv r.2.1.filter, jv r.2.1.errorHandler, jv r.2.1.entityResolver], jp (r.2.2.flatMap jcall)])
    match fn with
    | "domb.bytes" => fin jv (parseBytes w (← arg 5) b.options b [])
    | "domb.parse" => fin jv (parse w (← arg 5) b [])
    | "domb.uri" => fin jv (parseURI w (← arg 5) b [])
    | "domb.opener" => fin jv (getOpener w b [])
    | "domb.create" => fin jv (createOpener w b [])
    | "domb.guess" => fin jv (guess w (← arg 5) b [])
    | "domb.resolve" => fin jsrc (resolveEntity w (← arg 4) (← arg 5) b [])
    | _ => .error s!"unknown {fn}"
end PyLean.TextLibs.Dom.Bld
