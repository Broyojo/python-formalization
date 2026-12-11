import PyLean.DiffCore
import PyLean.PyIO.TxtInit

/-! Difftest handler for the `TextIOWrapper` core (`fn` `txt`, difftest/pyio_txt_diff.py).
Every request to an object, and every module function, is an event: it is logged, takes the
next entry of the case's script, applies that entry's patch to the wrapper's fields (re-entry)
and answers its value or raises its exception. The script is what CPython's run answered
(scripted objects, or real codecs and a real `BytesIO` behind recording proxies). -/

namespace PyLean.PyIO.Txt

open Lean PyLean PyLean.Diff
open Dlg (Exc R)

abbrev Ctx := Array Json × List Json

partial def pvOf (j : Json) : Except String PV :=
  match j with
  | .null => pure .none
  | .bool b => pure (.bool b)
  | _ => do
    if let .ok i := j.getObjVal? "i" then return .int (← i.getInt?)
    if let .ok b := j.getObjVal? "b" then return .bytes ((← b.getArr?).toList.map (fun x => x.getNat?.toOption.getD 0))
    if let .ok s := j.getObjVal? "s" then return .str ((← s.getArr?).toList.map (fun x => x.getNat?.toOption.getD 0))
    if let .ok t := j.getObjVal? "t" then return .tup (← (← t.getArr?).toList.mapM pvOf)
    if let .ok o := j.getObjVal? "o" then return .obj "Opq" (← o.getNat?)
    throw s!"bad value {j.compress}"

partial def pvJ : PV → Json
  | .none => .null
  | .bool b => .bool b
  | .int i => Json.mkObj [("i", toJson i)]
  | .bytes b => Json.mkObj [("b", toJson b)]
  | .str s => Json.mkObj [("s", toJson s)]
  | .tup xs => Json.mkObj [("t", Json.arr (xs.map pvJ).toArray)]
  | .obj _ i => Json.mkObj [("o", toJson i)]

def dblJ (d : Dbl) : Json := Json.arr #[toJson d.m, toJson d.e]
def dblOf (j : Json) : Except String Dbl := do
  let a ← j.getArr?
  return ⟨← (a.getD 0 .null).getNat?, ← (a.getD 1 .null).getInt?⟩

def wJ (w : W) : Json := Json.mkObj [
  ("buffer", pvJ w.buffer), ("decoder", pvJ w.decoder), ("encoder", pvJ w.encoder),
  ("decoded", pvJ w.decoded), ("used", toJson w.used), ("snapshot", pvJ w.snapshot),
  ("seekable", pvJ w.seekable), ("telling", pvJ w.telling), ("hasRead1", toJson w.hasRead1),
  ("b2c", dblJ w.b2c), ("encoding", pvJ w.encoding), ("errors", pvJ w.errors),
  ("readuniversal", toJson w.readuniversal), ("readtranslate", toJson w.readtranslate),
  ("readnl", pvJ w.readnl), ("writetranslate", toJson w.writetranslate),
  ("writenl", pvJ w.writenl), ("lineBuffering", pvJ w.lineBuffering),
  ("writeThrough", pvJ w.writeThrough)]

/-- Apply a patch (field name to new value) to the wrapper. -/
def patchW (p : Json) (w : W) : Except String W := do
  let kvs ← match p with
    | .obj kv => pure kv.toList
    | .null => pure []
    | _ => throw "bad patch"
  kvs.foldlM (fun w (k, v) => do
    match k with
    | "buffer" => return { w with buffer := ← pvOf v }
    | "decoder" => return { w with decoder := ← pvOf v }
    | "encoder" => return { w with encoder := ← pvOf v }
    | "decoded" => return { w with decoded := ← pvOf v }
    | "used" => return { w with used := ← v.getNat? }
    | "snapshot" => return { w with snapshot := ← pvOf v }
    | "seekable" => return { w with seekable := ← pvOf v }
    | "telling" => return { w with telling := ← pvOf v }
    | "hasRead1" => return { w with hasRead1 := ← v.getBool? }
    | "b2c" => return { w with b2c := ← dblOf v }
    | "encoding" => return { w with encoding := ← pvOf v }
    | "errors" => return { w with errors := ← pvOf v }
    | "readuniversal" => return { w with readuniversal := ← v.getBool? }
    | "readtranslate" => return { w with readtranslate := ← v.getBool? }
    | "readnl" => return { w with readnl := ← pvOf v }
    | "writetranslate" => return { w with writetranslate := ← v.getBool? }
    | "writenl" => return { w with writenl := ← pvOf v }
    | "lineBuffering" => return { w with lineBuffering := ← pvOf v }
    | "writeThrough" => return { w with writeThrough := ← pvOf v }
    | k => throw s!"bad field {k}") w

def harness (m : String) : Exc := ⟨"HarnessError", m, []⟩

/-- One event: log it, take the next script entry, patch, answer or raise. -/
def step {α : Type} (ev : Json) (conv : Json → Except String α) : M Ctx α := fun s =>
  let (log, sc) := s.world
  let log := log.push ev
  match sc with
  | [] => .error (harness "script exhausted") { s with world := (log, []) }
  | r :: rest =>
    let s := { s with world := (log, rest) }
    match patchW ((r.getObjVal? "patch").toOption.getD .null) s.w with
    | .error m => .error (harness m) s
    | .ok w =>
      let s := { s with w := w }
      match r.getObjVal? "raise" with
      | .ok e =>
        let cls := (e.getObjValAs? String "cls").toOption.getD "?"
        let msg := (e.getObjValAs? String "msg").toOption.getD "?"
        let mro := (e.getObjValAs? (List String) "mro").toOption.getD []
        .error ⟨cls, msg, mro⟩ s
      | .error _ => match r.getObjVal? "ans" with
        | .ok a => match conv a with
          | .ok v => .ok v s
          | .error m => .error (harness m) s
        | .error _ => .error (harness "no ans") s

def oid : PV → Json
  | .obj _ i => toJson i
  | v => pvJ v

def mkEnv (checkErrors : Bool) : Env Ctx :=
  let tl := fun (j : Json) => j.getBool?
  let nat := fun (j : Json) => j.getNat?
  let str := fun (j : Json) => j.getStr?
  { getattr := fun o a => step (Json.arr #["get", oid o, toJson a]) pvOf
    call := fun f args kw => step (Json.arr #["call", oid f, Json.arr (args.map pvJ).toArray,
        Json.arr (kw.map fun (k, v) => Json.arr #[toJson k, pvJ v]).toArray]) pvOf
    truth := fun o => step (Json.arr #["truth", oid o]) tl
    len := fun o => step (Json.arr #["len", oid o]) nat
    repr := fun o => step (Json.arr #["repr", oid o]) str
    getIncDec := fun e => step (Json.arr #["getIncDec", pvJ e]) pvOf
    getIncEnc := fun e => step (Json.arr #["getIncEnc", pvJ e]) pvOf
    nlDec := fun d t => step (Json.arr #["nlDec", oid d, toJson t]) pvOf
    textEncoding := fun e => step (Json.arr #["textEncoding", pvJ e]) pvOf
    isTextEncoding := fun e => step (Json.arr #["isText", pvJ e]) tl
    lookupError := if checkErrors then some (fun e => step (Json.arr #["lookupError", pvJ e]) (fun _ => pure ()))
      else none
    localeEncoding := step (Json.arr #["locale"]) pvOf
    linesep := [10] }

def resJ {α : Type} (enc : α → Json) : EStateM.Result Exc (S Ctx) α → Json
  | .ok v _ => Json.arr #["ok", enc v]
  | .error e _ => Json.arr #["exc", toJson e.cls, toJson e.msg]

def stOf {α : Type} : EStateM.Result Exc (S Ctx) α → S Ctx
  | .ok _ s => s
  | .error _ s => s

def out {α : Type} (enc : α → Json) (val : α → PV) (r : EStateM.Result Exc (S Ctx) α) :
    Json × PV × S Ctx :=
  (resJ enc r, (match r with | .ok b _ => val b | _ => .none), stOf r)

def runOp (env : Env Ctx) (fuel : Nat) (vals : Array PV) (op : Json) (s : S Ctx) :
    Except String (Json × PV × S Ctx) := do
  let arg (k : String) : Except String PV := do
    let a ← field op k
    if let .ok r := a.getObjVal? "ref" then return vals.getD (← r.getNat?) .none
    pvOf a
  let unitJ : Unit → Json := fun _ => Json.null
  let noV : Unit → PV := fun _ => .none
  match ← getStr op "op" with
  | "readChunk" => return out (fun b => pvJ (.bool b)) PV.bool (readChunk env s)
  | "read" => return out pvJ id (read env fuel (← arg "size") s)
  | "readline" => return out pvJ id (readline env fuel (← arg "size") s)
  | "tell" => return out pvJ id (tell env fuel s)
  | "truncate" => return out pvJ id (truncate env fuel (← arg "pos") s)
  | "seek" => return out pvJ id (seek env fuel (← arg "cookie") (← arg "whence") s)
  | "init" => return out unitJ noV (init env (← arg "buffer") (← arg "encoding") (← arg "errors")
      (← arg "newline") (← arg "lineBuffering") (← arg "writeThrough") s)
  | "configure" => return out unitJ noV (configure env (← arg "encoding") (← arg "errors")
      (← arg "newline") (← arg "lineBuffering") (← arg "writeThrough") s)
  | "reconfigure" =>
    let nl ← if (op.getObjVal? "newline").toOption.isSome then some <$> arg "newline" else pure none
    return out unitJ noV (reconfigure env (← arg "encoding") (← arg "errors") nl
      (← arg "lineBuffering") (← arg "writeThrough") s)
  | o => throw s!"unknown op {o}"

def runTxt (fn : String) (j : Json) : Option (Except String Json) :=
  match fn with
  | "txt" => some do
    let w ← patchW (← field j "state") default
    let env := mkEnv ((j.getObjValAs? Bool "checkErrors").toOption.getD false)
    let fuel := (j.getObjValAs? Nat "fuel").toOption.getD 100000
    let script ← (← field j "script").getArr?
    let ops ← (← field j "ops").getArr?
    let mut s : S Ctx := ⟨w, (#[], script.toList)⟩
    let mut results : Array Json := #[]
    let mut vals : Array PV := #[]
    for op in ops do
      let (r, v, s') ← runOp env fuel vals op s
      s := s'
      results := results.push r
      vals := vals.push v
    return Json.mkObj [("ok", Json.mkObj [("results", Json.arr results), ("log", Json.arr s.world.1),
      ("state", wJ s.w), ("left", toJson s.world.2.length)])]
  | _ => none

end PyLean.PyIO.Txt
