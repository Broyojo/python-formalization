import PyLean.DiffCore
import PyLean.TextLibs.HtmlObj

/-! `html.*` difftest cases; see `difftest/textlibs_diff.py`, and `difftest/textlibs_htmlobj_diff.py` for
the cases on scripted objects, whose calls take their outcome from a tape and are logged. -/

namespace PyLean.TextLibs.Html

open Lean PyLean PyLean.Diff

def nats (j : Json) : Except String (List Nat) := do
  (← j.getArr?).toList.mapM Json.getNat?

def decRaise (e : Json) : Except String PyExc := do
  let a ← e.getArr?
  let msg ← a[1]!.getStr?
  match ← a[0]!.getStr? with
  | "ValueError" => return .valueError msg
  | "TypeError" => return .typeError msg
  | "IndexError" => return .indexError msg
  | c => return .named c msg

/-- `{"raise": [cls, msg]}`, or a value. -/
def decOut {α : Type} (dec : Json → Except String α) (j : Json) : Except String (Py α) := do
  match j.getObjVal? "raise" with
  | .ok e => return .error (← decRaise e)
  | .error _ => return .ok (← dec j)

/-- The scripted object, or one of a builtin type. -/
inductive DObj where
  | scripted
  | builtin (b : Builtin)

structure DState where
  tape : List (Py (Val DObj)) := []
  log : List Json := []

def decVal (j : Json) : Except String (Val DObj) := do
  if let .ok t := j.getObjVal? "s" then return .str (← nats t)
  if let .ok c := j.getObjVal? "noreplace" then return .obj (.builtin (.noReplace (← c.getStr?)))
  if (j.getObjVal? "bytes").isOk then return .obj (.builtin .bytes)
  return .obj .scripted

def encVal : Val DObj → Json
  | .str t => toJson t
  | .obj .scripted => "obj"
  | .obj _ => "builtin"

def dWorld : EWorld DState DObj (Py Bool) where
  replace := fun a old new s => match a with
    | .builtin b => (.error (builtinReplace b), s)
    | .scripted =>
      let s := { s with log := s.log ++ [toJson [[old], new]] }
      match s.tape with
      | [] => (.ok (.obj .scripted), s)
      | r :: tape => (r, { s with tape })
  truth := fun q s => (q, { s with log := s.log ++ [Json.str "bool"] })

def decInt (j : Json) : Except String Int := do (← field j "n").getInt?

def runObj (fn : String) (j : Json) : Except String Json := do
  let logged (r : Json) (log : List Json) : Json := .mkObj [("ok", .mkObj [("r", r), ("log", toJson log)])]
  if fn = "html.o_escape" then
    let q ← match j.getObjVal? "quote" with
      | .ok q => some <$> decOut (·.getObjVal? "b" >>= Json.getBool?) q
      | .error _ => pure none
    let tape ← (← (← field j "tape").getArr?).toList.mapM (decOut decVal)
    let (r, s) := escapeO dWorld (← decVal (← field j "v")) q { tape }
    return logged (encPy encVal r) s.log
  let L ← getNat j "limit"
  let ints ← (← (← field j "ints").getArr?).toList.mapM fun x => do
    let a ← x.getArr?
    return (← a[0]!.getNat?, ← nats a[1]!, ← decOut decInt a[2]!)
  let int : IntFn := fun b ds => match ints.find? fun x => x.1 = b ∧ x.2.1 = ds with
    | some x => x.2.2
    | none => intLim L b ds
  let T : Table ← match j.getObjVal? "table" with
    | .ok t => do
      let l ← (← t.getArr?).toList.mapM fun x => do let a ← x.getArr?; return (← nats a[0]!, ← nats a[1]!)
      pure fun s => l.lookup s
    | .error _ => pure look
  if fn = "html.o_charref" then
    let g ← decOut (fun j => do nats (← field j "s")) (← field j "group")
    let (r, log) := replaceCharrefO T int (fun s => (g, s ++ [Json.str "group"])) []
    return logged (encPy toJson r) log
  let a ← field j "a"
  let enc : URes → Json := fun r => match r with | .same => "same" | .text t => toJson t
  if let .ok t := a.getObjVal? "s" then
    let t ← nats t
    let (r, _) := unescapeO T int (.str t) ()
    if L = 4300 ∧ (j.getObjVal? "table").isOk = false ∧ r.map (fun | .same => t | .text x => x) ≠ unescape t then
      throw "unescape and unescapeO differ"
    return logged (encPy enc r) []
  let c ← decOut (fun j => do (← field j "b").getBool?) (← field a "contains")
  let v ← field a "view"
  let view : View ← match v.getObjVal? "text", v.getObjVal? "other" with
    | .ok t, _ => do pure (.text (← nats t))
    | _, .ok c => do pure (.other (← c.getStr?))
    | _, _ => pure .buffer
  let (r, log) := unescapeO T int (.obj (fun s => (c, s ++ [Json.str "contains"])) view) []
  return logged (encPy enc r) log

def run (fn : String) (j : Json) : Except String Json := do
  if fn.startsWith "html.o_" then return ← runObj fn j
  match fn with
  | "html.escape" =>
    return encPy toJson (.ok (escape (← nats (← field j "s")) (← getBool j "quote")) : Py (List Nat))
  | "html.unescape" => return encPy toJson (unescape (← nats (← field j "s")))
  | _ => throw s!"unknown fn {fn}"

end PyLean.TextLibs.Html
