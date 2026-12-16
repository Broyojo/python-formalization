import PyLean.DiffCore
import PyLean.CoreLibs.Operator.Abc

/-!
`operator.abcmark` cases: `abstractmethod(o)`, `abstractclassmethod(o)`, `abstractstaticmethod(o)`, and
`base.__init__(o)` on a descriptor made from another function `f0`. Object `1` is `o`, object `0` is `f0`. The
store is `type(o).__setattr__` for the kind of `o`; the world records instance dicts and the descriptor's
callable.
-/

namespace PyLean.CoreLibs.Operator

open Lean PyLean PyLean.Diff

structure MarkSt where
  w : AttrWorld
  /-- The descriptor's `__func__`. -/
  cur : ObjRef

/-- The type name and whether instances have a `__dict__`. -/
def markKind : String → String × Bool
  | "func" => ("function", true)
  | "builtin" => ("builtin_function_or_method", false)
  | "slots" => ("S", false)
  | "object" => ("object", false)
  | "raise" => ("Q", true)
  | "ignore" => ("I", true)
  | "readonly" => ("R", true)
  | "smobj" => ("staticmethod", true)
  | _ => ("N", true)

/-- `type(o).__setattr__` for each kind: `object.__setattr__`, a raising or empty `__setattr__`, a property with no
setter (Objects/descrobject.c `property_descr_set`), or the read-only getset of `staticmethod`. -/
def markSetAttr (kind : String) : SetAttrFn MarkSt := fun o n v s =>
  match kind with
  | "raise" => (s, .error (.valueError "set"))
  | "ignore" => (s, .ok ())
  | "readonly" => (s, .error (.named "AttributeError" s!"~property '{n}' of 'R' object has no setter"))
  | "smobj" => (s, .error (.named "AttributeError" s!"~attribute '{n}' of 'staticmethod' objects is not writable"))
  | _ =>
    let (w, r) := genericSetAttr o n v s.w
    ({ s with w := w }, r)

def markWraps (kind : String) : ObjRef → ObjRef → MarkSt → MarkSt × Py Unit := fun _ _ s =>
  if kind == "nameerr" then (s, .error (.valueError "name")) else (s, .ok ())

def markSuper (kind : String) : SuperInitFn MarkSt :=
  cmSetCallable (fun _ s => s.cur) (fun _ c s => { s with cur := c }) (markWraps kind)

def stripTilde (m : String) : String := if m.startsWith "~" then (m.drop 1).toString else m

def markRes {α : Type} (enc : α → List Json) : Py α → List Json
  | .ok v => [jsonStr "ok"] ++ enc v
  | .error e => [jsonStr "exc", jsonStr e.className, jsonStr (stripTilde e.message)]
where jsonStr (x : String) : Json := Json.str x

def markFlag (s : MarkSt) : Json :=
  match (s.w.entry 1).2 with
  | none => Json.str "nodict"
  | some d => match d.lookup "__isabstractmethod__" with
    | some b => Json.bool b
    | none => Json.str "missing"

def runAbcMark (j : Json) : Except String Json := do
  let kind ← getStr j "obj"
  let form ← getStr j "form"
  let (tn, hasDict) := markKind kind
  let s0 : MarkSt := { w := ⟨[(0, ("function", some [])), (1, (tn, if hasDict then some [] else none))]⟩, cur := 0 }
  let sa := markSetAttr kind
  if form == "am" then
    let (s, r) := abstractmethod sa 1 s0
    return Json.mkObj [("ok", Json.arr (markRes (fun o => [Json.bool (o == 1)]) r ++ [markFlag s]).toArray)]
  let init := if form.startsWith "cm" then abstractclassmethodInit else abstractstaticmethodInit
  if form.endsWith "new" then
    -- `cm_new`/`sm_new` stored `o`, then `__init__(o)` runs
    let (s, r) := init sa (markSuper kind) 9 1 { s0 with cur := 1 }
    return Json.mkObj [("ok", Json.arr (markRes (fun _ => [Json.bool (s.cur == 1)]) r ++ [markFlag s]).toArray)]
  let (s, r) := init sa (markSuper kind) 9 1 s0
  let which := if s.cur == 1 then "o" else "f0"
  return Json.mkObj [("ok", Json.arr (markRes (fun _ => [Json.bool true]) r ++ [markFlag s, Json.str which]).toArray)]

end PyLean.CoreLibs.Operator
