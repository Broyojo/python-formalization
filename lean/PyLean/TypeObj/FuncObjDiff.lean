import PyLean.TypeObj.MethObjDiff
import PyLean.TypeObj.FuncObj

/-! Difftest handler for the `typeobj` cases of `difftest/typeobj_func_diff.py`: `func_dealloc` and `cm_descr_get`. -/

namespace PyLean.TypeObj.FuncObj.Diff

open Lean PyLean PyLean.Diff PyLean.TypeObj PyLean.TypeObj.ObjProto PyLean.TypeObj.DescrObj PyLean.TypeObj.DescrObj.Diff
  PyLean.TypeObj.MethObj PyLean.TypeObj.MethObj.Diff PyLean.TypeObj.FuncObj

def SLOTS : List String := ["globals", "builtins", "module", "defaults", "kwdefaults", "doc", "dict", "closure", "annotations", "annotate",
  "typeparams", "name", "qualname", "code"]

/-- The state of `MethObj.Diff`, and whether a watcher has set `__module__` to an object that is not watched. -/
def runDealloc (j : Json) : Except String Json := do
  let get := optRef (← field j "fields")
  let held ← strList (← field j "held")
  let refs ← (← (← field j "refs").getArr?).toList.mapM fun r => do
    match r with
    | .null => pure (WRef.basic (σ := DSt) (α := String))
    | r =>
      let k ← getStr r "id"
      let rel ← strList (← field r "release")
      let x ← getBool r "x"
      pure (.cb fun alive s =>
        let s := { s with log := s.log ++ [s!"cb:{k}:{alive}"] }
        (rel.foldl (fun s o => release o s) s, if x then some { cls := "ValueError", msg := k } else none))
  let watch := (j.getObjVal? "watch").toOption
  let flag (k : String) : Bool := match watch with | some w => (getBool w k).toOption.getD false | none => false
  let s0 : DSt := { count := (["o0", "o1", "o2", "o3", "n0", "n1"]).map fun o =>
    (o, ((SLOTS.filterMap get).map toId ++ held).count o), held := held }
  let setMod (s : DSt) : DSt := match get "module" with | some o => dropRef o s | none => s
  let w : FWorld DSt String := {
    destroyEvent := fun s => if watch.isNone then (s, []) else
      let s := { s with log := s.log ++ ["watch"] }
      let s := if flag "set" then setMod s else s
      (s, if flag "x" then [{ cls := "ValueError", msg := "w" }] else [])
    resurrected := fun _ => flag "keep"
    fields := fun _ => { globals := get "globals", builtins := get "builtins"
                         module := if flag "set" then none else get "module"
                         defaults := get "defaults", kwdefaults := get "kwdefaults", doc := get "doc", dict := get "dict"
                         closure := get "closure", annotations := get "annotations", annotate := get "annotate"
                         typeparams := get "typeparams", name := (get "name").getD .none, qualname := (get "qualname").getD .none
                         code := (get "code").getD .none }
    drop := fun o s => if o = .none then s else dropRef o s }
  let (s, xs) := funcDealloc w refs s0
  pure (.mkObj [("log", toJson s.log), ("unraisable", toJson (xs.map fun x => x.cls ++ ":" ++ x.msg))])

def runGet (j : Json) : Except String Json := do
  let nomem ← getBool j "nomem"
  let w : MWorld Unit String := { idleM Unit with
    typeOf := fun _ v => .obj ("#" ++ toId v)
    pyClass := fun _ _ => .obj "#liar"
    oom := fun _ => if nomem then some { cls := "MemoryError", msg := "" } else none }
  let a : GetArgs String ← match optRef j "obj", optRef j "type" with
    | some o, some t => pure (.both o t)
    | some o, none => pure (.obj o)
    | none, some t => pure (.type t)
    | none, none => throw "no arguments"
  let f := .obj (← getStr j "callable")
  pure (match (cmDescrGet w (fun _ _ => f) () (.obj "cm") a).2 with
    | .ok m => toJson [toId m.func, toId m.self]
    | .error x => encExn x)

def run (fn : String) (j : Json) : Except String Json := do
  pure (.mkObj [("ok", ← if fn = "fun_dealloc" then runDealloc j else runGet j)])

end PyLean.TypeObj.FuncObj.Diff
