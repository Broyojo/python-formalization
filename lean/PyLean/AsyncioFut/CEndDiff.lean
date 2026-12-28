import PyLean.DiffCore
import PyLean.AsyncioFut.CEnd

/-! Handlers for `"mod": "asynciofut"`: `"end"` is the life of a future or a task after its last reference goes, `"clear"` the end of a module. See `difftest/asyncio_end_diff.py`. -/

namespace PyLean.AsyncioFut.CEnd.Diff

open Lean PyLean.Diff PyLean.AsyncioFut.CEnd

def flag (j : Json) (k : String) : Bool := ((j.getObjVal? k).toOption.bind (·.getBool?.toOption)).getD false
def optNat (j : Json) : Option Nat := j.getNat?.toOption

/-- The handler of the loop notes that it was called and whether the task is registered, makes a weak reference, and keeps the object, as the case says. -/
def endCase (j : Json) : Except String Json := do
  let task := flag j "task"
  let weak := (← (← j.getObjVal? "weak").getArr?).toList.map optNat
  let V : Env (List String) Nat := ⟨fun s => if flag j "report" then { s with ext := s.ext ++ [s!"handler {s.registered}"], weak := (if flag j "more" then [some 99] else []) ++ s.weak, strong := if flag j "keep" then 1 else 0 } else s,
    fun c r a x => x ++ [s!"weak {c} {r} {a}"], fun x => x ++ ["fields"]⟩
  let F := if task then taskDealloc V else futureDealloc V
  let s := F ⟨0, false, flag j "registered", weak, true, false, []⟩
  let show' := fun (s : St (List String) Nat) => Json.arr #[toJson s.ext, toJson s.registered, toJson s.weak.length, toJson s.freed]
  return Json.mkObj [("ok", Json.arr (#[show' s] ++ if s.freed then #[] else #[show' (F { s with strong := 0 })]))]

def clearCase (j : Json) : Except String Json := do
  let g := fun k => ((j.getObjVal? k).toOption.bind optNat)
  let m := moduleFree 0 ⟨[some 1], 0, fun t => if t = 0 then g "loop" else g "loop1", fun t => if t = 0 then g "task" else g "task1"⟩
  return Json.mkObj [("ok", Json.arr #[toJson (m.loop 0), toJson (m.task 0), toJson (m.loop 1), toJson (m.task 1)])]

end PyLean.AsyncioFut.CEnd.Diff
