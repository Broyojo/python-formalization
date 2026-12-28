import PyLean.DiffCore
import PyLean.AsyncioFut.CInit

/-! Handler for `"mod": "asynciofut", "fn": "init"`: a new module `_asyncio` is made; the modules that it imports are fakes, and what stands in `bad` raises. See `difftest/asyncio_init_diff.py`. -/

namespace PyLean.AsyncioFut.CInit.Diff

open Lean PyLean.Diff PyLean.AsyncioFut.CInit

def tag : Val String → String | .obj o => o | .type n => "type " ++ n | .newSet => "set" | .kw => "context"
def initCase (j : Json) : Except String Json := do
  let bad ← (← (← j.getObjVal? "bad").getArr?).toList.mapM (·.getStr?)
  let V : Env (List String) String String :=
    ⟨fun n w => (if n ∈ bad then .error n else .ok n, w ++ ["import " ++ n]), fun m a w => (if m ++ "." ++ a ∈ bad then .error (m ++ "." ++ a) else .ok (m ++ "." ++ a), w ++ [m ++ "." ++ a]),
     fun c w => (if c ++ "()" ∈ bad then .error (c ++ "()") else .ok (c ++ "()"), w ++ [c ++ "()"])⟩
  let d : Def (List String) String String := pyInit
  let (r, s) := d.exec V ⟨[], [], []⟩
  return Json.mkObj [("ok", Json.arr #[toJson d.name, toJson d.methods, toJson s.names, toJson s.w, toJson ((s.mem.map (tag ·.2)).mergeSort (· ≤ ·)), match r with | .ok _ => .null | .error e => toJson e])]

end PyLean.AsyncioFut.CInit.Diff
