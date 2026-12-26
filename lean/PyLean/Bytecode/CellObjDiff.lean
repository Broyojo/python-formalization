import PyLean.DiffCore
import PyLean.Bytecode.CellObj

/-! Difftest handler for the case `cell_new` of `difftest/typeobj_func_diff.py`: a program that makes, sets and clears cells. -/

namespace PyLean.Bytecode.CellObj

open Lean PyLean PyLean.Diff

/-- The address is the first free one from 0, so it is the number of the cell. -/
def firstFree : Nat → Heap String → Nat → Option Nat
  | 0, _, _ => none
  | n + 1, h, a => if (h a).isNone then some a else firstFree n h (a + 1)

theorem firstFree_fresh : ∀ n h a b, firstFree n h a = some b → h b = none
  | 0, _, _, _, e => by simp [firstFree] at e
  | n + 1, h, a, b, e => by
    unfold firstFree at e
    split at e
    · rename_i ha
      simp only [Option.some.injEq] at e
      subst e
      simpa using ha
    · exact firstFree_fresh n h (a + 1) b e

def heapAlloc : Alloc String := ⟨fun h => firstFree 1000 h 0, fun h a e => firstFree_fresh _ h 0 a e⟩
def noAlloc : Alloc String := ⟨fun _ => none, fun _ _ e => nomatch e⟩

def step (h : Heap String) (j : Json) : Except String (Json × Heap String) := do
  let w := if (← getBool j "nomem") then noAlloc else heapAlloc
  let obj := (getStr j "obj").toOption
  match ← getStr j "op" with
  | "new" =>
    let args ← (← (← field j "args").getArr?).toList.mapM Json.getStr?
    let kw := (getNat j "kw").toOption
    let (r, h) := cellNew w args kw h
    return (encPy toJson r, h)
  | "capi" => let (r, h) := pyCellNew w obj h; return (encPy toJson r, h)
  | _ => return (.null, h.set (← getNat j "cell") obj)

def runNew (j : Json) : Except String Json := do
  let ops ← (← field j "ops").getArr?
  let mut h : Heap String := fun _ => none
  let mut out : Array Json := #[]
  for op in ops do
    let (r, h') ← step h op
    h := h'
    out := out.push r
  let cells := ((List.range ops.size).filterMap h).map fun | some o => toJson o | none => Json.null
  return .mkObj [("ok", .mkObj [("r", .arr out), ("cells", toJson cells)])]

end PyLean.Bytecode.CellObj
