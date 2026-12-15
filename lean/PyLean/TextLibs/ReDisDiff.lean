import PyLean.DiffCore
import PyLean.TextLibs.ReDis

/-! `re.dis` difftest cases: a code list (each word a JSON int, or `{"h": hex}` with an optional
leading `-` for a word too wide for JSON's int conversion), run through `disRun`. -/

namespace PyLean.TextLibs.Re.Compiler

open Lean PyLean PyLean.Diff

def hexVal (s : List Char) : Except String Nat :=
  s.foldlM (fun acc c =>
    if '0' ≤ c ∧ c ≤ '9' then pure (acc * 16 + (c.toNat - 48))
    else if 'a' ≤ c ∧ c ≤ 'f' then pure (acc * 16 + (c.toNat - 87))
    else throw s!"hex {c}") 0

def decWord (j : Json) : Except String Int :=
  match j.getObjVal? "h" with
  | .ok v => do
    let s ← v.getStr?
    match s.toList with
    | '-' :: r => return -((← hexVal r) : Int)
    | r => return ((← hexVal r) : Int)
  | .error _ => j.getInt?

def runDis (j : Json) : Except String Json := do
  let code ← (← (← field j "code").getArr?).toList.mapM decWord
  let (r, out) := disRun 1000000 code
  let exc : Json := match r with
    | .ok () => Json.null
    | .error e => Json.arr #[toJson e.className, toJson e.message]
  return Json.mkObj [("ok", Json.mkObj [("out", toJson out), ("exc", exc)])]

end PyLean.TextLibs.Re.Compiler
