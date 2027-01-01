import PyLean.DiffCore
import PyLean.CoreLibs.Sfr.Model

/-! Difftest of Sfr, difftest/corelibs_sfr.py: the case tells the frames and what the calls give. -/

namespace PyLean.CoreLibs.Sfr.Diff
open Lean PyLean PyLean.Diff
open PyLean.CoreLibs.Flp (T cs)
abbrev J := Except String
/-- A frame: its number, whether it is not complete, and its module: `none` without a function, or the exception or the name -/
structure Fr where
  n : Nat
  incomplete : Bool
  function : Bool
  module : Option String
def handler : Handler := fun fn j => some do
  let str (k : String) : J String := do (← j.getObjVal? k).getStr?
  let opt (k : String) : J (Option String) := do match ← j.getObjVal? k with | .null => return none | x => some <$> x.getStr?
  let frames ← (← (← j.getObjVal? "frames").getArr?).toList.mapM fun x => do
    let a ← x.getArr?
    return ({ n := ← a[0]!.getNat?, incomplete := ← a[1]!.getBool?, function := ← a[2]!.getBool?, module := (a[3]!.getStr?).toOption } : Fr)
  let depth ← (← j.getObjVal? "depth").getInt?
  let fail ← opt "fail"
  let result ← opt "result"
  let error ← opt "error"
  let audit (t : String) (s : St String (Array String)) : Int × St String (Array String) :=
    let s := { s with out := s.out.push t }
    match fail with | some e => (-1, { s with exc := some e }) | none => (0, s)
  let given (t : String) (s : St String (Array String)) : Option String × St String (Array String) :=
    let s := { s with out := if t = "" then s.out else s.out.push t }
    match error with | some e => (none, { s with exc := some e }) | none => (result, s)
  let W : World String Fr (Array String) := {
    nothing := "None"
    stack := fun _ => frames
    incomplete := (·.incomplete)
    frameObject := fun f s => (some s!"frame {f.n}", s)
    funcobj := fun f => if f.function then some s!"{f.n}" else none
    getModule := fun f s => match (frames.find? fun g => s!"{g.n}" = f).bind (·.module) with
      | some m => (some m, s)
      | none => (none, { s with exc := some "lost" })
    valueError := fun t _ => s!"ValueError: {String.ofList t}"
    auditObject := fun e f o => audit s!"{String.ofList e} {String.ofList f} {o}"
    auditInt := fun e f n => audit s!"{String.ofList e} {String.ofList f} {n}"
    currentFrames := given ""
    currentExceptions := given ""
    callTracing := fun f a => given s!"{f} {a}" }
  let s : St String (Array String) := ⟨none, #[]⟩
  let (r, s) ← match fn with
    | "getframe" => pure (getframe_ W depth s)
    | "moduleName" => pure (moduleName_ W depth s)
    | "currentFrames" => pure (currentFrames_ W s)
    | "currentExceptions" => pure (currentExceptions_ W s)
    | "callTracing" => pure (callTracing_ W (← str "func") (← str "args") s)
    | _ => throw "?"
  return Json.mkObj [("ok", .arr (([r.getD "NULL", s.exc.getD "-"] ++ s.out.toList).toArray.map .str))]
end PyLean.CoreLibs.Sfr.Diff
