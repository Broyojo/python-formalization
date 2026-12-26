import PyLean.JsonMod.AnyDiff
import PyLean.PyGrammar.Unparse.AnyTape

/-! The cases `unpany.` of difftest/pygrammar_unparse_any.py. -/

namespace PyLean.PyGrammar.Unparse.Any

open Lean PyLean PyLean.JsonMod PyLean.JsonMod.Any PyLean.Diff
open PyLean.JsonMod.DecObj (JM Exn Out)

def decConst (j : Json) : Except String PyConst := do
  match (← j.getArr?).toList with
  | [k, v] =>
    match ← k.getStr? with
    | "none" => return .none
    | "bool" => return if ← v.getBool? then .true_ else .false_
    | "ellipsis" => return .ellipsis
    | "int" => match (← v.getStr?).toInt? with
      | some i => return .int i
      | none => throw "bad int"
    | "float" => return .float (← v.getNat?)
    | "complex" => match (← v.getArr?).toList with
      | [r, i] => return .complex (← r.getNat?) (← i.getNat?)
      | _ => throw "bad complex"
    | "str" => return .str (← decS v)
    | "bytes" => return .bytes (← decS v)
    | _ => throw "bad constant"
  | _ => throw "bad constant"

def runAny (fn : String) (j : Json) : Except String Json := do
  if fn = "unpany.pad" then return encPy encS (.ok (padWhitespace (← decS (← field j "s"))))
  if fn = "unpany.const" then return encPy encS (constText (← decConst (← field j "c")))
  if fn = "unpany.text" then
    return encPy encS (.ok ((← decS (← field j "s")).flatMap (innerEsc (← (← field j "spec").getBool?))))
  let st ← getSt j
  let me : V := .ext 0
  let init ← match ← getV j "init" with
    | .none => pure none
    | v => pure (some v)
  let W := astTape (← getNat j "lim") init
  match fn with
  | "unpany.unparse" =>
    let v ← getV j "v"
    return outJson encV ((do
      let r ← unparseP W v
      fun s => (.ok (.tup (.chain [r, (globalOf init s).getD .none])), s) : JM St V V) st)
  | "unpany.constant" => return outJson encV (constantP W me (← getV j "v") st)
  | "unpany.inner" => return outJson encV (innerP W 50 me (← getV j "v") (← getV j "spec") st)
  | _ => throw s!"unknown fn {fn}"

end PyLean.PyGrammar.Unparse.Any
