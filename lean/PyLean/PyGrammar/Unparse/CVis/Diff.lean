import PyLean.PyGrammar.Unparse.CVis.Tree
import PyLean.PyGrammar.Unparse.Vis.Diff

/-! The case `unpcvis` of difftest/pygrammar_unparse_vis.py: an expression through `_PyAST_ExprAsUnicode`, as `compile` calls it for
an annotation. A call that gives a value with the error indicator set is the `SystemError` of the caller. -/

namespace PyLean.PyGrammar.Unparse.CVis

open Lean PyLean PyLean.Diff PyLean.JsonMod

def runCVis (j : Json) : Except String Json := do
  let v ← Vis.V.ofJ (← Diff.field j "v")
  let exc (c m : String) := Json.mkObj [("exc", .str c), ("msg", .str m)]
  let r := unparse 400 v
  let o := match r.1 with
    | .ok (.str t) => if r.2.pending then exc "SystemError" "<built-in function compile> returned a result with an exception set"
      else Json.mkObj [("ok", toJson t)]
    | .error (.py e) => exc e.className e.message
    | _ => Json.mkObj [("outside", .bool true)]
  return Json.mkObj [("ok", Json.mkObj [("out", o)])]

end PyLean.PyGrammar.Unparse.CVis
