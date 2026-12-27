import PyLean.PyGrammar.Unparse.CVis.Tree
import PyLean.PyGrammar.Unparse.CVis.Append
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

/-- The case `unpappend` of difftest/pygrammar_append_diff.py: calls of `append_char` (a number) and `append_charp` (a list of bytes) in
turn on one writer. Each gives the `int` and the exception; then the text. -/
def runAppend (j : Json) : Except String Json := do
  let ops ← (← Diff.field j "ops").getArr?
  let mut w : UnicodeObj.UWriter := {}
  let mut out : Array Json := #[]
  for o in ops do
    let r ← match o with
      | .arr _ => do pure (appendCharp w ((← fromJson? o : List Nat) ++ [0]))
      | o => do pure (appendChar w (← fromJson? o))
    w := r.1
    out := out.push (.arr #[toJson r.2.1, match r.2.2 with
      | none => .null
      | some e => .arr #[toJson e.className, toJson e.message]])
  return Json.mkObj [("ok", .arr #[toJson w.text, .arr out])]

end PyLean.PyGrammar.Unparse.CVis
