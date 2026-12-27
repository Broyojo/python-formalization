import PyLean.DiffCore
import PyLean.PyGrammar.Ast
import PyLean.PyGrammar.Unparse.CUnparse
import PyLean.PyGrammar.Check.Validate
import PyLean.PyGrammar.Unparse.AnyDiff
import PyLean.PyGrammar.Unparse.Vis.Diff
import PyLean.PyGrammar.Unparse.CVis.Diff

/-! Difftest handler for `Lib/_ast_unparse.py`, `Lib/ast.py` and `Python/ast_unparse.c`:
`fn` starts with `unparse.`. -/

namespace PyLean.PyGrammar.Unparse

open Lean PyLean PyLean.Diff

def handler : Handler := fun fn j =>
  if fn == "unparse.py" then
    some do
      let t ← Ast.ofJ (← field j "tree")
      return encPy toJson (unparseN (Check.astSize t) t)
  else if fn == "unparse.c" then
    some do
      let t ← Ast.ofJ (← field j "tree")
      return encPy toJson (exprAsUnicode (Check.astSize t) t)
  else if fn == "unpvis" then some (Vis.runVis j)
  else if fn == "unpcvis" then some (CVis.runCVis j)
  else if fn == "unpappend" then some (CVis.runAppend j)
  else if fn.startsWith "unpany." then some (Any.runAny fn j)
  else none

end PyLean.PyGrammar.Unparse
