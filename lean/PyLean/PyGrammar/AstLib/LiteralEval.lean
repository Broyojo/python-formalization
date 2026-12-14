import PyLean.PyGrammar.AstLib.Parse

/-!
# `literal_eval` (`Lib/ast.py:51-64`)

For a `str` argument the body calls `parse(node_or_string.lstrip(" \t"), mode='eval')`: the
`parse` model of `Parse.lean` (its own row), with the defaults of its signature (`Lib/ast.py:26-27`)
and the builtin `compile` as a parameter (`Compile`: what it returns or raises for every argument).
-/

namespace PyLean.PyGrammar.AstLib

open PyLean PyLean.Binary64 PyLean.PyGrammar.Lexer.TokPy

/-- `str.lstrip(" \t")`. -/
def lstripST (s : List Nat) : List Nat := s.dropWhile fun c => c == 32 || c == 9

/-- `node_or_string.lstrip(" \t")` on an exact `str`: the same object when nothing is stripped
(`_PyUnicode_XStrip` returns `unicode_result_unchanged`), else a new `str`. -/
def lstripObj (h : Heap) (x : Ref) (s : List Nat) : Heap × Ref :=
  if lstripST s = s then (h, x) else h.alloc (.str (lstripST s))

/-- The defaults `parse` is called with (`Lib/ast.py:26-27`): `filename='<unknown>'`,
`mode='eval'` (passed), `type_comments=False`, `feature_version=None`, `optimize=-1`,
`module=None`, as new cells at the end of the heap. -/
def parseDefaults : List Cell :=
  [.str (cps "<unknown>"), .str (cps "eval"), .bool false, .none, .int (-1), .none]

/-- `literal_eval(node_or_string)`, `Lib/ast.py:60-64`. -/
def literalEval (C : Compile) (f : Nat) (h : Heap) (x : Ref) : Except Exn (Heap × Ref) := do
  match h.get x with
  | .str s =>
    let (h, src) := lstripObj h x s
    let n := h.cells.length
    let h : Heap := { h with cells := h.cells ++ parseDefaults }
    let (h, e) ← parse C f h src n (n + 1) (n + 2) (n + 3) (n + 4) (n + 5)
    conv f h (← h.getattr e "body")
  | _ =>
    if h.isa x "Expression" then conv f h (← h.getattr x "body")
    else conv f h x

end PyLean.PyGrammar.AstLib
