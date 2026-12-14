import PyLean.PyGrammar.AstLib.Literal

/-!
# `parse` (`Lib/ast.py:26-48`)

`parse` computes the `compile` flags and the feature version and calls the builtin `compile`,
which is a parameter here (`Compile`): what it returns or raises for every argument. The parser
behind it is the `Peg` model, whose rows are in `Grammar/python.gram`.
-/

namespace PyLean.PyGrammar.AstLib

open PyLean PyLean.Binary64 PyLean.PyGrammar.Lexer.TokPy

/-- `PyCF_ONLY_AST`, `PyCF_TYPE_COMMENTS`, `PyCF_OPTIMIZED_AST` (`Include/cpython/compile.h`). -/
def pyCFOnlyAst : Nat := 0x0400
def pyCFTypeComments : Nat := 0x1000
def pyCFOptimizedAst : Nat := 0x8000 ||| pyCFOnlyAst

/-- `compile(source, filename, mode, flags, _feature_version=fv, optimize=o, module=m)`. -/
abbrev Compile := Heap → Ref → Ref → Ref → Nat → Ref → Ref → Ref → Except Exn (Heap × Ref)

/-- `x > 0`. Scope: an `obj` has no `__gt__`/`__lt__`. -/
def gtZero (h : Heap) (r : Ref) : Except Exn Bool :=
  match h.get r with
  | .int n => .ok (n > 0)
  | .bool b => .ok b
  | .float x => .ok (F64.gt x (F64.zero false))
  | _ => .error (typeErr ("'>' not supported between instances of '" ++ h.tpName r ++ "' and 'int'"))

/-- `major != 3` (scope: an `obj` compares by identity). -/
def neThree (h : Heap) (r : Ref) : Bool :=
  match numOf (h.get r) with
  | some x => !numEq x (.int 3)
  | none => true

/-- `major, minor = feature_version` for a tuple. -/
def unpack2 (xs : List Ref) : Except Exn (Ref × Ref) :=
  match xs with
  | [a, b] => .ok (a, b)
  | _ =>
    if xs.length > 2 then
      .error (excOf "ValueError" ("too many values to unpack (expected 2, got " ++ toString xs.length ++ ")"))
    else
      .error (excOf "ValueError" ("not enough values to unpack (expected 2, got " ++ toString xs.length ++ ")"))

/-- `parse(source, filename, mode, type_comments=tc, feature_version=fv, optimize=o, module=m)`,
`Lib/ast.py:33-48`. -/
def parse (C : Compile) (f : Nat) (h : Heap) (source filename mode tc fv o m : Ref) : Except Exn (Heap × Ref) := do
  let flags := pyCFOnlyAst
  let flags := if ← gtZero h o then flags ||| pyCFOptimizedAst else flags
  let flags := if ← truth h tc then flags ||| pyCFTypeComments else flags
  let (h, fv) ← match h.get fv with
    | .none => pure (h.alloc (.int (-1)))
    | .tuple xs => do
      let (major, minor) ← unpack2 xs
      if neThree h major then
        throw (excOf "ValueError" ("Unsupported major version: " ++ strOf (← strOf' h f major)))
      pure (h, minor)
    | _ => pure (h, fv)
  C h source filename mode flags fv o m

end PyLean.PyGrammar.AstLib
