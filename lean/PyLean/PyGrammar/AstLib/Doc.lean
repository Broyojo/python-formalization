import PyLean.PyGrammar.AstLib.Visit

/-!
# `get_docstring` (`Lib/ast.py:330-351`) and `inspect.cleandoc` (`Lib/inspect.py:821-846`)

Strings are lists of code points.
-/

namespace PyLean.PyGrammar.AstLib

open PyLean PyLean.PyGrammar.Lexer.TokPy

/-! ## `inspect.cleandoc` -/

/-- `str.expandtabs()` with the default tab size 8, `Objects/unicodeobject.c`
`unicode_expandtabs_impl`: the column restarts after `\n` and `\r`. Scope: the `OverflowError` of a
result longer than `PY_SSIZE_T_MAX` is not reached. -/
def expandTabsGo : Nat → List Nat → List Nat
  | _, [] => []
  | col, 9 :: r => List.replicate (8 - col % 8) 32 ++ expandTabsGo (col + (8 - col % 8)) r
  | _, 10 :: r => 10 :: expandTabsGo 0 r
  | _, 13 :: r => 13 :: expandTabsGo 0 r
  | col, c :: r => c :: expandTabsGo (col + 1) r

def expandTabs (s : List Nat) : List Nat := expandTabsGo 0 s

/-- `s.split('\n')`. -/
def splitNl : List Nat → List (List Nat)
  | [] => [[]]
  | 10 :: r => [] :: splitNl r
  | c :: r => match splitNl r with
    | x :: xs => (c :: x) :: xs
    | [] => [[c]]

/-- `s.lstrip(' ')`. -/
def lstripSp (s : List Nat) : List Nat := s.dropWhile (· == 32)

/-- `sys.maxsize`. -/
def maxsize : Nat := 2 ^ 63 - 1

/-- The margin loop, `Lib/inspect.py:829-834`. -/
def marginOf (m : Nat) : List (List Nat) → Nat
  | [] => m
  | l :: ls =>
    let content := (lstripSp l).length
    if content != 0 then marginOf (min m (l.length - content)) ls else marginOf m ls

/-- `while lines and not lines[-1]: lines.pop()`. -/
def dropTrailingEmpty (ls : List (List Nat)) : List (List Nat) :=
  (ls.reverse.dropWhile (·.isEmpty)).reverse

/-- `inspect.cleandoc(doc)`, `Lib/inspect.py:826-846`. -/
def cleandoc (doc : List Nat) : List Nat :=
  let lines := splitNl (expandTabs doc)
  let margin := marginOf maxsize lines.tail
  let lines := match lines with
    | [] => []
    | l :: ls => lstripSp l :: ls
  let lines := if margin < maxsize then
      lines.head?.toList ++ lines.tail.map (·.drop margin) else lines
  let lines := dropTrailingEmpty lines
  let lines := lines.dropWhile (·.isEmpty)
  joinSep [10] lines

/-! ## `get_docstring` -/

/-- `x[0]` on the modelled types. Scope: an `obj` has no `__getitem__`. -/
def getItem0 (h : Heap) (r : Ref) : Except Exn (Heap × Ref) :=
  match h.get r with
  | .list xs | .tuple xs => match xs with
    | x :: _ => .ok (h, x)
    | [] => .error (excOf "IndexError" ((if h.isList r then "list" else "tuple") ++ " index out of range"))
  | .str s => match s with
    | c :: _ => .ok (h.alloc (.str [c]))
    | [] => .error (excOf "IndexError" "string index out of range")
  | .bytes s => match s with
    | c :: _ => .ok (h.alloc (.int (c : Int)))
    | [] => .error (excOf "IndexError" "index out of range")
  | .dict kvs => match kvs.find? (fun (k, _) => match h.get k with
        | .int 0 | .bool false => true
        | .float x => floatEqInt x 0
        | .complex a b => b.isZero && floatEqInt a 0
        | _ => false) with
    | some (_, v) => .ok (h, v)
    | none => .error (excOf "KeyError" "0")
  | _ => .error (typeErr ("'" ++ h.tpName r ++ "' object is not subscriptable"))

/-- `isinstance(x, str)` (scope: no `str` subclasses). -/
def strVal (h : Heap) (r : Ref) : Option (List Nat) :=
  match h.get r with
  | .str s => some s
  | _ => none

/-- `get_docstring(node, clean)`, `Lib/ast.py:339-351`: the heap and the result, `none` for `None`.
With `clean` the text is a new `str` (whether CPython hands back the same object when nothing
changes is not modelled). -/
def getDocstring (h : Heap) (node clean : Ref) : Except Exn (Heap × Option Ref) := do
  if !(h.isa node "AsyncFunctionDef" || h.isa node "FunctionDef" || h.isa node "ClassDef" ||
      h.isa node "Module") then
    throw (typeErr (strOf (UnicodeObj.unicodeRepr (cps (className h node))) ++
      " can't have docstrings"))
  let body ← h.getattr node "body"
  if !(← truth h body) then return (h, none)
  let body ← h.getattr node "body"
  let (h, b0) ← getItem0 h body
  if !h.isa b0 "Expr" then return (h, none)
  let body ← h.getattr node "body"
  let (h, b0) ← getItem0 h body
  let v ← h.getattr b0 "value"
  if !h.isa v "Constant" then return (h, none)
  let c ← h.getattr v "value"
  if (strVal h c).isNone then return (h, none)
  let t ← h.getattr v "value"
  if !(← truth h clean) then return (h, some t)
  match strVal h t with
  | some s => let (h, r) := h.alloc (.str (cleandoc s)); return (h, some r)
  | none => return (h, some t)

end PyLean.PyGrammar.AstLib
