import PyLean.PyGrammar.AstLib.Heap

/-!
# `iter_fields`, `iter_child_nodes`, `walk` (`Lib/ast.py:304-327`, `:422-433`)

The three are generators. Each is a state and a `next()`: what one `next()` does to a heap that the
caller may have changed since the last one. `node._fields` is read at the first `next()`, as the
generator body only starts then. A `list` field is iterated by a list iterator, which reads the
list's current items at each step. `send`, `throw` and `close` are not modelled (a stated scope
limit), nor what a generator does after it raised.
-/

namespace PyLean.PyGrammar.AstLib

open PyLean PyLean.PyGrammar.Lexer.TokPy

/-! ## `iter_fields`, `Lib/ast.py:304-313` -/

/-- `for field in rest: try: yield field, getattr(node, field) except AttributeError: pass`, up to
the next `yield`: the item and the fields still to try, `none` at the end. -/
def ifScan (h : Heap) (n : Ref) : List String → Except Exn (Option ((String × Ref) × List String))
  | [] => .ok none
  | f :: fs =>
    match h.getattr n f with
    | .ok v => .ok (some ((f, v), fs))
    | .error e => if e.isa "AttributeError" then ifScan h n fs else .error e

/-- A state of an `iter_fields(node)` generator: not started, or suspended at a `yield` with the
fields still to try. -/
inductive IFGen where
  | fresh (node : Ref)
  | run (node : Ref) (rest : List String)
  deriving Repr, DecidableEq

/-- `next()` of `iter_fields(node)`: the body starts with `node._fields` (`Lib/ast.py:309`). -/
def ifNext (h : Heap) : IFGen → Except Exn (Option ((String × Ref) × IFGen))
  | .fresh n => do
    let fs ← h.fieldsOf n
    let r ← ifScan h n fs
    return r.map fun (it, rest) => (it, .run n rest)
  | .run n rest => do
    let r ← ifScan h n rest
    return r.map fun (it, rest') => (it, .run n rest')

/-- `list(iter_fields(node))` on a heap nothing changes meanwhile. -/
def ifAllF (h : Heap) (n : Ref) : List String → Except Exn (List (String × Ref))
  | [] => .ok []
  | f :: fs =>
    match h.getattr n f with
    | .ok v => do return (f, v) :: (← ifAllF h n fs)
    | .error e => if e.isa "AttributeError" then ifAllF h n fs else .error e

def ifAll (h : Heap) (n : Ref) : Except Exn (List (String × Ref)) := do
  ifAllF h n (← h.fieldsOf n)

/-! ## `iter_child_nodes`, `Lib/ast.py:316-327` -/

/-- The items of a `list` (empty for anything else). -/
def listItems (h : Heap) (r : Ref) : List Ref :=
  match h.get r with
  | .list xs => xs
  | _ => []

/-- `for item in field: if isinstance(item, AST): yield item`, from index `i`: the item and the
index after it. -/
def firstAst (h : Heap) : List Ref → Nat → Option (Ref × Nat)
  | [], _ => none
  | x :: xs, 0 => if h.isAst x then some (x, 1) else (firstAst h xs 0).map fun (y, j) => (y, j + 1)
  | _ :: xs, i + 1 => (firstAst h xs i).map fun (y, j) => (y, j + 1)

/-- The outer loop of `iter_child_nodes` over what `iter_fields` still yields, up to the next
`yield`, `Lib/ast.py:321-327`. `iter_fields`' own loop (`ifScan`) is inlined; `icOuter_eq` shows it
is `ifScan` step by step. -/
def icOuter (h : Heap) (n : Ref) : List String → Except Exn (Option (Ref × (List String × Option (Ref × Nat))))
  | [] => .ok none
  | f :: fs =>
    match h.getattr n f with
    | .error e => if e.isa "AttributeError" then icOuter h n fs else .error e
    | .ok v =>
      if h.isAst v then .ok (some (v, (fs, none)))
      else if h.isList v then
        match firstAst h (listItems h v) 0 with
        | some (x, j) => .ok (some (x, (fs, some (v, j))))
        | none => icOuter h n fs
      else icOuter h n fs

/-- A state of `iter_child_nodes(node)`: not started, suspended in the outer loop with
`iter_fields`' remaining fields, or in the inner loop over list `lst` at index `i`. -/
inductive ICGen where
  | fresh (node : Ref)
  | outer (node : Ref) (rest : List String)
  | inner (node : Ref) (rest : List String) (lst : Ref) (i : Nat)
  deriving Repr, DecidableEq

def ICGen.ofStep (n : Ref) : Ref × (List String × Option (Ref × Nat)) → Ref × ICGen
  | (x, (rest, none)) => (x, .outer n rest)
  | (x, (rest, some (l, j))) => (x, .inner n rest l j)

/-- `next()` of `iter_child_nodes(node)`. -/
def icNext (h : Heap) : ICGen → Except Exn (Option (Ref × ICGen))
  | .fresh n => do
    let fs ← h.fieldsOf n
    return (← icOuter h n fs).map (ICGen.ofStep n)
  | .outer n rest => do return (← icOuter h n rest).map (ICGen.ofStep n)
  | .inner n rest l i =>
    match firstAst h (listItems h l) i with
    | some (x, j) => .ok (some (x, .inner n rest l j))
    | none => do return (← icOuter h n rest).map (ICGen.ofStep n)

/-- `list(iter_child_nodes(node))` on a heap nothing changes meanwhile (as in `walk`'s
`todo.extend`). -/
def icAllF (h : Heap) (n : Ref) : List String → Except Exn (List Ref)
  | [] => .ok []
  | f :: fs =>
    match h.getattr n f with
    | .error e => if e.isa "AttributeError" then icAllF h n fs else .error e
    | .ok v =>
      if h.isAst v then do return v :: (← icAllF h n fs)
      else if h.isList v then do return (listItems h v).filter h.isAst ++ (← icAllF h n fs)
      else icAllF h n fs

def icAll (h : Heap) (n : Ref) : Except Exn (List Ref) := do
  icAllF h n (← h.fieldsOf n)

/-! ## `walk`, `Lib/ast.py:422-433` -/

/-- `next()` of `walk(node)` with deque `todo`: `node = todo.popleft()`,
`todo.extend(iter_child_nodes(node))`, then `yield node`. `walk(node)` starts with `[node]`. -/
def walkNext (h : Heap) : List Ref → Except Exn (Option (Ref × List Ref))
  | [] => .ok none
  | n :: todo => do
    let cs ← icAll h n
    return some (n, todo ++ cs)

/-- `list(walk(node))` on a heap nothing changes meanwhile, with fuel. -/
def walkAll (h : Heap) : Nat → List Ref → Except Exn (List Ref)
  | 0, _ => .error fuelExn
  | f + 1, todo =>
    match walkNext h todo with
    | .error e => .error e
    | .ok none => .ok []
    | .ok (some (n, todo')) => do return n :: (← walkAll h f todo')

end PyLean.PyGrammar.AstLib
