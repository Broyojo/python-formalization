import PyLean.PyGrammar.AstLib.Iter

/-!
# `NodeVisitor.visit`, `NodeVisitor.generic_visit`, `NodeTransformer.generic_visit`
(`Lib/ast.py:538-552`, `:591-611`)

A visitor is an instance of a subclass of `NodeVisitor` or `NodeTransformer`. Its `visit_<Class>`
attributes are user code: `getattr(self, name)` finds nothing, raises, or finds a method, and a
method called with `node` returns an object, raises, or calls `self.generic_visit(node)` and then
returns its result or an object of its own (`Behav`). Scope: `generic_visit` and `visit` are the
class's own (not overridden), and a method has no other effect.
-/

namespace PyLean.PyGrammar.AstLib

open PyLean PyLean.PyGrammar.Lexer.TokPy

/-- What a visitor method does when called with `node`. -/
inductive Behav where
  /-- `return r` -/
  | ret (r : Ref)
  /-- `return` (no value): `None` -/
  | retNone
  | raise (e : Exn)
  /-- `return self.generic_visit(node)` -/
  | generic
  /-- `self.generic_visit(node); return r` -/
  | genericThen (r : Ref)
  deriving Repr, DecidableEq

/-- What `getattr(self, 'visit_' + name)` does. -/
inductive MLook where
  | found (b : Behav)
  | raises (e : Exn)
  deriving Repr, DecidableEq

/-- A visitor: its `visit_*` attributes (absent when not listed) and its base class. -/
structure Visitor where
  meths : List (String × MLook)
  transformer : Bool
  deriving Repr, DecidableEq

/-- `getattr(self, method, self.generic_visit)`: the method found, or `none` for the default
(on any `AttributeError`). -/
def Visitor.lookup (V : Visitor) (name : String) : Except Exn (Option Behav) :=
  match V.meths.lookup name with
  | none => .ok none
  | some (.found b) => .ok (some b)
  | some (.raises e) => if e.isa "AttributeError" then .ok none else .error e

/-- `node.__class__.__name__`. -/
def className (h : Heap) (n : Ref) : String := h.tpName n

/-- A return value: `none` is the `None` of a bare `return`. -/
def isNoneR (h : Heap) : Option Ref → Bool
  | none => true
  | some r => h.isNone r

/-- `list.extend(value)` with a `value` that is not `None` and not a node: the items it yields.
`str` and `bytes` yield new one-character `str` and `int` cells; an `obj` of a user iterable class
yields what its class's table gives and then stops or raises, and any other `obj` is not iterable.
Scope: a `set` yields its items in the model's order. -/
def iterItems (h : Heap) (r : Ref) : Except Exn (Heap × List Ref) :=
  match h.get r with
  | .list xs | .tuple xs | .set xs => .ok (h, xs)
  | .dict kvs => .ok (h, kvs.map Prod.fst)
  | .str s => .ok (s.foldl (fun (acc : Heap × List Ref) c =>
      let (h', x) := acc.1.alloc (.str [c]); (h', acc.2 ++ [x])) (h, []))
  | .bytes s => .ok (s.foldl (fun (acc : Heap × List Ref) (c : Nat) =>
      let (h', x) := acc.1.alloc (.int (c : Int)); (h', acc.2 ++ [x])) (h, []))
  | .obj c _ _ _ =>
    match (h.cls c).iter with
    | some d =>
      match (d.call r).err with
      | none => .ok (h, (d.call r).items)
      | some e => .error e
    | none => .error (typeErr ("'" ++ h.tpName r ++ "' object is not iterable"))
  | _ => .error (typeErr ("'" ++ h.tpName r ++ "' object is not iterable"))

/-- Iterating `r` lazily, as `map` over it does: `iter(r)` fails at once for a non-iterable;
otherwise the items it yields and the exception (if any) its `__next__` raises after them, so a
consumer can act on the items before the error. -/
def iterOut (h : Heap) (r : Ref) : Except Exn (Heap × List Ref × Option Exn) :=
  match h.get r with
  | .obj c _ _ _ =>
    match (h.cls c).iter with
    | some d => .ok (h, (d.call r).items, (d.call r).err)
    | none => .error (typeErr ("'" ++ h.tpName r ++ "' object is not iterable"))
  | _ =>
    match iterItems h r with
    | .error e => .error e
    | .ok (h', xs) => .ok (h', xs, none)

/-- `old_value[:] = new_values` on a `list`. -/
def setItems (h : Heap) (l : Ref) (xs : List Ref) : Heap := h.set l (.list xs)

mutual
  /-- `NodeVisitor.visit(self, node)`, `Lib/ast.py:538-542`. -/
  def visit : Nat → Visitor → Heap → Ref → Except Exn (Heap × Option Ref)
    | 0, _, _, _ => .error fuelExn
    | f + 1, V, h, n =>
      match V.lookup ("visit_" ++ className h n) with
      | .error e => .error e
      | .ok none => genericVisit f V h n
      | .ok (some b) => callB f V h n b

  /-- `visitor(node)` for a method found on the visitor. -/
  def callB : Nat → Visitor → Heap → Ref → Behav → Except Exn (Heap × Option Ref)
    | 0, _, _, _, _ => .error fuelExn
    | _ + 1, _, h, _, .ret r => .ok (h, some r)
    | _ + 1, _, h, _, .retNone => .ok (h, none)
    | _ + 1, _, _, _, .raise e => .error e
    | f + 1, V, h, n, .generic => genericVisit f V h n
    | f + 1, V, h, n, .genericThen r => do
      let (h, _) ← genericVisit f V h n
      return (h, some r)

  /-- `self.generic_visit(node)`: `NodeVisitor`'s, which returns `None`, or `NodeTransformer`'s,
  which returns `node`. -/
  def genericVisit : Nat → Visitor → Heap → Ref → Except Exn (Heap × Option Ref)
    | 0, _, _, _ => .error fuelExn
    | f + 1, V, h, n =>
      if V.transformer then do return (← ntFields f V h n (.fresh n), some n)
      else do return (← nvFields f V h (.fresh n), none)

  /-- `NodeVisitor.generic_visit`, `Lib/ast.py:546-552`: `for field, value in iter_fields(node)`. -/
  def nvFields : Nat → Visitor → Heap → IFGen → Except Exn Heap
    | 0, _, _, _ => .error fuelExn
    | f + 1, V, h, g =>
      match ifNext h g with
      | .error e => .error e
      | .ok none => .ok h
      | .ok (some ((_, v), g')) =>
        if h.isList v then do nvFields f V (← nvList f V h v 0) g'
        else if h.isAst v then do
          let (h, _) ← visit f V h v
          nvFields f V h g'
        else nvFields f V h g'

  /-- `for item in value: if isinstance(item, AST): self.visit(item)`, `Lib/ast.py:548-550`, over
  the live list from index `i`. -/
  def nvList : Nat → Visitor → Heap → Ref → Nat → Except Exn Heap
    | 0, _, _, _, _ => .error fuelExn
    | f + 1, V, h, l, i =>
      match (listItems h l)[i]? with
      | none => .ok h
      | some x =>
        if h.isAst x then do
          let (h, _) ← visit f V h x
          nvList f V h l (i + 1)
        else nvList f V h l (i + 1)

  /-- `NodeTransformer.generic_visit`, `Lib/ast.py:591-611`, the loop over `iter_fields(node)`. -/
  def ntFields : Nat → Visitor → Heap → Ref → IFGen → Except Exn Heap
    | 0, _, _, _, _ => .error fuelExn
    | f + 1, V, h, n, g =>
      match ifNext h g with
      | .error e => .error e
      | .ok none => .ok h
      | .ok (some ((field, old), g')) =>
        if h.isList old then do
          let (h, nv) ← ntList f V h old 0 []
          ntFields f V (setItems h old nv) n g'
        else if h.isAst old then do
          let (h, r) ← visit f V h old
          let h ← if isNoneR h r then h.delattr n field
            else match r with
              | some r => h.setattr n field r
              | none => h.delattr n field
          ntFields f V h n g'
        else ntFields f V h n g'

  /-- `for value in old_value: ...`, `Lib/ast.py:595-603`, building `new_values`. -/
  def ntList : Nat → Visitor → Heap → Ref → Nat → List Ref → Except Exn (Heap × List Ref)
    | 0, _, _, _, _, _ => .error fuelExn
    | f + 1, V, h, l, i, acc =>
      match (listItems h l)[i]? with
      | none => .ok (h, acc)
      | some x =>
        if h.isAst x then do
          let (h, r) ← visit f V h x
          match r with
          | none => ntList f V h l (i + 1) acc
          | some r =>
            if h.isNone r then ntList f V h l (i + 1) acc
            else if !h.isAst r then do
              let (h, items) ← iterItems h r
              ntList f V h l (i + 1) (acc ++ items)
            else ntList f V h l (i + 1) (acc ++ [r])
        else ntList f V h l (i + 1) (acc ++ [x])
end

end PyLean.PyGrammar.AstLib
