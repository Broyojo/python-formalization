import PyLean.PyGrammar.AstLib.Compare
import PyLean.PyGrammar.AstLib.Loc

/-!
# `literal_eval` and `_convert_literal` (`Lib/ast.py:51-114`)

The node is any object: every attribute read is a `getattr` that can raise, and the `Dict`, `Tuple`,
`List` and `Set` fields are iterated as `map` iterates them. `dict` and `set` insert as
`PyDict_SetItem` and `set.add` do: an unhashable key raises, an equal key (`1`, `1.0`, `True`)
keeps the first key object. For a `str` argument, `parse(..., mode='eval')` is a parameter: what it
returns (a new tree on the heap) or raises, for every source text. Its own row is `parse`.
-/

namespace PyLean.PyGrammar.AstLib

open PyLean PyLean.Binary64 PyLean.PyGrammar.Lexer.TokPy

/-- `x - y` with `x` an `int` or `float` and `y` a `complex`: `complex_sub` with `v` real,
`_Py_rc_diff`, `Objects/complexobject.c:700-712` and `:723`. -/
def realMinusComplex (h : Heap) (a : Num) (re im : F64) : Except Exn (Heap × Ref) := do
  let d ← realToDouble a
  let c := _Py_rc_diff d ⟨re, im⟩
  return h.alloc (.complex c.re c.im)

/-- `x == 'set'`: a `str` compares by value, anything else modelled is unequal. -/
def eqLit (h : Heap) (r : Ref) (s : String) : Bool :=
  match h.get r with
  | .str x => x == cps s
  | _ => false

/-- `x == []`. -/
def eqEmptyList (h : Heap) (r : Ref) : Bool :=
  match h.get r with
  | .list xs => xs.isEmpty
  | _ => false

/-- `type(x) in (int, float, complex)` (`bool` is not). -/
def exactNum (h : Heap) (r : Ref) : Bool :=
  match h.get r with
  | .int _ | .float _ | .complex _ _ => true
  | _ => false

/-- `type(x) in (int, float)`. -/
def exactReal (h : Heap) (r : Ref) : Bool :=
  match h.get r with
  | .int _ | .float _ => true
  | _ => false

/-- `type(x) is complex`. -/
def exactComplex (h : Heap) (r : Ref) : Bool :=
  match h.get r with
  | .complex _ _ => true
  | _ => false

/-- `-x` for an exact number: a new object. -/
def negNum (h : Heap) (r : Ref) : Heap × Ref :=
  match h.get r with
  | .int n => h.alloc (.int (-n))
  | .float x => h.alloc (.float x.neg)
  | .complex a b => h.alloc (.complex a.neg b.neg)
  | _ => (h, r)

/-- `PyDict_SetItem(d, k, v)` on the items of a new dict: `hash(k)`, then the first equal key
(identity, then `==`) keeps its key object and takes `v`. -/
def dictInsert (h : Heap) (f : Nat) (kvs : List (Ref × Ref)) (k v : Ref) :
    Except Exn (List (Ref × Ref)) := do
  if let some t := unhashable h f k then
    throw (typeErr ("cannot use '" ++ h.tpName k ++ "' as a dict key (unhashable type: '" ++ t ++ "')"))
  let rec go : List (Ref × Ref) → Except Exn (Option (List (Ref × Ref)))
    | [] => .ok none
    | (k', v') :: r => do
      let e ← if k == k' then pure true else pyEq h f k k'
      if e then return some ((k', v) :: r)
      match ← go r with
      | some r' => return some ((k', v') :: r')
      | none => return none
  match ← go kvs with
  | some kvs' => return kvs'
  | none => return kvs ++ [(k, v)]

/-- `set.add(k)` on a new set. -/
def setInsert (h : Heap) (f : Nat) (xs : List Ref) (k : Ref) : Except Exn (List Ref) := do
  if let some t := unhashable h f k then
    throw (typeErr ("cannot use '" ++ h.tpName k ++ "' as a set element (unhashable type: '" ++ t ++ "')"))
  for x in xs do
    let e ← if k == x then pure true else pyEq h f k x
    if e then return xs
  return xs ++ [k]

/-- The `raise` at the end of `_convert_literal`, `Lib/ast.py:111-114`. -/
def malformed (f : Nat) (h : Heap) (n : Ref) : Except Exn (Heap × Ref) := do
  let lno ← h.getattrD n "lineno"
  let sfx ← match lno with
    | none => pure []
    | some l => do
      if ← truth h l then pure (cps " on line " ++ (← strOf' h f l)) else pure []
  let r ← reprOf h f n
  throw (excOf "ValueError" (strOf (cps "malformed node or string" ++ sfx ++ cps ": " ++ r)))

mutual
  /-- `_convert_literal(node)`, `Lib/ast.py:71-114`. -/
  def conv : Nat → Heap → Ref → Except Exn (Heap × Ref)
    | 0, _, _ => .error fuelExn
    | f + 1, h, n => do
      if h.isa n "Constant" then return (h, ← h.getattr n "value")
      let isDict ← if h.isa n "Dict" then do
          let lk ← pyLen h (← h.getattr n "keys")
          let lv ← pyLen h (← h.getattr n "values")
          pure (lk == lv)
        else pure false
      if isDict then
        let (h, ks) ← iterItems h (← h.getattr n "keys")
        let (h, vs) ← iterItems h (← h.getattr n "values")
        let (h, kvs) ← convDict f h ks vs []
        return h.alloc (.dict kvs)
      if h.isa n "Tuple" then
        let (h, xs) ← iterItems h (← h.getattr n "elts")
        let (h, rs) ← convList f h xs
        return h.alloc (.tuple rs)
      if h.isa n "List" then
        let (h, xs) ← iterItems h (← h.getattr n "elts")
        let (h, rs) ← convList f h xs
        return h.alloc (.list rs)
      if h.isa n "Set" then
        let (h, xs) ← iterItems h (← h.getattr n "elts")
        let (h, rs) ← convSet f h xs []
        return h.alloc (.set rs)
      let isSetCall ← if h.isa n "Call" then do
          let fn ← h.getattr n "func"
          if !h.isa fn "Name" then pure false else do
          if !eqLit h (← h.getattr fn "id") "set" then pure false else do
          let a ← h.getattr n "args"
          let k ← h.getattr n "keywords"
          if !(← pyEq h f a k) then pure false else pure (eqEmptyList h k)
        else pure false
      if isSetCall then return h.alloc (.set [])
      let unary ← if h.isa n "UnaryOp" then do
          let op ← h.getattr n "op"
          if !(h.isa op "UAdd" || h.isa op "USub") then pure none else do
          let o ← h.getattr n "operand"
          if !h.isa o "Constant" then pure none else do
          let v ← h.getattr o "value"
          pure (if exactNum h v then some v else none)
        else pure none
      if let some v := unary then
        if h.isa (← h.getattr n "op") "UAdd" then return (h, v)
        else return negNum h v
      let bin ← if h.isa n "BinOp" then do
          let op ← h.getattr n "op"
          if !(h.isa op "Add" || h.isa op "Sub") then pure none else do
          let l ← h.getattr n "left"
          if !(h.isa l "Constant" || h.isa l "UnaryOp") then pure none else do
          let r ← h.getattr n "right"
          if !h.isa r "Constant" then pure none else do
          let (h1, lv) ← conv f h (← h.getattr n "left")
          if !exactReal h1 lv then pure none else do
          let (h2, rv) ← conv f h1 (← h.getattr n "right")
          if !exactComplex h2 rv then pure none else pure (some (h2, lv, rv))
        else pure none
      if let some (h, lv, rv) := bin then
        if h.isa (← h.getattr n "op") "Add" then return ← pyAdd h lv rv
        else
          match numOf (h.get lv), h.get rv with
          | some a, .complex re im => return ← realMinusComplex h a re im
          | _, _ => return ← pyAdd h lv rv
      malformed f h n

  /-- `map(_convert_literal, xs)` drained. -/
  def convList : Nat → Heap → List Ref → Except Exn (Heap × List Ref)
    | 0, _, _ => .error fuelExn
    | _ + 1, h, [] => .ok (h, [])
    | f + 1, h, x :: xs => do
      let (h, v) ← conv f h x
      let (h, vs) ← convList f h xs
      return (h, v :: vs)

  /-- `set(map(_convert_literal, xs))`: each item converted, then added. -/
  def convSet : Nat → Heap → List Ref → List Ref → Except Exn (Heap × List Ref)
    | 0, _, _, _ => .error fuelExn
    | _ + 1, h, [], acc => .ok (h, acc)
    | f + 1, h, x :: xs, acc => do
      let (h, v) ← conv f h x
      convSet f h xs (← setInsert h f acc v)

  /-- `dict(zip(map(_convert_literal, keys), map(_convert_literal, values)))`: key `i`, then value
  `i`, then the insertion. -/
  def convDict : Nat → Heap → List Ref → List Ref → List (Ref × Ref) →
      Except Exn (Heap × List (Ref × Ref))
    | 0, _, _, _, _ => .error fuelExn
    | f + 1, h, k :: ks, v :: vs, acc => do
      let (h, kv) ← conv f h k
      let (h, vv) ← conv f h v
      convDict f h ks vs (← dictInsert h f acc kv vv)
    | _ + 1, h, _, _, acc => .ok (h, acc)
end

/-- `parse(source, mode='eval')`, a parameter: the new heap and the `Expression` it returns. -/
abbrev ParseEval := List Nat → Heap → Except Exn (Heap × Ref)

/-- `str.lstrip(" \t")`. -/
def lstripST (s : List Nat) : List Nat := s.dropWhile fun c => c == 32 || c == 9

/-- `literal_eval(node_or_string)`, `Lib/ast.py:60-64`. -/
def literalEval (P : ParseEval) (f : Nat) (h : Heap) (x : Ref) : Except Exn (Heap × Ref) := do
  match h.get x with
  | .str s =>
    let (h, e) ← P (lstripST s) h
    conv f h (← h.getattr e "body")
  | _ =>
    if h.isa x "Expression" then conv f h (← h.getattr x "body")
    else conv f h x

end PyLean.PyGrammar.AstLib
