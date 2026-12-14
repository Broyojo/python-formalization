import PyLean.PyGrammar.AstLib.Compare
import PyLean.PyGrammar.AstLib.Loc

/-!
# `literal_eval` and `_convert_literal` (`Lib/ast.py:51-114`)

The node is any object: every attribute read is a `getattr` that can raise, and the `Dict`, `Tuple`,
`List` and `Set` fields are iterated as `map` iterates them: lazily (`iterOut`), so each item is
converted before a later `__next__` raises (a `Dict`'s fields have their `len` taken first, which an
`obj` does not have). `dict` and `set` insert as
`PyDict_SetItem` and `set.add` do: an unhashable key raises, an equal key (`1`, `1.0`, `True`)
keeps the first key object. `literal_eval` itself is in `LiteralEval.lean`.
-/

namespace PyLean.PyGrammar.AstLib

open PyLean PyLean.Binary64 PyLean.PyGrammar.Lexer.TokPy

/-- `x - y` with `x` an `int` or `float` and `y` a `complex`: `complex_sub` with `v` real,
`_Py_rc_diff`, `Objects/complexobject.c:700-712` and `:723`. -/
def realMinusComplex (h : Heap) (a : Num) (re im : F64) : Except Exn (Heap × Ref) := do
  let d ← realToDouble a
  let c := _Py_rc_diff d ⟨re, im⟩
  return h.alloc (.complex c.re c.im)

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

/-- Whether a set or dict probe for `a` can reach the stored `b` with an equal hash and compare
them (`Objects/setobject.c` `set_add_entry`, `Objects/dictobject.c` `_Py_dict_lookup`: an entry is
compared only when its stored hash equals the key's). Value cells (numbers, strings, bytes, `None`,
...) may collide; comparing them is exact and calls no Python code, so they are always compared. An
object with the default identity hash matches only itself; a tuple's hash combines its items', so
two tuples can match only with the same length and pairwise matching items. Scope: identity hashes
of distinct objects (derived from addresses) are taken as distinct from every other element's hash. -/
def hashMayMatch (h : Heap) : Nat → Ref → Ref → Bool
  | 0, _, _ => true
  | f + 1, a, b =>
    a == b ||
    match h.get a, h.get b with
    | .obj .., _ => false
    | _, .obj .. => false
    | .tuple xs, .tuple ys =>
      xs.length == ys.length && (xs.zip ys).all fun (x, y) => hashMayMatch h f x y
    | _, _ => true

/-- `PyDict_SetItem(d, k, v)` on the items of a new dict: `hash(k)`, then the first equal key
(identity, then `stored == k` when the hashes can match, `Objects/dictobject.c:1182-1200`) keeps its key
object and takes `v`. -/
def dictInsert (h : Heap) (f : Nat) (kvs : List (Ref × Ref)) (k v : Ref) :
    Except Exn (List (Ref × Ref)) := do
  if let some t := unhashable h f k then
    throw (typeErr ("cannot use '" ++ h.tpName k ++ "' as a dict key (unhashable type: '" ++ t ++ "')"))
  let rec go : List (Ref × Ref) → Except Exn (Option (List (Ref × Ref)))
    | [] => .ok none
    | (k', v') :: r => do
      let e ← if k == k' then pure true
        else if hashMayMatch h f k k' then pyEq h f k' k else pure false
      if e then return some ((k', v) :: r)
      match ← go r with
      | some r' => return some ((k', v') :: r')
      | none => return none
  match ← go kvs with
  | some kvs' => return kvs'
  | none => return kvs ++ [(k, v)]

/-- `set.add(k)` on a new set: `hash(k)`, then the first element that is `k` or, when the hashes can
match, makes `stored == k` true (`Objects/setobject.c:253-298`) keeps the set as it is. -/
def setInsert (h : Heap) (f : Nat) (xs : List Ref) (k : Ref) : Except Exn (List Ref) := do
  if let some t := unhashable h f k then
    throw (typeErr ("cannot use '" ++ h.tpName k ++ "' as a set element (unhashable type: '" ++ t ++ "')"))
  for x in xs do
    let e ← if k == x then pure true
      else if hashMayMatch h f k x then pyEq h f x k else pure false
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
        let (h, xs, err) ← iterOut h (← h.getattr n "elts")
        let (h, rs) ← convList f h xs
        if let some e := err then throw e
        return h.alloc (.tuple rs)
      if h.isa n "List" then
        let (h, xs, err) ← iterOut h (← h.getattr n "elts")
        let (h, rs) ← convList f h xs
        if let some e := err then throw e
        return h.alloc (.list rs)
      if h.isa n "Set" then
        let (h, xs, err) ← iterOut h (← h.getattr n "elts")
        let (h, rs) ← convSet f h xs []
        if let some e := err then throw e
        return h.alloc (.set rs)
      let isSetCall ← if h.isa n "Call" then do
          let fn ← h.getattr n "func"
          if !h.isa fn "Name" then pure false else do
          if !(← eqFresh h f (← h.getattr fn "id") (.str (cps "set"))) then pure false else do
          let a ← h.getattr n "args"
          let k ← h.getattr n "keywords"
          if !(← pyEq h f a k) then pure false else eqFresh h f k (.list [])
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
          let (h2, rv) ← conv f h1 (← h1.getattr n "right")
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

end PyLean.PyGrammar.AstLib
