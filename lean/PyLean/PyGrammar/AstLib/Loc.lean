import PyLean.PyGrammar.AstLib.Iter

/-!
# `copy_location`, `fix_missing_locations`, `increment_lineno` (`Lib/ast.py:229-301`)

Each mutates node objects in place, so a node reached twice (shared by two parents) is changed
twice, and a change is seen through every reference.
-/

namespace PyLean.PyGrammar.AstLib

open PyLean PyLean.Binary64 PyLean.PyGrammar.Lexer.TokPy

/-! ## `a + b` -/

def ofPyExc (e : PyExc) : Exn := excOf e.className e.message

/-- `TypeError` of `a + b` when neither side's `__add__` handles the other. -/
def addTypeErr (ta tb : String) : Exn :=
  typeErr ("unsupported operand type(s) for +: '" ++ ta ++ "' and '" ++ tb ++ "'")

/-- An `int` or `float` operand as a double (`real_to_double`, `Objects/complexobject.c:660-672`,
through `PyLong_AsDouble`). -/
def realToDouble : Num → Except Exn F64
  | .int n => match PyLong_AsDouble n with
    | .ok x => .ok x
    | .error e => .error (ofPyExc e)
  | .float x => .ok x
  | .complex re _ => .ok re

/-- `a + b` (`PyNumber_Add`) for the modelled builtin types. A number result is a new cell. Scope:
`obj` instances define no `__add__`/`__radd__`. -/
def pyAdd (h : Heap) (a b : Ref) : Except Exn (Heap × Ref) :=
  match numOf (h.get a), numOf (h.get b) with
  | some (.int x), some (.int y) => .ok (h.alloc (.int (x + y)))
  | some (.complex p q), some (.complex r s) =>
    let c := _Py_c_sum ⟨p, q⟩ ⟨r, s⟩
    .ok (h.alloc (.complex c.re c.im))
  | some x, some (.complex r s) => do
    -- `complex_add` with `w` complex and `v` real: `_Py_rc_sum`, `Objects/complexobject.c:700-712`
    let d ← realToDouble x
    let c := _Py_rc_sum d ⟨r, s⟩
    return h.alloc (.complex c.re c.im)
  | some (.complex p q), some y => do
    let d ← realToDouble y
    let c := _Py_cr_sum ⟨p, q⟩ d
    return h.alloc (.complex c.re c.im)
  | some x, some y => do
    -- `float_add`: both converted, `Objects/floatobject.c` `CONVERT_TO_DOUBLE`
    let dx ← realToDouble x
    let dy ← realToDouble y
    return h.alloc (.float (F64.add dx dy))
  | _, _ =>
    match h.get a, h.get b with
    | .str x, .str y => .ok (h.alloc (.str (x ++ y)))
    | .str _, _ => .error (typeErr ("can only concatenate str (not \"" ++ h.tpName b ++ "\") to str"))
    | .list x, .list y => .ok (h.alloc (.list (x ++ y)))
    | .list _, _ => .error (typeErr ("can only concatenate list (not \"" ++ h.tpName b ++ "\") to list"))
    | .tuple x, .tuple y => .ok (h.alloc (.tuple (x ++ y)))
    | .tuple _, _ => .error (typeErr ("can only concatenate tuple (not \"" ++ h.tpName b ++ "\") to tuple"))
    | .bytes x, .bytes y => .ok (h.alloc (.bytes (x ++ y)))
    | .bytes _, _ => .error (typeErr ("can't concat " ++ h.tpName b ++ " to bytes"))
    | _, _ => .error (addTypeErr (h.tpName a) (h.tpName b))

/-! ## `copy_location`, `Lib/ast.py:229-243` -/

/-- The four names of the loop, `Lib/ast.py:234`. -/
def locAttrs : List String := ["lineno", "col_offset", "end_lineno", "end_col_offset"]

/-- `getattr(x, attr, None) is None`: absent, or `None`. -/
def noneOr (h : Heap) : Option Ref → Bool
  | none => true
  | some r => h.isNone r

/-- One iteration of `copy_location`'s loop, `Lib/ast.py:235-242`. -/
def copyLocStep (h : Heap) (new old : Ref) (attr : String) : Except Exn Heap := do
  if !(← h.attributesOf old).contains attr then return h
  if !(← h.attributesOf new).contains attr then return h
  let value ← h.getattrD old attr
  let go ← if !noneOr h value then pure true
    else do
      let ha ← h.hasattr old attr
      pure (ha && "end_".isPrefixOf attr)
  if !go then return h
  match value with
  | some v => h.setattr new attr v
  | none =>
    -- `setattr(new_node, attr, None)` with the default `None`
    let (h', v) := h.alloc .none
    h'.setattr new attr v

/-- The loop over `attrs`. -/
def copyLocLoop (new old : Ref) : List String → Heap → Except Exn Heap
  | [], h => .ok h
  | a :: as, h => do copyLocLoop new old as (← copyLocStep h new old a)

/-- `copy_location(new_node, old_node)`: the heap after, and `new_node`. -/
def copyLocation (h : Heap) (new old : Ref) : Except Exn (Heap × Ref) := do
  return (← copyLocLoop new old locAttrs h, new)

/-! ## `fix_missing_locations`, `Lib/ast.py:246-278` -/

/-- The four locations `_fix` hands down. -/
structure Locs where
  lineno : Ref
  col : Ref
  endLineno : Ref
  endCol : Ref
  deriving Repr, DecidableEq

/-- `if 'lineno' in node._attributes: if not hasattr(node, 'lineno'): node.lineno = lineno
else: lineno = node.lineno` (and likewise `col_offset`), `Lib/ast.py:255-259`. -/
def fixHas (h : Heap) (n : Ref) (name : String) (cur : Ref) : Except Exn (Heap × Ref) := do
  if !(← h.attributesOf n).contains name then return (h, cur)
  if !(← h.hasattr n name) then return (← h.setattr n name cur, cur)
  return (h, ← h.getattr n name)

/-- `if 'end_lineno' in node._attributes: if getattr(node, 'end_lineno', None) is None:
node.end_lineno = end_lineno else: end_lineno = node.end_lineno`, `Lib/ast.py:260-264`. -/
def fixNone (h : Heap) (n : Ref) (name : String) (cur : Ref) : Except Exn (Heap × Ref) := do
  if !(← h.attributesOf n).contains name then return (h, cur)
  if noneOr h (← h.getattrD n name) then return (← h.setattr n name cur, cur)
  return (h, ← h.getattr n name)

/-- The four tests of `_fix`, `Lib/ast.py:255-274`, in source order. -/
def fixOwn (h : Heap) (n : Ref) (L : Locs) : Except Exn (Heap × Locs) := do
  let (h, lineno) ← fixHas h n "lineno" L.lineno
  let (h, endLineno) ← fixNone h n "end_lineno" L.endLineno
  let (h, col) ← fixHas h n "col_offset" L.col
  let (h, endCol) ← fixNone h n "end_col_offset" L.endCol
  return (h, { lineno, col, endLineno, endCol })

mutual
  /-- `_fix(node, ...)`, `Lib/ast.py:254-276`. -/
  def fixNode : Nat → Heap → Ref → Locs → Except Exn Heap
    | 0, _, _, _ => .error fuelExn
    | f + 1, h, n, L => do
      let (h, L') ← fixOwn h n L
      fixKids f h (.fresh n) L'

  /-- `for child in iter_child_nodes(node): _fix(child, ...)`, `Lib/ast.py:275-276`. -/
  def fixKids : Nat → Heap → ICGen → Locs → Except Exn Heap
    | 0, _, _, _ => .error fuelExn
    | f + 1, h, g, L =>
      match icNext h g with
      | .error e => .error e
      | .ok none => .ok h
      | .ok (some (c, g')) => do
        let h' ← fixNode f h c L
        fixKids f h' g' L
end

/-- `fix_missing_locations(node)`, `Lib/ast.py:277-278`: `_fix(node, 1, 0, 1, 0)`, then `node`.
The four ints are new cells. -/
def fixMissing (f : Nat) (h : Heap) (n : Ref) : Except Exn (Heap × Ref) := do
  let (h, one) := h.alloc (.int 1)
  let (h, zero) := h.alloc (.int 0)
  let (h, one') := h.alloc (.int 1)
  let (h, zero') := h.alloc (.int 0)
  return (← fixNode f h n { lineno := one, col := zero, endLineno := one', endCol := zero' }, n)

/-! ## `increment_lineno`, `Lib/ast.py:281-301` -/

/-- `child.<name> = getattr(child, <name>, 0) + n`. -/
def bumpAttr (h : Heap) (c : Ref) (name : String) (n : Ref) : Except Exn Heap := do
  let v ← h.getattrD c name
  let (h, v) := match v with
    | some v => (h, v)
    | none => h.alloc (.int 0)
  let (h, s) ← pyAdd h v n
  h.setattr c name s

/-- The body of the loop for one `child`, `Lib/ast.py:288-300`. -/
def incrStep (h : Heap) (c n : Ref) : Except Exn Heap := do
  if h.isa c "TypeIgnore" then return ← bumpAttr h c "lineno" n
  let h ← if (← h.attributesOf c).contains "lineno" then bumpAttr h c "lineno" n else pure h
  if !(← h.attributesOf c).contains "end_lineno" then return h
  let e ← h.getattrD c "end_lineno"
  let (h, e) := match e with
    | some v => (h, v)
    | none => h.alloc (.int 0)
  if h.isNone e then return h
  let (h, s) ← pyAdd h e n
  h.setattr c "end_lineno" s

/-- `for child in walk(node): ...`: `walk`'s `next()` on the heap as it is at each step. -/
def incrLoop : Nat → Heap → List Ref → Ref → Except Exn Heap
  | 0, _, _, _ => .error fuelExn
  | f + 1, h, todo, n =>
    match walkNext h todo with
    | .error e => .error e
    | .ok none => .ok h
    | .ok (some (c, todo')) => do incrLoop f (← incrStep h c n) todo' n

/-- `increment_lineno(node, n)`: the heap after, and `node`. -/
def incrementLineno (f : Nat) (h : Heap) (node n : Ref) : Except Exn (Heap × Ref) := do
  return (← incrLoop f h [node] n, node)

end PyLean.PyGrammar.AstLib
