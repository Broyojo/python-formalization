import PyLean.PyGrammar.AstLib.Visit

/-!
# `compare` (`Lib/ast.py:436-515`)

`compare_attributes` is any object; its truth value is taken only once the fields compared equal,
at each level. The leaf tests `a == b` (`:475`) and `a_attr != b_attr` (`:504`) are `pyEq` and
`pyNe`: the rich-comparison protocol with user `__eq__`/`__ne__` and a fallible `bool()` of the
result, which the `if not ...`/`if ...` around them takes. `getattr(x, name, sentinel)` is `getattrD` (`none` is the sentinel).
-/

namespace PyLean.PyGrammar.AstLib

open PyLean PyLean.PyGrammar.Lexer.TokPy

/-- `len(b)`. Scope: an `obj` has no `__len__`. -/
def pyLen (h : Heap) (r : Ref) : Except Exn Nat :=
  match h.get r with
  | .str s | .bytes s => .ok s.length
  | .list xs | .tuple xs | .set xs => .ok xs.length
  | .dict kvs => .ok kvs.length
  | _ => .error (typeErr ("object of type '" ++ h.tpName r ++ "' has no len()"))

mutual
  /-- `compare(a, b, compare_attributes=ca)`, `Lib/ast.py:509-515`. -/
  def cmpNodes : Nat → Heap → Ref → Ref → Ref → Except Exn Bool
    | 0, _, _, _, _ => .error fuelExn
    | f + 1, h, ca, a, b =>
      if !h.sameType a b then .ok false
      else match cmpFields f h ca a b with
        | .error e => .error e
        | .ok false => .ok false
        | .ok true =>
          match truth h ca with
          | .error e => .error e
          | .ok false => .ok true
          | .ok true =>
            match cmpAttrs f h a b with
            | .error e => .error e
            | .ok r => .ok r

  /-- `_compare(a, b)`, `Lib/ast.py:454-475`. -/
  def cmpVal : Nat → Heap → Ref → Ref → Ref → Except Exn Bool
    | 0, _, _, _, _ => .error fuelExn
    | f + 1, h, ca, a, b =>
      if h.isAst a then cmpNodes f h ca a b
      else if h.isList a then do
        let la := (listItems h a).length
        let lb ← pyLen h b
        if la != lb then return false
        let (h', bs) ← iterItems h b
        cmpItems f h' ca (listItems h a) bs
      else if !h.sameType a b then .ok false
      else pyEq h f a b

  /-- `for a_item, b_item in zip(a, b): if not _compare(a_item, b_item): return False`
  `else: return True`, `Lib/ast.py:469-473`. -/
  def cmpItems : Nat → Heap → Ref → List Ref → List Ref → Except Exn Bool
    | 0, _, _, _, _ => .error fuelExn
    | f + 1, h, ca, x :: xs, y :: ys => do
      if ← cmpVal f h ca x y then cmpItems f h ca xs ys else return false
    | _ + 1, _, _, _, _ => .ok true

  /-- `_compare_fields(a, b)`, `Lib/ast.py:477-492`. -/
  def cmpFields : Nat → Heap → Ref → Ref → Ref → Except Exn Bool
    | 0, _, _, _, _ => .error fuelExn
    | f + 1, h, ca, a, b => do
      if (← h.fieldsOf a) != (← h.fieldsOf b) then return false
      cmpFieldList f h ca a b (← h.fieldsOf a)

  /-- The loop of `_compare_fields`, `Lib/ast.py:480-490`. -/
  def cmpFieldList : Nat → Heap → Ref → Ref → Ref → List String → Except Exn Bool
    | 0, _, _, _, _, _ => .error fuelExn
    | _ + 1, _, _, _, _, [] => .ok true
    | f + 1, h, ca, a, b, fld :: rest => do
      let x ← h.getattrD a fld
      let y ← h.getattrD b fld
      match x, y with
      | none, none => cmpFieldList f h ca a b rest
      | some x, some y =>
        if ← cmpVal f h ca x y then cmpFieldList f h ca a b rest else return false
      | _, _ => return false

  /-- `_compare_attributes(a, b)`, `Lib/ast.py:494-507`. -/
  def cmpAttrs : Nat → Heap → Ref → Ref → Except Exn Bool
    | 0, _, _, _ => .error fuelExn
    | f + 1, h, a, b => do
      if (← h.attributesOf a) != (← h.attributesOf b) then return false
      cmpAttrList f h a b (← h.attributesOf a)

  /-- The loop of `_compare_attributes`: `a_attr != b_attr` (`pyNe`, the full protocol, then
  `bool()` by the `if`), with no type test. -/
  def cmpAttrList : Nat → Heap → Ref → Ref → List String → Except Exn Bool
    | 0, _, _, _, _ => .error fuelExn
    | _ + 1, _, _, _, [] => .ok true
    | f + 1, h, a, b, nm :: rest => do
      let x ← h.getattrD a nm
      let y ← h.getattrD b nm
      match x, y with
      | none, none => cmpAttrList f h a b rest
      | some x, some y =>
        if ← pyNe h f x y then return false else cmpAttrList f h a b rest
      | _, _ => return false
end

/-- `ast.compare(a, b, compare_attributes=ca)`. -/
def compare (f : Nat) (h : Heap) (a b ca : Ref) : Except Exn Bool := cmpNodes f h ca a b

end PyLean.PyGrammar.AstLib
