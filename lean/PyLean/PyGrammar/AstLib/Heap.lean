import PyLean.PyGrammar.Lexer.TokPy
import PyLean.Binary64.Complex
import PyLean.Binary64.Float
import PyLean.UnicodeObj.Repr
import PyLean.BytesObj.Bytes.Obj

/-!
# Objects for the tree helpers of `Lib/ast.py` (CPython 3.15.2)

The helpers of `Lib/ast.py` read and write attributes of shared, mutable node objects and are
duck-typed: anything with `_fields` is walked. They are modelled on a heap of objects, so that
identity is a cell number and a mutation is seen through every reference.

* A cell is a builtin value (`None`, `...`, `bool`, `int`, `float`, `complex`, `str`, `bytes`,
  `list`, `tuple`, `dict`, `set`) or an instance (`obj`) of a class from the heap's class table:
  an `ast` node class, a user subclass of one, or any other class (a duck-typed object).
* A class (`Cls`) has its `__name__`, the names of its MRO (classes are modelled by identity, a
  stated scope limit: `isinstance(x, Constant)` is "`Constant` is in the MRO"), `_fields`,
  `_attributes` and `_field_types` (each possibly absent, then reading it raises
  `AttributeError`), its class attributes (`Name.end_lineno` is `None` on the class), and the data
  descriptors a subclass defines (`DProp`): properties whose getter, setter and deleter raise.
  Scope: `_fields` and `_attributes` are tuples of `str` read from the class; an instance does not
  shadow them.
* `getattr(x, name)` looks for a data descriptor of the class, then the instance `__dict__`, then
  the class attributes, then raises `AttributeError("'<type>' object has no attribute '<name>'")`,
  as `PyObject_GenericGetAttr` does. Getters have no side effects.
* An `obj` carries what `repr(x)` and `bool(x)` give (`repr` of an `ast` node is
  `Python/Python-ast.c` `ast_repr`, not modelled here); for builtin values both are computed.
  Scope: `obj` instances have no `__eq__`, `__hash__`, `__add__`, `__len__` or `__iter__` of
  their own: they compare and hash by identity and are not iterable.
* An exception is a `TokPy.Exn` (its class's MRO by name and its message).
-/

namespace PyLean.PyGrammar.AstLib

open PyLean PyLean.Binary64 PyLean.PyGrammar.Lexer.TokPy

abbrev Ref := Nat

/-- A value of `cls._field_types`: a `list[...]` alias (its `__origin__` is `list`), the class
`expr_context` itself, or anything else. -/
inductive FType where
  | list | ctx | other
  deriving Repr, DecidableEq, Inhabited

/-- A property defined by a subclass: its getter, setter and deleter raise these. -/
structure DProp where
  get : Exn
  set : Exn
  del : Exn
  deriving Repr, DecidableEq, Inhabited

/-- A class. `mro` are the `__name__`s of `type.__mro__`. -/
structure Cls where
  name : String
  mro : List String
  fields : Option (List String)
  attributes : Option (List String)
  fieldTypes : Option (List (String × FType))
  clsAttrs : List (String × Ref)
  props : List (String × DProp)
  deriving Repr, DecidableEq, Inhabited

/-- An outcome of user code that returns a value or raises. -/
inductive Res (α : Type) where
  | ok (v : α)
  | err (e : Exn)
  deriving Repr, DecidableEq, Inhabited

def Res.toExcept {α : Type} : Res α → Except Exn α
  | .ok v => .ok v
  | .err e => .error e

/-- An object. -/
inductive Cell where
  | none
  | ellipsis
  | bool (b : Bool)
  | int (n : Int)
  | float (x : F64)
  | complex (re im : F64)
  | str (s : List Nat)
  | bytes (b : List Nat)
  | list (xs : List Ref)
  | tuple (xs : List Ref)
  | dict (kvs : List (Ref × Ref))
  | set (xs : List Ref)
  /-- An instance of class `cls` with `__dict__` `attrs` (in insertion order). -/
  | obj (cls : Nat) (attrs : List (String × Ref)) (repr : Res (List Nat)) (truth : Res Bool)
  deriving Repr, DecidableEq, Inhabited

structure Heap where
  cells : List Cell
  classes : List Cls
  deriving Repr, DecidableEq, Inhabited

/-- A model limit, never a Python outcome: the fuel ran out. -/
def fuelExn : Exn := { mro := ["<model fuel exhausted>"], msg := "" }

/-- Code points of a Lean string. -/
def cps (s : String) : List Nat := s.toList.map Char.toNat

namespace Heap

def get (h : Heap) (r : Ref) : Cell := h.cells.getD r .none
def cls (h : Heap) (c : Nat) : Cls := h.classes.getD c default
def set (h : Heap) (r : Ref) (c : Cell) : Heap := { h with cells := h.cells.set r c }
def alloc (h : Heap) (c : Cell) : Heap × Ref := ({ h with cells := h.cells ++ [c] }, h.cells.length)

/-- `type(x).__name__`. -/
def tpName (h : Heap) (r : Ref) : String :=
  match h.get r with
  | .none => "NoneType" | .ellipsis => "ellipsis" | .bool _ => "bool" | .int _ => "int"
  | .float _ => "float" | .complex _ _ => "complex" | .str _ => "str" | .bytes _ => "bytes"
  | .list _ => "list" | .tuple _ => "tuple" | .dict _ => "dict" | .set _ => "set"
  | .obj c _ _ _ => (h.cls c).name

/-- `isinstance(x, C)` for a class `C` of the `ast` module (or `AST` itself). -/
def isa (h : Heap) (r : Ref) (c : String) : Bool :=
  match h.get r with
  | .obj k _ _ _ => (h.cls k).mro.contains c
  | _ => false

/-- `isinstance(x, AST)`. -/
def isAst (h : Heap) (r : Ref) : Bool := h.isa r "AST"

/-- `isinstance(x, list)` (scope: no `list` subclasses). -/
def isList (h : Heap) (r : Ref) : Bool :=
  match h.get r with
  | .list _ => true
  | _ => false

/-- `x is None`. -/
def isNone (h : Heap) (r : Ref) : Bool := h.get r == .none

/-- `type(a) is type(b)`. -/
def sameType (h : Heap) (a b : Ref) : Bool :=
  match h.get a, h.get b with
  | .obj c _ _ _, .obj d _ _ _ => c == d
  | .none, .none | .ellipsis, .ellipsis | .bool _, .bool _ | .int _, .int _ | .float _, .float _
  | .complex _ _, .complex _ _ | .str _, .str _ | .bytes _, .bytes _ | .list _, .list _
  | .tuple _, .tuple _ | .dict _, .dict _ | .set _, .set _ => true
  | _, _ => false

end Heap

/-- `AttributeError("'<tp>' object has no attribute '<name>'")`. -/
def noAttr (tp name : String) : Exn :=
  attrErr ("'" ++ tp ++ "' object has no attribute '" ++ name ++ "'")

namespace Heap

/-- `getattr(x, name)`, `PyObject_GenericGetAttr`: data descriptor, instance `__dict__`, class. -/
def getattr (h : Heap) (r : Ref) (name : String) : Except Exn Ref :=
  match h.get r with
  | .obj c attrs _ _ =>
    match (h.cls c).props.lookup name with
    | some p => .error p.get
    | none =>
      match attrs.lookup name with
      | some v => .ok v
      | none =>
        match (h.cls c).clsAttrs.lookup name with
        | some v => .ok v
        | none => .error (noAttr (h.cls c).name name)
  | _ => .error (noAttr (h.tpName r) name)

/-- `getattr(x, name, default)`: `none` is the default, taken on any `AttributeError`. -/
def getattrD (h : Heap) (r : Ref) (name : String) : Except Exn (Option Ref) :=
  match h.getattr r name with
  | .ok v => .ok (some v)
  | .error e => if e.isa "AttributeError" then .ok none else .error e

/-- `hasattr(x, name)`: only an `AttributeError` means "no". -/
def hasattr (h : Heap) (r : Ref) (name : String) : Except Exn Bool :=
  match h.getattr r name with
  | .ok _ => .ok true
  | .error e => if e.isa "AttributeError" then .ok false else .error e

/-- `getattr(type(x), name, default)` on the class: `none` when the class has no such attribute.
A property found there is the property object, never `None`. -/
def clsAttr (h : Heap) (r : Ref) (name : String) : Option Ref :=
  match h.get r with
  | .obj c _ _ _ => (h.cls c).clsAttrs.lookup name
  | _ => none

/-- Replace or append a key, as a `dict` does: an existing key keeps its position. -/
def assocSet : List (String × Ref) → String → Ref → List (String × Ref)
  | [], k, v => [(k, v)]
  | (k', v') :: r, k, v => if k' == k then (k, v) :: r else (k', v') :: assocSet r k v

/-- `setattr(x, name, v)`, `PyObject_GenericSetAttr`. -/
def setattr (h : Heap) (r : Ref) (name : String) (v : Ref) : Except Exn Heap :=
  match h.get r with
  | .obj c attrs rp tr =>
    match (h.cls c).props.lookup name with
    | some p => .error p.set
    | none => .ok (h.set r (.obj c (assocSet attrs name v) rp tr))
  | _ => .error (attrErr ("'" ++ h.tpName r ++ "' object has no attribute '" ++ name ++
      "' and no __dict__ for setting new attributes"))

/-- `delattr(x, name)`, `PyObject_GenericSetAttr` with `NULL`. -/
def delattr (h : Heap) (r : Ref) (name : String) : Except Exn Heap :=
  match h.get r with
  | .obj c attrs rp tr =>
    match (h.cls c).props.lookup name with
    | some p => .error p.del
    | none =>
      match attrs.lookup name with
      | some _ => .ok (h.set r (.obj c (attrs.filter fun p => p.1 != name) rp tr))
      | none => .error (noAttr (h.cls c).name name)
  | _ => .error (noAttr (h.tpName r) name)

/-- `x._fields`, as a list of names. -/
def fieldsOf (h : Heap) (r : Ref) : Except Exn (List String) :=
  match h.get r with
  | .obj c _ _ _ =>
    match (h.cls c).fields with
    | some fs => .ok fs
    | none => .error (noAttr (h.cls c).name "_fields")
  | _ => .error (noAttr (h.tpName r) "_fields")

/-- `x._attributes`, as a list of names. -/
def attributesOf (h : Heap) (r : Ref) : Except Exn (List String) :=
  match h.get r with
  | .obj c _ _ _ =>
    match (h.cls c).attributes with
    | some fs => .ok fs
    | none => .error (noAttr (h.cls c).name "_attributes")
  | _ => .error (noAttr (h.tpName r) "_attributes")

end Heap

/-! ## Builtin protocols on the heap -/

/-- `bool(x)`. -/
def truth (h : Heap) (r : Ref) : Except Exn Bool :=
  match h.get r with
  | .none => .ok false
  | .ellipsis => .ok true
  | .bool b => .ok b
  | .int n => .ok (n != 0)
  | .float x => .ok (!x.isZero)
  | .complex a b => .ok (!a.isZero || !b.isZero)
  | .str s | .bytes s => .ok !s.isEmpty
  | .list xs | .tuple xs | .set xs => .ok !xs.isEmpty
  | .dict kvs => .ok !kvs.isEmpty
  | .obj _ _ _ t => t.toExcept

/-- `ValueError` of `str(i)` past 4300 digits, `Objects/longobject.c`
`long_to_decimal_string_internal`. -/
def intStrLimit : Exn :=
  excOf "ValueError" "Exceeds the limit (4300 digits) for integer string conversion; use sys.set_int_max_str_digits() to increase the limit"

/-- `repr(i)` of an `int`. -/
def intRepr (n : Int) : Except Exn (List Nat) :=
  if (toString n.natAbs).length > 4300 then .error intStrLimit else .ok (cps (toString n))

def joinSep (sep : List Nat) : List (List Nat) → List Nat
  | [] => []
  | [x] => x
  | x :: xs => x ++ sep ++ joinSep sep xs

/-- `repr(x)`. Containers recurse with fuel (scope: no `Py_ReprEnter` cycle marks). -/
def reprOf (h : Heap) : Nat → Ref → Except Exn (List Nat)
  | 0, _ => .error fuelExn
  | f + 1, r =>
    match h.get r with
    | .none => .ok (cps "None")
    | .ellipsis => .ok (cps "Ellipsis")
    | .bool b => .ok (cps (if b then "True" else "False"))
    | .int n => intRepr n
    | .float x => match float_repr x with
      | some s => .ok s
      | none => .error fuelExn
    | .complex a b => match complex_repr ⟨a, b⟩ with
      | some s => .ok s
      | none => .error fuelExn
    | .str s => .ok (UnicodeObj.unicodeRepr s)
    | .bytes s => match BytesObj.Bytes.bytesRepr s true with
      | .ok v => .ok v
      | .error _ => .error fuelExn
    | .list xs => do
      let rs ← xs.mapM (reprOf h f)
      return [91] ++ joinSep (cps ", ") rs ++ [93]
    | .tuple xs => do
      let rs ← xs.mapM (reprOf h f)
      if rs.length == 1 then return [40] ++ joinSep [] rs ++ [44, 41]
      else return [40] ++ joinSep (cps ", ") rs ++ [41]
    | .set xs => do
      if xs.isEmpty then return cps "set()"
      let rs ← xs.mapM (reprOf h f)
      return [123] ++ joinSep (cps ", ") rs ++ [125]
    | .dict kvs => do
      let rs ← kvs.mapM fun (k, v) => do
        let a ← reprOf h f k
        let b ← reprOf h f v
        return a ++ cps ": " ++ b
      return [123] ++ joinSep (cps ", ") rs ++ [125]
    | .obj _ _ rp _ => rp.toExcept

/-- `str(x)`: a `str` is itself; every other modelled type prints its `repr`. -/
def strOf' (h : Heap) (f : Nat) (r : Ref) : Except Exn (List Nat) :=
  match h.get r with
  | .str s => .ok s
  | _ => reprOf h f r

/-- A number for the numeric tower: `int` and `bool` are exact, `float` and `complex` binary64. -/
inductive Num where
  | int (n : Int)
  | float (x : F64)
  | complex (re im : F64)

def numOf : Cell → Option Num
  | .bool b => some (.int (if b then 1 else 0))
  | .int n => some (.int n)
  | .float x => some (.float x)
  | .complex a b => some (.complex a b)
  | _ => none

/-- `float == int`, exactly (`float_richcompare`): a NaN or an infinity is never an int. -/
def floatEqInt (x : F64) (n : Int) : Bool := x.isFinite && decide (x.toRat = (n : Rat))

def numEq : Num → Num → Bool
  | .int a, .int b => a == b
  | .int a, .float y => floatEqInt y a
  | .float x, .int b => floatEqInt x b
  | .float x, .float y => F64.eq x y
  | .complex a b, .complex c d => F64.eq a c && F64.eq b d
  | .complex a b, .int n | .int n, .complex a b => b.isZero && floatEqInt a n
  | .complex a b, .float y | .float y, .complex a b => b.isZero && F64.eq a y

mutual
  /-- `a == b` (`PyObject_RichCompare`, then `bool()` of the builtin result). Identity is not
  checked at the top: a NaN is not equal to itself. -/
  def pyEq (h : Heap) : Nat → Ref → Ref → Except Exn Bool
    | 0, _, _ => .error fuelExn
    | f + 1, a, b =>
      match numOf (h.get a), numOf (h.get b) with
      | some x, some y => .ok (numEq x y)
      | _, _ =>
        match h.get a, h.get b with
        | .none, .none | .ellipsis, .ellipsis => .ok true
        | .str x, .str y => .ok (x == y)
        | .bytes x, .bytes y => .ok (x == y)
        | .list xs, .list ys | .tuple xs, .tuple ys =>
          if xs.length != ys.length then .ok false else eqItems h f xs ys
        | .dict xs, .dict ys =>
          if xs.length != ys.length then .ok false else dictSub h f xs ys
        | .set xs, .set ys =>
          if xs.length != ys.length then .ok false else setSub h f xs ys
        | .obj _ _ _ _, _ | _, .obj _ _ _ _ => .ok (a == b)
        | _, _ => .ok false

  /-- `PyObject_RichCompareBool` item by item: identity first. -/
  def eqItems (h : Heap) : Nat → List Ref → List Ref → Except Exn Bool
    | 0, _, _ => .error fuelExn
    | _ + 1, [], [] => .ok true
    | f + 1, x :: xs, y :: ys => do
      let e ← if x == y then pure true else pyEq h f x y
      if e then eqItems h f xs ys else pure false
    | _ + 1, _, _ => .ok false

  /-- The same key under `dict` rules: identity, else `==`. -/
  def findKey (h : Heap) : Nat → Ref → List (Ref × Ref) → Except Exn (Option Ref)
    | 0, _, _ => .error fuelExn
    | _ + 1, _, [] => .ok none
    | f + 1, k, (k', v) :: r => do
      let e ← if k == k' then pure true else pyEq h f k k'
      if e then pure (some v) else findKey h f k r

  /-- Every key of `xs` is in `ys` with an equal value. -/
  def dictSub (h : Heap) : Nat → List (Ref × Ref) → List (Ref × Ref) → Except Exn Bool
    | 0, _, _ => .error fuelExn
    | _ + 1, [], _ => .ok true
    | f + 1, (k, v) :: r, ys => do
      match ← findKey h f k ys with
      | none => pure false
      | some w =>
        let e ← if v == w then pure true else pyEq h f v w
        if e then dictSub h f r ys else pure false

  /-- Every item of `xs` is in `ys`. -/
  def setSub (h : Heap) : Nat → List Ref → List Ref → Except Exn Bool
    | 0, _, _ => .error fuelExn
    | _ + 1, [], _ => .ok true
    | f + 1, x :: r, ys => do
      match ← findKey h f x (ys.map fun y => (y, y)) with
      | none => pure false
      | some _ => setSub h f r ys
end

/-- `TypeError` for an unhashable object: the name of the first unhashable type found. -/
def unhashable (h : Heap) : Nat → Ref → Option String
  | 0, _ => none
  | f + 1, r =>
    match h.get r with
    | .list _ => some "list"
    | .dict _ => some "dict"
    | .set _ => some "set"
    | .tuple xs => xs.findSome? (unhashable h f)
    | _ => none

end PyLean.PyGrammar.AstLib
