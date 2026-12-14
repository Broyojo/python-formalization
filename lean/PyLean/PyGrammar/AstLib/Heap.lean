import PyLean.PyGrammar.Lexer.TokPy
import PyLean.Binary64.Complex
import PyLean.Binary64.Float
import PyLean.UnicodeObj.Repr
import PyLean.BytesObj.Bytes.Obj
import PyLean.PyGrammar.AstLib.HashTab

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
* `==` and `!=` with an `obj` operand run the rich-comparison protocol (`do_richcompare`): the
  class's user-defined `__eq__`/`__ne__` (`Cls.eq`, `Cls.ne`) return any object, `NotImplemented`,
  or raise, and `bool()` of the result is taken (and can raise) where the source takes it.
  Scope: `obj` instances have no `__add__` or `__len__` of their own, are iterable only through
  their class's `iter` table (`Cls.iter`); a hashable one hashes without raising, and user classes do not subclass builtin types.
* `==` on two `dict`s or two `set`s looks keys up in the other's hash table (`HashTab.lean`) with
  the hashes the heap records (`Heap.hashes`), so an entry is compared only on an equal stored hash,
  the stored key on the left.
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

/-- What a call `m(self, other)` of a user-defined `__eq__` or `__ne__` does: return the object at
`r`, return `NotImplemented`, or raise. -/
inductive CmpOut where
  | ret (r : Ref)
  | notImpl
  | raise (e : Exn)
  deriving Repr, DecidableEq, Inhabited

/-- A user-defined `__eq__` or `__ne__` (the one `type(self).__mro__` resolves to): its outcome
for each `(self, other)` pair listed, `dflt` for every other pair, so any function of the two
operands' identities. Scope: it has no heap effect (it reads nothing it is not given and changes
nothing). -/
structure CmpDef where
  cases : List ((Ref × Ref) × CmpOut)
  dflt : CmpOut
  deriving Repr, DecidableEq, Inhabited

/-- `type(s).__eq__(s, o)` (or `__ne__`) for the method `d`. -/
def CmpDef.call (d : CmpDef) (s o : Ref) : CmpOut := (d.cases.lookup (s, o)).getD d.dflt

/-- What iterating an object yields: these items, then `StopIteration` (`err = none`) or the
exception `err`. -/
structure IterOut where
  items : List Ref
  err : Option Exn
  deriving Repr, DecidableEq, Inhabited

/-- The iteration of the instances of a user iterable class (`__iter__` and the iterator's
`__next__`): the outcome for each instance listed, `dflt` for the others. Scope: an instance is
iterated once in a call, with no heap effect. -/
structure IterDef where
  cases : List (Ref × IterOut)
  dflt : IterOut
  deriving Repr, DecidableEq, Inhabited

def IterDef.call (d : IterDef) (s : Ref) : IterOut := (d.cases.lookup s).getD d.dflt

/-- What a call `type(x).__index__(x)` does: return the object at `r`, or raise. -/
inductive IdxOut where
  | ret (r : Ref)
  | raise (e : Exn)
  deriving Repr, DecidableEq, Inhabited

/-- A user-defined `__index__`: its outcome for each instance listed, `dflt` for the others.
Scope: it has no heap effect. -/
structure IdxDef where
  cases : List (Ref × IdxOut)
  dflt : IdxOut
  deriving Repr, DecidableEq, Inhabited

def IdxDef.call (d : IdxDef) (s : Ref) : IdxOut := (d.cases.lookup s).getD d.dflt

/-- What a call `type(x).__rmul__(x, other)` does when `other` is a `str`: return a `str` (an exact
one), return `NotImplemented`, or raise. Scope: an `__rmul__` that returns any other object (which
`dump` would then go on to multiply and concatenate) is not modelled. -/
inductive RMulOut where
  | str (s : List Nat)
  | notImpl
  | raise (e : Exn)
  deriving Repr, DecidableEq, Inhabited

/-- The `nb_multiply` slot of a user class (`slot_nb_multiply`, present when the class defines
`__mul__` or `__rmul__`) called with the class's instance on the right of a `str`: the outcome of
`__rmul__` for each instance listed, `dflt` for the others (`notImpl` for a class with `__mul__` and
no `__rmul__`: `vectorcall_maybe` finds no `__rmul__`). Scope: it has no heap effect. -/
structure RMulDef where
  cases : List (Ref × RMulOut)
  dflt : RMulOut
  deriving Repr, DecidableEq, Inhabited

def RMulDef.call (d : RMulDef) (s : Ref) : RMulOut := (d.cases.lookup s).getD d.dflt

/-- A class. `mro` are the `__name__`s of `type.__mro__`. `eq` and `ne` are the user-defined
`__eq__` and `__ne__` the MRO resolves to, `none` when they are `object`'s (an `ast` class defines
neither); `unhash` is `__hash__ is None` (a class that defines `__eq__` and not `__hash__`); `iter`
is how its instances iterate, `none` when they are not iterable; `index` is its `__index__`
(`nb_index`), `rmul` its `nb_multiply` slot as the right operand of a `str`, `none` when it defines
neither `__mul__` nor `__rmul__`; `fq` is what `%T` prints for it (its module and qualified name,
the module left out for `builtins` and `__main__`), `none` for its `name`. -/
structure Cls where
  name : String
  mro : List String
  fields : Option (List String)
  attributes : Option (List String)
  fieldTypes : Option (List (String × FType))
  clsAttrs : List (String × Ref)
  props : List (String × DProp)
  eq : Option CmpDef := none
  ne : Option CmpDef := none
  unhash : Bool := false
  iter : Option IterDef := none
  index : Option IdxDef := none
  rmul : Option RMulDef := none
  fq : Option String := none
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

/-- The objects, the classes, and two records the hash tables need: `hashes`, what `hash(x)` gives
for an object (a function of the object, a stated scope; `0` when unlisted), which is the hash
stored with it in a dict or a set; and `setIns`, for a set, the order its elements were added to it
(when unlisted, its iteration order). -/
structure Heap where
  cells : List Cell
  classes : List Cls
  hashes : List (Ref × Int) := []
  setIns : List (Ref × List Ref) := []
  deriving Repr, DecidableEq, Inhabited

/-- Equality of outcomes, for the `decide` witnesses (a local instance where used). -/
def exceptDecEq {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α)
  | .ok a, .ok b => if h : a = b then .isTrue (h ▸ rfl) else .isFalse (fun e => h (Except.ok.inj e))
  | .error a, .error b =>
    if h : a = b then .isTrue (h ▸ rfl) else .isFalse (fun e => h (Except.error.inj e))
  | .ok _, .error _ => .isFalse (fun e => nomatch e)
  | .error _, .ok _ => .isFalse (fun e => nomatch e)

/-- Code points of a Lean string. -/
def cps (s : String) : List Nat := s.toList.map Char.toNat

namespace Heap

def get (h : Heap) (r : Ref) : Cell := h.cells.getD r .none
/-- `hash(x)`, the hash a dict or a set stores with `x`. -/
def hashOf (h : Heap) (r : Ref) : Int := (h.hashes.lookup r).getD 0
/-- The order the elements `xs` of the set `r` were added in. -/
def setOrder (h : Heap) (r : Ref) (xs : List Ref) : List Ref := (h.setIns.lookup r).getD xs
/-- The text of an exact `str` (`PyUnicode_CheckExact`). -/
def strText (h : Heap) (r : Ref) : Option (List Nat) :=
  match h.get r with
  | .str s => some s
  | _ => none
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

/-! ## Rich comparison (`==`, `!=`) -/

/-- The comparison operators the helpers use. Each is its own swapped operator. -/
inductive CmpOp where
  | eq
  | ne
  deriving Repr, DecidableEq

/-- What a rich comparison returns: an object of the heap (what a user method returned) or the
`True`/`False` singleton. -/
inductive CmpRes where
  | obj (r : Ref)
  | lit (b : Bool)
  deriving Repr, DecidableEq

/-- `bool()` of a comparison result (`PyObject_IsTrue`): fallible for a user object. -/
def cmpTruth (h : Heap) : CmpRes → Except Exn Bool
  | .obj r => truth h r
  | .lit b => .ok b

/-- The outcome of a user method call, `none` for `NotImplemented`. -/
def CmpOut.run : CmpOut → Except Exn (Option CmpRes)
  | .ret r => .ok (some (.obj r))
  | .notImpl => .ok none
  | .raise e => .error e

/-- `PyType_IsSubtype(type(w), type(v))` for two instances (scope: a user class never subclasses
a builtin type, and a builtin type never subclasses a user class). -/
def Heap.subtype (h : Heap) (w v : Ref) : Bool :=
  match h.get w, h.get v with
  | .obj cw _ _ _, .obj cv _ _ _ => (h.cls cw).mro.contains (h.cls cv).name
  | _, _ => false

/-- `type(s)->tp_richcompare(s, o, op)`, `none` for `NotImplemented`, where `s` or `o` is an `obj`
(the only way `richObj` calls it).
* A builtin `s`: its `tp_richcompare` (`long_richcompare`, `float_richcompare`,
  `complex_richcompare`, `unicode_richcompare`, `bytes_richcompare`, `list_richcompare`,
  `tuple_richcompare`, `dict_richcompare`, `set_richcompare`, and `object_richcompare` for `None`
  and `...`) returns `NotImplemented` for an instance of a user class.
* An `obj` `s`: `slot_tp_richcompare` (`Objects/typeobject.c:11172-11182`) calls
  `type(s).__eq__`/`__ne__`: the user's, else `object_richcompare` (`:7577-7614`), where `==` is
  `True` for the same object and `NotImplemented` otherwise, and `!=` calls
  `type(s)->tp_richcompare(s, o, Py_EQ)` (so the `__eq__` in force) and, unless that is
  `NotImplemented`, returns the negation of `PyObject_IsTrue` of its result, which can raise. -/
def slotCmp (h : Heap) (op : CmpOp) (s o : Ref) : Except Exn (Option CmpRes) :=
  match h.get s with
  | .obj c _ _ _ =>
    let eqSlot : Except Exn (Option CmpRes) :=
      match (h.cls c).eq with
      | some d => (d.call s o).run
      | none => .ok (if s == o then some (.lit true) else none)
    match op with
    | .eq => eqSlot
    | .ne =>
      match (h.cls c).ne with
      | some d => (d.call s o).run
      | none =>
        match eqSlot with
        | .error e => .error e
        | .ok none => .ok none
        | .ok (some r) =>
          match cmpTruth h r with
          | .error e => .error e
          | .ok t => .ok (some (.lit !t))
  | _ => .ok none

/-- `v op w` (`PyObject_RichCompare`) where `v` or `w` is an `obj`: `do_richcompare`,
`Objects/object.c:1049-1094`. When `type(w)` is a proper subtype of `type(v)` the reflected
`w op v` is tried first; then `v op w`; then (unless already tried) `w op v`; a `NotImplemented`
moves on, an exception propagates, and when all decline `==` is identity and `!=` its negation. -/
def richObj (h : Heap) (op : CmpOp) (v w : Ref) : Except Exn CmpRes :=
  let rev := !h.sameType v w && h.subtype w v
  let dflt : CmpRes := .lit (match op with | .eq => v == w | .ne => v != w)
  let fwd : Except Exn CmpRes :=
    match slotCmp h op v w with
    | .error e => .error e
    | .ok (some r) => .ok r
    | .ok none =>
      if rev then .ok dflt
      else match slotCmp h op w v with
        | .error e => .error e
        | .ok (some r) => .ok r
        | .ok none => .ok dflt
  if rev then
    match slotCmp h op w v with
    | .error e => .error e
    | .ok (some r) => .ok r
    | .ok none => fwd
  else fwd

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

/-- A dict's keys object, as `dictTable` builds it. -/
abbrev HDict' := CoreLibs.EnumDC.HDict Ref

mutual
  /-- `bool(a == b)`: `PyObject_RichCompare`, then `PyObject_IsTrue` of the result. Identity is
  not checked at the top: a NaN is not equal to itself. With an `obj` operand it is the protocol
  (`richObj`). `list_richcompare` (`Objects/listobject.c:3459-3519`) checks the lengths first, then
  the items; `tuple_richcompare` (`Objects/tupleobject.c:738-788`) the common prefix item by item,
  then the lengths. `dict_richcompare` (`Objects/dictobject.c:4695-4712`) is `dict_equal`
  (`:4622-4681`): the lengths, then each entry of `a` in order looked up in `b`'s table with its
  stored hash (`_Py_dict_lookup`, `dictLookupE`); not found is `False`, else the values compared.
  `set_richcompare` (`Objects/setobject.c:2480-2521`, `Py_EQ`): the sizes (the hash shortcut is for
  two frozensets only), then `set_issubset(a, b)` (`:2404-2436`): each element of `a` in iteration
  order looked up in `b`'s table with its stored hash (`set_contains_entry`, `setContainsE`). -/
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
        | .list xs, .list ys =>
          if xs.length != ys.length then .ok false else eqItems h f xs ys
        | .tuple xs, .tuple ys => eqItems h f xs ys
        | .dict xs, .dict ys =>
          if xs.length != ys.length then .ok false
          else
            match dictTable (h.strText) (h.hashOf) ys with
            | none => .error fuelExn
            | some d => dictEqE h f d xs
        | .set xs, .set ys =>
          if xs.length != ys.length then .ok false
          else
            match setTable (h.hashOf) (h.setOrder b ys) with
            | none => .error fuelExn
            | some t => setSubE h f t xs
        | .obj _ _ _ _, _ | _, .obj _ _ _ _ =>
          match richObj h .eq a b with
          | .error e => .error e
          | .ok r => cmpTruth h r
        | _, _ => .ok false

  /-- `PyObject_RichCompareBool(x, y, Py_EQ)` item by item (`Objects/object.c:1122-1148`: the
  same object is equal, else `bool(x == y)`), stopping at the first unequal pair; `True` when both
  lists end together. -/
  def eqItems (h : Heap) : Nat → List Ref → List Ref → Except Exn Bool
    | 0, _, _ => .error fuelExn
    | _ + 1, [], [] => .ok true
    | f + 1, x :: xs, y :: ys => do
      let e ← if x == y then pure true else pyEq h f x y
      if e then eqItems h f xs ys else pure false
    | _ + 1, _, _ => .ok false

  /-- The loop of `dict_equal_lock_held` (`Objects/dictobject.c:4634-4678`) over the entries of
  `a`: `_Py_dict_lookup(b, key, hash)` with the entry's stored hash, the stored key of `b` the left
  operand of `==` (an exception goes out: `bval == NULL && PyErr_Occurred()`); not found is
  `False`; else `PyObject_RichCompareBool(aval, bval, Py_EQ)`, `False` or an exception ending the
  loop. -/
  def dictEqE (h : Heap) : Nat → HDict' → List (Ref × Ref) → Except Exn Bool
    | 0, _, _ => .error fuelExn
    | _ + 1, _, [] => .ok true
    | f + 1, d, (k, v) :: r =>
      match dictLookupE (h.strText) (fun s k => pyEq h f s k) d k (h.hashOf k) with
      | .error e => .error e
      | .ok none => .ok false
      | .ok (some bv) =>
        match (if v == bv then .ok true else pyEq h f v bv) with
        | .error e => .error e
        | .ok false => .ok false
        | .ok true => dictEqE h f d r

  /-- The loop of `set_issubset_impl` (`Objects/setobject.c:2423-2435`) over the elements of `a`:
  `set_contains_entry(b, key, entry->hash)` with the element's stored hash; an exception goes out,
  not found is `False`. -/
  def setSubE (h : Heap) : Nat → CoreLibs.EnumDC.STab Ref → List Ref → Except Exn Bool
    | 0, _, _ => .error fuelExn
    | _ + 1, _, [] => .ok true
    | f + 1, t, x :: r =>
      match setContainsE (h.strText) (fun s k => pyEq h f s k) t x (h.hashOf x) with
      | .error e => .error e
      | .ok false => .ok false
      | .ok true => setSubE h f t r
end

/-- `bool(a != b)`: with an `obj` operand the protocol (`richObj`); for builtin operands `!=` is
the negation of `==` (`list_richcompare`, `tuple_richcompare` and `dict_richcompare` return the
`Py_NE` answer from the same search, `set_richcompare` negates its `Py_EQ` answer, and the numeric,
`str` and `bytes` comparisons are exact). -/
def pyNe (h : Heap) (f : Nat) (a b : Ref) : Except Exn Bool :=
  match h.get a, h.get b with
  | .obj _ _ _ _, _ | _, .obj _ _ _ _ =>
    match richObj h .ne a b with
    | .error e => .error e
    | .ok r => cmpTruth h r
  | _, _ =>
    match pyEq h f a b with
    | .error e => .error e
    | .ok t => .ok !t

/-- `bool(a == c)` where `c` is a new object (a literal such as `[]` or `'set'` in the source):
compared at the next free cell. -/
def eqFresh (h : Heap) (f : Nat) (a : Ref) (c : Cell) : Except Exn Bool :=
  let (h', r) := h.alloc c
  pyEq h' f a r

/-- `TypeError` for an unhashable object: the name of the first unhashable type found. -/
def unhashable (h : Heap) : Nat → Ref → Option String
  | 0, _ => none
  | f + 1, r =>
    match h.get r with
    | .list _ => some "list"
    | .dict _ => some "dict"
    | .set _ => some "set"
    | .tuple xs => xs.findSome? (unhashable h f)
    | .obj c _ _ _ => if (h.cls c).unhash then some (h.cls c).name else none
    | _ => none

end PyLean.PyGrammar.AstLib
