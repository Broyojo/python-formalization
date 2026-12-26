import PyLean.Fractions.Model
import PyLean.Binary64.Float
import PyLean.Binary64.Dtoa
import PyLean.Decimal.Arith

/-!
# `Fraction` as Python objects (CPython 3.15.2, `Lib/fractions.py`)

`Model.lean` treats a Fraction as the pair of its attributes. The functions here are about
what that pair cannot say: which object comes back (a fresh one, or `self`), of which class,
what the other operand is asked and in which order, and what happens when it answers with an
exception or with something that is not an int. They are `from_number`, `from_float`,
`from_decimal`, `_from_coprime_ints`, `__repr__`, `__rpow__`, `__pos__`, `__neg__`,
`__abs__`, `_richcmp` with `__lt__`, `__gt__`, `__le__`, `__ge__`, `__bool__`, `__reduce__`,
`__copy__` and `__deepcopy__`.

## Values and the heap

`Val` is a Python reference. Exact `int`, `bool`, `float`, `decimal.Decimal`, `str` and
2-tuples are immediate. A Fraction instance (of `Fraction` or a subclass) is `.frac i`, the
`i`-th object of the heap `W.fracs`; its identity is `i`, and `_from_coprime_ints` appends a
new one. A class is `.cls c`; `c = 0` is `Fraction`. Everything else, including instances of
subclasses of `int`, `float` and `Decimal`, is `.obj o`, and what it answers comes from the
runtime `Rt`.

A Fraction object stores whatever `_from_coprime_ints` was given (`FObj.num`, `FObj.den`):
exact ints for every object `__new__` builds, but `from_number` stores what a Rational's
`numerator` and `denominator` return, so the fields are `Val`s.

## Effects

Functions run in `M = EStateM PyExc W`: an exception keeps the state reached before it, as in
Python. Every callback into user code (an attribute lookup, `as_integer_ratio()`, an operator
on an object the model does not compute, `str()`, `bool()`, a class call) is an `M` action
supplied by `Rt`, so it may raise, allocate, or rewrite any Fraction's slots, and a theorem
quantified over `rt : Rt` holds for every such behaviour. The source re-reads `self`'s slots
after each such call, and so does the model.

## Scope

* Classes by identity (AGENTS.md): `type(self) == Fraction` is `cls = 0`, and a metaclass
  that overrides `__eq__` is out of scope.
* Subclasses of `Fraction` do not override `_numerator`/`_denominator`, `numerator`/
  `denominator`, `__class__`, `__new__` in a base after `Fraction` in the MRO,
  `_from_coprime_ints`, `from_float`, `as_integer_ratio`, `__pow__`/`__rpow__` or the
  comparison methods. `_richcmp` may be overridden, in the class or the instance dict
  (`Rt.richcmpOf`), since `__lt__` and its siblings reach it by attribute lookup.
* `from decimal import Decimal` succeeds; `.dec` values are instances of the loaded
  `decimal.Decimal`, whose `Decimal(int)` and `as_integer_ratio` are those of the C
  `_decimal` or of `_pydecimal` (`DecTwin`).
* Allocation does not fail (no `MemoryError`).
-/

namespace PyLean.Fractions.Obj

open PyLean PyLean.Binary64

/-- A Python reference. -/
inductive Val where
  | none
  | notImpl
  | bool (b : Bool)
  | int (n : Int)
  | float (x : F64)
  /-- An exact `complex`. -/
  | complex (re im : F64)
  | dec (d : PyLean.Decimal.Dec)
  | str (s : List Char)
  /-- A 2-tuple (the only tuples the functions here build). -/
  | pair (a b : Val)
  /-- A class object: `0` is `Fraction`. -/
  | cls (c : Nat)
  /-- The Fraction instance at this heap index. -/
  | frac (i : Nat)
  /-- Any other object. -/
  | obj (o : Nat)
  deriving DecidableEq, Inhabited

/-- A Fraction instance: its class and its two slots. -/
structure FObj where
  cls : Nat
  num : Val
  den : Val
  deriving DecidableEq, Inhabited

/-- The interpreter state: the Fraction instances by identity, and an opaque component for
the state of every other object. -/
structure W where
  fracs : List FObj
  ext : Nat
  deriving DecidableEq, Inhabited

abbrev M := EStateM PyExc W

/-- A branch the model leaves out; never a Python outcome. -/
def gapExc : PyExc := .named "ModelGap" ""

def liftPy {α : Type} (r : Py α) : M α :=
  match r with
  | .ok a => pure a
  | .error e => throw e

/-- The four ordering operators passed to `_richcmp` (`operator.lt`, ...). -/
inductive Op where
  | lt | gt | le | ge
  deriving DecidableEq, Repr, Inhabited

/-- `_Py_SwappedOp`, Objects/object.c:1042. -/
def Op.swap : Op → Op
  | .lt => .gt | .gt => .lt | .le => .ge | .ge => .le

/-- `opstrings`, Objects/object.c:1044. -/
def Op.str : Op → String
  | .lt => "<" | .gt => ">" | .le => "<=" | .ge => ">="

/-- The operator on two exact ints. -/
def Op.int : Op → Int → Int → Bool
  | .lt, a, b => decide (a < b) | .gt, a, b => decide (a > b)
  | .le, a, b => decide (a ≤ b) | .ge, a, b => decide (a ≥ b)

/-- The operator on two exact floats (`float_richcompare`). -/
def Op.float : Op → F64 → F64 → Bool
  | .lt => F64.lt | .gt => F64.gt | .le => F64.le | .ge => F64.ge

/-- The operator on an exact int and an exact float (`float_richcompare`,
Objects/floatobject.c:371-532): a NaN answers `False`, an infinity is beyond every int, and a
finite float is compared by its exact value. -/
def Op.intFloat (op : Op) (n : Int) (x : F64) : Bool :=
  if x.isNaN then false
  else if x.isInf then op.int 0 (if x.sign then -1 else 1)
  else op.int (n * x.toRat.den) x.toRat.num

/-- Binary operators the source applies to values it does not control. -/
inductive BOp where
  | add | sub | mul | floordiv | pow | eq | ge
  /-- `x //= y`: the type's `__ifloordiv__` if it has one, else `x // y`
  (`PyNumber_InPlaceFloorDivide`, Objects/abstract.c:1302). -/
  | ifloordiv
  | cmp (op : Op)
  deriving DecidableEq, Repr

inductive UOp where
  | neg | abs
  /-- `operator.index(v)`. -/
  | index
  deriving DecidableEq, Repr

/-- What `as_integer_ratio()` returned, as `a, b = r` sees it (`_PyEval_UnpackIterableStackRef`,
Python/ceval.c:2357-2428). -/
inductive Seq where
  /-- Not iterable: the type name. -/
  | nonIter (tn : List Char)
  /-- The items asked for: all of them for an exact `tuple`, `list` or `dict` (`sized`), at most
  three from any other iterable. -/
  | items (l : List Val) (sized : Bool)
  deriving Inhabited

/-- What a class answers. -/
structure ClsInfo where
  /-- `__name__`, which is also `tp_name` for a class statement. -/
  name : List Char
  /-- `type(cls).__name__`. -/
  metaName : List Char
  /-- `sorted(cls.__abstractmethods__)`; `Py_TPFLAGS_IS_ABSTRACT` is set exactly when it is
  non-empty (`type_set_abstractmethods`, Objects/typeobject.c). -/
  abstract : List (List Char)
  /-- `cls(*args)`. -/
  call : List Val → M Val

/-- The runtime: classes, and every answer of an object the model does not compute. -/
structure Rt where
  cls : Nat → ClsInfo
  /-- `self._richcmp` when the class or the instance dict defines its own. -/
  richcmpOf : W → Nat → Option (Val → Op → M Val)
  isRational : Nat → M Bool
  isIntegral : Nat → M Bool
  /-- `isinstance(o, float)`, with the double a float subclass instance holds. -/
  floatOf : Nat → M (Option F64)
  isDecimal : Nat → M Bool
  isType : Nat → M Bool
  /-- `hasattr(o, 'as_integer_ratio')` (an `AttributeError` is `false`, others propagate). -/
  hasRatio : Nat → M Bool
  /-- `o.as_integer_ratio()` iterated for `*` unpacking: the items, or the result's type
  name when it is not iterable. -/
  ratio : Nat → M (Except (List Char) (List Val))
  numerator : Nat → M Val
  denominator : Nat → M Val
  typeName : Nat → List Char
  /-- `repr(v)`, `str(v)`, `bool(v)`, `int(v)` for values the model does not compute. -/
  repr : Val → M (List Char)
  str : Val → M (List Char)
  truth : Val → M Bool
  toInt : Val → M Int
  unary : UOp → Val → M Val
  binary : BOp → Val → Val → M Val
  /-- `isinstance(o, Fraction)`, `isinstance(o, int)`, `isinstance(o, complex)` (the type). -/
  isFraction : Nat → M Bool
  isIntTy : Nat → M Bool
  isComplexTy : Nat → M Bool
  /-- `isinstance(o, numbers.Real)`, `isinstance(o, numbers.Complex)`. -/
  isReal : Nat → M Bool
  isComplexABC : Nat → M Bool
  /-- `isinstance(o, str)`, with the text of a str subclass instance. -/
  strOf : Nat → M (Option (List Char))
  imag : Nat → M Val
  real : Nat → M Val
  /-- `float(v)` and `complex(v)` for values the model does not compute. -/
  toFloat : Val → M F64
  toComplex : Val → M Val
  /-- `o.as_integer_ratio()` as the right-hand side of `a, b = ...`. -/
  ratioSeq : Nat → M Seq
  /-- `math.gcd(x, y)` when `x` and `y` are not both exact ints. -/
  gcd : Val → Val → M Val
  /-- `Fraction(x, y)` when `x` and `y` are not both exact ints, fractions.py:292-300. -/
  ctor2 : Val → Val → M Val

/-- `Decimal(int)` and `Decimal.as_integer_ratio` of the loaded `decimal` module. -/
structure DecTwin where
  fromInt : Int → Py PyLean.Decimal.Dec
  ratio : PyLean.Decimal.Dec → Py (Int × Int)

def DecTwin.py : DecTwin := ⟨PyLean.Decimal.pyFromInt, PyLean.Decimal.pyRatio⟩
def DecTwin.c : DecTwin := ⟨PyLean.Decimal.cFromInt, PyLean.Decimal.cRatio⟩

/-! ## Reading the heap -/

/-- The Fraction at `i`. A live reference always finds its object; the `none` case is not a
Python state. -/
def getF (i : Nat) : M FObj := fun w =>
  match w.fracs[i]? with
  | some o => .ok o w
  | none => .error gapExc w

/-! ## Builtin answers (exact values), else the runtime -/

/-- `isinstance(x, numbers.Rational)`: `int`, `bool` and Fractions are registered. -/
def isRational (rt : Rt) : Val → M Bool
  | .int _ | .bool _ | .frac _ => pure true
  | .obj o => rt.isRational o
  | _ => pure false

/-- `isinstance(x, numbers.Integral)`. -/
def isIntegral (rt : Rt) : Val → M Bool
  | .int _ | .bool _ => pure true
  | .obj o => rt.isIntegral o
  | _ => pure false

/-- `isinstance(x, float)`, with the value. -/
def floatOf (rt : Rt) : Val → M (Option F64)
  | .float x => pure (some x)
  | .obj o => rt.floatOf o
  | _ => pure none

/-- `isinstance(x, Decimal)`. -/
def isDecimal (rt : Rt) : Val → M Bool
  | .dec _ => pure true
  | .obj o => rt.isDecimal o
  | _ => pure false

/-- `isinstance(x, type)`. -/
def isType (rt : Rt) : Val → M Bool
  | .cls _ => pure true
  | .obj o => rt.isType o
  | _ => pure false

/-- `hasattr(x, 'as_integer_ratio')`. Never asked of a class (`isinstance(x, type)` comes
first). -/
def hasRatio (rt : Rt) : Val → M Bool
  | .int _ | .bool _ | .float _ | .dec _ | .frac _ => pure true
  | .obj o => rt.hasRatio o
  | _ => pure false

def pairOf (r : Py (Int × Int)) : M (Except (List Char) (List Val)) :=
  match r with
  | .ok (n, d) => pure (.ok [.int n, .int d])
  | .error e => throw e

/-- `x.as_integer_ratio()` iterated: `int.as_integer_ratio` is `(x, 1)`
(Objects/longobject.c `int_as_integer_ratio_impl`), `float` is `float_as_integer_ratio`,
`Decimal` is the twin's, and `Fraction.as_integer_ratio` is `(self._numerator,
self._denominator)` (fractions.py:377-382). -/
def ratioOf (rt : Rt) (D : DecTwin) : Val → M (Except (List Char) (List Val))
  | .int n => pure (.ok [.int n, .int 1])
  | .bool b => pure (.ok [.int (if b then 1 else 0), .int 1])
  | .float x => pairOf (float_as_integer_ratio x)
  | .dec d => pairOf (D.ratio d)
  | .frac i => do let s ← getF i; pure (.ok [s.num, s.den])
  | .obj o => rt.ratio o
  | _ => pure (.ok [])

/-- `x.numerator`: an int's is itself (a `bool`'s is the int), a Fraction's is
`_numerator` (fractions.py:441-443). -/
def numeratorOf (rt : Rt) : Val → M Val
  | .int n => pure (.int n)
  | .bool b => pure (.int (if b then 1 else 0))
  | .frac i => do pure (← getF i).num
  | .obj o => rt.numerator o
  | _ => throw gapExc

/-- `x.denominator`: `1` for an int, `_denominator` for a Fraction (fractions.py:445-447). -/
def denominatorOf (rt : Rt) : Val → M Val
  | .int _ | .bool _ => pure (.int 1)
  | .frac i => do pure (← getF i).den
  | .obj o => rt.denominator o
  | _ => throw gapExc

/-- `type(x).__name__`. -/
def typeName (rt : Rt) (w : W) : Val → List Char
  | .none => "NoneType".toList
  | .notImpl => "NotImplementedType".toList
  | .bool _ => "bool".toList
  | .int _ => "int".toList
  | .float _ => "float".toList
  | .complex _ _ => "complex".toList
  | .dec _ => "Decimal".toList
  | .str _ => "str".toList
  | .pair _ _ => "tuple".toList
  | .cls c => (rt.cls c).metaName
  | .frac i => match w.fracs[i]? with
    | some o => (rt.cls o.cls).name
    | none => []
  | .obj o => rt.typeName o

/-- `str(i)` for an exact int, with the 4300-digit limit (`strInt`, Model.lean). -/
def strV (rt : Rt) : Val → M (List Char)
  | .int n => liftPy (strInt n)
  | .str s => pure s
  | .bool b => pure (if b then "True".toList else "False".toList)
  | v => rt.str v

/-- `repr(x)`: an int's is its `str` (same limit), a float's is `float_repr`. -/
def reprV (rt : Rt) : Val → M (List Char)
  | .int n => liftPy (strInt n)
  | .float x => match float_repr x with
    | some cs => pure (cs.map Char.ofNat)
    | none => throw gapExc
  | v => rt.repr v

/-- `bool(v)`: an int is true when non-zero. -/
def truthV (rt : Rt) : Val → M Bool
  | .int n => pure (n != 0)
  | .bool b => pure b
  | v => rt.truth v

/-- `int(v)`. -/
def toIntV (rt : Rt) : Val → M Int
  | .int n => pure n
  | .bool b => pure (if b then 1 else 0)
  | v => rt.toInt v

def negV (rt : Rt) : Val → M Val
  | .int n => pure (.int (-n))
  | v => rt.unary .neg v

def absV (rt : Rt) : Val → M Val
  | .int n => pure (.int n.natAbs)
  | v => rt.unary .abs v

def mulV (rt : Rt) : Val → Val → M Val
  | .int a, .int b => pure (.int (a * b))
  | x, y => rt.binary .mul x y

def eqV (rt : Rt) : Val → Val → M Val
  | .int a, .int b => pure (.bool (a == b))
  | .float a, .float b => pure (.bool (F64.eq a b))
  | .float a, .int 0 => pure (.bool (F64.eq a (F64.zero false)))
  | x, y => rt.binary .eq x y

def addV (rt : Rt) : Val → Val → M Val
  | .int a, .int b => pure (.int (a + b))
  | x, y => rt.binary .add x y

def subV (rt : Rt) : Val → Val → M Val
  | .int a, .int b => pure (.int (a - b))
  | x, y => rt.binary .sub x y

/-- `x // y`; two exact ints are computed. -/
def floordivV (rt : Rt) : Val → Val → M Val
  | .int a, .int b =>
    if b = 0 then throw (.zeroDivisionError intDivZeroMsg) else pure (.int (pyDiv a b))
  | x, y => rt.binary .floordiv x y

/-- The object that `x //= y` binds to `x`. `int` has no `__ifloordiv__`, so two exact ints are
computed as `//`; anything else is the operand's own in-place operator. -/
def ifloordivV (rt : Rt) : Val → Val → M Val
  | .int a, .int b => floordivV rt (.int a) (.int b)
  | x, y => rt.binary .ifloordiv x y

def geV (rt : Rt) : Val → Val → M Val
  | .int a, .int b => pure (.bool (decide (a ≥ b)))
  | x, y => rt.binary .ge x y

/-- `x ** e`: an exact int (or bool) to a non-negative int power is computed; anything else is
the operand's own `**`. -/
def powV (rt : Rt) : Val → Val → M Val
  | .int a, .int n => if 0 ≤ n then pure (.int (a ^ n.toNat)) else rt.binary .pow (.int a) (.int n)
  | .bool b, .int n =>
    if 0 ≤ n then pure (.int ((if b then 1 else 0) ^ n.toNat)) else rt.binary .pow (.bool b) (.int n)
  | x, y => rt.binary .pow x y

/-- `op(x, y)` on exact ints and floats; anything else is the operator. `n op x` for a float
`x` on the left is `x op.swap n`. -/
def cmpV (rt : Rt) (op : Op) : Val → Val → M Val
  | .int a, .int b => pure (.bool (op.int a b))
  | .float a, .float b => pure (.bool (op.float a b))
  | .int a, .float b => pure (.bool (op.intFloat a b))
  | .float a, .int b => pure (.bool (op.swap.intFloat b a))
  | x, y => rt.binary (.cmp op) x y

/-! ## `_from_coprime_ints`, fractions.py:362-371 -/

/-- `"', '".join(sorted_methods)`. -/
def joinQuoted : List (List Char) → List Char
  | [] => []
  | [m] => m
  | m :: ms => m ++ "', '".toList ++ joinQuoted ms

/-- The refusal of `object_new` for an abstract class, Objects/typeobject.c:7477-7523. -/
def abstractMsg (name : List Char) (ms : List (List Char)) : String :=
  String.ofList ("Can't instantiate abstract class ".toList ++ name ++
    " without an implementation for abstract method".toList ++
    (if ms.length > 1 then ['s'] else []) ++ " '".toList ++ joinQuoted ms ++ "'".toList)

/-- `cls._from_coprime_ints(numerator, denominator)`, fractions.py:362-371:
`super(Fraction, cls).__new__(cls)` is `object_new` (Objects/typeobject.c:7461-7529; no
excess arguments, so the abstract-class check, then a new object), then the two slot stores.
The arguments are stored as given. -/
def fromCoprimeInts (rt : Rt) (c : Nat) (n d : Val) : M Val := do
  let ci := rt.cls c
  if ci.abstract ≠ [] then throw (.typeError (abstractMsg ci.name ci.abstract))
  let w ← get
  set { w with fracs := w.fracs ++ [({ cls := c, num := n, den := d } : FObj)] }
  return .frac w.fracs.length

/-- The arity error for `k > 2` unpacked items (`cls` is the first positional argument). -/
def fciArityMsg (k : Nat) : String :=
  s!"Fraction._from_coprime_ints() takes 3 positional arguments but {k + 1} were given"

/-- `cls._from_coprime_ints(*r)`: the `*` unpacking (`Value after * must be an iterable`)
and the binding of the positional parameters `(cls, numerator, denominator, /)`, which
happen before the body. -/
def callFCI (rt : Rt) (c : Nat) (r : Except (List Char) (List Val)) : M Val :=
  match r with
  | .error tn => throw (.typeError (String.ofList ("Value after * must be an iterable, not ".toList ++ tn)))
  | .ok [n, d] => fromCoprimeInts rt c n d
  | .ok [] => throw (.typeError
      "Fraction._from_coprime_ints() missing 2 required positional arguments: 'numerator' and 'denominator'")
  | .ok [_] => throw (.typeError
      "Fraction._from_coprime_ints() missing 1 required positional argument: 'denominator'")
  | .ok l => throw (.typeError (fciArityMsg l.length))

/-! ## The alternate constructors, fractions.py:314-359 -/

def fromNumberMsg : String :=
  "argument should be a Rational instance or have the as_integer_ratio() method"

/-- `cls.from_number(number)`, fractions.py:314-333. -/
def fromNumber (rt : Rt) (D : DecTwin) (c : Nat) (x : Val) : M Val := do
  if let .int n := x then return ← fromCoprimeInts rt c (.int n) (.int 1)
  if ← isRational rt x then
    let n ← numeratorOf rt x
    let d ← denominatorOf rt x
    return ← fromCoprimeInts rt c n d
  let takes ← do
    if (← floatOf rt x).isSome then pure true
    else if ← isType rt x then pure false
    else hasRatio rt x
  if takes then callFCI rt c (← ratioOf rt D x)
  else throw (.typeError fromNumberMsg)

/-- `cls.from_float(f)`, fractions.py:336-347. The message is `"%s.from_float() only takes floats, not %r (%s)" % (cls.__name__, f, type(f).__name__)`
(the repr runs while formatting, after both names are read). -/
def fromFloat (rt : Rt) (c : Nat) (f : Val) : M Val := do
  if ← isIntegral rt f then return ← (rt.cls c).call [f]
  match ← floatOf rt f with
  | none =>
    let tn := typeName rt (← get) f
    let r ← reprV rt f
    throw (.typeError (String.ofList ((rt.cls c).name ++ ".from_float() only takes floats, not ".toList ++
      r ++ " (".toList ++ tn ++ ")".toList)))
  | some _ => callFCI rt c (← ratioOf rt DecTwin.c f)

/-- `cls.from_decimal(dec)`, fractions.py:350-359. An Integral becomes `Decimal(int(dec))`;
anything else must be a `Decimal`; then `dec.as_integer_ratio()` is unpacked into
`_from_coprime_ints`. -/
def fromDecimal (rt : Rt) (D : DecTwin) (c : Nat) (x : Val) : M Val := do
  let x' ← do
    if ← isIntegral rt x then
      let n ← toIntV rt x
      pure (Val.dec (← liftPy (D.fromInt n)))
    else if ← isDecimal rt x then pure x
    else
      let tn := typeName rt (← get) x
      let r ← reprV rt x
      throw (.typeError (String.ofList ((rt.cls c).name ++ ".from_decimal() only takes Decimals, not ".toList ++
        r ++ " (".toList ++ tn ++ ")".toList)))
  callFCI rt c (← ratioOf rt D x')

/-! ## `__repr__`, `__bool__`, pickling and copying, fractions.py:449-452, :1059-1078 -/

/-- `'%s(%s, %s)' % (self.__class__.__name__, self._numerator, self._denominator)`: the
tuple is built first, then each item is formatted with `str()` in order. -/
def reprF (rt : Rt) (i : Nat) : M (List Char) := do
  let s ← getF i
  let n ← strV rt s.num
  let d ← strV rt s.den
  return (rt.cls s.cls).name ++ ['('] ++ n ++ [',', ' '] ++ d ++ [')']

/-- `bool(a._numerator)`. -/
def boolF (rt : Rt) (i : Nat) : M Val := do
  let s ← getF i
  return .bool (← truthV rt s.num)

/-- `(self.__class__, (self._numerator, self._denominator))`. -/
def reduceF (i : Nat) : M Val := do
  let s ← getF i
  return .pair (.cls s.cls) (.pair s.num s.den)

/-- `__copy__` and `__deepcopy__` (the memo is unused): `self` for an exact `Fraction`,
otherwise `self.__class__(self._numerator, self._denominator)`. -/
def copyF (rt : Rt) (i : Nat) : M Val := do
  let s ← getF i
  if s.cls = 0 then return .frac i
  (rt.cls s.cls).call [s.num, s.den]

def deepcopyF (rt : Rt) (i : Nat) (_memo : Val) : M Val := do
  let s ← getF i
  if s.cls = 0 then return .frac i
  (rt.cls s.cls).call [s.num, s.den]

/-! ## Unary operators, fractions.py:935-945 -/

/-- `Fraction._from_coprime_ints(a._numerator, a._denominator)`. -/
def posF (rt : Rt) (i : Nat) : M Val := do
  let s ← getF i
  fromCoprimeInts rt 0 s.num s.den

/-- `Fraction._from_coprime_ints(-a._numerator, a._denominator)`: the denominator is read
after the negation runs. -/
def negF (rt : Rt) (i : Nat) : M Val := do
  let s ← getF i
  let n ← negV rt s.num
  let s ← getF i
  fromCoprimeInts rt 0 n s.den

/-- `Fraction._from_coprime_ints(abs(a._numerator), a._denominator)`. -/
def absF (rt : Rt) (i : Nat) : M Val := do
  let s ← getF i
  let n ← absV rt s.num
  let s ← getF i
  fromCoprimeInts rt 0 n s.den

/-! ## Comparisons, fractions.py:1021-1057 -/

/-- The `numbers.Rational` branch of `_richcmp`, fractions.py:1032-1034:
`op(self._numerator * other.denominator, self._denominator * other.numerator)`, evaluated
left to right. -/
def richcmpRat (rt : Rt) (op : Op) (self : Nat) (other : Val) : M Val := do
  let n := (← getF self).num
  let od ← denominatorOf rt other
  let x ← mulV rt n od
  let d := (← getF self).den
  let on ← numeratorOf rt other
  let y ← mulV rt d on
  cmpV rt op x y

/-- `self._richcmp(other, op)`: the instance's own method if it has one, else
`Fraction._richcmp` restricted to its Rational branch (the caller has checked). -/
def callRichcmpRat (rt : Rt) (op : Op) (self : Nat) (other : Val) : M Val := do
  match rt.richcmpOf (← get) self with
  | some g => g other op
  | none => richcmpRat rt op self other

/-- `op(self, F)` where `F = self.from_float(other)` (fractions.py:1039). With `F` a
Fraction of `self`'s class, `do_richcompare` (Objects/object.c:1048-1094) calls
`type(self).__lt__` = `Fraction.__lt__`, i.e. `self._richcmp(F, op)`; on `NotImplemented` the
reflected `F._richcmp(self, swapped op)`; then the `TypeError`. Any other `F` is compared by
the operator itself. -/
def opSelf (rt : Rt) (op : Op) (self : Nat) (f : Val) : M Val := do
  let sc := (← getF self).cls
  match f with
  | .frac j =>
    let fc := (← getF j).cls
    if fc = sc then
      let r ← callRichcmpRat rt op self f
      if r ≠ .notImpl then return r
      let r ← callRichcmpRat rt op.swap j (.frac self)
      if r ≠ .notImpl then return r
      let nm := (rt.cls sc).name
      throw (.typeError (String.ofList (("'" ++ op.str ++ "' not supported between instances of '").toList ++
        nm ++ "' and '".toList ++ nm ++ "'".toList)))
    else rt.binary (.cmp op) (.frac self) f
  | _ => rt.binary (.cmp op) (.frac self) f

/-- `_richcmp(self, other, op)`, fractions.py:1021-1041. -/
def richcmp (rt : Rt) (op : Op) (self : Nat) (other : Val) : M Val := do
  if ← isRational rt other then return ← richcmpRat rt op self other
  match ← floatOf rt other with
  | some x =>
    if x.isNaN || x.isInf then cmpV rt op (.float (F64.zero false)) other
    else
      let f ← fromFloat rt (← getF self).cls other
      opSelf rt op self f
  | none => return .notImpl

/-- `a._richcmp(b, op)`: the bound method found on `a`. -/
def callRichcmp (rt : Rt) (op : Op) (a : Nat) (b : Val) : M Val := do
  match rt.richcmpOf (← get) a with
  | some g => g b op
  | none => richcmp rt op a b

/-- `__lt__`, fractions.py:1043-1045. -/
def ltF (rt : Rt) (a : Nat) (b : Val) : M Val := callRichcmp rt .lt a b
/-- `__gt__`, fractions.py:1047-1049. -/
def gtF (rt : Rt) (a : Nat) (b : Val) : M Val := callRichcmp rt .gt a b
/-- `__le__`, fractions.py:1051-1053. -/
def leF (rt : Rt) (a : Nat) (b : Val) : M Val := callRichcmp rt .le a b
/-- `__ge__`, fractions.py:1055-1057. -/
def geF (rt : Rt) (a : Nat) (b : Val) : M Val := callRichcmp rt .ge a b

/-! ## `__rpow__`, fractions.py:919-933 -/

/-- `int(n) / int(d)` for two ints: `long_true_divide` (Objects/longobject.c), correctly
rounded; a zero quotient takes the sign of the quotient of the signs, an infinite one is the
`OverflowError`. -/
def trueDiv (a b : Int) : Py F64 :=
  if b = 0 then .error (.zeroDivisionError "division by zero")
  else if a = 0 then .ok (F64.zero (decide (b < 0)))
  else
    let r := F64.ofRat ((a : Rat) / (b : Rat))
    if r.isInf then .error (.overflowError "integer division result too large for a float")
    else .ok r

/-- `float(x)` for a Fraction: `Fraction` has no `__float__`, so it is
`numbers.Rational.__float__`, `int(self.numerator) / int(self.denominator)`
(Lib/numbers.py:317-325). -/
def floatF (rt : Rt) (i : Nat) : M F64 := do
  let n ← toIntV rt (← getF i).num
  let d ← toIntV rt (← getF i).den
  liftPy (trueDiv n d)

/-- `Fraction(n, d) ** b` for the new exact Fraction `f` and the Fraction `b`:
`Fraction.__pow__` (fractions.py:885-917) with `b` Rational and `modulo` None. An exponent
that is not an exact int is not modelled. -/
def fracPow (rt : Rt) (f b : Nat) : M Val := do
  if ← truthV rt (← eqV rt (← getF b).den (.int 1)) then
    match (← getF b).num with
    | .int p =>
      let s ← getF f
      match s.num, s.den with
      | .int fn, .int fd =>
        match Fractions.pow ⟨fn, fd⟩ p with
        | .ok r => fromCoprimeInts rt 0 (.int r.num) (.int r.den)
        | .error e => throw e
      | _, _ => throw gapExc
    | _ => throw gapExc
  else
    let x ← floatF rt f
    let y ← floatF rt b
    rt.binary .pow (.float x) (.float y)

/-- `Fraction(a.numerator, a.denominator)`: two exact ints go through the common tail of
`__new__` (fractions.py:289-290, :302-311) into a new `Fraction`. -/
def ctorPair (rt : Rt) (n d : Val) : M Val :=
  match n, d with
  | .int n, .int d => do
    let r ← liftPy (Fractions.normalize n d)
    fromCoprimeInts rt 0 (.int r.num) (.int r.den)
  | n, d => rt.ctor2 n d

/-- `b._denominator == 1 and b._numerator >= 0` (fractions.py:923). -/
def rpowFirst (rt : Rt) (b : Nat) : M Bool := do
  if ← truthV rt (← eqV rt (← getF b).den (.int 1)) then
    truthV rt (← geV rt (← getF b).num (.int 0))
  else pure false

/-- `__rpow__` after the first test fails, fractions.py:927-933. -/
def rpowRest (rt : Rt) (b : Nat) (a : Val) : M Val := do
  if ← isRational rt a then
    let an ← numeratorOf rt a
    let ad ← denominatorOf rt a
    match ← ctorPair rt an ad with
    | .frac f => return ← fracPow rt f b
    | _ => throw gapExc
  if ← truthV rt (← eqV rt (← getF b).den (.int 1)) then
    return ← powV rt a (← getF b).num
  let x ← floatF rt b
  powV rt a (.float x)

/-- `__rpow__(b, a, modulo=None)`, fractions.py:919-933, in source order. -/
def rpow (rt : Rt) (b : Nat) (a : Val) (modulo : Val) : M Val := do
  if modulo ≠ .none then return .notImpl
  if ← rpowFirst rt b then return ← powV rt a (← getF b).num
  rpowRest rt b a

end PyLean.Fractions.Obj
