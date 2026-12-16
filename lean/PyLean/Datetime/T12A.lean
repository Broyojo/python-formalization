import PyLean.Datetime.TdFloatProps

/-!
Four small rows of `Lib/_pydatetime.py` (CPython 3.15.2) and their C twins in
`Modules/_datetimemodule.c`: `timedelta.total_seconds` (Py:796-799, C `delta_total_seconds`
:3032-3053), `IsoCalendarDate.__reduce__` (Py:1396-1399, C `iso_calendar_date_reduce`
:3743-3754), `timezone.__init_subclass__` (Py:2477-2478; C refuses the subclass in
`best_base`, Objects/typeobject.c:3771-3776) and `timezone.__repr__` (Py:2501-2519, C
`timezone_repr` :4413-4429).
-/

namespace PyLean.Datetime.T12

open PyLean PyLean.Binary64 PyLean.Datetime

/-! ### `timedelta.total_seconds` -/

/-- What a `timedelta` property (`days`, `seconds`, `microseconds`) returns: an `int` or a
`float`. A `timedelta` subclass may override the properties; results of other types are out
of scope (their `__mul__`/`__add__` would run). -/
inductive Num where
  | int (n : Int)
  | float (x : F64)
  deriving DecidableEq, Repr

/-- `long_true_divide` (Objects/longobject.c) for `a / b` with `b > 0`: the exact quotient
correctly rounded, `0.0` for a zero numerator (the sign of `a / b` for `b > 0` is `a`'s), and
`OverflowError` when it rounds past `DBL_MAX`. -/
def intTrueDiv (a b : Int) : Py F64 :=
  if b = 0 then .error (.zeroDivisionError "division by zero")
  else if a = 0 then .ok (F64.zero (decide (b < 0)))
  else
    let r := F64.ofRat ((a : Rat) / (b : Rat))
    if r.isInf then .error (.overflowError "integer division result too large for a float")
    else .ok r

/-- `a * k` for a property value and an int constant `k`: `int.__mul__`, or `float.__mul__`
converting `k` (`PyLong_AsDouble`, exact for these constants). -/
def numMulK (a : Num) (k : Int) : Py Num :=
  match a with
  | .int n => .ok (.int (n * k))
  | .float x => do return .float (F64.mul x (← PyLong_AsDouble k))

/-- `a + b`: `int.__add__`, or `float.__add__`/`float.__radd__` converting the int operand
(`PyLong_AsDouble`, `OverflowError` past `DBL_MAX`). -/
def numAdd (a b : Num) : Py Num :=
  match a, b with
  | .int m, .int n => .ok (.int (m + n))
  | .float x, .int n => do return .float (F64.add x (← PyLong_AsDouble n))
  | .int m, .float y => do return .float (F64.add (← PyLong_AsDouble m) y)
  | .float x, .float y => .ok (.float (F64.add x y))

/-- `a / k` for an int constant `k > 0`: `long_true_divide`, or `float.__truediv__`. -/
def numDivK (a : Num) (k : Int) : Py F64 :=
  match a with
  | .int n => intTrueDiv n k
  | .float x => do return F64.div x (← PyLong_AsDouble k)

/-- The three property reads of `total_seconds`, each fallible (a subclass property may
raise). -/
structure TdProps where
  days : Py Num
  seconds : Py Num
  microseconds : Py Num

/-- The properties of a `timedelta` that does not override them (Py:802-815). -/
def TdProps.ofDelta (t : Delta) : TdProps := ⟨.ok (.int t.days), .ok (.int t.seconds), .ok (.int t.us)⟩

/-- `timedelta.total_seconds`, Py:796-799:
`((self.days * 86400 + self.seconds) * 10**6 + self.microseconds) / 10**6`, evaluated left to
right (`10**6` is a folded constant). -/
def totalSecondsPy (p : TdProps) : Py F64 := do
  let d ← p.days
  let a ← numMulK d 86400
  let s ← p.seconds
  let a ← numAdd a s
  let a ← numMulK a 1000000
  let u ← p.microseconds
  let a ← numAdd a u
  numDivK a 1000000

/-- `delta_total_seconds`, :3032-3053: `delta_to_microseconds` (:2157-2196, the int
`(days * 86400 + seconds) * 10**6 + us` from the struct fields) divided by the module's
`us_per_second` (`10**6`) with `PyNumber_TrueDivide`, i.e. `long_true_divide`. -/
def totalSecondsC (t : Delta) : Py F64 := intTrueDiv t.toUs 1000000

/-! ### `IsoCalendarDate.__reduce__` -/

/-- An item of the reduce value's argument tuple. -/
inductive RObj (α : Type) where
  /-- One of the three fields. -/
  | item (a : α)
  /-- A plain `tuple` holding these items. -/
  | tuple (items : List α)
  /-- `self`, the `IsoCalendarDate` object itself. -/
  | self_
  deriving DecidableEq, Repr

/-- A reduce value `(callable, args)`, the callable by name. -/
abbrev Reduced (α : Type) := String × List (RObj α)

/-- `IsoCalendarDate.__reduce__`, Py:1396-1399: `(tuple, (tuple(self),))`. `tupleOfSelf` is
`tuple(self)`: `PySequence_Tuple` iterates `self` (it is not an exact tuple), so a subclass
overriding `__iter__` or `__len__` decides it, and it may raise. -/
def isoReducePy {α : Type} (tupleOfSelf : Py (List α)) : Py (Reduced α) := do
  let t ← tupleOfSelf
  return ("tuple", [.tuple t])

/-- `iso_calendar_date_reduce`, :3743-3754: `Py_BuildValue("O((OOO))", &PyTuple_Type,
items 0, 1, 2)`, the items read with `PyTuple_GET_ITEM` (the C class is not subclassable,
:3828-3830). -/
def isoReduceC {α : Type} (y w wd : α) : Py (Reduced α) := .ok ("tuple", [.tuple [y, w, wd]])

/-- What `pickle` does with a reduce value whose callable is `tuple`: `tuple(arg)`, a plain
tuple of the items. -/
def applyTupleReduce {α : Type} : Reduced α → Option (List α)
  | ("tuple", [.tuple items]) => some items
  | _ => none

/-! ### `timezone.__init_subclass__` -/

/-- The message both twins give. -/
def notBaseMsg : String := "type 'datetime.timezone' is not an acceptable base type"

/-- `timezone.__init_subclass__(**kw)`, Py:2477-2478: the signature `(cls)` binds the class
positionally, so the first given keyword fails argument binding (`initialize_locals`,
Python/ceval.c): `cls` is "got multiple values" (:1895-1898), any other name "got an unexpected
keyword argument" (:1868-1876, with a "Did you mean 'cls'?" suggestion for a near miss, hence
`~`); with no keyword the body raises. -/
def tzInitSubclassPy (kw : List String) : Py Unit :=
  match kw with
  | k :: _ =>
    if k = "cls" then .error (.typeError "timezone.__init_subclass__() got multiple values for argument 'cls'")
    else .error (.typeError s!"~timezone.__init_subclass__() got an unexpected keyword argument '{k}'")
  | [] => .error (.typeError notBaseMsg)

/-- `class X(timezone, **kw): <body>` with the pure-Python `timezone`: `type_new_impl`
(Objects/typeobject.c:5001-5040) first calls `__set_name__` on every attribute value of the
body that has one, in dictionary order (`type_new_set_names`, :12381-12423; an exception
propagates, with a note), then `type_new_init_subclass` (:12427-12452), which calls
`super(X, X).__init_subclass__(**kw)`, i.e. `timezone.__init_subclass__`. `setNames` lists
each attribute value: `none` without `__set_name__`, else the outcome of the call. -/
def classStmtTzPy (setNames : List (Option (Py Unit))) (kw : List String) : Py Unit := do
  for s in setNames do
    match s with
    | none => pure ()
    | some r => r
  tzInitSubclassPy kw

/-- The same class statement with the C `timezone`: its type has no `Py_TPFLAGS_BASETYPE`, so
`best_base` refuses it while collecting the bases (Objects/typeobject.c:3771-3776), before any
`__set_name__` or `__init_subclass__`. -/
def classStmtTzC (_setNames : List (Option (Py Unit))) (_kw : List String) : Py Unit :=
  .error (.typeError notBaseMsg)

/-- `timezone.__init_subclass__()` called directly: Python's raises (Py:2477-2478); the C
type defines none, so this is `object.__init_subclass__`, which returns `None`
(`object_init_subclass`, Objects/typeobject.c:8478-8481). -/
def directInitSubclassC : Py Unit := .ok ()

/-! ### `timezone.__repr__` -/

/-- What `timezone.__repr__` reads: whether `self is self.utc` (the object bound to the class
attribute `utc`, Py:2576), the class's `__module__` and `__qualname__` (writable in Python;
str values in scope), `repr(self._offset)` (the offset is a `timedelta` or a subclass instance,
whose `__repr__` may be overridden or raise) and `self._name`: `none`, or `repr(name)` (a
`str` or subclass instance). -/
structure TzReprIn where
  isUtc : Bool
  module : String
  qualname : String
  offRepr : Py String
  name : Option (Py String)

/-- `_get_class_module(self)`, Py:17-22. -/
def getClassModule (module : String) : String := if module = "datetime" then "datetime." else ""

/-- `timezone.__repr__`, Py:2501-2519: the `utc` identity check, then
`"%s%s(%r)" % (...)` or `"%s%s(%r, %r)" % (...)`: the tuple is built (module prefix,
qualname, offset, name), then `%` formats left to right, `repr` of the offset before that of
the name. -/
def tzReprPy (r : TzReprIn) : Py String := do
  if r.isUtc then return "datetime.timezone.utc"
  let pre := getClassModule r.module ++ r.qualname
  match r.name with
  | none =>
    let o ← r.offRepr
    return pre ++ "(" ++ o ++ ")"
  | some nr =>
    let o ← r.offRepr
    let n ← nr
    return pre ++ "(" ++ o ++ ", " ++ n ++ ")"

/-- `timezone_repr`, :4413-4429: `tp_name` is `"datetime.timezone"`; `self` compared with the
module state's `utc` singleton (`CONST_UTC`); `PyUnicode_FromFormat` with `%R` calls
`PyObject_Repr` on the offset, then on the name. -/
def tzReprC (isUtc : Bool) (offRepr : Py String) (name : Option (Py String)) : Py String := do
  if isUtc then return "datetime.timezone" ++ ".utc"
  match name with
  | none =>
    let o ← offRepr
    return "datetime.timezone" ++ "(" ++ o ++ ")"
  | some nr =>
    let o ← offRepr
    let n ← nr
    return "datetime.timezone" ++ "(" ++ o ++ ", " ++ n ++ ")"

end PyLean.Datetime.T12
