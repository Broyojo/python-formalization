import PyLean.CoreLibs.Functools.Eff
import PyLean.LongObj.FloatConv
import PyLean.Binary64.Float

/-!
The mixin methods of `Lib/numbers.py` (CPython 3.15.2) as programs over the state that user code can see. `EM σ`, `Ref` and
`Then` are those of CoreLibs/Functools/Eff.lean: a special method is any function of the state, so it can return any
object, raise any exception and change anything.

A one-line body such as `return +self` says little by itself, so the operator it uses is opened here: the unary operators,
`int()`, `float()`, `!= 0` and the truth test are the C functions of Objects/abstract.c and Objects/typeobject.c, down to
the call of the special method, with their own refusals.

`self` is an instance of a subclass of the class whose mixin runs. Such a class inherits from `Number`, so it is no base
class of `int`: in `self != 0` the comparison starts at `self`.
-/

namespace PyLean.CoreLibs.Misc.Numbers.Eff

open PyLean PyLean.CoreLibs.Functools.Eff PyLean.Binary64

/-- What an object is to `int()` and `float()`: `PyLong_CheckExact`, `PyLong_Check`, `PyFloat_CheckExact`, `PyFloat_Check`,
with the value, which never changes. -/
inductive Num where
  | int (n : Int)
  /-- An instance of a strict subclass of `int`, a `bool` for one. -/
  | intSub (n : Int)
  | float (x : F64)
  | floatSub (x : F64)
  | other
  deriving DecidableEq

/-- What the operations on objects do. -/
structure NWorld (σ : Type) where
  kind : Ref → Num
  /-- The type of `o` fills the slot of this special method. For `__ne__`: with another method than `object.__ne__`. -/
  has : Ref → String → σ → Bool
  /-- The slot called: `type(o).<name>(o, *args)`. -/
  call : Ref → String → List Ref → EM σ Ref
  /-- `o.name`. -/
  getattr : Ref → String → EM σ Ref
  /-- `a + b`, whatever `__add__` and `__radd__` do. -/
  add : Ref → Ref → EM σ Ref
  /-- `PyObject_IsTrue`. -/
  truth : Ref → EM σ Bool
  /-- The type's name as `%.200s` of `tp_name` and as `%T` print it. -/
  tpName : Ref → σ → String
  fullName : Ref → σ → String
  /-- `PyErr_WarnFormat(PyExc_DeprecationWarning, 1, text)`: a filter can make it raise. -/
  warn : String → EM σ Unit
  /-- `int(o)` and `float(o)` of an object without the special methods: it is text or bytes, or a `TypeError`. -/
  intText : Ref → EM σ Int
  floatText : Ref → EM σ F64
  notImplemented : Ref
  bool : Bool → Ref
  /-- The literal `0`. -/
  zero : Ref
  bool_ni : ∀ b, bool b ≠ notImplemented
  bool_inj : bool true ≠ bool false

section
variable {σ α : Type}

/-- `raise`, with a text that the state decides. -/
def raiseAt (e : σ → PyExc) : EM σ α := fun s => (.error (e s), s)

theorem raiseAt_run (e : σ → PyExc) (s : σ) : (raiseAt e : EM σ α) s = (.error (e s), s) := rfl

/-! ### The operators -/

/-- `-o` and `+o`: `UNARY_FUNC`, Objects/abstract.c:1374-1392. -/
def unary (W : NWorld σ) (method descr : String) (o : Ref) : EM σ Ref := fun s =>
  if W.has o method s then W.call o method [] s
  else (.error (.typeError s!"bad operand type for {descr}: '{W.tpName o s}'"), s)

def badResult (method kind o r : String) : PyExc := .typeError s!"{o}.{method}() must return {kind}, not {r}"

def subclassText (method kind o r : String) : String :=
  s!"{o}.{method}() must return {if kind = "int" then "an" else "a"} {kind}, not {r}.  The ability to return an instance of a strict subclass of {kind} is deprecated, and may be removed in a future version of Python."

/-- What `PyNumber_Long` and `_PyNumber_Index` do with the result `r` of `o.<method>()`: the value of the exact `int` that
comes out. Objects/abstract.c:1538-1559, :1419-1440 and :1459-1461. -/
def convInt (W : NWorld σ) (method : String) (o r : Ref) : EM σ Int := fun s =>
  match W.kind r with
  | .int n => (.ok n, s)
  | .intSub n => (do W.warn (subclassText method "int" (W.fullName o s) (W.fullName r s)); pure n : EM σ Int) s
  | _ => (.error (badResult method "an int" (W.fullName o s) (W.fullName r s)), s)

/-- `PyNumber_Index(o)`, Objects/abstract.c:1409-1463, for `o` with the slot `nb_index`. -/
def indexOf (W : NWorld σ) (o : Ref) : EM σ Int :=
  match W.kind o with
  | .int n | .intSub n => pure n
  | _ => do let r ← W.call o "__index__" []; convInt W "__index__" o r

/-- `int(o)`: `PyNumber_Long`, Objects/abstract.c:1518-1599. -/
def intOf (W : NWorld σ) (o : Ref) : EM σ Int := fun s =>
  match W.kind o with
  | .int n => (.ok n, s)
  | _ =>
    if W.has o "__int__" s then (do let r ← W.call o "__int__" []; convInt W "__int__" o r : EM σ Int) s
    else if W.has o "__index__" s then indexOf W o s
    else W.intText o s

/-- What `PyNumber_Float` does with the result `r` of `o.__float__()`, Objects/abstract.c:1616-1637. -/
def convFloat (W : NWorld σ) (o r : Ref) : EM σ F64 := fun s =>
  match W.kind r with
  | .float x => (.ok x, s)
  | .floatSub x => (do W.warn (subclassText "__float__" "float" (W.fullName o s) (W.fullName r s)); pure x : EM σ F64) s
  | _ => (.error (badResult "__float__" "a float" (W.fullName o s) (W.fullName r s)), s)

/-- `float(o)`: `PyNumber_Float`, Objects/abstract.c:1601-1658. -/
def floatOf (W : NWorld σ) (o : Ref) : EM σ F64 := fun s =>
  match W.kind o with
  | .float x => (.ok x, s)
  | k =>
    if W.has o "__float__" s then (do let r ← W.call o "__float__" []; convFloat W o r : EM σ F64) s
    else if W.has o "__index__" s then (do let n ← indexOf W o; lift (PyLong_AsDouble n) : EM σ F64) s
    else match k with
      | .floatSub x => (.ok x, s)
      | _ => W.floatText o s

/-- `0 != self` when both sides gave `NotImplemented`, or `int.__ne__(0, self)` answers: `do_richcompare`,
Objects/object.c:1067-1080, with the `!=` of `int`. -/
def reflectedNe (W : NWorld σ) (self : Ref) : Ref :=
  match W.kind self with
  | .int n | .intSub n => W.bool (decide (0 ≠ n))
  | _ => W.bool (decide (self ≠ W.zero))

/-- `self != 0`: `do_richcompare`, Objects/object.c:1048-1095, and for a class without a `__ne__` of its own
`object_richcompare`, Objects/typeobject.c:7590-7611. -/
def neZero (W : NWorld σ) (self : Ref) : EM σ Ref := fun s =>
  let slot : EM σ Ref :=
    if W.has self "__ne__" s then W.call self "__ne__" [W.zero]
    else do
      let r ← W.call self "__eq__" [W.zero]
      if r = W.notImplemented then return r
      let t ← W.truth r
      return W.bool (!t)
  (do
    let r ← slot
    if r = W.notImplemented then return reflectedNe W self
    return r : EM σ Ref) s

/-! ### The bodies -/

/-- `Complex.__bool__`, Lib/numbers.py:74-76. -/
def complexBool (W : NWorld σ) (self : Ref) : EM σ Ref := neZero W self

/-- `bool(self)` when `type(self).__bool__` is the mixin: `slot_nb_bool`, Objects/typeobject.c:10903-10944. -/
def boolOf (W : NWorld σ) (mixin : Ref → EM σ Ref) (self : Ref) : EM σ Bool := do
  let r ← mixin self
  if r = W.bool true then return true
  if r = W.bool false then return false
  raiseAt fun s => badResult "__bool__" "a bool" (W.fullName self s) (W.fullName r s)

/-- `Complex.__sub__`, Lib/numbers.py:116-118. -/
def complexSub (W : NWorld σ) (self other : Ref) : EM σ Ref := do
  let n ← unary W "__neg__" "unary -" other
  W.add self n

/-- `Complex.__rsub__`, Lib/numbers.py:120-122. -/
def complexRsub (W : NWorld σ) (self other : Ref) : EM σ Ref := do
  let n ← unary W "__neg__" "unary -" self
  W.add n other

/-- `complex(x)` of an exact `float`: `actual_complex_new`, Objects/complexobject.c:1155-1165. -/
def complexOfFloat (x : F64) : F64 × F64 := (x, F64.zero false)

/-- `Real.__complex__`, Lib/numbers.py:271-273. -/
def realComplex (W : NWorld σ) (self : Ref) : EM σ (F64 × F64) := do
  let x ← floatOf W self
  return complexOfFloat x

/-- `Real.real`, Lib/numbers.py:275-278. -/
def realReal (W : NWorld σ) (self : Ref) : EM σ Ref := unary W "__pos__" "unary +" self
/-- `Real.conjugate`, Lib/numbers.py:285-287. -/
def realConjugate (W : NWorld σ) (self : Ref) : EM σ Ref := unary W "__pos__" "unary +" self
/-- `Integral.numerator`, Lib/numbers.py:417-420. -/
def integralNumerator (W : NWorld σ) (self : Ref) : EM σ Ref := unary W "__pos__" "unary +" self

/-- `Rational.__float__`, Lib/numbers.py:317-325. The quotient of the two exact ints is `long_true_divide`, given by its
specification `trueDivSpec` (entry longobj-true-divide-rounds). -/
def rationalFloat (W : NWorld σ) (self : Ref) : EM σ F64 := do
  let a ← W.getattr self "numerator"
  let n ← intOf W a
  let b ← W.getattr self "denominator"
  let d ← intOf W b
  lift (LongObj.FloatConv.trueDivSpec n d)

/-- `Integral.__index__`, Lib/numbers.py:342-344. -/
def integralIndex (W : NWorld σ) (self : Ref) : EM σ Int := intOf W self

/-- `Integral.__float__`, Lib/numbers.py:413-415. `float()` of the exact int is `long_float`, given as `PyLong_AsDouble`. -/
def integralFloat (W : NWorld σ) (self : Ref) : EM σ F64 := do
  let n ← intOf W self
  lift (PyLong_AsDouble n)

/-! ### What they do -/

/-- The next step applies a unary operator to `o`: without the special method the outcome `R` is the `TypeError`; with it,
an exception of the method is `R`, and the rest `k` holds of its result, whatever object it is. -/
def UnaryThen (W : NWorld σ) (method descr : String) (o : Ref) (s : σ) (R : Py α × σ) (k : Ref → σ → Prop) : Prop :=
  (W.has o method s = false → R = (.error (.typeError s!"bad operand type for {descr}: '{W.tpName o s}'"), s)) ∧
  (W.has o method s = true → Then (W.call o method [] s) R k)

/-- `f` returns `+self`: `type(self).__pos__(self)` is called once, with nothing before or after it, and its result, that
very object, or its exception is the outcome; a type without `__pos__` is a `TypeError`. -/
def PlusIs (f : {σ : Type} → NWorld σ → Ref → EM σ Ref) : Prop :=
  ∀ (σ : Type) (W : NWorld σ) (self : Ref) (s : σ),
    UnaryThen W "__pos__" "unary +" self s (f W self s) fun r s1 => f W self s = (.ok r, s1)

/-- `f` returns `self + -other`: first `-other`, whose exception is the outcome with no `+` called, then `+` with `self` on
the left and the result of `-` on the right, whose outcome is that of `f`. -/
def SubIs (f : {σ : Type} → NWorld σ → Ref → Ref → EM σ Ref) : Prop :=
  ∀ (σ : Type) (W : NWorld σ) (self other : Ref) (s : σ),
    UnaryThen W "__neg__" "unary -" other s (f W self other s) fun n s1 => f W self other s = W.add self n s1

/-- `f` returns `-self + other`: first `-self`, then `+` with its result on the left and `other` on the right. -/
def RsubIs (f : {σ : Type} → NWorld σ → Ref → Ref → EM σ Ref) : Prop :=
  ∀ (σ : Type) (W : NWorld σ) (self other : Ref) (s : σ),
    UnaryThen W "__neg__" "unary -" self s (f W self other s) fun n s1 => f W self other s = W.add n other s1

/-- The end of `self != 0` once `self`'s side gave `r`: `r` itself, whatever object it is, or for `NotImplemented` the
answer of `int.__ne__(0, self)`, which for a `self` that is no `int` is `True`, as `self` is another object than `0`. -/
def NeEnd (W : NWorld σ) (self r : Ref) (R : Py Ref × σ) (s1 : σ) : Prop :=
  (r ≠ W.notImplemented → R = (.ok r, s1)) ∧
  (r = W.notImplemented →
    (∀ n, W.kind self = .int n ∨ W.kind self = .intSub n → R = (.ok (W.bool (decide (n ≠ 0))), s1)) ∧
    ((∀ n, W.kind self ≠ .int n ∧ W.kind self ≠ .intSub n) → R = (.ok (W.bool (decide (self ≠ W.zero))), s1)))

/-- `f` returns `self != 0`. A `__ne__` of the class is called with `0`; otherwise `__eq__` is, and its result, if not
`NotImplemented`, is tested for truth and negated. An exception of any of the three is the outcome. And `bool(self)` through
`f` is that result when it is `True` or `False`, and a `TypeError` for any other object. -/
def BoolIs (f : {σ : Type} → NWorld σ → Ref → EM σ Ref) : Prop :=
  ∀ (σ : Type) (W : NWorld σ) (self : Ref) (s : σ),
    (W.has self "__ne__" s = true →
      Then (W.call self "__ne__" [W.zero] s) (f W self s) fun r s1 => NeEnd W self r (f W self s) s1) ∧
    (W.has self "__ne__" s = false →
      Then (W.call self "__eq__" [W.zero] s) (f W self s) fun r s1 =>
        (r = W.notImplemented → NeEnd W self r (f W self s) s1) ∧
        (r ≠ W.notImplemented → Then (W.truth r s1) (f W self s) fun t s2 => f W self s = (.ok (W.bool (!t)), s2))) ∧
    Then (f W self s) (boolOf W (f W) self s) fun r s1 =>
      (r = W.bool true → boolOf W (f W) self s = (.ok true, s1)) ∧
      (r = W.bool false → r ≠ W.bool true → boolOf W (f W) self s = (.ok false, s1)) ∧
      (r ≠ W.bool true → r ≠ W.bool false →
        boolOf W (f W) self s = (.error (badResult "__bool__" "a bool" (W.fullName self s1) (W.fullName r s1)), s1))

/-- The result `r` of `o.<method>()` as an exact `int`, which the rest `k` gets: an `int` as it is; an instance of a strict
subclass with a `DeprecationWarning`, whose exception is the outcome when a filter makes it one; and anything else is a
`TypeError`. -/
def ConvThen (W : NWorld σ) (method : String) (o r : Ref) (s : σ) (R : Py α × σ) (k : Int → σ → Prop) : Prop :=
  (∀ n, W.kind r = .int n → k n s) ∧
  (∀ n, W.kind r = .intSub n →
    Then (W.warn (subclassText method "int" (W.fullName o s) (W.fullName r s)) s) R fun _ s1 => k n s1) ∧
  ((∀ n, W.kind r ≠ .int n ∧ W.kind r ≠ .intSub n) →
    R = (.error (badResult method "an int" (W.fullName o s) (W.fullName r s)), s))

/-- The next step is `int(o)`: an exact `int` is its own value; then `__int__` is called, or `__index__` for a type that has
only that, or `o` is text. -/
def IntThen (W : NWorld σ) (o : Ref) (s : σ) (R : Py α × σ) (k : Int → σ → Prop) : Prop :=
  (∀ n, W.kind o = .int n → k n s) ∧
  ((∀ n, W.kind o ≠ .int n) →
    (W.has o "__int__" s = true → Then (W.call o "__int__" [] s) R fun r s1 => ConvThen W "__int__" o r s1 R k) ∧
    (W.has o "__int__" s = false →
      (W.has o "__index__" s = true →
        (∀ n, W.kind o = .intSub n → k n s) ∧
        ((∀ n, W.kind o ≠ .intSub n) →
          Then (W.call o "__index__" [] s) R fun r s1 => ConvThen W "__index__" o r s1 R k)) ∧
      (W.has o "__index__" s = false → Then (W.intText o s) R k)))

/-- `f` returns `int(self)`. -/
def IndexIs (f : {σ : Type} → NWorld σ → Ref → EM σ Int) : Prop :=
  ∀ (σ : Type) (W : NWorld σ) (self : Ref) (s : σ),
    IntThen W self s (f W self s) fun n s1 => f W self s = (.ok n, s1)

/-- `f` returns `float(int(self))`: `int(self)` first, with each of its exceptions, then the double nearest to that int, or
`OverflowError` for one that rounds past the largest double. -/
def IntegralFloatIs (f : {σ : Type} → NWorld σ → Ref → EM σ F64) : Prop :=
  ∀ (σ : Type) (W : NWorld σ) (self : Ref) (s : σ),
    IntThen W self s (f W self s) fun n s1 =>
      ((F64.ofInt n).isInf = false → f W self s = (.ok (F64.ofInt n), s1)) ∧
      ((F64.ofInt n).isInf = true → f W self s = (.error (.overflowError "int too large to convert to float"), s1))

/-- `f` returns `int(self.numerator) / int(self.denominator)`: the attribute `numerator`, `int()` of it, the attribute
`denominator`, `int()` of it, in that order, an exception of any of the four ending the body there; then the quotient:
`ZeroDivisionError` for a denominator `0`, `0.0` with the sign of the quotient for a numerator `0`, `OverflowError` when the
exact quotient rounds past the largest double, though not when only the two ints do, and otherwise the double nearest to
the exact quotient. -/
def RationalFloatIs (f : {σ : Type} → NWorld σ → Ref → EM σ F64) : Prop :=
  ∀ (σ : Type) (W : NWorld σ) (self : Ref) (s : σ),
    Then (W.getattr self "numerator" s) (f W self s) fun a s1 =>
    IntThen W a s1 (f W self s) fun n s2 =>
    Then (W.getattr self "denominator" s2) (f W self s) fun b s3 =>
    IntThen W b s3 (f W self s) fun d s4 =>
      (d = 0 → f W self s = (.error (.zeroDivisionError "division by zero"), s4)) ∧
      (d ≠ 0 → n = 0 → f W self s = (.ok (F64.zero (decide (d < 0))), s4)) ∧
      (d ≠ 0 → n ≠ 0 →
        ((F64.ofRat ((n : Rat) / (d : Rat))).isInf = true →
          f W self s = (.error (.overflowError "integer division result too large for a float"), s4)) ∧
        ((F64.ofRat ((n : Rat) / (d : Rat))).isInf = false → f W self s = (.ok (F64.ofRat ((n : Rat) / (d : Rat))), s4)))

/-- The next step is `float(o)`: an exact `float` is its own value; then `__float__` is called, whose result must be a
`float`, one of a strict subclass with a `DeprecationWarning`; a type with only `__index__` gives that int, rounded or
`OverflowError`; an instance of a subclass of `float` without `__float__` its value; and anything else is text. -/
def FloatThen (W : NWorld σ) (o : Ref) (s : σ) (R : Py α × σ) (k : F64 → σ → Prop) : Prop :=
  (∀ x, W.kind o = .float x → k x s) ∧
  ((∀ x, W.kind o ≠ .float x) →
    (W.has o "__float__" s = true → Then (W.call o "__float__" [] s) R fun r s1 =>
      (∀ x, W.kind r = .float x → k x s1) ∧
      (∀ x, W.kind r = .floatSub x →
        Then (W.warn (subclassText "__float__" "float" (W.fullName o s1) (W.fullName r s1)) s1) R fun _ s2 => k x s2) ∧
      ((∀ x, W.kind r ≠ .float x ∧ W.kind r ≠ .floatSub x) →
        R = (.error (badResult "__float__" "a float" (W.fullName o s1) (W.fullName r s1)), s1))) ∧
    (W.has o "__float__" s = false →
      (W.has o "__index__" s = true → Then (indexOf W o s) R fun n s1 => Then (PyLong_AsDouble n, s1) R k) ∧
      (W.has o "__index__" s = false →
        (∀ x, W.kind o = .floatSub x → k x s) ∧
        ((∀ x, W.kind o ≠ .floatSub x) → Then (W.floatText o s) R k))))

/-- `f` returns `complex(float(self))`: every exception of `float(self)` is the outcome, and for the float `x` it is the
complex number `(x, 0.0)`, whatever `x` is, a nan, an infinity or `-0.0` too. -/
def RealComplexIs (f : {σ : Type} → NWorld σ → Ref → EM σ (F64 × F64)) : Prop :=
  ∀ (σ : Type) (W : NWorld σ) (self : Ref) (s : σ),
    FloatThen W self s (f W self s) fun x s1 => f W self s = (.ok (x, F64.zero false), s1)

/-! ### Proofs -/

theorem unary_then {W : NWorld σ} {m d : String} {o : Ref} {f : Ref → EM σ α} {s : σ} {R : Py α × σ}
    {k : Ref → σ → Prop} (hR : R = (unary W m d o >>= f) s) (h : ∀ r s1, R = f r s1 → k r s1) :
    UnaryThen W m d o s R k := by
  refine ⟨fun hn => ?_, fun hy => ?_⟩
  · rw [hR, bind_run]; simp only [unary, hn, Bool.false_eq_true, if_false]
  · have e : unary W m d o s = W.call o m [] s := by simp only [unary, hy, if_true]
    refine then_run (m := W.call o m []) (f := f) ?_ fun r s1 _ h' => h r s1 h'
    rw [hR, bind_run, bind_run, e]

theorem convInt_other {W : NWorld σ} {m : String} {o r : Ref} {s : σ} (h : ∀ n, W.kind r ≠ .int n ∧ W.kind r ≠ .intSub n) :
    convInt W m o r s = (.error (badResult m "an int" (W.fullName o s) (W.fullName r s)), s) := by
  unfold convInt
  cases hk : W.kind r with
  | int n => exact absurd hk (h n).1
  | intSub n => exact absurd hk (h n).2
  | _ => rfl

theorem convFloat_other {W : NWorld σ} {o r : Ref} {s : σ} (h : ∀ n, W.kind r ≠ .float n ∧ W.kind r ≠ .floatSub n) :
    convFloat W o r s = (.error (badResult "__float__" "a float" (W.fullName o s) (W.fullName r s)), s) := by
  unfold convFloat
  cases hk : W.kind r with
  | float n => exact absurd hk (h n).1
  | floatSub n => exact absurd hk (h n).2
  | _ => rfl

theorem intOf_ne {W : NWorld σ} {o : Ref} {s : σ} (h : ∀ n, W.kind o ≠ .int n) : intOf W o s =
    if W.has o "__int__" s then (do let r ← W.call o "__int__" []; convInt W "__int__" o r : EM σ Int) s
    else if W.has o "__index__" s then indexOf W o s
    else W.intText o s := by
  unfold intOf
  cases hk : W.kind o with
  | int n => exact absurd hk (h n)
  | _ => rfl

theorem indexOf_other {W : NWorld σ} {o : Ref} (h : ∀ n, W.kind o ≠ .int n) (h' : ∀ n, W.kind o ≠ .intSub n) :
    indexOf W o = (do let r ← W.call o "__index__" []; convInt W "__index__" o r) := by
  unfold indexOf
  cases hk : W.kind o with
  | int n => exact absurd hk (h n)
  | intSub n => exact absurd hk (h' n)
  | _ => rfl

theorem floatOf_ne {W : NWorld σ} {o : Ref} {s : σ} (h : ∀ x, W.kind o ≠ .float x) : floatOf W o s =
    if W.has o "__float__" s then (do let r ← W.call o "__float__" []; convFloat W o r : EM σ F64) s
    else if W.has o "__index__" s then (do let n ← indexOf W o; lift (PyLong_AsDouble n) : EM σ F64) s
    else match W.kind o with
      | .floatSub x => (.ok x, s)
      | _ => W.floatText o s := by
  unfold floatOf
  cases hk : W.kind o with
  | float n => exact absurd hk (h n)
  | _ => rfl

theorem conv_then {W : NWorld σ} {m : String} {o r : Ref} {f : Int → EM σ α} {s : σ} {R : Py α × σ}
    {k : Int → σ → Prop} (hR : R = (convInt W m o r >>= f) s) (h : ∀ n s1, R = f n s1 → k n s1) :
    ConvThen W m o r s R k := by
  subst hR
  refine ⟨fun n hn => h n s ?_, fun n hn => ?_, fun hn => ?_⟩
  · simp only [bind_run, convInt, hn]
  · refine then_run (f := fun _ => f n) ?_ fun _ s1 _ h' => h n s1 h'
    simp only [bind_run, convInt, hn, pure_run]
    rcases W.warn _ s with ⟨_ | _, _⟩ <;> rfl
  · rw [bind_run, convInt_other hn]

theorem int_then {W : NWorld σ} {o : Ref} {f : Int → EM σ α} {s : σ} {R : Py α × σ}
    {k : Int → σ → Prop} (hR : R = (intOf W o >>= f) s) (h : ∀ n s1, R = f n s1 → k n s1) : IntThen W o s R k := by
  refine ⟨fun n hn => h n s ?_, fun hn => ⟨fun hi => ?_, fun hi => ⟨fun hx => ⟨fun n hs => h n s ?_, fun hs => ?_⟩, fun hx => ?_⟩⟩⟩
  · rw [hR]; simp only [bind_run, intOf, hn]
  · have e : intOf W o s = (W.call o "__int__" [] >>= fun r => convInt W "__int__" o r) s := by
      rw [intOf_ne hn, hi]; rfl
    refine then_run (f := fun r => convInt W "__int__" o r >>= f) ?_ fun r s1 _ h' => conv_then h' h
    rw [hR, bind_run, e]; simp only [bind_run]
    rcases W.call o "__int__" [] s with ⟨_ | _, _⟩ <;> rfl
  · rw [hR]; simp only [bind_run, intOf, hs, hi, hx, indexOf, Bool.false_eq_true, if_false, if_true, pure_run]
  · have e : intOf W o s = (W.call o "__index__" [] >>= fun r => convInt W "__index__" o r) s := by
      rw [intOf_ne hn, hi, hx, indexOf_other hn hs]; rfl
    refine then_run (f := fun r => convInt W "__index__" o r >>= f) ?_ fun r s1 _ h' => conv_then h' h
    rw [hR, bind_run, e]; simp only [bind_run]
    rcases W.call o "__index__" [] s with ⟨_ | _, _⟩ <;> rfl
  · have e : intOf W o s = W.intText o s := by
      rw [intOf_ne hn, hi, hx]; rfl
    refine then_run (f := f) ?_ fun n s1 _ h' => h n s1 h'
    rw [hR, bind_run, bind_run, e]

theorem float_then {W : NWorld σ} {o : Ref} {f : F64 → EM σ α} {s : σ} {R : Py α × σ}
    {k : F64 → σ → Prop} (hR : R = (floatOf W o >>= f) s) (h : ∀ n s1, R = f n s1 → k n s1) : FloatThen W o s R k := by
  refine ⟨fun n hn => h n s ?_, fun hn => ⟨fun hi => ?_, fun hi => ⟨fun hx => ?_, fun hx => ⟨fun x hs => h x s ?_, fun hs => ?_⟩⟩⟩⟩
  · rw [hR]; simp only [bind_run, floatOf, hn]
  · have e : floatOf W o s = (W.call o "__float__" [] >>= fun r => convFloat W o r) s := by
      rw [floatOf_ne hn, hi]; rfl
    refine then_run (f := fun r => convFloat W o r >>= f) ?_ fun r s1 _ h' => ⟨fun x hx => h x s1 ?_, fun x hx => ?_, fun hx => ?_⟩
    · rw [hR, bind_run, e]; simp only [bind_run]
      rcases W.call o "__float__" [] s with ⟨_ | _, _⟩ <;> rfl
    · rw [h', bind_run]; simp only [convFloat, hx]
    · refine then_run (f := fun _ => f x) ?_ fun _ s2 _ h2 => h x s2 h2
      rw [h', bind_run]; simp only [convFloat, hx, bind_run, pure_run]
      rcases W.warn _ s1 with ⟨_ | _, _⟩ <;> rfl
    · rw [h', bind_run, convFloat_other hx]
  · have e : floatOf W o s = (indexOf W o >>= fun n => lift (PyLong_AsDouble n)) s := by
      rw [floatOf_ne hn, hi, hx]; rfl
    refine then_run (f := fun n => lift (PyLong_AsDouble n) >>= f) ?_ fun n s1 _ h' => ?_
    · rw [hR, bind_run, e]; simp only [bind_run]
      rcases indexOf W o s with ⟨_ | _, _⟩ <;> rfl
    · exact then_run (m := lift (PyLong_AsDouble n)) (f := f) h' fun x s2 _ h2 => h x s2 h2
  · rw [hR]; simp only [bind_run, floatOf, hs, hi, hx, Bool.false_eq_true, if_false]
  · have e : floatOf W o s = W.floatText o s := by
      rw [floatOf_ne hn, hi, hx]
      cases hk : W.kind o with
      | floatSub x => exact absurd hk (hs x)
      | _ => rfl
    refine then_run (f := f) ?_ fun n s1 _ h' => h n s1 h'
    rw [hR, bind_run, bind_run, e]

theorem bind_pure_run (m : EM σ α) (s : σ) : (m >>= fun a => pure a) s = m s := by
  rw [bind_run]; rcases m s with ⟨_ | _, _⟩ <;> rfl

theorem realReal_proven : PlusIs realReal := fun _ W self s =>
  unary_then (f := fun a => pure a) (bind_pure_run _ s).symm fun _ _ h => h
theorem realConjugate_proven : PlusIs realConjugate := fun _ W self s =>
  unary_then (f := fun a => pure a) (bind_pure_run _ s).symm fun _ _ h => h
theorem integralNumerator_proven : PlusIs integralNumerator := fun _ W self s =>
  unary_then (f := fun a => pure a) (bind_pure_run _ s).symm fun _ _ h => h
theorem complexSub_proven : SubIs complexSub := fun _ _ _ _ _ => unary_then rfl fun _ _ h => h
theorem complexRsub_proven : RsubIs complexRsub := fun _ _ _ _ _ => unary_then rfl fun _ _ h => h
theorem integralIndex_proven : IndexIs integralIndex := fun _ W self s =>
  int_then (f := fun a => pure a) (bind_pure_run _ s).symm fun _ _ h => h
theorem realComplex_proven : RealComplexIs realComplex := fun _ _ _ _ => float_then rfl fun _ _ h => h

theorem integralFloat_proven : IntegralFloatIs integralFloat := by
  intro σ W self s
  refine int_then rfl fun n s1 h => ⟨fun hi => ?_, fun hi => ?_⟩ <;>
    simp only [h, lift, PyLong_AsDouble, hi, Bool.false_eq_true, if_false, if_true]

theorem rationalFloat_proven : RationalFloatIs rationalFloat := by
  intro σ W self s
  refine then_run rfl fun a s1 _ h => int_then h fun n s2 h => then_run h fun b s3 _ h => int_then h fun d s4 h => ?_
  refine ⟨fun hd => ?_, fun hd hn => ?_, fun hd hn => ⟨fun hi => ?_, fun hi => ?_⟩⟩ <;>
    simp only [h, lift, LongObj.FloatConv.trueDivSpec, *, if_true, if_false, Bool.false_eq_true]

theorem neEnd_reflected (W : NWorld σ) (self r : Ref) (s1 : σ) :
    NeEnd W self r ((if r = W.notImplemented then pure (reflectedNe W self) else pure r : EM σ Ref) s1) s1 := by
  refine ⟨fun h => by rw [if_neg h]; rfl, fun h => ⟨fun n hn => ?_, fun hn => ?_⟩⟩
  · rw [if_pos h]
    rcases hn with hn | hn <;> simp only [reflectedNe, hn, pure_run, ne_comm]
  · rw [if_pos h]
    simp only [reflectedNe, pure_run]
    split
    · next n hk => exact absurd hk (hn n).1
    · next n hk => exact absurd hk (hn n).2
    · rfl

theorem complexBool_proven : BoolIs complexBool := by
  intro σ W self s
  refine ⟨fun hn => ?_, fun hn => ?_, ?_⟩
  · refine then_run (f := fun r => if r = W.notImplemented then pure (reflectedNe W self) else pure r) ?_
      fun r s1 _ h => by rw [h]; exact neEnd_reflected W self r s1
    simp only [complexBool, neZero, hn, if_true]
  · refine then_run (f := fun r => if r = W.notImplemented then pure (reflectedNe W self) else do
      let t ← W.truth r
      pure (W.bool (!t))) ?_ fun r s1 _ h => ⟨fun hr => ?_, fun hr => ?_⟩
    · simp only [complexBool, neZero, hn, Bool.false_eq_true, if_false, bind_run]
      rcases W.call self "__eq__" [W.zero] s with ⟨_ | r, s1⟩
      · rfl
      · dsimp only
        by_cases hr : r = W.notImplemented
        · simp only [hr, if_true, pure_run]
        · simp only [hr, if_false, bind_run]
          rcases W.truth r s1 with ⟨_ | t, _⟩
          · rfl
          · simp only [pure_run, W.bool_ni, if_false]
    · have := neEnd_reflected W self r s1
      rw [if_pos hr] at h this
      rw [h]; exact this
    · rw [if_neg hr] at h
      exact then_run h fun t s2 _ h => h
  · refine then_run rfl fun r s1 _ h => ⟨fun hr => ?_, fun hr hn => ?_, fun h1 h2 => ?_⟩
    · rw [h, if_pos hr]; rfl
    · rw [h, if_neg hn, if_pos hr]; rfl
    · rw [h, if_neg h1, if_neg h2]; rfl

/-- `Complex.__bool__`. -/
def ComplexBoolBody : Prop := BoolIs complexBool
theorem complexBoolBody_proven : ComplexBoolBody := complexBool_proven
/-- `Complex.__sub__`. -/
def ComplexSubBody : Prop := SubIs complexSub
theorem complexSubBody_proven : ComplexSubBody := complexSub_proven
/-- `Complex.__rsub__`. -/
def ComplexRsubBody : Prop := RsubIs complexRsub
theorem complexRsubBody_proven : ComplexRsubBody := complexRsub_proven
/-- `Real.__complex__`. -/
def RealComplexBody : Prop := RealComplexIs realComplex
theorem realComplexBody_proven : RealComplexBody := realComplex_proven
/-- `Real.real`. -/
def RealRealBody : Prop := PlusIs realReal
theorem realRealBody_proven : RealRealBody := realReal_proven
/-- `Real.conjugate`. -/
def RealConjugateBody : Prop := PlusIs realConjugate
theorem realConjugateBody_proven : RealConjugateBody := realConjugate_proven
/-- `Integral.numerator`. -/
def IntegralNumeratorBody : Prop := PlusIs integralNumerator
theorem integralNumeratorBody_proven : IntegralNumeratorBody := integralNumerator_proven
/-- `Rational.__float__`. -/
def RationalFloatBody : Prop := RationalFloatIs rationalFloat
theorem rationalFloatBody_proven : RationalFloatBody := rationalFloat_proven
/-- `Integral.__index__`. -/
def IntegralIndexBody : Prop := IndexIs integralIndex
theorem integralIndexBody_proven : IntegralIndexBody := integralIndex_proven
/-- `Integral.__float__`. -/
def IntegralFloatBody : Prop := IntegralFloatIs integralFloat
theorem integralFloatBody_proven : IntegralFloatBody := integralFloat_proven

end

end PyLean.CoreLibs.Misc.Numbers.Eff
