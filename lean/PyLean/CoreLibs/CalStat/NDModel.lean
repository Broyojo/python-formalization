import PyLean.CoreLibs.CalStat.Dist

/-!
# `NormalDist` methods with operand dispatch, Lib/statistics.py:1229-1443

`Dist.lean` models the methods on a `NormalDist` whose slots hold floats. This file adds what the
bodies do with their *other* operand and with `type(self)`:

* the binary operators take either a `NormalDist` instance (of any subclass, known by its type
  name) or any other value, as `isinstance(x2, NormalDist)` splits them, and the arithmetic of a
  float slot with an `int`, `float`, `Fraction`, `Decimal`, `str` or other value;
* every result is built by `NormalDist(...)` itself, never `type(self)(...)`, so it is a plain
  `NormalDist` whatever the class of the operands;
* `quantiles` calls `self.inv_cdf`, and `overlap` reads `X.variance` and calls `Y.cdf`, through
  `type(self)`, so a subclass that overrides them changes the result: those methods are parameters.

Scope (stated): the slots hold floats, as `__init__` stores them; an instance whose slots were set to
other objects by `__setstate__` is not modelled here. A value of another class (`Val.other`) defines
no arithmetic with floats.
-/

namespace PyLean.CoreLibs.CalStat

open PyLean

/-- An instance as the methods see it: `type(self).__name__` and the two float slots. -/
structure NDObj where
  cls : String
  d : ND
  deriving DecidableEq, Inhabited, Repr

/-- The second operand of a `NormalDist` operator: an instance of `NormalDist` or of a subclass, or
any other value. -/
inductive NDArg where
  | nd (Y : NDObj)
  | val (v : Val)
  deriving Inhabited, Repr

/-- `NormalDist(mu, sigma)`: the base class, whatever the operands were. -/
def ndNew (mu sigma : Val) : Py NDObj := do
  return ⟨"NormalDist", ← ND.mk' mu sigma⟩

/-- The float that a Python number becomes when it meets a float in `+ - * /`: `float.__add__` and
friends convert an `int` with `PyLong_AsDouble`, and `Fraction._operator_fallbacks` turns a
`Fraction` into `float(Fraction)`; any other operand makes the operator raise `TypeError`. -/
def mixF : Val → Option (Py Flt)
  | .int i => some (intToFlt i)
  | .flt y => some (.ok y)
  | .frac q => some (ratToFlt q)
  | _ => none

/-- `a <= b` against a float `b`, with the exact `TypeError` text of the `<=` operator. -/
def vleFlt (a : Val) (b : Flt) : Py Bool :=
  match a with
  | .dec .nan => .error (cmpNanErr false)
  | .dec .snan => .error (cmpNanErr true)
  | .str _ | .none | .other _ | .abc _ _ =>
    .error (.typeError s!"'<=' not supported between instances of '{a.tpName 100}' and 'float'")
  | a => .ok (vle a (.flt b))

/-- `x1._mu * x2` for a non-instance `x2`: `float * str` is the sequence-repeat error. -/
def fltMulVal (m : Flt) (x : Val) : Py Flt :=
  match x with
  | .str _ => .error (.typeError "can't multiply sequence by non-int of type 'float'")
  | _ => do
    match ← vmul (.flt m) x with
    | .flt r => return r
    | v => toFloat v

/-- `NormalDist.__add__`, statistics.py:1372-1384 (also `__radd__`, :1424). -/
def ndAdd (X : NDObj) : NDArg → Py NDObj
  | .nd Y => ndNew (.flt (Flt.add X.d.mu Y.d.mu)) (.flt (hypot X.d.sigma Y.d.sigma))
  | .val c => do ndNew (← vadd (.flt X.d.mu) c) (.flt X.d.sigma)

/-- `NormalDist.__sub__`, statistics.py:1386-1398. -/
def ndSub (X : NDObj) : NDArg → Py NDObj
  | .nd Y => ndNew (.flt (Flt.sub X.d.mu Y.d.mu)) (.flt (hypot X.d.sigma Y.d.sigma))
  | .val c => do ndNew (← vsub (.flt X.d.mu) c) (.flt X.d.sigma)

/-- `NormalDist.__mul__`, statistics.py:1400-1406 (also `__rmul__`, :1430). With an instance `x2`,
`x1._mu * x2` is `float.__mul__` returning `NotImplemented` and then `x2.__rmul__(x1._mu)`, which is
`x2.__mul__(x1._mu)`, a new `NormalDist`; then `fabs(x2)` raises `TypeError` from
`PyFloat_AsDouble` (Objects/floatobject.c:273-274, "must be real number, not %.50s": `tp_name` cut
to 50 UTF-8 bytes, `Binary64.tpCut`). -/
def ndMul (X : NDObj) : NDArg → Py NDObj
  | .nd Y => do
    let _ ← ndNew (.flt (Flt.mul Y.d.mu X.d.mu)) (.flt (Flt.mul Y.d.sigma (Flt.abs X.d.mu)))
    throw (.typeError s!"must be real number, not {Binary64.tpCut 50 Y.cls}")
  | .val c => do
    let m ← fltMulVal X.d.mu c
    let f ← mathFabs c
    ndNew (.flt m) (.flt (Flt.mul X.d.sigma f))

/-- `NormalDist.__truediv__`, statistics.py:1408-1414. With an instance `x2`, `x1._mu / x2` finds no
`__rtruediv__` and raises `binop_type_error` (Objects/abstract.c:998-1008, `'%.100s'`: `tp_name` cut
to 100 UTF-8 bytes). -/
def ndDiv (X : NDObj) : NDArg → Py NDObj
  | .nd Y => .error (.typeError s!"unsupported operand type(s) for /: 'float' and '{Binary64.tpCut 100 Y.cls}'")
  | .val c => do
    let m ← vdiv (.flt X.d.mu) c
    let f ← mathFabs c
    ndNew m (.flt (← fltDiv X.d.sigma f))

/-- `NormalDist.cdf`, statistics.py:1267-1271, with the exact `TypeError` text of `float - x`. -/
def ndCdf (L : Libm) (X : ND) (x : Val) : Py Flt := do
  if !X.sigma.truthy then throw (statErr "cdf() not defined when sigma is zero")
  let top ← vsub (.flt X.mu) x
  let a ← vdiv top (.flt (Flt.mul X.sigma sqrt2))
  return Flt.mul Flt.half (mathErfc L (← asDouble a))

/-- `NormalDist.zscore`, statistics.py:1332-1341. -/
def ndZscore (X : ND) (x : Val) : Py Flt := do
  if !X.sigma.truthy then throw (statErr "zscore() not defined when sigma is zero")
  let r ← vdiv (← vsub x (.flt X.mu)) (.flt X.sigma)
  toFloat r

/-- `NormalDist.inv_cdf`, statistics.py:1273-1285: the comparisons with their exact messages, then
the C `_normal_dist_inv_cdf`, whose `double` argument converter is `float(p)` for the numbers that
pass the range check. -/
def ndInvCdf (L : Libm) (X : ND) (p : Val) : Py Flt := do
  if (← vleFlt p Flt.pz) || (vle (.flt Flt.one) p) then
    throw (statErr "p must be in the range 0.0 < p < 1.0")
  normalDistInvCdf L (← toFloat p) X.mu X.sigma

/-- `range(1, n)` for a value `n`: `range` takes integers only. -/
def rangeFrom1 (n : Val) : Py (List Int) :=
  match n with
  | .int k => .ok (rangeI 1 k)
  | v => .error (.typeError s!"'{v.tpName 200}' object cannot be interpreted as an integer")

/-- `NormalDist.quantiles`, statistics.py:1287-1296: `invCdf` is `self.inv_cdf`, looked up on
`type(self)`, so a subclass may override it and return anything. -/
def ndQuantiles {α : Type} (invCdf : Val → Py α) (n : Val) : Py (List α) := do
  let n' ← match n with | .int k => pure k | _ => pure 0
  (← rangeFrom1 n).mapM (fun i => do invCdf (.flt (← intTrueDiv i n')))

/-- What `overlap` reads from an instance through `type(self)`: the slots, the `variance` property and
the bound `cdf`. -/
structure NDView where
  d : ND
  variance : Py Flt
  cdf : Flt → Py Flt

/-- The view of a `NormalDist` that does not override `variance` or `cdf`. -/
def NDView.base (L : Libm) (X : ND) : NDView :=
  ⟨X, .ok X.variance, fun x => ndCdf L X (.flt x)⟩

/-- The other operand of `overlap`: an instance, and whether its `_sigma` and `_mu` are the very
objects in `self`'s slots (`float(x)` of an exact float returns `x` itself, so two instances built
from one NaN share it). -/
structure NDOvArg where
  B : NDView
  sameSigma : Bool
  sameMu : Bool

/-- `NormalDist.overlap`, statistics.py:1298-1330. `(Y._sigma, Y._mu) < (X._sigma, X._mu)` is the
tuple comparison (Objects/tupleobject.c `tuple_richcompare`): the first index whose items are not
equal under `PyObject_RichCompareBool(.., Py_EQ)`, whose identity shortcut makes a shared object
(a shared NaN included) equal, decides by `<`; if both pairs are equal the tuples are equal and the
answer is `False`. -/
def ndOverlap (L : Libm) (A : NDView) : Option NDOvArg → Py Flt
  | none => .error (.typeError "Expected another NormalDist instance")
  | some ⟨B, sameS, sameM⟩ => do
    let swap := if sameS || Flt.eq B.d.sigma A.d.sigma then
        (if sameM || Flt.eq B.d.mu A.d.mu then false else Flt.lt B.d.mu A.d.mu)
      else Flt.lt B.d.sigma A.d.sigma
    let (X, Y) := if swap then (B, A) else (A, B)
    let xv ← X.variance
    let yv ← Y.variance
    if !xv.truthy || !yv.truthy then throw (statErr "overlap() not defined when sigma is zero")
    let dv := Flt.sub yv xv
    let dm := Flt.abs (Flt.sub Y.d.mu X.d.mu)
    if !dv.truthy then
      return mathErfc L (← fltDiv dm (Flt.mul (Flt.mul Flt.two X.d.sigma) sqrt2))
    let a := Flt.sub (Flt.mul X.d.mu yv) (Flt.mul Y.d.mu xv)
    let lg ← mathLogF L (← fltDiv yv xv)
    let b := Flt.mul (Flt.mul X.d.sigma Y.d.sigma)
      (← mathSqrt (Flt.add (Flt.mul dm dm) (Flt.mul dv lg)))
    let x1 ← fltDiv (Flt.add a b) dv
    let x2 ← fltDiv (Flt.sub a b) dv
    let c1 ← Y.cdf x1
    let c2 ← X.cdf x1
    let c3 ← Y.cdf x2
    let c4 ← X.cdf x2
    return Flt.sub Flt.one (Flt.add (Flt.abs (Flt.sub c1 c2)) (Flt.abs (Flt.sub c3 c4)))

/-- `NormalDist.samples(n, seed=...)`, statistics.py:1251-1257: `rnd k` is the `k`-th value of
`rnd()` (`random.random` or `random.Random(seed).random`), drawn before the `k`-th call of the C
`_normal_dist_inv_cdf`; `repeat(None, n)` takes an integer, and a negative one repeats nothing. -/
def ndSamples (L : Libm) (X : ND) (n : Val) (rnd : Nat → Flt) : Py (List Flt) :=
  match n with
  | .int k => (List.range k.toNat).mapM (fun i => normalDistInvCdf L (rnd i) X.mu X.sigma)
  | v => .error (.typeError s!"'{v.tpName 200}' object cannot be interpreted as an integer")

/-- `NormalDist.__repr__`, statistics.py:1442-1443. -/
def ndRepr (X : NDObj) : String := ND.repr X.cls X.d

end PyLean.CoreLibs.CalStat
