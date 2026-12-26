import PyLean.Fractions.ObjCmp
import PyLean.Fractions.Format
import PyLean.Fractions.CtorOne

/-!
More of `Lib/fractions.py` over the object model of `Obj.lean`: `Fraction.__new__` with every
form of argument, `as_integer_ratio`, `limit_denominator`, `__int__`, `__hash__`, `__eq__`,
`__pow__`, `_operator_fallbacks` and `__format__`.

Each function mirrors its body, with every answer of an operand the model does not compute
(an attribute, an operator, `bool()`) supplied by `Rt`, in the source's order, each able to
raise and to change the heap.

Scope, on top of `Obj.lean`'s:

* `__new__` allocates the instance before it looks at its arguments; the model does so when
  the slots are stored. No code run in between can reach the unfinished instance (short of
  `gc.get_objects()`), and the abstract-class refusal, which is visible, does come first.
* A tuple object other than a pair is not told apart as the argument of `%`.
* `self`'s two slots are exact ints for `__hash__`, `__format__` and the loop of
  `limit_denominator`; other slots (stored by `from_number` or `__new__` from a Rational whose
  `numerator` is not an int) are a model gap there.
* The `lru_cache` on `_hash_algorithm` is not modelled: for ints it returns what the body
  returns.
-/

namespace PyLean.Fractions

open PyLean

/-- The numerator and denominator of a matched string before the common tail,
fractions.py:258-278. -/
def strRatio (m : Groups) : Py (Int × Int) := do
  let mut numerator ← pyIntOfDigits (if m.num = [] then ['0'] else m.num)
  let mut denominator : Int := 1
  match m.denom with
  | some den => denominator ← pyIntOfDigits den
  | none =>
    if let some dec := m.decimal then
      if dec ≠ [] then
        let dec := dec.filter (· ≠ '_')
        let scale : Int := 10 ^ dec.length
        numerator := numerator * scale + (← pyIntOfDigits dec)
        denominator := denominator * scale
    if let some ex := m.exp then
      let e ← pyIntOfDigits ex
      if e ≥ 0 then numerator := numerator * 10 ^ e.toNat
      else denominator := denominator * 10 ^ (-e).toNat
  if m.neg then numerator := -numerator
  return (numerator, denominator)

end PyLean.Fractions

namespace PyLean.Fractions.Obj

open PyLean PyLean.Binary64

/-! ## Builtin answers -/

/-- `isinstance(x, str)`, with the text. -/
def strOf (rt : Rt) : Val → M (Option (List Char))
  | .str s => pure (some s)
  | .obj o => rt.strOf o
  | _ => pure none

/-- `isinstance(x, Fraction)`. -/
def isFraction (rt : Rt) : Val → M Bool
  | .frac _ => pure true
  | .obj o => rt.isFraction o
  | _ => pure false

/-- `isinstance(x, int)`. -/
def isIntTy (rt : Rt) : Val → M Bool
  | .int _ | .bool _ => pure true
  | .obj o => rt.isIntTy o
  | _ => pure false

/-- `isinstance(x, complex)`. -/
def isComplexTy (rt : Rt) : Val → M Bool
  | .complex _ _ => pure true
  | .obj o => rt.isComplexTy o
  | _ => pure false

/-- `isinstance(x, numbers.Real)`: `float` is registered, `Decimal` is not. -/
def isReal (rt : Rt) : Val → M Bool
  | .int _ | .bool _ | .frac _ | .float _ => pure true
  | .obj o => rt.isReal o
  | _ => pure false

/-- `isinstance(x, numbers.Complex)`. -/
def isComplexABC (rt : Rt) : Val → M Bool
  | .int _ | .bool _ | .frac _ | .float _ | .complex _ _ => pure true
  | .obj o => rt.isComplexABC o
  | _ => pure false

/-- `x.imag` for a `numbers.Complex`: `0.0` for a float, `0` for a Rational. -/
def imagOf (rt : Rt) : Val → M Val
  | .int _ | .bool _ | .frac _ => pure (.int 0)
  | .float _ => pure (.float (F64.zero false))
  | .complex _ im => pure (.float im)
  | .obj o => rt.imag o
  | _ => throw gapExc

/-- `x.real` for a `float`, a `complex` or an object. -/
def realOf (rt : Rt) : Val → M Val
  | .float x => pure (.float x)
  | .complex re _ => pure (.float re)
  | .obj o => rt.real o
  | _ => throw gapExc

/-- `float(x)`: a Fraction's is `numbers.Rational.__float__` (`floatF`). -/
def toFloatV (rt : Rt) : Val → M F64
  | .float x => pure x
  | .int n => liftPy (PyLong_AsDouble n)
  | .bool b => liftPy (PyLong_AsDouble (if b then 1 else 0))
  | .frac i => floatF rt i
  | v => rt.toFloat v

/-- `complex(x)`. -/
def toComplexV (rt : Rt) : Val → M Val
  | .complex re im => pure (.complex re im)
  | v => rt.toComplex v

/-- `'... %s ...' % v` with this one conversion: the text of `v`, except that a tuple is the
argument list, so a pair has one item too many once its first is converted
(Objects/unicode_format.c:1094-1101). -/
def pctV (rt : Rt) : Val → M (List Char)
  | .pair a _ => do
    let _ ← strV rt a
    throw (.typeError "not all arguments converted during string formatting (required 1, got 2)")
  | v => strV rt v

/-- `math.gcd(x, y)`. -/
def gcdV (rt : Rt) : Val → Val → M Val
  | .int a, .int b => pure (.int (Int.gcd a b))
  | x, y => rt.gcd x y

/-- `operator.index(x)`: an int (a bool too) is returned itself, a float has no `__index__`. -/
def indexV (rt : Rt) : Val → M Val
  | .int n => pure (.int n)
  | .bool b => pure (.bool b)
  | .float _ => throw (.typeError "'float' object cannot be interpreted as an integer")
  | v => rt.unary .index v

/-- `a, b = r` (`_PyEval_UnpackIterableStackRef`, Python/ceval.c:2357-2428). -/
def unpack2 : Seq → M (Val × Val)
  | .nonIter tn =>
    throw (.typeError (String.ofList ("cannot unpack non-iterable ".toList ++ tn ++ " object".toList)))
  | .items [a, b] _ => pure (a, b)
  | .items [] _ => throw (.valueError "not enough values to unpack (expected 2, got 0)")
  | .items [_] _ => throw (.valueError "not enough values to unpack (expected 2, got 1)")
  | .items l true => throw (.valueError s!"too many values to unpack (expected 2, got {l.length})")
  | .items _ false => throw (.valueError "too many values to unpack (expected 2)")

/-- `x.as_integer_ratio()` as the right-hand side of an unpacking assignment. The builtin
methods and `Fraction.as_integer_ratio` return 2-tuples. -/
def ratioSeqOf (rt : Rt) (D : DecTwin) : Val → M Seq
  | .obj o => rt.ratioSeq o
  | v => do
    match ← ratioOf rt D v with
    | .ok l => return .items l true
    | .error tn => return .nonIter tn

/-! ## `Fraction.__new__`, fractions.py:206-311 -/

/-- The two slot stores into the new instance of class `c`. -/
def mkF (c : Nat) (n d : Val) : M Val := do
  let w ← get
  set { w with fracs := w.fracs ++ [({ cls := c, num := n, den := d } : FObj)] }
  return .frac w.fracs.length

/-- The common tail, fractions.py:302-308, on any two objects. -/
def newTail (rt : Rt) (n d : Val) : M (Val × Val) := do
  if ← truthV rt (← eqV rt d (.int 0)) then
    let s ← pctV rt n
    throw (.zeroDivisionError (String.ofList ("Fraction(".toList ++ s ++ ", 0)".toList)))
  let g ← gcdV rt n d
  let g ← if ← truthV rt (← cmpV rt .lt d (.int 0)) then negV rt g else pure g
  let n ← ifloordivV rt n g
  let d ← ifloordivV rt d g
  return (n, d)

def bothRationalMsg : String := "both arguments should be Rational instances"

/-- `'Invalid literal for Fraction: %r' % numerator`, given the repr. -/
def invalidLiteralMsg (r : List Char) : String :=
  String.ofList ("Invalid literal for Fraction: ".toList ++ r)

/-- The string branch, fractions.py:252-278 then the tail; `v` is the object, `s` its text. -/
def newStr (rt : Rt) (c : Nat) (v : Val) (s : List Char) : M Val := do
  match matchRational s with
  | none =>
    let r ← reprV rt v
    throw (.valueError (invalidLiteralMsg r))
  | some m =>
    let (n, d) ← liftPy (strRatio m)
    let (n, d) ← newTail rt (.int n) (.int d)
    mkF c n d

/-- One argument, after the `as_integer_ratio` branch, fractions.py:252-287. -/
def newLate (rt : Rt) (c : Nat) (numerator : Val) : M Val := do
  match ← strOf rt numerator with
  | some s => newStr rt c numerator s
  | none =>
    if ← isRational rt numerator then
      let n ← numeratorOf rt numerator
      let d ← denominatorOf rt numerator
      mkF c n d
    else throw (.typeError ctorTypeErrorMsg)

/-- The two-argument branches after the exact-int test, fractions.py:292-300, then the tail. -/
def newPair (rt : Rt) (c : Nat) (numerator denominator : Val) : M Val := do
  let both ← do
    if ← isRational rt numerator then isRational rt denominator else pure false
  if both then
    let nn ← numeratorOf rt numerator
    let dd ← denominatorOf rt denominator
    let n ← mulV rt nn dd
    let dn ← numeratorOf rt denominator
    let nd ← denominatorOf rt numerator
    let d ← mulV rt dn nd
    let (n, d) ← newTail rt n d
    mkF c n d
  else throw (.typeError bothRationalMsg)

/-- `Fraction.__new__(cls, numerator=0, denominator=None)`, fractions.py:206-311. -/
def newF (rt : Rt) (D : DecTwin) (c : Nat) (numerator : Val := .int 0) (denominator : Val := .none) :
    M Val := do
  let ci := rt.cls c
  if ci.abstract ≠ [] then throw (.typeError (abstractMsg ci.name ci.abstract))
  if denominator = .none then
    if let .int n := numerator then return ← mkF c (.int n) (.int 1)
    let takes ← do
      if (← floatOf rt numerator).isSome then pure true
      else if ← isType rt numerator then pure false
      else hasRatio rt numerator
    if takes then
      let (n, d) ← unpack2 (← ratioSeqOf rt D numerator)
      return ← mkF c n d
    newLate rt c numerator
  else
    match numerator, denominator with
    | .int n, .int d =>
      let (n, d) ← newTail rt (.int n) (.int d)
      mkF c n d
    | _, _ => newPair rt c numerator denominator

/-! ## `as_integer_ratio`, fractions.py:377-382, and `__hash__`, :996-998 -/

def asIntegerRatioF (i : Nat) : M Val := do
  let s ← getF i
  return .pair s.num s.den

/-- `_hash_algorithm(self._numerator, self._denominator)`. -/
def hashF (i : Nat) : M Val := do
  let s ← getF i
  match s.num, s.den with
  | .int n, .int d => return .int (hashAlgorithm n d)
  | _, _ => throw gapExc

/-! ## `__int__`, fractions.py:947-952 -/

/-- `a.__int__(_index)`: the slots are read again for each expression. `_index` defaults to
`operator.index` (`indexV`). -/
def intF (rt : Rt) (i : Nat) (_index : Val → M Val := indexV rt) : M Val := do
  if ← truthV rt (← cmpV rt .lt (← getF i).num (.int 0)) then
    let n ← negV rt (← getF i).num
    let q ← floordivV rt n (← getF i).den
    _index (← negV rt q)
  else
    let s ← getF i
    _index (← floordivV rt s.num s.den)

/-! ## `limit_denominator`, fractions.py:384-439 -/

/-- The loop, fractions.py:423-429, with `q2 > max_denominator` asked of the bound. `d` gets
closer to zero in every round, so `|d| + 1` rounds are enough. -/
def ldLoopV (rt : Rt) (m : Val) : Nat → Int × Int × Int × Int × Int × Int →
    M (Int × Int × Int × Int × Int × Int)
  | 0, _ => throw .modelFuel
  | fuel + 1, (p0, q0, p1, q1, n, d) => do
    if d = 0 then throw (.zeroDivisionError intDivZeroMsg)
    let a := pyDiv n d
    let q2 := q0 + a * q1
    if ← truthV rt (← cmpV rt .gt (.int q2) m) then return (p0, q0, p1, q1, n, d)
    ldLoopV rt m fuel (p1, q1, p0 + a * p1, q2, d, n - a * d)

/-- fractions.py:430-439, after the loop. -/
def ldPick (rt : Rt) (i : Nat) (m : Val) (st : Int × Int × Int × Int × Int × Int) : M Val := do
  let (p0, q0, p1, q1, _, d) := st
  let k ← floordivV rt (← subV rt m (.int q0)) (.int q1)
  let t ← addV rt (.int q0) (← mulV rt k (.int q1))
  let l ← mulV rt (.int (2 * d)) t
  if ← truthV rt (← cmpV rt .le l (← getF i).den) then
    fromCoprimeInts rt 0 (.int p1) (.int q1)
  else
    let a ← addV rt (.int p0) (← mulV rt k (.int p1))
    let b ← addV rt (.int q0) (← mulV rt k (.int q1))
    fromCoprimeInts rt 0 a b

def limitMsg : String := "max_denominator should be at least 1"

/-- `self.limit_denominator(max_denominator=1000000)`, fractions.py:384-439. -/
def limitF (rt : Rt) (D : DecTwin) (i : Nat) (m : Val := .int 1000000) : M Val := do
  if ← truthV rt (← cmpV rt .lt m (.int 1)) then throw (.valueError limitMsg)
  if ← truthV rt (← cmpV rt .le (← getF i).den m) then return ← newF rt D 0 (.frac i)
  let s ← getF i
  match s.num, s.den with
  | .int n, .int d =>
    let st ← ldLoopV rt m (d.natAbs + 1) (0, 1, 1, 0, n, d)
    ldPick rt i m st
  | _, _ => throw gapExc

/-! ## `__eq__`, fractions.py:1000-1019 -/

/-- `a._numerator == b.numerator and a._denominator == b.denominator`, fractions.py:1005-1006:
the first `==` result when it is false, else the second. -/
def eqRat (rt : Rt) (a : Nat) (b : Val) : M Val := do
  let n := (← getF a).num
  let bn ← numeratorOf rt b
  let r ← eqV rt n bn
  if ← truthV rt r then
    let d := (← getF a).den
    let bd ← denominatorOf rt b
    eqV rt d bd
  else return r

/-- `a == F` for `F = a.from_float(b)`, fractions.py:1015: `F` has `a`'s class, so
`do_richcompare` (Objects/object.c:1048-1094) calls `Fraction.__eq__` on it, then the reflected
one, then compares identities. -/
def eqSelf (rt : Rt) (a : Nat) (f : Val) : M Val := do
  let ac := (← getF a).cls
  match f with
  | .frac j =>
    let fc := (← getF j).cls
    if fc = ac then
      let r ← eqRat rt a f
      if r ≠ .notImpl then return r
      let r ← eqRat rt j (.frac a)
      if r ≠ .notImpl then return r
      return .bool (a == j)
    else rt.binary .eq (.frac a) f
  | _ => rt.binary .eq (.frac a) f

/-- `a.__eq__(b)`, fractions.py:1000-1019. -/
def eqF (rt : Rt) (a : Nat) (b : Val) : M Val := do
  if let .int m := b then
    let r ← eqV rt (← getF a).num (.int m)
    if ← truthV rt r then return ← eqV rt (← getF a).den (.int 1)
    else return r
  if ← isRational rt b then return ← eqRat rt a b
  let b ← do
    if ← isComplexABC rt b then
      if ← truthV rt (← eqV rt (← imagOf rt b) (.int 0)) then realOf rt b else pure b
    else pure b
  match ← floatOf rt b with
  | some x =>
    if x.isNaN || x.isInf then eqV rt (.float (F64.zero false)) b
    else
      let f ← fromFloat rt (← getF a).cls b
      eqSelf rt a f
  | none => return .notImpl

/-! ## `__pow__`, fractions.py:885-917 -/

/-- fractions.py:897-909, for a Rational exponent whose denominator is 1. -/
def powInt (rt : Rt) (a : Nat) (power : Val) : M Val := do
  if ← truthV rt (← geV rt power (.int 0)) then
    let n ← powV rt (← getF a).num power
    let d ← powV rt (← getF a).den power
    fromCoprimeInts rt 0 n d
  else if ← truthV rt (← cmpV rt .gt (← getF a).num (.int 0)) then
    let ad := (← getF a).den
    let n ← powV rt ad (← negV rt power)
    let an := (← getF a).num
    let d ← powV rt an (← negV rt power)
    fromCoprimeInts rt 0 n d
  else if ← truthV rt (← eqV rt (← getF a).num (.int 0)) then
    let ad := (← getF a).den
    let x ← powV rt ad (← negV rt power)
    let s ← pctV rt x
    throw (.zeroDivisionError (String.ofList ("Fraction(".toList ++ s ++ ", 0)".toList)))
  else
    let ad ← negV rt (← getF a).den
    let n ← powV rt ad (← negV rt power)
    let an ← negV rt (← getF a).num
    let d ← powV rt an (← negV rt power)
    fromCoprimeInts rt 0 n d

/-- `a.__pow__(b, modulo=None)`, fractions.py:885-917. `float ** float` and `float ** complex`
are the operators of those types (`Rt.binary`). -/
def powF (rt : Rt) (a : Nat) (b : Val) (modulo : Val := .none) : M Val := do
  if modulo ≠ .none then return .notImpl
  if ← isRational rt b then
    if ← truthV rt (← eqV rt (← denominatorOf rt b) (.int 1)) then
      let power ← numeratorOf rt b
      powInt rt a power
    else
      let x ← floatF rt a
      let y ← toFloatV rt b
      rt.binary .pow (.float x) (.float y)
  else
    let fc ← do
      if (← floatOf rt b).isSome then pure true else isComplexTy rt b
    if fc then
      let x ← floatF rt a
      rt.binary .pow (.float x) b
    else return .notImpl

/-! ## `_operator_fallbacks`, fractions.py:616-724 -/

/-- A function object: `__name__`, `__doc__` and what a call does. -/
structure Fn where
  name : List Char
  doc : List Char
  call : Val → Val → M Val

/-- `_operator_fallbacks(monomorphic_operator, fallback_operator, handle_complex=True)`:
`(forward, reverse)`. In `reverse(b, a)` the receiver comes first. -/
def operatorFallbacks (rt : Rt) (D : DecTwin) (mono fallback : Fn) (handleComplex : Bool := true) :
    Fn × Fn :=
  let forward : Val → Val → M Val := fun a b => do
    if ← isFraction rt b then mono.call a b
    else if ← isIntTy rt b then
      let b ← newF rt D 0 b
      mono.call a b
    else if (← floatOf rt b).isSome then
      let x ← toFloatV rt a
      fallback.call (.float x) b
    else
      let cplx ← if handleComplex then isComplexTy rt b else pure false
      if cplx then
        let x ← toFloatV rt a
        fallback.call (.float x) b
      else return .notImpl
  let reverse : Val → Val → M Val := fun b a => do
    if ← isRational rt a then
      let a ← newF rt D 0 a
      mono.call a b
    else if ← isReal rt a then
      let x ← toFloatV rt a
      let y ← toFloatV rt b
      fallback.call (.float x) (.float y)
    else
      let cplx ← if handleComplex then isComplexABC rt a else pure false
      if cplx then
        let x ← toComplexV rt a
        let y ← toFloatV rt b
        fallback.call x (.float y)
      else return .notImpl
  (⟨"__".toList ++ fallback.name ++ "__".toList, mono.doc, forward⟩,
   ⟨"__r".toList ++ fallback.name ++ "__".toList, mono.doc, reverse⟩)

/-- `_add`, `_sub`, `_mul`, `_div` on two Fractions with int slots (`Model.lean`'s functions),
a new `Fraction`. -/
def monoF (rt : Rt) (doc : List Char) (f : Frac → Frac → Py Frac) : Fn where
  name := []
  doc := doc
  call a b := do
    match a, b with
    | .frac i, .frac j =>
      let s ← getF i
      let t ← getF j
      match s.num, s.den, t.num, t.den with
      | .int na, .int da, .int nb, .int db =>
        let r ← liftPy (f ⟨na, da⟩ ⟨nb, db⟩)
        fromCoprimeInts rt 0 (.int r.num) (.int r.den)
      | _, _, _, _ => throw gapExc
    | _, _ => throw gapExc

/-! ## `__format__`, fractions.py:599-614 -/

/-- `f"Invalid format specifier {format_spec!r} for object of type {type(self).__name__!r}"`,
given the two reprs. -/
def invalidSpecMsg (r t : List Char) : String :=
  String.ofList ("Invalid format specifier ".toList ++ r ++ " for object of type ".toList ++ t)

/-- `self.__format__(format_spec)`; `warm` is `repeatMsg`'s. -/
def formatF (rt : Rt) (i : Nat) (spec : List Char) (warm : Bool := false) : M (List Char) := do
  let onSlots (f : Frac → Py (List Char)) : M (List Char) := do
    let s ← getF i
    match s.num, s.den with
    | .int n, .int d => liftPy (f ⟨n, d⟩)
    | _, _ => throw gapExc
  let refuse : M (List Char) := do
    let r ← rt.repr (.str spec)
    let t ← rt.repr (.str (rt.cls (← getF i).cls).name)
    throw (.valueError (invalidSpecMsg r t))
  match matchGeneral spec with
  | some m => onSlots (formatGeneral · m warm)
  | none =>
    match matchFloat spec with
    | some m => if m.align.isNone || !m.zeropad then onSlots (formatFloat · m warm) else refuse
    | none => refuse

end PyLean.Fractions.Obj
