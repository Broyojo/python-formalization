import PyLean.CoreLibs.CalStat.Flt
import PyLean.ListSort.Model
import PyLean.Binary64.Dtoa

/-!
The numeric tower `statistics.py` works over, as data.

* `Val`: the payload of a Python value: an int (also `bool` and int subclasses), a `Fraction`
  (`Rat`, which is canonical like `Fraction`), a `float` (`Flt`), a `Decimal` (`Dec`), or something
  non-numeric.
* `Cls`: a class, modelled by the names of its MRO; `is` compares names and `issubclass` looks in
  the MRO. A user-defined numeric subclass is just another `Cls`. An `IntEnum`-like class
  has `members`: its constructor only accepts those values.
* `PyN`: a value with its class.

`Decimal` is modelled at the level of values with the default context (28 digits,
`ROUND_HALF_EVEN`): the result of an operation is the exact result rounded once, which is what
libmpdec guarantees for `+ - * /` and `sqrt`. Exponent bookkeeping (`Decimal('1.0')` vs
`Decimal('1.00')`), the sign of zero, and `Emax` are not modelled; the difftest compares Decimals by
value and stays far from `Emax`.
-/

namespace PyLean.CoreLibs.CalStat

open PyLean

/-! ## Decimal -/

inductive Dec where
  | nan
  | snan
  | inf (neg : Bool)
  | fin (q : Rat)
  deriving DecidableEq, Inhabited, Repr

/-- Round `|q|`, non-zero, to 28 significant digits, half-even. -/
def decRoundAbs (a : Rat) : Rat :=
  let ex := decExp a - 27
  let scaled := a / pow10 ex
  let m := natFloor scaled
  let frac := scaled - (m : Rat)
  let half := mkRat 1 2
  let m' := if frac > half ∨ (frac = half ∧ m % 2 = 1) then m + 1 else m
  (m' : Rat) * pow10 ex

def decRound (q : Rat) : Rat :=
  if q = 0 then 0
  else if q < 0 then -(decRoundAbs (-q)) else decRoundAbs q

/-! ### The two implementations of `decimal`

CPython 3.15.2 ships two: the C `_decimal` (Modules/_decimal, what a standard build imports) and
the pure-Python `Lib/_pydecimal.py` (what `import decimal` falls back to when `_decimal` was not
built). Values and the order of checks agree; what they say differs. The model raises one
*canonical* exception that carries what both need, and `DecImpl.exc I` (below, after the
arithmetic) is what implementation `I` shows:

* a signal (`InvalidOperation`, `DivisionByZero`) carries `_pydecimal`'s explanation, the second
  argument of `context._raise_error` (`decInvalid`); `_decimal` prints the list of signal classes
  instead (`"[<class 'decimal.InvalidOperation'>]"`, `DivisionUndefined` for `0 / 0`);
* a type name in a C-level message is the type's `tp_name`: `'decimal.Decimal'` for `_decimal`'s
  static type, `'Decimal'` for `_pydecimal`'s heap class (`Val.tyName` is the `_decimal` one);
* `float(Decimal('sNaN'))`: "cannot convert signaling NaN to float" (Modules/_decimal/_decimal.c
  `PyDec_AsFloat`) against "Cannot convert signaling NaN to float" (Lib/_pydecimal.py:1666). -/

/-- Which `decimal` the interpreter imported. -/
inductive DecImpl where
  /-- Modules/_decimal (libmpdec). -/
  | c
  /-- Lib/_pydecimal.py. -/
  | py
  deriving DecidableEq, Inhabited, Repr

/-- A raised `InvalidOperation` (or a condition `_pydecimal` maps to it), with `_pydecimal`'s
explanation `expl`. -/
def decInvalid (expl : String) : PyExc := .named "InvalidOperation" ("~" ++ expl)

/-- `_check_nans`, Lib/_pydecimal.py:790-820: a signalling NaN operand. -/
def invalidOp : PyExc := decInvalid "sNaN"

/-- `_compare_check_nans`, Lib/_pydecimal.py:822-853: `<`, `<=`, `>`, `>=` with a NaN operand; a
signalling NaN on either side takes precedence. -/
def cmpNanErr (anySnan : Bool) : PyExc :=
  decInvalid (if anySnan then "comparison involving sNaN" else "comparison involving NaN")

def Dec.isFinite : Dec → Bool
  | .fin _ => true
  | _ => false

def Dec.add : Dec → Dec → Py Dec
  | .snan, _ | _, .snan => .error invalidOp
  | .nan, _ | _, .nan => .ok .nan
  | .inf a, .inf b => if a = b then .ok (.inf a) else .error (decInvalid "-INF + INF")
  | .inf a, _ | _, .inf a => .ok (.inf a)
  | .fin a, .fin b => .ok (.fin (decRound (a + b)))

def Dec.neg : Dec → Dec
  | .inf a => .inf (!a)
  | .fin q => .fin (-q)
  | d => d

def Dec.sub (x y : Dec) : Py Dec :=
  match y with
  | .snan => .error invalidOp
  | _ => Dec.add x (Dec.neg y)

/-- `self * other` (Lib/_pydecimal.py `__mul__`): the explanation names which operand is the
infinity. `int * Decimal` reaches it as `Decimal.__rmul__`, `self` the Decimal (`ArithOp.onDecR`). -/
def Dec.mul : Dec → Dec → Py Dec
  | .snan, _ | _, .snan => .error invalidOp
  | .nan, _ | _, .nan => .ok .nan
  | .inf a, .inf b => .ok (.inf (a != b))
  | .inf a, .fin q =>
    if q = 0 then .error (decInvalid "(+-)INF * 0") else .ok (.inf (a != decide (q < 0)))
  | .fin q, .inf a =>
    if q = 0 then .error (decInvalid "0 * (+-)INF") else .ok (.inf (a != decide (q < 0)))
  | .fin a, .fin b => .ok (.fin (decRound (a * b)))

def Dec.div : Dec → Dec → Py Dec
  | .snan, _ | _, .snan => .error invalidOp
  | .nan, _ | _, .nan => .ok .nan
  | .inf _, .inf _ => .error (decInvalid "(+-)INF/(+-)INF")
  | .inf a, .fin q => .ok (.inf (a != decide (q < 0)))
  | .fin _, .inf _ => .ok (.fin 0)
  | .fin a, .fin b =>
    if b = 0 then
      if a = 0 then .error (decInvalid "0 / 0")
      else .error (.named "DivisionByZero" "~x / 0")
    else .ok (.fin (decRound (a / b)))

/-- The exponent of the last of the 28 digits of `|q|`. -/
def decUlpExp (a : Rat) : Int := decExp a - 27

/-- `Decimal.sqrt` of a non-negative finite value: the exact root rounded half-even to 28 digits.
The integer root of `q * 100**p`, with a sticky digit, carries more than 30 digits. -/
def decSqrtFin (q : Rat) : Rat :=
  if q = 0 then 0
  else
    let e := decExp q
    let p : Int := 34 - e / 2
    let scaled : Rat := q * pow10 (2 * p)
    let fl := natFloor scaled
    let r := match MathInt.isqrt fl with
      | .ok r => r
      | .error _ => 0
    let exact := decide ((r * r : Nat) = fl) && decide (scaled.den = 1)
    let v : Rat := ((if exact then r else r * 10 + 1 : Nat) : Rat) *
      pow10 (if exact then -p else -p - 1)
    decRound v

/-- `Decimal.next_plus()` of a finite value with at most 28 digits. -/
def decNextPlus (q : Rat) : Rat :=
  if q = 0 then pow10 (-1000026)
  else if q > 0 then q + pow10 (decUlpExp q)
  else
    let a := -q
    let u := decUlpExp a
    -- moving towards zero from a power of ten uses the finer spacing below it
    if a = pow10 (u + 27) then -(a - pow10 (u - 1)) else -(a - pow10 u)

/-- `Decimal.next_minus()`, the mirror image of `next_plus`. -/
def decNextMinus (q : Rat) : Rat := -(decNextPlus (-q))

/-! ## Classes -/

structure Cls where
  name : String
  /-- Names of the class and its bases, `object` left out. -/
  mro : List String
  /-- `Some members` for an enum: the constructor takes these values only. -/
  members : Option (List Int) := none
  deriving DecidableEq, Inhabited, Repr

def clsInt : Cls := ⟨"int", ["int"], none⟩
def clsBool : Cls := ⟨"bool", ["bool", "int"], none⟩
def clsFloat : Cls := ⟨"float", ["float"], none⟩
def clsFraction : Cls := ⟨"Fraction", ["Fraction"], none⟩
def clsDecimal : Cls := ⟨"Decimal", ["Decimal"], none⟩

/-- `T is S`. -/
def Cls.same (T S : Cls) : Bool := T.name == S.name

/-- `issubclass(S, T)`. -/
def isSubclass (S T : Cls) : Bool := S.mro.contains T.name

/-! ## Values -/

inductive Val where
  | int (i : Int)
  | flt (x : Flt)
  | frac (q : Rat)
  | dec (d : Dec)
  | str (s : String)
  | none
  /-- An object of a class that is none of the above, known by its type name. -/
  | other (ty : String)
  /-- An object with `numerator`/`denominator` attributes only (`_exact_ratio`'s second branch). -/
  | abc (n : Int) (d : Nat)
  deriving DecidableEq, Inhabited, Repr

/-- The built-in class of a result of arithmetic. -/
def Val.cls : Val → Cls
  | .int _ => clsInt
  | .flt _ => clsFloat
  | .frac _ => clsFraction
  | .dec _ => clsDecimal
  | .str _ => ⟨"str", ["str"], .none⟩
  | .none => ⟨"NoneType", ["NoneType"], .none⟩
  | .other t => ⟨t, [t], .none⟩
  | .abc _ _ => ⟨"abc", ["abc"], .none⟩

/-- `Py_TYPE(x)->tp_name`, as an operator or comparison error message spells the type: the class
name, except `Decimal`, whose `_decimal` static type is `decimal.Decimal` ("unsupported operand
type(s) for /: 'float' and 'decimal.Decimal'"); `DecImpl.exc .py` turns it into `_pydecimal`'s
`'Decimal'`. -/
def Val.tyName (v : Val) : String :=
  match v with
  | .dec _ => "decimal.Decimal"
  | _ => v.cls.name

/-- `'%.<n>s'` of `Py_TYPE(x)->tp_name` in a C `PyErr_Format`: `unicode_fromformat_write_utf8`,
Objects/unicodeobject.c:2623-2661, keeps the longest prefix of whole characters whose UTF-8 fits in
`n` bytes (`Binary64.tpCut`). Only `.other t` carries an arbitrary name; the other names are fixed
ASCII of at most 15 bytes, which every precision used here (50, 100, 200) keeps whole
(`Val.tpName_eq_cut`). -/
def Val.tpName (n : Nat) (v : Val) : String :=
  match v with
  | .other t => Binary64.tpCut n t
  | v => v.tyName

theorem Val.tpName_eq_cut (v : Val) :
    v.tpName 50 = Binary64.tpCut 50 v.tyName ∧ v.tpName 100 = Binary64.tpCut 100 v.tyName ∧
      v.tpName 200 = Binary64.tpCut 200 v.tyName := by
  have hc : ∀ s ∈ ["int", "float", "Fraction", "decimal.Decimal", "str", "NoneType", "abc"],
      s = Binary64.tpCut 50 s ∧ s = Binary64.tpCut 100 s ∧ s = Binary64.tpCut 200 s := by
    decide +kernel
  cases v with
  | other t => exact ⟨rfl, rfl, rfl⟩
  | int _ => exact hc "int" (by simp)
  | flt _ => exact hc "float" (by simp)
  | frac _ => exact hc "Fraction" (by simp)
  | dec _ => exact hc "decimal.Decimal" (by simp)
  | str _ => exact hc "str" (by simp)
  | none => exact hc "NoneType" (by simp)
  | abc _ _ => exact hc "abc" (by simp)

/-- `%.100s` cuts an `.other` name by UTF-8 bytes, not characters: 'é'*60 (120 bytes) shows 50
characters and 'A'*99 + 'é' (101 bytes) drops the 'é' (both checked on 3.15.2). -/
theorem Val.tpName_witness :
    (Val.other (String.ofList (List.replicate 60 'é'))).tpName 100 =
        String.ofList (List.replicate 50 'é') ∧
      (Val.other (String.ofList (List.replicate 99 'A' ++ ['é']))).tpName 100 =
        String.ofList (List.replicate 99 'A') ∧
      (Val.other (String.ofList (List.replicate 30 'é'))).tpName 50 =
        String.ofList (List.replicate 25 'é') := by
  decide +kernel

structure PyN where
  cls : Cls
  v : Val
  deriving DecidableEq, Inhabited, Repr

def Val.toN (v : Val) : PyN := ⟨v.cls, v⟩

def unsupported (sym : String) (a b : Val) : PyExc :=
  .typeError s!"~unsupported operand type(s) for {sym}: '{a.tpName 100}' and '{b.tpName 100}'"

structure ArithOp where
  sym : String
  onInt : Int → Int → Py Val
  onRat : Rat → Rat → Py Val
  onFlt : Flt → Flt → Py Flt
  onDec : Dec → Dec → Py Dec
  /-- `int op Decimal`: `int`'s slot returns `NotImplemented` and the Decimal's reflected method runs;
  the value is `onDec`'s, only `__rmul__ = __mul__` swaps which operand is `self`. -/
  onDecR : Dec → Dec → Py Dec

/-- Binary arithmetic on Python numbers: `int` with `int`; `Fraction` with `int` or `Fraction`;
`Fraction._operator_fallbacks` turns `Fraction` with `float` into `float`; `int` with `float` goes
through `float(int)`; `Decimal` accepts `int` and `Decimal` and refuses the others. -/
def arith (op : ArithOp) (a b : Val) : Py Val :=
  match a, b with
  | .int x, .int y => op.onInt x y
  | .int x, .frac y => op.onRat (x : Rat) y
  | .frac x, .int y => op.onRat x (y : Rat)
  | .frac x, .frac y => op.onRat x y
  | .flt x, .flt y => .flt <$> op.onFlt x y
  | .int x, .flt y => do return .flt (← op.onFlt (← intToFlt x) y)
  | .flt x, .int y => do return .flt (← op.onFlt x (← intToFlt y))
  | .frac x, .flt y => do return .flt (← op.onFlt (← ratToFlt x) y)
  | .flt x, .frac y => do return .flt (← op.onFlt x (← ratToFlt y))
  | .dec x, .dec y => .dec <$> op.onDec x y
  | .dec x, .int y => .dec <$> op.onDec x (.fin (y : Rat))
  | .int x, .dec y => .dec <$> op.onDecR (.fin (x : Rat)) y
  | a, b => .error (unsupported op.sym a b)

def addOp : ArithOp :=
  ⟨"+", fun x y => .ok (.int (x + y)), fun x y => .ok (.frac (x + y)),
   fun x y => .ok (Flt.add x y), Dec.add, Dec.add⟩

def subOp : ArithOp :=
  ⟨"-", fun x y => .ok (.int (x - y)), fun x y => .ok (.frac (x - y)),
   fun x y => .ok (Flt.sub x y), Dec.sub, Dec.sub⟩

def mulOp : ArithOp :=
  ⟨"*", fun x y => .ok (.int (x * y)), fun x y => .ok (.frac (x * y)),
   fun x y => .ok (Flt.mul x y), Dec.mul, fun x y => Dec.mul y x⟩

/-- `Fraction.__truediv__` by zero raises `ZeroDivisionError('Fraction(%s, 0)' % db)` with `db` the
zero divisor's denominator, always `1` (Lib/fractions.py:846-847; an int divisor becomes `Fraction(0)`). -/
def divOp : ArithOp :=
  ⟨"/", fun x y => .flt <$> intTrueDiv x y,
   fun x y => if y = 0 then .error (.zeroDivisionError "Fraction(1, 0)") else .ok (.frac (x / y)),
   fltDiv, Dec.div, Dec.div⟩

def vadd := arith addOp
def vsub := arith subOp
def vmul := arith mulOp
def vdiv := arith divOp

/-- `ZeroDivisionError` and its subclass `decimal.DivisionByZero`, what `except
ZeroDivisionError` catches. -/
def excIsZeroDiv : PyExc → Bool
  | .zeroDivisionError _ => true
  | .named "DivisionByZero" _ => true
  | _ => false

/-! ### Comparison -/

inductive Ext where
  | nan
  | inf (neg : Bool)
  | fin (q : Rat)
  deriving DecidableEq

def Val.ext : Val → Option Ext
  | .int i => some (.fin (i : Rat))
  | .frac q => some (.fin q)
  | .flt .nan => some .nan
  | .flt (.inf n) => some (.inf n)
  | .flt (.zero _) => some (.fin 0)
  | .flt (.fin q) => some (.fin q)
  | .dec .nan | .dec .snan => some .nan
  | .dec (.inf n) => some (.inf n)
  | .dec (.fin q) => some (.fin q)
  | _ => Option.none

def Ext.lt : Ext → Ext → Bool
  | .nan, _ | _, .nan => false
  | .inf a, .inf b => a && !b
  | .inf a, .fin _ => a
  | .fin _, .inf b => !b
  | .fin a, .fin b => decide (a < b)

/-- `a < b` for numbers and for strings. Incomparable pairs are `False` here; `checkSortable`
and `vltPy` raise the `TypeError` where the source would. -/
def vlt (a b : Val) : Bool :=
  match a, b with
  | .str s, .str t => decide (s < t)
  | _, _ =>
    match a.ext, b.ext with
    | some x, some y => x.lt y
    | _, _ => false

/-- `a == b`. A NaN is unequal to everything. -/
def veq (a b : Val) : Bool :=
  match a, b with
  | .str s, .str t => decide (s = t)
  | .none, .none => true
  | _, _ =>
    match a.ext, b.ext with
    | some .nan, _ | _, some .nan => false
    | some x, some y => decide (x = y)
    | _, _ => false

def vle (a b : Val) : Bool := vlt a b || veq a b

/-- True for values on which `<` raises against a number. -/
def Val.ordered (v : Val) : Bool :=
  match v with
  | .int _ | .flt _ | .frac _ => true
  | .dec .nan | .dec .snan => false
  | .dec _ => true
  | _ => false

/-- A number `<` can compare: `int`, `float`, `Fraction`, `Decimal` (NaNs included). -/
def Val.isNum : Val → Bool
  | .int _ | .flt _ | .frac _ | .dec _ => true
  | _ => false

def Val.isDec : Val → Bool
  | .dec _ => true
  | _ => false

def Val.isSnan : Val → Bool
  | .dec .snan => true
  | _ => false

/-- `a < b` with the exceptions: `TypeError` between unordered types (a Decimal against a str or
`None` included: its `__lt__` returns `NotImplemented` before looking at NaNs); `InvalidOperation`
when a Decimal meets a NaN, its own or a float's (`_decimal` converts the float exactly, `_pydecimal`'s
`_convert_for_comparison` likewise; Lib/_pydecimal.py:6115-6149 then `_compare_check_nans`). -/
def vltPy (a b : Val) : Py Bool :=
  match a, b with
  | .str _, .str _ => .ok (vlt a b)
  | a, b =>
    if a.isNum && b.isNum then
      if (a.isDec || b.isDec) && (a.ext == some .nan || b.ext == some .nan) then
        .error (cmpNanErr (a.isSnan || b.isSnan))
      else .ok (vlt a b)
    else .error (.typeError s!"~'<' not supported between instances of '{a.tpName 100}' and '{b.tpName 100}'")

def vlePy (a b : Val) : Py Bool := do
  let r ← vltPy a b
  return r || veq a b

def Val.truthy : Val → Bool
  | .int i => i != 0
  | .flt x => x.truthy
  | .frac q => q != 0
  | .dec (.fin q) => q != 0
  | .dec _ => true
  | .str s => !s.isEmpty
  | .none => false
  | _ => true

/-! ### Conversions to float -/

/-- `float(Decimal)`: through the shortest string, correctly rounded, with no `OverflowError`. -/
def decToFlt : Dec → Flt
  | .nan | .snan => .nan
  | .inf n => .inf n
  | .fin q => Flt.ofRat q

/-- A binary64 value of the `Binary64` model as a `Flt`. -/
def Flt.ofF64 (x : PyLean.Binary64.F64) : Flt :=
  if x.isNaN then .nan
  else if x.isInf then .inf x.sign
  else if x.isZero then .zero x.sign
  else .fin x.toRat

/-- `float(s)` for a `str`: `PyFloat_FromString` (Objects/floatobject.c:179-227) of the `Binary64`
model, over the code points. -/
def floatOfStr (s : String) : Py Flt :=
  Flt.ofF64 <$> PyLean.Binary64.PyFloat_FromString (.str (s.toList.map Char.toNat))

/-- `float(x)`, Objects/floatobject.c `float_new`: a `Decimal` through `Decimal.__float__`, which
refuses a signalling NaN (Modules/_decimal/_decimal.c `PyDec_AsFloat`: "cannot convert signaling NaN
to float"; `DecImpl.exc .py` gives Lib/_pydecimal.py:1666's capitalised text); a `str` parsed by
`PyFloat_FromString`. -/
def toFloat (v : Val) : Py Flt :=
  match v with
  | .int i => intToFlt i
  | .flt x => .ok x
  | .frac q => ratToFlt q
  | .dec .snan => .error (.valueError "cannot convert signaling NaN to float")
  | .dec d => .ok (decToFlt d)
  | .str s => floatOfStr s
  | a => .error (.typeError s!"~float() argument must be a string or a real number, not '{a.tpName 200}'")

/-! ### What each `decimal` implementation shows -/

/-- `'decimal.Decimal'` → `'Decimal'` wherever a message quotes `_decimal`'s `tp_name`. -/
def pyTpNames : List Char → List Char
  | '\'' :: 'd' :: 'e' :: 'c' :: 'i' :: 'm' :: 'a' :: 'l' :: '.' ::
      tl@('D' :: 'e' :: 'c' :: 'i' :: 'm' :: 'a' :: 'l' :: '\'' :: _) => '\'' :: pyTpNames tl
  | c :: tl => c :: pyTpNames tl
  | [] => []

def dropTilde (m : String) : String :=
  match m.toList with
  | '~' :: rest => String.ofList rest
  | _ => m

/-- The exception implementation `I` raises for the model's canonical exception `e` (see "The two
implementations of `decimal`"). `_decimal`: a signal prints the trapped conditions,
`[<class 'decimal.InvalidOperation'>]`, `[<class 'decimal.DivisionUndefined'>]` for `0 / 0`
(Modules/_decimal/_decimal.c `flags_as_list`), `[<class 'decimal.DivisionByZero'>]`; everything else
is already spelled its way. `_pydecimal`: a signal prints its explanation; a C-level message quoting
the type prints `'Decimal'`; `float(sNaN)` is capitalised. Every other exception is the same in both. -/
def DecImpl.exc : DecImpl → PyExc → PyExc
  | .c, .named "InvalidOperation" m =>
    .named "InvalidOperation"
      (if m = "~0 / 0" then "[<class 'decimal.DivisionUndefined'>]" else "[<class 'decimal.InvalidOperation'>]")
  | .c, .named "DivisionByZero" _ => .named "DivisionByZero" "[<class 'decimal.DivisionByZero'>]"
  | .c, e => e
  | .py, .named "InvalidOperation" m => .named "InvalidOperation" (dropTilde m)
  | .py, .named "DivisionByZero" m => .named "DivisionByZero" (dropTilde m)
  | .py, .typeError m => .typeError (String.ofList (pyTpNames m.toList))
  | .py, .valueError m =>
    .valueError (if m = "cannot convert signaling NaN to float" then "Cannot convert signaling NaN to float" else m)
  | .py, e => e

/-- An outcome as implementation `I` shows it. -/
def DecImpl.show {α : Type} (I : DecImpl) (r : Py α) : Py α :=
  match r with
  | .ok v => .ok v
  | .error e => .error (I.exc e)

/-- What the two implementations print for the comparison and signalling-NaN signals. -/
def DecSignalsShown : Prop :=
  (∀ (I : DecImpl) (anySnan : Bool), I.exc (cmpNanErr anySnan) = match I with
    | .c => .named "InvalidOperation" "[<class 'decimal.InvalidOperation'>]"
    | .py => .named "InvalidOperation"
        (if anySnan then "comparison involving sNaN" else "comparison involving NaN")) ∧
  (∀ I : DecImpl, I.exc invalidOp = match I with
    | .c => .named "InvalidOperation" "[<class 'decimal.InvalidOperation'>]"
    | .py => .named "InvalidOperation" "sNaN")

theorem decSignalsShown_proven : DecSignalsShown := by
  refine ⟨fun I b => ?_, fun I => ?_⟩
  · cases I <;> cases b <;> simp [DecImpl.exc, cmpNanErr, decInvalid, dropTilde]
  · cases I <;> simp [DecImpl.exc, invalidOp, decInvalid, dropTilde]

/-- `PyFloat_AsDouble`, the conversion of `math` functions. -/
def asDouble (v : Val) : Py Flt :=
  match v with
  | .str _ | .none | .other _ | .abc _ _ =>
    .error (.typeError s!"~must be real number, not {v.tpName 50}")
  | v => toFloat v

/-- `math.fabs(x)`. -/
def mathFabs (v : Val) : Py Flt := do
  return Flt.abs (← asDouble v)

/-- `math.fsum(xs)`, item conversion included. -/
def fsumV (xs : List Val) : Py Flt := do
  let st ← xs.foldlM (fun st v => do fsumStep st (← asDouble v)) ({} : FsumState)
  fsumEnd st

/-! ## `math.sumprod`, Modules/mathmodule.c:2138-2347 -/

structure SP where
  total : Val := .int 0
  intEnabled : Bool := true
  intInUse : Bool := false
  intTotal : Int := 0
  fltEnabled : Bool := true
  fltInUse : Bool := false
  fltTotal : TL := {}

def fitsLong (x : Int) : Bool := decide (-(2 ^ 63) ≤ x ∧ x ≤ 2 ^ 63 - 1)

def spFinalizeInt (st : SP) : Py SP := do
  let st' := { st with intEnabled := false }
  if st.intInUse then
    let t ← vadd st.total (.int st.intTotal)
    return { st' with total := t, intTotal := 0, intInUse := false }
  else return st'

def spFinalizeFlt (st : SP) : Py SP := do
  let st' := { st with fltEnabled := false }
  if st.fltInUse then
    let t ← vadd st.total (.flt (tlToD st.fltTotal))
    return { st' with total := t, fltTotal := {}, fltInUse := false }
  else return st'

/-- The pair of doubles for the float path, or `none` for `goto finalize_flt_path`. -/
def spFloats (p q : PyN) : Option (Flt × Flt) :=
  let isF (x : PyN) := x.cls.same clsFloat
  let isI (x : PyN) := x.cls.same clsInt || x.cls.same clsBool
  let asDbl (x : PyN) : Option Flt := match x.v with
    | .int i => (match intToFlt i with
      | .ok d => some d
      | .error _ => none)
    | _ => none
  match p.v, q.v with
  | .flt a, .flt b => if isF p && isF q then some (a, b)
    else if isF p && isI q then (asDbl q).map (fun d => (a, d))
    else if isF q && isI p then (asDbl p).map (fun d => (d, b))
    else none
  | .flt a, _ => if isF p && isI q then (asDbl q).map (fun d => (a, d)) else none
  | _, .flt b => if isF q && isI p then (asDbl p).map (fun d => (d, b)) else none
  | _, _ => none

/-- One element of the main loop. `.inl st` is `continue`. -/
def spStep (st : SP) (p q : PyN) : Py SP := do
  -- the int path
  let viaInt : Option Int :=
    if st.intEnabled && p.cls.same clsInt && q.cls.same clsInt then
      match p.v, q.v with
      | .int a, .int b =>
        if fitsLong a && fitsLong b && fitsLong (a * b) && fitsLong (st.intTotal + a * b) then
          some (a * b)
        else .none
      | _, _ => .none
    else .none
  match viaInt with
  | some prod => return { st with intTotal := st.intTotal + prod, intInUse := true }
  | none =>
    let st ← if st.intEnabled then spFinalizeInt st else pure st
    let viaFlt : Option TL :=
      if st.fltEnabled then
        match spFloats p q with
        | some (a, b) =>
          let nt := tlFma a b st.fltTotal
          if nt.hi.isFinite then some nt else .none
        | none => .none
      else .none
    match viaFlt with
    | some nt => return { st with fltTotal := nt, fltInUse := true }
    | none =>
      let st ← if st.fltEnabled then spFinalizeFlt st else pure st
      let term ← vmul p.v q.v
      return { st with total := ← vadd st.total term }

def sumprodLoop : SP → List PyN → List PyN → Py Val
  | st, [], [] => do
    let st ← if st.intEnabled then spFinalizeInt st else pure st
    let st ← if st.fltEnabled then spFinalizeFlt st else pure st
    return st.total
  | st, p :: ps, q :: qs => do sumprodLoop (← spStep st p q) ps qs
  | _, _, _ => .error (.valueError "Inputs are not the same length")

def sumprod (p q : List PyN) : Py Val := sumprodLoop {} p q

/-! ## `sorted` and `bisect` -/

def isDecNan (x : PyN) : Bool :=
  match x.v with
  | .dec .nan | .dec .snan => true
  | _ => false

def isStrV (x : PyN) : Bool :=
  match x.v with
  | .str _ => true
  | _ => false

/-- `sorted(xs)`: the `ListSort` mirror of `list.sort` with `vlt`. Any list of two or more items
makes every item meet `<` at least once, so a Decimal NaN or a value without an order
against the others raises; which pair raises first is not modelled, hence the `~`. -/
def pySorted (xs : List PyN) : Py (List PyN) :=
  if xs.length ≥ 2 then
    match xs.find? isDecNan with
    | some _ =>
      -- `_pydecimal`'s explanation names the NaN of the first comparison that raises: with only quiet
      -- NaNs it is "comparison involving NaN", with a signalling one it is not modelled (`~`)
      .error (if xs.any (fun x => x.v.isSnan) then decInvalid "~comparison involving sNaN or NaN"
        else cmpNanErr false)
    | none =>
      if xs.all isStrV || xs.all (fun x => x.v.ordered) then
        .ok (ListSort.listSort (fun a b => vlt a.v b.v) xs)
      else .error (.typeError "~'<' not supported between instances")
  else .ok xs

/-- `bisect_left(a, x, lo, hi)`, Modules/_bisectmodule.c `internal_bisect_left`:
`if a[mid] < x: lo = mid + 1 else: hi = mid`, with an abstract `<`. -/
def bisectLeftGo {α : Type} (lt : α → α → Bool) (a : List α) (x : α) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo < hi then
      let mid := (lo + hi) / 2
      match a[mid]? with
      | some v => if lt v x then bisectLeftGo lt a x f (mid + 1) hi
                  else bisectLeftGo lt a x f lo mid
      | none => lo
    else lo

def bisectLeft {α : Type} (lt : α → α → Bool) (a : List α) (x : α) (lo : Nat := 0) : Nat :=
  bisectLeftGo lt a x (a.length + 1) lo a.length

/-- `bisect_right`: `if x < a[mid]: hi = mid else: lo = mid + 1`. -/
def bisectRightGo {α : Type} (lt : α → α → Bool) (a : List α) (x : α) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo < hi then
      let mid := (lo + hi) / 2
      match a[mid]? with
      | some v => if lt x v then bisectRightGo lt a x f lo mid
                  else bisectRightGo lt a x f (mid + 1) hi
      | none => lo
    else lo

def bisectRight {α : Type} (lt : α → α → Bool) (a : List α) (x : α) (lo : Nat := 0) : Nat :=
  bisectRightGo lt a x (a.length + 1) lo a.length

end PyLean.CoreLibs.CalStat
