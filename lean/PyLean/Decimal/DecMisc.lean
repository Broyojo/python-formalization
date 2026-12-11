import PyLean.Decimal.Convert
import PyLean.Decimal.Lemmas
import PyLean.Binary64.FloatParse
import PyLean.UnicodeObj.Repr

/-!
Small `_pydecimal` functions: `_dec_from_triple`, `_WorkRep.__repr__`, the module
`__getattr__`, `Decimal.__reduce__`, `__copy__`, `__deepcopy__`, `__float__`, `__complex__`.
Each is modelled from its body and stated end to end.
-/

namespace PyLean.Decimal

open PyLean
open PyLean.Binary64

/-! ## `_dec_from_triple` -/

/-- `_dec_from_triple(sign, coefficient, exponent, special=False)`, _pydecimal.py:3911-3925: a
new `Decimal` whose four attributes are the arguments, unchecked. -/
def pyDecFromTriple (sign : Bool) (coefficient : List Char) (exponent : PExp) (special : Bool := false) :
    PyObj × Bool :=
  (⟨sign, coefficient, exponent⟩, special)

/-- `_dec_from_triple` stores its arguments without validation or normalization (its
docstring): the object has exactly the given sign, coefficient string and exponent, so a
finite one with exponent 0 prints its non-empty coefficient string as given, leading zeros and
all (`str(_dec_from_triple(0, '007', 0)) == '007'`), and the special flag is the one given. -/
def DecFromTripleExact : Prop :=
  ∀ (sign : Bool) (cs : List Char) (e : PExp) (sp : Bool),
    pyDecFromTriple sign cs e sp = (⟨sign, cs, e⟩, sp) ∧
    (e = .num 0 → cs ≠ [] → pyStrObj (pyDecFromTriple sign cs e sp).1 = .ok ((if sign then ['-'] else []) ++ cs))

theorem decFromTripleExact_proven : DecFromTripleExact := by
  intro sign cs e sp
  refine ⟨rfl, fun he hne => ?_⟩
  subst he
  have h1 : 0 < cs.length := List.length_pos_iff.2 hne
  have a1 : (-6 : Int) < cs.length := by omega
  have a2 : ¬ ((cs.length : Int) ≤ 0) := by omega
  simp [pyDecFromTriple, pyStrObj, sciFinite, a1, hne, pure, Except.pure]
  all_goals (cases sign <;> rfl)

/-! ## `_WorkRep.__repr__` -/

/-- A `_WorkRep` attribute value: `None`, an int, or a str (the exponent codes). -/
inductive WVal where
  | none
  | int (n : Int)
  | str (s : List Nat)
  deriving Repr, DecidableEq, Inhabited

/-- `repr()` of a value: `None`, the decimal spelling of an int (past 4300 digits the
int/str-limit `ValueError`), `repr()` of a str (`unicode_repr`). -/
def WVal.repr : WVal → Py (List Nat)
  | .none => .ok (UnicodeObj.lit "None")
  | .int n => do strLimit n.natAbs; return UnicodeObj.lit (toString n)
  | .str s => .ok (UnicodeObj.unicodeRepr s)

/-- `_WorkRep.__repr__`, _pydecimal.py:5718-5719: `"(%r, %r, %r)" % (self.sign, self.int,
self.exp)`, the three `repr()`s taken in order. -/
def workRepRepr (sign int exp : WVal) : Py (List Nat) := do
  let a ← sign.repr
  let b ← int.repr
  let c ← exp.repr
  return UnicodeObj.lit "(" ++ a ++ UnicodeObj.lit ", " ++ b ++ UnicodeObj.lit ", " ++ c ++ UnicodeObj.lit ")"

/-- `repr()` of a `_WorkRep` whose ints have at most 4300 digits is `(sign, int, exp)` with
each `repr()`; an int past the limit raises the int/str-limit `ValueError`, the sign first. For
the integer attributes every `_WorkRep` holds: `repr(_WorkRep((1, 25, -2))) == '(1, 25, -2)'`. -/
def WorkRepReprExact : Prop :=
  (∀ (s i e : WVal) (rs ri re : List Nat), s.repr = .ok rs → i.repr = .ok ri → e.repr = .ok re →
    workRepRepr s i e = .ok (UnicodeObj.lit "(" ++ rs ++ UnicodeObj.lit ", " ++ ri ++ UnicodeObj.lit ", " ++ re ++ UnicodeObj.lit ")")) ∧
  (∀ (s i e : WVal) (x : PyExc), s.repr = .error x → workRepRepr s i e = .error x) ∧
  (∀ (s i e : WVal) (rs : List Nat) (x : PyExc), s.repr = .ok rs → i.repr = .error x →
    workRepRepr s i e = .error x) ∧
  (∀ n : Int, numDigits n.natAbs ≤ maxStrDigits → (WVal.int n).repr = .ok (UnicodeObj.lit (toString n))) ∧
  (∀ n : Int, maxStrDigits < numDigits n.natAbs → (WVal.int n).repr = .error (.valueError limitToStrMsg)) ∧
  (WVal.none.repr = .ok (UnicodeObj.lit "None")) ∧
  (∀ s : List Nat, (WVal.str s).repr = .ok (UnicodeObj.unicodeRepr s)) ∧
  workRepRepr (.int 1) (.int 25) (.int (-2)) = .ok (UnicodeObj.lit "(1, 25, -2)")

theorem workRepReprExact_proven : WorkRepReprExact := by
  refine ⟨fun s i e rs ri re h1 h2 h3 => ?_, fun s i e x h => ?_, fun s i e rs x h1 h2 => ?_,
    fun n hn => ?_, fun n hn => ?_, rfl, fun s => rfl, by decide⟩
  · simp [workRepRepr, h1, h2, h3, bind, Except.bind, pure, Except.pure]
  · simp [workRepRepr, h, bind, Except.bind]
  · simp [workRepRepr, h1, h2, bind, Except.bind]
  · simp [WVal.repr, strLimit, Nat.not_lt.2 hn, bind, Except.bind, pure, Except.pure]
  · simp [WVal.repr, strLimit, hn, bind, Except.bind]

/-! ## The module `__getattr__` -/

/-- `SPEC_VERSION`, _pydecimal.py:58; `MPD_SPEC_VERSION`, Modules/_decimal/_decimal.c:62. -/
def specVersion : String := "1.70"

/-- The message `warnings._deprecated("__version__", remove=(3, 20))` formats
(Lib/_py_warnings.py:873, :886-891): `_DEPRECATED_MSG` with `name!r` and `3.20`. -/
def versionMsg : String := "'__version__' is deprecated and slated for removal in Python 3.20"

/-- `__getattr__(name)`, _pydecimal.py:6508-6514, for a name the module does not have: for
`__version__`, `_deprecated` (Lib/_py_warnings.py:876-892; 3.15 is before 3.20, so it warns
rather than raising `RuntimeError`) issues a `DeprecationWarning` through `warn`, which returns
or raises (an `error` filter), and `SPEC_VERSION` is returned; any other name raises
`AttributeError(f"module {__name__!r} has no attribute {name!r}")`, `__name__` being
`'decimal'` (:57). -/
def pyModGetattr (warn : String → Py Unit) (name : List Nat) : Py String := do
  if name == UnicodeObj.lit "__version__" then
    warn versionMsg
    return specVersion
  throw (.named "AttributeError"
    (String.ofList ((UnicodeObj.lit "module 'decimal' has no attribute " ++ UnicodeObj.unicodeRepr name).map Char.ofNat)))

/-- `decimal_getattr`, Modules/_decimal/_decimal.c:7592-7611: `PyErr_WarnEx(DeprecationWarning,
"'__version__' is deprecated and slated for removal in Python 3.20", 1)`, then
`MPD_SPEC_VERSION`; otherwise `AttributeError("module 'decimal' has no attribute %R")`. -/
def cModGetattr (warn : String → Py Unit) (name : List Nat) : Py String := do
  if name == UnicodeObj.lit "__version__" then
    warn "'__version__' is deprecated and slated for removal in Python 3.20"
    return "1.70"
  throw (.named "AttributeError"
    (String.ofList ((UnicodeObj.lit "module 'decimal' has no attribute " ++ UnicodeObj.unicodeRepr name).map Char.ofNat)))

/-- `decimal.__version__` warns `'__version__' is deprecated and slated for removal in Python
3.20` (an `error` filter turning it into the exception) and is `'1.70'`; any other missing
name raises `AttributeError("module 'decimal' has no attribute <repr(name)>")`; the C twin
does exactly the same, for every warnings outcome. -/
def ModGetattrExact : Prop :=
  ∀ (warn : String → Py Unit) (name : List Nat),
    (name = UnicodeObj.lit "__version__" →
      (warn versionMsg = .ok () → pyModGetattr warn name = .ok "1.70") ∧
      (∀ e, warn versionMsg = .error e → pyModGetattr warn name = .error e)) ∧
    (name ≠ UnicodeObj.lit "__version__" → pyModGetattr warn name =
      .error (.named "AttributeError" (String.ofList
        ((UnicodeObj.lit "module 'decimal' has no attribute " ++ UnicodeObj.unicodeRepr name).map Char.ofNat)))) ∧
    pyModGetattr warn name = cModGetattr warn name

theorem modGetattrExact_proven : ModGetattrExact := by
  intro warn name
  refine ⟨fun hn => ⟨fun hw => ?_, fun e hw => ?_⟩, fun hn => ?_, rfl⟩
  · subst hn; simp [pyModGetattr, hw, specVersion, bind, Except.bind, pure, Except.pure]
  · subst hn; simp [pyModGetattr, hw, bind, Except.bind]
  · simp [pyModGetattr, hn, throw, throwThe, MonadExceptOf.throw]

/-! ## `__reduce__`, `__copy__`, `__deepcopy__` -/

/-- `Decimal.__reduce__`, _pydecimal.py:3810-3811: `(self.__class__, (str(self),))`; the class
is the object's own and is not modelled. -/
def decReduce (d : Dec) : Py (List Char) := pyStr d

/-- What `__copy__` and `__deepcopy__` give: the object itself, or what the subclass returns. -/
inductive CopyRes (α : Type) where
  | same
  | made (r : α)
  deriving Repr, DecidableEq

/-- `Decimal.__copy__` and `__deepcopy__(memo)`, _pydecimal.py:3813-3821: `self` when
`type(self) is Decimal`; otherwise `self.__class__(str(self))`, `cls` being what calling the
subclass with a string does (any Python code). `memo` is not read. -/
def decCopy {α : Type} (exact : Bool) (cls : List Char → Py α) (d : Dec) : Py (CopyRes α) := do
  if exact then return .same
  return .made (← cls (← pyStr d))

/-- `copy.copy` and `copy.deepcopy` of an exact `Decimal` return the object itself; of a
subclass instance, the class called on `str(self)` (whose int/str-limit `ValueError`, for an
exponent past 4300 digits, comes first); `__reduce__` pickles as `(cls, (str(self),))`, and that
string reads back to the same value whenever `str` reads back (`decimal-str-roundtrip-py`). -/
def DecCopyExact : Prop :=
  ∀ {α : Type} (cls : List Char → Py α) (d : Dec),
    decCopy true cls d = .ok .same ∧
    (∀ s, pyStr d = .ok s → decCopy false cls d = (cls s).map .made) ∧
    (∀ e, pyStr d = .error e → decCopy false cls d = .error e) ∧
    decReduce d = pyStr d

theorem decCopyExact_proven : DecCopyExact := by
  intro α cls d
  refine ⟨rfl, fun s hs => ?_, fun e he => ?_, rfl⟩
  · simp only [decCopy, hs, Bool.false_eq_true, if_false, bind, Except.bind]
    cases cls s <;> rfl
  · simp [decCopy, he, bind, Except.bind]

/-! ## `__float__`, `__complex__` -/

/-- The code points of a str of ASCII characters. -/
def cps (s : List Char) : List Nat := s.map Char.toNat

/-- `Decimal.__float__`, _pydecimal.py:1662-1670: a signaling NaN raises; a quiet NaN goes
through `float("nan")` or `float("-nan")`, anything else through `float(str(self))`
(`PyFloat_FromString`, Objects/floatobject.c:179-227). -/
def decFloat (d : Dec) : Py F64 :=
  match d with
  | .nan neg sig _ =>
    if sig then .error (.valueError "Cannot convert signaling NaN to float")
    else PyFloat_FromString (.str (cps (if neg then "-nan".toList else "nan".toList)))
  | d => do PyFloat_FromString (.str (cps (← pyStr d)))

/-- `Decimal.__complex__`, _pydecimal.py:1698-1699: `complex(float(self))`, imaginary part
`+0.0`. -/
def decComplex (d : Dec) : Py (F64 × F64) := do
  return (← decFloat d, F64.zero false)

/-- `float(d)`: a signaling NaN raises `ValueError('Cannot convert signaling NaN to float')`; a
quiet NaN is the quiet NaN with d's sign; an infinity the float infinity with its sign; a
finite d is `float(str(d))` of the exact digits `str` prints. `complex(d)` is
`complex(float(d), 0.0)`, raising what `float(d)` raises. -/
def DecFloatExact : Prop :=
  (∀ neg p, decFloat (.nan neg true p) = .error (.valueError "Cannot convert signaling NaN to float")) ∧
  (∀ neg p, decFloat (.nan neg false p) = .ok (if neg then F64.qnan.neg else F64.qnan)) ∧
  (∀ neg, decFloat (.inf neg) = .ok (F64.inf neg)) ∧
  (∀ neg co e s, pyStr (.fin neg co e) = .ok s → decFloat (.fin neg co e) = PyFloat_FromString (.str (cps s))) ∧
  (∀ neg co e x, pyStr (.fin neg co e) = .error x → decFloat (.fin neg co e) = .error x) ∧
  (∀ d, decComplex d = (decFloat d).map (fun x => (x, F64.zero false)))

theorem decFloatExact_proven : DecFloatExact := by
  have hinf := fromStringInfNan_proven
  refine ⟨fun neg p => rfl, fun neg p => ?_, fun neg => ?_, fun neg co e s hs => ?_,
    fun neg co e x hx => ?_, fun d => ?_⟩
  · cases neg
    · have := (hinf [] [] [] lowerNan (by simp) (by simp) (by simp) (by decide)).2.1
      simpa [decFloat, cps, lowerNan, toLower] using this
    · have := (hinf [] [] [45] lowerNan (by simp) (by simp) (by simp) (by decide)).2.1
      simpa [decFloat, cps, lowerNan, toLower] using this
  · cases neg
    · have := (hinf [] [] [] [73, 110, 102, 105, 110, 105, 116, 121] (by simp) (by simp) (by simp) (by decide)).2.1
      simpa [decFloat, pyStr, pyStrObj, Dec.toPyObj, cps, lowerNan, pure, Except.pure, bind, Except.bind] using this
    · have := (hinf [] [] [45] [73, 110, 102, 105, 110, 105, 116, 121] (by simp) (by simp) (by simp) (by decide)).2.1
      simpa [decFloat, pyStr, pyStrObj, Dec.toPyObj, cps, lowerNan, pure, Except.pure, bind, Except.bind] using this
  · simp [decFloat, hs, bind, Except.bind]
  · simp [decFloat, hx, bind, Except.bind]
  · unfold decComplex
    cases decFloat d <;> rfl

end PyLean.Decimal
