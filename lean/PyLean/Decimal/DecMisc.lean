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
the integer attributes every `_WorkRep` holds: `repr(_WorkRep((1, 25, -2))) == '(1, 25, -2)'`.
The exponent is checked too: `_WorkRep(Decimal((0, (1,), 10**5000)))` has sign and int printing
and raises the limit error on its exponent. -/
def WorkRepReprExact : Prop :=
  (∀ (s i e : WVal) (rs ri re : List Nat), s.repr = .ok rs → i.repr = .ok ri → e.repr = .ok re →
    workRepRepr s i e = .ok (UnicodeObj.lit "(" ++ rs ++ UnicodeObj.lit ", " ++ ri ++ UnicodeObj.lit ", " ++ re ++ UnicodeObj.lit ")")) ∧
  (∀ (s i e : WVal) (x : PyExc), s.repr = .error x → workRepRepr s i e = .error x) ∧
  (∀ (s i e : WVal) (rs : List Nat) (x : PyExc), s.repr = .ok rs → i.repr = .error x →
    workRepRepr s i e = .error x) ∧
  (∀ (s i e : WVal) (rs ri : List Nat) (x : PyExc), s.repr = .ok rs → i.repr = .ok ri → e.repr = .error x →
    workRepRepr s i e = .error x) ∧
  (∀ n : Int, maxStrDigits < numDigits n.natAbs →
    workRepRepr (.int 0) (.int 1) (.int n) = .error (.valueError limitToStrMsg)) ∧
  (∀ n : Int, numDigits n.natAbs ≤ maxStrDigits → (WVal.int n).repr = .ok (UnicodeObj.lit (toString n))) ∧
  (∀ n : Int, maxStrDigits < numDigits n.natAbs → (WVal.int n).repr = .error (.valueError limitToStrMsg)) ∧
  (WVal.none.repr = .ok (UnicodeObj.lit "None")) ∧
  (∀ s : List Nat, (WVal.str s).repr = .ok (UnicodeObj.unicodeRepr s)) ∧
  workRepRepr (.int 1) (.int 25) (.int (-2)) = .ok (UnicodeObj.lit "(1, 25, -2)")

theorem workRepReprExact_proven : WorkRepReprExact := by
  refine ⟨fun s i e rs ri re h1 h2 h3 => ?_, fun s i e x h => ?_, fun s i e rs x h1 h2 => ?_,
    fun s i e rs ri x h1 h2 h3 => ?_, fun n hn => ?_,
    fun n hn => ?_, fun n hn => ?_, rfl, fun s => rfl, by decide⟩
  · simp [workRepRepr, h1, h2, h3, bind, Except.bind, pure, Except.pure]
  · simp [workRepRepr, h, bind, Except.bind]
  · simp [workRepRepr, h1, h2, bind, Except.bind]
  · simp [workRepRepr, h1, h2, h3, bind, Except.bind]
  · have h3 : (WVal.int n).repr = .error (.valueError limitToStrMsg) := by
      simp [WVal.repr, strLimit, hn, bind, Except.bind]
    simp only [workRepRepr, h3]; rfl
  · simp [WVal.repr, strLimit, Nat.not_lt.2 hn, bind, Except.bind, pure, Except.pure]
  · simp [WVal.repr, strLimit, hn, bind, Except.bind]

/-! ## The module `__getattr__` -/

/-- `SPEC_VERSION`, _pydecimal.py:58; `MPD_SPEC_VERSION`, Modules/_decimal/_decimal.c:62. -/
def specVersion : String := "1.70"

/-- The message `warnings._deprecated("__version__", remove=(3, 20))` formats
(Lib/_py_warnings.py:873, :886-891): `_DEPRECATED_MSG` with `name!r` and `3.20`. -/
def versionMsg : String := "'__version__' is deprecated and slated for removal in Python 3.20"

/-- A call into the warnings machinery: the category's name, the message, `stacklevel`, and how
many Python frames of the module itself sit between the frame doing the attribute access and the
`warn` call. `stacklevel` counts those first, so the frame a warning is attributed to is
`stacklevel - pyFrames` frames up from the accessor's caller: `1` is the accessor itself. -/
structure WarnCall where
  category : String
  msg : String
  stacklevel : Nat
  pyFrames : Nat
  deriving Repr, DecidableEq

/-- What a filter, a `catch_warnings(record=True)` log or the printed warning can see of a call:
category, message, and the frame blamed (relative to the attribute access). -/
def WarnCall.seen (w : WarnCall) : String × String × Int := (w.category, w.msg, (w.stacklevel : Int) - w.pyFrames)

/-- `__getattr__(name)`, _pydecimal.py:6508-6514, for a name the module does not have: for
`__version__`, `_deprecated("__version__", remove=(3, 20))` (Lib/_py_warnings.py:876-892; 3.15 is
before 3.20, so it does not raise `RuntimeError`) calls `_wm.warn(msg, DeprecationWarning,
stacklevel=3)` (:892) from `_deprecated`'s frame, `__getattr__`'s frame below it; `warn` returns
or raises (an `error` filter), and `SPEC_VERSION` is returned. Any other name raises
`AttributeError(f"module {__name__!r} has no attribute {name!r}")`, `__name__` being `'decimal'`
(:57). -/
def pyModGetattr (warn : WarnCall → Py Unit) (name : List Nat) : Py String := do
  if name == UnicodeObj.lit "__version__" then
    warn ⟨"DeprecationWarning", versionMsg, 3, 2⟩
    return specVersion
  throw (.named "AttributeError"
    (String.ofList ((UnicodeObj.lit "module 'decimal' has no attribute " ++ UnicodeObj.unicodeRepr name).map Char.ofNat)))

/-- One argument of `_decimal.__getattr__` (`METH_VARARGS`, so called directly it takes any
objects): a `str` or an instance of a `str` subclass (`PyUnicode_Check`), by its code points, or
any other object; each with what `repr()` of it gives, which goes through its class (a
subclass's `__repr__` runs, and may raise). For an exact `str` that is `.ok (unicodeRepr cps)`. -/
inductive GetattrArg where
  | str (cps : List Nat) (repr : Py (List Nat))
  | other (repr : Py (List Nat))

def GetattrArg.repr : GetattrArg → Py (List Nat)
  | .str _ r => r
  | .other r => r

/-- `decimal_getattr`, Modules/_decimal/_decimal.c:7591-7610, over its argument tuple `args`:
`PyArg_UnpackTuple(args, "__getattr__", 1, 1, &name)` (Python/getargs.c:2897-2917, through
`unpack_stack`, :2879-2895, and `_PyArg_CheckPositional`, :2835-2877) refuses any other count with
`TypeError("__getattr__ expected 1 argument, got %zd")`; then
`PyUnicode_Check(name) && PyUnicode_EqualToUTF8(name, "__version__")` (a code-point comparison,
Objects/unicodeobject.c:11168-11172, no `__eq__` dispatch, so a str subclass counts by its
contents): `PyErr_WarnEx(DeprecationWarning, "'__version__' is deprecated and slated for removal
in Python 3.20", 1)` with no Python frame of its own, its error returned, then `MPD_SPEC_VERSION`;
otherwise `PyErr_Format(AttributeError, "module 'decimal' has no attribute %R", name)`, where an
error from `repr(name)` is what is raised instead (Python/errors.c:1218-1234: the format fails and
no `AttributeError` is set). Keyword arguments are refused by the `METH_VARARGS` call before the
body. -/
def cModGetattr (warn : WarnCall → Py Unit) (args : List GetattrArg) : Py String := do
  match args with
  | [name] =>
    match name with
    | .str cps _ =>
      if cps == UnicodeObj.lit "__version__" then
        warn ⟨"DeprecationWarning", "'__version__' is deprecated and slated for removal in Python 3.20", 1, 0⟩
        return "1.70"
    | .other _ => pure ()
    let r ← name.repr
    throw (.named "AttributeError"
      (String.ofList ((UnicodeObj.lit "module 'decimal' has no attribute " ++ r).map Char.ofNat)))
  | _ => throw (.typeError s!"__getattr__ expected 1 argument, got {args.length}")

/-- `_decimal.__getattr__(*args)` (the module `__getattr__`, also callable directly), for every
warnings machinery and every argument tuple: a tuple of other than one item raises
`TypeError("__getattr__ expected 1 argument, got <n>")` and nothing else happens; a str (a str
subclass too, whatever its `__eq__` says) whose code points are `__version__` makes one
`DeprecationWarning` call (message `'__version__' is deprecated and slated for removal in Python
3.20`, stacklevel 1, no Python frame of its own) and is `'1.70'` or that call's error, its
`repr` unused; any other str, and any object that is not a str, makes no warning call and raises
`AttributeError("module 'decimal' has no attribute <repr(name)>")` with its class's `repr`, or
the error that `repr` raises. Ignoring the count, comparing through `__eq__`, rendering an exact
str's repr for a subclass, or raising `AttributeError` when `repr` fails, fails it. -/
def CModGetattrExact : Prop :=
  ∀ warn : WarnCall → Py Unit,
    (∀ args : List GetattrArg, args.length ≠ 1 →
      cModGetattr warn args = .error (.typeError ("__getattr__ expected 1 argument, got " ++ toString args.length))) ∧
    (∀ r : Py (List Nat), cModGetattr warn [.str (UnicodeObj.lit "__version__") r] =
      (warn ⟨"DeprecationWarning", "'__version__' is deprecated and slated for removal in Python 3.20", 1, 0⟩).map
        (fun _ => "1.70")) ∧
    (∀ (a : GetattrArg), (∀ r, a ≠ .str (UnicodeObj.lit "__version__") r) →
      (∀ e, a.repr = .error e → cModGetattr warn [a] = .error e) ∧
      (∀ s, a.repr = .ok s → cModGetattr warn [a] = .error (.named "AttributeError"
        (String.ofList ((UnicodeObj.lit "module 'decimal' has no attribute " ++ s).map Char.ofNat)))))

theorem cModGetattrExact_proven : CModGetattrExact := by
  intro warn
  refine ⟨fun args hl => ?_, fun r => ?_, fun a ha => ⟨fun e he => ?_, fun t ht => ?_⟩⟩
  · match args, hl with
    | [], _ => rfl
    | _ :: _ :: _, _ => rfl
    | [_], hl => exact absurd rfl hl
  · simp only [cModGetattr]
    cases warn ⟨"DeprecationWarning", "'__version__' is deprecated and slated for removal in Python 3.20", 1, 0⟩ <;> rfl
  · cases a with
    | str cps r =>
      have hc : (cps == UnicodeObj.lit "__version__") = false := by
        cases hb : (cps == UnicodeObj.lit "__version__")
        · rfl
        · exact absurd (by simpa using hb : cps = UnicodeObj.lit "__version__") (fun e => ha r (by rw [e]))
      simp only [GetattrArg.repr] at he
      simp [cModGetattr, hc, GetattrArg.repr, he, bind, Except.bind]
    | other r =>
      simp only [GetattrArg.repr] at he
      simp [cModGetattr, GetattrArg.repr, he, bind, Except.bind]
  · cases a with
    | str cps r =>
      have hc : (cps == UnicodeObj.lit "__version__") = false := by
        cases hb : (cps == UnicodeObj.lit "__version__")
        · rfl
        · exact absurd (by simpa using hb : cps = UnicodeObj.lit "__version__") (fun e => ha r (by rw [e]))
      simp only [GetattrArg.repr] at ht
      simp [cModGetattr, hc, GetattrArg.repr, ht, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
    | other r =>
      simp only [GetattrArg.repr] at ht
      simp [cModGetattr, GetattrArg.repr, ht, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- For every warnings machinery (any filters, any outcome): `decimal.__version__` makes exactly
one warnings call, a `DeprecationWarning` with message `'__version__' is deprecated and slated
for removal in Python 3.20` attributed to the frame that read the attribute, and is `'1.70'` when
that call returns, its exception when it raises (an `error` filter); any other missing name
raises `AttributeError("module 'decimal' has no attribute <repr(name)>")` and does not warn. For
an exact `str` name (what attribute access passes) the C twin's call is seen the same (category,
message, frame blamed), so under every machinery that sees only that, the twins agree. They are
not merged for a str subclass: `_pydecimal` compares with `name == '__version__'`, which runs the
subclass's `__eq__`, and C compares code points (CModGetattrExact). -/
def ModGetattrExact : Prop :=
  ∀ (warn : WarnCall → Py Unit) (name : List Nat),
    (name = UnicodeObj.lit "__version__" →
      pyModGetattr warn name = (warn ⟨"DeprecationWarning", versionMsg, 3, 2⟩).map (fun _ => "1.70") ∧
      (⟨"DeprecationWarning", versionMsg, 3, 2⟩ : WarnCall).seen =
        ("DeprecationWarning", "'__version__' is deprecated and slated for removal in Python 3.20", 1)) ∧
    (name ≠ UnicodeObj.lit "__version__" → pyModGetattr warn name =
      .error (.named "AttributeError" (String.ofList
        ((UnicodeObj.lit "module 'decimal' has no attribute " ++ UnicodeObj.unicodeRepr name).map Char.ofNat)))) ∧
    (∀ see : String × String × Int → Py Unit, (∀ w, warn w = see w.seen) →
      pyModGetattr warn name = cModGetattr warn [.str name (.ok (UnicodeObj.unicodeRepr name))])

theorem modGetattrExact_proven : ModGetattrExact := by
  intro warn name
  refine ⟨fun hn => ⟨?_, rfl⟩, fun hn => ?_, fun see hw => ?_⟩
  · subst hn; simp only [pyModGetattr, specVersion]
    cases warn ⟨"DeprecationWarning", versionMsg, 3, 2⟩ <;> rfl
  · simp [pyModGetattr, hn, throw, throwThe, MonadExceptOf.throw]
  · have : warn ⟨"DeprecationWarning", versionMsg, 3, 2⟩ =
        warn ⟨"DeprecationWarning", "'__version__' is deprecated and slated for removal in Python 3.20", 1, 0⟩ := by
      rw [hw, hw]; rfl
    by_cases hn : name = UnicodeObj.lit "__version__"
    · subst hn
      simp only [pyModGetattr, cModGetattr, this, specVersion, beq_self_eq_true, if_true]
    · have hc : (name == UnicodeObj.lit "__version__") = false := by simpa using hn
      simp [pyModGetattr, cModGetattr, hc, GetattrArg.repr, bind, Except.bind, throw, throwThe,
        MonadExceptOf.throw]

/-! ## A `Decimal` object seen through its type -/

/-- A class, by identity (a metaclass overriding `__eq__` is out of scope). -/
abbrev ClsId := Nat

/-- `Decimal` itself. -/
def decimalCls : ClsId := 0

/-- What the methods below see of `self`: its value (the slots the body reads directly), its
class `type(self)`, and what `str(self)`, `float(self)`, `self._isnan()` and `self.is_snan()` give
(the last two with their truth value taken), which go through `type(self)` and so run a
subclass's override; by default `Decimal`'s own `_isnan` and `is_snan` on `d`. -/
structure DecSelf where
  d : Dec
  cls : ClsId
  str : Py (List Char)
  float : Py F64
  isnan : Py Bool := .ok (match d with | .nan .. => true | _ => false)
  isSnan : Py Bool := .ok (match d with | .nan _ true _ => true | _ => false)

/-! ## `__reduce__`, `__copy__`, `__deepcopy__` -/

/-- `Decimal.__reduce__`, _pydecimal.py:3810-3811: `(self.__class__, (str(self),))`. -/
def decReduce (s : DecSelf) : Py (ClsId × List Char) := do
  let t ← s.str
  return (s.cls, t)

/-- What `__copy__` and `__deepcopy__` give: the object itself, or what the subclass returns. -/
inductive CopyRes (α : Type) where
  | same
  | made (r : α)
  deriving Repr, DecidableEq

/-- `Decimal.__copy__` and `__deepcopy__(memo)`, _pydecimal.py:3813-3821: `self` when
`type(self) is Decimal`; otherwise `self.__class__(str(self))`, `call` being what calling the
class with a string does (any Python code). `memo` is not read. -/
def decCopy {α : Type} (call : List Char → Py α) (s : DecSelf) : Py (CopyRes α) := do
  if s.cls = decimalCls then return .same
  return .made (← call (← s.str))

/-! ## `__float__`, `__complex__` -/

/-- The code points of a str. -/
def cps (s : List Char) : List Nat := s.map Char.toNat

/-- `Decimal.__float__`, _pydecimal.py:1662-1670: `if self._isnan():` then `if self.is_snan():`
raise, else `float("-nan" if self._sign else "nan")`; otherwise `float(str(self))`
(`PyFloat_FromString`, Objects/floatobject.c:179-227). `_isnan`, `is_snan` and `str` dispatch on
`type(self)`; `_sign` is the slot. -/
def decFloat (s : DecSelf) : Py F64 := do
  if ← s.isnan then
    if ← s.isSnan then .error (.valueError "Cannot convert signaling NaN to float")
    else PyFloat_FromString (.str (cps (if s.d.neg then "-nan".toList else "nan".toList)))
  else PyFloat_FromString (.str (cps (← s.str)))

/-- `Decimal.__complex__`, _pydecimal.py:1698-1699: `complex(float(self))`, `float` dispatching
on `type(self)`; `complex` of a float has imaginary part `+0.0`. -/
def decComplex (s : DecSelf) : Py (F64 × F64) := do
  return (← s.float, F64.zero false)

/-- An exact `Decimal`: `Decimal.__str__` and `Decimal.__float__`. -/
def exactSelf (d : Dec) : DecSelf :=
  { d, cls := decimalCls, str := pyStr d,
    float := decFloat { d, cls := decimalCls, str := pyStr d, float := .ok (F64.zero false) } }

/-- `copy.copy` and `copy.deepcopy` of an exact `Decimal` return the object itself; of a
subclass instance, the class called on `str(self)` as the subclass's `__str__` gives it (whose
error, such as the int/str-limit `ValueError` for an exponent past 4300 digits, comes first);
`__reduce__` is `(type(self), (str(self),))` with that same `str`, so a subclass pickles as itself
and its own `__str__` is observed. -/
def DecCopyExact : Prop :=
  ∀ {α : Type} (call : List Char → Py α) (s : DecSelf),
    (s.cls = decimalCls → decCopy call s = .ok .same) ∧
    (s.cls ≠ decimalCls → ∀ t, s.str = .ok t → decCopy call s = (call t).map .made) ∧
    (s.cls ≠ decimalCls → ∀ e, s.str = .error e → decCopy call s = .error e) ∧
    (∀ t, s.str = .ok t → decReduce s = .ok (s.cls, t)) ∧
    (∀ e, s.str = .error e → decReduce s = .error e) ∧
    (∀ d, decReduce (exactSelf d) = (pyStr d).map (decimalCls, ·))

theorem decCopyExact_proven : DecCopyExact := by
  intro α call s
  refine ⟨fun h => ?_, fun h t ht => ?_, fun h e he => ?_, fun t ht => ?_, fun e he => ?_, fun d => ?_⟩
  · simp [decCopy, h, pure, Except.pure]
  · simp only [decCopy, h, ht, if_false, bind, Except.bind]
    cases call t <;> rfl
  · simp [decCopy, h, he, bind, Except.bind]
  · simp [decReduce, ht, bind, Except.bind, pure, Except.pure]
  · simp [decReduce, he, bind, Except.bind]
  · simp only [decReduce, exactSelf]
    cases pyStr d <;> rfl

/-- `float(d)`, for every `self` and whatever its type's `_isnan`, `is_snan` and `__str__` do, in
source order: an error from `self._isnan()` (or its truth value) propagates; when it is true,
an error from `self.is_snan()` propagates, a true one raises
`ValueError('Cannot convert signaling NaN to float')`, and a false one gives the quiet NaN with
the sign slot's sign (`__str__` not called), even for an sNaN value: a subclass whose `is_snan`
returns False converts `Decimal('sNaN')` to `nan`; when `_isnan()` is false, `float(s)` of the
string `str(self)` gives, or that call's error. For an exact `Decimal`: an sNaN raises, a quiet
NaN is the signed quiet NaN, an infinity the float infinity with its sign. `complex(d)` is
`complex(float(self), 0.0)` with `float(self)` through `type(self)`, raising what that raises. -/
def DecFloatExact : Prop :=
  (∀ (s : DecSelf) e, s.isnan = .error e → decFloat s = .error e) ∧
  (∀ (s : DecSelf) e, s.isnan = .ok true → s.isSnan = .error e → decFloat s = .error e) ∧
  (∀ (s : DecSelf), s.isnan = .ok true → s.isSnan = .ok true →
    decFloat s = .error (.valueError "Cannot convert signaling NaN to float")) ∧
  (∀ (s : DecSelf), s.isnan = .ok true → s.isSnan = .ok false →
    decFloat s = .ok (if s.d.neg then F64.qnan.neg else F64.qnan)) ∧
  (∀ (s : DecSelf), s.isnan = .ok false →
    (∀ t, s.str = .ok t → decFloat s = PyFloat_FromString (.str (cps t))) ∧
    (∀ x, s.str = .error x → decFloat s = .error x)) ∧
  (∀ neg p, decFloat (exactSelf (.nan neg true p)) =
    .error (.valueError "Cannot convert signaling NaN to float")) ∧
  (∀ neg p, decFloat (exactSelf (.nan neg false p)) = .ok (if neg then F64.qnan.neg else F64.qnan)) ∧
  (∀ neg, decFloat (exactSelf (.inf neg)) = .ok (F64.inf neg)) ∧
  (∀ s : DecSelf, decComplex s = s.float.map (fun x => (x, F64.zero false))) ∧
  (∀ d, (exactSelf d).float = decFloat (exactSelf d))

theorem decFloat_qnan (s : DecSelf) (h1 : s.isnan = .ok true) (h2 : s.isSnan = .ok false) :
    decFloat s = .ok (if s.d.neg then F64.qnan.neg else F64.qnan) := by
  have hinf := fromStringInfNan_proven
  simp only [decFloat, h1, h2, bind, Except.bind, if_true, Bool.false_eq_true, if_false]
  cases s.d.neg
  · have := (hinf [] [] [] lowerNan (by simp) (by simp) (by simp) (by decide)).2.1
    simpa [cps, lowerNan, toLower] using this
  · have := (hinf [] [] [45] lowerNan (by simp) (by simp) (by simp) (by decide)).2.1
    simpa [cps, lowerNan, toLower] using this

theorem decFloatExact_proven : DecFloatExact := by
  have hinf := fromStringInfNan_proven
  refine ⟨fun s e h => ?_, fun s e h1 h2 => ?_, fun s h1 h2 => ?_, fun s h1 h2 => decFloat_qnan s h1 h2,
    fun s h => ⟨fun t ht => ?_, fun x hx => ?_⟩, fun neg p => ?_, fun neg p => ?_,
    fun neg => ?_, fun s => ?_, fun d => rfl⟩
  · simp [decFloat, h, bind, Except.bind]
  · simp [decFloat, h1, h2, bind, Except.bind]
  · simp [decFloat, h1, h2, bind, Except.bind]
  · simp [decFloat, h, ht, bind, Except.bind]
  · simp [decFloat, h, hx, bind, Except.bind]
  · simp [decFloat, exactSelf, bind, Except.bind]
  · exact decFloat_qnan (exactSelf (.nan neg false p)) rfl rfl
  · cases neg
    · have := (hinf [] [] [] [73, 110, 102, 105, 110, 105, 116, 121] (by simp) (by simp) (by simp) (by decide)).2.1
      simpa [decFloat, exactSelf, pyStr, pyStrObj, Dec.toPyObj, cps, lowerNan, pure, Except.pure, bind, Except.bind] using this
    · have := (hinf [] [] [45] [73, 110, 102, 105, 110, 105, 116, 121] (by simp) (by simp) (by simp) (by decide)).2.1
      simpa [decFloat, exactSelf, pyStr, pyStrObj, Dec.toPyObj, cps, lowerNan, pure, Except.pure, bind, Except.bind] using this
  · unfold decComplex
    cases s.float <;> rfl

end PyLean.Decimal
