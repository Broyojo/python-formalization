import PyLean.Datetime.ZoneInst

/-!
# `ZoneInfo.__str__` (pure Python) over every key object

`Lib/zoneinfo/_zoneinfo.py:197-201`:

```python
def __str__(self):
    if self._key is not None:
        return f"{self._key}"
    else:
        return repr(self)
```

`strPy` (`ZoneInst.lean`) mirrors the body over any `KeyOps`. Here the key is a Python object
(`KObj`) and `f"{self._key}"` is the bytecode it compiles to on 3.15.2 (`dis`: `LOAD_ATTR _key`,
`FORMAT_SIMPLE`, `RETURN_VALUE`), mirrored down to the methods the key's class defines:

* `FORMAT_SIMPLE`, Python/bytecodes.c:5883-5897: an exact `str` is the result itself; anything
  else goes to `PyObject_Format(value, NULL)`.
* `PyObject_Format`, Objects/abstract.c:853-909, with no spec: an exact `int` is `PyObject_Str`
  of it (:868-874); otherwise `type(value).__format__` is looked up (:883) and called with `''`
  (:895), and a result that is not a `str` (subclass instances pass, `PyUnicode_Check`) raises
  `TypeError("%T.__format__() must return a str, not %T")` (:898-904).
* `__format__` is `object.__format__` (Objects/typeobject.c:8501-8513: `''` gives
  `PyObject_Str(self)`), a built-in one whose empty spec also means `str(self)` (`str`, `int`,
  `float` subclass instances: Objects/unicodeobject.c:13504-13519 and
  Objects/unicode_formatter.c:1801-1808, :1839-1843, :1899-1900, each through `format_obj`,
  :1778-1789), or any other callable, whose outcome is arbitrary.
* `PyObject_Str`, Objects/object.c:801-841, of an object that is not an exact `str`:
  `type(v).__str__(v)` (`tp_str`, :827), whose non-`str` result raises
  `TypeError("%T.__str__() must return a str, not %T")` (:833-836).

Scope, stated: a `str` object a method returns is described by its text (`SO.other`), not by
whether it is a subclass instance (both are returned as they are, so `str(z)` may be a subclass
instance); the `__format__` lookup always finds one (every class inherits `object.__format__`;
a lookup that raises, or a `__format__` set to a non-callable, is a `call` that raises);
`PyErr_CheckSignals` (:804) and the recursion check (:824) raise only as `__str__` would
(`tp_str` outcome); `str()` of an exact `int` is a parameter (`intStr`: `int.__repr__` with the
`sys.set_int_max_str_digits` limit); `repr` (the module global) is the builtin and `self._key`
is the attribute the constructors stored.
-/

namespace PyLean.Datetime.Zone.Inst

open PyLean PyLean.Datetime.Zone.Tzpath

/-- An object a Python method returned: a `str` (exact or a subclass instance), by its text, or
any other object, by its `%T` (fully qualified type name). -/
inductive Ret where
  | str (t : Str)
  | non (ty : Str)
  deriving DecidableEq

/-- The `__format__` that `type(key)` has. -/
inductive FmtM where
  /-- `object.__format__`: `PyObject_Str(self)` for `''`. -/
  | object
  /-- `str.__format__`, `int.__format__`, `float.__format__` on a subclass instance: for `''`
  the text of `PyObject_Str(self)`, in a new exact `str`. -/
  | viaStr
  /-- Any other `__format__`: the outcome of calling it with `''` (a value or an exception). -/
  | call (r : ZPy Ret)
  deriving DecidableEq

/-- A key object that is neither `None` nor an exact `str` or `int`: its `%T`, whether it is a
`str` subclass instance (`PyUnicode_Check`), its class's `__format__`, the outcome of its class's
`__str__` on it (`tp_str`), and of `repr()`. -/
structure OObj where
  ty : Str
  isStr : Bool
  fmt : FmtM
  str : ZPy Ret
  repr : ZPy SV
  deriving DecidableEq

/-- A key object. -/
inductive KObj where
  | none
  /-- An exact `str`. -/
  | str (t : Str)
  /-- An exact `int`. -/
  | int (n : Int)
  | obj (o : OObj)
  deriving DecidableEq

/-- `PyObject_Str(v)`, Objects/object.c:801-841, for an object that is not an exact `str`:
`tp_str` (:827), whose exception propagates (:830-832) and whose non-`str` result raises
`TypeError('<%T of v>.__str__() must return a str, not <%T of the result>')` (:833-838). -/
def strObj (o : OObj) : ZPy Ret :=
  match o.str with
  | .error e => .error e                                                     -- :830-832
  | .ok (.str t) => .ok (.str t)                                             -- :840
  | .ok (.non ty) =>
    .error (typeErr (o.ty ++ strOf ".__str__() must return a str, not " ++ ty))  -- :833-838

/-- `FORMAT_SIMPLE` (Python/bytecodes.c:5883-5897) through `PyObject_Format(v, NULL)`
(Objects/abstract.c:853-909). `intStr n` is `PyObject_Str` of the exact `int` `n`. -/
def formatSimple (intStr : Int → ZPy Str) : KObj → ZPy (SO KObj)
  | .str t => .ok (.key (.str t))                                            -- bytecodes.c:5893-5895
  | .int n => (intStr n).map .other                                          -- abstract.c:871-873
  | .none => .ok (.other (strOf "None"))   -- object.__format__ → str(None) (not reached by __str__)
  | .obj o => do
    let r ← match o.fmt with                                                 -- abstract.c:883-895
      | .object => strObj o                                                  -- typeobject.c:8512
      | .viaStr => (strObj o).map (fun r => match r with                    -- unicode_formatter.c:1783-1786
          | .str t => .str t
          | .non ty => .non ty)
      | .call r => r
    match r with
    | .str t => .ok (.other t)                                               -- abstract.c:908
    | .non ty =>
      .error (typeErr (o.ty ++ strOf ".__format__() must return a str, not " ++ ty))  -- :898-904

/-- The behaviour of key objects (`KeyOps`): `None` is the `None` key; `format` is
`formatSimple`; C's `PyUnicode_Check` holds for an exact `str` and a `str` subclass instance. -/
def objOps (intStr : Int → ZPy Str) : KeyOps KObj where
  isNone := fun | .none => true | _ => false
  repr := fun
    | .none => .ok (SV.exact (strOf "None"))
    | .str t => .ok (SV.exact (UnicodeObj.unicodeRepr t))
    | .int n => (intStr n).map SV.exact
    | .obj o => o.repr
  fmt := formatSimple intStr
  isStr := fun | .str _ => true | .obj o => o.isStr | _ => false
  tyName := fun
    | .none => strOf "NoneType"
    | .str _ => strOf "str"
    | .int _ => strOf "int"
    | .obj o => o.ty

/-- `ZoneInfo.__str__` of a zone with key `key`: `strPy` over `objOps`. `reprSelf` is
`repr(self)`, the `None` branch's outcome. -/
def strPyObj (intStr : Int → ZPy Str) (key : KObj) (reprSelf : ZPy Str) : ZPy (SO KObj) :=
  strPy (objOps intStr) key reprSelf

/-- What `ZoneInfo.__str__` returns, case by case, for every key object, every `str()` of an
exact `int`, and every outcome of `repr(self)`, written without the model:

* key `None`: `repr(self)` (its text, or its exception);
* an exact `str`: the key object itself;
* an exact `int` `n`: `str(n)` (its text, or the digit-limit `ValueError`);
* any other object whose class's `__format__` is `object.__format__` or a built-in one that
  formats `''` as `str(self)` (a `str`/`int`/`float` subclass that does not override it):
  `__str__`'s exception; its `str` result's text; or, for a non-`str` result,
  `TypeError('<key type>.__str__() must return a str, not <result type>')`;
* any other `__format__`: its exception; its `str` result's text; or, for a non-`str` result,
  `TypeError('<key type>.__format__() must return a str, not <result type>')`. -/
def StrSpec (f : (Int → ZPy Str) → KObj → ZPy Str → ZPy (SO KObj)) : Prop :=
  ∀ (intStr : Int → ZPy Str) (reprSelf : ZPy Str),
    f intStr .none reprSelf = reprSelf.map .other ∧
    (∀ t, f intStr (.str t) reprSelf = .ok (.key (.str t))) ∧
    (∀ n, f intStr (.int n) reprSelf = (intStr n).map .other) ∧
    (∀ o : OObj, (o.fmt = .object ∨ o.fmt = .viaStr) →
      (∀ e, o.str = .error e → f intStr (.obj o) reprSelf = .error e) ∧
      (∀ t, o.str = .ok (.str t) → f intStr (.obj o) reprSelf = .ok (.other t)) ∧
      (∀ ty, o.str = .ok (.non ty) → f intStr (.obj o) reprSelf =
        .error (typeErr (o.ty ++ strOf ".__str__() must return a str, not " ++ ty)))) ∧
    (∀ o : OObj,
      (∀ e, o.fmt = .call (.error e) → f intStr (.obj o) reprSelf = .error e) ∧
      (∀ t, o.fmt = .call (.ok (.str t)) → f intStr (.obj o) reprSelf = .ok (.other t)) ∧
      (∀ ty, o.fmt = .call (.ok (.non ty)) → f intStr (.obj o) reprSelf =
        .error (typeErr (o.ty ++ strOf ".__format__() must return a str, not " ++ ty))))

/-- The whole body of `ZoneInfo.__str__`, for every key. -/
def StrWhole : Prop := StrSpec strPyObj

theorem strWhole_proven : StrWhole := by
  intro intStr reprSelf
  refine ⟨rfl, fun t => rfl, fun n => rfl, fun o hf => ?_, fun o => ?_⟩
  · rcases hf with hf | hf <;>
    refine ⟨fun e h => ?_, fun t h => ?_, fun ty h => ?_⟩ <;>
    simp [strPyObj, strPy, objOps, formatSimple, strObj, hf, h, bind, Except.bind] <;> rfl
  · refine ⟨fun e h => ?_, fun t h => ?_, fun ty h => ?_⟩ <;>
    simp [strPyObj, strPy, objOps, formatSimple, h, bind, Except.bind] <;> rfl

/-! ### Wrong functions the statement rejects -/

/-- A concrete world for the witnesses: `str(n)` is `'n'` in decimal. -/
def intStr0 (n : Int) : ZPy Str := .ok (strOf (toString n))

/-- `repr(self)` of a `from_file` zone. -/
def reprSelf0 : ZPy Str := .ok (strOf "ZoneInfo.from_file(f)")

/-- A `str` subclass instance `SF('x')` whose `__format__` returns `'FMT'`. -/
def sfKey : OObj :=
  ⟨strOf "SF", true, .call (.ok (.str (strOf "FMT"))), .ok (.str (strOf "x")),
    .ok (SV.exact (strOf "'x'"))⟩

/-- An object whose `__format__` returns `7`. -/
def snKey : OObj :=
  ⟨strOf "SN", false, .call (.ok (.non (strOf "int"))), .ok (.str (strOf "s")),
    .ok (SV.exact (strOf "<SN>"))⟩

/-- Returns the key object unformatted (C's `zoneinfo_str`). -/
def strUnformatted (_ : Int → ZPy Str) (key : KObj) (reprSelf : ZPy Str) : ZPy (SO KObj) :=
  match key with
  | .none => reprSelf.map .other
  | k => .ok (.key k)

/-- `str(key)` instead of `format(key, '')` (a `__format__` override ignored). -/
def strViaStr (intStr : Int → ZPy Str) (key : KObj) (reprSelf : ZPy Str) : ZPy (SO KObj) :=
  match key with
  | .obj o => (strObj o).map (fun r => match r with | .str t => .other t | .non ty => .other ty)
  | k => strPyObj intStr k reprSelf

/-- `f"{self._key}"` for a `None` key too (`'None'` instead of `repr(self)`). -/
def strNoneFormatted (intStr : Int → ZPy Str) (key : KObj) (_ : ZPy Str) : ZPy (SO KObj) :=
  formatSimple intStr key

/-- The result of `__format__` not checked: a non-`str` result is used by its type name. -/
def strUnchecked (intStr : Int → ZPy Str) (key : KObj) (reprSelf : ZPy Str) : ZPy (SO KObj) :=
  match key with
  | .obj ⟨_, _, .call (.ok (.non ty)), _, _⟩ => .ok (.other ty)
  | k => strPyObj intStr k reprSelf

/-- Key `5`: `'5'`, not the int object. -/
theorem strSpec_unformatted_rejected : ¬StrSpec strUnformatted := by
  intro H
  have h := (H intStr0 reprSelf0).2.2.1 5
  revert h
  decide +kernel

/-- Key `SF('x')`: `'FMT'`, not `'x'`. -/
theorem strSpec_viaStr_rejected : ¬StrSpec strViaStr := by
  intro H
  have h := ((H intStr0 reprSelf0).2.2.2.2 sfKey).2.1 (strOf "FMT") rfl
  revert h
  decide +kernel

/-- Key `None`: `repr(self)`, not `'None'`. -/
theorem strSpec_noneFormatted_rejected : ¬StrSpec strNoneFormatted := by
  intro H
  have h := (H intStr0 reprSelf0).1
  revert h
  decide +kernel

/-- Key whose `__format__` returns `7`: `TypeError`. -/
theorem strSpec_unchecked_rejected : ¬StrSpec strUnchecked := by
  intro H
  have h := ((H intStr0 reprSelf0).2.2.2.2 snKey).2.2 (strOf "int") rfl
  revert h
  decide +kernel

end PyLean.Datetime.Zone.Inst
