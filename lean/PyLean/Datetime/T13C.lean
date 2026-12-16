import PyLean.Datetime.StrfMemberProps

/-!
`make_freplacement` (Modules/_datetimemodule.c:1863-1874), `make_Zreplacement` (:1820-1860)
with a `str` subclass `tzname()` result, and the `tzinfo` getters `time_tzinfo` (:4649-4654)
and `datetime_tzinfo` (:5426-5431), CPython 3.15.2, against `_wrap_strftime`
(Lib/_pydatetime.py:217-295) and the `tzinfo` properties (Py:1508-1510, :1857-1859).
-/

namespace PyLean.Datetime

open PyLean

/-! ### `make_freplacement` -/

/-- What `make_freplacement` reads of `object`: `PyTime_Check` and `PyDateTime_Check` (true for
subclass instances too; never both, the two layouts conflict) and the struct's microsecond
field (`TIME_GET_MICROSECOND`/`DATE_GET_MICROSECOND`; a C `int`). -/
structure FView where
  isTime : Bool
  isDatetime : Bool
  us : Int
  deriving Repr, DecidableEq

/-- `make_freplacement(object)`, :1863-1874: `sprintf(buf, "%06d", ...)` of the `time`'s
microsecond (:1866-1867), else of the `datetime`'s (:1868-1869), else of 0 (:1870-1871), then
`PyUnicode_FromString` (only `MemoryError`, outside the model). `%06d` of a C `int` is
`padInt 6` (a sign counts towards the width). -/
def makeFreplacementViewC (o : FView) : List Char :=
  if o.isTime then padInt 6 o.us
  else if o.isDatetime then padInt 6 o.us
  else padInt 6 0

/-- The struct of each object `wrap_strftime` runs on. -/
def StrfObj.fView : StrfObj → FView
  | .date => ⟨false, false, 0⟩
  | .time t => ⟨true, false, t.us⟩
  | .dt d => ⟨false, true, d.us⟩

/-- The model `wrap_strftime` calls is this one on the object's struct. -/
theorem makeFreplacementC_view (obj : StrfObj) : makeFreplacementC obj = makeFreplacementViewC obj.fView := by
  cases obj <;> rfl

/-- The six decimal digits of `n < 10**6`, most significant first. -/
def sixDigits (n : Nat) : List Char :=
  [dc (n / 100000), dc (n / 10000 % 10), dc (n / 1000 % 10), dc (n / 100 % 10), dc (n / 10 % 10), dc (n % 10)]

/-- The whole behaviour of `make_freplacement` (`%f`, "Microsecond as a decimal number,
zero-padded to 6 digits", strftime docs): for a `time` or `datetime` (subclass instances
included) with a microsecond `0 <= us < 10**6` (type invariant), the six decimal digits of
`us`; for any other object (a `date`), `'000000'` whatever its struct holds. Through
`wrap_strftime` on 3.15.2: `datetime(2020, 1, 1, 0, 0, 0, 5).strftime('%f|%%f|%%%f')` hands
`'000005|%%f|%%000005'` to `time.strftime` (an escaped `%%f` is not replaced), and
`time(1, 2, 3, 40)` gives `'000040'`. -/
def FreplacementCSpec (f : FView → List Char) : Prop :=
  (∀ (isT isD : Bool) (us : Int), (isT || isD) = true → 0 ≤ us → us < 1000000 →
    f ⟨isT, isD, us⟩ = sixDigits us.toNat) ∧
  (∀ us : Int, f ⟨false, false, us⟩ = "000000".toList)

theorem padInt6 (us : Int) (h0 : 0 ≤ us) (h1 : us < 1000000) : padInt 6 us = sixDigits us.toNat := by
  unfold padInt sixDigits
  rw [if_neg (by omega)]
  exact padNat6 _ (by omega)

theorem freplacementC_proven : FreplacementCSpec makeFreplacementViewC := by
  refine ⟨fun isT isD us h h0 h1 => ?_, fun _ => rfl⟩
  cases isT <;> cases isD <;> simp at h <;> simp [makeFreplacementViewC, padInt6 us h0 h1]

/-- `%f`, `%%f` and `%%%f` through the whole `wrap_strftime` loop (3.15.2: the format handed on
is `'000005|%%f|%%000005'`). -/
theorem freplacement_wrap (norm : Bool) :
    wrapStrftimeC emptyEnv (.dt ⟨2020, 1, 1, 0, 0, 0, 5, 0, none⟩) "%f|%%f|%%%f".toList [2020, 1, 1] 2020 norm =
      .ok "000005|%%f|%%000005".toList ∧
    wrapStrftimeC emptyEnv (.time ⟨1, 2, 3, 40, 0, none⟩) "%f".toList [1900, 1, 1] 1900 norm =
      .ok "000040".toList := by
  cases norm <;> decide

/-- Wrong function: `%d`, no padding. -/
def freplWrongNoPad (o : FView) : List Char :=
  if o.isTime || o.isDatetime then showInt o.us else showInt 0
/-- Wrong function: milliseconds, `%03d` of `us // 1000`. -/
def freplWrongMs (o : FView) : List Char :=
  if o.isTime || o.isDatetime then padInt 3 (o.us / 1000) else padInt 3 0
/-- Wrong function: the struct's microsecond read for every object. -/
def freplWrongAny (o : FView) : List Char := padInt 6 o.us
/-- Wrong function: the `time` branch gives 0 (only `PyDateTime_Check`). -/
def freplWrongTime (o : FView) : List Char := if o.isDatetime then padInt 6 o.us else padInt 6 0

theorem freplWrongNoPad_rejected : ¬ FreplacementCSpec freplWrongNoPad := by
  intro h; have := h.1 false true 5 rfl (by decide) (by decide); revert this; decide
theorem freplWrongMs_rejected : ¬ FreplacementCSpec freplWrongMs := by
  intro h; have := h.1 false true 5 rfl (by decide) (by decide); revert this; decide
theorem freplWrongAny_rejected : ¬ FreplacementCSpec freplWrongAny := by
  intro h; have := h.2 5; revert this; decide
theorem freplWrongTime_rejected : ¬ FreplacementCSpec freplWrongTime := by
  intro h; have := h.1 true false 40 rfl (by decide) (by decide); revert this; decide

/-- The object `_wrap_strftime` runs on, with its class's own `microsecond` (`none`: the
inherited one, or for a `date` none at all; `some r`: a class attribute or property and what
reading it gives, an int or an exception). -/
structure FSubj where
  obj : StrfObj
  microOv : Option (Py Int) := none

/-- `getattr(object, 'microsecond', 0)` (Py:236-238): the override, else the attribute of a
`time`/`datetime` (its field), else the default 0 for a `date`. -/
def FSubj.attrPy (s : FSubj) : Py Int :=
  match s.microOv with
  | some r => r
  | none => .ok s.obj.microsecond

/-- `'%06d' % getattr(object, 'microsecond', 0)`, Py:236-238, for an int attribute. -/
def freplacePy (s : FSubj) : Py (List Char) := do return padInt 6 (← s.attrPy)

/-- The twins agree on `%f` for every object whose class keeps the inherited `microsecond`. -/
def FreplacementTwins : Prop :=
  ∀ obj : StrfObj, freplacePy ⟨obj, none⟩ = .ok (makeFreplacementViewC obj.fView)

theorem freplacementTwins_proven : FreplacementTwins := by
  intro obj; cases obj <;> rfl

/-- The broad twin: `%f` agrees for every object, a subclass defining `microsecond` included. -/
def FreplacementOverrideTwins : Prop :=
  ∀ s : FSubj, freplacePy s = .ok (makeFreplacementViewC s.obj.fView)

/-- `class D(date): microsecond = 7`: `D(2020, 1, 1).strftime('%f')` is `'000007'` in Python
(`getattr` finds the class attribute) and `'000000'` in C (not a `time` or `datetime`); the
same on 3.15.2, and a `datetime` subclass with a `microsecond` property returning 42 gives
`'000042'` in Python, the struct's `'000005'` in C. -/
theorem freplacementOverrideTwins_refuted : ¬ FreplacementOverrideTwins := by
  intro h; have := h ⟨.date, some (.ok 7)⟩; revert this; decide

/-! ### `make_Zreplacement` with a `str` subclass -/

theorem t13_throw {α : Type} (e : PyExc) : (throw e : Py α) = .error e := rfl

/-- What `str.replace` called through `PyObject_CallMethod(temp, "replace", ...)` returns: a
string (`PyUnicode_Check`: a `str` or subclass instance, its text) or an object of another type
(its type name). -/
inductive ReplObj where
  | str (s : List Char)
  | other (ty : String)
  deriving Repr, DecidableEq

/-- What the tzinfo's `tzname()` returned: `None`, an exact `str`, a `str` subclass instance
with the outcome of its own `replace('%', '%%')` (`none`: the class keeps `str.replace`), or an
object of another type. -/
inductive TznameObj where
  | none
  | str (s : List Char)
  | strSub (s : List Char) (replace : Option (Py ReplObj))
  | other (ty : String)

/-- `call_tzname(tzinfo, tzinfoarg)`'s check, :1609-1618: `None` passes, a non-`str`
(`PyUnicode_Check` fails) is `TypeError`, a `str` or subclass instance is returned as is. -/
def callTznameObjC : TznameObj → Py (Option TznameObj)
  | .none => .ok none
  | .other ty => .error (.typeError s!"tzinfo.tzname() must return None or a string, not '{ty}'")
  | x => .ok (some x)

/-- `PyObject_CallMethod(temp, "replace", "ss", "%", "%%")`, :1846: `str.replace` for an exact
`str` or a subclass that keeps it, else the subclass's own method. -/
def callReplaceC : TznameObj → Py ReplObj
  | .strSub _ (some r) => r
  | .strSub s none => .ok (.str (escapePercent s))
  | .str s => .ok (.str (escapePercent s))
  | _ => .ok (.str [])

/-- `make_Zreplacement(object, tzinfoarg)`, :1820-1860, on the struct (`get_tzinfo_member`,
:1823) and the tzinfo's `tzname(tzinfoarg)` call `call` (:1832): `""` for a `NULL` or
`Py_None` member (:1828-1829); the call's exception (:1833-1834); `""` for `None`
(:1835-1838); then `replace('%', '%%')` (:1846), its exception (:1848-1849), and
`TypeError('tzname.replace() did not return a string')` when the result fails
`PyUnicode_Check` (:1850-1854). -/
def makeZreplacementObjC (o : TzMemberView) (call : Tz → Py TznameObj) : Py (List Char) :=
  match getTzinfoMemberC o with
  | none | some none => .ok []
  | some (some tz) => do
    let temp ← callTznameObjC (← call tz)
    match temp with
    | none => return []
    | some temp =>
      match ← callReplaceC temp with
      | .str s => return s
      | .other _ => throw (.typeError "tzname.replace() did not return a string")

/-- `tzname()`'s result in the narrower `NameRet` of `TzEnv` (an exact `str`). -/
def NameRet.obj : NameRet → TznameObj
  | .none => .none
  | .str s => .str s.toList
  | .other ty => .other ty

/-- The model used inside `wrap_strftime` is this one for an exact `str` result. -/
theorem makeZreplacementViewC_obj (env : TzEnv) (o : TzMemberView) (arg : Option DT) :
    makeZreplacementViewC env o arg = makeZreplacementObjC o (fun tz => NameRet.obj <$> tzTznameRawC env tz arg) := by
  unfold makeZreplacementViewC makeZreplacementObjC
  cases h1 : getTzinfoMemberC o with
  | none => rfl
  | some x =>
    cases x with
    | none => rfl
    | some tz =>
      cases h : tzTznameRawC env tz arg with
      | error e => simp [h, Functor.map, Except.map, bind, Except.bind]
      | ok r =>
        cases r <;> simp [h, Functor.map, Except.map, callTznameCheckC, callTznameObjC, callReplaceC,
          NameRet.obj, bind, Except.bind, pure, Except.pure]

/-- The whole behaviour of `make_Zreplacement` for every struct and every outcome of the
`tzname()` call: `""` without a tzinfo member or with `None` there (no call); the call's
exception; `""` for `None`; `TypeError('tzinfo.tzname() must return None or a string, not
...')` for a non-`str`; an exact `str` (or a subclass that keeps `str.replace`) with every `%`
doubled; a `str` subclass with its own `replace`: that method's exception, its string result as
it is, or `TypeError('tzname.replace() did not return a string')` for another type. On 3.15.2,
`time(tzinfo=Z()).strftime('%Z')` with `tzname()` returning `S('a%b')` whose `replace` returns
`5` raises that `TypeError`; one returning `'Q%'` gives `'Q%'`. -/
def ZreplacementCSpec (f : TzMemberView → (Tz → Py TznameObj) → Py (List Char)) : Prop :=
  (∀ o call, getTzinfoMemberC o = none ∨ getTzinfoMemberC o = some none → f o call = .ok []) ∧
  (∀ o call tz, getTzinfoMemberC o = some (some tz) →
    (∀ e, call tz = .error e → f o call = .error e) ∧
    (call tz = .ok .none → f o call = .ok []) ∧
    (∀ ty, call tz = .ok (.other ty) →
      f o call = .error (.typeError s!"tzinfo.tzname() must return None or a string, not '{ty}'")) ∧
    (∀ s, call tz = .ok (.str s) → f o call = .ok (escapePercent s)) ∧
    (∀ s, call tz = .ok (.strSub s none) → f o call = .ok (escapePercent s)) ∧
    (∀ s e, call tz = .ok (.strSub s (some (.error e))) → f o call = .error e) ∧
    (∀ s r, call tz = .ok (.strSub s (some (.ok (.str r)))) → f o call = .ok r) ∧
    (∀ s ty, call tz = .ok (.strSub s (some (.ok (.other ty)))) →
      f o call = .error (.typeError "tzname.replace() did not return a string")))

theorem zreplacementC_proven : ZreplacementCSpec makeZreplacementObjC := by
  refine ⟨fun o call h => ?_, fun o call tz h => ?_⟩
  · rcases h with h | h <;> simp [makeZreplacementObjC, h]
  · refine ⟨fun e hc => ?_, fun hc => ?_, fun ty hc => ?_, fun s hc => ?_, fun s hc => ?_,
      fun s e hc => ?_, fun s r hc => ?_, fun s ty hc => ?_⟩ <;>
      simp [makeZreplacementObjC, h, hc, callTznameObjC, callReplaceC, bind, Except.bind, pure, Except.pure, t13_throw]

/-- A member view of an aware `time`. -/
def awareTime (tz : Tz) : TzMemberView := ⟨false, true, true, some tz⟩

/-- Wrong function: `str.replace` for every string (the subclass's method never called). -/
def zreplWrongExact (o : TzMemberView) (call : Tz → Py TznameObj) : Py (List Char) :=
  makeZreplacementObjC o (fun tz => (fun r => match r with
    | .strSub s _ => .strSub s none | x => x) <$> call tz)
/-- Wrong function: no `PyUnicode_Check` of the replacement (another type becomes `""`). -/
def zreplWrongNoCheck (o : TzMemberView) (call : Tz → Py TznameObj) : Py (List Char) :=
  makeZreplacementObjC o (fun tz => (fun r => match r with
    | .strSub s (some (.ok (.other _))) => .strSub s (some (.ok (.str []))) | x => x) <$> call tz)
/-- Wrong function: `%` not doubled. -/
def zreplWrongNoEscape (o : TzMemberView) (call : Tz → Py TznameObj) : Py (List Char) :=
  makeZreplacementObjC o (fun tz => (fun r => match r with
    | .str s => .strSub s (some (.ok (.str s))) | x => x) <$> call tz)

theorem zreplWrongExact_rejected : ¬ ZreplacementCSpec zreplWrongExact := by
  intro h
  have := (h.2 (awareTime tzUTC) (fun _ => .ok (.strSub ['a'] (some (.ok (.str ['Q', '%']))))) tzUTC rfl).2.2.2.2.2.2.1
    ['a'] ['Q', '%'] rfl
  revert this; decide
theorem zreplWrongNoCheck_rejected : ¬ ZreplacementCSpec zreplWrongNoCheck := by
  intro h
  have := (h.2 (awareTime tzUTC) (fun _ => .ok (.strSub ['a'] (some (.ok (.other "int"))))) tzUTC rfl).2.2.2.2.2.2.2
    ['a'] "int" rfl
  revert this; decide
theorem zreplWrongNoEscape_rejected : ¬ ZreplacementCSpec zreplWrongNoEscape := by
  intro h
  have := (h.2 (awareTime tzUTC) (fun _ => .ok (.str ['%'])) tzUTC rfl).2.2.2.1 ['%'] rfl
  revert this; decide

/-- `_wrap_strftime`'s `%Z` (Py:264-272) for an object whose class keeps `tzname`, given the
outcome of the tzinfo's `tzname()`: `datetime.tzname()`/`time.tzname()` check it with
`_check_tzname` (Py:555-558, `isinstance(name, str)`), `None` gives `""`, else
`s.replace('%', '%%')` (the subclass's own method if any), unchecked: a non-`str` value is only
rejected by the `"".join(newformat)` at Py:294 (`TypeError`). The value is that replacement. -/
def ZreplPy (r : Py TznameObj) : Py ReplObj := do
  match ← r with
  | .none => return .str []
  | .other ty => throw (.typeError s!"tzinfo.tzname() must return None or string, not '{ty}'")
  | x => callReplaceC x

/-- The twins agree on `%Z` for every object whose class keeps `tzname` and every `tzname()`
outcome (a `str` subclass with its own `replace` included), up to when a non-`str` replacement
is reported: C's replacement is Python's when that is a `str`; when Python's is another type, C
raises `TypeError` at once and Python's `"".join` raises `TypeError` later; every other
exception is the same, or of the same class (the `tzname()` type check, whose texts differ:
"a string" in C, "string" in Python). -/
def ZreplacementTwins : Prop :=
  ∀ (tz : Tz) (r : Py TznameObj),
    let c := makeZreplacementObjC (awareTime tz) (fun _ => r)
    let p := ZreplPy r
    (∀ s, p = .ok (.str s) → c = .ok s) ∧
    (∀ ty, p = .ok (.other ty) → c.raises "TypeError") ∧
    (∀ e, p = .error e → ∃ e', c = .error e' ∧ e'.className = e.className)

theorem zreplacementTwins_proven : ZreplacementTwins := by
  intro tz r
  refine ⟨fun s hp => ?_, fun ty hp => ?_, fun e hp => ?_⟩
  · cases r with
    | error e => simp [ZreplPy, bind, Except.bind, t13_throw] at hp
    | ok x =>
      cases x with
      | none => simp [ZreplPy, bind, Except.bind, pure, Except.pure, t13_throw] at hp; subst hp; rfl
      | other ty => simp [ZreplPy, bind, Except.bind, t13_throw] at hp
      | str s' =>
        simp [ZreplPy, callReplaceC, bind, Except.bind, pure, Except.pure, t13_throw] at hp
        subst hp; rfl
      | strSub s' rep =>
        cases rep with
        | none =>
          simp [ZreplPy, callReplaceC, bind, Except.bind, pure, Except.pure, t13_throw] at hp
          subst hp; rfl
        | some rr =>
          simp [ZreplPy, callReplaceC, bind, Except.bind, t13_throw] at hp
          simp [makeZreplacementObjC, awareTime, getTzinfoMemberC, callTznameObjC, callReplaceC, hp,
            bind, Except.bind, pure, Except.pure, t13_throw]
  · cases r with
    | error e => simp [ZreplPy, bind, Except.bind, t13_throw] at hp
    | ok x =>
      cases x with
      | none => simp [ZreplPy, bind, Except.bind, pure, Except.pure, t13_throw] at hp
      | other ty' => simp [ZreplPy, bind, Except.bind, t13_throw] at hp
      | str s' => simp [ZreplPy, callReplaceC, bind, Except.bind, pure, Except.pure, t13_throw] at hp
      | strSub s' rep =>
        cases rep with
        | none => simp [ZreplPy, callReplaceC, bind, Except.bind, pure, Except.pure, t13_throw] at hp
        | some rr =>
          simp [ZreplPy, callReplaceC, bind, Except.bind, t13_throw] at hp
          refine ⟨PyExc.typeError "tzname.replace() did not return a string", ?_, rfl⟩
          simp [makeZreplacementObjC, awareTime, getTzinfoMemberC, callTznameObjC, callReplaceC, hp,
            bind, Except.bind, pure, Except.pure, t13_throw]
  · cases r with
    | error e0 =>
      simp [ZreplPy, bind, Except.bind, t13_throw] at hp; subst hp
      exact ⟨_, by simp [makeZreplacementObjC, awareTime, getTzinfoMemberC, bind, Except.bind, t13_throw], rfl⟩
    | ok x =>
      cases x with
      | none => simp [ZreplPy, bind, Except.bind, pure, Except.pure, t13_throw] at hp
      | other ty' =>
        simp [ZreplPy, bind, Except.bind, t13_throw] at hp; subst hp
        exact ⟨PyExc.typeError s!"tzinfo.tzname() must return None or a string, not '{ty'}'", rfl, rfl⟩
      | str s' => simp [ZreplPy, callReplaceC, bind, Except.bind, pure, Except.pure, t13_throw] at hp
      | strSub s' rep =>
        cases rep with
        | none => simp [ZreplPy, callReplaceC, bind, Except.bind, pure, Except.pure, t13_throw] at hp
        | some rr =>
          simp [ZreplPy, callReplaceC, bind, Except.bind, t13_throw] at hp
          exact ⟨e, by simp [makeZreplacementObjC, awareTime, getTzinfoMemberC, callTznameObjC,
            callReplaceC, hp, bind, Except.bind, t13_throw], rfl⟩

/-! ### `time_tzinfo`, `datetime_tzinfo` -/

/-- `time_tzinfo`, :4649-4654, and `datetime_tzinfo`, :5426-5431 (the same body):
`HASTZINFO(self) ? self->tzinfo : Py_None`. The `tzinfo` member exists only in the aware
layout (`tp_alloc(type, aware)`); `member` is what lies there, never read for a naive struct
(`none` is `Py_None`). -/
def tzinfoGetC (hastzinfo : Bool) (member : Option Tz) : Option Tz :=
  if hastzinfo then member else none

/-- The struct the constructors build for a `tzinfo` argument `tz` (`none`: `None`):
`new_time_ex2` (:1322, :1333-1338), `new_datetime_ex2` (:1214, :1228-1240),
`time_from_pickle` (:4681, :4694-4697) and `datetime_from_pickle` (:5458, :5471-5474) all set
`hastzinfo = (tzinfo != Py_None)` and the member only when aware; the naive layout's `member`
is whatever follows the struct (`junk`). -/
def tzSlotOf (tz : Option Tz) (junk : Option Tz) : Bool × Option Tz :=
  match tz with
  | some t => (true, some t)
  | none => (false, junk)

/-- The `tzinfo` property, Py:1508-1510 (`time`) and :1857-1859 (`datetime`): `self._tzinfo`,
the constructor's argument. -/
def tzinfoGetPy (tz : Option Tz) : Option Tz := tz

/-- The whole behaviour of the C `tzinfo` getters: a naive struct (`hastzinfo` 0) gives `None`
whatever lies where an aware struct keeps the member, an aware one its member; so for every
`tzinfo` argument of every constructor (and of unpickling) the getter returns that argument
(`None` for `None`), as the Python property does. On 3.15.2 `time().tzinfo` is `None` and
`time(tzinfo=timezone.utc).tzinfo` is `timezone.utc`. -/
def TzinfoGetCSpec (f : Bool → Option Tz → Option Tz) : Prop :=
  (∀ junk, f false junk = none) ∧
  (∀ m, f true m = m) ∧
  (∀ tz junk, f (tzSlotOf tz junk).1 (tzSlotOf tz junk).2 = tzinfoGetPy tz)

theorem tzinfoGetC_proven : TzinfoGetCSpec tzinfoGetC := by
  refine ⟨fun _ => rfl, fun _ => rfl, fun tz junk => ?_⟩
  cases tz <;> rfl

/-- Wrong function: the member read without the `HASTZINFO` test. -/
def tzinfoGetWrongMember (_h : Bool) (m : Option Tz) : Option Tz := m
/-- Wrong function: always `None`. -/
def tzinfoGetWrongNone (_h : Bool) (_m : Option Tz) : Option Tz := none
/-- Wrong function: the test inverted. -/
def tzinfoGetWrongNeg (h : Bool) (m : Option Tz) : Option Tz := if h then none else m

theorem tzinfoGetWrongMember_rejected : ¬ TzinfoGetCSpec tzinfoGetWrongMember := by
  intro h; have := h.1 (some tzUTC); revert this; decide
theorem tzinfoGetWrongNone_rejected : ¬ TzinfoGetCSpec tzinfoGetWrongNone := by
  intro h; have := h.2.1 (some tzUTC); revert this; decide
theorem tzinfoGetWrongNeg_rejected : ¬ TzinfoGetCSpec tzinfoGetWrongNeg := by
  intro h; have := h.2.1 (some tzUTC); revert this; decide

/-! ### Closed statements for the registry -/

def FreplacementCWhole : Prop := FreplacementCSpec makeFreplacementViewC
theorem freplacementCWhole_holds : FreplacementCWhole := freplacementC_proven
def ZreplacementCWhole : Prop := ZreplacementCSpec makeZreplacementObjC
theorem zreplacementCWhole_holds : ZreplacementCWhole := zreplacementC_proven
def TzinfoGetCWhole : Prop := TzinfoGetCSpec tzinfoGetC
theorem tzinfoGetCWhole_holds : TzinfoGetCWhole := tzinfoGetC_proven

end PyLean.Datetime
