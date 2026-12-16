import PyLean.Datetime.StrfMemberProps

/-!
`make_freplacement` (Modules/_datetimemodule.c:1863-1874), `make_Zreplacement` (:1820-1860)
with a `str` subclass `tzname()` result, and the `tzinfo` getters `time_tzinfo` (:4649-4654)
and `datetime_tzinfo` (:5426-5431), CPython 3.15.2, against `_wrap_strftime`
(Lib/_pydatetime.py:217-295) and the `tzinfo` properties (Py:1506-1509, :1856-1859).
-/

namespace PyLean.Datetime

open PyLean

/-! ### `make_freplacement` -/

/-- What `make_freplacement` reads of `object`: `PyTime_Check` and `PyDateTime_Check` (true for
subclass instances too; never both, the two layouts conflict) and the three microsecond bytes of
the struct (`data[3..5]` of a `time`, `data[7..9]` of a `datetime`). They are whatever the
object was built with: the constructors check `0 <= us < 10**6` (`check_time_args`), but the
pickle-state path (`time_new`/`datetime_new` with a `bytes` or `str` state, :4710-4749,
:5487-5526) copies the bytes unchecked (`time_from_pickle` :4678-4707, `datetime_from_pickle`
:5455-5484), so every byte triple occurs: on 3.15.2 `time(b'\x00\x00\x00\x0fB@').microsecond`
is `1000000` and `datetime(b'\x07\xb2\x01\x01\x00\x00\x00\xff\xff\xff').microsecond` is
`16777215`. -/
structure FView where
  isTime : Bool
  isDatetime : Bool
  b0 : Fin 256
  b1 : Fin 256
  b2 : Fin 256
  deriving Repr, DecidableEq

/-- `TIME_GET_MICROSECOND`/`DATE_GET_MICROSECOND` (Include/datetime.h:130-133, :142-145):
`(data[i] << 16) | (data[i+1] << 8) | data[i+2]` on `unsigned char`s promoted to `int`; the
shifted bytes do not overlap, so `|` is `+`. Always `0 <= us < 2**24`. -/
def FView.usField (o : FView) : Int := ((o.b0.val * 65536 + o.b1.val * 256 + o.b2.val : Nat) : Int)

/-- `make_freplacement(object)`, :1863-1874: `sprintf(buf, "%06d", ...)` of the `time`'s
microsecond (:1866-1867), else of the `datetime`'s (:1868-1869), else of 0 (:1870-1871), then
`PyUnicode_FromString` (only `MemoryError`, outside the model). `%06d` of a C `int` is
`padInt 6` (zero padded to at least six characters, a sign counting towards the width; more
digits are all printed). -/
def makeFreplacementViewC (o : FView) : List Char :=
  if o.isTime then padInt 6 o.usField
  else if o.isDatetime then padInt 6 o.usField
  else padInt 6 0

/-- The three bytes of a microsecond value `0 <= us < 2**24`, as the struct stores them. -/
def usBytes (us : Int) : Fin 256 × Fin 256 × Fin 256 :=
  let n := us.toNat
  (⟨n / 65536 % 256, Nat.mod_lt _ (by decide)⟩, ⟨n / 256 % 256, Nat.mod_lt _ (by decide)⟩,
    ⟨n % 256, Nat.mod_lt _ (by decide)⟩)

/-- The struct of each object `wrap_strftime` runs on (a `date` has no microsecond bytes;
`make_freplacement` never reads them, any value will do). -/
def StrfObj.fView : StrfObj → FView
  | .date => ⟨false, false, 0, 0, 0⟩
  | .time t => ⟨true, false, (usBytes t.us).1, (usBytes t.us).2.1, (usBytes t.us).2.2⟩
  | .dt d => ⟨false, true, (usBytes d.us).1, (usBytes d.us).2.1, (usBytes d.us).2.2⟩

theorem usBytes_field (us : Int) (h0 : 0 ≤ us) (h1 : us < 2 ^ 24) (isT isD : Bool) :
    FView.usField ⟨isT, isD, (usBytes us).1, (usBytes us).2.1, (usBytes us).2.2⟩ = us := by
  simp only [FView.usField, usBytes]
  omega

/-- The model `wrap_strftime` calls is this one on the object's struct, for every microsecond a
struct can hold (`0 <= us < 2**24`, three bytes; type invariant). -/
theorem makeFreplacementC_view (obj : StrfObj) (h0 : 0 ≤ obj.microsecond) (h1 : obj.microsecond < 2 ^ 24) :
    makeFreplacementC obj = makeFreplacementViewC obj.fView := by
  cases obj with
  | date => rfl
  | time t =>
    simp only [StrfObj.microsecond] at h0 h1
    simp only [makeFreplacementC, StrfObj.microsecond, StrfObj.fView, makeFreplacementViewC, ite_true]
    rw [usBytes_field t.us h0 h1]
  | dt d =>
    simp only [StrfObj.microsecond] at h0 h1
    simp only [makeFreplacementC, StrfObj.microsecond, StrfObj.fView, makeFreplacementViewC,
      Bool.false_eq_true, ite_false, ite_true]
    rw [usBytes_field d.us h0 h1]

/-- The microsecond the bytes `b0 b1 b2` stand for, most significant first. -/
def usOf (b0 b1 b2 : Fin 256) : Nat := b0.val * 65536 + b1.val * 256 + b2.val

/-- The six decimal digits of `n < 10**6`, most significant first. -/
def sixDigits (n : Nat) : List Char :=
  [dc (n / 100000), dc (n / 10000 % 10), dc (n / 1000 % 10), dc (n / 100 % 10), dc (n / 10 % 10), dc (n % 10)]

/-- The seven decimal digits of `10**6 <= n < 10**7`. -/
def sevenDigits (n : Nat) : List Char :=
  [dc (n / 1000000), dc (n / 100000 % 10), dc (n / 10000 % 10), dc (n / 1000 % 10), dc (n / 100 % 10),
    dc (n / 10 % 10), dc (n % 10)]

/-- The eight decimal digits of `10**7 <= n < 10**8`. -/
def eightDigits (n : Nat) : List Char :=
  [dc (n / 10000000), dc (n / 1000000 % 10), dc (n / 100000 % 10), dc (n / 10000 % 10), dc (n / 1000 % 10),
    dc (n / 100 % 10), dc (n / 10 % 10), dc (n % 10)]

/-- The whole behaviour of `make_freplacement` (`%f`; "Microsecond as a decimal number,
zero-padded to 6 digits", strftime docs; C's `"%06d"`): for a `time` or `datetime` (subclass
instances included) and every microsecond byte triple its struct can hold, so every `n` in
`0..2**24-1` (the pickle-state constructors do not check `n < 10**6`), the decimal digits of `n`
zero-padded to six: six digits below `10**6`, all seven below `10**7`, all eight above (never
cut to six, never reduced modulo `10**6`); for any other object (a `date`), `'000000'` whatever
its struct holds. On 3.15.2: `time(b'\x00\x00\x00\x0fB@').strftime('%f')` is `'1000000'`
(with `time.strftime` replaced by the identity) and the `datetime` with bytes `ff ff ff` gives
`'16777215'`; through `wrap_strftime`, `datetime(2020, 1, 1, 0, 0, 0, 5).strftime('%f|%%f|%%%f')`
hands `'000005|%%f|%%000005'` to `time.strftime`, and `time(1, 2, 3, 40)` gives `'000040'`. -/
def FreplacementCSpec (f : FView → List Char) : Prop :=
  (∀ (isT isD : Bool) (b0 b1 b2 : Fin 256), (isT || isD) = true →
    (usOf b0 b1 b2 < 1000000 → f ⟨isT, isD, b0, b1, b2⟩ = sixDigits (usOf b0 b1 b2)) ∧
    (1000000 ≤ usOf b0 b1 b2 → usOf b0 b1 b2 < 10000000 →
      f ⟨isT, isD, b0, b1, b2⟩ = sevenDigits (usOf b0 b1 b2)) ∧
    (10000000 ≤ usOf b0 b1 b2 → f ⟨isT, isD, b0, b1, b2⟩ = eightDigits (usOf b0 b1 b2))) ∧
  (∀ b0 b1 b2 : Fin 256, f ⟨false, false, b0, b1, b2⟩ = "000000".toList) ∧
  f ⟨true, false, 15, 66, 64⟩ = "1000000".toList ∧
  f ⟨false, true, 255, 255, 255⟩ = "16777215".toList

theorem padInt6 (us : Int) (h0 : 0 ≤ us) (h1 : us < 1000000) : padInt 6 us = sixDigits us.toNat := by
  unfold padInt sixDigits
  rw [if_neg (by omega)]
  exact padNat6 _ (by omega)

theorem natDigits_len_pos (k : Nat) : 0 < (natDigits k).length := by
  unfold natDigits
  rw [natDigitsAux]
  simp

/-- `'%01d'` and `'%02d'` agree from two digits on. -/
theorem padNat12 (m : Nat) (h : 10 ≤ m) : padNat 1 m = padNat 2 m := by
  have hl : 2 ≤ (natDigits m).length := by
    rw [natDigits_big m (by omega)]
    simp only [List.length_append, List.length_cons, List.length_nil]
    have := natDigits_len_pos (m / 10)
    omega
  unfold padNat
  simp only
  rw [show 1 - (natDigits m).length = 0 by omega, show 2 - (natDigits m).length = 0 by omega]

theorem padNat6_seven (n : Nat) (h0 : 1000000 ≤ n) (h1 : n < 10000000) : padNat 6 n = sevenDigits n := by
  rw [padNat_step 6 n (by omega), padNat_step 5 _ (by omega), padNat_step 4 _ (by omega),
    padNat_step 3 _ (by omega), padNat_step 2 _ (by omega)]
  rw [padNat12 _ (by omega), padNat_step 2 _ (by omega), padNat_one _ (by omega)]
  simp only [sevenDigits, List.cons_append, List.nil_append, List.append_assoc]
  rw [show n / 10 / 10 / 10 / 10 / 10 / 10 = n / 1000000 by omega,
    show n / 10 / 10 / 10 / 10 / 10 % 10 = n / 100000 % 10 by omega,
    show n / 10 / 10 / 10 / 10 % 10 = n / 10000 % 10 by omega,
    show n / 10 / 10 / 10 % 10 = n / 1000 % 10 by omega, show n / 10 / 10 % 10 = n / 100 % 10 by omega]

theorem padNat6_eight (n : Nat) (h0 : 10000000 ≤ n) (h1 : n < 100000000) : padNat 6 n = eightDigits n := by
  rw [padNat_step 6 n (by omega), padNat_step 5 _ (by omega), padNat_step 4 _ (by omega),
    padNat_step 3 _ (by omega), padNat_step 2 _ (by omega)]
  rw [padNat12 _ (by omega), padNat_step 2 _ (by omega), padNat12 _ (by omega), padNat_step 2 _ (by omega),
    padNat_one _ (by omega)]
  simp only [eightDigits, List.cons_append, List.nil_append, List.append_assoc]
  rw [show n / 10 / 10 / 10 / 10 / 10 / 10 / 10 = n / 10000000 by omega,
    show n / 10 / 10 / 10 / 10 / 10 / 10 % 10 = n / 1000000 % 10 by omega,
    show n / 10 / 10 / 10 / 10 / 10 % 10 = n / 100000 % 10 by omega,
    show n / 10 / 10 / 10 / 10 % 10 = n / 10000 % 10 by omega,
    show n / 10 / 10 / 10 % 10 = n / 1000 % 10 by omega, show n / 10 / 10 % 10 = n / 100 % 10 by omega]

theorem usOf_lt (b0 b1 b2 : Fin 256) : usOf b0 b1 b2 < 2 ^ 24 := by
  have := b0.isLt; have := b1.isLt; have := b2.isLt
  unfold usOf; omega

theorem freplacementC_proven : FreplacementCSpec makeFreplacementViewC := by
  refine ⟨fun isT isD b0 b1 b2 h => ?_, fun _ _ _ => rfl, by decide, by decide⟩
  have hlt := usOf_lt b0 b1 b2
  have hf : makeFreplacementViewC ⟨isT, isD, b0, b1, b2⟩ = padNat 6 (usOf b0 b1 b2) := by
    have e : makeFreplacementViewC ⟨isT, isD, b0, b1, b2⟩ = padInt 6 (usOf b0 b1 b2 : Int) := by
      cases isT <;> cases isD <;> simp at h <;> rfl
    rw [e]; unfold padInt; rw [if_neg (by omega)]; rfl
  refine ⟨fun h1 => ?_, fun h0 h1 => ?_, fun h0 => ?_⟩
  · rw [hf]; exact padNat6 _ h1
  · rw [hf]; exact padNat6_seven _ h0 h1
  · rw [hf]; exact padNat6_eight _ h0 (by omega)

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
  if o.isTime || o.isDatetime then showInt o.usField else showInt 0
/-- Wrong function: milliseconds, `%03d` of `us // 1000`. -/
def freplWrongMs (o : FView) : List Char :=
  if o.isTime || o.isDatetime then padInt 3 (o.usField / 1000) else padInt 3 0
/-- Wrong function: the struct's microsecond read for every object. -/
def freplWrongAny (o : FView) : List Char := padInt 6 o.usField
/-- Wrong function: the `time` branch gives 0 (only `PyDateTime_Check`). -/
def freplWrongTime (o : FView) : List Char := if o.isDatetime then padInt 6 o.usField else padInt 6 0
/-- Wrong function: the microsecond reduced modulo `10**6` (the last six digits). -/
def freplWrongMod (o : FView) : List Char :=
  if o.isTime || o.isDatetime then padInt 6 (o.usField % 1000000) else padInt 6 0
/-- Wrong function: at most six characters (`%.6s` of `%06d`). -/
def freplWrongCut (o : FView) : List Char :=
  if o.isTime || o.isDatetime then (padInt 6 o.usField).take 6 else padInt 6 0
/-- Wrong function: clamped to `999999`. -/
def freplWrongClamp (o : FView) : List Char :=
  if o.isTime || o.isDatetime then padInt 6 (min o.usField 999999) else padInt 6 0
/-- Wrong function: the bytes read least significant first. -/
def freplWrongEndian (o : FView) : List Char :=
  if o.isTime || o.isDatetime then padInt 6 ((o.b2.val * 65536 + o.b1.val * 256 + o.b0.val : Nat) : Int)
  else padInt 6 0

theorem freplWrongNoPad_rejected : ¬ FreplacementCSpec freplWrongNoPad := by
  intro h; have := (h.1 false true 0 0 5 rfl).1 (by decide); revert this; decide
theorem freplWrongMs_rejected : ¬ FreplacementCSpec freplWrongMs := by
  intro h; have := (h.1 false true 0 0 5 rfl).1 (by decide); revert this; decide
theorem freplWrongAny_rejected : ¬ FreplacementCSpec freplWrongAny := by
  intro h; have := h.2.1 0 0 5; revert this; decide
theorem freplWrongTime_rejected : ¬ FreplacementCSpec freplWrongTime := by
  intro h; have := (h.1 true false 0 0 40 rfl).1 (by decide); revert this; decide
/-- `time(b'\x00\x00\x00\x0fB@')`: `'1000000'` on 3.15.2, `'000000'` modulo `10**6`. -/
theorem freplWrongMod_rejected : ¬ FreplacementCSpec freplWrongMod := by
  intro h; have := h.2.2.1; revert this; decide
theorem freplWrongCut_rejected : ¬ FreplacementCSpec freplWrongCut := by
  intro h; have := h.2.2.1; revert this; decide
theorem freplWrongClamp_rejected : ¬ FreplacementCSpec freplWrongClamp := by
  intro h; have := h.2.2.1; revert this; decide
theorem freplWrongEndian_rejected : ¬ FreplacementCSpec freplWrongEndian := by
  intro h; have := (h.1 true false 0 0 5 rfl).1 (by decide); revert this; decide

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

/-- The twins agree on `%f` for every object whose class keeps the inherited `microsecond` and
every microsecond a struct can hold, `0 <= us < 2**24` (type invariant: the C struct has three
bytes; Python's `__setstate` assembles the same three bytes, Py:1776, :2429, and its
constructors check `< 10**6`). -/
def FreplacementTwins : Prop :=
  ∀ obj : StrfObj, 0 ≤ obj.microsecond → obj.microsecond < 2 ^ 24 →
    freplacePy ⟨obj, none⟩ = .ok (makeFreplacementViewC obj.fView)

theorem freplacementTwins_proven : FreplacementTwins := by
  intro obj h0 h1
  rw [← makeFreplacementC_view obj h0 h1]
  cases obj <;> rfl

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
`new_time_ex2` (:1318-1345: `aware` :1322, `hastzinfo` :1333, the member :1339-1341),
`new_datetime_ex2` (:1210-1240: :1214, :1228, :1234-1236), `time_from_pickle` (:4678-4707:
:4681, :4694, :4695-4697) and `datetime_from_pickle` (:5455-5484: :5458, :5471, :5472-5474)
all set `hastzinfo = (tzinfo != Py_None)` and the member only when aware (the layout is
allocated by `tp_alloc(type, aware)`, :1331, :1226, :4688, :5465); the naive layout's
`member` is whatever follows the struct (`junk`). -/
def tzSlotOf (tz : Option Tz) (junk : Option Tz) : Bool × Option Tz :=
  match tz with
  | some t => (true, some t)
  | none => (false, junk)

/-- The `tzinfo` property, Py:1506-1509 (`time`) and :1856-1859 (`datetime`): `self._tzinfo`,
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
