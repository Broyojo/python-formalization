import PyLean.Datetime.T12BProps

/-!
Whole-body statements for C's `date.strftime` and `time.strftime`
(`datetime_date_strftime_impl`, Modules/_datetimemodule.c:3664-3679, and
`datetime_time_strftime_impl`, :4976-4999; models `dateStrftimeWholeC`, `timeStrftimeWholeC` in
`T12B`), down to the C library's `strftime` (`StrfLib`, an arbitrary function that may raise),
with the wrong functions each statement rejects. `wrap_strftime` itself (:1884-2066) is
`wrapStrftimeC` (Strftime.lean, its own row). CPython 3.15.2.
-/

namespace PyLean.Datetime.T12

open PyLean PyLean.Datetime

theorem findPercent_none {fmt : List Char} (h : '%' ∉ fmt) : findPercent fmt 0 = none := by
  unfold findPercent
  simp only [List.drop_zero, Option.map_eq_none_iff, List.findIdx?_eq_none_iff, decide_eq_false_iff_not]
  intro x hx e
  subst e
  exact h hx

/-- `wrap_strftime` hands a format without `%` to the library as it is: the first
`PyUnicode_FindChar` fails (:1913-1917), `start` stays 0, and `newformat` is `format` itself
(:2034-2037). -/
theorem wrapStrftimeC_noPercent (env : TzEnv) (obj : StrfObj) (fmt : List Char) (tt : TimeTuple)
    (gyear : Int) (norm : Bool) (h : '%' ∉ fmt) : wrapStrftimeC env obj fmt tt gyear norm = .ok fmt := by
  unfold wrapStrftimeC
  have e : wrapLoopC env obj fmt (tt.getD 0 0) gyear norm (fmt.length + 1) ⟨0, 0, []⟩ = .ok ⟨0, 0, []⟩ := by
    simp only [wrapLoopC, findPercent_none h]
    split <;> rfl
  rw [e]; rfl

/-- With the year 1900 `wrap_strftime` never consults the century answers: `%Y`, `%G`, `%F` and
`%C` take the `year_long >= 1000` fast path (:1985-1987) whatever `normalize_century()` says. -/
theorem wrapLoopC_1900 (env : TzEnv) (obj : StrfObj) (fmt : List Char) (g : Int) (norm : Bool) :
    ∀ fuel st, wrapLoopC env obj fmt 1900 g norm fuel st = wrapLoopC env obj fmt 1900 0 false fuel st := by
  intro fuel
  induction fuel with
  | zero => intro st; rfl
  | succ n ih =>
    intro st
    have h1900 : (1900 : Int) ≥ 1000 := by decide
    simp only [wrapLoopC, ih, h1900, ite_true, false_and, ite_false, ite_self, Bool.false_eq_true]

/-! ### `date.strftime` -/

/-- The whole behaviour of `date.strftime(format)` in C (`datetime_date_strftime_impl`,
:3664-3679, which `datetime` inherits), for every receiver, every outcome of the method call
`self.timetuple()` (a subclass may override it, and it may raise), every format, every C library
and its century answers: `timetuple()`'s exception first (:3673-3675); then `wrap_strftime(self,
format, tuple, self)` (:3676), with `self` as the argument of the `tzinfo` methods, its
exceptions next; then the library's `strftime` of the rewritten format and that same tuple, whose
result or exception is the result. A format without `%` reaches the library unchanged. On
3.15.2: `date(2020, 1, 1).strftime('abc%:')` hands `'abc%:'` to the library (C keeps a bare
`%:`); `date(99, 1, 2).strftime('%Y|%F|%C|%G')` with glibc (which needs the century
normalization) hands it `'0099|0099-%m-%d|00|0099'`; `datetime(2020, 1, 1, 12,
tzinfo=timezone(timedelta(hours=1))).strftime('%H %z %Z')` hands it `'%H +0100 UTC+01:00'` and
the local tuple; a subclass whose `timetuple()` returns a 1999 tuple is formatted from it. -/
def DateStrftimeCSpec (f : TzEnv → StrfLib → DSelf → Py TimeTuple → List Char → Int → Bool → Py String) :
    Prop :=
  (∀ env lib s tt fmt gyear norm, f env lib s tt fmt gyear norm =
    tt.bind fun t => (wrapStrftimeC env s.obj fmt t gyear norm).bind fun nf => lib nf t) ∧
  (∀ env lib s t fmt gyear norm, '%' ∉ fmt → f env lib s (.ok t) fmt gyear norm = lib fmt t) ∧
  f emptyEnv echoLib (.date 2020 1 1) (.ok (dateTimetupleC 2020 1 1)) "abc%:".toList 0 true =
    .ok ("abc%:" ++ toString (dateTimetupleC 2020 1 1)) ∧
  f emptyEnv echoLib (.date 99 1 2) (.ok (dateTimetupleC 99 1 2)) "%Y|%F|%C|%G".toList 99 true =
    .ok ("0099|0099-%m-%d|00|0099" ++ toString (dateTimetupleC 99 1 2)) ∧
  f emptyEnv echoLib (.dt ⟨2020, 1, 1, 12, 0, 0, 0, 0, some ⟨1, .timezone ⟨0, 3600, 0⟩ none⟩⟩)
      (dtTimetupleC emptyEnv ⟨2020, 1, 1, 12, 0, 0, 0, 0, some ⟨1, .timezone ⟨0, 3600, 0⟩ none⟩⟩)
      "%H %z %Z".toList 2020 true =
    .ok ("%H +0100 UTC+01:00" ++ toString [2020, 1, 1, 12, 0, 0, 2, 1, -1]) ∧
  f emptyEnv echoLib (.date 2020 1 1) (.ok [1999, 3, 4, 5, 6, 7, 2, 63, -1]) "%Y %H %j".toList 1999 true =
    .ok ("%Y %H %j" ++ toString [1999, 3, 4, 5, 6, 7, 2, 63, -1])

theorem dateStrftimeCSpec_proven : DateStrftimeCSpec dateStrftimeWholeC := by
  refine ⟨fun _ _ _ _ _ _ _ => rfl, fun env lib s t fmt gyear norm hp => ?_, ?_, ?_, ?_, ?_⟩
  · show (wrapStrftimeC env s.obj fmt t gyear norm).bind (fun nf => lib nf t) = lib fmt t
    rw [wrapStrftimeC_noPercent env s.obj fmt t gyear norm hp]; rfl
  all_goals decide

/-- Wrong function: the tuple built from the fields, not `self.timetuple()`. -/
def dateStrftimeCWrongFields (env : TzEnv) (lib : StrfLib) (s : DSelf) (_tt : Py TimeTuple)
    (format : List Char) (gyear : Int) (norm : Bool) : Py String :=
  dateStrftimeWholeC env lib s (s.timetuplePy env) format gyear norm

/-- Wrong function: the format handed to `time.strftime` without `wrap_strftime`. -/
def dateStrftimeCWrongRaw (_env : TzEnv) (lib : StrfLib) (_s : DSelf) (tt : Py TimeTuple)
    (format : List Char) (_gyear : Int) (_norm : Bool) : Py String := do
  lib format (← tt)

/-- Wrong function: Python's `_wrap_strftime` scan. -/
def dateStrftimeCWrongPyScan (env : TzEnv) (lib : StrfLib) (s : DSelf) (tt : Py TimeTuple)
    (format : List Char) (gyear : Int) (norm : Bool) : Py String :=
  dateStrftimeWholePy env lib s tt format gyear norm

/-- Wrong function: a `datetime`'s UTC tuple. -/
def dateStrftimeCWrongUtc (env : TzEnv) (lib : StrfLib) (s : DSelf) (tt : Py TimeTuple)
    (format : List Char) (gyear : Int) (norm : Bool) : Py String :=
  match s with
  | .dt x => dateStrftimeWholeC env lib s (dtUtctimetupleC env x) format gyear norm
  | _ => dateStrftimeWholeC env lib s tt format gyear norm

theorem dateStrftimeCWrongFields_rejected : ¬ DateStrftimeCSpec dateStrftimeCWrongFields := by
  intro h; have := h.2.2.2.2.2; revert this; decide
theorem dateStrftimeCWrongRaw_rejected : ¬ DateStrftimeCSpec dateStrftimeCWrongRaw := by
  intro h; have := h.2.2.2.1; revert this; decide
theorem dateStrftimeCWrongPyScan_rejected : ¬ DateStrftimeCSpec dateStrftimeCWrongPyScan := by
  intro h; have := h.2.2.1; revert this; decide
theorem dateStrftimeCWrongUtc_rejected : ¬ DateStrftimeCSpec dateStrftimeCWrongUtc := by
  intro h; have := h.2.2.2.2.1; revert this; decide

/-! ### `time.strftime` -/

/-- The whole behaviour of `time.strftime(format)` in C (`datetime_time_strftime_impl`,
:4976-4999), for every `time`, tzinfo environment, format, C library and century answers: the
tuple `Py_BuildValue("iiiiiiiii", 1900, 1, 1, hour, minute, second, 0, 1, -1)` (:4987-4992),
`wrap_strftime(self, format, tuple, Py_None)` (:4995-4996), so the `tzinfo` methods get `None`,
and the library's `strftime` of the rewritten format and that tuple; the outcome does not depend
on the library's century answers (1900 is not below 1000). On 3.15.2: `time(12).strftime('abc%:')`
hands `'abc%:'` to the library; `time(1, 2, 3, 4).strftime('%Y-%m-%d %a %j %H:%M:%S.%f %z|%Z')`
hands it `'%Y-%m-%d %a %j %H:%M:%S.000004 |'`; with `tzinfo=timezone(timedelta(hours=1))`,
`'%z %Z'` becomes `'+0100 UTC+01:00'`. -/
def TimeStrftimeCSpec (f : TzEnv → StrfLib → TM → List Char → Int → Bool → Py String) : Prop :=
  (∀ env lib t fmt gyear norm, f env lib t fmt gyear norm =
    (wrapStrftimeC env (.time t) fmt (timeTuple1900 t) 0 false).bind fun nf => lib nf (timeTuple1900 t)) ∧
  f emptyEnv echoLib { h := 12 } "abc%:".toList 0 true = .ok ("abc%:" ++ toString [1900, 1, 1, 12, 0, 0, 0, 1, -1]) ∧
  f emptyEnv echoLib ⟨1, 2, 3, 4, 0, none⟩ "%Y-%m-%d %a %j %H:%M:%S.%f %z|%Z".toList 0 true =
    .ok ("%Y-%m-%d %a %j %H:%M:%S.000004 |" ++ toString [1900, 1, 1, 1, 2, 3, 0, 1, -1]) ∧
  f emptyEnv echoLib ⟨1, 2, 3, 4, 0, some ⟨1, .timezone ⟨0, 3600, 0⟩ none⟩⟩ "%z %Z".toList 0 true =
    .ok ("+0100 UTC+01:00" ++ toString [1900, 1, 1, 1, 2, 3, 0, 1, -1])

theorem timeStrftimeCSpec_proven : TimeStrftimeCSpec timeStrftimeWholeC := by
  refine ⟨fun env lib t fmt gyear norm => ?_, ?_, ?_, ?_⟩
  · show (wrapStrftimeC env (.time t) fmt (timeTuple1900 t) gyear norm).bind (fun nf => lib nf (timeTuple1900 t)) = _
    unfold wrapStrftimeC
    simp only [timeTuple1900, List.getD_cons_zero]
    rw [wrapLoopC_1900 env (.time t) fmt gyear norm]
  all_goals decide

/-- Wrong function: the date part 1970-01-01. -/
def timeStrftimeCWrong1970 (env : TzEnv) (lib : StrfLib) (t : TM) (format : List Char) (gyear : Int)
    (norm : Bool) : Py String := do
  let tt : TimeTuple := [1970, 1, 1, t.h, t.mi, t.s, 0, 1, -1]
  lib (← wrapStrftimeC env (.time t) format tt gyear norm) tt

/-- Wrong function: weekday 3. -/
def timeStrftimeCWrongWday (env : TzEnv) (lib : StrfLib) (t : TM) (format : List Char) (gyear : Int)
    (norm : Bool) : Py String := do
  let tt : TimeTuple := [1900, 1, 1, t.h, t.mi, t.s, 3, 1, -1]
  lib (← wrapStrftimeC env (.time t) format tt gyear norm) tt

/-- Wrong function: the year 0, which the century normalization rewrites. -/
def timeStrftimeCWrongYear0 (env : TzEnv) (lib : StrfLib) (t : TM) (format : List Char) (gyear : Int)
    (norm : Bool) : Py String := do
  let tt : TimeTuple := [0, 1, 1, t.h, t.mi, t.s, 0, 1, -1]
  lib (← wrapStrftimeC env (.time t) format tt gyear norm) tt

/-- Wrong function: Python's `_wrap_strftime` scan. -/
def timeStrftimeCWrongPyScan (env : TzEnv) (lib : StrfLib) (t : TM) (format : List Char) (gyear : Int)
    (norm : Bool) : Py String :=
  timeStrftimeWholePy env lib t format gyear norm

/-- Wrong function: `self` (not `None`) as the argument of the `tzinfo` methods would make no
difference for a `timezone`; instead, no `wrap_strftime` at all. -/
def timeStrftimeCWrongRaw (_env : TzEnv) (lib : StrfLib) (t : TM) (format : List Char) (_gyear : Int)
    (_norm : Bool) : Py String :=
  lib format (timeTuple1900 t)

theorem timeStrftimeCWrong1970_rejected : ¬ TimeStrftimeCSpec timeStrftimeCWrong1970 := by
  intro h; have := h.2.1; revert this; decide
theorem timeStrftimeCWrongWday_rejected : ¬ TimeStrftimeCSpec timeStrftimeCWrongWday := by
  intro h; have := h.2.1; revert this; decide
theorem timeStrftimeCWrongYear0_rejected : ¬ TimeStrftimeCSpec timeStrftimeCWrongYear0 := by
  intro h; have := h.1 emptyEnv echoLib {} "%Y".toList 0 true; revert this; decide
theorem timeStrftimeCWrongPyScan_rejected : ¬ TimeStrftimeCSpec timeStrftimeCWrongPyScan := by
  intro h; have := h.2.1; revert this; decide
theorem timeStrftimeCWrongRaw_rejected : ¬ TimeStrftimeCSpec timeStrftimeCWrongRaw := by
  intro h; have := h.2.2.1; revert this; decide


/-- `DateStrftimeCSpec` of the C model `dateStrftimeWholeC`. -/
def DateStrftimeC : Prop := DateStrftimeCSpec dateStrftimeWholeC
theorem dateStrftimeC_proven : DateStrftimeC := dateStrftimeCSpec_proven
/-- `TimeStrftimeCSpec` of the C model `timeStrftimeWholeC`. -/
def TimeStrftimeC : Prop := TimeStrftimeCSpec timeStrftimeWholeC
theorem timeStrftimeC_proven : TimeStrftimeC := timeStrftimeCSpec_proven

end PyLean.Datetime.T12
