import PyLean.Datetime.T12B
import PyLean.Datetime.Refute2

/-!
Whole-body statements for `date.strftime` and `time.strftime` (see `T12B`): what reaches the
C library's `strftime`, in which order the calls happen and which exception wins; the wrong
functions named in the registry notes are refuted against the same statements. CPython 3.15.2.
-/

namespace PyLean.Datetime.T12

open PyLean PyLean.Datetime

/-- `_wrap_strftime`'s scan does not change a format without `%`. -/
theorem wrapScan_noPercent (env : TzEnv) (obj : StrfObj) (tt0 g mon day : Int) (norm : Bool) :
    ∀ (fuel : Nat) (fmt : List Char), fmt.length ≤ fuel → '%' ∉ fmt →
      wrapScanPy env obj tt0 g mon day norm fuel fmt = .ok fmt := by
  intro fuel
  induction fuel with
  | zero => intro fmt hl _; cases fmt with
    | nil => rfl
    | cons _ _ => simp at hl
  | succ n ih =>
    intro fmt hl hp
    cases fmt with
    | nil => rfl
    | cons ch rest =>
      have hch : ch ≠ '%' := fun h => hp (h ▸ List.mem_cons_self)
      have hr : '%' ∉ rest := fun h => hp (List.mem_cons_of_mem _ h)
      have hl' : rest.length ≤ n := by simp at hl; omega
      simp only [wrapScanPy, hch, ne_eq, not_false_eq_true, ite_true, ih rest hl' hr]
      rfl

/-- With the year 1900 the scan never consults the C library's century answers. -/
theorem wrapScan_1900 (env : TzEnv) (obj : StrfObj) (g mon day : Int) (norm : Bool) :
    ∀ (fuel : Nat) (fmt : List Char),
      wrapScanPy env obj 1900 g mon day norm fuel fmt = wrapScanPy env obj 1900 0 mon day false fuel fmt := by
  intro fuel
  induction fuel with
  | zero => intro fmt; rfl
  | succ n ih =>
    intro fmt
    cases fmt with
    | nil => rfl
    | cons ch rest =>
      have h1000 : ¬ ((1900 : Int) < 1000) := by decide
      simp only [wrapScanPy, ih, h1000, false_and, and_false, ite_false]

/-! ### `date.strftime` -/

/-- The whole behaviour of `date.strftime` (Py:1122-1130), for every receiver (a `date`, or a
`datetime`, whose `utcoffset()`/`tzname()` the scan may call), every outcome of the method call
`self.timetuple()`, every format and every C library: `timetuple()`'s exception first; then
`_wrap_strftime`'s scan of the format (its `utcoffset()`/`tzname()` exceptions); then the C
library's `strftime` of the rewritten format and that same tuple, whose result or exception is
the result. A format without `%` reaches the library unchanged. -/
def DateStrftimeSpec (f : TzEnv → StrfLib → DSelf → Py TimeTuple → List Char → Int → Bool → Py String) :
    Prop :=
  (∀ env lib s tt fmt gyear norm, f env lib s tt fmt gyear norm =
    tt.bind fun t => (wrapStrftimePy env s.obj fmt t gyear norm).bind fun nf => lib nf t) ∧
  (∀ env lib s t fmt gyear norm, '%' ∉ fmt → f env lib s (.ok t) fmt gyear norm = lib fmt t)

theorem dateStrftimeWhole_proven : DateStrftimeSpec dateStrftimeWholePy := by
  refine ⟨fun _ _ _ _ _ _ _ => rfl, fun env lib s t fmt gyear norm hp => ?_⟩
  show (wrapStrftimePy env s.obj fmt t gyear norm).bind (fun nf => lib nf t) = lib fmt t
  unfold wrapStrftimePy
  rw [wrapScan_noPercent env s.obj _ _ _ _ norm fmt.length fmt (Nat.le_refl _) hp]
  rfl

/-- A C library that returns the format it is given followed by the tuple. -/
def echoLib : StrfLib := fun nf t => .ok (String.ofList nf ++ toString t)

/-- Wrong function: the tuple built from the fields (`_build_struct_time`), not
`self.timetuple()`. -/
def dateStrftimeWrongFields (env : TzEnv) (lib : StrfLib) (s : DSelf) (_tt : Py TimeTuple)
    (format : List Char) (gyear : Int) (norm : Bool) : Py String :=
  dateStrftimeWholePy env lib s (s.timetuplePy env) format gyear norm

/-- Wrong function: the format handed to `time.strftime` without `_wrap_strftime`. -/
def dateStrftimeWrongRaw (_env : TzEnv) (lib : StrfLib) (_s : DSelf) (tt : Py TimeTuple)
    (format : List Char) (_gyear : Int) (_norm : Bool) : Py String := do
  lib format (← tt)

/-- Wrong function: a `datetime`'s UTC time tuple (`utctimetuple()`) instead of `timetuple()`. -/
def dateStrftimeWrongUtc (env : TzEnv) (lib : StrfLib) (s : DSelf) (tt : Py TimeTuple)
    (format : List Char) (gyear : Int) (norm : Bool) : Py String :=
  match s with
  | .dt x => dateStrftimeWholePy env lib s (dtUtctimetuplePy env x) format gyear norm
  | _ => dateStrftimeWholePy env lib s tt format gyear norm

/-- A `date` subclass whose `timetuple()` returns a 1999 tuple: the real method formats 1999. -/
theorem dateStrftimeWrongFields_rejected : ¬ DateStrftimeSpec dateStrftimeWrongFields := by
  intro h
  have := h.1 emptyEnv echoLib (.date 2020 1 1) (.ok [1999, 1, 1, 0, 0, 0, 4, 1, -1]) ['%', 'Y'] 0 false
  revert this; decide

/-- `%f` is the microsecond field, not a directive of the C library. -/
theorem dateStrftimeWrongRaw_rejected : ¬ DateStrftimeSpec dateStrftimeWrongRaw := by
  intro h
  have := h.1 emptyEnv echoLib (.date 2020 1 1) (.ok [2020, 1, 1, 0, 0, 0, 2, 1, -1]) ['%', 'f'] 0 false
  revert this; decide

/-- `datetime(2020, 1, 1, 12, tzinfo=timezone(timedelta(hours=1)))`: the local hour 12, not
the UTC hour 11. -/
theorem dateStrftimeWrongUtc_rejected : ¬ DateStrftimeSpec dateStrftimeWrongUtc := by
  intro h
  let x : DT := ⟨2020, 1, 1, 12, 0, 0, 0, 0, some ⟨1, .timezone ⟨0, 3600, 0⟩ none⟩⟩
  have := h.1 emptyEnv echoLib (.dt x) (dtTimetuplePy emptyEnv x) ['%', 'H'] 0 false
  revert this; decide

/-- The twins of `date.strftime` (both call `self.timetuple()` and the library) agree. -/
def DateStrftimeTwins : Prop :=
  ∀ env lib s tt fmt gyear norm,
    SameOutcome (dateStrftimeWholePy env lib s tt fmt gyear norm) (dateStrftimeWholeC env lib s tt fmt gyear norm)

/-- `date(2020, 1, 1).strftime('abc%:')`: Python hands `'abc'` to the library, C `'abc%:'`. -/
theorem dateStrftimeTwins_refuted : ¬ DateStrftimeTwins := by
  intro h
  have := h emptyEnv echoLib (.date 2020 1 1) (.ok [2020]) ['a', 'b', 'c', '%', ':'] 0 false
  have e1 : dateStrftimeWholePy emptyEnv echoLib (.date 2020 1 1) (.ok [2020]) ['a', 'b', 'c', '%', ':'] 0 false =
      .ok "abc[2020]" := by decide
  have e2 : dateStrftimeWholeC emptyEnv echoLib (.date 2020 1 1) (.ok [2020]) ['a', 'b', 'c', '%', ':'] 0 false =
      .ok "abc%:[2020]" := by decide
  rw [e1, e2] at this; simp [SameOutcome] at this

/-! ### `time.strftime` -/

/-- The whole behaviour of `time.strftime` (Py:1672-1684), for every `time`, tzinfo
environment, format and C library: the library is called once with `_wrap_strftime`'s
rewritten format and the tuple `(1900, 1, 1, hour, minute, second, 0, 1, -1)`, after the
scan's `utcoffset()`/`tzname()` calls (their exceptions first); the outcome does not depend on
the library's century answers (`_need_normalize_century()`, the `%G` year), because 1900 is not
below 1000 — the reason for the dummy date. -/
def TimeStrftimeSpec (f : TzEnv → StrfLib → TM → List Char → Int → Bool → Py String) : Prop :=
  ∀ env lib t fmt gyear norm, f env lib t fmt gyear norm =
    (wrapStrftimePy env (.time t) fmt (timeTuple1900 t) 0 false).bind fun nf => lib nf (timeTuple1900 t)

theorem timeStrftimeWhole_proven : TimeStrftimeSpec timeStrftimeWholePy := by
  intro env lib t fmt gyear norm
  show (wrapStrftimePy env (.time t) fmt (timeTuple1900 t) gyear norm).bind (fun nf => lib nf (timeTuple1900 t)) = _
  unfold wrapStrftimePy
  simp only [timeTuple1900, List.getD_cons_zero, List.getD_cons_succ]
  rw [wrapScan_1900 env (.time t) gyear 1 1 norm]

/-- Wrong function: the date part 1970-01-01. -/
def timeStrftimeWrong1970 (env : TzEnv) (lib : StrfLib) (t : TM) (format : List Char) (gyear : Int)
    (norm : Bool) : Py String := do
  let tt : TimeTuple := [1970, 1, 1, t.h, t.mi, t.s, 0, 1, -1]
  lib (← wrapStrftimePy env (.time t) format tt gyear norm) tt

/-- Wrong function: weekday 3 for 1900-01-01. -/
def timeStrftimeWrongWday (env : TzEnv) (lib : StrfLib) (t : TM) (format : List Char) (gyear : Int)
    (norm : Bool) : Py String := do
  let tt : TimeTuple := [1900, 1, 1, t.h, t.mi, t.s, 3, 1, -1]
  lib (← wrapStrftimePy env (.time t) format tt gyear norm) tt

/-- Wrong function: the year 0 (the "bogus exception" the source comment warns about), which
the century normalization rewrites. -/
def timeStrftimeWrongYear0 (env : TzEnv) (lib : StrfLib) (t : TM) (format : List Char) (gyear : Int)
    (norm : Bool) : Py String := do
  let tt : TimeTuple := [0, 1, 1, t.h, t.mi, t.s, 0, 1, -1]
  lib (← wrapStrftimePy env (.time t) format tt gyear norm) tt

/-- Wrong function: no `_wrap_strftime`. -/
def timeStrftimeWrongRaw (_env : TzEnv) (lib : StrfLib) (t : TM) (format : List Char) (_gyear : Int)
    (_norm : Bool) : Py String :=
  lib format (timeTuple1900 t)

theorem timeStrftimeWrong1970_rejected : ¬ TimeStrftimeSpec timeStrftimeWrong1970 := by
  intro h; have := h emptyEnv echoLib {} ['%', 'Y'] 0 false; revert this; decide
theorem timeStrftimeWrongWday_rejected : ¬ TimeStrftimeSpec timeStrftimeWrongWday := by
  intro h; have := h emptyEnv echoLib {} ['%', 'a'] 0 false; revert this; decide
theorem timeStrftimeWrongYear0_rejected : ¬ TimeStrftimeSpec timeStrftimeWrongYear0 := by
  intro h; have := h emptyEnv echoLib {} ['%', 'Y'] 0 true; revert this; decide
theorem timeStrftimeWrongRaw_rejected : ¬ TimeStrftimeSpec timeStrftimeWrongRaw := by
  intro h; have := h emptyEnv echoLib {} ['%', 'f'] 0 false; revert this; decide

/-- The twins of `time.strftime` agree. -/
def TimeStrftimeTwins : Prop :=
  ∀ env lib t fmt gyear norm,
    SameOutcome (timeStrftimeWholePy env lib t fmt gyear norm) (timeStrftimeWholeC env lib t fmt gyear norm)

/-- `time(12).strftime('abc%:')`: Python hands `'abc'` to the library, C `'abc%:'`. -/
theorem timeStrftimeTwins_refuted : ¬ TimeStrftimeTwins := by
  intro h
  have := h emptyEnv echoLib { h := 12 } ['a', 'b', 'c', '%', ':'] 0 false
  have e1 : timeStrftimeWholePy emptyEnv echoLib { h := 12 } ['a', 'b', 'c', '%', ':'] 0 false =
      .ok "abc[1900, 1, 1, 12, 0, 0, 0, 1, -1]" := by decide
  have e2 : timeStrftimeWholeC emptyEnv echoLib { h := 12 } ['a', 'b', 'c', '%', ':'] 0 false =
      .ok "abc%:[1900, 1, 1, 12, 0, 0, 0, 1, -1]" := by decide
  rw [e1, e2] at this; simp [SameOutcome] at this

end PyLean.Datetime.T12
