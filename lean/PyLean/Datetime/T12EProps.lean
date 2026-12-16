import PyLean.Datetime.T12E
import PyLean.Datetime.T12AProps
import PyLean.Datetime.DtProps
import PyLean.Datetime.TdFloatProps

/-!
Whole-body statements for `datetime._fromtimestamp`, `fromtimestamp`, `utcfromtimestamp` and
`timestamp` (see `T12E`), the twin statements and the wrong functions named in the registry
notes. Witness zones are TZif files with one transition (`zoneEnv`), run on 3.15.2 the same way
(difftest/datetime_t12_diff.py `zone_path`).
-/

namespace PyLean.Datetime.T12

open PyLean PyLean.Datetime PyLean.Binary64

/-- 2020-11-01 02:00 EDT -> 01:00 EST (a fold), as America/New_York. -/
def nyEnv : TsEnv := zoneEnv (-14400) (-18000) 1604210400
/-- 2020-03-08 02:00 EST -> 03:00 EDT (a gap). -/
def gapEnv : TsEnv := zoneEnv (-18000) (-14400) 1583650800
def utcEnv : TsEnv := zoneEnv 0 0 0

def fl (b : Nat) : TsArg := .float (F64.ofBits b)

/-- The whole behaviour of `datetime._fromtimestamp(t, utc, tz)` (Py:1866-1906) for every C
library, `fromutc` callback, timestamp, flag and `tz`:
* the timestamp goes through `math.modf`: another type is `TypeError`, an int past the double
  range `OverflowError`; NaN is `ValueError` (from `round(nan * 1e6)`), an infinity the
  `OverflowError` of `time_t`;
* `utc` reads only `gmtime`, local time only `localtime` (the probes included);
* with a `tz` (and `utc`, as `fromtimestamp` calls it) the result is `tz.fromutc` of the UTC
  datetime, its exception passed on;
* on 3.15.2: in a fold (America/New_York 2020-11-01) the second 01:30 has `fold=1`, the first
  `fold=0`; the fraction is rounded half-even to microseconds and carried (`-0.9999995` is
  23:59:59, `0.9999995` is 00:00:01, `1.5e-06` and `2.5e-06` are 2us, `-1.5e-06` is
  23:59:59.999998, `5e-07` is 0us); `2**63 - 1` (as a double, `2**63`) is the `OverflowError`
  of `time_t` and `-2**63` the C library's `OSError`. -/
def FromtsSpec (f : TsEnv → (DT → Py DT) → TsArg → Bool → Option Nat → Py DT) : Prop :=
  (∀ env cb utc tz ty, f env cb (.other ty) utc tz = .error (.typeError s!"~must be real number, not {ty}")) ∧
  (∀ env cb utc tz n, (F64.ofInt n).isInf = true →
    f env cb (.int n) utc tz = .error (.overflowError "int too large to convert to float")) ∧
  (∀ env cb utc tz x, x.isNaN = true →
    f env cb (.float x) utc tz = .error (.valueError "cannot convert float NaN to integer")) ∧
  (∀ env cb utc tz s, f env cb (.float (F64.inf s)) utc tz = .error timeTOverflow) ∧
  (∀ env env' cb t tz, env.gm = env'.gm → f env cb t true tz = f env' cb t true tz) ∧
  (∀ env env' cb t tz, env.lt = env'.lt → f env cb t false tz = f env' cb t false tz) ∧
  (∀ env cb t o, f env cb t true (some o) = (f env pure t true (some o) >>= cb)) ∧
  f nyEnv pure (.int 1604212200) false none = .ok ⟨2020, 11, 1, 1, 30, 0, 0, 1, none⟩ ∧
  f nyEnv pure (.int 1604208600) false none = .ok ⟨2020, 11, 1, 1, 30, 0, 0, 0, none⟩ ∧
  f utcEnv pure (fl 0xbfeffffef39085f5) true none = .ok ⟨1969, 12, 31, 23, 59, 59, 0, 0, none⟩ ∧
  f utcEnv pure (fl 0x3feffffef39085f5) true none = .ok ⟨1970, 1, 1, 0, 0, 1, 0, 0, none⟩ ∧
  f utcEnv pure (fl 0x3eb92a737110e454) true none = .ok ⟨1970, 1, 1, 0, 0, 0, 2, 0, none⟩ ∧
  f utcEnv pure (fl 0x3ec4f8b588e368f1) true none = .ok ⟨1970, 1, 1, 0, 0, 0, 2, 0, none⟩ ∧
  f utcEnv pure (fl 0xbeb92a737110e454) true none = .ok ⟨1969, 12, 31, 23, 59, 59, 999998, 0, none⟩ ∧
  f utcEnv pure (fl 0x3ea0c6f7a0b5ed8d) true none = .ok ⟨1970, 1, 1, 0, 0, 0, 0, 0, none⟩ ∧
  f utcEnv pure (.int (2 ^ 63 - 1)) false none = .error timeTOverflow ∧
  f utcEnv pure (.int (-2 ^ 63)) false none =
    .error (.named "OSError" "[Errno 75] Value too large for defined data type")

/-! ### Lemmas -/

theorem modf_nan {x : F64} (h : x.isNaN = true) : modfF x = (x, x) := by simp [modfF, h]

theorem mul_nan_l {x y : F64} (h : x.isNaN = true) : F64.mul x y = F64.qnan := by simp [F64.mul, h]

theorem round_qnan : float_round_int F64.qnan = .error (.valueError "cannot convert float NaN to integer") := by
  decide +kernel

theorem modf_inf (s : Bool) : modfF (F64.inf s) = (F64.zero s, F64.inf s) := by cases s <;> decide +kernel

theorem round_zero_mul (s : Bool) : float_round_int (F64.mul (F64.zero s) f1e6) = .ok 0 := by
  cases s <;> decide +kernel

theorem floatToTimeT_inf (s : Bool) : floatToTimeT (F64.inf s) = .error timeTOverflow := by
  cases s <;> decide +kernel

theorem fromtsWhole_proven : FromtsSpec fromtsPy := by
  refine ⟨fun _ _ _ _ _ => rfl, fun env cb utc tz n h => ?_, fun env cb utc tz x h => ?_,
    fun env cb utc tz s => ?_, fun env env' cb t tz h => ?_, fun env env' cb t tz h => ?_,
    fun env cb t o => ?_, ?_⟩
  · simp [fromtsPy, tsToDouble, PyLong_AsDouble, h]; rfl
  · simp only [fromtsPy, tsToDouble, bind, Except.bind, modf_nan h, mul_nan_l h, round_qnan]
  · simp only [fromtsPy, tsToDouble, modf_inf, round_zero_mul, bind, Except.bind, pure, Except.pure]
    simp only [show ¬ ((0:Int) ≥ 1000000) by decide, show ¬ ((0:Int) < 0) by decide, ite_false, convPy,
      floatToTimeT_inf, bind, Except.bind]
  · obtain ⟨g, l, w⟩ := env
    obtain ⟨g', l', w'⟩ := env'
    simp only at h; subst h
    simp [fromtsPy, convPy]
  · obtain ⟨g, l, w⟩ := env
    obtain ⟨g', l', w'⟩ := env'
    simp only at h; subst h
    simp [fromtsPy, convPy]
  · simp only [fromtsPy, Option.isNone_some, Bool.false_and, Bool.false_eq_true, ite_false,
      Option.isSome_some, ite_true]
    cases tsToDouble t with | error => rfl | ok x => ?_
    simp only [bind, Except.bind]
    cases float_round_int ((modfF x).fst.mul f1e6) with | error => rfl | ok us => ?_
    simp only [pure, Except.pure, Option.map_some]
    split
    · cases PyLong_AsDouble 1 with | error => rfl | ok one => ?_
      simp only [pure, Except.pure, Option.map_some]
      cases convPy env true ((modfF x).snd.add one) with | error => rfl | ok f => ?_
      simp only [pure, Except.pure, Option.map_some]
      cases mkFromFields f (min (fld f 5) 59) (us - 1000000) (some ⟨o, .custom 0⟩) <;> rfl
    · split
      · cases PyLong_AsDouble 1 with | error => rfl | ok one => ?_
        simp only [pure, Except.pure, Option.map_some]
        cases convPy env true ((modfF x).snd.sub one) with | error => rfl | ok f => ?_
        simp only [pure, Except.pure, Option.map_some]
        cases mkFromFields f (min (fld f 5) 59) (us + 1000000) (some ⟨o, .custom 0⟩) <;> rfl
      · cases convPy env true (modfF x).snd with | error => rfl | ok f => ?_
        simp only [pure, Except.pure, Option.map_some]
        cases mkFromFields f (min (fld f 5) 59) us (some ⟨o, .custom 0⟩) <;> rfl
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-! ### `fromtimestamp` and `utcfromtimestamp` -/

/-- `datetime.fromtimestamp(t, tz)` (Py:1908-1916): a `tz` that is neither `None` nor a `tzinfo`
is `TypeError` (Python's message, `'int'`); `None` is `_fromtimestamp(t, False, None)` (local
time, fold probe); a `tzinfo` is `_fromtimestamp(t, True, tz)` (UTC, then `tz.fromutc`). With
`FromtsSpec` this is the whole behaviour. -/
def FromtimestampSpec (f : TsEnv → (DT → Py DT) → TsArg → TzArg → Py DT) : Prop :=
  (∀ env cb t ty, f env cb t (.other ty) =
    .error (.typeError s!"~tzinfo argument must be None or of a tzinfo subclass, not '{ty}'")) ∧
  (∀ env cb t, f env cb t .none_ = fromtsPy env cb t false none) ∧
  (∀ env cb t o, f env cb t (.tz o) = fromtsPy env cb t true (some o))

theorem fromtimestampWhole_proven : FromtimestampSpec fromtimestampPy :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩

/-- Wrong function: a `tz` reads local time. -/
def fromtimestampWrongLocal (env : TsEnv) (cb : DT → Py DT) (t : TsArg) : TzArg → Py DT
  | .tz o => fromtsPy env cb t false (some o)
  | a => fromtimestampPy env cb t a
/-- Wrong function: no `_check_tzinfo_arg` (another object is treated as `None`). -/
def fromtimestampWrongNoCheck (env : TsEnv) (cb : DT → Py DT) (t : TsArg) : TzArg → Py DT
  | .other _ => fromtimestampPy env cb t .none_
  | a => fromtimestampPy env cb t a
/-- Wrong function: C's message (`not type 'int'`). -/
def fromtimestampWrongMsg (env : TsEnv) (cb : DT → Py DT) (t : TsArg) : TzArg → Py DT
  | .other ty => .error (.typeError s!"~tzinfo argument must be None or of a tzinfo subclass, not type '{ty}'")
  | a => fromtimestampPy env cb t a

theorem fromtimestampWrongLocal_rejected : ¬ FromtimestampSpec fromtimestampWrongLocal := by
  intro h; have := h.2.2 nyEnv pure (.int 0) 7; revert this; decide +kernel
theorem fromtimestampWrongNoCheck_rejected : ¬ FromtimestampSpec fromtimestampWrongNoCheck := by
  intro h; have := h.1 utcEnv pure (.int 0) "int"; revert this; decide +kernel
theorem fromtimestampWrongMsg_rejected : ¬ FromtimestampSpec fromtimestampWrongMsg := by
  intro h; have := h.1 utcEnv pure (.int 0) "int"; revert this; decide

/-- `datetime.utcfromtimestamp(t)` (Py:1918-1928): first the `DeprecationWarning` with this
exact text, attributed to the caller (`stacklevel=2`), whose exception (a filter set to
`"error"`) ends the call; then `_fromtimestamp(t, True, None)` (UTC, no probe, naive). -/
def UtcfromtimestampSpec (f : TsEnv → (DT → Py DT) → TsArg → Py DT) : Prop :=
  ∀ env cb t, f env cb t = (do
    env.warn "datetime.datetime.utcfromtimestamp() is deprecated and scheduled for removal in a future version. Use timezone-aware objects to represent datetimes in UTC: datetime.datetime.fromtimestamp(t, datetime.UTC)." 0
    fromtsPy env cb t true none)

theorem utcfromtimestampWhole_proven : UtcfromtimestampSpec utcfromtimestampPy := fun _ _ _ => rfl

/-- Wrong function: `stacklevel=1` (the warning points into `_pydatetime`). -/
def utcWrongStack (env : TsEnv) (cb : DT → Py DT) (t : TsArg) : Py DT := do
  env.warn utcMsgPy (1 - 2); fromtsPy env cb t true none
/-- Wrong function: the warning after the conversion. -/
def utcWrongLate (env : TsEnv) (cb : DT → Py DT) (t : TsArg) : Py DT := do
  let r ← fromtsPy env cb t true none; env.warn utcMsgPy 0; return r
/-- Wrong function: C's text. -/
def utcWrongText (env : TsEnv) (cb : DT → Py DT) (t : TsArg) : Py DT := do
  env.warn utcMsgC 0; fromtsPy env cb t true none

/-- Warnings as errors that show the frame. -/
def warnEnv : TsEnv := { utcEnv with warn := fun m k => .error (.named "W" s!"{k}{m}") }

theorem utcWrongStack_rejected : ¬ UtcfromtimestampSpec utcWrongStack := by
  intro h; have := h warnEnv pure (.int 0); revert this; decide +kernel
theorem utcWrongLate_rejected : ¬ UtcfromtimestampSpec utcWrongLate := by
  intro h; have := h warnEnv pure (.other "str"); revert this; decide +kernel
theorem utcWrongText_rejected : ¬ UtcfromtimestampSpec utcWrongText := by
  intro h; have := h warnEnv pure (.int 0); revert this; decide +kernel

/-! ### Wrong functions for `_fromtimestamp` -/

/-- `_fromtimestamp` with another rounding (`rnd`), with or without the carry, and the fold probe
at `probe` seconds (Python: `-max_fold_seconds`). -/
def fromtsVar (rnd : F64 → Py Int) (carry : Bool) (probe : Int)
    (env : TsEnv) (fromutc : DT → Py DT) (t : TsArg) (utc : Bool) (tz : Option Nat) : Py DT := do
  let x ← tsToDouble t
  let (frac, w) := modfF x
  let us ← rnd (F64.mul frac f1e6)
  let (w, us) ←
    if carry && us ≥ 1000000 then pure (F64.add w (← PyLong_AsDouble 1), us - 1000000)
    else if carry && us < 0 then pure (F64.sub w (← PyLong_AsDouble 1), us + 1000000)
    else pure (w, us)
  let f ← convPy env utc w
  let ss := min (fld f 5) 59
  let tzo : Option Tz := tz.map fun o => ⟨o, .custom 0⟩
  let result ← mkFromFields f ss us tzo
  if tz.isNone && !utc then
    let p ← convPy env utc (F64.add w (← PyLong_AsDouble probe))
    let probe1 ← mkFromFields p (fld p 5) us tzo
    let trans ← (← dtSubPy emptyEnv result probe1).subPy ⟨1, 0, 0⟩
    if trans.days < 0 then
      let p2 ← convPy env utc (F64.add w (← PyLong_AsDouble (trans.toUs / 1000000)))
      let probe2 ← mkFromFields p2 (fld p2 5) us tzo
      if probe2.base = result.base then return { result with fold := 1 }
    return result
  else if tz.isSome then fromutc result
  else return result

/-- Wrong function: `int()` instead of `round()`. -/
def fromtsWrongTrunc := fromtsVar PyLong_FromDouble true (-86400)
/-- Wrong function: no carry of a negative microsecond count. -/
def fromtsWrongNoCarry := fromtsVar float_round_int false (-86400)
/-- Wrong function: the probe 24 hours ahead. -/
def fromtsWrongAhead := fromtsVar float_round_int true 86400

theorem fromtsWrongTrunc_rejected : ¬ FromtsSpec fromtsWrongTrunc := by
  intro h; have := h.2.2.2.2.2.2.2.2.2.2.1; revert this; decide +kernel
theorem fromtsWrongNoCarry_rejected : ¬ FromtsSpec fromtsWrongNoCarry := by
  intro h; have := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1; revert this; decide +kernel
theorem fromtsWrongAhead_rejected : ¬ FromtsSpec fromtsWrongAhead := by
  intro h; have := h.2.2.2.2.2.2.2.1; revert this; decide +kernel

/-! ### `timestamp()` -/

/-- The whole behaviour of `datetime.timestamp()` (Py:2064-2070) for every C library and tzinfo:
* naive: `_mktime()`'s exception, or its int `s` (below `2**53`) plus `microsecond / 1e6`, both
  as doubles (`float(s) + us / 1e6`);
* aware: `self - _EPOCH`'s exception (`TypeError` for a `None` offset, the offset checks), or
  the exact value of that `timedelta` in seconds correctly rounded (`TotalSecondsSpec`);
* on 3.15.2: in the America/New_York fold 01:30 is `1604208600.0` (`fold=0`) and
  `1604212200.0` (`fold=1`); in the gap 02:30 is `1583652600.0` (`fold=0`) and `1583649000.0`
  (`fold=1`); naive 1970-01-01 00:00:00.5 under UTC is `0.5`; 2020-01-01 at UTC+1 is
  `1577833200.0`. -/
def TimestampSpec (f : TzEnv → TsEnv → DT → Py F64) : Prop :=
  (∀ tzenv env self e, self.tz = none → dtMktimePy (lt6 env) self = .error e → f tzenv env self = .error e) ∧
  (∀ tzenv env self s, self.tz = none → dtMktimePy (lt6 env) self = .ok s → s.natAbs < 2 ^ 53 →
    0 ≤ self.us → self.us < 1000000 →
    f tzenv env self = .ok (F64.add (F64.ofInt s) (F64.div (F64.ofInt self.us) f1e6))) ∧
  (∀ tzenv env self z e, self.tz = some z → dtSubPy tzenv self epochDT = .error e → f tzenv env self = .error e) ∧
  (∀ tzenv env self z d, self.tz = some z → dtSubPy tzenv self epochDT = .ok d → d.Valid →
    f tzenv env self = .ok (F64.ofRat ((d.toUs : Rat) / 1000000))) ∧
  f emptyEnv nyEnv ⟨2020, 11, 1, 1, 30, 0, 0, 0, none⟩ = .ok (F64.ofInt 1604208600) ∧
  f emptyEnv nyEnv ⟨2020, 11, 1, 1, 30, 0, 0, 1, none⟩ = .ok (F64.ofInt 1604212200) ∧
  f emptyEnv gapEnv ⟨2020, 3, 8, 2, 30, 0, 0, 0, none⟩ = .ok (F64.ofInt 1583652600) ∧
  f emptyEnv gapEnv ⟨2020, 3, 8, 2, 30, 0, 0, 1, none⟩ = .ok (F64.ofInt 1583649000) ∧
  f emptyEnv utcEnv ⟨1970, 1, 1, 0, 0, 0, 500000, 0, none⟩ = .ok (F64.ofBits 0x3fe0000000000000) ∧
  f emptyEnv utcEnv ⟨2020, 1, 1, 0, 0, 0, 0, 0, some ⟨1, .timezone ⟨0, 3600, 0⟩ none⟩⟩ = .ok (F64.ofInt 1577833200)

theorem timestampWhole_proven : TimestampSpec timestampPy := by
  refine ⟨fun tzenv env self e hz h => ?_, fun tzenv env self s hz h hs h0 h1 => ?_,
    fun tzenv env self z e hz h => ?_, fun tzenv env self z d hz h hv => ?_, ?_⟩
  · simp only [timestampPy, hz, h]; rfl
  · have a1 := tdToFloat_small hs
    have a2 := tdToFloat_small (m := self.us) (by omega)
    unfold tdToFloat at a1 a2
    simp only [timestampPy, hz, h, a1, a2, bind, Except.bind, pure, Except.pure]
  · simp only [timestampPy, hz, h]; rfl
  · simp only [timestampPy, hz, h, bind, Except.bind]
    exact totalSecondsWhole_proven.1 d hv
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- Wrong function: microseconds dropped. -/
def timestampWrongNoUs (tzenv : TzEnv) (env : TsEnv) (self : DT) : Py F64 :=
  timestampPy tzenv env { self with us := 0 }
/-- Wrong function: `fold` ignored. -/
def timestampWrongNoFold (tzenv : TzEnv) (env : TsEnv) (self : DT) : Py F64 :=
  timestampPy tzenv env { self with fold := 0 }
/-- Wrong function: an aware datetime read as local time. -/
def timestampWrongNaive (tzenv : TzEnv) (env : TsEnv) (self : DT) : Py F64 :=
  timestampPy tzenv env { self with tz := none }

theorem timestampWrongNoUs_rejected : ¬ TimestampSpec timestampWrongNoUs := by
  intro h; have := h.2.2.2.2.2.2.2.2.1; revert this; decide +kernel
theorem timestampWrongNoFold_rejected : ¬ TimestampSpec timestampWrongNoFold := by
  intro h; have := h.2.2.2.2.2.1; revert this; decide +kernel
theorem timestampWrongNaive_rejected : ¬ TimestampSpec timestampWrongNaive := by
  intro h; have := h.2.2.2.2.2.2.2.2.2; revert this; decide +kernel

/-! ### Twins -/

/-- `fromtimestamp` agrees between the twins (value, or exception class) for every C library,
callback, timestamp and `tz`. -/
def FromtimestampTwins : Prop :=
  ∀ env cb t tz, SameOutcome (fromtimestampPy env cb t tz) (fromtimestampC env cb t tz)

/-- `fromtimestamp(2**63 - 1)` with glibc: Python converts the int to the double `2**63`
(`math.modf`), outside `time_t` (`OverflowError`); C takes the int as a `time_t` and glibc's
`localtime` fails (`OSError`). The same on 3.15.2. -/
theorem fromtimestampTwins_refuted : ¬ FromtimestampTwins := by
  intro h
  have := h utcEnv pure (.int (2 ^ 63 - 1)) .none_
  have e1 : fromtimestampPy utcEnv pure (.int (2 ^ 63 - 1)) .none_ = .error timeTOverflow := by decide +kernel
  have e2 : fromtimestampC utcEnv pure (.int (2 ^ 63 - 1)) .none_ =
      .error (.named "OSError" "[Errno 75] Value too large for defined data type") := by decide +kernel
  rw [e1, e2] at this; revert this; decide

/-- A C library with a leap second at `78796800` (1972-07-01 00:00:00 UTC): `localtime` gives
23:59:60 there and is one second behind after it (a TZif file with one leap record). -/
def leapEnv : TsEnv :=
  ⟨glibcGm, fun n => if n = 78796800 then .ok [1972, 6, 30, 23, 59, 60] else
    glibcGm (if n > 78796800 then n - 1 else n), fun _ _ => .ok ()⟩

/-- The twins agree on every timestamp below `2**53` in magnitude, every C library. -/
def FromtimestampTwinsSmall : Prop :=
  ∀ env cb (n : Int) tz, n.natAbs < 2 ^ 53 →
    SameOutcome (fromtimestampPy env cb (.int n) tz) (fromtimestampC env cb (.int n) tz)

/-- One day after the leap second, local time: Python's fold probe builds
`datetime(1972, 6, 30, 23, 59, 60)` (`ValueError`, the probe is not clamped, Py:1892-1893); C's
`local()` passes second 60 to `utc_to_seconds`, which does not check it. -/
theorem fromtimestampTwinsSmall_refuted : ¬ FromtimestampTwinsSmall := by
  intro h
  have := h leapEnv pure (78796800 + 86400) .none_ (by decide)
  have e1 : fromtimestampPy leapEnv pure (.int (78796800 + 86400)) .none_ =
      .error (.valueError "second must be in 0..59, not 60") := by decide +kernel
  have e2 : fromtimestampC leapEnv pure (.int (78796800 + 86400)) .none_ =
      .ok ⟨1972, 7, 1, 23, 59, 59, 0, 0, none⟩ := by decide +kernel
  rw [e1, e2] at this; exact this

/-- `utcfromtimestamp`'s warning is the same in both twins: the same text at the same frame. -/
def UtcWarningTwins : Prop := utcMsgPy = utcMsgC ∧ (2 - 2 : Int) = 1 - 1

/-- The texts differ in the suggested call: `fromtimestamp(t, datetime.UTC)` in Python,
`fromtimestamp(timestamp, datetime.UTC)` in C (both at the caller's frame). -/
theorem utcWarningTwins_refuted : ¬ UtcWarningTwins := by
  intro h
  have hne : utcMsgPy ≠ utcMsgC := by
    intro e; have := congrArg String.length e; revert this; unfold utcMsgPy utcMsgC; decide +kernel
  exact hne h.1

/-- `timestamp()` of an aware datetime agrees between the twins for every valid datetime and
every valid tzinfo environment. -/
def TimestampAwareTwins : Prop :=
  ∀ tzenv env (self : DT) z, tzenv.Valid → self.Valid → self.tz = some z →
    SameOutcome (timestampPy tzenv env self) (timestampC tzenv env self)

theorem epochDT_valid : epochDT.Valid := by
  simp only [epochDT, DT.Valid, OptTzOk, Tz.Ok, tzUTC]; decide

theorem timestampAwareTwins_proven : TimestampAwareTwins := by
  intro tzenv env self z hv hs hz
  have T := datetimeSubTwins_proven tzenv self epochDT hv hs epochDT_valid
  simp only [timestampPy, timestampC, hz]
  cases hp : dtSubPy tzenv self epochDT <;> cases hc : dtSubC tzenv self epochDT <;>
    rw [hp, hc] at T <;> simp only [SameOutcome] at T
  · exact T
  · rename_i d1 d2
    subst T
    simp only [bind, Except.bind]
    rw [← totalSecondsTwins_proven]
    cases totalSecondsC d1 <;> rfl

/-- `timestamp()` of a naive datetime agrees between the twins whenever `_mktime()` and
`local_to_seconds` agree (`MktimeLocalTwins`; a leap-second zone is the refuted
`MktimeLocalTwinsAll`) on a value below `2**53`. -/
def TimestampNaiveTwins : Prop :=
  ∀ tzenv env (self : DT) s, self.tz = none → 0 ≤ self.us → self.us < 1000000 →
    dtMktimePy (lt6 env) self = .ok s → dtLocalToSecondsC (lt6 env) self = .ok s → s.natAbs < 2 ^ 53 →
    timestampPy tzenv env self = timestampC tzenv env self

theorem timestampNaiveTwins_proven : TimestampNaiveTwins := by
  intro tzenv env self s hz h0 h1 hp hc hs
  rw [timestampWhole_proven.2.1 tzenv env self s hz hp hs h0 h1]
  simp only [timestampC, hz, hc, bind, Except.bind, pure, Except.pure]

end PyLean.Datetime.T12
