import PyLean.Datetime.T12EProps

/-!
Whole-body statements for four C functions of `Modules/_datetimemodule.c` (CPython 3.15.2)
whose pure-Python twins are stated in `T12AProps`/`T12EProps`:
`truedivide_timedelta_timedelta` (:2414-2434), `delta_total_seconds` (:3032-3053),
`timezone_repr` (:4413-4429) and `datetime_timestamp` (:7083-7118). Each is a property
`...CSpec f` of a function `f`, proven for the C model, with the wrong functions named in the
registry refuted against the same property.

`PyNumber_TrueDivide` of two ints is `long_true_divide` (Objects/longobject.c:4607-4861); it is
taken here at its documented result, `intTrueDiv` (`T12A`): the exact quotient correctly
rounded ("PyLong/PyLong -> float, with correctly rounded result", longobject.c:4601),
`ZeroDivisionError('division by zero')` for a zero divisor, a zero of the quotient's sign for a
zero dividend. Its digit-level mirror `LongObj.trueDivide` is the open
`longobj-true-divide-rounds`; the difftest compares this model with the interpreter.
-/

namespace PyLean.Datetime.T12

open PyLean PyLean.Binary64 PyLean.Binary64.F64 PyLean.Datetime

/-! ### Bounds -/

/-- `|a / b| < M` for integers `a`, `b` with `b ≠ 0` and `|a| < M`. -/
theorem absDivLt (a b : Int) (M : Rat) (hb : b ≠ 0) (ha1 : (a : Rat) < M) (ha2 : -M < (a : Rat)) :
    Rat.abs ((a : Rat) / (b : Rat)) < M := by
  have hbq : (b : Rat) ≠ 0 := by exact_mod_cast hb
  have hq : ((a : Rat) / b) * b = a := Rat.div_mul_cancel hbq
  rw [abs_eq_ite]
  rcases Int.lt_or_gt_of_ne hb with h | h
  · have hb1 : (b : Rat) ≤ ((-1 : Int) : Rat) := Rat.intCast_le_intCast.2 (by omega)
    rw [Rat.intCast_neg, Rat.intCast_one] at hb1
    generalize (a : Rat) / b = q at hq ⊢
    by_cases hq0 : q < 0
    · have : 0 ≤ (-q) * (-((b : Rat) + 1)) := Rat.mul_nonneg (by grind) (by grind)
      grind
    · have : 0 ≤ q * (-((b : Rat) + 1)) := Rat.mul_nonneg (by grind) (by grind)
      grind
  · have hb1 : ((1 : Int) : Rat) ≤ (b : Rat) := Rat.intCast_le_intCast.2 (by omega)
    rw [Rat.intCast_one] at hb1
    generalize (a : Rat) / b = q at hq ⊢
    by_cases hq0 : q < 0
    · have : 0 ≤ (-q) * ((b : Rat) - 1) := Rat.mul_nonneg (by grind) (by grind)
      grind
    · have : 0 ≤ q * ((b : Rat) - 1) := Rat.mul_nonneg (by grind) (by grind)
      grind

/-- A valid `timedelta`'s microsecond count is below `2**80` in magnitude. -/
theorem toUs_small (t : Delta) (ht : t.Valid) : t.toUs.natAbs < 1208925819614629174706176 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ht
  unfold MAX_DELTA_DAYS at h5 h6
  unfold Delta.toUs
  omega

/-- The quotient of a valid count by any nonzero int is finite. -/
theorem ofRat_div_finite (a b : Int) (hb : b ≠ 0) (ha : a.natAbs < 1208925819614629174706176) :
    (F64.ofRat ((a : Rat) / (b : Rat))).isInf = false := by
  have hB : (((1208925819614629174706176 : Int)) : Rat) = 1208925819614629174706176 := by decide
  have h1 : (a : Rat) < (1208925819614629174706176 : Rat) := by
    rw [← hB]; exact Rat.intCast_lt_intCast.2 (by omega)
  have h2 : -(1208925819614629174706176 : Rat) < (a : Rat) := by
    rw [← hB, ← Rat.intCast_neg]; exact Rat.intCast_lt_intCast.2 (by omega)
  have hlt := absDivLt a b _ hb h1 h2
  have hf := (ofRat_isFinite ((a : Rat) / (b : Rat))).2 (by have := big_lt_limit; grind)
  exact isInf_false_of_finite hf

/-! ### `truedivide_timedelta_timedelta` -/

/-- `truedivide_timedelta_timedelta(left, right)`, :2414-2434: `delta_to_microseconds(left)`
(:2420-2422), `delta_to_microseconds(right)` (:2424-2428), each the int
`(days * 86400 + seconds) * 10**6 + us` of the struct fields (:2139-2190; a `timedelta`
subclass's properties are not read), then `PyNumber_TrueDivide` of the two ints (:2430), i.e.
`long_true_divide`. The only failures of the conversions are `MemoryError`s, outside the
model. -/
def truedivDeltaC (left right : Delta) : Py F64 :=
  intTrueDiv left.toUs right.toUs

/-- `timedelta.__truediv__(self, other)` for a `timedelta` `other`, Py:886-896:
`usec = self._to_microseconds()` (:889), then `usec / other._to_microseconds()` (:891), both
ints, so `long_true_divide`. Each `_to_microseconds()` call is fallible (a subclass may
override it). -/
def truedivDeltaPy (selfUs otherUs : Py Int) : Py F64 := do
  let usec ← selfUs
  let o ← otherUs
  intTrueDiv usec o

/-- The whole behaviour of `timedelta / timedelta` in C for every pair of valid timedeltas
(subclass instances included, through their struct fields): `ZeroDivisionError('division by
zero')` for a zero divisor; a zero dividend gives `0.0` over a positive divisor and `-0.0` over
a negative one; otherwise the exact quotient of the microsecond counts correctly rounded to a
double (never an `OverflowError`: the dividend is below `2**80`). With the 3.15.2 witness
`timedelta(512989051, 56607, 467920) / timedelta(0, 8, 529982) == 5196054817349.846`, where
`float(a_us) / float(b_us)` is `5196054817349.845`. -/
def TruedivDeltaCSpec (f : Delta → Delta → Py F64) : Prop :=
  (∀ a b : Delta, a.Valid → b.Valid →
    (b.toUs = 0 → f a b = .error (.zeroDivisionError "division by zero")) ∧
    (b.toUs ≠ 0 → a.toUs = 0 → f a b = .ok (F64.zero (decide (b.toUs < 0)))) ∧
    (b.toUs ≠ 0 → a.toUs ≠ 0 → f a b = .ok (F64.ofRat ((a.toUs : Rat) / (b.toUs : Rat))))) ∧
  f ⟨512989051, 56607, 467920⟩ ⟨0, 8, 529982⟩ = .ok (F64.ofBits 0x4292e73401a91762)

theorem truedivDeltaC_proven : TruedivDeltaCSpec truedivDeltaC := by
  refine ⟨fun a b ha hb => ⟨fun h0 => ?_, fun h0 ha0 => ?_, fun h0 ha0 => ?_⟩, by decide +kernel⟩
  · simp [truedivDeltaC, intTrueDiv, h0]
  · simp [truedivDeltaC, intTrueDiv, h0, ha0]
  · have hf := ofRat_div_finite a.toUs b.toUs h0 (toUs_small a ha)
    simp [truedivDeltaC, intTrueDiv, h0, ha0, hf]

/-- The twins give the same result for every pair of timedeltas whose class does not override
`_to_microseconds` (C reads the struct, Python calls the method). -/
def TruedivDeltaTwins : Prop :=
  ∀ a b : Delta, truedivDeltaC a b = truedivDeltaPy (.ok a.toUs) (.ok b.toUs)

theorem truedivDeltaTwins_proven : TruedivDeltaTwins := fun _ _ => rfl

/-- Wrong function: both counts converted to doubles first (`float(a) / float(b)`). -/
def truedivWrongFdiv (a b : Delta) : Py F64 :=
  if b.toUs = 0 then .error (.zeroDivisionError "division by zero")
  else .ok (F64.div (F64.ofInt a.toUs) (F64.ofInt b.toUs))
/-- Wrong function: floor division (`a // b`) as a float. -/
def truedivWrongFloor (a b : Delta) : Py F64 :=
  if b.toUs = 0 then .error (.zeroDivisionError "division by zero")
  else .ok (F64.ofInt (a.toUs / b.toUs))
/-- Wrong function: the operands swapped (`right / left`). -/
def truedivWrongSwap (a b : Delta) : Py F64 := intTrueDiv b.toUs a.toUs
/-- Wrong function: a zero dividend always `+0.0`. -/
def truedivWrongSign (a b : Delta) : Py F64 :=
  if b.toUs = 0 then .error (.zeroDivisionError "division by zero")
  else .ok (F64.ofRat ((a.toUs : Rat) / (b.toUs : Rat)))

theorem truedivWrongFdiv_rejected : ¬ TruedivDeltaCSpec truedivWrongFdiv := by
  intro h; have := h.2; revert this; decide +kernel
theorem truedivWrongFloor_rejected : ¬ TruedivDeltaCSpec truedivWrongFloor := by
  intro h; have := h.2; revert this; decide +kernel
/-- `timedelta(1) / timedelta(0)` is `ZeroDivisionError`; swapped it is `0.0`. -/
theorem truedivWrongSwap_rejected : ¬ TruedivDeltaCSpec truedivWrongSwap := by
  intro h; have := (h.1 ⟨1, 0, 0⟩ ⟨0, 0, 0⟩ (by decide) (by decide)).1 rfl; revert this; decide +kernel
/-- `timedelta(0) / timedelta(microseconds=-1)` is `-0.0` on 3.15.2. -/
theorem truedivWrongSign_rejected : ¬ TruedivDeltaCSpec truedivWrongSign := by
  intro h
  have := (h.1 ⟨0, 0, 0⟩ ⟨-1, 86399, 999999⟩ (by decide) (by decide)).2.1 (by decide) rfl
  revert this; decide +kernel

/-! ### `delta_total_seconds` -/

/-- The whole behaviour of `timedelta.total_seconds()` in C (`delta_total_seconds`,
:3032-3053: `delta_to_microseconds` of the struct, :3037, then `PyNumber_TrueDivide` by the
module's `us_per_second` int, :3048): for every valid timedelta, subclass instances included
(their properties are never read), the exact value `toUs / 10**6` correctly rounded, never an
exception; on 3.15.2 `timedelta(933969, 13107, 194936).total_seconds()` is
`80694934707.19493` and `timedelta.min.total_seconds()` is `-86399999913600.0`. -/
def TotalSecondsCSpec (f : Delta → Py F64) : Prop :=
  (∀ t : Delta, t.Valid → f t = .ok (F64.ofRat ((t.toUs : Rat) / 1000000))) ∧
  f ⟨933969, 13107, 194936⟩ = .ok (F64.ofBits 0x4232c9cafcb331e7) ∧
  f ⟨-999999999, 0, 0⟩ = .ok (F64.ofInt (-86399999913600))

theorem totalSecondsC_proven : TotalSecondsCSpec totalSecondsC := by
  refine ⟨fun t ht => intTrueDiv_valid t ht, by decide +kernel, by decide +kernel⟩

/-- Wrong function: the count converted to a double, then divided by `1e6`. -/
def totalSecondsCWrongFdiv (t : Delta) : Py F64 := .ok (F64.div (F64.ofInt t.toUs) (F64.ofInt 1000000))
/-- Wrong function: floor division by `10**6`. -/
def totalSecondsCWrongFloor (t : Delta) : Py F64 := .ok (F64.ofInt (t.toUs / 1000000))
/-- Wrong function: the microseconds field dropped (`days * 86400 + seconds`). -/
def totalSecondsCWrongNoUs (t : Delta) : Py F64 := .ok (F64.ofInt (t.days * 86400 + t.seconds))

theorem totalSecondsCWrongFdiv_rejected : ¬ TotalSecondsCSpec totalSecondsCWrongFdiv := by
  intro h; have := h.2.1; revert this; decide +kernel
theorem totalSecondsCWrongFloor_rejected : ¬ TotalSecondsCSpec totalSecondsCWrongFloor := by
  intro h; have := h.2.1; revert this; decide +kernel
theorem totalSecondsCWrongNoUs_rejected : ¬ TotalSecondsCSpec totalSecondsCWrongNoUs := by
  intro h; have := h.2.1; revert this; decide +kernel

/-! ### `timezone_repr` -/

/-- The whole behaviour of `repr()` of a C `timezone` (`timezone_repr`, :4413-4429), for
every outcome of `repr(offset)` and `repr(name)` (the offset may be a `timedelta` subclass
instance, `timezone_new` keeps it, and the name a `str` subclass instance, whose `__repr__` may
be overridden or raise): `Py_TYPE(self)->tp_name` is `"datetime.timezone"` (the type has no
`Py_TPFLAGS_BASETYPE`, so `self` is never a subclass instance); the `utc` singleton is
`'datetime.timezone.utc'` (no `repr` is called); without a name `'datetime.timezone(%R)'` of
the offset, with one `'datetime.timezone(%R, %R)'`, the offset's `repr` before the name's,
an exception of either ending the call. On 3.15.2
`repr(timezone(timedelta(hours=1), 'a%b'))` is
`"datetime.timezone(datetime.timedelta(seconds=3600), 'a%b')"`. -/
def TzReprCSpec (f : Bool → Py String → Option (Py String) → Py String) : Prop :=
  (∀ o n, f true o n = .ok "datetime.timezone.utc") ∧
  (∀ e n, f false (.error e) n = .error e) ∧
  (∀ s, f false (.ok s) none = .ok ("datetime.timezone(" ++ s ++ ")")) ∧
  (∀ s e, f false (.ok s) (some (.error e)) = .error e) ∧
  (∀ s t, f false (.ok s) (some (.ok t)) = .ok ("datetime.timezone(" ++ s ++ ", " ++ t ++ ")")) ∧
  f false (.ok (Delta.repr ⟨0, 3600, 0⟩)) (some (.ok (strRepr "a%b"))) =
    .ok "datetime.timezone(datetime.timedelta(seconds=3600), 'a%b')"

theorem tzReprC_proven : TzReprCSpec tzReprC := by
  refine ⟨fun _ _ => rfl, fun e n => ?_, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, by decide +kernel⟩
  cases n <;> rfl

/-- Wrong function: no `utc` branch. -/
def tzReprCWrongNoUtc (_isUtc : Bool) (o : Py String) (n : Option (Py String)) : Py String :=
  tzReprC false o n
/-- Wrong function: `__qualname__` (`'timezone'`) for `tp_name`. -/
def tzReprCWrongQual (isUtc : Bool) (o : Py String) (n : Option (Py String)) : Py String := do
  if isUtc then return "timezone.utc"
  match n with
  | none => return "timezone(" ++ (← o) ++ ")"
  | some nr => let s ← o; let t ← nr; return "timezone(" ++ s ++ ", " ++ t ++ ")"
/-- Wrong function: the name's `repr` taken before the offset's. -/
def tzReprCWrongOrder (isUtc : Bool) (o : Py String) (n : Option (Py String)) : Py String := do
  if isUtc then return "datetime.timezone.utc"
  match n with
  | none => return "datetime.timezone(" ++ (← o) ++ ")"
  | some nr => let t ← nr; let s ← o; return "datetime.timezone(" ++ s ++ ", " ++ t ++ ")"

theorem tzReprCWrongNoUtc_rejected : ¬ TzReprCSpec tzReprCWrongNoUtc := by
  intro h; have := h.1 (.ok "x") none; revert this; decide
theorem tzReprCWrongQual_rejected : ¬ TzReprCSpec tzReprCWrongQual := by
  intro h; have := h.1 (.ok "x") none; revert this; decide
/-- An offset `repr` raising `TypeError` and a name `repr` raising `ValueError`: `TypeError`
on 3.15.2. -/
theorem tzReprCWrongOrder_rejected : ¬ TzReprCSpec tzReprCWrongOrder := by
  intro h
  have := h.2.1 (.typeError "o") (some (.error (.valueError "n")))
  revert this; decide

/-! ### `datetime_timestamp` -/

/-- The C library under a fixed local offset of 24 hours and one second (`TZ='UTC-24:00:01'`
on glibc, or a TZif file with that offset). -/
def plus86401Env : TsEnv := zoneEnv 86401 86401 0

/-- The naive branch of `timestampC` over `dtLocalToSecondsC` (`local_to_seconds` minus the
epoch): the sentinel test reads `seconds == -1` before the subtraction. -/
theorem timestampC_naive (tzenv : TzEnv) (env : TsEnv) (self : DT) (hz : self.tz = none) :
    timestampC tzenv env self = (do
      let s ← dtLocalToSecondsC (lt6 env) self
      if s = -1 - epochC then throw nullNoExcTs
      return F64.add (F64.ofInt s) (F64.div (F64.ofInt self.us) f1e6)) := by
  simp only [timestampC, hz, dtLocalToSecondsC]
  cases utcToSecondsC self.y self.m self.d self.h self.mi self.s with
  | error e => rfl
  | ok t =>
    simp only [bind, Except.bind]
    cases localToSecondsC (localC (lt6 env)) t self.fold with
    | error e => rfl
    | ok r =>
      simp only [pure, Except.pure]
      by_cases h : r = -1
      · rw [if_pos h, if_pos (by omega)]
      · rw [if_neg h, if_neg (by omega)]

/-- The whole behaviour of `datetime.timestamp()` in C (`datetime_timestamp`, :7083-7118) for
every C library (`localtime`) and tzinfo:
* aware (`HASTZINFO` and a non-`None` member, :7088): `datetime_subtract(self, epoch)`'s
  exception (:7096-7099; a `None` or bad `utcoffset()`), or the exact value of that
  `timedelta` in seconds correctly rounded (`delta_total_seconds`, :7100);
* naive: `local_to_seconds(...)`'s exception (:7104-7111, the `-1` return with an exception
  set); when it computes `-1` itself (its seconds since 0001-01-01 minus one day, i.e. `s =
  -1 - EPOCH_SECONDS` after the epoch), `SystemError` (`returned NULL without setting an exception`)
  (:7112-7113); for every other value `s` minus the epoch, the C double `(double)s + us / 1e6`
  (:7114-7115: the `long long` difference converted to the nearest double, then one double
  addition);
* on 3.15.2, with the C library of America/New_York, 2020-11-01 01:30 is `1604208600.0`
  (`fold=0`) and `1604212200.0` (`fold=1`), 2020-03-08 02:30 is `1583652600.0` (`fold=0`) and
  `1583649000.0` (`fold=1`); naive 1970-01-01 00:00:00.5 under UTC is `0.5` and 1969-12-31
  23:59:59 is `-1.0` (the sentinel is not the Unix `-1`); 2020-01-01 at UTC+1 is
  `1577833200.0`; under `TZ='UTC-24:00:01'`, `datetime(1, 1, 1, fold=1).timestamp()` raises
  `SystemError`. -/
def TimestampCSpec (f : TzEnv → TsEnv → DT → Py F64) : Prop :=
  (∀ tzenv env self e, self.tz = none → dtLocalToSecondsC (lt6 env) self = .error e →
    f tzenv env self = .error e) ∧
  (∀ tzenv env self, self.tz = none → dtLocalToSecondsC (lt6 env) self = .ok (-1 - epochC) →
    f tzenv env self = .error nullNoExcTs) ∧
  (∀ tzenv env self s, self.tz = none → dtLocalToSecondsC (lt6 env) self = .ok s → s ≠ -1 - epochC →
    f tzenv env self = .ok (F64.add (F64.ofInt s) (F64.div (F64.ofInt self.us) f1e6))) ∧
  (∀ tzenv env self z e, self.tz = some z → dtSubC tzenv self epochDT = .error e → f tzenv env self = .error e) ∧
  (∀ tzenv env self z d, self.tz = some z → dtSubC tzenv self epochDT = .ok d → d.Valid →
    f tzenv env self = .ok (F64.ofRat ((d.toUs : Rat) / 1000000))) ∧
  f emptyEnv nyEnv ⟨2020, 11, 1, 1, 30, 0, 0, 0, none⟩ = .ok (F64.ofInt 1604208600) ∧
  f emptyEnv nyEnv ⟨2020, 11, 1, 1, 30, 0, 0, 1, none⟩ = .ok (F64.ofInt 1604212200) ∧
  f emptyEnv gapEnv ⟨2020, 3, 8, 2, 30, 0, 0, 0, none⟩ = .ok (F64.ofInt 1583652600) ∧
  f emptyEnv gapEnv ⟨2020, 3, 8, 2, 30, 0, 0, 1, none⟩ = .ok (F64.ofInt 1583649000) ∧
  f emptyEnv utcEnv ⟨1970, 1, 1, 0, 0, 0, 500000, 0, none⟩ = .ok (F64.ofBits 0x3fe0000000000000) ∧
  f emptyEnv utcEnv ⟨1969, 12, 31, 23, 59, 59, 0, 0, none⟩ = .ok (F64.ofInt (-1)) ∧
  f emptyEnv utcEnv ⟨2020, 1, 1, 0, 0, 0, 0, 0, some ⟨1, .timezone ⟨0, 3600, 0⟩ none⟩⟩ = .ok (F64.ofInt 1577833200) ∧
  f emptyEnv plus86401Env ⟨1, 1, 1, 0, 0, 0, 0, 1, none⟩ = .error nullNoExcTs

theorem timestampC_proven : TimestampCSpec timestampC := by
  refine ⟨fun tzenv env self e hz h => ?_, fun tzenv env self hz h => ?_, fun tzenv env self s hz h hs => ?_,
    fun tzenv env self z e hz h => ?_, fun tzenv env self z d hz h hv => ?_, ?_⟩
  · rw [timestampC_naive _ _ _ hz, h]; rfl
  · rw [timestampC_naive _ _ _ hz, h]; simp only [bind, Except.bind, if_true]; rfl
  · rw [timestampC_naive _ _ _ hz, h]; simp only [bind, Except.bind, if_neg hs]; rfl
  · simp only [timestampC, hz, h]; rfl
  · simp only [timestampC, hz, h, bind, Except.bind]
    exact intTrueDiv_valid d hv
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- Wrong function: microseconds dropped. -/
def timestampCWrongNoUs (tzenv : TzEnv) (env : TsEnv) (self : DT) : Py F64 :=
  timestampC tzenv env { self with us := 0 }
/-- Wrong function: `fold` ignored. -/
def timestampCWrongNoFold (tzenv : TzEnv) (env : TsEnv) (self : DT) : Py F64 :=
  timestampC tzenv env { self with fold := 0 }
/-- Wrong function: an aware datetime read as local time. -/
def timestampCWrongNaive (tzenv : TzEnv) (env : TsEnv) (self : DT) : Py F64 :=
  timestampC tzenv env { self with tz := none }
/-- Wrong function: no sentinel test (the previous model): every `local_to_seconds` value is a
timestamp. -/
def timestampCWrongNoSentinel (tzenv : TzEnv) (env : TsEnv) (self : DT) : Py F64 :=
  match self.tz with
  | some _ => do totalSecondsC (← dtSubC tzenv self epochDT)
  | none => do
    let s ← dtLocalToSecondsC (lt6 env) self
    return F64.add (F64.ofInt s) (F64.div (F64.ofInt self.us) f1e6)
/-- Wrong function: the sentinel read after the epoch subtraction (Unix `-1`). -/
def timestampCWrongUnixSentinel (tzenv : TzEnv) (env : TsEnv) (self : DT) : Py F64 :=
  match self.tz with
  | some _ => do totalSecondsC (← dtSubC tzenv self epochDT)
  | none => do
    let s ← dtLocalToSecondsC (lt6 env) self
    if s = -1 then throw nullNoExcTs
    return F64.add (F64.ofInt s) (F64.div (F64.ofInt self.us) f1e6)

theorem timestampCWrongNoUs_rejected : ¬ TimestampCSpec timestampCWrongNoUs := by
  intro h; have := h.2.2.2.2.2.2.2.2.2.1; revert this; decide +kernel
theorem timestampCWrongNoFold_rejected : ¬ TimestampCSpec timestampCWrongNoFold := by
  intro h; have := h.2.2.2.2.2.2.1; revert this; decide +kernel
theorem timestampCWrongNaive_rejected : ¬ TimestampCSpec timestampCWrongNaive := by
  intro h; have := h.2.2.2.2.2.2.2.2.2.2.2.1; revert this; decide +kernel
/-- `TZ='UTC-24:00:01'`, `datetime(1, 1, 1, fold=1)`: `SystemError` on 3.15.2. -/
theorem timestampCWrongNoSentinel_rejected : ¬ TimestampCSpec timestampCWrongNoSentinel := by
  intro h; have := h.2.2.2.2.2.2.2.2.2.2.2.2; revert this; decide +kernel
/-- Naive 1969-12-31 23:59:59 under UTC: `-1.0` on 3.15.2. -/
theorem timestampCWrongUnixSentinel_rejected : ¬ TimestampCSpec timestampCWrongUnixSentinel := by
  intro h; have := h.2.2.2.2.2.2.2.2.2.2.1; revert this; decide +kernel

/-! ### The naive twins and the sentinel -/

/-- Under a local offset of `+24:00:01`, naive `datetime(1, 1, 1, fold=1)`: `_mktime()` and
`local_to_seconds` agree on `u1` (`-1` before the epoch is subtracted); Python returns
`-62135683201.0`, C hits its `seconds == -1` sentinel and raises `SystemError` (3.15.2, with
`TZ='UTC-24:00:01'`; bugs/datetime-timestamp-minus-one-sentinel.yaml). -/
theorem timestampNaiveTwins_refuted : ¬ TimestampNaiveTwins := by
  intro h
  have := h emptyEnv plus86401Env ⟨1, 1, 1, 0, 0, 0, 0, 1, none⟩ (-1 - epochC) rfl (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide)
  revert this; decide +kernel

/-- `timestamp()` of a naive datetime is the same double in both twins whenever `_mktime()` and
`local_to_seconds` agree on a value below `2**53` that is not C's sentinel `-1` (before the
epoch subtraction: `s != -1 - EPOCH_SECONDS`, a time before 0001-01-01 that only a local offset
beyond 24 hours reaches). -/
def TimestampNaiveTwinsNoSentinel : Prop :=
  ∀ tzenv env (self : DT) s, self.tz = none → 0 ≤ self.us → self.us < 1000000 →
    dtMktimePy (lt6 env) self = .ok s → dtLocalToSecondsC (lt6 env) self = .ok s → s.natAbs < 2 ^ 53 →
    s ≠ -1 - epochC →
    timestampPy tzenv env self = timestampC tzenv env self

theorem timestampNaiveTwinsNoSentinel_proven : TimestampNaiveTwinsNoSentinel := by
  intro tzenv env self s hz h0 h1 hp hc hs hn
  rw [timestampWhole_proven.2.1 tzenv env self s hz hp hs h0 h1, timestampC_proven.2.2.1 tzenv env self s hz hc hn]

/-! ### Closed statements for the registry -/

def TruedivDeltaCWhole : Prop := TruedivDeltaCSpec truedivDeltaC
theorem truedivDeltaCWhole_holds : TruedivDeltaCWhole := truedivDeltaC_proven
def TotalSecondsCWhole : Prop := TotalSecondsCSpec totalSecondsC
theorem totalSecondsCWhole_holds : TotalSecondsCWhole := totalSecondsC_proven
def TzReprCWhole : Prop := TzReprCSpec tzReprC
theorem tzReprCWhole_holds : TzReprCWhole := tzReprC_proven
def TimestampCWhole : Prop := TimestampCSpec timestampC
theorem timestampCWhole_holds : TimestampCWhole := timestampC_proven

end PyLean.Datetime.T12
