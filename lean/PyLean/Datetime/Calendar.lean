import PyLean.Datetime.Delta

/-!
The proleptic Gregorian calendar core of `date`: ordinals, ISO calendar,
`date ± timedelta` and the field checks, after `Lib/_pydatetime.py` and
`Modules/_datetimemodule.c` (CPython 3.15.2).

The C helpers use truncating `/` and `%` on `int` (`Int.tdiv`, `Int.tmod`);
Python uses floor division. Where the source asserts that its inputs are
in range (e.g. `assert(ordinal >= 1)`), the C model still uses the C operators,
so their agreement with Python is a theorem rather than a modelling choice.
-/

namespace PyLean.Datetime

open PyLean

def MINYEAR : Int := 1
def MAXYEAR : Int := 9999
/-- `date.max.toordinal()`, `_MAXORDINAL` (_pydatetime.py:26), C `MAXORDINAL`. -/
def MAXORDINAL : Int := 3652059

/-- `_is_leap`, _pydatetime.py:47-49; C `is_leap` (:425-435) casts to
`unsigned int` first, which agrees for the non-negative years it is given. -/
def isLeap (y : Int) : Bool := y % 4 == 0 && (y % 100 != 0 || y % 400 == 0)

/-- `_DAYS_IN_MONTH`, _pydatetime.py:38 (index 0 is a placeholder). -/
def daysInMonthTable (m : Int) : Int :=
  [-1, 31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31].getD m.toNat (-1)

/-- `_DAYS_BEFORE_MONTH`, _pydatetime.py:40-44. -/
def daysBeforeMonthTable (m : Int) : Int :=
  [-1, 0, 31, 59, 90, 120, 151, 181, 212, 243, 273, 304, 334].getD m.toNat (-1)

/-- `_days_in_month`, _pydatetime.py:56-61; C `days_in_month`, :439-447.
Both assert `1 <= month <= 12`; every caller establishes it. -/
def daysInMonth (y m : Int) : Int :=
  if m = 2 ∧ isLeap y then 29 else daysInMonthTable m

/-- `_days_before_month`, _pydatetime.py:63-66; C `days_before_month`, :451-461. -/
def daysBeforeMonth (y m : Int) : Int :=
  daysBeforeMonthTable m + (if m > 2 ∧ isLeap y then 1 else 0)

/-- `_days_before_year`, _pydatetime.py:51-54. -/
def daysBeforeYear (year : Int) : Int :=
  let y := year - 1
  y * 365 + y / 4 - y / 100 + y / 400

/-- `_ymd2ord`, _pydatetime.py:68-75 (asserts a valid date; callers ensure it). -/
def ymd2ord (y m d : Int) : Int := daysBeforeYear y + daysBeforeMonth y m + d

def DI400Y : Int := 146097
def DI100Y : Int := 36524
def DI4Y : Int := 1461

/-- The month search at the end of `_ord2ymd`, _pydatetime.py:140-153: month
and day from the 0-based day of the year `n`. -/
def monthDayPy (leapyear : Bool) (n : Int) : Int × Int :=
  -- `(n + 50) >> 5` is floor division by 32
  let month := (n + 50) / 32
  let preceding := daysBeforeMonthTable month + (if month > 2 ∧ leapyear then 1 else 0)
  let (month, preceding) :=
    if preceding > n then
      let month := month - 1
      (month, preceding - (daysInMonthTable month + (if month = 2 ∧ leapyear then 1 else 0)))
    else (month, preceding)
  (month, n - preceding + 1)

/-- `_ord2ymd`, _pydatetime.py:93-153. The two `assert`s are invariants of the
arithmetic and are not modelled. -/
def ord2ymd (n : Int) : Int × Int × Int :=
  let n := n - 1
  let n400 := n / DI400Y
  let n := n % DI400Y
  let year := n400 * 400 + 1
  let n100 := n / DI100Y
  let n := n % DI100Y
  let n4 := n / DI4Y
  let n := n % DI4Y
  let n1 := n / 365
  let n := n % 365
  let year := year + n100 * 100 + n4 * 4 + n1
  if n1 = 4 ∨ n100 = 4 then (year - 1, 12, 31)
  else
    let leapyear := decide (n1 = 3 ∧ (n4 ≠ 24 ∨ n100 = 3))
    let (month, day) := monthDayPy leapyear n
    (year, month, day)

/-! ### C calendar helpers -/

/-- C `days_before_year`, :467-476 (truncating division; asserts `year >= 1`). -/
def daysBeforeYearC (year : Int) : Int :=
  let y := year - 1
  y * 365 + y.tdiv 4 - y.tdiv 100 + y.tdiv 400

/-- C `ymd_to_ord`, :571-574, with the shared `daysBeforeMonth` (equal to C's
`daysBeforeMonthC` on the date range; `ymdToOrdCSrc` is the literal mirror and
`YmdToOrdTwins` ties the two). -/
def ymdToOrdC (y m d : Int) : Int := daysBeforeYearC y + daysBeforeMonth y m + d

/-- The month search at the end of C `ord_to_ymd`, :487-567; the estimate
correction uses `days_in_month(year, month)`. -/
def monthDayC (year : Int) (leapyear : Bool) (n : Int) : Int × Int :=
  -- `(n + 50) >> 5`: arithmetic shift, i.e. floor division by 32
  let month := (n + 50) / 32
  let preceding := daysBeforeMonthTable month + (if month > 2 ∧ leapyear then 1 else 0)
  let (month, preceding) :=
    if preceding > n then
      let month := month - 1
      (month, preceding - daysInMonth year month)
    else (month, preceding)
  (month, n - preceding + 1)

/-- C `ord_to_ymd`, :487-567 (asserts `ordinal >= 1`; callers check it). -/
def ordToYmdC (ordinal : Int) : Int × Int × Int :=
  let ordinal := ordinal - 1
  let n400 := ordinal.tdiv DI400Y
  let n := ordinal.tmod DI400Y
  let year := n400 * 400 + 1
  let n100 := n.tdiv DI100Y
  let n := n.tmod DI100Y
  let n4 := n.tdiv DI4Y
  let n := n.tmod DI4Y
  let n1 := n.tdiv 365
  let n := n.tmod 365
  let year := year + n100 * 100 + n4 * 4 + n1
  if n1 = 4 ∨ n100 = 4 then (year - 1, 12, 31)
  else
    let leapyear := decide (n1 = 3 ∧ (n4 ≠ 24 ∨ n100 = 3))
    let (month, day) := monthDayC year leapyear n
    (year, month, day)

/-! ### Field checks -/

/-- The range checks of `_check_date_fields`, _pydatetime.py:578-589, and C `check_date_args`,
:659-680 (same order and messages), with the offending int printed as is. That is C (whose
ints are C ints) and Python for every int of at most 4300 digits; Python's own check is
`checkDatePy`, which formats through the digit limit. -/
def checkDate (y m d : Int) : Py (Int × Int × Int) :=
  if ¬(MINYEAR ≤ y ∧ y ≤ MAXYEAR) then .error (.valueError s!"year must be in 1..9999, not {y}")
  else if ¬(1 ≤ m ∧ m ≤ 12) then .error (.valueError s!"month must be in 1..12, not {m}")
  else
    let dim := daysInMonth y m
    if ¬(1 ≤ d ∧ d ≤ dim) then
      .error (.valueError s!"day {d} must be in range 1..{dim} for month {m} in year {y}")
    else .ok (y, m, d)

/-- `_check_date_fields`, _pydatetime.py:578-589, after `_index`: each f-string formats the
offending int (:583, :585, :588), which raises the digit-limit `ValueError` for an int of more
than 4300 digits (`fmtIntErr`); `checkDatePy_eq` says it is `checkDate` on every smaller int. -/
def checkDatePy (y m d : Int) : Py (Int × Int × Int) :=
  if ¬(MINYEAR ≤ y ∧ y ≤ MAXYEAR) then fmtIntErr y (fun t => .valueError s!"year must be in 1..9999, not {t}")
  else if ¬(1 ≤ m ∧ m ≤ 12) then fmtIntErr m (fun t => .valueError s!"month must be in 1..12, not {t}")
  else
    let dim := daysInMonth y m
    if ¬(1 ≤ d ∧ d ≤ dim) then
      fmtIntErr d (fun t => .valueError s!"day {t} must be in range 1..{dim} for month {m} in year {y}")
    else .ok (y, m, d)

/-- A valid `date` value. -/
def ValidDate (y m d : Int) : Prop :=
  MINYEAR ≤ y ∧ y ≤ MAXYEAR ∧ 1 ≤ m ∧ m ≤ 12 ∧ 1 ≤ d ∧ d ≤ daysInMonth y m

instance (y m d : Int) : Decidable (ValidDate y m d) := by unfold ValidDate; infer_instance

/-- The range checks of `_check_time_fields`, _pydatetime.py:591-606 with `fold=0`, and C
`check_time_args`, :686-711, with the offending int printed as is (C, and Python for ints of
at most 4300 digits; Python's own check is `checkTimePy`). -/
def checkTime (h mi s us : Int) : Py (Int × Int × Int × Int) :=
  if ¬(0 ≤ h ∧ h ≤ 23) then .error (.valueError s!"hour must be in 0..23, not {h}")
  else if ¬(0 ≤ mi ∧ mi ≤ 59) then .error (.valueError s!"minute must be in 0..59, not {mi}")
  else if ¬(0 ≤ s ∧ s ≤ 59) then .error (.valueError s!"second must be in 0..59, not {s}")
  else if ¬(0 ≤ us ∧ us ≤ 999999) then
    .error (.valueError s!"microsecond must be in 0..999999, not {us}")
  else .ok (h, mi, s, us)

/-- `_check_time_fields`, _pydatetime.py:591-606 with `fold=0`, after `_index`: each f-string
formats the offending int (:597, :599, :601, :603), which raises the digit-limit `ValueError`
for an int of more than 4300 digits (`fmtIntErr`); `checkTimePy_eq` says it is `checkTime` on
every smaller int. -/
def checkTimePy (h mi s us : Int) : Py (Int × Int × Int × Int) :=
  if ¬(0 ≤ h ∧ h ≤ 23) then fmtIntErr h (fun t => .valueError s!"hour must be in 0..23, not {t}")
  else if ¬(0 ≤ mi ∧ mi ≤ 59) then fmtIntErr mi (fun t => .valueError s!"minute must be in 0..59, not {t}")
  else if ¬(0 ≤ s ∧ s ≤ 59) then fmtIntErr s (fun t => .valueError s!"second must be in 0..59, not {t}")
  else if ¬(0 ≤ us ∧ us ≤ 999999) then
    fmtIntErr us (fun t => .valueError s!"microsecond must be in 0..999999, not {t}")
  else .ok (h, mi, s, us)

/-- Python's checks are the plain ones on every int of at most 4300 digits. -/
theorem checkDatePy_eq (y m d : Int) (hy : y.natAbs < 10 ^ 4300) (hm : m.natAbs < 10 ^ 4300)
    (hd : d.natAbs < 10 ^ 4300) : checkDatePy y m d = checkDate y m d := by
  unfold checkDatePy checkDate
  simp only [fmtIntErr_small _ _ hy, fmtIntErr_small _ _ hm, fmtIntErr_small _ _ hd, dt_toString_str]

theorem checkTimePy_eq (h mi s us : Int) (hh : h.natAbs < 10 ^ 4300) (hmi : mi.natAbs < 10 ^ 4300)
    (hs : s.natAbs < 10 ^ 4300) (hu : us.natAbs < 10 ^ 4300) :
    checkTimePy h mi s us = checkTime h mi s us := by
  unfold checkTimePy checkTime
  simp only [fmtIntErr_small _ _ hh, fmtIntErr_small _ _ hmi, fmtIntErr_small _ _ hs,
    fmtIntErr_small _ _ hu, dt_toString_str]

/-- Where the plain check raises, Python's raises too: its exception, or the digit-limit
`ValueError`; where it succeeds, Python's gives the same value. -/
theorem checkDatePy_cases (y m d : Int) :
    (∀ r, checkDate y m d = .ok r → checkDatePy y m d = .ok r) ∧
    (∀ e, checkDate y m d = .error e →
      checkDatePy y m d = .error e ∨ checkDatePy y m d = .error (.valueError intStrLimitMsg)) ∧
    (∀ r, checkDatePy y m d = .ok r → checkDate y m d = .ok r) := by
  unfold checkDatePy checkDate
  refine ⟨fun r h => ?_, fun e h => ?_, fun r h => ?_⟩
  · split at h
    · cases h
    · split at h
      · cases h
      · dsimp only at h ⊢
        split at h
        · cases h
        · rw [if_neg (by assumption), if_neg (by assumption), if_neg (by assumption)]; exact h
  · split at h
    · rw [if_pos (by assumption)]; cases h
      rcases fmtIntErr_cases (α := Int × Int × Int) y (fun t => PyExc.valueError s!"year must be in 1..9999, not {t}") with x | x <;> rw [x] <;> simp
    · rw [if_neg (by assumption)]
      split at h
      · rw [if_pos (by assumption)]; cases h
        rcases fmtIntErr_cases (α := Int × Int × Int) m (fun t => PyExc.valueError s!"month must be in 1..12, not {t}") with x | x <;> rw [x] <;> simp
      · rw [if_neg (by assumption)]
        dsimp only at h ⊢
        split at h
        · rw [if_pos (by assumption)]; cases h
          rcases fmtIntErr_cases (α := Int × Int × Int) d (fun t => PyExc.valueError s!"day {t} must be in range 1..{daysInMonth y m} for month {m} in year {y}") with x | x <;> rw [x] <;> simp
        · cases h
  · split at h
    · rcases fmtIntErr_cases (α := Int × Int × Int) y (fun t => PyExc.valueError s!"year must be in 1..9999, not {t}") with x | x <;> rw [x] at h <;> cases h
    · rw [if_neg (by assumption)]
      split at h
      · rcases fmtIntErr_cases (α := Int × Int × Int) m (fun t => PyExc.valueError s!"month must be in 1..12, not {t}") with x | x <;> rw [x] at h <;> cases h
      · rw [if_neg (by assumption)]
        dsimp only at h ⊢
        split at h
        · rcases fmtIntErr_cases (α := Int × Int × Int) d (fun t => PyExc.valueError s!"day {t} must be in range 1..{daysInMonth y m} for month {m} in year {y}") with x | x <;> rw [x] at h <;> cases h
        · rw [if_neg (by assumption)]; exact h

/-- A `fmtIntErr` raise is either `mk`'s exception or the digit-limit `ValueError`. -/
theorem fmtIntErr_rel {α : Type} (x : Int) (mk : String → PyExc) (e : PyExc)
    (h : (Except.error (mk (toString x)) : Py α) = .error e) :
    (fmtIntErr x mk : Py α) = .error e ∨ (fmtIntErr x mk : Py α) = .error (.valueError intStrLimitMsg) := by
  rcases fmtIntErr_cases (α := α) x mk with h' | h'
  · exact Or.inr h'
  · exact Or.inl (h'.trans h)

theorem fmtIntErr_ne_ok {α : Type} (x : Int) (mk : String → PyExc) (r : α) :
    (fmtIntErr x mk : Py α) ≠ .ok r := by
  intro h
  rcases fmtIntErr_cases (α := α) x mk with h' | h' <;> rw [h'] at h <;> cases h

theorem checkTimePy_cases (h mi s us : Int) :
    (∀ r, checkTime h mi s us = .ok r → checkTimePy h mi s us = .ok r) ∧
    (∀ e, checkTime h mi s us = .error e →
      checkTimePy h mi s us = .error e ∨ checkTimePy h mi s us = .error (.valueError intStrLimitMsg)) ∧
    (∀ r, checkTimePy h mi s us = .ok r → checkTime h mi s us = .ok r) := by
  unfold checkTimePy checkTime
  refine ⟨fun r hr => ?_, fun e he => ?_, fun r hr => ?_⟩
  · split at hr
    · cases hr
    · rw [if_neg (by assumption)]
      split at hr
      · cases hr
      · rw [if_neg (by assumption)]
        split at hr
        · cases hr
        · rw [if_neg (by assumption)]
          split at hr
          · cases hr
          · rw [if_neg (by assumption)]; exact hr
  · split at he
    · rw [if_pos (by assumption)]; exact fmtIntErr_rel _ _ _ he
    · rw [if_neg (by assumption)]
      split at he
      · rw [if_pos (by assumption)]; exact fmtIntErr_rel _ _ _ he
      · rw [if_neg (by assumption)]
        split at he
        · rw [if_pos (by assumption)]; exact fmtIntErr_rel _ _ _ he
        · rw [if_neg (by assumption)]
          split at he
          · rw [if_pos (by assumption)]; exact fmtIntErr_rel _ _ _ he
          · cases he
  · split at hr
    · exact absurd hr (fmtIntErr_ne_ok _ _ _)
    · rw [if_neg (by assumption)]
      split at hr
      · exact absurd hr (fmtIntErr_ne_ok _ _ _)
      · rw [if_neg (by assumption)]
        split at hr
        · exact absurd hr (fmtIntErr_ne_ok _ _ _)
        · rw [if_neg (by assumption)]
          split at hr
          · exact absurd hr (fmtIntErr_ne_ok _ _ _)
          · rw [if_neg (by assumption)]; exact hr

/-- Python's date check succeeds exactly as the plain one does. -/
theorem checkDatePy_ok_iff (y m d : Int) (r : Int × Int × Int) :
    checkDatePy y m d = .ok r ↔ checkDate y m d = .ok r :=
  ⟨(checkDatePy_cases y m d).2.2 r, (checkDatePy_cases y m d).1 r⟩

theorem checkTimePy_ok_iff (h mi s us : Int) (r : Int × Int × Int × Int) :
    checkTimePy h mi s us = .ok r ↔ checkTime h mi s us = .ok r :=
  ⟨(checkTimePy_cases h mi s us).2.2 r, (checkTimePy_cases h mi s us).1 r⟩

/-- Where the plain check raises `ValueError`, Python's raises `ValueError` too. -/
theorem checkDatePy_raises (y m d : Int) (h : (checkDate y m d).raises "ValueError") :
    (checkDatePy y m d).raises "ValueError" := by
  obtain ⟨e, he, hc⟩ := h
  rcases (checkDatePy_cases y m d).2.1 e he with h' | h'
  · exact ⟨e, h', hc⟩
  · exact ⟨_, h', rfl⟩

theorem checkTimePy_raises (h mi s us : Int) (hr : (checkTime h mi s us).raises "ValueError") :
    (checkTimePy h mi s us).raises "ValueError" := by
  obtain ⟨e, he, hc⟩ := hr
  rcases (checkTimePy_cases h mi s us).2.1 e he with h' | h'
  · exact ⟨e, h', hc⟩
  · exact ⟨_, h', rfl⟩

/-- A message that is a `ValueError` stays one through the digit limit. -/
theorem fmtIntErr_valueError {α : Type} (x : Int) (msg : String → String) :
    (fmtIntErr x (fun t => .valueError (msg t)) : Py α).raises "ValueError" := by
  rcases fmtIntErr_cases (α := α) x (fun t => .valueError (msg t)) with h | h <;> rw [h] <;> exact ⟨_, rfl, rfl⟩

/-! ### Field checks in C -/

/-- C `is_leap`, :425-435: the year is cast to `unsigned int` first. -/
def isLeapC (year : Int) : Bool :=
  let ayear := year % 4294967296
  ayear % 4 == 0 && (ayear % 100 != 0 || ayear % 400 == 0)

/-- C `_days_before_month[]`, :418-421 (index 0 is unused and 0). -/
def daysBeforeMonthTableC (m : Int) : Int :=
  [0, 0, 31, 59, 90, 120, 151, 181, 212, 243, 273, 304, 334].getD m.toNat 0

/-- C `days_before_month`, :451-461, with C's own table and `is_leap` (asserts
`1 <= month <= 12`). `ymdToOrdC` uses the shared `daysBeforeMonth`, which equals this on
the date range (`YmdToOrdTwins`). -/
def daysBeforeMonthC (year month : Int) : Int :=
  let days := daysBeforeMonthTableC month
  if month > 2 ∧ isLeapC year then days + 1 else days

/-- C `ymd_to_ord`, :571-574, from `days_before_year` and `days_before_month` as written. -/
def ymdToOrdCSrc (y m d : Int) : Int := daysBeforeYearC y + daysBeforeMonthC y m + d

/-- C `_days_in_month[]`, :413-416 (index 0 is unused and 0). -/
def daysInMonthTableC (m : Int) : Int :=
  [0, 31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31].getD m.toNat 0

/-- C `days_in_month`, :439-447 (asserts `1 <= month <= 12`). -/
def daysInMonthC (year month : Int) : Int :=
  if month = 2 ∧ isLeapC year then 29 else daysInMonthTableC month

/-- C `check_date_args`, :659-680, on C ints: `0` or `ValueError`. -/
def checkDateArgsC (year month day : Int) : Py Unit :=
  if year < MINYEAR ∨ year > MAXYEAR then
    -- "year must be in %d..%d, not %d" with MINYEAR, MAXYEAR
    .error (.valueError s!"year must be in 1..9999, not {year}")
  else if month < 1 ∨ month > 12 then
    .error (.valueError s!"month must be in 1..12, not {month}")
  else
    let dim := daysInMonthC year month
    if day < 1 ∨ day > dim then
      .error (.valueError s!"day {day} must be in range 1..{dim} for month {month} in year {year}")
    else .ok ()

/-- C `check_time_args`, :686-711, on C ints. -/
def checkTimeArgsC (h m s us fold : Int) : Py Unit :=
  if h < 0 ∨ h > 23 then .error (.valueError s!"hour must be in 0..23, not {h}")
  else if m < 0 ∨ m > 59 then .error (.valueError s!"minute must be in 0..59, not {m}")
  else if s < 0 ∨ s > 59 then .error (.valueError s!"second must be in 0..59, not {s}")
  else if us < 0 ∨ us > 999999 then
    .error (.valueError s!"microsecond must be in 0..999999, not {us}")
  else if fold ≠ 0 ∧ fold ≠ 1 then .error (.valueError s!"fold must be either 0 or 1, not {fold}")
  else .ok ()

/-- `new_date_ex`'s check, :1168-1187: `check_date_args`, then the fields. -/
def checkDateC (year month day : Int) : Py (Int × Int × Int) := do
  checkDateArgsC year month day
  return (year, month, day)

/-! ### Ordinals and arithmetic -/

/-- `PyArg_ParseTuple` format `i`: a C `int`. -/
def fitsCInt (x : Int) : Prop := -2 ^ 31 ≤ x ∧ x ≤ 2 ^ 31 - 1

instance (x : Int) : Decidable (fitsCInt x) := by unfold fitsCInt; infer_instance

theorem fitsCInt_lim {x : Int} (h : fitsCInt x) : x.natAbs < 10 ^ 4300 :=
  natAbs_lt_limit x (by unfold fitsCInt at h; omega)

/-- On C ints Python's date check is the plain one. -/
theorem checkDatePy_eq_C {y m d : Int} (hy : fitsCInt y) (hm : fitsCInt m) (hd : fitsCInt d) :
    checkDatePy y m d = checkDate y m d :=
  checkDatePy_eq y m d (fitsCInt_lim hy) (fitsCInt_lim hm) (fitsCInt_lim hd)

theorem checkTimePy_eq_C {h mi s us : Int} (hh : fitsCInt h) (hm : fitsCInt mi) (hs : fitsCInt s)
    (hu : fitsCInt us) : checkTimePy h mi s us = checkTime h mi s us :=
  checkTimePy_eq h mi s us (fitsCInt_lim hh) (fitsCInt_lim hm) (fitsCInt_lim hs) (fitsCInt_lim hu)


/-- `date.fromordinal(n)`, _pydatetime.py:1050-1057: `cls(y, m, d)` checks the fields with
`_check_date_fields`, whose message formats the year, which has more than 4300 digits for a
large enough `n`. -/
def fromordinalPy (n : Int) : Py (Int × Int × Int) :=
  let (y, m, d) := ord2ymd n
  checkDatePy y m d

/-- `date.fromordinal(n)` in C, `datetime_date_fromordinal_impl`, :3406-3419 (the clinic
`int` conversion, then the `ordinal >= 1` check). -/
def fromordinalC (n : Int) : Py (Int × Int × Int) :=
  if ¬fitsCInt n then .error (.overflowError "Python int too large to convert to C int")
  else if n < 1 then .error (.valueError "ordinal must be >= 1")
  else let (y, m, d) := ordToYmdC n; checkDateC y m d

/-- `date.toordinal()`, _pydatetime.py:1176-1182. -/
def toordinal (y m d : Int) : Int := ymd2ord y m d

/-- `date + timedelta`, _pydatetime.py:1238-1245. -/
def dateAddPy (y m d : Int) (t : Delta) : Py (Int × Int × Int) :=
  let o := toordinal y m d + t.days
  if 0 < o ∧ o ≤ MAXORDINAL then fromordinalPy o
  else .error (.overflowError "result out of range")

/-- `normalize_y_m_d`, _datetimemodule.c:771-831. -/
def normalizeYMDC (y m d : Int) : Py (Int × Int × Int) :=
  let dim := daysInMonth y m
  let r : Option (Int × Int × Int) :=
    if d < 1 ∨ d > dim then
      if d = 0 then
        let m := m - 1
        if m > 0 then some (y, m, daysInMonth y m) else some (y - 1, 12, 31)
      else if d = dim + 1 then
        let m := m + 1
        if m > 12 then some (y + 1, 1, 1) else some (y, m, 1)
      else
        let ordinal := ymdToOrdC y m 1 + d - 1
        if ordinal < 1 ∨ ordinal > MAXORDINAL then none
        else some (ordToYmdC ordinal)
    else some (y, m, d)
  match r with
  | some (y, m, d) =>
    if MINYEAR ≤ y ∧ y ≤ MAXYEAR then .ok (y, m, d)
    else .error (.overflowError "date value out of range")
  | none => .error (.overflowError "date value out of range")

/-- `normalize_date`, _datetimemodule.c:837-841: `normalize_y_m_d`, used by
`add_date_timedelta` and `normalize_datetime`. -/
def normalizeDateC (y m d : Int) : Py (Int × Int × Int) := normalizeYMDC y m d

/-- `add_date_timedelta`, _datetimemodule.c:3547-3559 (`negate = 0`): `normalize_date`
(:3556), then `new_date_subclass_ex` for the base class, i.e. `new_date_ex`, whose
`check_date_args` cannot fail after normalization. -/
def dateAddC (y m d : Int) (t : Delta) : Py (Int × Int × Int) := do
  let (y, m, d) ← normalizeDateC y m (d + t.days)
  checkDate y m d

/-! ### ISO calendar -/

/-- `_isoweek1monday`, _pydatetime.py:2444-2452; C `iso_week1_monday`,
:586-598 (same arithmetic; C uses `%` on a positive left operand). -/
def isoWeek1Monday (year : Int) : Int :=
  let firstday := ymd2ord year 1 1
  let firstweekday := (firstday + 6) % 7
  let week1monday := firstday - firstweekday
  if firstweekday > 3 then week1monday + 7 else week1monday

/-- `date.isocalendar()`, _pydatetime.py:1270-1296; C `date_isocalendar`,
:3878-3911 (its `divmod` helper rounds towards minus infinity, like Python). -/
def isocalendar (y m d : Int) : Int × Int × Int :=
  let week1monday := isoWeek1Monday y
  let today := ymd2ord y m d
  let week := (today - week1monday) / 7
  let day := (today - week1monday) % 7
  if week < 0 then
    let year := y - 1
    let week1monday := isoWeek1Monday year
    (year, (today - week1monday) / 7 + 1, (today - week1monday) % 7 + 1)
  else if week ≥ 52 ∧ today ≥ isoWeek1Monday (y + 1) then (y + 1, 1, day + 1)
  else (y, week + 1, day + 1)

/-- `_isoweek_to_gregorian`, _pydatetime.py:522-551. -/
def isoweekToGregorianPy (year week day : Int) : Py (Int × Int × Int) :=
  -- each message is an f-string of the offending int: past 4300 digits, the digit-limit
  -- `ValueError` (`fmtIntErr`)
  if ¬(MINYEAR ≤ year ∧ year ≤ MAXYEAR) then
    fmtIntErr year (fun t => .valueError s!"year must be in 1..9999, not {t}")
  else
    let outOfRange :=
      if ¬(0 < week ∧ week < 53) then
        if week = 53 then
          let firstWeekday := ymd2ord year 1 1 % 7
          ¬(firstWeekday = 4 ∨ (firstWeekday = 3 ∧ isLeap year))
        else True
      else False
    if outOfRange then fmtIntErr week (fun t => .valueError s!"Invalid week: {t}")
    else if ¬(0 < day ∧ day < 8) then
      fmtIntErr day (fun t => .valueError s!"Invalid weekday: {t} (range is [1, 7])")
    else
      let dayOffset := (week - 1) * 7 + (day - 1)
      .ok (ord2ymd (isoWeek1Monday year + dayOffset))

/-- `date.fromisocalendar(year, week, day)`, _pydatetime.py:1078-1082. -/
def fromisocalendarPy (year week day : Int) : Py (Int × Int × Int) := do
  let (y, m, d) ← isoweekToGregorianPy year week day
  checkDatePy y m d

/-- C `weekday`, :578-581. -/
def weekdayC (y m d : Int) : Int := (ymdToOrdC y m d + 6).tmod 7

/-- C `iso_to_ymd`, :601-634; returns the C status code or the date. -/
def isoToYmdC (isoYear isoWeek isoDay : Int) : Except Int (Int × Int × Int) :=
  if isoYear < MINYEAR ∨ isoYear > MAXYEAR then .error (-4)
  else
    let outOfRange :=
      if isoWeek ≤ 0 ∨ isoWeek ≥ 53 then
        if isoWeek = 53 then
          let firstWeekday := weekdayC isoYear 1 1
          ¬(firstWeekday = 3 ∨ (firstWeekday = 2 ∧ isLeap isoYear))
        else True
      else False
    if outOfRange then .error (-2)
    else if isoDay ≤ 0 ∨ isoDay ≥ 8 then .error (-3)
    else
      let day1 := isoWeek1Monday isoYear
      let dayOffset := (isoWeek - 1) * 7 + isoDay - 1
      .ok (ordToYmdC (day1 + dayOffset))

/-- `date.fromisocalendar`, `datetime_date_fromisocalendar_impl`, :3478-3503, after the
clinic `int` conversions of `year`, `week` and `day`. Until 3.14 the C code turned their
`OverflowError` into `ValueError("ISO calendar component out of range")`; the clinic wrapper
does not, so the `OverflowError` now reaches the caller. -/
def fromisocalendarC (year week day : Int) : Py (Int × Int × Int) :=
  if ¬(fitsCInt year ∧ fitsCInt week ∧ fitsCInt day) then
    .error (.overflowError "Python int too large to convert to C int")
  else
    match isoToYmdC year week day with
    | .error (-4) => .error (.valueError s!"year must be in 1..9999, not {year}")
    | .error (-2) => .error (.valueError s!"Invalid week: {week}")
    | .error _ => .error (.valueError s!"Invalid weekday: {day} (range is [1, 7])")
    | .ok (y, m, d) => checkDate y m d

end PyLean.Datetime
