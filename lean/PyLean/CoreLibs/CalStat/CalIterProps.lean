import PyLean.CoreLibs.CalStat.CalObjProps

/-!
Properties of `weekday`, `timegm` and the methods of `Calendar` (`CalObj.lean`), for any `self`. `XIs f` says
what the outcome of `f` is for every input; the entry is `XIs` of the mirror.
-/

namespace PyLean.CoreLibs.CalStat

open PyLean PyLean.Datetime

/-! ## `datetime.date(y, m, d)`, `weekday`, `timegm` -/

/-- An int that `PyLong_AsInt` accepts. -/
def InCInt (x : Int) : Prop := -(2 ^ 31) ≤ x ∧ x ≤ 2 ^ 31 - 1

def cIntErr : PyExc := .overflowError "Python int too large to convert to C int"

/-- The exception of `datetime.date(y, m, d)` for a year outside 1..9999 (and `m`, `d` in the C int range). -/
def yearErr (y : Int) : PyExc :=
  if -(2 ^ 31) ≤ y ∧ y ≤ 2 ^ 31 - 1 then .valueError ("year must be in 1..9999, not " ++ toString y) else cIntErr

theorem cIntArg_err (x : Int) (h : ¬InCInt x) : cIntArg x = .error cIntErr := by
  unfold InCInt at h; unfold cIntArg; rw [if_pos (by omega)]; rfl

theorem cIntArg_ok' (x : Int) (h : InCInt x) : cIntArg x = .ok x := cIntArg_ok x h.1 h.2

theorem mkDate_c (y m d : Int) (hy : InCInt y) (hm : InCInt m) (hd : InCInt d) : mkDate y m d = checkDate y m d := by
  unfold mkDate; rw [cIntArg_ok' _ hy, cIntArg_ok' _ hm, cIntArg_ok' _ hd]; rfl

theorem mkDate_overflow (y m d : Int) (h : ¬(InCInt y ∧ InCInt m ∧ InCInt d)) : mkDate y m d = .error cIntErr := by
  unfold mkDate
  by_cases hy : InCInt y
  · by_cases hm : InCInt m
    · have hd : ¬InCInt d := fun hd => h ⟨hy, hm, hd⟩
      rw [cIntArg_ok' _ hy, cIntArg_ok' _ hm, cIntArg_err _ hd]; rfl
    · rw [cIntArg_ok' _ hy, cIntArg_err _ hm]; rfl
  · rw [cIntArg_err _ hy]; rfl

theorem mkDate_year (y m d : Int) (hy : ¬(1 ≤ y ∧ y ≤ 9999)) (hm : InCInt m) (hd : InCInt d) :
    mkDate y m d = .error (yearErr y) := by
  unfold yearErr
  by_cases h : InCInt y
  · rw [mkDate_c y m d h hm hd, if_pos (show -(2 ^ 31) ≤ y ∧ y ≤ 2 ^ 31 - 1 from h)]
    unfold checkDate MINYEAR MAXYEAR
    rw [if_pos hy]
    simp [toString]
  · rw [mkDate_overflow y m d (fun x => h x.1), if_neg (show ¬(-(2 ^ 31) ≤ y ∧ y ≤ 2 ^ 31 - 1) from h)]

/-- `weekday(year, month, day)` for all ints. The first failure decides: `OverflowError` for a month or day
outside a C int, then `date`'s `ValueError` for the month, then for the day, where the year is the
substituted one (`2000 + year % 400` outside 1..9999). Otherwise the days since Monday, January 1, 2001, mod 7:
Monday is 0. `ymd2ord` is the proleptic Gregorian day count, for every int year. -/
def WeekdayIs (weekday : Int → Int → Int → Py Int) : Prop :=
  ∀ y m d : Int,
    let Y := if 1 ≤ y ∧ y ≤ 9999 then y else 2000 + y % 400
    (¬(InCInt m ∧ InCInt d) → weekday y m d = .error cIntErr) ∧
    (InCInt m → InCInt d → ¬(1 ≤ m ∧ m ≤ 12) →
      weekday y m d = .error (.valueError ("month must be in 1..12, not " ++ toString m))) ∧
    (InCInt d → 1 ≤ m → m ≤ 12 → ¬(1 ≤ d ∧ d ≤ daysInMonth y m) → weekday y m d = .error (.valueError
      ("day " ++ toString d ++ " must be in range 1.." ++ toString (daysInMonth y m) ++ " for month " ++ toString m ++
        " in year " ++ toString Y))) ∧
    (1 ≤ m → m ≤ 12 → 1 ≤ d → d ≤ daysInMonth y m → weekday y m d = .ok ((ymd2ord y m d - ymd2ord 2001 1 1) % 7))

def WeekdayExact : Prop := WeekdayIs weekday

theorem inC_yearMap (y : Int) : InCInt (yearMap y) := by
  have := yearMap_range y; unfold InCInt; omega

theorem weekdayExact_proven : WeekdayExact := by
  intro y m d
  have hY : yearMap y = if 1 ≤ y ∧ y ≤ 9999 then y else 2000 + y % 400 := rfl
  have hr := yearMap_range y
  refine ⟨fun h => ?_, fun hm hd h => ?_, fun hd h1 h2 h => ?_, fun h1 h2 h3 h4 => ?_⟩
  · unfold weekday
    rw [mkDate_overflow _ _ _ (fun x => h x.2)]; rfl
  · unfold weekday
    rw [mkDate_c _ _ _ (inC_yearMap y) hm hd]
    unfold checkDate MINYEAR MAXYEAR
    rw [if_neg (by omega), if_pos h]
    simp [bind, Except.bind, toString]
  · unfold weekday
    rw [mkDate_c _ _ _ (inC_yearMap y) (by unfold InCInt; omega) hd]
    unfold checkDate MINYEAR MAXYEAR
    rw [if_neg (by omega), if_neg (by omega)]
    simp only [daysInMonth_yearMap]
    rw [if_pos h, ← hY]
    simp [bind, Except.bind, toString, String.append_assoc]
  · rw [weekday_ok y m d ⟨h1, h2⟩ ⟨h3, h4⟩]
    have : ymd2ord 2001 1 1 = 730486 := by decide
    unfold wk
    exact congrArg Except.ok (by omega)

/-- `timegm(t)` for a tuple of ints of any length. Under 6 items the unpacking fails; from the 7th on they are
ignored. The year and month must make a `date` (`OverflowError` outside a C int, then the year's and the
month's `ValueError`); day, hour, minute and second can be any ints: the result counts from the first of the
month. -/
def TimegmIs (timegm : List Int → Py Int) : Prop :=
  (∀ t : List Int, t.length < 6 → timegm t =
    .error (.valueError ("not enough values to unpack (expected 6, got " ++ toString t.length ++ ")"))) ∧
  ∀ (y m d hh mm ss : Int) (rest : List Int),
    let r := timegm (y :: m :: d :: hh :: mm :: ss :: rest)
    (¬(InCInt y ∧ InCInt m) → r = .error cIntErr) ∧
    (InCInt y → InCInt m → ¬(1 ≤ y ∧ y ≤ 9999) → r = .error (.valueError ("year must be in 1..9999, not " ++ toString y))) ∧
    (InCInt m → 1 ≤ y → y ≤ 9999 → ¬(1 ≤ m ∧ m ≤ 12) →
      r = .error (.valueError ("month must be in 1..12, not " ++ toString m))) ∧
    (1 ≤ y → y ≤ 9999 → 1 ≤ m → m ≤ 12 →
      r = .ok ((ymd2ord y m 1 - ymd2ord 1970 1 1 + (d - 1)) * 86400 + hh * 3600 + mm * 60 + ss))

def TimegmExact : Prop := TimegmIs timegmTuple

theorem timegmExact_proven : TimegmExact := by
  constructor
  · intro t ht
    have h6 : t.take 6 = t := List.take_of_length_le (by omega)
    unfold timegmTuple
    rw [h6]
    match t, ht with
    | [], _ => rfl
    | [_], _ => rfl
    | [_, _], _ => rfl
    | [_, _, _], _ => rfl
    | [_, _, _, _], _ => rfl
    | [_, _, _, _, _], _ => rfl
    | _ :: _ :: _ :: _ :: _ :: _ :: _, ht => simp only [List.length_cons] at ht; omega
  · intro y m d hh mm ss rest
    have e : timegmTuple (y :: m :: d :: hh :: mm :: ss :: rest) = timegm y m d hh mm ss := rfl
    have h1c : InCInt 1 := by unfold InCInt; omega
    simp only [e]
    refine ⟨fun h => ?_, fun hy hm h => ?_, fun hm h1 h2 h => ?_, fun h1 h2 h3 h4 => ?_⟩
    · unfold timegm
      rw [mkDate_overflow _ _ _ (fun x => h ⟨x.1, x.2.1⟩)]; rfl
    · unfold timegm
      rw [mkDate_year _ _ _ h hm h1c]
      unfold yearErr
      rw [if_pos (show -(2 ^ 31) ≤ y ∧ y ≤ 2 ^ 31 - 1 from hy)]; rfl
    · unfold timegm
      rw [mkDate_c _ _ _ (by unfold InCInt; omega) hm h1c]
      unfold checkDate MINYEAR MAXYEAR
      rw [if_neg (by omega), if_pos h]
      simp [bind, Except.bind, toString]
    · have hb := daysInMonth_bounds y m ⟨h3, h4⟩
      unfold timegm
      rw [mkDate_ok y m 1 (by unfold ValidDate MINYEAR MAXYEAR; omega)]
      simp only [bind, Except.bind, pure, Except.pure, epochOrd]
      exact congrArg Except.ok (by omega)

/-! ## `Calendar.__init__` and the property -/

/-- `Calendar.__init__` for any object and any instance: the object is stored under `_firstweekday` as it is,
nothing else changes, and the default is 0. `self.firstweekday` is that int mod 7, and an `AttributeError`
before `__init__`. The call binds one parameter: positional or by name, not both; an unknown keyword or a
second positional argument is a `TypeError`, the keyword's coming first (`~`: the message may go on with a
suggestion). -/
def CalendarInitIs (init : CalInst → List CVal → List (String × CVal) → Py CalInst) : Prop :=
  (∀ (self : CalInst) (v : CVal),
    init self [] [] = .ok { self with firstweekday := some (.int 0) } ∧
    init self [v] [] = .ok { self with firstweekday := some v } ∧
    init self [] [("firstweekday", v)] = .ok { self with firstweekday := some v }) ∧
  (∀ (self : CalInst) (v w : CVal) (vs : List CVal) (kw : List (String × CVal)),
    init self (v :: vs) (("firstweekday", w) :: kw) =
      .error (.typeError "Calendar.__init__() got multiple values for argument 'firstweekday'") ∧
    init self (v :: w :: vs) [] = .error (.typeError ("Calendar.__init__() takes from 1 to 2 positional arguments but " ++
      toString (vs.length + 3) ++ " were given"))) ∧
  (∀ (self : CalInst) (vs : List CVal) (k : String) (w : CVal) (kw : List (String × CVal)), k ≠ "firstweekday" →
    init self vs ((k, w) :: kw) =
      .error (.typeError ("~Calendar.__init__() got an unexpected keyword argument '" ++ k ++ "'")))

def CalendarInitExact : Prop :=
  CalendarInitIs CalInst.initCall ∧
  (∀ (self : CalInst) (v : CVal), self.init v = { self with firstweekday := some v } ∧ self.init = self.init (.int 0)) ∧
  (∀ (cls : String) (self : CalInst) (i : Int),
    (self.init (.int i)).getfirstweekday cls = .ok (i % 7) ∧
    ((self.init (.int i)).getfirstweekday cls = .ok (Calendar.mk i).firstweekday) ∧
    CalInst.new.getfirstweekday cls = .error (.named "AttributeError" ("'" ++ cls ++ "' object has no attribute '_firstweekday'")))

theorem calendarInitExact_proven : CalendarInitExact := by
  refine ⟨⟨fun self v => ⟨rfl, rfl, rfl⟩, fun self v w vs kw => ⟨?_, ?_⟩, fun self vs k w kw hk => ?_⟩,
    fun self v => ⟨rfl, rfl⟩, fun cls self i => ⟨rfl, rfl, ?_⟩⟩
  · rfl
  · have h2 : "Calendar.__init__() takes from 1 to 2 positional arguments but " =
        "Calendar.__init__() takes from 1 to " ++ (Nat.repr 2 ++ " positional arguments but ") := by decide
    rw [h2]
    simp [CalInst.initCall, bindArgs, bindKw, bind, Except.bind, toString, String.append_assoc]
  · simp [CalInst.initCall, bindArgs, bindKw, bind, Except.bind, toString, String.append_assoc, hk]
  · simp [CalInst.getfirstweekday, CalInst.new, toString, String.append_assoc]

/-! ## Iterators -/

/-- `iterweekdays()` for any `self.firstweekday`: seven items, the `j`-th `(firstweekday + j) % 7`; an
exception of the property comes out of the first `next()`. -/
def IterweekdaysIs (iterweekdays : CalM → Gen Int) : Prop :=
  ∀ S : CalM,
    (∀ e, S.firstweekday = .error e → iterweekdays S = ⟨[], some e⟩) ∧
    (∀ fw, S.firstweekday = .ok fw → (iterweekdays S).stop = none ∧ (iterweekdays S).items.length = 7 ∧
      ∀ j : Nat, j < 7 → (iterweekdays S).items[j]? = some ((fw + j) % 7))

def IterweekdaysExact : Prop :=
  IterweekdaysIs CB.iterweekdays ∧ ∀ c : Calendar, CB.iterweekdays (baseCal c) = .ofList c.iterweekdays

theorem iterweekdaysExact_proven : IterweekdaysExact := by
  refine ⟨fun S => ⟨fun e h => ?_, fun fw h => ?_⟩, fun c => rfl⟩
  · unfold CB.iterweekdays; rw [h]; rfl
  · have e : CB.iterweekdays S = .ofList ((rangeI fw (fw + 7)).map (· % 7)) := by
      unfold CB.iterweekdays; rw [h]; rfl
    rw [e]
    refine ⟨rfl, ?_, fun j hj => ?_⟩
    · simp only [Gen.ofList, List.length_map, rangeI_length]; omega
    · simp only [Gen.ofList, map_rangeI_getElem?]
      rw [if_pos (by omega)]

/-- `itermonthdays(y, m)` for all ints and any state of `self.firstweekday`: `fw k` is what the property gives in
the `next()` call after `k` items, so the caller may set it, or it may raise, between any two. A month outside
1..12 is an `IllegalMonthError` from the first `next()`, before the property is read. Otherwise, with `w` the
weekday of the first and `n` the length of the month, the first `next()` reads the property once, and
`B = (w - fw 0) % 7` zeros and the days 1..n follow. Then the property is read again: its exception comes out
there, after those `B + n` items; its value `b` gives `(b - w - n) % 7` zeros more, up to the day before weekday
`b`. With `b` the first value again, these are whole weeks. -/
def ItermonthdaysIs (days : FwAt → Int → Int → Gen Int) : Prop :=
  ∀ (fw : FwAt) (y m : Int),
    (¬(1 ≤ m ∧ m ≤ 12) → days fw y m = ⟨[], some (illegalMonth m)⟩) ∧
    (1 ≤ m → m ≤ 12 →
      (∀ e, fw 0 = .error e → days fw y m = ⟨[], some e⟩) ∧
      (∀ a, fw 0 = .ok a → ∃ w, weekday y m 1 = .ok w ∧
        let n := daysInMonth y m
        let B := (w - a) % 7
        (∀ j : Nat, j < B + n → (days fw y m).items[j]? = some (if B ≤ j then j - B + 1 else 0)) ∧
        (∀ e, fw (B + n).toNat = .error e →
          ((days fw y m).items.length : Int) = B + n ∧ (days fw y m).stop = some e) ∧
        (∀ b, fw (B + n).toNat = .ok b →
          let len := B + n + (b - w - n) % 7
          ((days fw y m).items.length : Int) = len ∧ (days fw y m).stop = none ∧
          (∀ j : Nat, B + n ≤ j → j < len → (days fw y m).items[j]? = some 0) ∧
          (b = a → len % 7 = 0))))

/-- `itermonthdays3(y, m)` for all ints and any `self.firstweekday`, whose two reads (:274-275) are both in the
first `next()` and give the same. A month outside 1..12 is an `IllegalMonthError` from the first `next()`, before
the property is read. Otherwise, with `w` the weekday of the first and `n` the length of the month: whole weeks,
`B = (w - firstweekday) % 7` days before the month. With a first weekday in 0..6 (what the property of `Calendar`
gives) its `j`-th item is the date `j - B` days after the first of the month (its month and day are valid,
whatever the year). -/
def Itermonthdays3Is (days3 : CalM → Int → Int → Gen Date) : Prop :=
  ∀ (S : CalM) (y m : Int),
    (¬(1 ≤ m ∧ m ≤ 12) → days3 S y m = ⟨[], some (illegalMonth m)⟩) ∧
    (1 ≤ m → m ≤ 12 →
      (∀ e, S.firstweekday = .error e → days3 S y m = ⟨[], some e⟩) ∧
      (∀ fw, S.firstweekday = .ok fw → ∃ w, weekday y m 1 = .ok w ∧
        let n := daysInMonth y m
        let B := (w - fw) % 7
        let len := B + n + (-(B + n)) % 7
        (days3 S y m).stop = none ∧ ((days3 S y m).items.length : Int) = len ∧
        (0 ≤ fw → fw ≤ 6 → ∀ j : Nat, j < len → ∃ t : Date, (days3 S y m).items[j]? = some t ∧
          1 ≤ t.2.1 ∧ t.2.1 ≤ 12 ∧ 1 ≤ t.2.2 ∧ t.2.2 ≤ daysInMonth t.1 t.2.1 ∧
          ymd2ord t.1 t.2.1 t.2.2 = ymd2ord y m 1 + (j - B))))

def ItermonthdaysExact : Prop :=
  ItermonthdaysIs CB.itermonthdays ∧ Itermonthdays3Is CB.itermonthdays3 ∧
  ∀ (c : Calendar) (y m : Int),
    (CB.itermonthdays (fun _ => (baseCal c).firstweekday) y m).toList = c.itermonthdays y m ∧
    (CB.itermonthdays3 (baseCal c) y m).toList = c.itermonthdays3 y m

/-- The items before the second read. -/
def headDays (y m a : Int) : List Int :=
  List.replicate ((wk y m 1 - a) % 7).toNat 0 ++ rangeI 1 (daysInMonth y m + 1)

theorem headDays_length (y m a : Int) (hm : 1 ≤ m ∧ m ≤ 12) :
    (headDays y m a).length = ((wk y m 1 - a) % 7 + daysInMonth y m).toNat := by
  have hb := daysInMonth_bounds y m hm
  simp only [headDays, List.length_append, List.length_replicate, rangeI_length]; omega

theorem days_form (fw : FwAt) (y m a : Int) (hm : 1 ≤ m ∧ m ≤ 12) (h : fw 0 = .ok a) :
    CB.itermonthdays fw y m = match fw ((wk y m 1 - a) % 7 + daysInMonth y m).toNat with
      | .error e => ⟨headDays y m a, some e⟩
      | .ok b => .ofList (headDays y m a ++ List.replicate ((b - wk y m 1 - daysInMonth y m) % 7).toNat 0) := by
  have hl := headDays_length y m a hm
  simp only [headDays, List.length_append] at hl
  unfold CB.itermonthdays
  rw [monthrange_ok y m hm]
  simp only [bind, Except.bind, h, pure, Except.pure, genBody, Gen.andThen, Gen.ofList, hl]
  cases fw ((wk y m 1 - a) % 7 + daysInMonth y m).toNat <;>
    simp [headDays, Gen.raise, List.append_assoc]

theorem days_form_c (fw : Int) (y m : Int) (hm : 1 ≤ m ∧ m ≤ 12) :
    CB.itermonthdays (fun _ => .ok fw) y m = .ofList (List.replicate ((wk y m 1 - fw) % 7).toNat 0 ++
      rangeI 1 (daysInMonth y m + 1) ++ List.replicate ((fw - wk y m 1 - daysInMonth y m) % 7).toNat 0) :=
  days_form _ y m fw hm rfl

theorem days3_form (S : CalM) (y m fw : Int) (hm : 1 ≤ m ∧ m ≤ 12) (h : S.firstweekday = .ok fw) :
    CB.itermonthdays3 S y m = .ofList (
      (rangeI (daysInMonth (prevmonth y m).1 (prevmonth y m).2 + 1 - (wk y m 1 - fw) % 7)
        (daysInMonth (prevmonth y m).1 (prevmonth y m).2 + 1)).map
          (fun d => (((prevmonth y m).1, (prevmonth y m).2, d) : Date)) ++
      (rangeI 1 (daysInMonth y m + 1)).map (fun d => ((y, m, d) : Date)) ++
      (rangeI 1 ((fw - wk y m 1 - daysInMonth y m) % 7 + 1)).map
        (fun d => (((nextmonth y m).1, (nextmonth y m).2, d) : Date))) := by
  unfold CB.itermonthdays3
  rw [monthrange_ok y m hm, h]
  have h' : monthlen (prevmonth y m).1 (prevmonth y m).2 =
      .ok (daysInMonth (prevmonth y m).1 (prevmonth y m).2) :=
    monthlen_ok _ _ (prevmonth_range y m hm)
  show genBody (do
    let endd := (← monthlen (prevmonth y m).1 (prevmonth y m).2) + 1
    pure _ : Py _) = _
  rw [h']
  rfl

theorem days3_form_c (S : CalM) (c : Calendar) (y m : Int) (hm : 1 ≤ m ∧ m ≤ 12)
    (h : S.firstweekday = .ok c.firstweekday) : CB.itermonthdays3 S y m = .ofList (days3 c y m) :=
  days3_form S y m _ hm h

theorem days_err (fw : FwAt) (y m : Int) (hm : ¬(1 ≤ m ∧ m ≤ 12)) :
    CB.itermonthdays fw y m = ⟨[], some (illegalMonth m)⟩ := by
  unfold CB.itermonthdays; rw [monthrange_err y m hm]; rfl

theorem days3_err (S : CalM) (y m : Int) (hm : ¬(1 ≤ m ∧ m ≤ 12)) :
    CB.itermonthdays3 S y m = ⟨[], some (illegalMonth m)⟩ := by
  unfold CB.itermonthdays3; rw [monthrange_err y m hm]; rfl

theorem c_itermonthdays3_err (c : Calendar) (y m : Int) (hm : ¬(1 ≤ m ∧ m ≤ 12)) :
    c.itermonthdays3 y m = .error (illegalMonth m) := by
  unfold Calendar.itermonthdays3; rw [monthrange_err y m hm]; rfl

theorem base_days (c : Calendar) (y m : Int) :
    (CB.itermonthdays (fun _ => (baseCal c).firstweekday) y m).toList = c.itermonthdays y m := by
  by_cases hm : 1 ≤ m ∧ m ≤ 12
  · rw [show (baseCal c).firstweekday = .ok c.firstweekday from rfl, days_form_c c.firstweekday y m hm,
      itermonthdays_ok c y m hm]; rfl
  · rw [days_err _ y m hm, itermonthdays_err c y m hm]; rfl

theorem base_days3 (c : Calendar) (y m : Int) : (CB.itermonthdays3 (baseCal c) y m).toList = c.itermonthdays3 y m := by
  by_cases hm : 1 ≤ m ∧ m ≤ 12
  · rw [days3_form_c _ c y m hm rfl, itermonthdays3_ok c y m hm]; rfl
  · rw [days3_err _ y m hm, c_itermonthdays3_err c y m hm]; rfl

theorem itermonthdaysExact_proven : ItermonthdaysExact := by
  refine ⟨fun fw y m => ⟨days_err fw y m, fun h1 h2 => ⟨fun e he => ?_, fun a ha => ?_⟩⟩,
    fun S y m => ⟨days3_err S y m, fun h1 h2 => ⟨fun e he => ?_, fun fw hf => ?_⟩⟩,
    fun c y m => ⟨base_days c y m, base_days3 c y m⟩⟩
  · unfold CB.itermonthdays; rw [monthrange_ok y m ⟨h1, h2⟩]
    simp only [bind, Except.bind, he, genBody, Gen.raise]
  · have hb := daysInMonth_bounds y m ⟨h1, h2⟩
    have hl := headDays_length y m a ⟨h1, h2⟩
    have hh : ∀ j : Nat, (j : Int) < (wk y m 1 - a) % 7 + daysInMonth y m → (headDays y m a)[j]? =
        some (if (wk y m 1 - a) % 7 ≤ j then j - (wk y m 1 - a) % 7 + 1 else 0) := by
      intro j hj
      unfold headDays
      rw [List.getElem?_append]
      simp only [List.length_replicate]
      split
      · rw [List.getElem?_replicate, if_pos (by assumption), if_neg (by omega)]
      · rw [rangeI_getElem?, if_pos (by omega), if_pos (by omega)]
        exact congrArg some (by omega)
    refine ⟨wk y m 1, weekday_ok y m 1 ⟨h1, h2⟩ (by omega), ?_⟩
    rw [days_form fw y m a ⟨h1, h2⟩ ha]
    refine ⟨fun j hj => ?_, fun e he => ?_, fun b hb' => ?_⟩
    · cases fw ((wk y m 1 - a) % 7 + daysInMonth y m).toNat with
      | error e => exact hh j hj
      | ok b =>
        simp only [Gen.ofList]
        rw [List.getElem?_append_left (by omega)]
        exact hh j hj
    · rw [he]; exact ⟨by show ((headDays y m a).length : Int) = _; omega, rfl⟩
    · rw [hb']
      simp only [Gen.ofList, List.length_append, List.length_replicate]
      refine ⟨by omega, trivial, fun j hj hj' => ?_, fun h => by omega⟩
      rw [List.getElem?_append_right (by omega), List.getElem?_replicate, if_pos (by omega)]
  · unfold CB.itermonthdays3; rw [monthrange_ok y m ⟨h1, h2⟩, he]; rfl
  · have hb := daysInMonth_bounds y m ⟨h1, h2⟩
    refine ⟨wk y m 1, weekday_ok y m 1 ⟨h1, h2⟩ (by omega), ?_⟩
    have hl3 : ((CB.itermonthdays3 S y m).items.length : Int) =
        (wk y m 1 - fw) % 7 + daysInMonth y m + (-((wk y m 1 - fw) % 7 + daysInMonth y m)) % 7 := by
      rw [days3_form S y m fw ⟨h1, h2⟩ hf]
      simp only [Gen.ofList, List.length_append, List.length_map, rangeI_length]
      omega
    refine ⟨by rw [days3_form S y m fw ⟨h1, h2⟩ hf]; rfl, hl3, ?_⟩
    intro h0 h6 j hj
    have hc : (Calendar.mk fw).firstweekday = fw := by show fw % 7 = fw; omega
    have hS : S.firstweekday = .ok (Calendar.mk fw).firstweekday := by rw [hc]; exact hf
    rw [days3_form_c S ⟨fw⟩ y m ⟨h1, h2⟩ hS] at hl3 ⊢
    have hlt : j < (days3 ⟨fw⟩ y m).length := by
      have : ((days3 ⟨fw⟩ y m).length : Int) = _ := hl3
      omega
    refine ⟨(days3 ⟨fw⟩ y m)[j], by simp [Gen.ofList], ?_⟩
    obtain ⟨a, b, c, d, _, f⟩ := days3_entry ⟨fw⟩ y m ⟨h1, h2⟩ j _ (List.getElem?_eq_getElem hlt)
    refine ⟨a, b, c, d, ?_⟩
    rw [f]
    unfold daysB
    rw [hc]
    omega

/-- `itermonthdays2(y, m)` for any `self`: the items of `self.itermonthdays(y, m)`, the `j`-th paired with
`(self.firstweekday + j) % 7`, then what that iterator ends with; an exception of the call, then of the
property, comes out of the first `next()`. For a `Calendar`: that of its own `itermonthdays`, so
`IllegalMonthError` for a month outside 1..12. -/
def Itermonthdays2Is (days2 : CalM → Int → Int → Gen (Int × Int)) : Prop :=
  ∀ (S : CalM) (y m : Int),
    (∀ e, S.itermonthdays y m = .error e → days2 S y m = ⟨[], some e⟩) ∧
    (∀ g e, S.itermonthdays y m = .ok g → S.firstweekday = .error e → days2 S y m = ⟨[], some e⟩) ∧
    (∀ g fw, S.itermonthdays y m = .ok g → S.firstweekday = .ok fw →
      (days2 S y m).stop = g.stop ∧
      ∀ j : Nat, (days2 S y m).items[j]? = (g.items[j]?).map (fun d => (d, (fw + j) % 7)))

def Itermonthdays2Exact : Prop :=
  Itermonthdays2Is CB.itermonthdays2 ∧
  ∀ (c : Calendar) (y m : Int), (CB.itermonthdays2 (baseCal c) y m).toList = c.itermonthdays2 y m ∧
    (¬(1 ≤ m ∧ m ≤ 12) → CB.itermonthdays2 (baseCal c) y m = ⟨[], some (illegalMonth m)⟩)

theorem enumFrom_get {α : Type} (s : Int) (l : List α) (j : Nat) :
    (enumFrom s l)[j]? = (l[j]?).map (fun x => (s + (j : Int), x)) := by
  unfold enumFrom
  rw [List.getElem?_map, List.getElem?_zipIdx]
  cases l[j]? <;> simp

theorem days2_form (S : CalM) (y m : Int) (g : Gen Int) (fw : Int) (h : S.itermonthdays y m = .ok g)
    (hf : S.firstweekday = .ok fw) :
    CB.itermonthdays2 S y m = ⟨(enumFrom fw g.items).map (fun p => (p.2, p.1 % 7)), g.stop⟩ := by
  unfold CB.itermonthdays2; rw [h, hf]; rfl

theorem base_days2_err (c : Calendar) (y m : Int) (hm : ¬(1 ≤ m ∧ m ≤ 12)) :
    CB.itermonthdays2 (baseCal c) y m = ⟨[], some (illegalMonth m)⟩ := by
  have := days2_form (baseCal c) y m _ c.firstweekday rfl rfl
  rw [this]
  rw [days_err _ y m hm]; rfl

theorem base_days2 (c : Calendar) (y m : Int) : (CB.itermonthdays2 (baseCal c) y m).toList = c.itermonthdays2 y m := by
  by_cases hm : 1 ≤ m ∧ m ≤ 12
  · rw [days2_form (baseCal c) y m _ c.firstweekday rfl rfl, itermonthdays2_ok c y m hm]
    rw [days_form_c c.firstweekday y m hm]; rfl
  · rw [base_days2_err c y m hm]
    unfold Calendar.itermonthdays2
    rw [itermonthdays_err c y m hm]; rfl

theorem itermonthdays2Exact_proven : Itermonthdays2Exact := by
  refine ⟨fun S y m => ⟨fun e h => ?_, fun g e h he => ?_, fun g fw h hf => ?_⟩,
    fun c y m => ⟨base_days2 c y m, base_days2_err c y m⟩⟩
  · unfold CB.itermonthdays2; rw [h]; rfl
  · unfold CB.itermonthdays2; rw [h, he]; rfl
  · rw [days2_form S y m g fw h hf]
    refine ⟨rfl, fun j => ?_⟩
    rw [List.getElem?_map, enumFrom_get]
    cases g.items[j]? <;> rfl

/-- `itermonthdays4(y, m)` for any `self` and any state of `self.firstweekday`: `fw k` is what the property gives
in the `next()` call after `k` items, so the caller may set it, or it may raise, between any two. The items are
the triples of `self.itermonthdays3(y, m)`, the `j`-th with `(fw j + j) % 7` after it, read for that item; when a
read raises, at the item `k`, the iteration ends there with that exception, after `k` items; else it ends as that
iterator ends. An exception of the call comes out of the first `next()`. -/
def Itermonthdays4Is (days4 : CalM → FwAt → Int → Int → Gen (Int × Int × Int × Int)) : Prop :=
  ∀ (S : CalM) (fw : FwAt) (y m : Int),
    (∀ e, S.itermonthdays3 y m = .error e → days4 S fw y m = ⟨[], some e⟩) ∧
    (∀ g, S.itermonthdays3 y m = .ok g →
      (∀ v : Nat → Int, (∀ j < g.items.length, fw j = .ok (v j)) →
        (days4 S fw y m).stop = g.stop ∧
        ∀ j : Nat, (days4 S fw y m).items[j]? = (g.items[j]?).map (fun t => (t.1, t.2.1, t.2.2, (v j + j) % 7))) ∧
      (∀ (v : Nat → Int) (k : Nat) (e : PyExc), k < g.items.length → (∀ j < k, fw j = .ok (v j)) → fw k = .error e →
        (days4 S fw y m).stop = some e ∧ (days4 S fw y m).items.length = k ∧
        ∀ j < k, (days4 S fw y m).items[j]? = (g.items[j]?).map (fun t => (t.1, t.2.1, t.2.2, (v j + j) % 7))))

/-- `Itermonthdays4Is`; and for a `Calendar`, whatever the caller sets, `IllegalMonthError` for a month outside
1..12, and the list when nothing is set in between. -/
def Itermonthdays4Exact : Prop :=
  Itermonthdays4Is CB.itermonthdays4 ∧
  ∀ (c : Calendar) (y m : Int),
    (CB.itermonthdays4 (baseCal c) (fun _ => (baseCal c).firstweekday) y m).toList = c.itermonthdays4 y m ∧
    (¬(1 ≤ m ∧ m ≤ 12) → ∀ fw, CB.itermonthdays4 (baseCal c) fw y m = ⟨[], some (illegalMonth m)⟩)

theorem yieldEach_ok {α β : Type} (f : α → Py β) (g : α → β) (stop : Option PyExc) (l : List α)
    (h : ∀ x ∈ l, f x = .ok (g x)) : yieldEach f stop l = ⟨l.map g, stop⟩ := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [yieldEach, h a (by simp), ih (fun x hx => h x (List.mem_cons_of_mem _ hx)), List.map_cons]

theorem yieldEach_err {α β : Type} (f : α → Py β) (g : α → β) (stop : Option PyExc) (e : PyExc) (pre : List α) (t : α)
    (post : List α) (h : ∀ x ∈ pre, f x = .ok (g x)) (ht : f t = .error e) :
    yieldEach f stop (pre ++ t :: post) = ⟨pre.map g, some e⟩ := by
  induction pre with
  | nil => simp only [List.nil_append, yieldEach, ht, List.map_nil]
  | cons a as ih =>
    simp only [List.cons_append, yieldEach, h a (by simp), ih (fun x hx => h x (List.mem_cons_of_mem _ hx)), List.map_cons]

theorem days4_form (S : CalM) (fw : FwAt) (y m : Int) (g : Gen Date) (h : S.itermonthdays3 y m = .ok g) :
    CB.itermonthdays4 S fw y m = yieldEach (fun p : Int × Date => do
      let w ← fw p.1.toNat
      return (p.2.1, p.2.2.1, p.2.2.2, (w + p.1) % 7)) g.stop (enumFrom 0 g.items) := by
  unfold CB.itermonthdays4; rw [h]; rfl

theorem enumFrom_mem {α : Type} (l : List α) (p : Int × α) (h : p ∈ enumFrom 0 l) :
    ∃ j : Nat, j < l.length ∧ p.1 = j := by
  obtain ⟨j, hj⟩ := List.getElem?_of_mem h
  rw [enumFrom_get] at hj
  rcases hx : l[j]? with _ | x
  · rw [hx] at hj; cases hj
  · rw [hx] at hj
    refine ⟨j, (List.getElem?_eq_some_iff.1 hx).1, ?_⟩
    injection hj with hj
    rw [← hj]; simp

theorem enumFrom_length {α : Type} (s : Int) (l : List α) : (enumFrom s l).length = l.length := by
  unfold enumFrom; simp

theorem base_days4_err (c : Calendar) (fw : FwAt) (y m : Int) (hm : ¬(1 ≤ m ∧ m ≤ 12)) :
    CB.itermonthdays4 (baseCal c) fw y m = ⟨[], some (illegalMonth m)⟩ := by
  rw [days4_form (baseCal c) fw y m _ rfl]
  have h : ∀ S, CB.itermonthdays3 S y m = ⟨[], some (illegalMonth m)⟩ := fun S => days3_err S y m hm
  rw [h]; rfl

theorem itermonthdays4Exact_proven : Itermonthdays4Exact := by
  refine ⟨fun S fw y m => ⟨fun e h => ?_, fun g h => ⟨fun v hv => ?_, fun v k e hk hv he => ?_⟩⟩,
    fun c y m => ⟨?_, fun hm fw => base_days4_err c fw y m hm⟩⟩
  · unfold CB.itermonthdays4; rw [h]; rfl
  · rw [days4_form S fw y m g h, yieldEach_ok _ (fun p : Int × Date => (p.2.1, p.2.2.1, p.2.2.2, (v p.1.toNat + p.1) % 7))]
    · refine ⟨rfl, fun j => ?_⟩
      rw [List.getElem?_map, enumFrom_get]
      cases g.items[j]? <;> simp
    · intro p hp
      obtain ⟨j, hj, hpj⟩ := enumFrom_mem _ p hp
      rw [hpj, Int.toNat_natCast, hv j hj]; rfl
  · have hk' : k < (enumFrom 0 g.items).length := by rw [enumFrom_length]; exact hk
    have hs : enumFrom 0 g.items =
        (enumFrom 0 g.items).take k ++ (enumFrom 0 g.items)[k] :: (enumFrom 0 g.items).drop (k + 1) := by simp
    have h1 : ∀ (j : Nat) (p : Int × Date), (enumFrom 0 g.items)[j]? = some p → p.1 = j := by
      intro j p hp
      rw [enumFrom_get] at hp
      cases hx : g.items[j]? with
      | none => rw [hx] at hp; cases hp
      | some x => rw [hx] at hp; injection hp with hp; rw [← hp]; simp
    have hf := yieldEach_err (fun p : Int × Date => do
      let w ← fw p.1.toNat
      return (p.2.1, p.2.2.1, p.2.2.2, (w + p.1) % 7)) (fun p : Int × Date => (p.2.1, p.2.2.1, p.2.2.2, (v p.1.toNat + p.1) % 7))
      g.stop e ((enumFrom 0 g.items).take k) (enumFrom 0 g.items)[k] ((enumFrom 0 g.items).drop (k + 1))
      (fun p hp => by
        obtain ⟨j, hj⟩ := List.getElem?_of_mem hp
        have hjk : j < k := by
          have := (List.getElem?_eq_some_iff.1 hj).1
          rw [List.length_take] at this; omega
        rw [List.getElem?_take, if_pos hjk] at hj
        rw [h1 j p hj, Int.toNat_natCast, hv j hjk]; rfl)
      (by rw [h1 k _ (List.getElem?_eq_getElem hk'), Int.toNat_natCast, he]; rfl)
    rw [← hs] at hf
    rw [days4_form S fw y m g h, hf]
    refine ⟨rfl, ?_, fun j hj => ?_⟩
    · rw [List.length_map, List.length_take]; omega
    · rw [List.getElem?_map, List.getElem?_take, if_pos hj, enumFrom_get]
      cases g.items[j]? <;> simp
  · by_cases hm : 1 ≤ m ∧ m ≤ 12
    · rw [days4_form (baseCal c) _ y m _ rfl, itermonthdays4_ok c y m hm]
      have h : ∀ S : CalM, S.firstweekday = .ok c.firstweekday → CB.itermonthdays3 S y m = .ofList (days3 c y m) :=
        fun S hS => days3_form_c S c y m hm hS
      rw [h _ rfl]
      exact congrArg Gen.toList (yieldEach_ok _ (fun p : Int × Date =>
        (p.2.1, p.2.2.1, p.2.2.2, (c.firstweekday + p.1) % 7)) _ _ (fun _ _ => rfl))
    · rw [base_days4_err c _ y m hm]
      unfold Calendar.itermonthdays4
      rw [c_itermonthdays3_err c y m hm]; rfl

/-- `itermonthdates(y, m)` for any `self`: the triples of `self.itermonthdays3(y, m)` as dates, up to the
first that is no date, whose exception from `datetime.date` ends the iteration; without one, what that iterator
ends with. For a `Calendar` and a month in 1..12: the dates of `itermonthdays3` before the first year outside
1..9999, then `date`'s `ValueError` for that year (`OverflowError` outside a C int); no exception when
there is no such year. A month outside 1..12 is an `IllegalMonthError`. -/
def ItermonthdatesIs (dates : CalM → Int → Int → Gen Date) : Prop :=
  (∀ (S : CalM) (y m : Int),
    (∀ e, S.itermonthdays3 y m = .error e → dates S y m = ⟨[], some e⟩) ∧
    (∀ g, S.itermonthdays3 y m = .ok g →
      ((∀ t ∈ g.items, ValidDate t.1 t.2.1 t.2.2) → dates S y m = g) ∧
      (∀ pre t post e, g.items = pre ++ t :: post → (∀ u ∈ pre, ValidDate u.1 u.2.1 u.2.2) →
        mkDate t.1 t.2.1 t.2.2 = .error e → dates S y m = ⟨pre, some e⟩))) ∧
  ∀ (c : Calendar) (y m : Int),
    (¬(1 ≤ m ∧ m ≤ 12) → dates (baseCal c) y m = ⟨[], some (illegalMonth m)⟩) ∧
    (1 ≤ m → m ≤ 12 → ∃ l, c.itermonthdays3 y m = .ok l ∧
      (dates (baseCal c) y m).items = l.takeWhile (fun t => 1 ≤ t.1 ∧ t.1 ≤ 9999) ∧
      (dates (baseCal c) y m).stop = (l.find? (fun t => ¬(1 ≤ t.1 ∧ t.1 ≤ 9999))).map (fun t => yearErr t.1))

def ItermonthdatesExact : Prop :=
  ItermonthdatesIs CB.itermonthdates ∧
  ∀ (c : Calendar) (y m : Int), (CB.itermonthdates (baseCal c) y m).toList = c.itermonthdates y m

theorem dates_form (S : CalM) (y m : Int) (g : Gen Date) (h : S.itermonthdays3 y m = .ok g) :
    CB.itermonthdates S y m = yieldEach (fun t => mkDate t.1 t.2.1 t.2.2) g.stop g.items := by
  unfold CB.itermonthdates; rw [h]; rfl

theorem yieldDates (l : List Date) (h : ∀ t ∈ l, 1 ≤ t.2.1 ∧ t.2.1 ≤ 12 ∧ 1 ≤ t.2.2 ∧ t.2.2 ≤ daysInMonth t.1 t.2.1) :
    yieldEach (fun t : Date => mkDate t.1 t.2.1 t.2.2) none l =
      ⟨l.takeWhile (fun t => 1 ≤ t.1 ∧ t.1 ≤ 9999), (l.find? (fun t => ¬(1 ≤ t.1 ∧ t.1 ≤ 9999))).map (fun t => yearErr t.1)⟩ := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    obtain ⟨h1, h2, h3, h4⟩ := h a (by simp)
    have hb := daysInMonth_bounds a.1 a.2.1 ⟨h1, h2⟩
    by_cases hy : 1 ≤ a.1 ∧ a.1 ≤ 9999
    · simp only [yieldEach, mkDate_ok a.1 a.2.1 a.2.2 (by unfold ValidDate MINYEAR MAXYEAR; omega),
        ih (fun t ht => h t (List.mem_cons_of_mem _ ht)), List.takeWhile_cons, List.find?_cons, hy, and_self, decide_true,
        not_true_eq_false, decide_false, if_true]
    · simp only [yieldEach, mkDate_year a.1 a.2.1 a.2.2 hy (by unfold InCInt; omega) (by unfold InCInt; omega),
        List.takeWhile_cons, List.find?_cons, hy, decide_false, not_false_eq_true, decide_true, Option.map_some]
      rfl

theorem mapM_yieldEach {α β : Type} (f : α → Py β) (l : List α) : (yieldEach f none l).toList = l.mapM f := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [yieldEach, List.mapM_cons, ← ih]
    cases f a with
    | error e => rfl
    | ok b =>
      simp only [Gen.toList]
      cases (yieldEach f none as).stop <;> rfl

theorem base_dates_form (c : Calendar) (y m : Int) (hm : 1 ≤ m ∧ m ≤ 12) :
    CB.itermonthdates (baseCal c) y m = yieldEach (fun t => mkDate t.1 t.2.1 t.2.2) none (days3 c y m) := by
  rw [dates_form (baseCal c) y m _ rfl]
  have h : ∀ S : CalM, S.firstweekday = .ok c.firstweekday → CB.itermonthdays3 S y m = .ofList (days3 c y m) :=
    fun S hS => days3_form_c S c y m hm hS
  rw [h _ rfl]; rfl

theorem base_dates_err (c : Calendar) (y m : Int) (hm : ¬(1 ≤ m ∧ m ≤ 12)) :
    CB.itermonthdates (baseCal c) y m = ⟨[], some (illegalMonth m)⟩ := by
  rw [dates_form (baseCal c) y m _ rfl]
  have h : ∀ S, CB.itermonthdays3 S y m = ⟨[], some (illegalMonth m)⟩ := fun S => days3_err S y m hm
  rw [h]; rfl

theorem base_dates (c : Calendar) (y m : Int) : (CB.itermonthdates (baseCal c) y m).toList = c.itermonthdates y m := by
  by_cases hm : 1 ≤ m ∧ m ≤ 12
  · rw [base_dates_form c y m hm, mapM_yieldEach]
    unfold Calendar.itermonthdates mkDates
    rw [itermonthdays3_ok c y m hm]; rfl
  · rw [base_dates_err c y m hm]
    unfold Calendar.itermonthdates
    rw [c_itermonthdays3_err c y m hm]; rfl

theorem itermonthdatesExact_proven : ItermonthdatesExact := by
  refine ⟨⟨fun S y m => ⟨fun e h => ?_, fun g h => ⟨fun hv => ?_, fun pre t post e hl hv ht => ?_⟩⟩,
    fun c y m => ⟨base_dates_err c y m, fun h1 h2 => ⟨days3 c y m, itermonthdays3_ok c y m ⟨h1, h2⟩, ?_⟩⟩⟩, base_dates⟩
  · unfold CB.itermonthdates; rw [h]; rfl
  · rw [dates_form S y m g h, yieldEach_ok _ id _ _ (fun t ht => mkDate_ok _ _ _ (hv t ht)), List.map_id]
  · rw [dates_form S y m g h, hl, yieldEach_err _ id _ e pre t post (fun t ht => mkDate_ok _ _ _ (hv t ht)) ht, List.map_id]
  · rw [base_dates_form c y m ⟨h1, h2⟩, yieldDates]
    · exact ⟨rfl, rfl⟩
    · intro t ht
      obtain ⟨j, hj⟩ := List.getElem?_of_mem ht
      obtain ⟨a, b, c, d, _⟩ := days3_entry c y m ⟨h1, h2⟩ j t hj
      exact ⟨a, b, c, d⟩

/-! ## Month matrices -/

/-- `rows` is `xs` cut into pieces of `k`, the last one shorter when `k` does not divide the length: row `i`
holds the items `k*i .. k*i + k - 1`. -/
def IsRows {α : Type} (k : Nat) (xs : List α) (rows : List (List α)) : Prop :=
  ∀ i : Nat, rows[i]? = if k * i < xs.length then some ((xs.drop (k * i)).take k) else none

theorem rowsOf_isRows {α : Type} (k : Nat) (hk : 0 < k) (xs : List α) : IsRows k xs (rowsOf k xs) := by
  intro i
  unfold rowsOf rangeStep
  rw [List.map_map, List.getElem?_map]
  have hc : (i < if (0 : Int) < xs.length then (((xs.length : Int) - 0 - 1) / k + 1).toNat else 0) ↔ k * i < xs.length := by
    split
    · have h1 : (i : Int) ≤ ((xs.length : Int) - 0 - 1) / k ↔ (i : Int) * k ≤ (xs.length : Int) - 0 - 1 :=
        Int.le_ediv_iff_mul_le (by omega)
      have h2 : ((k * i : Nat) : Int) = (i : Int) * k := by rw [Nat.mul_comm]; simp
      have h3 : 0 ≤ ((xs.length : Int) - 0 - 1) / k := Int.ediv_nonneg (by omega) (by omega)
      omega
    · omega
  by_cases h : k * i < xs.length
  · rw [if_pos h, List.getElem?_range (hc.2 h)]
    simp only [Option.map_some, Function.comp]
    rw [show ((0 : Int) + (i : Int) * (k : Int)).toNat = k * i by
      rw [Int.zero_add, ← Int.natCast_mul, Int.toNat_natCast, Nat.mul_comm]]
  · rw [if_neg h, List.getElem?_eq_none (by rw [List.length_range]; have := mt hc.1 h; omega)]
    rfl

/-- `rows` determined by `IsRows`. -/
theorem isRows_unique {α : Type} {k : Nat} {xs : List α} {a b : List (List α)} (h1 : IsRows k xs a) (h2 : IsRows k xs b) :
    a = b := List.ext_getElem? (fun i => (h1 i).trans (h2 i).symm)

theorem chunksGo_isRows {α : Type} (k : Nat) (hk : 0 < k) :
    ∀ (f : Nat) (l : List α), l.length ≤ f → IsRows k l (chunksGo k f l) := by
  intro f
  induction f with
  | zero =>
    intro l hl i
    cases l with
    | nil => simp [chunksGo]
    | cons _ _ => simp at hl
  | succ f ih =>
    intro l hl i
    cases l with
    | nil => simp [chunksGo]
    | cons x xs =>
      cases i with
      | zero => simp [chunksGo]
      | succ i =>
        have := ih ((x :: xs).drop k) (by simp only [List.length_drop, List.length_cons] at hl ⊢; omega) i
        simp only [chunksGo, List.getElem?_cons_succ]
        rw [this, List.length_drop, List.drop_drop, Nat.mul_succ]
        by_cases h : k * i + k < (x :: xs).length
        · rw [if_pos h, if_pos (by omega), Nat.add_comm]
        · rw [if_neg h, if_neg (by omega)]

theorem rowsOf_chunks {α : Type} (k : Nat) (hk : 0 < k) (xs : List α) : rowsOf k xs = chunks k xs :=
  isRows_unique (rowsOf_isRows k hk xs) (chunksGo_isRows k hk _ _ (Nat.le_refl _))

/-- A month matrix for any iterator `src` that the method gets from `self`: an exception of the call or of the
iteration is the outcome, else the rows of seven. -/
def MatrixIs {α : Type} (src : CalM → Int → Int → Py (Gen α)) (mat : CalM → Int → Int → Py (List (List α))) : Prop :=
  ∀ (S : CalM) (y m : Int),
    (∀ e, src S y m = .error e → mat S y m = .error e) ∧
    (∀ g e, src S y m = .ok g → g.stop = some e → mat S y m = .error e) ∧
    (∀ g, src S y m = .ok g → g.stop = none → ∃ rows, mat S y m = .ok rows ∧ IsRows 7 g.items rows)

/-- `monthdatescalendar`, `monthdays2calendar` and `monthdayscalendar` are the weeks of
`self.itermonthdates`, `self.itermonthdays2` and `self.itermonthdays` for any `self`, exceptions included. For
a `Calendar` a month outside 1..12 is an `IllegalMonthError` in each, and `monthdatescalendar` raises what
`itermonthdates` ends with. -/
def MonthMatricesExact : Prop :=
  MatrixIs CalM.itermonthdates CB.monthdatescalendar ∧ MatrixIs CalM.itermonthdays2 CB.monthdays2calendar ∧
  MatrixIs CalM.itermonthdays CB.monthdayscalendar ∧
  ∀ (c : Calendar) (y m : Int),
    (¬(1 ≤ m ∧ m ≤ 12) → CB.monthdatescalendar (baseCal c) y m = .error (illegalMonth m) ∧
      CB.monthdays2calendar (baseCal c) y m = .error (illegalMonth m) ∧
      CB.monthdayscalendar (baseCal c) y m = .error (illegalMonth m)) ∧
    (∀ e, (CB.itermonthdates (baseCal c) y m).stop = some e → CB.monthdatescalendar (baseCal c) y m = .error e) ∧
    CB.monthdatescalendar (baseCal c) y m = c.monthdatescalendar y m ∧
    CB.monthdays2calendar (baseCal c) y m = c.monthdays2calendar y m ∧
    CB.monthdayscalendar (baseCal c) y m = c.monthdayscalendar y m

theorem matrix_is {α : Type} (src : CalM → Int → Int → Py (Gen α)) : MatrixIs src (fun S y m => do
    let it ← src S y m
    let l ← it.toList
    return rowsOf 7 l) := by
  intro S y m
  refine ⟨fun e h => ?_, fun g e h hs => ?_, fun g h hs => ⟨rowsOf 7 g.items, ?_, rowsOf_isRows 7 (by omega) _⟩⟩
  · simp only [h]; rfl
  · simp only [h, Gen.toList, hs, bind, Except.bind]
  · simp only [h, Gen.toList, hs, bind, Except.bind, pure, Except.pure]

theorem mat_link {α : Type} (g : Gen α) (r : Py (List α)) (h : g.toList = r) :
    (do let l ← g.toList; return rowsOf 7 l : Py _) = (do return chunks 7 (← r) : Py _) := by
  rw [h]
  cases r with
  | error e => rfl
  | ok l => exact congrArg Except.ok (rowsOf_chunks 7 (by omega) l)

theorem base_md (c : Calendar) (y m : Int) : CB.monthdatescalendar (baseCal c) y m = c.monthdatescalendar y m :=
  mat_link _ _ (base_dates c y m)
theorem base_m2 (c : Calendar) (y m : Int) : CB.monthdays2calendar (baseCal c) y m = c.monthdays2calendar y m :=
  mat_link _ _ (base_days2 c y m)
theorem base_m1 (c : Calendar) (y m : Int) : CB.monthdayscalendar (baseCal c) y m = c.monthdayscalendar y m :=
  mat_link _ _ (base_days c y m)

theorem monthMatricesExact_proven : MonthMatricesExact := by
  refine ⟨matrix_is _, matrix_is _, matrix_is _, fun c y m => ⟨fun hm => ⟨?_, ?_, ?_⟩, fun e he => ?_,
    base_md c y m, base_m2 c y m, base_m1 c y m⟩⟩
  · exact (matrix_is CalM.itermonthdates (baseCal c) y m).2.1 _ _ rfl (congrArg Gen.stop (base_dates_err c y m hm))
  · exact (matrix_is CalM.itermonthdays2 (baseCal c) y m).2.1 _ _ rfl (congrArg Gen.stop (base_days2_err c y m hm))
  · exact (matrix_is CalM.itermonthdays (baseCal c) y m).2.1 _ _ rfl (congrArg Gen.stop (days_err _ y m hm))
  · exact (matrix_is CalM.itermonthdates (baseCal c) y m).2.1 _ _ rfl he

/-! ## Year matrices -/

/-- A year matrix for any `self.month…calendar`: the first of the months 1..12, in order, whose call raises
decides, before `width` is looked at; then width 0 is `range`'s `ValueError`, a negative width gives `[]`, and a
positive one the rows of `width` months, January to December. -/
def YearMatrixIs {α : Type} (src : CalM → Int → Int → Py α) (mat : CalM → Int → Int → Py (List (List α))) : Prop :=
  ∀ (S : CalM) (y w : Int),
    (∀ k e, 1 ≤ k → k ≤ 12 → (∀ j, 1 ≤ j → j < k → ∃ v, src S y j = .ok v) → src S y k = .error e →
      mat S y w = .error e) ∧
    (∀ f : Int → α, (∀ k, 1 ≤ k → k ≤ 12 → src S y k = .ok (f k)) →
      (w = 0 → mat S y w = .error (.valueError "range() arg 3 must not be zero")) ∧
      (w < 0 → mat S y w = .ok []) ∧
      (0 < w → ∃ rows, mat S y w = .ok rows ∧
        IsRows w.toNat ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12].map f) rows))

def YearMatricesExact : Prop :=
  YearMatrixIs CalM.monthdatescalendar CB.yeardatescalendar ∧ YearMatrixIs CalM.monthdays2calendar CB.yeardays2calendar ∧
  YearMatrixIs CalM.monthdayscalendar CB.yeardayscalendar ∧
  ∀ (c : Calendar) (y w : Int), CB.yeardatescalendar (baseCal c) y w = c.yeardatescalendar y w ∧
    CB.yeardays2calendar (baseCal c) y w = c.yeardays2calendar y w ∧
    CB.yeardayscalendar (baseCal c) y w = c.yeardayscalendar y w

theorem mapM_first_err {α β : Type} (f : α → Py β) (e : PyExc) (pre : List α) (t : α) (post : List α)
    (h : ∀ x ∈ pre, ∃ v, f x = .ok v) (ht : f t = .error e) : (pre ++ t :: post).mapM f = .error e := by
  induction pre with
  | nil => simp only [List.nil_append, List.mapM_cons, ht]; rfl
  | cons a as ih =>
    obtain ⟨v, hv⟩ := h a (by simp)
    simp only [List.cons_append, List.mapM_cons, hv, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    rfl

theorem months12_split (k : Int) (h1 : 1 ≤ k) (h2 : k ≤ 12) :
    ∃ pre post, months12 = pre ++ k :: post ∧ ∀ x ∈ pre, 1 ≤ x ∧ x < k := by
  refine ⟨months12.take (k - 1).toNat, months12.drop k.toNat, ?_⟩
  rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨
    k = 10 ∨ k = 11 ∨ k = 12) with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> decide

theorem yearMatrix_is {α : Type} (src : CalM → Int → Int → Py α) : YearMatrixIs src (fun S y w => do
    let months ← months12.mapM (src S y)
    rowsOfInt w months) := by
  intro S y w
  refine ⟨fun k e h1 h2 hj hk => ?_, fun f hf => ?_⟩
  · obtain ⟨pre, post, hl, hp⟩ := months12_split k h1 h2
    simp only [hl, mapM_first_err (src S y) e pre k post (fun x hx => hj x (hp x hx).1 (hp x hx).2) hk]
    rfl
  · have hM : months12.mapM (src S y) = .ok (months12.map f) := by
      apply mapM_ok
      intro x hx
      have : 1 ≤ x ∧ x ≤ 12 := by revert x; decide
      exact hf x this.1 this.2
    simp only [hM, bind, Except.bind]
    refine ⟨fun h => ?_, fun h => ?_, fun h => ⟨rowsOf w.toNat (months12.map f), ?_, rowsOf_isRows _ (by omega) _⟩⟩
    · unfold rowsOfInt; rw [if_pos h]
    · unfold rowsOfInt; rw [if_neg (by omega), if_pos h]
    · unfold rowsOfInt; rw [if_neg (by omega), if_neg (by omega)]

theorem rowsOfInt_pyChunks {α : Type} (w : Int) (xs : List α) : rowsOfInt w xs = pyChunks w xs := by
  unfold rowsOfInt pyChunks
  split
  · rfl
  · split
    · rfl
    · rw [rowsOf_chunks _ (by omega)]

theorem yearMatricesExact_proven : YearMatricesExact := by
  refine ⟨yearMatrix_is _, yearMatrix_is _, yearMatrix_is _, fun c y w => ⟨?_, ?_, ?_⟩⟩
  · unfold CB.yeardatescalendar Calendar.yeardatescalendar
    have : (baseCal c).monthdatescalendar y = c.monthdatescalendar y := funext (base_md c y)
    rw [this]; simp only [rowsOfInt_pyChunks]
  · unfold CB.yeardays2calendar Calendar.yeardays2calendar
    have : (baseCal c).monthdays2calendar y = c.monthdays2calendar y := funext (base_m2 c y)
    rw [this]; simp only [rowsOfInt_pyChunks]
  · unfold CB.yeardayscalendar Calendar.yeardayscalendar
    have : (baseCal c).monthdayscalendar y = c.monthdayscalendar y := funext (base_m1 c y)
    rw [this]; simp only [rowsOfInt_pyChunks]

end PyLean.CoreLibs.CalStat
