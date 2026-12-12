import PyLean.CoreLibs.CalStat.CalDisp

/-!
The exact text of `TextCalendar` (Lib/calendar.py:349-466), stated twice per method:

* for any record of methods `S`, which is how `self.<name>` dispatches through `type(self)`: which
  methods the body calls, with which arguments, in which order, and how it builds its result from
  theirs, including the first exception and an exception raised by an iterator;
* for a `TextCalendar` itself (`textCal`), the text in terms of `str` primitives (`str.center`,
  `'%2i' %`, slicing, `' '.join`, `str.rstrip`) over the results of the `Calendar` methods, for any
  locale table of the right lengths.
-/

namespace PyLean.CoreLibs.CalStat

open PyLean PyLean.Datetime

/-! ## Loops -/

/-- The value of a loop that consumed `g`: `v` unless `__next__` raised. -/
def Gen.close {α β : Type} (g : Gen α) (v : β) : Py β :=
  match g.stop with
  | none => .ok v
  | some e => .error e

/-- `f` succeeds on the items before `x` and raises `e` on `x`. -/
def FirstErr {α β : Type} (f : α → Py β) (l : List α) (e : PyExc) : Prop :=
  ∃ pre x post, l = pre ++ x :: post ∧ (∀ y ∈ pre, ∃ b, f y = .ok b) ∧ f x = .error e

theorem mapM_firstErr {α β : Type} {f : α → Py β} {l : List α} {e : PyExc} (h : FirstErr f l e) :
    l.mapM f = .error e := by
  obtain ⟨pre, x, post, rfl, hpre, hx⟩ := h
  induction pre with
  | nil => simp only [List.nil_append, List.mapM_cons, hx, bind, Except.bind]
  | cons y ys ih =>
    obtain ⟨b, hb⟩ := hpre y (by simp)
    have := ih (fun z hz => hpre z (by simp [hz]))
    simp only [List.cons_append, List.mapM_cons, hb, this, bind, Except.bind]

theorem gen_mapM_ok {α β : Type} (g : Gen α) (f : α → Py β) (h : α → β) (H : ∀ x ∈ g.items, f x = .ok (h x)) :
    g.mapM f = g.close (g.items.map h) := by
  unfold Gen.mapM Gen.close
  rw [mapM_ok f h _ H]
  cases g.stop <;> rfl

theorem gen_mapM_err {α β : Type} (g : Gen α) (f : α → Py β) (e : PyExc) (H : FirstErr f g.items e) :
    g.mapM f = .error e := by
  unfold Gen.mapM
  rw [mapM_firstErr H]
  rfl

theorem gen_close_ofList {α β : Type} (l : List α) (v : β) : (Gen.ofList l).close v = .ok v := rfl

/-! ## Spec text, in `str` primitives -/

/-- A day cell: `'%2i' % day` (or `''` for 0) centred in `width`. -/
def cellText (day width : Int) : Str := center (if day = 0 then [] else fmt2i day) width

/-- A week: its cells joined by one space. -/
def weekText (wk : List (Int × Int)) (width : Int) : Str := join [' '] (wk.map (fun p => cellText p.1 width))

/-- `max(map(len, day_name))`. -/
def maxDayLen (N : Names) : Int := (N.dayName.map (fun s => (s.length : Int))).foldr max 0

/-- The name `formatweekday` picks for weekday `i` (0..6). -/
def dayPick (N : Names) (width : Int) (i : Nat) : Str :=
  if width ≥ maxDayLen N then N.dayName.getD i [] else N.dayAbbr.getD i []

/-- The week header: each weekday of `iterweekdays`, cut to `width` and centred, joined by one space. -/
def headerText (N : Names) (cal : Calendar) (width : Int) : Str :=
  join [' '] (cal.iterweekdays.map (fun i => center (sliceTo (dayPick N width i.toNat) width) width))

/-- `standalone_month_name[m]` for `m` in 1..12. -/
def monthText (N : Names) (m : Int) : Str := N.standaloneName.getD (m - 1).toNat []

/-! ## Basic facts -/

theorem fmt2iPy_ok (d : Int) (h : ReprOk d) : fmt2iPy d = .ok (fmt2i d) := by
  unfold ReprOk at h
  unfold fmt2iPy reprInt Fractions.strInt fmt2i
  rw [if_neg (by omega)]
  rfl

theorem reprInt_err (d : Int) (h : ¬ReprOk d) : reprInt d = .error (.valueError Fractions.limitToStrMsg) := by
  unfold ReprOk at h
  unfold reprInt Fractions.strInt
  rw [if_pos (by omega)]

theorem reprInt_ok' (d : Int) (h : ReprOk d) :
    reprInt d = .ok ((if d < 0 then ['-'] else []) ++ Nat.toDigits 10 d.natAbs) := by
  unfold ReprOk at h
  unfold reprInt Fractions.strInt
  rw [if_neg (by omega)]

theorem reprOk_zero : ReprOk 0 := by unfold ReprOk; decide

theorem reprOk_of_bounds (d : Int) (h0 : 0 ≤ d) (h1 : d ≤ 31) : ReprOk d := reprOk_small d h0 (by omega)

theorem tcFormatday_ok (d wd w : Int) (h : ReprOk d) : TC.formatday d wd w = .ok (cellText d w) := by
  unfold TC.formatday cellText
  by_cases h0 : d = 0
  · simp [h0, bind, Except.bind, pure, Except.pure]
  · simp only [h0, ite_false, fmt2iPy_ok d h, bind, Except.bind, pure, Except.pure]

/-! ## `TextCalendar.formatday`, Lib/calendar.py:361-369 -/

/-- `formatday` is `''` for day 0 and `'%2i' % day` otherwise, centred in `width`; a day of more
than 4300 digits raises the `ValueError` of `int`-to-`str` conversion. The weekday is not used.
A `TextCalendar` finds this body as `self.formatday`. -/
def TextFormatdayExact : Prop :=
  ∀ (N : Names) (cal : Calendar) (day wd width : Int),
    (textCal N cal).formatday = TC.formatday ∧
    TC.formatday 0 wd width = .ok (center [] width) ∧
    (day ≠ 0 → ReprOk day →
      TC.formatday day wd width = .ok (center (spaces (2 - ((if day < 0 then ['-'] else []) ++
        Nat.toDigits 10 day.natAbs).length) ++ ((if day < 0 then ['-'] else []) ++ Nat.toDigits 10 day.natAbs)) width)) ∧
    (¬ReprOk day → TC.formatday day wd width = .error (.valueError Fractions.limitToStrMsg))

theorem textFormatdayExact_proven : TextFormatdayExact := by
  intro N cal day wd width
  refine ⟨rfl, ?_, ?_, ?_⟩
  · simp [TC.formatday, bind, Except.bind, pure, Except.pure]
  · intro h0 h
    simp only [TC.formatday, h0, ite_false, fmt2iPy, reprInt_ok' day h, bind, Except.bind, pure, Except.pure]
  · intro h
    have h0 : day ≠ 0 := fun e => h (e ▸ reprOk_zero)
    simp only [TC.formatday, h0, ite_false, fmt2iPy, reprInt_err day h, bind, Except.bind]

/-! ## `TextCalendar.formatweek` and `prweek`, Lib/calendar.py:355-375 -/

/-- `formatweek` calls `self.formatday(d, wd, width)` on each `(d, wd)` of the week in order and
joins the results with one space; the first exception, or the iterator's, propagates. `prweek`
writes `self.formatweek(theweek, width)`. For a `TextCalendar` the week is its cells
(`cellText`) joined by one space. -/
def TextFormatweekExact : Prop :=
  (∀ (S : TextM) (week : Gen (Int × Int)) (width : Int),
    (∀ g : Int × Int → Str, (∀ p ∈ week.items, S.formatday p.1 p.2 width = .ok (g p)) →
      TC.formatweek S week width = week.close (join [' '] (week.items.map g))) ∧
    (∀ e, FirstErr (fun p => S.formatday p.1 p.2 width) week.items e → TC.formatweek S week width = .error e) ∧
    TC.prweek S week width = S.formatweek week width) ∧
  (∀ (N : Names) (cal : Calendar) (week : Gen (Int × Int)) (width : Int),
    (textCal N cal).formatweek = TC.formatweek (textCal N cal) ∧
    ((∀ p ∈ week.items, ReprOk p.1) →
      TC.formatweek (textCal N cal) week width = week.close (join [' '] (week.items.map (fun p => cellText p.1 width))) ∧
      TC.prweek (textCal N cal) week width = week.close (join [' '] (week.items.map (fun p => cellText p.1 width)))) ∧
    (∀ pre p post, week.items = pre ++ p :: post → (∀ q ∈ pre, ReprOk q.1) → ¬ReprOk p.1 →
      TC.formatweek (textCal N cal) week width = .error (.valueError Fractions.limitToStrMsg)))

theorem textFormatweekExact_proven : TextFormatweekExact := by
  refine ⟨fun S week width => ⟨?_, ?_, rfl⟩, fun N cal week width => ⟨rfl, ?_, ?_⟩⟩
  · intro g H
    simp only [TC.formatweek, gen_mapM_ok week _ g H, Gen.close]
    cases week.stop <;> rfl
  · intro e H
    simp only [TC.formatweek, gen_mapM_err week _ e H, bind, Except.bind]
  · intro H
    have H' : ∀ p ∈ week.items, (textCal N cal).formatday p.1 p.2 width = .ok (cellText p.1 width) :=
      fun p hp => tcFormatday_ok p.1 p.2 width (H p hp)
    have e1 : TC.formatweek (textCal N cal) week width =
        week.close (join [' '] (week.items.map (fun p => cellText p.1 width))) := by
      simp only [TC.formatweek, gen_mapM_ok week _ (fun p => cellText p.1 width) H', Gen.close]
      cases week.stop <;> rfl
    exact ⟨e1, e1⟩
  · intro pre p post hw hpre hp
    have hp0 : p.1 ≠ 0 := fun e => hp (e ▸ reprOk_zero)
    have H : FirstErr (fun q => (textCal N cal).formatday q.1 q.2 width) week.items
        (.valueError Fractions.limitToStrMsg) := by
      refine ⟨pre, p, post, hw, fun q hq => ⟨_, tcFormatday_ok q.1 q.2 width (hpre q hq)⟩, ?_⟩
      show TC.formatday p.1 p.2 width = _
      simp only [TC.formatday, hp0, ite_false, fmt2iPy, reprInt_err p.1 hp, bind, Except.bind]
    simp only [TC.formatweek, gen_mapM_err week _ _ H, bind, Except.bind]

/-! ## `TextCalendar.formatweekday`, Lib/calendar.py:377-385 -/

/-- `formatweekday(day, width)` is `day_name[day]` when `width` holds the longest full name and
`day_abbr[day]` otherwise, cut to `width` and centred; `day` in -7..-1 counts from the end and any
other day outside 0..6 raises `IndexError`. -/
def TextFormatweekdayExact : Prop :=
  ∀ (N : Names) (cal : Calendar) (day width : Int), N.WellFormed →
    (textCal N cal).formatweekday = TC.formatweekday N ∧
    (-7 ≤ day → day < 7 → TC.formatweekday N day width =
      .ok (center (sliceTo (dayPick N width (day % 7).toNat) width) width)) ∧
    ((day < -7 ∨ 7 ≤ day) → -(2 ^ 63) ≤ day → day < 2 ^ 63 →
      TC.formatweekday N day width = .error (.indexError "list index out of range"))

theorem textFormatweekdayExact_proven : TextFormatweekdayExact := by
  intro N cal day width hN
  have h1 := hN.1
  have h2 := hN.2.1
  refine ⟨rfl, ?_, ?_⟩
  · intro ha hb
    have hk : (day % 7).toNat < 7 := by omega
    unfold TC.formatweekday tFormatweekday localizedGet dayPick maxDayLen
    by_cases hw : width ≥ (N.dayName.map (fun s => (s.length : Int))).foldr max 0
    · have : pyIndex N.dayName day = .ok (N.dayName.getD (day % 7).toNat []) := by
        unfold pyIndex
        simp only [h1]
        rw [if_neg (by omega)]
        have e : (if day < 0 then day + ((7 : Nat) : Int) else day).toNat = (day % 7).toNat := by split <;> omega
        rw [e]
        simp [List.getD_eq_getElem?_getD, h1, hk]
      simp only [hw, ite_true, this, bind, Except.bind, pure, Except.pure]
    · have : pyIndex N.dayAbbr day = .ok (N.dayAbbr.getD (day % 7).toNat []) := by
        unfold pyIndex
        simp only [h2]
        rw [if_neg (by omega)]
        have e : (if day < 0 then day + ((7 : Nat) : Int) else day).toNat = (day % 7).toNat := by split <;> omega
        rw [e]
        simp [List.getD_eq_getElem?_getD, h2, hk]
      simp only [hw, ite_false, this, bind, Except.bind, pure, Except.pure]
  · intro hout hlo hhi
    unfold TC.formatweekday tFormatweekday localizedGet
    have hlen : (if width ≥ (N.dayName.map (fun s => (s.length : Int))).foldr max 0 then N.dayName else N.dayAbbr).length = 7 := by
      split <;> assumption
    have : pyIndex (if width ≥ (N.dayName.map (fun s => (s.length : Int))).foldr max 0 then N.dayName else N.dayAbbr) day =
        .error (.indexError "list index out of range") := by
      unfold pyIndex
      simp only [hlen]
      rw [if_pos (by split <;> omega), if_neg (by omega)]
    simp only [this, bind, Except.bind]

/-! ## `TextCalendar.formatweekheader`, Lib/calendar.py:387-391 -/

theorem iterweekdays_mem (cal : Calendar) (i : Int) (h : i ∈ cal.iterweekdays) : 0 ≤ i ∧ i ≤ 6 :=
  iterweekdays_range cal i h

theorem tcFormatweekday_ok (N : Names) (hN : N.WellFormed) (i width : Int) (h0 : 0 ≤ i) (h6 : i ≤ 6) :
    TC.formatweekday N i width = .ok (center (sliceTo (dayPick N width i.toNat) width) width) := by
  have := (textFormatweekdayExact_proven N ⟨0⟩ i width hN).2.1 (by omega) (by omega)
  rw [this]
  have : i % 7 = i := Int.emod_eq_of_lt h0 (by omega)
  rw [this]

/-- `formatweekheader(width)` calls `self.iterweekdays()` and then `self.formatweekday(i, width)`
for each `i` it yields, joined by one space; the first exception propagates. For a `TextCalendar`
it is `headerText`: the names of the weekdays from the first weekday on, cut and centred. -/
def TextFormatweekheaderExact : Prop :=
  (∀ (S : TextM) (width : Int),
    (∀ e, S.iterweekdays = .error e → TC.formatweekheader S width = .error e) ∧
    (∀ it, S.iterweekdays = .ok it →
      (∀ g : Int → Str, (∀ i ∈ it.items, S.formatweekday i width = .ok (g i)) →
        TC.formatweekheader S width = it.close (join [' '] (it.items.map g))) ∧
      (∀ e, FirstErr (fun i => S.formatweekday i width) it.items e → TC.formatweekheader S width = .error e))) ∧
  (∀ (N : Names) (cal : Calendar) (width : Int), N.WellFormed →
    (textCal N cal).formatweekheader = TC.formatweekheader (textCal N cal) ∧
    TC.formatweekheader (textCal N cal) width = .ok (headerText N cal width))

theorem tcFormatweekheader_generic_ok (S : TextM) (width : Int) (it : Gen Int) (h : S.iterweekdays = .ok it)
    (g : Int → Str) (H : ∀ i ∈ it.items, S.formatweekday i width = .ok (g i)) :
    TC.formatweekheader S width = it.close (join [' '] (it.items.map g)) := by
  simp only [TC.formatweekheader, h, bind, Except.bind, gen_mapM_ok it _ g H, Gen.close]
  cases it.stop <;> rfl

theorem textHeader_ok (N : Names) (cal : Calendar) (width : Int) (hN : N.WellFormed) :
    TC.formatweekheader (textCal N cal) width = .ok (headerText N cal width) := by
  rw [tcFormatweekheader_generic_ok (textCal N cal) width (Gen.ofList cal.iterweekdays) rfl
    (fun i => center (sliceTo (dayPick N width i.toNat) width) width)
    (fun i hi => tcFormatweekday_ok N hN i width (iterweekdays_mem cal i hi).1 (iterweekdays_mem cal i hi).2)]
  rfl

theorem textFormatweekheaderExact_proven : TextFormatweekheaderExact := by
  refine ⟨fun S width => ⟨?_, ?_⟩, fun N cal width hN => ⟨rfl, textHeader_ok N cal width hN⟩⟩
  · intro e h
    simp only [TC.formatweekheader, h, bind, Except.bind]
  · intro it h
    refine ⟨tcFormatweekheader_generic_ok S width it h, ?_⟩
    intro e H
    simp only [TC.formatweekheader, h, bind, Except.bind, gen_mapM_err it _ e H]

/-! ## `TextCalendar.formatmonthname`, Lib/calendar.py:393-402 -/

/-- `formatmonthname` validates the month first (`IllegalMonthError` for anything outside 1..12),
then is `standalone_month_name[month]`, with `' '` and `repr(year)` when `withyear`, centred in
`width`; a year of more than 4300 digits raises `ValueError` only when it is printed. -/
def TextFormatmonthnameExact : Prop :=
  ∀ (N : Names) (cal : Calendar) (y m width : Int), N.WellFormed →
    (textCal N cal).formatmonthname = TC.formatmonthname N ∧
    (¬(1 ≤ m ∧ m ≤ 12) → ∀ wy, TC.formatmonthname N y m width wy = .error (illegalMonth m)) ∧
    ((1 ≤ m ∧ m ≤ 12) →
      TC.formatmonthname N y m width false = .ok (center (monthText N m) width) ∧
      (ReprOk y → TC.formatmonthname N y m width true =
        .ok (center (monthText N m ++ [' '] ++ ((if y < 0 then ['-'] else []) ++ Nat.toDigits 10 y.natAbs)) width)) ∧
      (¬ReprOk y → TC.formatmonthname N y m width true = .error (.valueError Fractions.limitToStrMsg)))

theorem textFormatmonthnameExact_proven : TextFormatmonthnameExact := by
  intro N cal y m width hN
  refine ⟨rfl, ?_, ?_⟩
  · intro hm wy
    simp only [TC.formatmonthname, tFormatmonthname, validateMonth_err m hm, bind, Except.bind]
  · intro hm
    have hi := pyIndex_month N hN m hm
    refine ⟨?_, ?_, ?_⟩
    · simp only [TC.formatmonthname, tFormatmonthname, localizedGet, validateMonth_ok m hm, hi, bind, Except.bind,
        pure, Except.pure, Bool.false_eq_true, ite_false, monthText]
    · intro hy
      simp only [TC.formatmonthname, tFormatmonthname, localizedGet, validateMonth_ok m hm, hi, reprInt_ok' y hy,
        bind, Except.bind, pure, Except.pure, ite_true, monthText]
    · intro hy
      simp only [TC.formatmonthname, tFormatmonthname, localizedGet, validateMonth_ok m hm, hi, reprInt_err y hy,
        bind, Except.bind, pure, Except.pure, ite_true]

/-! ## `TextCalendar.formatmonth` and `prmonth`, Lib/calendar.py:404-424 -/

/-- `str(y)`. -/
def yearDigits (y : Int) : Str := (if y < 0 then ['-'] else []) ++ Nat.toDigits 10 y.natAbs

theorem mem_of_getElem? {α : Type} {l : List α} {i : Nat} {x : α} (h : l[i]? = some x) : x ∈ l := by
  rw [List.getElem?_eq_some_iff] at h
  obtain ⟨hi, rfl⟩ := h
  exact List.getElem_mem hi

theorem md2_valid (cal : Calendar) (y m : Int) (weeks : List (List (Int × Int)))
    (h : cal.monthdays2calendar y m = .ok weeks) : 1 ≤ m ∧ m ≤ 12 := by
  by_cases hm : 1 ≤ m ∧ m ≤ 12
  · exact hm
  · unfold Calendar.monthdays2calendar Calendar.itermonthdays2 at h
    rw [itermonthdays_err cal y m hm] at h
    cases h

/-- Every day number in `monthdays2calendar` is 0..31. -/
theorem md2_days (cal : Calendar) (y m : Int) (weeks : List (List (Int × Int)))
    (h : cal.monthdays2calendar y m = .ok weeks) : ∀ wk ∈ weeks, ∀ p ∈ wk, 0 ≤ p.1 ∧ p.1 ≤ 31 := by
  have hm := md2_valid cal y m weeks h
  have e : cal.monthdays2calendar y m = .ok (chunks 7 ((enumFrom cal.firstweekday (List.replicate (daysB cal y m).toNat 0 ++
      rangeI 1 (daysInMonth y m + 1) ++ List.replicate (daysA cal y m).toNat 0)).map (fun p => (p.2, p.1 % 7)))) := by
    unfold Calendar.monthdays2calendar
    rw [itermonthdays2_ok cal y m hm]
    rfl
  rw [e] at h
  injection h with h
  subst h
  intro wk hwk p hp
  have hp' : p ∈ (chunks 7 ((enumFrom cal.firstweekday (List.replicate (daysB cal y m).toNat 0 ++
      rangeI 1 (daysInMonth y m + 1) ++ List.replicate (daysA cal y m).toNat 0)).map (fun p => (p.2, p.1 % 7)))).flatten :=
    List.mem_flatten.mpr ⟨wk, hwk, hp⟩
  rw [chunks_flatten 7 (by decide)] at hp'
  simp only [List.mem_map] at hp'
  obtain ⟨⟨k, x⟩, hx, rfl⟩ := hp'
  obtain ⟨j, -, hj⟩ := mem_enumFrom.mp hx
  have hx' := mem_of_getElem? hj
  simp only [List.mem_append, List.mem_replicate, rangeI, List.mem_map, List.mem_range] at hx'
  have := daysInMonth_bounds y m hm
  simp only
  rcases hx' with (⟨-, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨-, rfl⟩ <;> omega

theorem tcFormatweek_concrete (N : Names) (cal : Calendar) (wk : List (Int × Int)) (w : Int)
    (h : ∀ p ∈ wk, ReprOk p.1) : (textCal N cal).formatweek (Gen.ofList wk) w = .ok (weekText wk w) :=
  (textFormatweekExact_proven.2 N cal (Gen.ofList wk) w).2.1 h |>.1

theorem tcFormatmonth_ok (S : TextM) (y m w l : Int) (a b : Str) (ws : Gen (Gen (Int × Int))) (g : Gen (Int × Int) → Str)
    (ha : S.formatmonthname y m (7 * (max 2 w + 1) - 1) true = .ok a) (hb : S.formatweekheader (max 2 w) = .ok b)
    (hws : S.monthdays2calendar y m = .ok ws) (H : ∀ wk ∈ ws.items, S.formatweek wk (max 2 w) = .ok (g wk)) :
    TC.formatmonth S y m w l = ws.close (pyRstrip a ++ nl (max 1 l) ++ pyRstrip b ++ nl (max 1 l) ++
      (ws.items.map (fun wk => pyRstrip (g wk) ++ nl (max 1 l))).flatten) := by
  simp only [TC.formatmonth, ha, hb, hws, bind, Except.bind, gen_mapM_ok ws _ g H, Gen.close]
  cases ws.stop <;> simp [List.map_map, Function.comp_def, pure, Except.pure, List.append_assoc]

/-- `formatmonth(y, m, w, l)` clamps `w` to at least 2 and `l` to at least 1, then calls
`self.formatmonthname(y, m, 7*(w+1)-1)` (with the year), `self.formatweekheader(w)`,
`self.monthdays2calendar(y, m)` and `self.formatweek(week, w)` for each week, in that order, and is
the stripped name, the stripped header and the stripped weeks, each followed by `l` newlines; the
first exception propagates. `prmonth` writes `self.formatmonth(y, m, w, l)`. For a `TextCalendar`,
with the names of any locale table: the month name with the year centred in `7*(w+1)-1`, the
header of `formatweekheader`, the weeks of `monthdays2calendar`. -/
def TextFormatmonthExact : Prop :=
  (∀ (S : TextM) (y m w l : Int),
    (∀ e, S.formatmonthname y m (7 * (max 2 w + 1) - 1) true = .error e → TC.formatmonth S y m w l = .error e) ∧
    (∀ a e, S.formatmonthname y m (7 * (max 2 w + 1) - 1) true = .ok a → S.formatweekheader (max 2 w) = .error e →
      TC.formatmonth S y m w l = .error e) ∧
    (∀ a b e, S.formatmonthname y m (7 * (max 2 w + 1) - 1) true = .ok a → S.formatweekheader (max 2 w) = .ok b →
      S.monthdays2calendar y m = .error e → TC.formatmonth S y m w l = .error e) ∧
    (∀ a b ws, S.formatmonthname y m (7 * (max 2 w + 1) - 1) true = .ok a → S.formatweekheader (max 2 w) = .ok b →
      S.monthdays2calendar y m = .ok ws →
      (∀ g : Gen (Int × Int) → Str, (∀ wk ∈ ws.items, S.formatweek wk (max 2 w) = .ok (g wk)) →
        TC.formatmonth S y m w l = ws.close (pyRstrip a ++ nl (max 1 l) ++ pyRstrip b ++ nl (max 1 l) ++
          (ws.items.map (fun wk => pyRstrip (g wk) ++ nl (max 1 l))).flatten)) ∧
      (∀ e, FirstErr (fun wk => S.formatweek wk (max 2 w)) ws.items e → TC.formatmonth S y m w l = .error e)) ∧
    TC.prmonth S y m w l = S.formatmonth y m w l) ∧
  (∀ (N : Names) (cal : Calendar) (y m w l : Int), N.WellFormed →
    (textCal N cal).formatmonth = TC.formatmonth (textCal N cal) ∧
    (¬(1 ≤ m ∧ m ≤ 12) → TC.formatmonth (textCal N cal) y m w l = .error (illegalMonth m)) ∧
    ((1 ≤ m ∧ m ≤ 12) → ¬ReprOk y → TC.formatmonth (textCal N cal) y m w l = .error (.valueError Fractions.limitToStrMsg)) ∧
    ((1 ≤ m ∧ m ≤ 12) → ReprOk y → ∀ weeks, cal.monthdays2calendar y m = .ok weeks →
      TC.formatmonth (textCal N cal) y m w l = .ok (pyRstrip (center (monthText N m ++ [' '] ++ yearDigits y) (7 * (max 2 w + 1) - 1)) ++
        nl (max 1 l) ++ pyRstrip (headerText N cal (max 2 w)) ++ nl (max 1 l) ++
        (weeks.map (fun wk => pyRstrip (weekText wk (max 2 w)) ++ nl (max 1 l))).flatten) ∧
      TC.prmonth (textCal N cal) y m w l = TC.formatmonth (textCal N cal) y m w l))

theorem textFormatmonthExact_proven : TextFormatmonthExact := by
  refine ⟨fun S y m w l => ⟨?_, ?_, ?_, ?_, rfl⟩, fun N cal y m w l hN => ⟨rfl, ?_, ?_, ?_⟩⟩
  · intro e h
    simp only [TC.formatmonth, h, bind, Except.bind]
  · intro a e ha h
    simp only [TC.formatmonth, ha, h, bind, Except.bind]
  · intro a b e ha hb h
    simp only [TC.formatmonth, ha, hb, h, bind, Except.bind]
  · intro a b ws ha hb hws
    refine ⟨fun g H => tcFormatmonth_ok S y m w l a b ws g ha hb hws H, ?_⟩
    intro e H
    simp only [TC.formatmonth, ha, hb, hws, bind, Except.bind, gen_mapM_err ws _ e H]
  · intro hm
    have := (textFormatmonthnameExact_proven N cal y m (7 * (max 2 w + 1) - 1) hN).2.1 hm true
    simp only [TC.formatmonth]
    show (do let s ← TC.formatmonthname N y m _ true; _) = _
    rw [this]
    rfl
  · intro hm hy
    have := ((textFormatmonthnameExact_proven N cal y m (7 * (max 2 w + 1) - 1) hN).2.2 hm).2.2 hy
    simp only [TC.formatmonth]
    show (do let s ← TC.formatmonthname N y m _ true; _) = _
    rw [this]
    rfl
  · intro hm hy weeks hweeks
    have ha := ((textFormatmonthnameExact_proven N cal y m (7 * (max 2 w + 1) - 1) hN).2.2 hm).2.1 hy
    have hb := textHeader_ok N cal (max 2 w) hN
    have hws : (textCal N cal).monthdays2calendar y m = .ok (Gen.ofList (weeks.map Gen.ofList)) := by
      show calMonthdays2 cal y m = _
      unfold calMonthdays2
      rw [hweeks]
      rfl
    have hd := md2_days cal y m weeks hweeks
    have H : ∀ wk ∈ (Gen.ofList (weeks.map Gen.ofList)).items, (textCal N cal).formatweek wk (max 2 w) =
        .ok (join [' '] (wk.items.map (fun p => cellText p.1 (max 2 w)))) := by
      intro wk hwk
      simp only [Gen.ofList, List.mem_map] at hwk
      obtain ⟨wk', hwk', rfl⟩ := hwk
      exact tcFormatweek_concrete N cal wk' (max 2 w) (fun p hp => reprOk_of_bounds _ (hd wk' hwk' p hp).1 (hd wk' hwk' p hp).2)
    have r := tcFormatmonth_ok (textCal N cal) y m w l _ _ _ _ ha hb hws H
    refine ⟨?_, rfl⟩
    rw [r]
    simp only [Gen.close, Gen.ofList, List.map_map, Function.comp_def, weekText, yearDigits]

/-! ## `TextCalendar.formatyear` and `pryear`, Lib/calendar.py:426-466 -/

/-- The names and header lines of a month row: a blank block, the names centred in their columns
and the header repeated once per month, each stripped and followed by `l` newlines. -/
def yearHeadSpec (names : List Str) (months : List Int) (header : Str) (cw c l : Int) : Str :=
  nl l ++ pyRstrip (formatstring names cw c) ++ nl l ++
    pyRstrip (formatstring (months.map (fun _ => header)) cw c) ++ nl l

/-- Week `j` of the month in column `p.2`, or `''` when it has fewer weeks. -/
def wkAt {W : Type} (fw : Nat → W → Str) (j : Nat) (p : List W × Nat) : Str :=
  match p.1[j]? with
  | none => []
  | some wk => fw p.2 wk

/-- The week lines of a month row: line `j` holds week `j` of every month that has one, and `''`
for a month that has fewer weeks, centred in the columns, stripped, followed by `l` newlines;
`fw k wk` is the text of week `wk` in column `k`. -/
def yearWeeksSpec {W : Type} (row : List (List W)) (fw : Nat → W → Str) (cw c l : Int) : Str :=
  ((List.range ((row.map List.length).foldr max 0)).map (fun j =>
    pyRstrip (formatstring (row.zipIdx.map (wkAt fw j)) cw c) ++ nl l)).flatten

/-- The year line: `str(y)` centred in all the columns and the spaces between them, stripped. -/
def yearLineSpec (y cw c m : Int) : Str := pyRstrip (center (yearDigits y) (cw * m + c * (m - 1)))

theorem textMonthRow_sub (m : Int) (i : Nat) (k : Int) (hk : k ∈ textMonthRow m i) : 1 ≤ k ∧ k ≤ 12 := by
  unfold textMonthRow rangeI at hk
  simp only [List.mem_map, List.mem_range] at hk
  obtain ⟨j, hj, rfl⟩ := hk
  have e : m * ((i : Int) + 1) = m * i + m := by rw [Int.mul_add, Int.mul_one]
  rw [e] at hj
  by_cases hm : 1 ≤ m
  · have : 0 ≤ m * (i : Int) := Int.mul_nonneg (by omega) (by omega)
    omega
  · omega

theorem yearHead_ok (fmn : Int → Py Str) (nm : Int → Str) (months : List Int) (header : Str) (cw c l : Int)
    (H : ∀ k ∈ months, fmn k = .ok (nm k)) :
    yearHead fmn months header cw c l = .ok (yearHeadSpec (months.map nm) months header cw c l) := by
  simp only [yearHead, mapM_ok fmn nm months H, bind, Except.bind, pure, Except.pure, yearHeadSpec]

theorem yearWeeks_empty {fw : Nat → Gen (Int × Int) → Py Str} (cw c l : Int) :
    yearWeeks [] cw c l fw = .error (.valueError "max() iterable argument is empty") := rfl

theorem yearWeeks_ok (row : List (List (Gen (Int × Int)))) (cw c l : Int) (fw : Nat → Gen (Int × Int) → Py Str)
    (g : Nat → Gen (Int × Int) → Str) (hr : row ≠ [])
    (H : ∀ p ∈ row.zipIdx, ∀ wk ∈ p.1, fw p.2 wk = .ok (g p.2 wk)) :
    yearWeeks row cw c l fw = .ok (yearWeeksSpec row g cw c l) := by
  have he : row.isEmpty = false := by cases row <;> simp_all
  unfold yearWeeks yearWeeksSpec
  simp only [he, Bool.false_eq_true, ite_false]
  have : ∀ j ∈ List.range ((row.map List.length).foldr max 0),
      yearWeekLine row cw c l fw j =
      .ok (pyRstrip (formatstring (row.zipIdx.map (wkAt g j)) cw c) ++ nl l) := by
    intro j _
    unfold yearWeekLine
    rw [mapM_ok _ (wkAt g j) _ (by
      intro p hp
      unfold wkAt
      cases hj : p.1[j]? with
      | none => rfl
      | some wk => exact H p hp wk (mem_of_getElem? hj))]
    rfl
  rw [mapM_ok _ _ _ this]
  simp only [bind, Except.bind, pure, Except.pure]

theorem tcFormatyear_ok (S : TextM) (y w l c m : Int) (hy : ReprOk y) (hdr : Str)
    (rows : Gen (List (List (Gen (Int × Int))))) (nm : Int → Str) (fw : Gen (Int × Int) → Str)
    (hh : S.formatweekheader (max 2 w) = .ok hdr) (hr : S.yeardays2calendar y m = .ok rows)
    (hn : ∀ k, 1 ≤ k → k ≤ 12 → S.formatmonthname y k ((max 2 w + 1) * 7 - 1) false = .ok (nm k))
    (hw : ∀ row ∈ rows.items, row ≠ [] ∧ ∀ cal ∈ row, ∀ wk ∈ cal, S.formatweek wk (max 2 w) = .ok (fw wk)) :
    TC.formatyear S y w l c m = rows.close (yearLineSpec y ((max 2 w + 1) * 7 - 1) (max 2 c) m ++ nl (max 1 l) ++
      (rows.items.zipIdx.map (fun p => yearHeadSpec ((textMonthRow m p.2).map nm) (textMonthRow m p.2) hdr
        ((max 2 w + 1) * 7 - 1) (max 2 c) (max 1 l) ++
        yearWeeksSpec p.1 (fun _ wk => fw wk) ((max 2 w + 1) * 7 - 1) (max 2 c) (max 1 l))).flatten) := by
  have H : ∀ p ∈ rows.enum.items,
      TC.yearRow S y (max 2 w) ((max 2 w + 1) * 7 - 1) (max 2 c) (max 1 l) m hdr p =
      .ok (yearHeadSpec ((textMonthRow m p.2).map nm) (textMonthRow m p.2) hdr ((max 2 w + 1) * 7 - 1) (max 2 c) (max 1 l) ++
        yearWeeksSpec p.1 (fun _ wk => fw wk) ((max 2 w + 1) * 7 - 1) (max 2 c) (max 1 l)) := by
    intro p hp
    unfold TC.yearRow
    dsimp only
    have hrow : p.1 ∈ rows.items := mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hp)
    obtain ⟨hne, hwk⟩ := hw p.1 hrow
    rw [yearHead_ok _ nm _ hdr _ _ _ (fun k hk => hn k (textMonthRow_sub m p.2 k hk).1 (textMonthRow_sub m p.2 k hk).2)]
    rw [yearWeeks_ok p.1 _ _ _ _ (fun _ wk => fw wk) hne (fun q hq wk hwk' =>
      hwk q.1 (mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hq)) wk hwk')]
    rfl
  simp only [TC.formatyear, reprInt_ok' y hy, hh, hr, bind, Except.bind]
  rw [gen_mapM_ok rows.enum _ _ H]
  simp only [Gen.enum, Gen.close, yearLineSpec, yearDigits]
  cases rows.stop <;> simp [pure, Except.pure, List.append_assoc]

theorem mapM_mem {α β : Type} {f : α → Py β} {l : List α} {r : List β} (h : l.mapM f = .ok r) (b : β) (hb : b ∈ r) :
    ∃ a ∈ l, f a = .ok b := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hb
  obtain ⟨a, ha, hfa⟩ := mapM_get f l r h i b hi
  exact ⟨a, mem_of_getElem? ha, hfa⟩

theorem chunksGo_ne {α : Type} (k : Nat) (hk : 0 < k) : ∀ (f : Nat) (l : List α), ∀ c ∈ chunksGo k f l, c ≠ [] := by
  intro f
  induction f with
  | zero => intro l c hc; simp [chunksGo] at hc
  | succ f ih =>
    intro l c hc
    cases l with
    | nil => simp [chunksGo] at hc
    | cons x xs =>
      simp only [chunksGo, List.mem_cons] at hc
      rcases hc with rfl | hc
      · cases k with
        | zero => omega
        | succ k => simp
      · exact ih _ c hc

theorem chunksGo_mem {α : Type} (k : Nat) (hk : 0 < k) (l : List α) (c : List α) (hc : c ∈ chunks k l) (x : α)
    (hx : x ∈ c) : x ∈ l := by
  have : x ∈ (chunks k l).flatten := List.mem_flatten.mpr ⟨c, hc, hx⟩
  rwa [chunks_flatten k hk] at this

/-- Every row of `yeardays2calendar` has a month, and every day number in it is 0..31. -/
theorem yd2_facts (cal : Calendar) (y m : Int) (rows : List (List (List (List (Int × Int)))))
    (h : cal.yeardays2calendar y m = .ok rows) :
    ∀ row ∈ rows, row ≠ [] ∧ ∀ mo ∈ row, ∀ wk ∈ mo, ∀ p ∈ wk, 0 ≤ p.1 ∧ p.1 ≤ 31 := by
  unfold Calendar.yeardays2calendar at h
  obtain ⟨ms, hms⟩ := yeardays2_ok cal y
  rw [hms] at h
  simp only [bind, Except.bind, pyChunks] at h
  have hmo : ∀ mo ∈ ms, ∀ wk ∈ mo, ∀ p ∈ wk, 0 ≤ p.1 ∧ p.1 ≤ 31 := by
    intro mo hmo
    obtain ⟨k, -, hk⟩ := mapM_mem hms mo hmo
    exact md2_days cal y k mo hk
  by_cases h0 : m = 0
  · rw [if_pos h0] at h; cases h
  · rw [if_neg h0] at h
    by_cases hn : m < 0
    · rw [if_pos hn] at h; cases h; simp
    · rw [if_neg hn] at h
      cases h
      intro row hrow
      exact ⟨chunksGo_ne m.toNat (by omega) _ _ row hrow,
        fun mo hm => hmo mo (chunksGo_mem m.toNat (by omega) ms row hrow mo hm)⟩

theorem yearWeeksSpec_map {W V : Type} (row : List (List W)) (f : W → V) (g : Nat → V → Str) (cw c l : Int) :
    yearWeeksSpec (row.map (·.map f)) g cw c l = yearWeeksSpec row (fun k wk => g k (f wk)) cw c l := by
  unfold yearWeeksSpec
  simp only [List.map_map, Function.comp_def, List.length_map, List.zipIdx_map]
  congr 1
  apply List.map_congr_left
  intro j _
  congr 3
  apply List.map_congr_left
  intro p _
  simp only [wkAt, Prod.map, id, List.getElem?_map]
  cases p.1[j]? <;> rfl

/-- `formatyear(y, w, l, c, m)` clamps `w` to at least 2, `l` to at least 1 and `c` to at least 2,
with columns `cw = 7*(w+1)-1` wide: the year line comes first (a year of more than 4300 digits
raises `ValueError` before any method is called), then `self.formatweekheader(w)` and
`self.yeardays2calendar(y, m)`; each row `i` it yields holds the months
`range(m*i+1, min(m*(i+1)+1, 13))`, whose `self.formatmonthname(y, k, cw, False)` and the header
are lined up in `c`-spaced columns, followed by the week lines of `self.formatweek(week, w)`; an
empty row raises `ValueError`. `pryear` writes `self.formatyear(y, w, l, c, m)`. For a
`TextCalendar` the names are the month names centred in `cw`, the header is `headerText` and the
weeks are those of `yeardays2calendar`. -/
def TextFormatyearExact : Prop :=
  (∀ (S : TextM) (y w l c m : Int),
    (¬ReprOk y → TC.formatyear S y w l c m = .error (.valueError Fractions.limitToStrMsg)) ∧
    (ReprOk y → ∀ e, S.formatweekheader (max 2 w) = .error e → TC.formatyear S y w l c m = .error e) ∧
    (ReprOk y → ∀ hdr e, S.formatweekheader (max 2 w) = .ok hdr → S.yeardays2calendar y m = .error e →
      TC.formatyear S y w l c m = .error e) ∧
    (ReprOk y → ∀ hdr rows (nm : Int → Str) (fw : Gen (Int × Int) → Str),
      S.formatweekheader (max 2 w) = .ok hdr → S.yeardays2calendar y m = .ok rows →
      (∀ k, 1 ≤ k → k ≤ 12 → S.formatmonthname y k ((max 2 w + 1) * 7 - 1) false = .ok (nm k)) →
      (∀ row ∈ rows.items, row ≠ [] ∧ ∀ cal ∈ row, ∀ wk ∈ cal, S.formatweek wk (max 2 w) = .ok (fw wk)) →
      TC.formatyear S y w l c m = rows.close (yearLineSpec y ((max 2 w + 1) * 7 - 1) (max 2 c) m ++ nl (max 1 l) ++
        (rows.items.zipIdx.map (fun p => yearHeadSpec ((textMonthRow m p.2).map nm) (textMonthRow m p.2) hdr
          ((max 2 w + 1) * 7 - 1) (max 2 c) (max 1 l) ++
          yearWeeksSpec p.1 (fun _ wk => fw wk) ((max 2 w + 1) * 7 - 1) (max 2 c) (max 1 l))).flatten)) ∧
    (ReprOk y → ∀ hdr rows rest (nm : Int → Str), S.formatweekheader (max 2 w) = .ok hdr →
      S.yeardays2calendar y m = .ok rows → rows.items = [] :: rest →
      (∀ k, 1 ≤ k → k ≤ 12 → S.formatmonthname y k ((max 2 w + 1) * 7 - 1) false = .ok (nm k)) →
      TC.formatyear S y w l c m = .error (.valueError "max() iterable argument is empty")) ∧
    (ReprOk y → ∀ hdr rows row rest e, S.formatweekheader (max 2 w) = .ok hdr →
      S.yeardays2calendar y m = .ok rows → rows.items = row :: rest → 1 ≤ m →
      S.formatmonthname y 1 ((max 2 w + 1) * 7 - 1) false = .error e → TC.formatyear S y w l c m = .error e) ∧
    TC.pryear S y w l c m = S.formatyear y w l c m) ∧
  (∀ (N : Names) (cal : Calendar) (y w l c m : Int), N.WellFormed →
    (textCal N cal).formatyear = TC.formatyear (textCal N cal) ∧
    (ReprOk y → ∀ e, cal.yeardays2calendar y m = .error e → TC.formatyear (textCal N cal) y w l c m = .error e) ∧
    (ReprOk y → ∀ rows, cal.yeardays2calendar y m = .ok rows →
      TC.formatyear (textCal N cal) y w l c m = .ok (yearLineSpec y ((max 2 w + 1) * 7 - 1) (max 2 c) m ++ nl (max 1 l) ++
        (rows.zipIdx.map (fun p => yearHeadSpec ((textMonthRow m p.2).map (fun k => center (monthText N k) ((max 2 w + 1) * 7 - 1)))
          (textMonthRow m p.2) (headerText N cal (max 2 w)) ((max 2 w + 1) * 7 - 1) (max 2 c) (max 1 l) ++
          yearWeeksSpec p.1 (fun _ wk => weekText wk (max 2 w)) ((max 2 w + 1) * 7 - 1) (max 2 c) (max 1 l))).flatten) ∧
      TC.pryear (textCal N cal) y w l c m = TC.formatyear (textCal N cal) y w l c m))

theorem textMonthRow_zero (m : Int) (hm : 1 ≤ m) : textMonthRow m ((0 : Nat) : Int) = 1 :: rangeI 2 (min (m + 1) 13) := by
  unfold textMonthRow rangeI
  have e : (min (m * (((0 : Nat) : Int) + 1) + 1) 13 - (m * ((0 : Nat) : Int) + 1)).toNat =
      (min (m + 1) 13 - 2).toNat + 1 := by simp; omega
  rw [e, List.range_succ_eq_map]
  simp only [List.map_cons, List.map_map, Function.comp_def]
  congr 1
  · simp
  · apply List.map_congr_left
    intro i _
    simp
    omega

theorem textFormatyearExact_proven : TextFormatyearExact := by
  refine ⟨fun S y w l c m => ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl⟩, fun N cal y w l c m hN => ⟨rfl, ?_, ?_⟩⟩
  · intro hy
    simp only [TC.formatyear, reprInt_err y hy, bind, Except.bind]
  · intro hy e h
    simp only [TC.formatyear, reprInt_ok' y hy, h, bind, Except.bind]
  · intro hy hdr e hh h
    simp only [TC.formatyear, reprInt_ok' y hy, hh, h, bind, Except.bind]
  · intro hy hdr rows nm fw hh hr hn hw
    exact tcFormatyear_ok S y w l c m hy hdr rows nm fw hh hr hn hw
  · intro hy hdr rows rest nm hh hr hrows hn
    have H : FirstErr (TC.yearRow S y (max 2 w) ((max 2 w + 1) * 7 - 1) (max 2 c) (max 1 l) m hdr) rows.enum.items (.valueError "max() iterable argument is empty") := by
      refine ⟨[], ([], 0), rest.zipIdx 1, ?_, by simp, ?_⟩
      · simp only [Gen.enum, hrows, List.zipIdx_cons, List.nil_append]
      · unfold TC.yearRow
        dsimp only
        rw [yearHead_ok _ nm _ hdr _ _ _ (fun k hk => hn k (textMonthRow_sub m 0 k hk).1 (textMonthRow_sub m 0 k hk).2)]
        rfl
    simp only [TC.formatyear, reprInt_ok' y hy, hh, hr, bind, Except.bind, gen_mapM_err _ _ _ H]
  · intro hy hdr rows row rest e hh hr hrows hm he
    have H : FirstErr (TC.yearRow S y (max 2 w) ((max 2 w + 1) * 7 - 1) (max 2 c) (max 1 l) m hdr) rows.enum.items e := by
      refine ⟨[], (row, 0), rest.zipIdx 1, ?_, by simp, ?_⟩
      · simp only [Gen.enum, hrows, List.zipIdx_cons, List.nil_append]
      · simp only [TC.yearRow, textMonthRow_zero m hm, yearHead, List.mapM_cons, he, bind, Except.bind]
    simp only [TC.formatyear, reprInt_ok' y hy, hh, hr, bind, Except.bind, gen_mapM_err _ _ _ H]
  · intro hy e he
    have hh : (textCal N cal).formatweekheader (max 2 w) = .ok (headerText N cal (max 2 w)) := textHeader_ok N cal (max 2 w) hN
    have hr : (textCal N cal).yeardays2calendar y m = .error e := by
      show calYeardays2 cal y m = _
      simp only [calYeardays2, he, Except.map]
    simp only [TC.formatyear, reprInt_ok' y hy, hh, hr, bind, Except.bind]
  · intro hy rows hrows
    have hf := yd2_facts cal y m rows hrows
    have hr : (textCal N cal).yeardays2calendar y m = .ok (Gen.ofList (rows.map (·.map (·.map Gen.ofList)))) := by
      show calYeardays2 cal y m = _
      simp only [calYeardays2, hrows, Except.map]
    have hn : ∀ k, 1 ≤ k → k ≤ 12 → (textCal N cal).formatmonthname y k ((max 2 w + 1) * 7 - 1) false =
        .ok (center (monthText N k) ((max 2 w + 1) * 7 - 1)) :=
      fun k h1 h2 => ((textFormatmonthnameExact_proven N cal y k _ hN).2.2 ⟨h1, h2⟩).1
    have hw : ∀ row ∈ (Gen.ofList (rows.map (·.map (·.map Gen.ofList)))).items, row ≠ [] ∧ ∀ mo ∈ row, ∀ wk ∈ mo,
        (textCal N cal).formatweek wk (max 2 w) = .ok (join [' '] (wk.items.map (fun p => cellText p.1 (max 2 w)))) := by
      intro row hrow
      simp only [Gen.ofList, List.mem_map] at hrow
      obtain ⟨row', hrow', rfl⟩ := hrow
      refine ⟨by simpa using (hf row' hrow').1, ?_⟩
      intro mo hmo wk hwk
      simp only [List.mem_map] at hmo
      obtain ⟨mo', hmo', rfl⟩ := hmo
      simp only [List.mem_map] at hwk
      obtain ⟨wk', hwk', rfl⟩ := hwk
      exact tcFormatweek_concrete N cal wk' (max 2 w) (fun p hp =>
        reprOk_of_bounds _ ((hf row' hrow').2 mo' hmo' wk' hwk' p hp).1 ((hf row' hrow').2 mo' hmo' wk' hwk' p hp).2)
    have r := tcFormatyear_ok (textCal N cal) y w l c m hy _ _ _ _ (textHeader_ok N cal (max 2 w) hN) hr hn hw
    refine ⟨?_, rfl⟩
    rw [r]
    simp only [Gen.close, Gen.ofList, List.zipIdx_map, List.map_map, Function.comp_def, Prod.map, id]
    simp only [yearWeeksSpec_map, weekText, Gen.ofList]

end PyLean.CoreLibs.CalStat
