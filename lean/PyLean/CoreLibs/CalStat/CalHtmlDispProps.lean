import PyLean.CoreLibs.CalStat.CalTextProps

/-!
The exact text of `formatstring`/`format` (Lib/calendar.py:854-862) and of `HTMLCalendar`
(Lib/calendar.py:469-617): for any record of methods (dispatch through `type(self)`) and any
values of the CSS class attributes, and for an `HTMLCalendar` itself.
-/

namespace PyLean.CoreLibs.CalStat

open PyLean PyLean.Datetime

/-! ## `formatstring` and `format`, Lib/calendar.py:854-862 -/

theorem strTimes_space (n : Int) : strTimes [' '] n = spaces n.toNat := by
  unfold strTimes spaces
  induction n.toNat with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih]

/-- `formatstring(cols, colwidth, spacing)` is each column `str.center`ed in `colwidth`, joined by
`spacing` blanks (none for `spacing <= 0`); `format` prints that and a newline. An exception from
iterating `cols` propagates. -/
def FormatstringExact : Prop :=
  ∀ (cols : Gen Str) (colwidth spacing : Int),
    formatstringG cols colwidth spacing =
      cols.close (join (spaces spacing.toNat) (cols.items.map (fun c => center c colwidth))) ∧
    formatG cols colwidth spacing =
      cols.close (join (spaces spacing.toNat) (cols.items.map (fun c => center c colwidth)) ++ ['\n']) ∧
    formatstringG (Gen.ofList cols.items) colwidth spacing = .ok (formatstring cols.items colwidth spacing)

theorem formatstringExact_proven : FormatstringExact := by
  intro cols cw sp
  have h : formatstringG cols cw sp = cols.close (join (spaces sp.toNat) (cols.items.map (fun c => center c cw))) := by
    simp only [formatstringG, strTimes_space, bind, Except.bind]
    rw [gen_mapM_ok cols (fun c => (pure (center c cw) : Py Str)) (fun c => center c cw) (fun _ _ => rfl)]
    simp only [Gen.close]
    cases cols.stop <;> rfl
  refine ⟨h, ?_, ?_⟩
  · simp only [formatG, h, Gen.close, bind, Except.bind]
    cases cols.stop <;> rfl
  · simp only [formatstringG, formatstring, bind, Except.bind]
    rw [gen_mapM_ok (Gen.ofList cols.items) (fun c => (pure (center c cw) : Py Str)) (fun c => center c cw) (fun _ _ => rfl)]
    rfl

/-! ## Spec text of `HTMLCalendar` -/

/-- A day cell: the `noday` class and `&nbsp;` for 0, otherwise the class of the weekday and
`str(day)`. -/
def htmlDayCell (A : HtmlAttrs) (p : Int × Int) : Str :=
  if p.1 = 0 then lit "<td class=\"" ++ A.cssclassNoday ++ lit "\">&nbsp;</td>"
  else lit "<td class=\"" ++ A.cssclasses.getD p.2.toNat [] ++ lit "\">" ++ yearDigits p.1 ++ lit "</td>"

def htmlWeekRow (A : HtmlAttrs) (wk : List (Int × Int)) : Str :=
  lit "<tr>" ++ (wk.map (htmlDayCell A)).flatten ++ lit "</tr>"

def htmlHeadCell (N : Names) (A : HtmlAttrs) (i : Int) : Str :=
  lit "<th class=\"" ++ A.cssclassesWeekdayHead.getD i.toNat [] ++ lit "\">" ++ N.dayAbbr.getD i.toNat [] ++ lit "</th>"

def htmlHead (N : Names) (A : HtmlAttrs) (cal : Calendar) : Str :=
  lit "<tr>" ++ (cal.iterweekdays.map (htmlHeadCell N A)).flatten ++ lit "</tr>"

def htmlMonthName (N : Names) (A : HtmlAttrs) (y m : Int) (withyear : Bool) : Str :=
  lit "<tr><th colspan=\"7\" class=\"" ++ A.cssclassMonthHead ++ lit "\">" ++
    (if withyear then monthText N m ++ [' '] ++ yearDigits y else monthText N m) ++ lit "</th></tr>"

/-- The month table: the table tag, the name row, the header row and one row per week, each on a
line of its own, then the closing tag and a newline. -/
def htmlMonthSpec (cls name head : Str) (rows : List Str) : Str :=
  lit "<table class=\"" ++ cls ++ lit "\">" ++ ['\n'] ++ name ++ ['\n'] ++ head ++ ['\n'] ++
    (rows.map (· ++ ['\n'])).flatten ++ lit "</table>" ++ ['\n']

/-- The year table: the heading spanning `width` columns, then rows of
`range(i, min(i+width, 13))` for `i` in `range(1, 13, width)`, one cell per month. -/
def htmlYearSpec (cls headCls : Str) (width y : Int) (t : Int → Str) : Str :=
  lit "<table class=\"" ++ cls ++ lit "\">" ++ ['\n'] ++ lit "<tr><th colspan=\"" ++ yearDigits width ++
    lit "\" class=\"" ++ headCls ++ lit "\">" ++ yearDigits y ++ lit "</th></tr>" ++
    ((rangeStep 1 13 width).map (fun i => lit "<tr>" ++
      ((rangeI i (min (i + width) 13)).map (fun m => lit "<td>" ++ t m ++ lit "</td>")).flatten ++ lit "</tr>")).flatten ++
    lit "</table>"

/-- The class tables hold a class for each of the seven weekdays. -/
def HtmlAttrs.WellFormed (A : HtmlAttrs) : Prop := 7 ≤ A.cssclasses.length ∧ 7 ≤ A.cssclassesWeekdayHead.length

theorem htmlDefaults_wf : htmlDefaults.WellFormed := by
  unfold HtmlAttrs.WellFormed htmlDefaults cssclasses; decide

theorem pyIndex_getD (l : List Str) (k : Int) (h0 : 0 ≤ k) (h1 : k < l.length) :
    pyIndex l k = .ok (l.getD k.toNat []) := by
  obtain ⟨n, rfl⟩ : ∃ n : Nat, k = n := ⟨k.toNat, by omega⟩
  rw [pyIndex_nat l n (by omega)]
  simp [List.getD_eq_getElem?_getD, show n < l.length by omega]

theorem md2_wd (cal : Calendar) (y m : Int) (weeks : List (List (Int × Int)))
    (h : cal.monthdays2calendar y m = .ok weeks) : ∀ wk ∈ weeks, ∀ p ∈ wk, 0 ≤ p.2 ∧ p.2 ≤ 6 := by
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
  obtain ⟨⟨k, x⟩, -, rfl⟩ := hp'
  simp only
  omega

/-! ## `HTMLCalendar.formatday`, Lib/calendar.py:495-503 -/

/-- `formatday(0, wd)` is the `cssclass_noday` cell whatever `wd`; any other day is a cell with class
`cssclasses[weekday]` (an `IndexError` first when that fails) and `str(day)` (a `ValueError` past
4300 digits), for any values of the class attributes. An `HTMLCalendar` finds this body as
`self.formatday`, with the attributes of Lib/calendar.py:474-493. -/
def HtmlFormatdayExact : Prop :=
  ∀ (N : Names) (A : HtmlAttrs) (cal : Calendar) (lookup : Str → Py (Char → Option (List Nat))) (day wd : Int),
    (htmlCal N A cal lookup).formatday = HC.formatday A ∧
    HC.formatday A 0 wd = .ok (lit "<td class=\"" ++ A.cssclassNoday ++ lit "\">&nbsp;</td>") ∧
    (day ≠ 0 → ∀ cls, pyIndex A.cssclasses wd = .ok cls → ReprOk day →
      HC.formatday A day wd = .ok (lit "<td class=\"" ++ cls ++ lit "\">" ++ yearDigits day ++ lit "</td>")) ∧
    (day ≠ 0 → ∀ e, pyIndex A.cssclasses wd = .error e → HC.formatday A day wd = .error e) ∧
    (day ≠ 0 → ∀ cls, pyIndex A.cssclasses wd = .ok cls → ¬ReprOk day →
      HC.formatday A day wd = .error (.valueError Fractions.limitToStrMsg)) ∧
    (A = htmlDefaults → day ≠ 0 → ReprOk day → 0 ≤ wd → wd < 7 →
      HC.formatday A day wd = .ok (lit "<td class=\"" ++
        (["mon", "tue", "wed", "thu", "fri", "sat", "sun"].map String.toList).getD wd.toNat [] ++ lit "\">" ++
        yearDigits day ++ lit "</td>")) ∧
    htmlDefaults = ⟨["mon", "tue", "wed", "thu", "fri", "sat", "sun"].map String.toList,
      ["mon", "tue", "wed", "thu", "fri", "sat", "sun"].map String.toList, lit "noday", lit "month", lit "month",
      lit "year", lit "year"⟩

theorem hcFormatday_ok (A : HtmlAttrs) (hA : A.WellFormed) (p : Int × Int) (hd : ReprOk p.1) (h0 : 0 ≤ p.2) (h6 : p.2 ≤ 6) :
    HC.formatday A p.1 p.2 = .ok (htmlDayCell A p) := by
  unfold HC.formatday htmlDayCell
  by_cases hz : p.1 = 0
  · simp [hz, pure, Except.pure]
  · simp only [hz, ite_false, pyIndex_getD A.cssclasses p.2 h0 (by have := hA.1; omega), reprInt_ok' p.1 hd,
      bind, Except.bind, pure, Except.pure, yearDigits]

theorem htmlFormatdayExact_proven : HtmlFormatdayExact := by
  intro N A cal lookup day wd
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, rfl⟩
  · intro h0 cls hc hd
    simp only [HC.formatday, h0, ite_false, hc, reprInt_ok' day hd, bind, Except.bind, pure, Except.pure, yearDigits]
  · intro h0 e he
    simp only [HC.formatday, h0, ite_false, he, bind, Except.bind]
  · intro h0 cls hc hd
    simp only [HC.formatday, h0, ite_false, hc, reprInt_err day hd, bind, Except.bind]
  · intro hA h0 hd hw0 hw7
    subst hA
    have := hcFormatday_ok htmlDefaults htmlDefaults_wf (day, wd) hd hw0 (by omega)
    simp only [htmlDayCell, h0, ite_false] at this
    exact this

/-! ## `HTMLCalendar.formatweek`, Lib/calendar.py:505-510 -/

/-- `formatweek` calls `self.formatday(d, wd)` on each `(d, wd)` of the week in order and is the
cells in a `<tr>` row; the first exception, or the iterator's, propagates. For an `HTMLCalendar`
whose class tables have seven entries, a week of weekdays 0..6 is the row of `htmlDayCell`s. -/
def HtmlFormatweekExact : Prop :=
  (∀ (S : HtmlM) (week : Gen (Int × Int)),
    (∀ g : Int × Int → Str, (∀ p ∈ week.items, S.formatday p.1 p.2 = .ok (g p)) →
      HC.formatweek S week = week.close (lit "<tr>" ++ (week.items.map g).flatten ++ lit "</tr>")) ∧
    (∀ e, FirstErr (fun p => S.formatday p.1 p.2) week.items e → HC.formatweek S week = .error e)) ∧
  (∀ (N : Names) (A : HtmlAttrs) (cal : Calendar) (lookup : Str → Py (Char → Option (List Nat))) (week : Gen (Int × Int)),
    A.WellFormed →
    (htmlCal N A cal lookup).formatweek = HC.formatweek (htmlCal N A cal lookup) ∧
    ((∀ p ∈ week.items, ReprOk p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 6) →
      HC.formatweek (htmlCal N A cal lookup) week = week.close (htmlWeekRow A week.items)))

theorem hcFormatweek_ok (S : HtmlM) (week : Gen (Int × Int)) (g : Int × Int → Str)
    (H : ∀ p ∈ week.items, S.formatday p.1 p.2 = .ok (g p)) :
    HC.formatweek S week = week.close (lit "<tr>" ++ (week.items.map g).flatten ++ lit "</tr>") := by
  simp only [HC.formatweek, gen_mapM_ok week _ g H, Gen.close]
  cases week.stop <;> rfl

theorem htmlFormatweekExact_proven : HtmlFormatweekExact := by
  refine ⟨fun S week => ⟨hcFormatweek_ok S week, ?_⟩, fun N A cal lookup week hA => ⟨rfl, ?_⟩⟩
  · intro e H
    simp only [HC.formatweek, gen_mapM_err week _ e H, bind, Except.bind]
  · intro H
    rw [hcFormatweek_ok _ week (htmlDayCell A) (fun p hp => hcFormatday_ok A hA p (H p hp).1 (H p hp).2.1 (H p hp).2.2)]
    rfl

/-! ## `HTMLCalendar.formatweekday` and `formatweekheader`, Lib/calendar.py:512-523 -/

/-- `formatweekday(day)` is a `<th>` with class `cssclasses_weekday_head[day]` and the text
`day_abbr[day]`, in that order of lookup; `formatweekheader` calls `self.iterweekdays()` and
`self.formatweekday(i)` for each `i` and puts the cells in a `<tr>` row. For an `HTMLCalendar` the
header is the abbreviations from the first weekday on. -/
def HtmlWeekdayExact : Prop :=
  (∀ (N : Names) (A : HtmlAttrs) (day : Int),
    (∀ e, pyIndex A.cssclassesWeekdayHead day = .error e → HC.formatweekday N A day = .error e) ∧
    (∀ cls e, pyIndex A.cssclassesWeekdayHead day = .ok cls → localizedGet N.dayAbbr day = .error e →
      HC.formatweekday N A day = .error e) ∧
    (∀ cls abbr, pyIndex A.cssclassesWeekdayHead day = .ok cls → localizedGet N.dayAbbr day = .ok abbr →
      HC.formatweekday N A day = .ok (lit "<th class=\"" ++ cls ++ lit "\">" ++ abbr ++ lit "</th>")) ∧
    (N.WellFormed → A.WellFormed → 0 ≤ day → day ≤ 6 → HC.formatweekday N A day = .ok (htmlHeadCell N A day))) ∧
  (∀ (S : HtmlM),
    (∀ e, S.iterweekdays = .error e → HC.formatweekheader S = .error e) ∧
    (∀ it, S.iterweekdays = .ok it →
      (∀ g : Int → Str, (∀ i ∈ it.items, S.formatweekday i = .ok (g i)) →
        HC.formatweekheader S = it.close (lit "<tr>" ++ (it.items.map g).flatten ++ lit "</tr>")) ∧
      (∀ e, FirstErr S.formatweekday it.items e → HC.formatweekheader S = .error e))) ∧
  (∀ (N : Names) (A : HtmlAttrs) (cal : Calendar) (lookup : Str → Py (Char → Option (List Nat))),
    N.WellFormed → A.WellFormed →
    (htmlCal N A cal lookup).formatweekday = HC.formatweekday N A ∧
    (htmlCal N A cal lookup).formatweekheader = HC.formatweekheader (htmlCal N A cal lookup) ∧
    HC.formatweekheader (htmlCal N A cal lookup) = .ok (htmlHead N A cal))

theorem hcFormatweekday_ok (N : Names) (A : HtmlAttrs) (hN : N.WellFormed) (hA : A.WellFormed) (day : Int)
    (h0 : 0 ≤ day) (h6 : day ≤ 6) : HC.formatweekday N A day = .ok (htmlHeadCell N A day) := by
  simp only [HC.formatweekday, localizedGet, pyIndex_getD A.cssclassesWeekdayHead day h0 (by have := hA.2; omega),
    pyIndex_getD N.dayAbbr day h0 (by rw [hN.2.1]; omega), bind, Except.bind, pure, Except.pure, htmlHeadCell]

theorem hcFormatweekheader_ok (S : HtmlM) (it : Gen Int) (h : S.iterweekdays = .ok it) (g : Int → Str)
    (H : ∀ i ∈ it.items, S.formatweekday i = .ok (g i)) :
    HC.formatweekheader S = it.close (lit "<tr>" ++ (it.items.map g).flatten ++ lit "</tr>") := by
  simp only [HC.formatweekheader, h, bind, Except.bind, gen_mapM_ok it _ g H, Gen.close]
  cases it.stop <;> rfl

theorem htmlHead_ok (N : Names) (A : HtmlAttrs) (cal : Calendar) (lookup : Str → Py (Char → Option (List Nat)))
    (hN : N.WellFormed) (hA : A.WellFormed) :
    HC.formatweekheader (htmlCal N A cal lookup) = .ok (htmlHead N A cal) := by
  rw [hcFormatweekheader_ok _ (Gen.ofList cal.iterweekdays) rfl (htmlHeadCell N A)
    (fun i hi => hcFormatweekday_ok N A hN hA i (iterweekdays_mem cal i hi).1 (iterweekdays_mem cal i hi).2)]
  rfl

theorem htmlWeekdayExact_proven : HtmlWeekdayExact := by
  refine ⟨fun N A day => ⟨?_, ?_, ?_, fun hN hA h0 h6 => hcFormatweekday_ok N A hN hA day h0 h6⟩,
    fun S => ⟨?_, ?_⟩, fun N A cal lookup hN hA => ⟨rfl, rfl, htmlHead_ok N A cal lookup hN hA⟩⟩
  · intro e h
    simp only [HC.formatweekday, h, bind, Except.bind]
  · intro cls e h1 h2
    simp only [HC.formatweekday, h1, h2, bind, Except.bind]
  · intro cls abbr h1 h2
    simp only [HC.formatweekday, h1, h2, bind, Except.bind, pure, Except.pure]
  · intro e h
    simp only [HC.formatweekheader, h, bind, Except.bind]
  · intro it h
    refine ⟨hcFormatweekheader_ok S it h, ?_⟩
    intro e H
    simp only [HC.formatweekheader, h, bind, Except.bind, gen_mapM_err it _ e H]

/-! ## `HTMLCalendar.formatmonthname`, Lib/calendar.py:525-534 -/

/-- `formatmonthname` validates the month first, then is the month heading row (class
`cssclass_month_head`, spanning seven columns) holding `standalone_month_name[month]`, followed by
`' '` and `str(year)` when `withyear`. -/
def HtmlFormatmonthnameExact : Prop :=
  ∀ (N : Names) (A : HtmlAttrs) (cal : Calendar) (lookup : Str → Py (Char → Option (List Nat))) (y m : Int),
    N.WellFormed →
    (htmlCal N A cal lookup).formatmonthname = HC.formatmonthname N A ∧
    (¬(1 ≤ m ∧ m ≤ 12) → ∀ wy, HC.formatmonthname N A y m wy = .error (illegalMonth m)) ∧
    ((1 ≤ m ∧ m ≤ 12) →
      HC.formatmonthname N A y m false = .ok (htmlMonthName N A y m false) ∧
      (ReprOk y → HC.formatmonthname N A y m true = .ok (htmlMonthName N A y m true)) ∧
      (¬ReprOk y → HC.formatmonthname N A y m true = .error (.valueError Fractions.limitToStrMsg)))

theorem htmlFormatmonthnameExact_proven : HtmlFormatmonthnameExact := by
  intro N A cal lookup y m hN
  refine ⟨rfl, ?_, ?_⟩
  · intro hm wy
    simp only [HC.formatmonthname, validateMonth_err m hm, bind, Except.bind]
  · intro hm
    have hi := pyIndex_month N hN m hm
    refine ⟨?_, ?_, ?_⟩
    · simp only [HC.formatmonthname, localizedGet, validateMonth_ok m hm, hi, bind, Except.bind, pure, Except.pure,
        Bool.false_eq_true, ite_false, htmlMonthName, monthText]
    · intro hy
      simp only [HC.formatmonthname, localizedGet, validateMonth_ok m hm, hi, reprInt_ok' y hy, bind, Except.bind,
        pure, Except.pure, ite_true, htmlMonthName, monthText, yearDigits]
    · intro hy
      simp only [HC.formatmonthname, localizedGet, validateMonth_ok m hm, hi, reprInt_err y hy, bind, Except.bind,
        pure, Except.pure, ite_true]

/-! ## `HTMLCalendar.formatmonth`, Lib/calendar.py:536-553 -/

theorem hcFormatmonth_ok (S : HtmlM) (y m : Int) (wy : Bool) (a b : Str) (ws : Gen (Gen (Int × Int)))
    (g : Gen (Int × Int) → Str) (ha : S.formatmonthname y m wy = .ok a) (hb : S.formatweekheader = .ok b)
    (hws : S.monthdays2calendar y m = .ok ws) (H : ∀ wk ∈ ws.items, S.formatweek wk = .ok (g wk)) :
    HC.formatmonth S y m wy = ws.close (htmlMonthSpec S.attrs.cssclassMonth a b (ws.items.map g)) := by
  simp only [HC.formatmonth, ha, hb, hws, bind, Except.bind, gen_mapM_ok ws _ g H, Gen.close]
  cases ws.stop <;> simp [htmlMonthSpec, pure, Except.pure, List.map_map, Function.comp_def, List.append_assoc]

/-- `formatmonth(y, m, withyear)` writes the table tag with class `cssclass_month`, then calls
`self.formatmonthname(y, m, withyear=withyear)`, `self.formatweekheader()`,
`self.monthdays2calendar(y, m)` and `self.formatweek(week)` for each week, each result on a line of
its own; the first exception propagates. For an `HTMLCalendar` the rows are the weeks of
`monthdays2calendar`. -/
def HtmlFormatmonthExact : Prop :=
  (∀ (S : HtmlM) (y m : Int) (wy : Bool),
    (∀ e, S.formatmonthname y m wy = .error e → HC.formatmonth S y m wy = .error e) ∧
    (∀ a e, S.formatmonthname y m wy = .ok a → S.formatweekheader = .error e → HC.formatmonth S y m wy = .error e) ∧
    (∀ a b e, S.formatmonthname y m wy = .ok a → S.formatweekheader = .ok b → S.monthdays2calendar y m = .error e →
      HC.formatmonth S y m wy = .error e) ∧
    (∀ a b ws, S.formatmonthname y m wy = .ok a → S.formatweekheader = .ok b → S.monthdays2calendar y m = .ok ws →
      (∀ g : Gen (Int × Int) → Str, (∀ wk ∈ ws.items, S.formatweek wk = .ok (g wk)) →
        HC.formatmonth S y m wy = ws.close (htmlMonthSpec S.attrs.cssclassMonth a b (ws.items.map g))) ∧
      (∀ e, FirstErr S.formatweek ws.items e → HC.formatmonth S y m wy = .error e))) ∧
  (∀ (N : Names) (A : HtmlAttrs) (cal : Calendar) (lookup : Str → Py (Char → Option (List Nat))) (y m : Int) (wy : Bool),
    N.WellFormed → A.WellFormed →
    (htmlCal N A cal lookup).formatmonth = HC.formatmonth (htmlCal N A cal lookup) ∧
    (¬(1 ≤ m ∧ m ≤ 12) → HC.formatmonth (htmlCal N A cal lookup) y m wy = .error (illegalMonth m)) ∧
    ((1 ≤ m ∧ m ≤ 12) → wy = true → ¬ReprOk y →
      HC.formatmonth (htmlCal N A cal lookup) y m wy = .error (.valueError Fractions.limitToStrMsg)) ∧
    ((1 ≤ m ∧ m ≤ 12) → (wy = true → ReprOk y) → ∀ weeks, cal.monthdays2calendar y m = .ok weeks →
      HC.formatmonth (htmlCal N A cal lookup) y m wy =
        .ok (htmlMonthSpec A.cssclassMonth (htmlMonthName N A y m wy) (htmlHead N A cal) (weeks.map (htmlWeekRow A)))))

theorem htmlMonth_concrete (N : Names) (A : HtmlAttrs) (cal : Calendar) (lookup : Str → Py (Char → Option (List Nat)))
    (y m : Int) (wy : Bool) (hN : N.WellFormed) (hA : A.WellFormed) (hm : 1 ≤ m ∧ m ≤ 12) (hy : wy = true → ReprOk y)
    (weeks : List (List (Int × Int))) (hweeks : cal.monthdays2calendar y m = .ok weeks) :
    HC.formatmonth (htmlCal N A cal lookup) y m wy =
      .ok (htmlMonthSpec A.cssclassMonth (htmlMonthName N A y m wy) (htmlHead N A cal) (weeks.map (htmlWeekRow A))) := by
  have hmn := (htmlFormatmonthnameExact_proven N A cal lookup y m hN).2.2 hm
  have ha : (htmlCal N A cal lookup).formatmonthname y m wy = .ok (htmlMonthName N A y m wy) := by
    cases wy
    · exact hmn.1
    · exact hmn.2.1 (hy rfl)
  have hws : (htmlCal N A cal lookup).monthdays2calendar y m = .ok (Gen.ofList (weeks.map Gen.ofList)) := by
    show calMonthdays2 cal y m = _
    unfold calMonthdays2
    rw [hweeks]
    rfl
  have hd := md2_days cal y m weeks hweeks
  have hwd := md2_wd cal y m weeks hweeks
  have H : ∀ wk ∈ (Gen.ofList (weeks.map Gen.ofList)).items, (htmlCal N A cal lookup).formatweek wk =
      .ok (htmlWeekRow A wk.items) := by
    intro wk hwk
    simp only [Gen.ofList, List.mem_map] at hwk
    obtain ⟨wk', hwk', rfl⟩ := hwk
    exact (htmlFormatweekExact_proven.2 N A cal lookup (Gen.ofList wk') hA).2 (fun p hp =>
      ⟨reprOk_of_bounds _ (hd wk' hwk' p hp).1 (hd wk' hwk' p hp).2, hwd wk' hwk' p hp⟩)
  rw [hcFormatmonth_ok _ y m wy _ _ _ _ ha (htmlHead_ok N A cal lookup hN hA) hws H]
  simp only [Gen.close, Gen.ofList, List.map_map, Function.comp_def]
  rfl

theorem htmlFormatmonthExact_proven : HtmlFormatmonthExact := by
  refine ⟨fun S y m wy => ⟨?_, ?_, ?_, ?_⟩, fun N A cal lookup y m wy hN hA => ⟨rfl, ?_, ?_, ?_⟩⟩
  · intro e h
    simp only [HC.formatmonth, h, bind, Except.bind]
  · intro a e ha h
    simp only [HC.formatmonth, ha, h, bind, Except.bind]
  · intro a b e ha hb h
    simp only [HC.formatmonth, ha, hb, h, bind, Except.bind]
  · intro a b ws ha hb hws
    refine ⟨fun g H => hcFormatmonth_ok S y m wy a b ws g ha hb hws H, ?_⟩
    intro e H
    simp only [HC.formatmonth, ha, hb, hws, bind, Except.bind, gen_mapM_err ws _ e H]
  · intro hm
    have h := (htmlFormatmonthnameExact_proven N A cal lookup y m hN).2.1 hm wy
    have h' : (htmlCal N A cal lookup).formatmonthname y m wy = .error (illegalMonth m) := h
    simp only [HC.formatmonth, h', bind, Except.bind]
  · intro hm hw hy
    subst hw
    have h := ((htmlFormatmonthnameExact_proven N A cal lookup y m hN).2.2 hm).2.2 hy
    have h' : (htmlCal N A cal lookup).formatmonthname y m true = .error (.valueError Fractions.limitToStrMsg) := h
    simp only [HC.formatmonth, h', bind, Except.bind]
  · intro hm hy weeks hweeks
    exact htmlMonth_concrete N A cal lookup y m wy hN hA hm hy weeks hweeks

/-! ## `HTMLCalendar.formatyear`, Lib/calendar.py:555-575 -/

theorem rangeStep_mem (w i : Int) (hw : 1 ≤ w) (h : i ∈ rangeStep 1 13 w) : 1 ≤ i ∧ i ≤ 12 := by
  unfold rangeStep at h
  simp only [List.mem_map, List.mem_range] at h
  obtain ⟨j, hj, rfl⟩ := h
  simp only [show (1 : Int) < 13 from by decide, ite_true] at hj
  have h1 : (j : Int) ≤ (13 - 1 - 1) / w := by omega
  have h2 : (j : Int) * w ≤ ((13 - 1 - 1) / w) * w := Int.mul_le_mul_of_nonneg_right h1 (by omega)
  have h3 : ((13 - 1 - 1) / w) * w ≤ 13 - 1 - 1 := Int.ediv_mul_le _ (by omega)
  have h4 : 0 ≤ (j : Int) * w := Int.mul_nonneg (by omega) (by omega)
  omega

theorem rangeI_mem (a b k : Int) (h : k ∈ rangeI a b) : a ≤ k ∧ k < b := by
  unfold rangeI at h
  simp only [List.mem_map, List.mem_range] at h
  obtain ⟨j, hj, rfl⟩ := h
  omega

theorem hcFormatyear_ok (S : HtmlM) (y width : Int) (hw : ReprOk (max width 1)) (hy : ReprOk y) (t : Int → Str)
    (H : ∀ m, 1 ≤ m → m ≤ 12 → S.formatmonth y m false = .ok (t m)) :
    HC.formatyear S y width = .ok (htmlYearSpec S.attrs.cssclassYear S.attrs.cssclassYearHead (max width 1) y t) := by
  have HR : ∀ i ∈ rangeStep 1 13 (max width 1), HC.yearRow S y (max width 1) i = .ok (lit "<tr>" ++
      ((rangeI i (min (i + max width 1) 13)).map (fun m => lit "<td>" ++ t m ++ lit "</td>")).flatten ++ lit "</tr>") := by
    intro i hi
    have hi' := rangeStep_mem _ i (by omega) hi
    unfold HC.yearRow
    rw [mapM_ok _ (fun m => lit "<td>" ++ t m ++ lit "</td>") _ (by
      intro m hm
      have := rangeI_mem _ _ m hm
      simp only [HC.yearCell, H m (by omega) (by omega), bind, Except.bind, pure, Except.pure])]
    rfl
  simp only [HC.formatyear, reprInt_ok' _ hw, reprInt_ok' y hy, bind, Except.bind, mapM_ok _ _ _ HR, pure, Except.pure,
    htmlYearSpec, yearDigits, List.append_assoc]

/-- `formatyear(y, width)` counts a `width` below 1 as 1; it is the year table (class
`cssclass_year`) whose heading spans `width` columns with class `cssclass_year_head`, then one row
per `i` in `range(1, 13, width)` of cells holding `self.formatmonth(y, m, withyear=False)` for `m`
in `range(i, min(i+width, 13))`; `str(width)` and `str(year)` come before any month and the first
failing month propagates. For an `HTMLCalendar` the cells are the month tables without the year. -/
def HtmlFormatyearExact : Prop :=
  (∀ (S : HtmlM) (y width : Int),
    (¬ReprOk (max width 1) → HC.formatyear S y width = .error (.valueError Fractions.limitToStrMsg)) ∧
    (ReprOk (max width 1) → ¬ReprOk y → HC.formatyear S y width = .error (.valueError Fractions.limitToStrMsg)) ∧
    (ReprOk (max width 1) → ReprOk y → ∀ t : Int → Str, (∀ m, 1 ≤ m → m ≤ 12 → S.formatmonth y m false = .ok (t m)) →
      HC.formatyear S y width = .ok (htmlYearSpec S.attrs.cssclassYear S.attrs.cssclassYearHead (max width 1) y t)) ∧
    (ReprOk (max width 1) → ReprOk y → ∀ e, S.formatmonth y 1 false = .error e → HC.formatyear S y width = .error e)) ∧
  (∀ (N : Names) (A : HtmlAttrs) (cal : Calendar) (lookup : Str → Py (Char → Option (List Nat))) (y width : Int),
    N.WellFormed → A.WellFormed → ReprOk (max width 1) → ReprOk y →
    (htmlCal N A cal lookup).formatyear = HC.formatyear (htmlCal N A cal lookup) ∧
    ∀ wks : Int → List (List (Int × Int)), (∀ m, 1 ≤ m → m ≤ 12 → cal.monthdays2calendar y m = .ok (wks m)) →
      HC.formatyear (htmlCal N A cal lookup) y width = .ok (htmlYearSpec A.cssclassYear A.cssclassYearHead (max width 1) y
        (fun m => htmlMonthSpec A.cssclassMonth (htmlMonthName N A y m false) (htmlHead N A cal) ((wks m).map (htmlWeekRow A)))))

theorem htmlFormatyearExact_proven : HtmlFormatyearExact := by
  refine ⟨fun S y width => ⟨?_, ?_, hcFormatyear_ok S y width, ?_⟩, fun N A cal lookup y width hN hA hw hy => ⟨rfl, ?_⟩⟩
  · intro hw
    simp only [HC.formatyear, reprInt_err _ hw, bind, Except.bind]
  · intro hw hy
    simp only [HC.formatyear, reprInt_ok' _ hw, reprInt_err y hy, bind, Except.bind]
  · intro hw hy e he
    have h1 : rangeStep 1 13 (max width 1) = 1 :: (rangeStep 1 13 (max width 1)).tail := by
      unfold rangeStep
      dsimp only
      have : (if (1 : Int) < 13 then ((13 - 1 - 1) / max width 1 + 1).toNat else 0) =
          ((13 - 1 - 1) / max width 1).toNat + 1 := by
        simp only [show (1 : Int) < 13 from by decide, ite_true]
        have := Int.ediv_nonneg (show (0 : Int) ≤ 13 - 1 - 1 by decide) (show 0 ≤ max width 1 by omega)
        omega
      rw [this, List.range_succ_eq_map]
      simp
    have h2 : rangeI 1 (min (1 + max width 1) 13) = 1 :: (rangeI 1 (min (1 + max width 1) 13)).tail := by
      unfold rangeI
      have : (min (1 + max width 1) 13 - 1).toNat = (min (1 + max width 1) 13 - 2).toNat + 1 := by omega
      rw [this, List.range_succ_eq_map]
      simp
    have H : FirstErr (HC.yearRow S y (max width 1)) (rangeStep 1 13 (max width 1)) e := by
      refine ⟨[], 1, _, h1, by simp, ?_⟩
      unfold HC.yearRow
      rw [h2]
      simp only [List.mapM_cons, HC.yearCell, he, bind, Except.bind]
    simp only [HC.formatyear, reprInt_ok' _ hw, reprInt_ok' y hy, bind, Except.bind, mapM_firstErr H]
  · intro wks hwks
    exact hcFormatyear_ok _ y width hw hy _ (fun m h1 h12 =>
      htmlMonth_concrete N A cal lookup y m false hN hA ⟨h1, h12⟩ (fun h => by cases h) (wks m) (hwks m h1 h12))

/-! ## `HTMLCalendar._format_html_page`, `formatyearpage`, `formatmonthpage`, Lib/calendar.py:577-617 -/

/-- The page `_format_html_page` builds, one source line per piece (Lib/calendar.py:584-602). -/
def htmlPageSpec (y encoding : Str) (css : Option Str) (content : Str) : Str :=
  lit "<!DOCTYPE html>\n" ++ lit "<html lang=\"en\">\n" ++ lit "<head>\n" ++
  (lit "<meta charset=\"" ++ encoding ++ lit "\">\n") ++
  lit "<meta name=\"viewport\" content=\"width=device-width, initial-scale=1\">\n" ++
  (lit "<title>Calendar for " ++ y ++ lit "</title>\n") ++
  lit "<style>\n" ++ lit ":root { color-scheme: light dark; }\n" ++ lit "table.year { border: solid; }\n" ++
  lit "table.year > tbody > tr > td { border: solid; vertical-align: top; }\n" ++ lit "</style>\n" ++
  (match css with
   | some c => lit "<link rel=\"stylesheet\" href=\"" ++ c ++ lit "\">\n"
   | none => []) ++
  lit "</head>\n" ++ lit "<body>\n" ++ content ++ lit "</body>\n" ++ lit "</html>\n"

theorem htmlPageText_eq (y e : Str) (css : Option Str) (content : Str) :
    htmlPageText y e css content = htmlPageSpec y e css content := by
  cases css <;> simp only [htmlPageText, htmlPageHead, htmlPageSpec, List.append_assoc, List.nil_append]

/-- What `str.encode(codec, "xmlcharrefreplace")` gives for the text `s` in the codec `f` when every
reference it needs can be encoded: each character's bytes in `f`, and for a character `f` cannot
encode, the bytes `f` gives for the characters of `&#N;` (`N` its code point in decimal). For
`cp037` those are EBCDIC bytes, not ASCII. -/
def xmlSpec (f : Char → Option (List Nat)) (s : Str) : List Nat :=
  s.flatMap (fun ch => match f ch with
    | some b => b
    | none => (lit "&#" ++ Nat.toDigits 10 ch.toNat ++ [';']).flatMap (fun c => (f c).getD []))

/-- Every character of `s` that `f` cannot encode has a reference `&#N;` that `f` can encode. -/
def RefsEncodable (f : Char → Option (List Nat)) (s : Str) : Prop :=
  ∀ ch ∈ s, f ch = none → ∀ c ∈ lit "&#" ++ Nat.toDigits 10 ch.toNat ++ [';'], f c ≠ none

theorem flatten_map_eq_flatMap {α β : Type} (l : List α) (g : α → List β) : (l.map g).flatten = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [List.flatMap_cons, ih]

theorem xmlEncodeChar_ok (f : Char → Option (List Nat)) (ch : Char)
    (h : f ch = none → ∀ c ∈ lit "&#" ++ Nat.toDigits 10 ch.toNat ++ [';'], f c ≠ none) :
    xmlEncodeChar f ch = .ok (match f ch with
      | some b => b
      | none => (lit "&#" ++ Nat.toDigits 10 ch.toNat ++ [';']).flatMap (fun c => (f c).getD [])) := by
  unfold xmlEncodeChar
  cases hf : f ch with
  | some b => rfl
  | none =>
    have hm := mapM_ok (xmlRefByte f) (fun c => (f c).getD []) (xmlRefText ch) (by
      intro c hc
      have hne := h hf c hc
      cases hfc : f c with
      | none => exact absurd hfc hne
      | some b => simp [xmlRefByte, hfc])
    rw [hm]
    simp only [bind, Except.bind, pure, Except.pure, flatten_map_eq_flatMap, xmlRefText]

theorem xmlRefs_cases (f : Char → Option (List Nat)) (l : Str) :
    (∃ r, l.mapM (xmlRefByte f) = .ok r) ∨ l.mapM (xmlRefByte f) = .error xmlRefFail := by
  induction l with
  | nil => exact .inl ⟨[], rfl⟩
  | cons c cs ih =>
    simp only [List.mapM_cons]
    cases hfc : f c with
    | none => exact .inr (by simp [xmlRefByte, hfc, bind, Except.bind])
    | some b =>
      rcases ih with ⟨r, hr⟩ | hr
      · exact .inl ⟨b :: r, by simp [xmlRefByte, hfc, hr, bind, Except.bind, pure, Except.pure]⟩
      · exact .inr (by simp [xmlRefByte, hfc, hr, bind, Except.bind])

theorem xmlEncodeChar_cases (f : Char → Option (List Nat)) (ch : Char) :
    (∃ b, xmlEncodeChar f ch = .ok b) ∨ xmlEncodeChar f ch = .error xmlRefFail := by
  unfold xmlEncodeChar
  cases hf : f ch with
  | some b => exact .inl ⟨b, rfl⟩
  | none =>
    rcases xmlRefs_cases f (xmlRefText ch) with ⟨r, hr⟩ | hr
    · exact .inl ⟨r.flatten, by simp [hr, bind, Except.bind, pure, Except.pure]⟩
    · exact .inr (by simp [hr, bind, Except.bind])

theorem xmlEncodeChar_err (f : Char → Option (List Nat)) (ch : Char) (h0 : f ch = none)
    (h : ∃ c ∈ lit "&#" ++ Nat.toDigits 10 ch.toNat ++ [';'], f c = none) :
    xmlEncodeChar f ch = .error xmlRefFail := by
  obtain ⟨c, hc, hfc⟩ := h
  rcases xmlRefs_cases f (xmlRefText ch) with ⟨r, hr⟩ | hr
  · exfalso
    obtain ⟨e, he⟩ := mapM_error (xmlRefByte f) (xmlRefText ch) c hc ⟨xmlRefFail, by simp [xmlRefByte, hfc]⟩
    rw [he] at hr
    cases hr
  · unfold xmlEncodeChar
    simp [h0, hr, bind, Except.bind]

theorem xmlEncode_ok (f : Char → Option (List Nat)) (s : Str) (h : RefsEncodable f s) :
    xmlEncode f s = .ok (xmlSpec f s) := by
  unfold xmlEncode xmlSpec
  rw [mapM_ok _ _ s (fun ch hch => xmlEncodeChar_ok f ch (h ch hch))]
  simp only [bind, Except.bind, pure, Except.pure, flatten_map_eq_flatMap]

theorem xmlEncode_err (f : Char → Option (List Nat)) (s : Str)
    (h : ∃ ch ∈ s, f ch = none ∧ ∃ c ∈ lit "&#" ++ Nat.toDigits 10 ch.toNat ++ [';'], f c = none) :
    xmlEncode f s = .error xmlRefFail := by
  obtain ⟨ch, hch, h0, h1⟩ := h
  have : s.mapM (xmlEncodeChar f) = .error xmlRefFail := by
    induction s with
    | nil => simp at hch
    | cons a as ih =>
      simp only [List.mapM_cons]
      rcases List.mem_cons.mp hch with rfl | hm
      · rw [xmlEncodeChar_err f _ h0 h1]; rfl
      · rcases xmlEncodeChar_cases f a with ⟨b, hb⟩ | hb
        · rw [hb, ih hm]; rfl
        · rw [hb]; rfl
  unfold xmlEncode
  rw [this]
  rfl

/-- `_format_html_page(y, content, css, encoding)`: `None` means `'utf-8'`; `str(y)` is formatted
into the title (a `ValueError` past 4300 digits) before the codec is looked up (a `LookupError`
for an unknown name); the page is `htmlPageSpec`, with the stylesheet line exactly when `css` is
not `None`, encoded with `xmlcharrefreplace` in that codec: a character the codec cannot encode
becomes `&#N;` encoded by the same codec (`xmlSpec`; EBCDIC bytes for `cp037`), and the
`UnicodeEncodeError` when the codec cannot encode that reference either. The codec is any
stateless one (a byte-order mark, as `utf-16` writes, is out of scope). `formatyearpage(y, width,
css, encoding)` and `formatmonthpage(y, m, css=, encoding=)` call `self.formatyear(y, width)` or
`self.formatmonth(y, m)` (with the year) and pass the result to `self._format_html_page`. For an
`HTMLCalendar` the content is the year or month table. -/
def HtmlPageExact2 : Prop :=
  (∀ (lookup : Str → Py (Char → Option (List Nat))) (y : Int) (content : Str) (css enc : Option Str),
    (¬ReprOk y → HC.formatHtmlPage lookup y content css enc = .error (.valueError Fractions.limitToStrMsg)) ∧
    (ReprOk y → ∀ x, lookup (enc.getD (lit "utf-8")) = .error x → HC.formatHtmlPage lookup y content css enc = .error x) ∧
    (ReprOk y → ∀ f, lookup (enc.getD (lit "utf-8")) = .ok f →
      (RefsEncodable f (htmlPageSpec (yearDigits y) (enc.getD (lit "utf-8")) css content) →
        HC.formatHtmlPage lookup y content css enc =
          .ok (xmlSpec f (htmlPageSpec (yearDigits y) (enc.getD (lit "utf-8")) css content))) ∧
      ((∃ ch ∈ htmlPageSpec (yearDigits y) (enc.getD (lit "utf-8")) css content, f ch = none ∧
          ∃ c ∈ lit "&#" ++ Nat.toDigits 10 ch.toNat ++ [';'], f c = none) →
        HC.formatHtmlPage lookup y content css enc = .error (.named "UnicodeEncodeError" "~character maps to <undefined>")))) ∧
  (∀ (S : HtmlM) (y m width : Int) (css enc : Option Str),
    (∀ e, S.formatyear y width = .error e → HC.formatyearpage S y width css enc = .error e) ∧
    (∀ t, S.formatyear y width = .ok t → HC.formatyearpage S y width css enc = S.formatHtmlPage y t css enc) ∧
    (∀ e, S.formatmonth y m true = .error e → HC.formatmonthpage S y m css enc = .error e) ∧
    (∀ t, S.formatmonth y m true = .ok t → HC.formatmonthpage S y m css enc = S.formatHtmlPage y t css enc)) ∧
  (∀ (N : Names) (A : HtmlAttrs) (cal : Calendar) (lookup : Str → Py (Char → Option (List Nat))) (y m width : Int)
    (css enc : Option Str) (f : Char → Option (List Nat)),
    N.WellFormed → A.WellFormed → ReprOk y → lookup (enc.getD (lit "utf-8")) = .ok f →
    (htmlCal N A cal lookup).formatHtmlPage = HC.formatHtmlPage lookup ∧
    (ReprOk (max width 1) → ∀ wks : Int → List (List (Int × Int)),
      (∀ k, 1 ≤ k → k ≤ 12 → cal.monthdays2calendar y k = .ok (wks k)) →
      let P := htmlPageSpec (yearDigits y) (enc.getD (lit "utf-8")) css
        (htmlYearSpec A.cssclassYear A.cssclassYearHead (max width 1) y
          (fun k => htmlMonthSpec A.cssclassMonth (htmlMonthName N A y k false) (htmlHead N A cal)
            ((wks k).map (htmlWeekRow A))))
      RefsEncodable f P → HC.formatyearpage (htmlCal N A cal lookup) y width css enc = .ok (xmlSpec f P)) ∧
    (∀ weeks, cal.monthdays2calendar y m = .ok weeks →
      let P := htmlPageSpec (yearDigits y) (enc.getD (lit "utf-8")) css
        (htmlMonthSpec A.cssclassMonth (htmlMonthName N A y m true) (htmlHead N A cal) (weeks.map (htmlWeekRow A)))
      RefsEncodable f P → HC.formatmonthpage (htmlCal N A cal lookup) y m css enc = .ok (xmlSpec f P)) ∧
    (¬(1 ≤ m ∧ m ≤ 12) → HC.formatmonthpage (htmlCal N A cal lookup) y m css enc = .error (illegalMonth m)))

theorem hcPage_ok (lookup : Str → Py (Char → Option (List Nat))) (y : Int) (content : Str) (css enc : Option Str)
    (hy : ReprOk y) (f : Char → Option (List Nat)) (hf : lookup (enc.getD (lit "utf-8")) = .ok f)
    (hr : RefsEncodable f (htmlPageSpec (yearDigits y) (enc.getD (lit "utf-8")) css content)) :
    HC.formatHtmlPage lookup y content css enc =
      .ok (xmlSpec f (htmlPageSpec (yearDigits y) (enc.getD (lit "utf-8")) css content)) := by
  simp only [HC.formatHtmlPage, reprInt_ok' y hy, hf, bind, Except.bind, htmlPageText_eq]
  exact xmlEncode_ok f _ hr

theorem hcPage_err (lookup : Str → Py (Char → Option (List Nat))) (y : Int) (content : Str) (css enc : Option Str)
    (hy : ReprOk y) (f : Char → Option (List Nat)) (hf : lookup (enc.getD (lit "utf-8")) = .ok f)
    (hr : ∃ ch ∈ htmlPageSpec (yearDigits y) (enc.getD (lit "utf-8")) css content, f ch = none ∧
          ∃ c ∈ lit "&#" ++ Nat.toDigits 10 ch.toNat ++ [';'], f c = none) :
    HC.formatHtmlPage lookup y content css enc = .error (.named "UnicodeEncodeError" "~character maps to <undefined>") := by
  simp only [HC.formatHtmlPage, reprInt_ok' y hy, hf, bind, Except.bind, htmlPageText_eq]
  exact xmlEncode_err f _ hr

theorem htmlPageExact2_proven : HtmlPageExact2 := by
  refine ⟨fun lookup y content css enc => ⟨?_, ?_, fun hy f hf => ⟨hcPage_ok lookup y content css enc hy f hf,
      hcPage_err lookup y content css enc hy f hf⟩⟩,
    fun S y m width css enc => ⟨?_, ?_, ?_, ?_⟩, fun N A cal lookup y m width css enc f hN hA hy hf => ⟨rfl, ?_, ?_, ?_⟩⟩
  · intro hy
    simp only [HC.formatHtmlPage, reprInt_err y hy, bind, Except.bind]
  · intro hy x hx
    simp only [HC.formatHtmlPage, reprInt_ok' y hy, hx, bind, Except.bind]
  · intro e h
    simp only [HC.formatyearpage, h, bind, Except.bind]
  · intro t h
    simp only [HC.formatyearpage, h, bind, Except.bind]
  · intro e h
    simp only [HC.formatmonthpage, h, bind, Except.bind]
  · intro t h
    simp only [HC.formatmonthpage, h, bind, Except.bind]
  · intro hw wks hwks _ hr
    have ht := (htmlFormatyearExact_proven.2 N A cal lookup y width hN hA hw hy).2 wks hwks
    have ht' : (htmlCal N A cal lookup).formatyear y width = _ := ht
    simp only [HC.formatyearpage, ht', bind, Except.bind]
    exact hcPage_ok lookup y _ css enc hy f hf hr
  · intro weeks hweeks _ hr
    have hm := md2_valid cal y m weeks hweeks
    have ht := htmlMonth_concrete N A cal lookup y m true hN hA hm (fun _ => hy) weeks hweeks
    have ht' : (htmlCal N A cal lookup).formatmonth y m true = _ := ht
    simp only [HC.formatmonthpage, ht', bind, Except.bind]
    exact hcPage_ok lookup y _ css enc hy f hf hr
  · intro hm
    have ht := (htmlFormatmonthExact_proven.2 N A cal lookup y m true hN hA).2.1 hm
    have ht' : (htmlCal N A cal lookup).formatmonth y m true = _ := ht
    simp only [HC.formatmonthpage, ht', bind, Except.bind]

end PyLean.CoreLibs.CalStat
