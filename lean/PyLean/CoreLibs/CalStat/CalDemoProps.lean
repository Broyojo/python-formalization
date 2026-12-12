import PyLean.CoreLibs.CalStat.CalHtmlDispProps

/-!
The exact text of `_CLIDemoCalendar` (Lib/calendar.py:684-820), the calendar `python -m calendar`
prints: for any record of methods (dispatch through `type(self)`, including `self._get_theme()`,
which may raise), and for a `_CLIDemoCalendar` itself with any theme `A` and locale table `N`.
-/

namespace PyLean.CoreLibs.CalStat

open PyLean PyLean.Datetime

/-! ## `str.strip()` and `str.replace(old, new, 1)` -/

theorem rstrip_prefix (r : Str) : ∃ T, r = pyRstrip r ++ T := by
  have h := List.takeWhile_append_dropWhile (p := pySpace) (l := r.reverse)
  have h2 := congrArg List.reverse h
  simp only [List.reverse_append, List.reverse_reverse] at h2
  exact ⟨_, h2.symm⟩

theorem strip_recombine (s : Str) : (pyStripParts s).1 ++ (pyStripParts s).2.1 ++ (pyStripParts s).2.2 = s := by
  unfold pyStripParts
  simp only
  obtain ⟨T, hT⟩ := rstrip_prefix (s.dropWhile pySpace)
  have hd : (s.dropWhile pySpace).drop (pyRstrip (s.dropWhile pySpace)).length = T := by
    have := @List.drop_left _ (pyRstrip (s.dropWhile pySpace)) T
    rw [← hT] at this
    exact this
  rw [hd, List.append_assoc, ← hT]
  exact List.takeWhile_append_dropWhile

theorem replace1_nil (new s : Str) : replace1 [] new s = new ++ s := by
  cases s <;> simp [replace1]

theorem replace1_lead (core new : Str) (c0 : Char) (cs : Str) (hc : core = c0 :: cs) (h0 : pySpace c0 = false) (X : Str) :
    ∀ lead : Str, (∀ c ∈ lead, pySpace c = true) → replace1 core new (lead ++ core ++ X) = lead ++ new ++ X := by
  intro lead
  induction lead with
  | nil =>
    intro _
    subst hc
    simp only [List.nil_append, List.cons_append, replace1]
    rw [if_pos]
    · simp [List.drop_left]
    · simp [List.isPrefixOf_iff_prefix]
  | cons c lead ih =>
    intro h
    have hcs : pySpace c = true := h c (by simp)
    have hne : c0 ≠ c := fun e => by rw [e, hcs] at h0; cases h0
    have hnp : core.isPrefixOf (c :: (lead ++ core ++ X)) = false := by subst hc; simp [List.isPrefixOf, hne]
    show replace1 core new (c :: (lead ++ core ++ X)) = c :: (lead ++ new ++ X)
    simp only [replace1, hnp, Bool.false_eq_true, ite_false]
    rw [ih (fun d hd => h d (by simp [hd]))]

theorem mem_takeWhile' (p : Char → Bool) : ∀ (l : Str) (c : Char), c ∈ l.takeWhile p → p c = true
  | [], c, h => by simp at h
  | a :: l, c, h => by
    simp only [List.takeWhile_cons] at h
    split at h
    · rcases List.mem_cons.mp h with rfl | h
      · assumption
      · exact mem_takeWhile' p l c h
    · simp at h

theorem replace1_strip (s new : Str) (h : (pyStripParts s).2.1 ≠ []) :
    replace1 (pyStripParts s).2.1 new s = (pyStripParts s).1 ++ new ++ (pyStripParts s).2.2 := by
  obtain ⟨c0, cs, hc⟩ : ∃ c0 cs, (pyStripParts s).2.1 = c0 :: cs := by
    cases hh : (pyStripParts s).2.1 with
    | nil => exact absurd hh h
    | cons c0 cs => exact ⟨c0, cs, rfl⟩
  have h0 : pySpace c0 = false := by
    have hrest : s.dropWhile pySpace ≠ [] := by
      intro e
      unfold pyStripParts at hc
      simp only [e, pyRstrip, List.reverse_nil, List.dropWhile_nil] at hc
      cases hc
    obtain ⟨T, hT⟩ := rstrip_prefix (s.dropWhile pySpace)
    have hhead := List.head_dropWhile_not pySpace hrest
    have hc' : pyRstrip (s.dropWhile pySpace) = c0 :: cs := hc
    have : (s.dropWhile pySpace).head hrest = c0 := by
      simp only [List.head_eq_iff_head?_eq_some]
      rw [hT, hc']
      rfl
    rw [this] at hhead
    exact hhead
  have hlead : ∀ c ∈ (pyStripParts s).1, pySpace c = true := fun c hcm =>
    mem_takeWhile' pySpace s c hcm
  have e := replace1_lead _ new c0 cs hc h0 (pyStripParts s).2.2 (pyStripParts s).1 hlead
  rw [strip_recombine] at e
  exact e

/-! ## Spec text -/

/-- A demo day cell: the text cell, wrapped in the highlight colour when it is the highlighted day. -/
def demoCell (A : Ansi) (hd : Option Int) (width : Int) (p : Int × Int) : Str :=
  if some p.1 = hd then A.highlight ++ cellText p.1 width ++ A.reset else cellText p.1 width

def demoWeekText (A : Ansi) (wk : List (Int × Int)) (width : Int) (hd : Option Int) : Str :=
  join [' '] (wk.map (demoCell A hd width))

/-- A demo month name: in the header colour, or for the highlighted month its stripped text in the
highlight colour inside the padding (`name.replace(name.strip(), colored, 1)`). -/
def demoName (A : Ansi) (here : Bool) (name : Str) : Str :=
  if here then
    if (pyStripParts name).2.1 = [] then A.highlight ++ A.reset ++ name
    else (pyStripParts name).1 ++ A.highlight ++ (pyStripParts name).2.1 ++ A.reset ++ (pyStripParts name).2.2
  else A.header ++ name ++ A.reset

/-! ## `_CLIDemoCalendar.formatday` and `formatweek`, Lib/calendar.py:694-715 -/

/-- `formatday(day, wd, width, highlight_day=hd)` is the `TextCalendar` cell (`f'{day:2}'`, or `''`
for 0, centred), and when `day == hd` it calls `self._get_theme()` and wraps the cell in
`theme.calendar.highlight` and `reset`; no other day calls `_get_theme`. `formatweek` calls
`self.formatday(d, wd, width, highlight_day=hd)` on each day and joins with one space. -/
def DemoFormatdayExact : Prop :=
  (∀ (S : DemoM) (day wd width : Int) (hd : Option Int),
    (¬ReprOk day → DC.formatday S day wd width hd = .error (.valueError Fractions.limitToStrMsg)) ∧
    (ReprOk day → some day ≠ hd → DC.formatday S day wd width hd = .ok (cellText day width)) ∧
    (ReprOk day → some day = hd → ∀ e, S.getTheme = .error e → DC.formatday S day wd width hd = .error e) ∧
    (ReprOk day → some day = hd → ∀ t, S.getTheme = .ok t →
      DC.formatday S day wd width hd = .ok (t.highlight ++ cellText day width ++ t.reset))) ∧
  (∀ (A : Ansi) (N : Names) (cal : Calendar) (hl : Highlight),
    (demoCal A N cal hl).formatday = DC.formatday (demoCal A N cal hl))

theorem dcFormatday_ok (S : DemoM) (A : Ansi) (hA : S.getTheme = .ok A) (p : Int × Int) (w : Int) (hd : Option Int)
    (h : ReprOk p.1) : DC.formatday S p.1 p.2 w hd = .ok (demoCell A hd w p) := by
  have hc := tcFormatday_ok p.1 p.2 w h
  unfold TC.formatday at hc
  unfold DC.formatday demoCell
  by_cases hz : p.1 = 0
  · simp only [hz, ite_true, bind, Except.bind, pure, Except.pure] at hc ⊢
    injection hc with hc
    by_cases hh : some (0 : Int) = hd
    · simp [hh, hA, hc, bind, Except.bind, pure, Except.pure, List.append_assoc]
    · simp [hh, hc, pure, Except.pure]
  · simp only [hz, ite_false, fmt2iPy_ok p.1 h, bind, Except.bind, pure, Except.pure] at hc ⊢
    injection hc with hc
    by_cases hh : some p.1 = hd
    · simp [hh, hA, hc, bind, Except.bind, pure, Except.pure, List.append_assoc]
    · simp [hh, hc, pure, Except.pure]

theorem demoFormatdayExact_proven : DemoFormatdayExact := by
  refine ⟨fun S day wd width hd => ⟨?_, ?_, ?_, ?_⟩, fun _ _ _ _ => rfl⟩
  · intro h
    have h0 : day ≠ 0 := fun e => h (e ▸ reprOk_zero)
    simp only [DC.formatday, h0, ite_false, fmt2iPy, reprInt_err day h, bind, Except.bind]
  · intro h hh
    by_cases hz : day = 0
    · subst hz; simp [DC.formatday, hh, cellText, bind, Except.bind, pure, Except.pure]
    · simp [DC.formatday, hz, hh, fmt2iPy_ok day h, cellText, bind, Except.bind, pure, Except.pure]
  · intro h hh e he
    by_cases hz : day = 0
    · subst hz; simp [DC.formatday, hh, he, bind, Except.bind, pure, Except.pure]
    · simp [DC.formatday, hz, hh, he, fmt2iPy_ok day h, bind, Except.bind, pure, Except.pure]
  · intro h hh t ht
    have := dcFormatday_ok S t ht (day, wd) width hd h
    simp only [demoCell, hh, ite_true] at this
    exact this

/-- `formatweek(week, width, highlight_day=hd)` calls `self.formatday(d, wd, width, highlight_day=hd)`
for each `(d, wd)` in order and joins the results with one space; the first exception, or the
iterator's, propagates. For a `_CLIDemoCalendar` it is `demoWeekText`. -/
def DemoFormatweekExact : Prop :=
  (∀ (S : DemoM) (week : Gen (Int × Int)) (width : Int) (hd : Option Int),
    (∀ g : Int × Int → Str, (∀ p ∈ week.items, S.formatday p.1 p.2 width hd = .ok (g p)) →
      DC.formatweek S week width hd = week.close (join [' '] (week.items.map g))) ∧
    (∀ e, FirstErr (fun p => S.formatday p.1 p.2 width hd) week.items e → DC.formatweek S week width hd = .error e)) ∧
  (∀ (A : Ansi) (N : Names) (cal : Calendar) (hl : Highlight) (week : Gen (Int × Int)) (width : Int) (hd : Option Int),
    (demoCal A N cal hl).formatweek = DC.formatweek (demoCal A N cal hl) ∧
    ((∀ p ∈ week.items, ReprOk p.1) →
      DC.formatweek (demoCal A N cal hl) week width hd = week.close (demoWeekText A week.items width hd)))

theorem dcFormatweek_ok (S : DemoM) (week : Gen (Int × Int)) (width : Int) (hd : Option Int) (g : Int × Int → Str)
    (H : ∀ p ∈ week.items, S.formatday p.1 p.2 width hd = .ok (g p)) :
    DC.formatweek S week width hd = week.close (join [' '] (week.items.map g)) := by
  simp only [DC.formatweek, gen_mapM_ok week _ g H, Gen.close]
  cases week.stop <;> rfl

theorem demoFormatweekExact_proven : DemoFormatweekExact := by
  refine ⟨fun S week width hd => ⟨dcFormatweek_ok S week width hd, ?_⟩, fun A N cal hl week width hd => ⟨rfl, ?_⟩⟩
  · intro e H
    simp only [DC.formatweek, gen_mapM_err week _ e H, bind, Except.bind]
  · intro H
    rw [dcFormatweek_ok _ week width hd (demoCell A hd width)
      (fun p hp => dcFormatday_ok (demoCal A N cal hl) A rfl p width hd (H p hp))]
    rfl

/-! ## `_CLIDemoCalendar.formatweekheader` and `formatmonthname`, Lib/calendar.py:717-742 -/

/-- `formatweekheader(width)` calls `super().formatweekheader(width)`, then `self._get_theme()`,
and wraps the header in `theme.calendar.weekday` and `reset`. `formatmonthname(y, m, width,
withyear)` calls `super().formatmonthname(y, m, width, withyear)` and `self._get_theme()`; for the
month of `self.highlight_day` it colours the stripped name inside its padding
(`name.replace(name.strip(), colored, 1)`, which matches at the start when the name is blank),
otherwise it wraps the whole name in `theme.calendar.header`. For a `_CLIDemoCalendar`, `super()`
is `TextCalendar`. -/
def DemoHeadExact : Prop :=
  (∀ (sup : Int → Py Str) (S : DemoM) (width : Int),
    (∀ e, sup width = .error e → DC.formatweekheader sup S width = .error e) ∧
    (∀ h e, sup width = .ok h → S.getTheme = .error e → DC.formatweekheader sup S width = .error e) ∧
    (∀ h t, sup width = .ok h → S.getTheme = .ok t → DC.formatweekheader sup S width = .ok (t.weekday ++ h ++ t.reset))) ∧
  (∀ (sup : Int → Int → Int → Bool → Py Str) (S : DemoM) (y m width : Int) (wy : Bool),
    (∀ e, sup y m width wy = .error e → DC.formatmonthname sup S y m width wy = .error e) ∧
    (∀ n e, sup y m width wy = .ok n → S.getTheme = .error e → DC.formatmonthname sup S y m width wy = .error e) ∧
    (∀ n t, sup y m width wy = .ok n → S.getTheme = .ok t →
      DC.formatmonthname sup S y m width wy = .ok (demoName t (hlIn S.highlightDay y m) n))) ∧
  (∀ (A : Ansi) (N : Names) (cal : Calendar) (hl : Highlight) (y m width : Int) (wy : Bool), N.WellFormed →
    DC.formatweekheader (TC.formatweekheader (textCal N cal)) (demoCal A N cal hl) width =
      .ok (A.weekday ++ headerText N cal width ++ A.reset) ∧
    ((1 ≤ m ∧ m ≤ 12) → (wy = true → ReprOk y) →
      DC.formatmonthname (TC.formatmonthname N) (demoCal A N cal hl) y m width wy =
        .ok (demoName A (hlIn hl y m)
          (center (if wy then monthText N m ++ [' '] ++ yearDigits y else monthText N m) width))) ∧
    (¬(1 ≤ m ∧ m ≤ 12) → DC.formatmonthname (TC.formatmonthname N) (demoCal A N cal hl) y m width wy =
      .error (illegalMonth m)))

theorem dcFormatmonthname_ok (sup : Int → Int → Int → Bool → Py Str) (S : DemoM) (y m width : Int) (wy : Bool)
    (n : Str) (t : Ansi) (hn : sup y m width wy = .ok n) (ht : S.getTheme = .ok t) :
    DC.formatmonthname sup S y m width wy = .ok (demoName t (hlIn S.highlightDay y m) n) := by
  unfold DC.formatmonthname demoName
  simp only [hn, ht, bind, Except.bind]
  cases hlIn S.highlightDay y m
  · rfl
  · simp only [ite_true, pure, Except.pure]
    by_cases hc : (pyStripParts n).2.1 = []
    · rw [if_pos hc, hc, replace1_nil]
      simp
    · rw [if_neg hc, replace1_strip n _ hc]
      simp [List.append_assoc]

theorem demoHeadExact_proven : DemoHeadExact := by
  refine ⟨fun sup S width => ⟨?_, ?_, ?_⟩, fun sup S y m width wy => ⟨?_, ?_, dcFormatmonthname_ok sup S y m width wy⟩,
    fun A N cal hl y m width wy hN => ⟨?_, ?_, ?_⟩⟩
  · intro e h
    simp only [DC.formatweekheader, h, bind, Except.bind]
  · intro h e hh he
    simp only [DC.formatweekheader, hh, he, bind, Except.bind]
  · intro h t hh ht
    simp only [DC.formatweekheader, hh, ht, bind, Except.bind, pure, Except.pure]
  · intro e h
    simp only [DC.formatmonthname, h, bind, Except.bind]
  · intro n e hn he
    simp only [DC.formatmonthname, hn, he, bind, Except.bind]
  · simp only [DC.formatweekheader, textHeader_ok N cal width hN, bind, Except.bind, pure, Except.pure]
    rfl
  · intro hm hy
    have hmn := (textFormatmonthnameExact_proven N cal y m width hN).2.2 hm
    have hn : TC.formatmonthname N y m width wy =
        .ok (center (if wy then monthText N m ++ [' '] ++ yearDigits y else monthText N m) width) := by
      cases wy
      · exact hmn.1
      · exact hmn.2.1 (hy rfl)
    exact dcFormatmonthname_ok _ _ y m width wy _ A hn rfl
  · intro hm
    simp only [DC.formatmonthname, (textFormatmonthnameExact_proven N cal y m width hN).2.1 hm wy, bind, Except.bind]

/-! ## `_CLIDemoCalendar.formatmonth`, Lib/calendar.py:744-766 -/

theorem dcMonthHl (hl : Highlight) (y m : Int) :
    (match hl with
     | some (y', m', d) => if y' = y ∧ m' = m then some d else none
     | none => none) = monthHighlight hl y m := rfl

theorem dcFormatmonth_ok (S : DemoM) (y m w l : Int) (a b : Str) (ws : Gen (Gen (Int × Int))) (g : Gen (Int × Int) → Str)
    (ha : S.formatmonthname y m (7 * (max 2 w + 1) - 1) true = .ok a) (hb : S.formatweekheader (max 2 w) = .ok b)
    (hws : S.monthdays2calendar y m = .ok ws)
    (H : ∀ wk ∈ ws.items, S.formatweek wk (max 2 w) (monthHighlight S.highlightDay y m) = .ok (g wk)) :
    DC.formatmonth S y m w l = ws.close (pyRstrip a ++ nl (max 1 l) ++ pyRstrip b ++ nl (max 1 l) ++
      (ws.items.map (fun wk => pyRstrip (g wk) ++ nl (max 1 l))).flatten) := by
  simp only [DC.formatmonth, ha, hb, hws, bind, Except.bind, gen_mapM_ok ws _ g H, Gen.close]
  cases ws.stop <;> simp [List.map_map, Function.comp_def, pure, Except.pure, List.append_assoc]

/-- `formatmonth(y, m, w, l)` picks `highlight_day.day` when `self.highlight_day` is in that month
(else `None`), clamps `w` and `l`, then calls `self.formatmonthname(y, m, 7*(w+1)-1)`,
`self.formatweekheader(w)`, `self.monthdays2calendar(y, m)` and
`self.formatweek(week, w, highlight_day=...)`, in that order, and is the stripped results each
followed by `l` newlines; the first exception propagates. For a `_CLIDemoCalendar` with theme `A`:
the coloured month name, the coloured header and the weeks with the highlighted day coloured. -/
def DemoFormatmonthExact : Prop :=
  (∀ (S : DemoM) (y m w l : Int),
    (∀ e, S.formatmonthname y m (7 * (max 2 w + 1) - 1) true = .error e → DC.formatmonth S y m w l = .error e) ∧
    (∀ a e, S.formatmonthname y m (7 * (max 2 w + 1) - 1) true = .ok a → S.formatweekheader (max 2 w) = .error e →
      DC.formatmonth S y m w l = .error e) ∧
    (∀ a b e, S.formatmonthname y m (7 * (max 2 w + 1) - 1) true = .ok a → S.formatweekheader (max 2 w) = .ok b →
      S.monthdays2calendar y m = .error e → DC.formatmonth S y m w l = .error e) ∧
    (∀ a b ws, S.formatmonthname y m (7 * (max 2 w + 1) - 1) true = .ok a → S.formatweekheader (max 2 w) = .ok b →
      S.monthdays2calendar y m = .ok ws →
      (∀ g : Gen (Int × Int) → Str,
        (∀ wk ∈ ws.items, S.formatweek wk (max 2 w) (monthHighlight S.highlightDay y m) = .ok (g wk)) →
        DC.formatmonth S y m w l = ws.close (pyRstrip a ++ nl (max 1 l) ++ pyRstrip b ++ nl (max 1 l) ++
          (ws.items.map (fun wk => pyRstrip (g wk) ++ nl (max 1 l))).flatten)) ∧
      (∀ e, FirstErr (fun wk => S.formatweek wk (max 2 w) (monthHighlight S.highlightDay y m)) ws.items e →
        DC.formatmonth S y m w l = .error e)) ∧
    monthHighlight S.highlightDay y m = (match S.highlightDay with
      | some (y', m', d) => if y' = y ∧ m' = m then some d else none
      | none => none)) ∧
  (∀ (A : Ansi) (N : Names) (cal : Calendar) (hl : Highlight) (y m w l : Int), N.WellFormed →
    (¬(1 ≤ m ∧ m ≤ 12) → DC.formatmonth (demoCal A N cal hl) y m w l = .error (illegalMonth m)) ∧
    ((1 ≤ m ∧ m ≤ 12) → ReprOk y → ∀ weeks, cal.monthdays2calendar y m = .ok weeks →
      DC.formatmonth (demoCal A N cal hl) y m w l = .ok (
        pyRstrip (demoName A (hlIn hl y m) (center (monthText N m ++ [' '] ++ yearDigits y) (7 * (max 2 w + 1) - 1))) ++
        nl (max 1 l) ++ pyRstrip (A.weekday ++ headerText N cal (max 2 w) ++ A.reset) ++ nl (max 1 l) ++
        (weeks.map (fun wk => pyRstrip (demoWeekText A wk (max 2 w) (monthHighlight hl y m)) ++ nl (max 1 l))).flatten)))

theorem demoFormatmonthExact_proven : DemoFormatmonthExact := by
  refine ⟨fun S y m w l => ⟨?_, ?_, ?_, ?_, rfl⟩, fun A N cal hl y m w l hN => ⟨?_, ?_⟩⟩
  · intro e h
    simp only [DC.formatmonth, h, bind, Except.bind]
  · intro a e ha h
    simp only [DC.formatmonth, ha, h, bind, Except.bind]
  · intro a b e ha hb h
    simp only [DC.formatmonth, ha, hb, h, bind, Except.bind]
  · intro a b ws ha hb hws
    refine ⟨fun g H => dcFormatmonth_ok S y m w l a b ws g ha hb hws H, ?_⟩
    intro e H
    simp only [DC.formatmonth, ha, hb, hws, bind, Except.bind, gen_mapM_err ws _ e H]
  · intro hm
    have h := (demoHeadExact_proven.2.2 A N cal hl y m (7 * (max 2 w + 1) - 1) true hN).2.2 hm
    have h' : (demoCal A N cal hl).formatmonthname y m (7 * (max 2 w + 1) - 1) true = .error (illegalMonth m) := h
    simp only [DC.formatmonth, h', bind, Except.bind]
  · intro hm hy weeks hweeks
    have ha := (demoHeadExact_proven.2.2 A N cal hl y m (7 * (max 2 w + 1) - 1) true hN).2.1 hm (fun _ => hy)
    have hb := (demoHeadExact_proven.2.2 A N cal hl y m (max 2 w) true hN).1
    have hws : (demoCal A N cal hl).monthdays2calendar y m = .ok (Gen.ofList (weeks.map Gen.ofList)) := by
      show calMonthdays2 cal y m = _
      unfold calMonthdays2
      rw [hweeks]
      rfl
    have hd := md2_days cal y m weeks hweeks
    have H : ∀ wk ∈ (Gen.ofList (weeks.map Gen.ofList)).items,
        (demoCal A N cal hl).formatweek wk (max 2 w) (monthHighlight (demoCal A N cal hl).highlightDay y m) =
        .ok (demoWeekText A wk.items (max 2 w) (monthHighlight hl y m)) := by
      intro wk hwk
      simp only [Gen.ofList, List.mem_map] at hwk
      obtain ⟨wk', hwk', rfl⟩ := hwk
      exact (demoFormatweekExact_proven.2 A N cal hl (Gen.ofList wk') (max 2 w) _).2
        (fun p hp => reprOk_of_bounds _ (hd wk' hwk' p hp).1 (hd wk' hwk' p hp).2)
    rw [dcFormatmonth_ok _ y m w l _ _ _ _ ha hb hws H]
    simp only [Gen.close, Gen.ofList, List.map_map, Function.comp_def, ite_true]

/-! ## `_CLIDemoCalendar.formatyear`, Lib/calendar.py:768-820 -/

theorem dcFormatyear_ok (S : DemoM) (y w l c m : Int) (t : Ansi) (ht : S.getTheme = .ok t) (hy : ReprOk y) (hdr : Str)
    (rows : Gen (List (List (Gen (Int × Int))))) (nm : Int → Str) (fw : Gen (Int × Int) → Option Int → Str)
    (hh : S.formatweekheader (max 2 w) = .ok hdr) (hr : S.yeardays2calendar y m = .ok rows)
    (hn : ∀ k, 1 ≤ k → k ≤ 12 → S.formatmonthname y k ((max 2 w + 1) * 7 - 1) false = .ok (nm k))
    (hw : ∀ row ∈ rows.items, row ≠ [] ∧ ∀ cal ∈ row, ∀ wk ∈ cal, ∀ hd, S.formatweek wk (max 2 w) hd = .ok (fw wk hd)) :
    DC.formatyear S y w l c m = rows.close (t.header ++ yearLineSpec y ((max 2 w + 1) * 7 - 1) (max 2 c) m ++ t.reset ++
      nl (max 1 l) ++
      (rows.items.zipIdx.map (fun p => yearHeadSpec ((textMonthRow m p.2).map nm) (textMonthRow m p.2) hdr
        ((max 2 w + 1) * 7 - 1) (max 2 c) (max 1 l) ++
        yearWeeksSpec p.1 (fun k wk => fw wk (colDay S.highlightDay (monthPos S.highlightDay y (textMonthRow m p.2)) k))
          ((max 2 w + 1) * 7 - 1) (max 2 c) (max 1 l))).flatten) := by
  have H : ∀ p ∈ rows.enum.items,
      DC.yearRow S y (max 2 w) ((max 2 w + 1) * 7 - 1) (max 2 c) (max 1 l) m hdr p =
      .ok (yearHeadSpec ((textMonthRow m p.2).map nm) (textMonthRow m p.2) hdr ((max 2 w + 1) * 7 - 1) (max 2 c) (max 1 l) ++
        yearWeeksSpec p.1 (fun k wk => fw wk (colDay S.highlightDay (monthPos S.highlightDay y (textMonthRow m p.2)) k))
          ((max 2 w + 1) * 7 - 1) (max 2 c) (max 1 l)) := by
    intro p hp
    unfold DC.yearRow
    dsimp only
    have hrow : p.1 ∈ rows.items := mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hp)
    obtain ⟨hne, hwk⟩ := hw p.1 hrow
    rw [yearHead_ok _ nm _ hdr _ _ _ (fun k hk => hn k (textMonthRow_sub m p.2 k hk).1 (textMonthRow_sub m p.2 k hk).2)]
    rw [yearWeeks_ok p.1 _ _ _ _ (fun k wk => fw wk (colDay S.highlightDay (monthPos S.highlightDay y (textMonthRow m p.2)) k))
      hne (fun q hq wk hwk' => hwk q.1 (mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hq)) wk hwk' _)]
    rfl
  simp only [DC.formatyear, ht, reprInt_ok' y hy, hh, hr, bind, Except.bind]
  rw [gen_mapM_ok rows.enum _ _ H]
  simp only [Gen.enum, Gen.close, yearLineSpec, yearDigits]
  cases rows.stop <;> simp [pure, Except.pure, List.append_assoc]

/-- `formatyear(y, w, l, c, m)` calls `self._get_theme()` first, then is the `TextCalendar` year
layout with the year line in `theme.calendar.header`, `self.formatweekheader(w)` and
`self.formatmonthname(y, k, cw, False)` as the headers, and `self.formatweek(week, w,
highlight_day=d)` for the weeks, where `d` is `highlight_day.day` exactly in the column of the
highlighted month (`months.index(highlight_day.month)`) of the highlighted year and `None`
elsewhere; the failures are those of the text layout. For a `_CLIDemoCalendar` with theme `A`. -/
def DemoFormatyearExact : Prop :=
  (∀ (S : DemoM) (y w l c m : Int),
    (∀ e, S.getTheme = .error e → DC.formatyear S y w l c m = .error e) ∧
    (∀ t, S.getTheme = .ok t → ¬ReprOk y → DC.formatyear S y w l c m = .error (.valueError Fractions.limitToStrMsg)) ∧
    (∀ t, S.getTheme = .ok t → ReprOk y → ∀ e, S.formatweekheader (max 2 w) = .error e → DC.formatyear S y w l c m = .error e) ∧
    (∀ t, S.getTheme = .ok t → ReprOk y → ∀ hdr e, S.formatweekheader (max 2 w) = .ok hdr →
      S.yeardays2calendar y m = .error e → DC.formatyear S y w l c m = .error e) ∧
    (∀ t, S.getTheme = .ok t → ReprOk y → ∀ hdr rows (nm : Int → Str) (fw : Gen (Int × Int) → Option Int → Str),
      S.formatweekheader (max 2 w) = .ok hdr → S.yeardays2calendar y m = .ok rows →
      (∀ k, 1 ≤ k → k ≤ 12 → S.formatmonthname y k ((max 2 w + 1) * 7 - 1) false = .ok (nm k)) →
      (∀ row ∈ rows.items, row ≠ [] ∧ ∀ cal ∈ row, ∀ wk ∈ cal, ∀ hd, S.formatweek wk (max 2 w) hd = .ok (fw wk hd)) →
      DC.formatyear S y w l c m = rows.close (t.header ++ yearLineSpec y ((max 2 w + 1) * 7 - 1) (max 2 c) m ++ t.reset ++
        nl (max 1 l) ++
        (rows.items.zipIdx.map (fun p => yearHeadSpec ((textMonthRow m p.2).map nm) (textMonthRow m p.2) hdr
          ((max 2 w + 1) * 7 - 1) (max 2 c) (max 1 l) ++
          yearWeeksSpec p.1 (fun k wk => fw wk (colDay S.highlightDay (monthPos S.highlightDay y (textMonthRow m p.2)) k))
            ((max 2 w + 1) * 7 - 1) (max 2 c) (max 1 l))).flatten)) ∧
    (∀ t, S.getTheme = .ok t → ReprOk y → ∀ hdr rows row rest e, S.formatweekheader (max 2 w) = .ok hdr →
      S.yeardays2calendar y m = .ok rows → rows.items = row :: rest → 1 ≤ m →
      S.formatmonthname y 1 ((max 2 w + 1) * 7 - 1) false = .error e → DC.formatyear S y w l c m = .error e)) ∧
  (∀ (hl : Highlight) (y : Int) (months : List Int) (k : Nat),
    colDay hl (monthPos hl y months) k = (match hl with
      | some (y', mo, d) => if y' = y ∧ mo ∈ months ∧ k = months.idxOf mo then some d else none
      | none => none)) ∧
  (∀ (A : Ansi) (N : Names) (cal : Calendar) (hl : Highlight) (y w l c m : Int), N.WellFormed → ReprOk y →
    ∀ rows, cal.yeardays2calendar y m = .ok rows →
      DC.formatyear (demoCal A N cal hl) y w l c m = .ok (A.header ++ yearLineSpec y ((max 2 w + 1) * 7 - 1) (max 2 c) m ++
        A.reset ++ nl (max 1 l) ++
        (rows.zipIdx.map (fun p => yearHeadSpec ((textMonthRow m p.2).map (fun k =>
            demoName A (hlIn hl y k) (center (monthText N k) ((max 2 w + 1) * 7 - 1))))
          (textMonthRow m p.2) (A.weekday ++ headerText N cal (max 2 w) ++ A.reset) ((max 2 w + 1) * 7 - 1) (max 2 c) (max 1 l) ++
          yearWeeksSpec p.1 (fun k wk => demoWeekText A wk (max 2 w) (colDay hl (monthPos hl y (textMonthRow m p.2)) k))
            ((max 2 w + 1) * 7 - 1) (max 2 c) (max 1 l))).flatten))

theorem demoFormatyearExact_proven : DemoFormatyearExact := by
  refine ⟨fun S y w l c m => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, fun A N cal hl y w l c m hN hy rows hrows => ?_⟩
  · intro e h
    simp only [DC.formatyear, h, bind, Except.bind]
  · intro t ht hy
    simp only [DC.formatyear, ht, reprInt_err y hy, bind, Except.bind]
  · intro t ht hy e h
    simp only [DC.formatyear, ht, reprInt_ok' y hy, h, bind, Except.bind]
  · intro t ht hy hdr e hh h
    simp only [DC.formatyear, ht, reprInt_ok' y hy, hh, h, bind, Except.bind]
  · intro t ht hy hdr rows nm fw hh hr hn hw
    exact dcFormatyear_ok S y w l c m t ht hy hdr rows nm fw hh hr hn hw
  · intro t ht hy hdr rows row rest e hh hr hrows hm he
    have H : FirstErr (DC.yearRow S y (max 2 w) ((max 2 w + 1) * 7 - 1) (max 2 c) (max 1 l) m hdr) rows.enum.items e := by
      refine ⟨[], (row, 0), rest.zipIdx 1, ?_, by simp, ?_⟩
      · simp only [Gen.enum, hrows, List.zipIdx_cons, List.nil_append]
      · simp only [DC.yearRow, textMonthRow_zero m hm, yearHead, List.mapM_cons, he, bind, Except.bind]
    simp only [DC.formatyear, ht, reprInt_ok' y hy, hh, hr, bind, Except.bind, gen_mapM_err _ _ _ H]
  · intro hl y months k
    rcases hl with _ | ⟨y', mo, dd⟩
    · rfl
    · by_cases h1 : y' = y <;> by_cases h2 : mo ∈ months <;> by_cases hk : k = months.idxOf mo <;>
        simp [colDay, monthPos, h1, h2, hk]
  · have hf := yd2_facts cal y m rows hrows
    have hr : (demoCal A N cal hl).yeardays2calendar y m = .ok (Gen.ofList (rows.map (·.map (·.map Gen.ofList)))) := by
      show calYeardays2 cal y m = _
      simp only [calYeardays2, hrows, Except.map]
    have hh := (demoHeadExact_proven.2.2 A N cal hl y 1 (max 2 w) true hN).1
    have hn : ∀ k, 1 ≤ k → k ≤ 12 → (demoCal A N cal hl).formatmonthname y k ((max 2 w + 1) * 7 - 1) false =
        .ok (demoName A (hlIn hl y k) (center (monthText N k) ((max 2 w + 1) * 7 - 1))) := by
      intro k h1 h2
      have := (demoHeadExact_proven.2.2 A N cal hl y k ((max 2 w + 1) * 7 - 1) false hN).2.1 ⟨h1, h2⟩ (fun h => by cases h)
      simp only [Bool.false_eq_true, ite_false] at this
      exact this
    have hw : ∀ row ∈ (Gen.ofList (rows.map (·.map (·.map Gen.ofList)))).items, row ≠ [] ∧ ∀ mo ∈ row, ∀ wk ∈ mo, ∀ hd,
        (demoCal A N cal hl).formatweek wk (max 2 w) hd = .ok (demoWeekText A wk.items (max 2 w) hd) := by
      intro row hrow
      simp only [Gen.ofList, List.mem_map] at hrow
      obtain ⟨row', hrow', rfl⟩ := hrow
      refine ⟨by simpa using (hf row' hrow').1, ?_⟩
      intro mo hmo wk hwk hd
      simp only [List.mem_map] at hmo
      obtain ⟨mo', hmo', rfl⟩ := hmo
      simp only [List.mem_map] at hwk
      obtain ⟨wk', hwk', rfl⟩ := hwk
      exact (demoFormatweekExact_proven.2 A N cal hl (Gen.ofList wk') (max 2 w) hd).2 (fun p hp =>
        reprOk_of_bounds _ ((hf row' hrow').2 mo' hmo' wk' hwk' p hp).1 ((hf row' hrow').2 mo' hmo' wk' hwk' p hp).2)
    rw [dcFormatyear_ok (demoCal A N cal hl) y w l c m A rfl hy _ _ _ _ hh hr hn hw]
    simp only [Gen.close, Gen.ofList, List.zipIdx_map, List.map_map, Function.comp_def, Prod.map, id]
    simp only [yearWeeksSpec_map, Gen.ofList]
    rfl

/-! ## `_CLIDemoCalendar._get_theme`, Lib/calendar.py:689-692 -/

theorem demoName_noColor (here : Bool) (name : Str) : demoName ⟨[], [], [], []⟩ here name = name := by
  unfold demoName
  cases here
  · simp
  · by_cases h : (pyStripParts name).2.1 = []
    · simp [h]
    · simp only [ite_true, h, ite_false, List.append_nil]
      have := strip_recombine name
      simpa [List.append_assoc] using this

theorem demoWeekText_noColor (wk : List (Int × Int)) (w : Int) (hd : Option Int) :
    demoWeekText ⟨[], [], [], []⟩ wk w hd = weekText wk w := by
  unfold demoWeekText weekText demoCell
  congr 1
  apply List.map_congr_left
  intro p _
  split <;> simp

/-- With the empty theme, `_CLIDemoCalendar` prints exactly the `TextCalendar` text. -/
theorem demo_noColor_text (N : Names) (cal : Calendar) (hl : Highlight) (y m w l c mm : Int) (hN : N.WellFormed)
    (hy : ReprOk y) :
    ((1 ≤ m ∧ m ≤ 12) →
      DC.formatmonth (demoCal noColorAnsi N cal hl) y m w l = TC.formatmonth (textCal N cal) y m w l) ∧
    DC.formatyear (demoCal noColorAnsi N cal hl) y w l c mm = TC.formatyear (textCal N cal) y w l c mm := by
  refine ⟨?_, ?_⟩
  · intro hm
    obtain ⟨_, -, hweeks, -⟩ := monthdays2calendar_ok cal y m hm
    rw [(demoFormatmonthExact_proven.2 _ N cal hl y m w l hN).2 hm hy _ hweeks,
      (textFormatmonthExact_proven.2 N cal y m w l hN).2.2.2 hm hy _ hweeks |>.1]
    simp only [noColorAnsi, demoName_noColor, demoWeekText_noColor, List.nil_append, List.append_nil]
  · cases hr : cal.yeardays2calendar y mm with
    | error e =>
      have h1 := (textFormatyearExact_proven.2 N cal y w l c mm hN).2.1 hy e hr
      have h2 : DC.formatyear (demoCal noColorAnsi N cal hl) y w l c mm = .error e := by
        have hh := (demoHeadExact_proven.2.2 noColorAnsi N cal hl y 1 (max 2 w) true hN).1
        have hr' : (demoCal noColorAnsi N cal hl).yeardays2calendar y mm = .error e := by
          show calYeardays2 cal y mm = _
          simp only [calYeardays2, hr, Except.map]
        exact demoFormatyearExact_proven.1 _ y w l c mm |>.2.2.2.1 _ rfl hy _ e hh hr'
      rw [h1, h2]
    | ok rows =>
      rw [demoFormatyearExact_proven.2.2 _ N cal hl y w l c mm hN hy rows hr,
        (textFormatyearExact_proven.2 N cal y w l c mm hN).2.2 hy rows hr |>.1]
      simp only [noColorAnsi, demoName_noColor, demoWeekText_noColor, List.nil_append, List.append_nil]

/-- `_get_theme()` is `_colorize.get_theme(tty_file=sys.stdout)`: it calls `can_colorize(file=...)`
on the `sys.stdout` of the call and nothing else (whatever `can_colorize` says of `sys.stderr` or any
other file; neither `force_color` nor `force_no_color` is passed), and gives the theme set by
`set_theme` when that holds, the all-empty `theme_no_color` when it does not, and propagates the
exception `can_colorize` raises (a closed `sys.stdout` makes `fileno()` raise `ValueError`).
`_CLIDemoCalendar.formatyear` calls it first, so that exception is the result of `formatyear`.
With the empty theme, which is what a pipe or `NO_COLOR` gives, `_CLIDemoCalendar` prints exactly
the `TextCalendar` text: the month and year calendars agree for every first weekday, locale table,
highlighted day, valid month and year below the 4300-digit limit. -/
def DemoThemeExact : Prop :=
  (∀ (F : Type) (env : ColorEnv F) (sys : SysFiles F),
    DC.getTheme env sys = (match env.canColorize sys.stdout with
      | .error e => .error e
      | .ok b => .ok (if b then env.theme else noColorAnsi))) ∧
  (∀ (F : Type) (env : ColorEnv F) (sys : SysFiles F) (N : Names) (cal : Calendar) (hl : Highlight)
    (y w l c mm : Int) (e : PyExc), env.canColorize sys.stdout = .error e →
    DC.formatyear (demoCalT (DC.getTheme env sys) N cal hl) y w l c mm = .error e) ∧
  (∀ (F : Type) (env : ColorEnv F) (sys : SysFiles F) (N : Names) (cal : Calendar) (hl : Highlight)
    (y m w l c mm : Int), env.canColorize sys.stdout = .ok false → N.WellFormed → ReprOk y →
    ((1 ≤ m ∧ m ≤ 12) →
      DC.formatmonth (demoCalT (DC.getTheme env sys) N cal hl) y m w l = TC.formatmonth (textCal N cal) y m w l) ∧
    DC.formatyear (demoCalT (DC.getTheme env sys) N cal hl) y w l c mm = TC.formatyear (textCal N cal) y w l c mm)

theorem demoThemeExact_proven : DemoThemeExact := by
  have h1 : ∀ (F : Type) (env : ColorEnv F) (sys : SysFiles F),
      DC.getTheme env sys = (match env.canColorize sys.stdout with
        | .error e => .error e
        | .ok b => .ok (if b then env.theme else noColorAnsi)) := by
    intro F env sys
    cases h : env.canColorize sys.stdout with
    | error e => simp [DC.getTheme, colorizeGetTheme, h, bind, Except.bind]
    | ok b => cases b <;> simp [DC.getTheme, colorizeGetTheme, h, bind, Except.bind, pure, Except.pure]
  refine ⟨h1, fun F env sys N cal hl y w l c mm e he => ?_, fun F env sys N cal hl y m w l c mm hc hN hy => ?_⟩
  · have ht : DC.getTheme env sys = .error e := by rw [h1, he]
    exact (demoFormatyearExact_proven.1 (demoCalT (DC.getTheme env sys) N cal hl) y w l c mm).1 e ht
  · have : DC.getTheme env sys = .ok noColorAnsi := by rw [h1, hc]; rfl
    rw [this]
    exact demo_noColor_text N cal hl y m w l c mm hN hy

end PyLean.CoreLibs.CalStat
