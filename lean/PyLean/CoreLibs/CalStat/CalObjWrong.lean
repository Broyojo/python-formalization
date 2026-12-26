import PyLean.CoreLibs.CalStat.CalLocProps

/-!
Wrong functions that the statements of `CalObjProps.lean`, `CalIterProps.lean` and `CalLocProps.lean` reject: at
least three each, most of them ones that an earlier statement let through.
-/

namespace PyLean.CoreLibs.CalStat

open PyLean PyLean.Datetime

theorem wrongPct :
    -- the whole tuple as text; no text after the object; an exception of `repr()` swallowed
    ¬(∀ a, PctText ['a'] ['b'] a (match a with | .tuple _ => .ok ['(', ')'] | .obj r => pctR ['a'] ['b'] (.obj r))) ∧
    ¬(∀ a, PctText ['a'] ['b'] a (pctR ['a'] [] a)) ∧
    ¬(∀ a, PctText ['a'] ['b'] a (match pctR ['a'] ['b'] a with | .ok s => .ok s | .error _ => .ok [])) :=
  ⟨fun h => (nomatch h (.tuple [])), fun h => by have := h (.obj (.ok [])); revert this; simp [PctText, pctR, bind, Except.bind, pure, Except.pure],
    fun h => (nomatch h (.tuple []))⟩

theorem wrongSetfirstweekday :
    -- stored before the check; never stored; 7 accepted
    ¬SetfirstweekdayIs (fun _ fw => ((setfirstweekdayModule ⟨0⟩ fw).1, ⟨fw⟩)) ∧
    ¬SetfirstweekdayIs (fun c fw => ((setfirstweekdayModule c fw).1, c)) ∧
    ¬SetfirstweekdayIs (fun c fw => if fw = 7 then (.ok (), ⟨7⟩) else setfirstweekdayModule c fw) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨e, h1, _⟩ := (h ⟨0⟩ 7).2 (by omega)
    exact absurd (show (7 : Int) = 0 from congrArg (fun p => p.2.raw) h1) (by decide)
  · exact absurd (congrArg (fun p => p.2.raw) ((h ⟨0⟩ 1).1 (by omega)).1) (by decide)
  · obtain ⟨e, h1, _⟩ := (h ⟨0⟩ 7).2 (by omega)
    exact nomatch congrArg Prod.fst h1

theorem wrongGetattr :
    -- no warning; another category; a warning that raises ignored
    ¬ModuleGetattrIs (fun m w n => ([], (moduleGetattr m w n).2)) ∧
    ¬ModuleGetattrIs (fun m w n => ((moduleGetattr m w n).1.map (fun c => { c with category := "UserWarning" }), (moduleGetattr m w n).2)) ∧
    ¬ModuleGetattrIs (fun m _ n => moduleGetattr m (fun _ => .ok ()) n) := by
  refine ⟨fun h => (nomatch (h "" (fun _ => .ok ())).1), fun h => ?_, fun h => ?_⟩
  · have := (h "" (fun _ => .ok ())).1
    simp only [moduleGetattr_jan] at this
    exact absurd this (by decide)
  · have := (h "" (fun _ => .error .stopIteration)).2.2.2.2.1 _ rfl
    simp only [moduleGetattr_jan] at this
    exact nomatch this

/-- A `strftime` that gives the day as text. -/
def dayStrf (d : Date) (_ : Str) : Py Str := .ok (List.replicate d.2.2.toNat 'x')

theorem wrongTab :
    -- the first entry for every index; one entry too few accepted; an unusable slice step ignored
    ¬TabSpec 7 (dayEntry dayStrf []) (fun i => match i with
      | .int i => if -7 ≤ i ∧ i < 7 then .inl <$> dayEntry dayStrf [] 0 else (LocTab.new.initDay []).getDay dayStrf (.int i)
      | i => (LocTab.new.initDay []).getDay dayStrf i) ∧
    ¬TabSpec 7 (dayEntry dayStrf []) (fun i => match i with
      | .int 6 => .error (.indexError "list index out of range")
      | i => (LocTab.new.initDay []).getDay dayStrf i) ∧
    ¬TabSpec 7 (dayEntry dayStrf []) (fun i => match i with
      | .slice _ _ (some 0) => .ok (.inr [])
      | i => (LocTab.new.initDay []).getDay dayStrf i) := by
  refine ⟨fun h => ?_, fun h => (nomatch h.inRange 6 (by decide) (by decide)), fun h => (nomatch h.zeroStep none none)⟩
  have := h.inRange 1 (by decide) (by decide)
  injection this with this
  injection this with this
  exact absurd (congrArg List.length this) (by decide)

theorem wrongWeekday :
    -- Sunday is 0; an invalid month gives 0; the year not substituted (a ValueError for year 0)
    ¬WeekdayIs (fun y m d => (weekday y m d).map (fun w => (w + 1) % 7)) ∧
    ¬WeekdayIs (fun y m d => if 1 ≤ m ∧ m ≤ 12 then weekday y m d else .ok 0) ∧
    ¬WeekdayIs (fun y m d => do let _ ← mkDate y m d; weekday y m d) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := (h 2001 1 1).2.2.2 (by decide) (by decide) (by decide) (by decide)
    have h2 : weekday 2001 1 1 = .ok 0 := (weekdayExact_proven 2001 1 1).2.2.2 (by decide) (by decide) (by decide) (by decide)
    simp only [h2] at this
    injection this with this
    exact absurd this (by decide)
  · exact nomatch (h 2001 13 1).2.1 ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)
  · have := (h 0 1 1).2.2.2 (by decide) (by decide) (by decide) (by decide)
    dsimp only at this
    rw [mkDate_year 0 1 1 (by decide) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩] at this
    exact nomatch this

theorem wrongTimegm :
    -- date(y, m, d) instead of date(y, m, 1); a short tuple padded with zeros; the seconds dropped
    ¬TimegmIs (fun t => do let _ ← mkDate (t.getD 0 0) (t.getD 1 0) (t.getD 2 0); timegmTuple t) ∧
    ¬TimegmIs (fun t => timegmTuple (t ++ List.replicate (6 - t.length) 0)) ∧
    ¬TimegmIs (fun t => timegmTuple (t.set 5 0)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := (h.2 1970 1 0 0 0 0 []).2.2.2 (by decide) (by decide) (by decide) (by decide)
    simp only [List.getD_cons_zero, List.getD_cons_succ] at this
    rw [mkDate_c 1970 1 0 ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩] at this
    exact nomatch this
  · have h1 := h.1 [1970, 1, 1] (by decide)
    have h2 := (timegmExact_proven.2 1970 1 1 0 0 0 []).2.2.2 (by decide) (by decide) (by decide) (by decide)
    exact nomatch h2.symm.trans h1
  · have h1 := (h.2 1970 1 1 0 0 5 []).2.2.2 (by decide) (by decide) (by decide) (by decide)
    have h2 := (timegmExact_proven.2 1970 1 1 0 0 0 []).2.2.2 (by decide) (by decide) (by decide) (by decide)
    have := h2.symm.trans h1
    injection this with this
    omega

theorem wrongInit :
    -- always 0; the value reduced mod 7; a second positional argument ignored
    ¬CalendarInitIs (fun s p k => (s.initCall p k).map (fun i => { i with firstweekday := some (.int 0) })) ∧
    ¬CalendarInitIs (fun s p k => (s.initCall p k).map (fun i => { i with firstweekday := i.firstweekday.map (fun v => match v with
      | .int i => .int (i % 7)
      | v => v) })) ∧
    ¬CalendarInitIs (fun s p k => s.initCall (p.take 1) k) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => (nomatch (h.2.1 .new (.int 1) (.int 2) [] []).2)⟩
  · have := (h.1 .new (.int 1)).2.1
    injection this with this
    exact absurd this (by decide)
  · have := (h.1 .new (.int 8)).2.1
    injection this with this
    exact absurd this (by decide)

theorem wrongIterweekdays :
    -- the week backwards; Monday first always; an exception of the property swallowed
    ¬IterweekdaysIs (fun S => genBody (do let fw ← S.firstweekday; return .ofList ((List.range 7).map (fun (j : Nat) => (fw - j) % 7)))) ∧
    ¬IterweekdaysIs (fun S => genBody (do let _ ← S.firstweekday; return .ofList [0, 1, 2, 3, 4, 5, 6])) ∧
    ¬IterweekdaysIs (fun S => match S.firstweekday with | .ok _ => CB.iterweekdays S | .error _ => .ofList []) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (((h (tieCal (.ok 0))).2 0 rfl).2.2 1 (by decide)) (by decide)
  · exact absurd (((h (tieCal (.ok 1))).2 1 rfl).2.2 0 (by decide)) (by decide)
  · exact nomatch congrArg Gen.stop ((h (tieCal (.error .stopIteration))).1 _ rfl)

/-- `self.firstweekday` is 0 until the caller sets it to 1, after the first item. -/
def fwSet : FwAt := fun k => .ok (if k = 0 then 0 else 1)

/-- `self.firstweekday` raises from the second `next()` on. -/
def fwRaise : FwAt := fun k => if k = 0 then .ok 0 else .error .stopIteration

theorem wrongItermonthdays :
    -- a month outside 1..12 yields nothing; no days at all; `days_after` computed before the yields; an exception
    -- of the second read swallowed; the property's exception of the second read out of the first `next()`
    ¬ItermonthdaysIs (fun fw y m => if 1 ≤ m ∧ m ≤ 12 then CB.itermonthdays fw y m else .ofList []) ∧
    ¬ItermonthdaysIs (fun fw y m => ⟨[], (CB.itermonthdays fw y m).stop⟩) ∧
    ¬ItermonthdaysIs (fun fw => CB.itermonthdays (fun _ => fw 0)) ∧
    ¬ItermonthdaysIs (fun fw y m => ⟨(CB.itermonthdays fw y m).items,
      if 1 ≤ m ∧ m ≤ 12 ∧ (CB.itermonthdays fw y m).items ≠ [] then none else (CB.itermonthdays fw y m).stop⟩) ∧
    ¬ItermonthdaysIs (fun fw y m => match (CB.itermonthdays fw y m).stop with
      | some e => ⟨[], some e⟩ | none => CB.itermonthdays fw y m) ∧
    -- no dates at all
    ¬Itermonthdays3Is (fun S y m => ⟨[], (CB.itermonthdays3 S y m).stop⟩) := by
  have hw : weekday 2001 1 1 = .ok 0 := by decide
  refine ⟨fun h => (nomatch congrArg Gen.stop ((h fwSet 2001 13).1 (by decide))), fun h => ?_, fun h => ?_, fun h => ?_,
    fun h => ?_, fun h => ?_⟩
  · obtain ⟨w, hw', h1, _⟩ := ((h fwSet 2001 1).2 (by decide) (by decide)).2 0 rfl
    rw [hw] at hw'; injection hw' with hw'; subst hw'
    exact nomatch h1 0 (by decide)
  · obtain ⟨w, hw', _, _, h1⟩ := ((h fwSet 2001 1).2 (by decide) (by decide)).2 0 rfl
    rw [hw] at hw'; injection hw' with hw'; subst hw'
    exact absurd (h1 1 rfl).1 (by decide)
  · obtain ⟨w, hw', _, h1, _⟩ := ((h fwRaise 2001 1).2 (by decide) (by decide)).2 0 rfl
    rw [hw] at hw'; injection hw' with hw'; subst hw'
    exact absurd (h1 .stopIteration rfl).2 (by decide)
  · obtain ⟨w, hw', _, h1, _⟩ := ((h fwRaise 2001 1).2 (by decide) (by decide)).2 0 rfl
    rw [hw] at hw'; injection hw' with hw'; subst hw'
    exact absurd (h1 .stopIteration rfl).1 (by decide)
  · obtain ⟨w, _, _, h1, _⟩ := ((h (tieCal (.ok 0)) 2001 1).2 (by decide) (by decide)).2 0 rfl
    have hb := daysInMonth_bounds 2001 1 (by decide)
    simp only [List.length_nil] at h1
    omega

/-- A calendar whose `itermonthdays` and `itermonthdays3` yield one item and raise, and whose week starts on Tuesday. -/
def oddCal : CalM :=
  { tieCal (.ok 1) with
    itermonthdays := fun _ _ => .ok ⟨[5], some .stopIteration⟩
    itermonthdays3 := fun _ _ => .ok ⟨[(2001, 1, 5)], some .stopIteration⟩
    itermonthdates := fun _ _ => .ok ⟨[(2001, 1, 5)], some .stopIteration⟩ }

theorem wrongItermonthdays24 :
    -- nothing at all; the iterator's exception swallowed; the base class's iterator instead of `self`'s
    ¬Itermonthdays2Is (fun _ _ _ => .ofList []) ∧
    ¬Itermonthdays2Is (fun S y m => ⟨(CB.itermonthdays2 S y m).items, none⟩) ∧
    ¬Itermonthdays2Is (fun S y m => CB.itermonthdays2 (tieCal S.firstweekday) y m) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact nomatch ((h oddCal 2001 1).2.2 _ 1 rfl rfl).1
  · exact nomatch ((h oddCal 2001 1).2.2 _ 1 rfl rfl).1
  · exact nomatch ((h { oddCal with itermonthdays := fun _ _ => .ok ⟨[], some .stopIteration⟩ } 2001 13).2.2 _ 1 rfl rfl).1

/-- `self.itermonthdays3` yields two items. -/
def twoCal : CalM := { tieCal (.ok 0) with itermonthdays3 := fun _ _ => .ok (.ofList [(2001, 1, 1), (2001, 1, 2)]) }

theorem wrongItermonthdays4 :
    -- nothing at all; the iterator's exception swallowed; the base class's iterator instead of `self`'s; the
    -- property read once, at the first item; one item late; an exception of a later read swallowed
    ¬Itermonthdays4Is (fun _ _ _ _ => .ofList []) ∧
    ¬Itermonthdays4Is (fun S fw y m => ⟨(CB.itermonthdays4 S fw y m).items, none⟩) ∧
    ¬Itermonthdays4Is (fun S => CB.itermonthdays4 (tieCal S.firstweekday)) ∧
    ¬Itermonthdays4Is (fun S fw => CB.itermonthdays4 S (fun _ => fw 0)) ∧
    ¬Itermonthdays4Is (fun S fw => CB.itermonthdays4 S (fun k => fw (k - 1))) ∧
    ¬Itermonthdays4Is (fun S fw y m => ⟨(CB.itermonthdays4 S fw y m).items,
      if (CB.itermonthdays4 S fw y m).items = [] then (CB.itermonthdays4 S fw y m).stop else none⟩) := by
  have hc : ∀ j < 1, (fun _ => .ok 1 : FwAt) j = .ok ((fun _ => 1 : Nat → Int) j) := fun _ _ => rfl
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact nomatch (((h oddCal (fun _ => .ok 1) 2001 1).2 _ rfl).1 (fun _ => 1) hc).1
  · exact nomatch (((h oddCal (fun _ => .ok 1) 2001 1).2 _ rfl).1 (fun _ => 1) hc).1
  · exact nomatch (((h { oddCal with itermonthdays3 := fun _ _ => .ok ⟨[], some .stopIteration⟩ }
      (fun _ => .ok 1) 2001 13).2 _ rfl).1 (fun _ => 1) (fun _ _ => rfl)).1
  · exact absurd ((((h twoCal fwSet 2001 1).2 _ rfl).1 (fun k => if k = 0 then 0 else 1) (fun _ _ => rfl)).2 1) (by decide)
  · exact absurd ((((h twoCal fwSet 2001 1).2 _ rfl).1 (fun k => if k = 0 then 0 else 1) (fun _ _ => rfl)).2 1) (by decide)
  · exact nomatch (((h twoCal fwRaise 2001 1).2 _ rfl).2 (fun _ => 0) 1 .stopIteration (by decide)
      (fun j hj => by simp [fwRaise, show j = 0 by omega]) rfl).1

theorem wrongItermonthdates :
    -- the exception for a triple that is no date swallowed; nothing yielded before it; the triples unchecked
    ¬ItermonthdatesIs (fun S y m => ⟨(CB.itermonthdates S y m).items, none⟩) ∧
    ¬ItermonthdatesIs (fun S y m => match CB.itermonthdates S y m with | ⟨l, none⟩ => ⟨l, none⟩ | ⟨_, some e⟩ => ⟨[], some e⟩) ∧
    ¬ItermonthdatesIs (fun S y m => match S.itermonthdays3 y m with | .ok g => g | .error e => .raise e) := by
  have hv : ValidDate 2001 1 5 := by decide
  have hb : mkDate 0 1 1 = .error (yearErr 0) := mkDate_year 0 1 1 (by decide) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
  let S : CalM := { oddCal with itermonthdays3 := fun _ _ => .ok ⟨[(2001, 1, 5), (0, 1, 1)], none⟩ }
  have hS := ((itermonthdatesExact_proven.1.1 S 1 1).2 _ rfl).2 [(2001, 1, 5)] (0, 1, 1) [] _ rfl
    (by intro u hu; rw [List.mem_singleton.1 hu]; exact hv) hb
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    have := ((h.1 S 1 1).2 _ rfl).2 [(2001, 1, 5)] (0, 1, 1) [] _ rfl
      (by intro u hu; rw [List.mem_singleton.1 hu]; exact hv) hb
  · exact nomatch congrArg Gen.stop this
  · simp only [hS] at this
    exact nomatch congrArg Gen.items this
  · exact nomatch congrArg Gen.stop this

theorem wrongMonthMatrix :
    -- `[]` when a date is out of range; rows of six; always `[]`
    ¬MatrixIs CalM.itermonthdates (fun S y m => match CB.monthdatescalendar S y m with | .ok r => .ok r | .error _ => .ok []) ∧
    ¬MatrixIs CalM.itermonthdays (fun S y m => do return rowsOf 6 (← (← S.itermonthdays y m).toList)) ∧
    ¬MatrixIs CalM.itermonthdays (fun _ _ _ => .ok []) := by
  let S : CalM := { oddCal with itermonthdays := fun _ _ => .ok (.ofList [1, 2, 3, 4, 5, 6, 7]) }
  refine ⟨fun h => (nomatch (h oddCal 1 1).2.1 _ _ rfl rfl), fun h => ?_, fun h => ?_⟩
  · obtain ⟨rows, h1, h2⟩ := (h S 1 1).2.2 _ rfl rfl
    injection h1 with h1
    have := h2 1
    rw [← h1] at this
    exact absurd this (by decide)
  · obtain ⟨rows, h1, h2⟩ := (h S 1 1).2.2 _ rfl rfl
    injection h1 with h1
    have := h2 0
    rw [← h1] at this
    exact absurd this (by decide)

theorem wrongYearMatrix :
    -- a month that raises left out; the width checked first; always `[]`
    ¬YearMatrixIs CalM.monthdayscalendar (fun S y w => rowsOfInt w (months12.filterMap (fun m => (S.monthdayscalendar y m).toOption))) ∧
    ¬YearMatrixIs CalM.monthdayscalendar (fun S y w => if w = 0 then .error (.valueError "range() arg 3 must not be zero")
      else CB.yeardayscalendar S y w) ∧
    ¬YearMatrixIs CalM.monthdayscalendar (fun _ _ _ => .ok []) := by
  let S : CalM := { oddCal with monthdayscalendar := fun _ _ => .error .stopIteration }
  have hn : ∀ j : Int, 1 ≤ j → j < 1 → ∃ v, S.monthdayscalendar 1 j = .ok v := fun j a b => by omega
  exact ⟨fun h => (nomatch (h S 1 1).1 1 _ (by decide) (by decide) hn rfl),
    fun h => (nomatch (h S 1 0).1 1 _ (by decide) (by decide) hn rfl),
    fun h => (nomatch (h S 1 1).1 1 _ (by decide) (by decide) hn rfl)⟩

/-- Every name but `bad` can be set; the user's locale is `user`, unusable when empty. -/
def testSys (user : String) : LocSys where
  set := fun s => if s = "" then (if user = "" then .error localeErr else .ok user) else if s = "bad" then .error localeErr else .ok s
  build := fun _ _ => .error localeErr
  names := fun s => { cNames with dayName := [s.toList] }

theorem wrongDifferentLocale :
    -- `__exit__` that does nothing; `__init__` that remembers a name; `__enter__` that forgets the old one
    ¬DifferentLocaleIs DiffLoc.init DiffLoc.enter (fun _ _ cur => (.ok (), cur)) ∧
    ¬DifferentLocaleIs (fun l => ⟨l, some "C"⟩) DiffLoc.enter DiffLoc.exit ∧
    ¬DifferentLocaleIs DiffLoc.init (fun E d cur => match d.enter E cur with | (r, _, c) => (r, d, c)) DiffLoc.exit := by
  refine ⟨fun h => ?_, fun h => (nomatch (h.1 .none).2), fun h => ?_⟩
  · have := (h.2 (testSys "u") ⟨.none, some "a"⟩ "b").2.2.2.2.2.2.2.1 "a" "a" rfl rfl
    exact absurd (congrArg Prod.snd this) (by decide)
  · have := (h.2 (testSys "u") ⟨.none, none⟩ "b").1 rfl
    exact nomatch congrArg (fun p => p.2.1.oldlocale) this

theorem wrongDefaultLocale :
    -- always the current name; `LC_TIME` left at the user's locale; 'C' when that cannot be set
    ¬GetDefaultLocaleIs (fun _ cur => (.ok cur, cur)) ∧
    ¬GetDefaultLocaleIs (fun E cur => if cur = "C" then E.setlocale (.str "") cur else (.ok cur, cur)) ∧
    ¬GetDefaultLocaleIs (fun E cur => match getDefaultLocale E cur with | (.error _, c) => (.ok "C", c) | r => r) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := congrArg Prod.fst ((h (testSys "u")).2.2.1 "u" "C" rfl rfl)
    injection this with this
    exact absurd this (by decide)
  · have := congrArg Prod.snd ((h (testSys "u")).2.2.1 "u" "C" rfl rfl)
    exact absurd this (by decide)
  · have := (h (testSys "")).2.1 localeErr rfl
    dsimp only at this
    rw [(getDefaultLocaleExact_proven (testSys "")).2.1 localeErr rfl] at this
    exact nomatch congrArg Prod.fst this

theorem wrongLocaleInit :
    -- the first weekday dropped; the locale dropped; the user's locale taken even when LC_TIME is not 'C'
    ¬LocaleInitIs (fun E s _ l cur => s.localeTextInit E (.int 0) l cur) ∧
    ¬LocaleInitIs (fun E s fw _ cur => s.localeTextInit E fw .none cur) ∧
    ¬LocaleInitIs (fun E s fw l cur => if l = .none then s.localeTextInit E fw (.str "") cur else s.localeTextInit E fw l cur) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := congrArg Prod.fst ((h (testSys "u") .new (.int 1)).1 (.str "a") "b" (by decide))
    injection this with this
    exact absurd this (by decide)
  · have := congrArg Prod.fst ((h (testSys "u") .new (.int 1)).1 (.str "a") "b" (by decide))
    injection this with this
    exact absurd this (by decide)
  · have := congrArg Prod.fst ((h (testSys "u") .new (.int 1)).2.1 "b" (by decide))
    injection this with this
    exact absurd this (by decide)

/-- `super().formatweekday` that gives the first day name. -/
def supName (N : Names) : Py Str := .ok (N.dayName.headD [])

theorem wrongUnderLocale :
    -- the names of the current locale; `LC_TIME` left changed; a locale that cannot be set ignored
    ¬UnderLocaleIs "X" supName (fun E _ cur => (supName (E.names cur), cur)) ∧
    ¬UnderLocaleIs "X" supName (fun E s cur => match s.locale with
      | none => underLocale E "X" s supName cur
      | some l => match E.setlocale l cur with
        | (.error e, c) => (.error e, c)
        | (.ok _, c) => (supName (E.names c), c)) ∧
    ¬UnderLocaleIs "X" supName (fun E s cur => match underLocale E "X" s supName cur with
      | (.error _, c) => (supName (E.names c), c)
      | r => r) := by
  let s (l : String) : CalInst := { locale := some (.str l) }
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := congrArg Prod.fst (((h (testSys "u") (s "a") "b").2.2 (.str "a") "a" "a" rfl rfl).1 rfl)
    injection this with this
    exact absurd this (by decide)
  · have := congrArg Prod.snd (((h (testSys "u") (s "a") "b").2.2 (.str "a") "a" "a" rfl rfl).1 rfl)
    exact absurd this (by decide)
  · exact nomatch congrArg Prod.fst ((h (testSys "u") (s "bad") "b").2.1 (.str "bad") _ _ rfl rfl)

theorem wrongDemoInit :
    -- `highlight_day` dropped; the first weekday dropped; the extra arguments ignored
    ¬DemoInitIs (fun s _ p k => s.demoInit .none p k) ∧
    ¬DemoInitIs (fun s hd p k => (s.demoInit hd p k).map (fun i => { i with firstweekday := some (.int 0) })) ∧
    ¬DemoInitIs (fun s hd _ _ => s.demoInit hd [] []) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := (h .new (.int 1) (.int 1) .none [] []).1
    injection this with this
    exact absurd this (by decide)
  · have := (h .new (.int 1) (.int 1) .none [] []).2.1
    injection this with this
    exact absurd this (by decide)
  · have := (h .new (.int 1) (.int 1) .none [] []).2.1
    injection this with this
    exact absurd this (by decide)

theorem wrongDemoLocaleInit :
    -- `highlight_day` dropped; the locale dropped; the first weekday dropped
    ¬DemoLocaleInitIs (fun E s _ p k cur => s.demoLocaleInit E .none p k cur) ∧
    ¬DemoLocaleInitIs (fun E s hd p k cur => s.demoLocaleInit E hd (p.take 1) k cur) ∧
    ¬DemoLocaleInitIs (fun E s hd p k cur => s.demoLocaleInit E hd (p.set 0 (.int 0)) k cur) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    have := congrArg Prod.fst ((h (testSys "u") .new (.int 1) (.int 1) (.str "a") .none [] [] "b").2.2.1.1 _ _ rfl) <;>
    injection this with this <;>
    exact absurd this (by decide)

end PyLean.CoreLibs.CalStat
