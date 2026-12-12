import PyLean.CoreLibs.CalStat.CalMain

/-!
Failure propagation of the three `formatyear` loops of `Lib/calendar.py`, call by call.

A method's calls on `self` are listed in the order the source makes them, each with its result.
`firstErr` picks the exception of the first call that raised. The theorems say that when that
call raises, `formatyear` raises that exception: no later call's exception, and no blank column or
skipped row in its place.
-/

namespace PyLean.CoreLibs.CalStat

open PyLean PyLean.Datetime

/-- The exception of the first call in the list that raised. -/
def firstErr {α : Type} : List (Py α) → Option PyExc
  | [] => none
  | .error e :: _ => some e
  | .ok _ :: r => firstErr r

theorem firstErr_append {α : Type} (a b : List (Py α)) :
    firstErr (a ++ b) = (match firstErr a with
      | some e => some e
      | none => firstErr b) := by
  induction a with
  | nil => rfl
  | cons x r ih =>
    cases x with
    | error e => rfl
    | ok v => exact ih

/-- `x` fails exactly as the first failing call of `cs` and succeeds when none fails. -/
def Tracks {α β : Type} (x : Py β) (cs : List (Py α)) : Prop :=
  (∀ e, firstErr cs = some e → x = .error e) ∧ (firstErr cs = none → ∃ v, x = .ok v)

theorem tracks_pure {α β : Type} (v : β) : Tracks (pure v : Py β) ([] : List (Py α)) := by
  refine ⟨fun e h => ?_, fun _ => ⟨v, rfl⟩⟩
  simp [firstErr] at h

theorem tracks_err {α β : Type} (e : PyExc) : Tracks (.error e : Py β) ([.error e] : List (Py α)) := by
  refine ⟨fun e' h => ?_, fun h => ?_⟩
  · simp only [firstErr, Option.some.injEq] at h
    rw [h]
  · simp [firstErr] at h

theorem tracks_self {β : Type} (x : Py β) : Tracks x [x] := by
  cases x with
  | error e => exact tracks_err e
  | ok v =>
    refine ⟨fun e' h => ?_, fun _ => ⟨v, rfl⟩⟩
    simp [firstErr] at h

theorem tracks_bind {α β γ : Type} {x : Py β} {f : β → Py γ} {cs ds : List (Py α)}
    (hx : Tracks x cs) (hf : ∀ v, x = .ok v → Tracks (f v) ds) : Tracks (x >>= f) (cs ++ ds) := by
  cases hfc : firstErr cs with
  | some e =>
    have hxe := hx.1 e hfc
    rw [hxe]
    refine ⟨fun e' h => ?_, fun h => ?_⟩
    · rw [firstErr_append, hfc] at h
      cases h
      rfl
    · rw [firstErr_append, hfc] at h
      cases h
  | none =>
    obtain ⟨v, hv⟩ := hx.2 hfc
    have T := hf v hv
    rw [hv]
    refine ⟨fun e' h => ?_, fun h => ?_⟩
    · rw [firstErr_append, hfc] at h
      exact T.1 e' h
    · rw [firstErr_append, hfc] at h
      exact T.2 h

theorem tracks_mapM {α β γ : Type} (f : α → Py β) (cs : α → List (Py γ)) :
    ∀ (xs : List α), (∀ a ∈ xs, Tracks (f a) (cs a)) → Tracks (xs.mapM f) (xs.flatMap cs)
  | [], _ => tracks_pure (α := γ) ([] : List β)
  | a :: as, h => by
    rw [List.mapM_cons, List.flatMap_cons]
    have T := tracks_mapM f cs as (fun b hb => h b (List.mem_cons_of_mem a hb))
    have H := tracks_bind (h a List.mem_cons_self) (fun v _ => tracks_bind T (fun vs _ => tracks_pure (α := γ) (v :: vs)))
    rw [List.append_nil] at H
    exact H

/-- The `StopIteration` or exception that ends an iteration, as a last call. -/
def stopCall {α : Type} : Option PyExc → List (Py α)
  | some e => [.error e]
  | none => []

theorem tracks_genMapM {α β γ : Type} (g : Gen α) (f : α → Py β) (cs : α → List (Py γ))
    (h : ∀ a ∈ g.items, Tracks (f a) (cs a)) : Tracks (g.mapM f) (g.items.flatMap cs ++ stopCall g.stop) := by
  unfold Gen.mapM
  apply tracks_bind (tracks_mapM f cs g.items h)
  intro v _
  cases g.stop with
  | some e => exact tracks_err e
  | none => exact tracks_pure v

theorem tracks_flatMap_single {α β : Type} (l : List α) (f : α → Py β) : l.flatMap (fun a => [f a]) = l.map f := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [List.flatMap_cons, ih]

/-! ## The calls of one month row (Lib/calendar.py:441-461, and :785-819) -/

/-- The calls the week lines of a month row make, in order: `max(len(cal) for cal in row)` raises
`ValueError` on an empty row; otherwise for each line `j` and each column `k`, `self.formatweek`
of week `j` of that column, or nothing (`''`, written `.ok []`) when the column has no week `j`. -/
def yearWeeksCalls (row : List (List (Gen (Int × Int)))) (fw : Nat → Gen (Int × Int) → Py Str) : List (Py Str) :=
  if row.isEmpty then [.error (.valueError "max() iterable argument is empty")]
  else (List.range ((row.map List.length).foldr max 0)).flatMap (fun j =>
    row.zipIdx.map (fun p => match p.1[j]? with
      | none => .ok []
      | some wk => fw p.2 wk))

/-- The calls of one pass of the row loop: `self.formatmonthname` for each month of the row, then
the week lines. -/
def yearRowCalls (fmn : Int → Py Str) (months : List Int) (row : List (List (Gen (Int × Int))))
    (fw : Nat → Gen (Int × Int) → Py Str) : List (Py Str) :=
  months.map fmn ++ yearWeeksCalls row fw

theorem yearHead_tracks (fmn : Int → Py Str) (months : List Int) (header : Str) (colwidth c l : Int) :
    Tracks (yearHead fmn months header colwidth c l) (months.map fmn) := by
  have H := tracks_bind (tracks_mapM fmn (fun k => [fmn k]) months (fun k _ => tracks_self (fmn k)))
    (fun v _ => tracks_pure (α := Str) (nl l ++ pyRstrip (formatstring v colwidth c) ++ nl l ++
      pyRstrip (formatstring (months.map (fun _ => header)) colwidth c) ++ nl l))
  rw [List.append_nil, tracks_flatMap_single] at H
  exact H

theorem yearWeekLine_tracks (row : List (List (Gen (Int × Int)))) (colwidth c l : Int)
    (fw : Nat → Gen (Int × Int) → Py Str) (j : Nat) :
    Tracks (yearWeekLine row colwidth c l fw j) (row.zipIdx.map (fun p => match p.1[j]? with
      | none => .ok []
      | some wk => fw p.2 wk)) := by
  have H := tracks_bind (tracks_mapM (fun p => match p.1[j]? with
      | none => pure []
      | some wk => fw p.2 wk) (fun p => [match p.1[j]? with
      | none => pure []
      | some wk => fw p.2 wk]) row.zipIdx (fun p _ => tracks_self _))
    (fun v _ => tracks_pure (α := Str) (pyRstrip (formatstring v colwidth c) ++ nl l))
  rw [List.append_nil, tracks_flatMap_single] at H
  exact H

theorem yearWeeks_tracks (row : List (List (Gen (Int × Int)))) (colwidth c l : Int)
    (fw : Nat → Gen (Int × Int) → Py Str) :
    Tracks (yearWeeks row colwidth c l fw) (yearWeeksCalls row fw) := by
  cases h : row.isEmpty with
  | true =>
    have : yearWeeks row colwidth c l fw = .error (.valueError "max() iterable argument is empty") := by
      simp only [yearWeeks, h, ite_true]
      rfl
    rw [this]
    simp only [yearWeeksCalls, h, ite_true]
    exact tracks_self _
  | false =>
    have H := tracks_bind (tracks_mapM (yearWeekLine row colwidth c l fw) _
      (List.range ((row.map List.length).foldr max 0))
      (fun j _ => yearWeekLine_tracks row colwidth c l fw j))
      (fun v _ => tracks_pure (α := Str) v.flatten)
    rw [List.append_nil] at H
    have : yearWeeks row colwidth c l fw = ((List.range ((row.map List.length).foldr max 0)).mapM
        (yearWeekLine row colwidth c l fw) >>= fun lines => pure lines.flatten) := by
      simp only [yearWeeks, h, Bool.false_eq_true, ite_false]
    rw [this]
    simp only [yearWeeksCalls, h, Bool.false_eq_true, ite_false]
    exact H

theorem yearRow_tracks (fmn : Int → Py Str) (months : List Int) (header : Str) (colwidth c l : Int)
    (row : List (List (Gen (Int × Int)))) (fw : Nat → Gen (Int × Int) → Py Str) :
    Tracks (do
      let head ← yearHead fmn months header colwidth c l
      let weeks ← yearWeeks row colwidth c l fw
      return head ++ weeks) (yearRowCalls fmn months row fw) := by
  have H := tracks_bind (yearHead_tracks fmn months header colwidth c l)
    (fun v _ => tracks_bind (yearWeeks_tracks row colwidth c l fw) (fun u _ => tracks_pure (α := Str) (v ++ u)))
  rw [List.append_nil] at H
  exact H

/-! ## `TextCalendar.formatyear`, Lib/calendar.py:426-462 -/

/-- The calls `TextCalendar.formatyear` makes on `self` after `self.formatweekheader(w)` and
`self.yeardays2calendar(theyear, m)`, in order: for each row `i` (from `enumerate`), its months
`range(m*i+1, min(m*(i+1)+1, 13))`, `self.formatmonthname(theyear, k, colwidth, False)` for each,
then the week lines with `self.formatweek(cal[j], w)`; the exception that ends the iteration of
the rows comes last. -/
def textYearCalls (S : TextM) (y w colwidth m : Int) (rows : Gen (List (List (Gen (Int × Int))))) : List (Py Str) :=
  rows.items.zipIdx.flatMap (fun p => yearRowCalls (fun k => S.formatmonthname y k colwidth false)
    (rangeI (m * (p.2 : Int) + 1) (min (m * ((p.2 : Int) + 1) + 1) 13)) p.1 (fun _ wk => S.formatweek wk w)) ++
  stopCall rows.stop

/-- For any methods: `TextCalendar.formatyear` raises the exception of the first raising call among
`self.formatmonthname`, the empty-row `ValueError` and `self.formatweek`, taken in the order the
source makes them across all rows, months, week lines and columns (and the iterator's own
exception last); with `TextFormatyearExact` (the year text, `self.formatweekheader`,
`self.yeardays2calendar`, and the text when nothing raises). -/
def TextFormatyearCalls : Prop :=
  TextFormatyearExact ∧
  ∀ (S : TextM) (y w l c m : Int) (hdr : Str) (rows : Gen (List (List (Gen (Int × Int))))) (e : PyExc),
    ReprOk y → S.formatweekheader (max 2 w) = .ok hdr → S.yeardays2calendar y m = .ok rows →
    firstErr (textYearCalls S y (max 2 w) ((max 2 w + 1) * 7 - 1) m rows) = some e →
    TC.formatyear S y w l c m = .error e

theorem textFormatyearCalls_proven : TextFormatyearCalls := by
  refine ⟨textFormatyearExact_proven, fun S y w l c m hdr rows e hy hh hr he => ?_⟩
  have T := tracks_genMapM rows.enum
    (TC.yearRow S y (max 2 w) ((max 2 w + 1) * 7 - 1) (max 2 c) (max 1 l) m hdr) _
    (fun p _ => yearRow_tracks (fun k => S.formatmonthname y k ((max 2 w + 1) * 7 - 1) false)
      (textMonthRow m (p.2 : Int)) hdr ((max 2 w + 1) * 7 - 1) (max 2 c) (max 1 l) p.1
      (fun _ wk => S.formatweek wk (max 2 w)))
  have hb := T.1 e he
  simp only [TC.formatyear, reprInt_ok' y hy, hh, hr, bind, Except.bind, hb]

/-! ## `_CLIDemoCalendar.formatyear`, Lib/calendar.py:768-820 -/

/-- The calls `_CLIDemoCalendar.formatyear` makes on `self` after `self._get_theme()`,
`self.formatweekheader(w)` and `self.yeardays2calendar(theyear, m)`, in order: as
`textYearCalls`, with `self.formatweek(cal[j], w, highlight_day=d)` where `d` is
`highlight_day.day` in the column `months.index(highlight_day.month)` of the highlighted year and
`None` elsewhere. -/
def demoYearCalls (S : DemoM) (y w colwidth m : Int) (rows : Gen (List (List (Gen (Int × Int))))) : List (Py Str) :=
  rows.items.zipIdx.flatMap (fun p => yearRowCalls (fun k => S.formatmonthname y k colwidth false)
    (rangeI (m * (p.2 : Int) + 1) (min (m * ((p.2 : Int) + 1) + 1) 13)) p.1
    (fun k wk => S.formatweek wk w (colDay S.highlightDay
      (monthPos S.highlightDay y (rangeI (m * (p.2 : Int) + 1) (min (m * ((p.2 : Int) + 1) + 1) 13))) k))) ++
  stopCall rows.stop

/-- For any methods: `_CLIDemoCalendar.formatyear` raises the exception of the first raising call
among `self.formatmonthname`, the empty-row `ValueError` and `self.formatweek(..., highlight_day=d)`,
in the order the source makes them (and the iterator's own exception last); with
`DemoFormatyearExact` (`self._get_theme()`, the year, `self.formatweekheader`,
`self.yeardays2calendar`, and the text when nothing raises). -/
def DemoFormatyearCalls : Prop :=
  DemoFormatyearExact ∧
  ∀ (S : DemoM) (t : Ansi) (y w l c m : Int) (hdr : Str) (rows : Gen (List (List (Gen (Int × Int))))) (e : PyExc),
    S.getTheme = .ok t → ReprOk y → S.formatweekheader (max 2 w) = .ok hdr → S.yeardays2calendar y m = .ok rows →
    firstErr (demoYearCalls S y (max 2 w) ((max 2 w + 1) * 7 - 1) m rows) = some e →
    DC.formatyear S y w l c m = .error e

theorem demoFormatyearCalls_proven : DemoFormatyearCalls := by
  refine ⟨demoFormatyearExact_proven, fun S t y w l c m hdr rows e ht hy hh hr he => ?_⟩
  have T := tracks_genMapM rows.enum
    (DC.yearRow S y (max 2 w) ((max 2 w + 1) * 7 - 1) (max 2 c) (max 1 l) m hdr) _
    (fun p _ => yearRow_tracks (fun k => S.formatmonthname y k ((max 2 w + 1) * 7 - 1) false)
      (textMonthRow m (p.2 : Int)) hdr ((max 2 w + 1) * 7 - 1) (max 2 c) (max 1 l) p.1
      (fun k wk => S.formatweek wk (max 2 w) (colDay S.highlightDay
        (monthPos S.highlightDay y (textMonthRow m (p.2 : Int))) k)))
  have hb := T.1 e he
  simp only [DC.formatyear, ht, reprInt_ok' y hy, hh, hr, bind, Except.bind, hb]

/-! ## `HTMLCalendar.formatyear`, Lib/calendar.py:555-575 -/

theorem flatMap_map_eq {α β γ : Type} (l : List α) (g : α → List β) (F : β → γ) :
    l.flatMap (fun i => (g i).map F) = ((l.map g).flatten).map F := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [List.flatMap_cons, ih]

/-- For any methods: `HTMLCalendar.formatyear(y, width)` calls `self.formatmonth(y, k,
withyear=False)` for `k` = 1, 2, ..., 12 in that order (after `str(width)` and `str(year)`), and
raises the exception of the first of them that raises; with `HtmlFormatyearExact` (the two `str`
calls and the table when nothing raises). -/
def HtmlFormatyearCalls : Prop :=
  HtmlFormatyearExact ∧
  ∀ (S : HtmlM) (y width : Int) (e : PyExc), ReprOk (max width 1) → ReprOk y →
    firstErr ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12].map (fun k => S.formatmonth y k false)) = some e →
    HC.formatyear S y width = .error e

theorem htmlFormatyearCalls_proven : HtmlFormatyearCalls := by
  refine ⟨htmlFormatyearExact_proven, fun S y width e hw hy he => ?_⟩
  have TC' : ∀ i, Tracks (HC.yearRow S y (max width 1) i)
      ((rangeI i (min (i + max width 1) 13)).map (fun k => S.formatmonth y k false)) := by
    intro i
    have H := tracks_bind (tracks_mapM (HC.yearCell S y) (fun k => [S.formatmonth y k false])
      (rangeI i (min (i + max width 1) 13)) (fun k _ => by
        have H1 := tracks_bind (tracks_self (S.formatmonth y k false))
          (fun t _ => tracks_pure (α := Str) (lit "<td>" ++ t ++ lit "</td>"))
        rw [List.append_nil] at H1
        exact H1))
      (fun v _ => tracks_pure (α := Str) (lit "<tr>" ++ v.flatten ++ lit "</tr>"))
    rw [List.append_nil, tracks_flatMap_single] at H
    exact H
  have T := tracks_mapM (HC.yearRow S y (max width 1)) _ (rangeStep 1 13 (max width 1)) (fun i _ => TC' i)
  have hm : (rangeStep 1 13 (max width 1)).flatMap (fun i => (rangeI i (min (i + max width 1) 13)).map
      (fun k => S.formatmonth y k false)) = months12.map (fun k => S.formatmonth y k false) := by
    rw [flatMap_map_eq]
    have := (htmlYearMonths_proven (max width 1) (by omega)).1
    unfold htmlMonthRows at this
    rw [this]
  rw [hm] at T
  have hb := T.1 e he
  simp only [HC.formatyear, reprInt_ok' _ hw, reprInt_ok' y hy, bind, Except.bind, hb]

end PyLean.CoreLibs.CalStat
