import PyLean.CoreLibs.CalStat.CalCalls

/-!
The complete call logs of `TextCalendar.formatyear` and `_CLIDemoCalendar.formatyear`
(Lib/calendar.py:426-462 and :768-820).

`TC.formatyearL` and `DC.formatyearL` (CalDisp.lean) are the bodies with every call on `self`
recorded, with all its arguments. A *plan* lists, in source order, every call the source makes on
`self` and every point where it raises without one (the `ValueError` of `max()` on an empty row, the
exception that ends the iteration of the rows). `runPlan` walks the plan with the exceptions the
calls raise: the calls it passes, up to and including the first that raises, and that exception.
The theorems say the recorded log is exactly that list (no call left out, none added, none
reordered, each with its arguments), the outcome is that exception, and when nothing raises it is
the text built from the values the calls returned. `.2` of the logged body is the unlogged model
(`tcFormatyearL_snd`), so the earlier theorems about `TC.formatyear` describe the same function.
-/

namespace PyLean.CoreLibs.CalStat

open PyLean PyLean.Datetime

/-! ## Plans -/

/-- A step of a plan: a call on `self`, or a point where the body raises `e` without one. -/
inductive Step (ε : Type) where
  | call (ev : ε)
  | raise (e : PyExc)

/-- The calls of `plan` up to and including the first that raises (by `err`), and the exception that
ends the plan: that call's, or that of a `raise` step reached first. -/
def runPlan {ε : Type} (err : ε → Option PyExc) : List (Step ε) → List ε × Option PyExc
  | [] => ([], none)
  | .raise e :: _ => ([], some e)
  | .call ev :: r =>
    match err ev with
    | some e => ([ev], some e)
    | none => let t := runPlan err r; (ev :: t.1, t.2)

/-- The log and outcome a plan run gives: its exception, or the value `v`. -/
def planOut {ε α : Type} (r : List ε × Option PyExc) (v : α) : List ε × Py α :=
  (r.1, match r.2 with
    | some e => .error e
    | none => .ok v)

/-- The exception of an outcome. -/
def pyErr {α : Type} : Py α → Option PyExc
  | .error e => some e
  | .ok _ => none

/-- The value of an outcome (only read when it succeeded). -/
def okVal {α : Type} [Inhabited α] : Py α → α
  | .ok v => v
  | .error _ => default

/-- The exception that ends an iteration, as the last step of a plan. -/
def stopPlan {ε : Type} : Option PyExc → List (Step ε)
  | some e => [.raise e]
  | none => []

theorem runPlan_append {ε : Type} (err : ε → Option PyExc) (p q : List (Step ε)) :
    runPlan err (p ++ q) = (match (runPlan err p).2 with
      | some _ => runPlan err p
      | none => ((runPlan err p).1 ++ (runPlan err q).1, (runPlan err q).2)) := by
  induction p with
  | nil => simp [runPlan]
  | cons s r ih =>
    cases s with
    | raise e => simp [runPlan]
    | call ev =>
      cases h : err ev with
      | some e => simp [runPlan, h]
      | none =>
        simp only [List.cons_append, runPlan, h, ih]
        cases hr : (runPlan err r).2 <;> simp [hr]

/-- `x` records the calls of `plan` and has its outcome, with value `v` when nothing raises. -/
def Follows {ε α : Type} (err : ε → Option PyExc) (x : Logged ε α) (plan : List (Step ε)) (v : α) : Prop :=
  x = planOut (runPlan err plan) v

theorem follows_pure' {ε α : Type} (err : ε → Option PyExc) (v : α) :
    Follows err (Logged.pure' v : Logged ε α) [] v := rfl

theorem follows_pure {ε α : Type} (err : ε → Option PyExc) (v : α) :
    Follows err (pure v : Logged ε α) [] v := rfl

theorem follows_raise {ε α : Type} (err : ε → Option PyExc) (e : PyExc) (v : α) :
    Follows err (Logged.lift (.error e) : Logged ε α) [.raise e] v := rfl

theorem follows_call {ε α : Type} [Inhabited α] (err : ε → Option PyExc) (ev : ε) (r : Py α)
    (h : err ev = pyErr r) : Follows err (Logged.call ev r) [.call ev] (okVal r) := by
  cases r with
  | error e => (simp only [Follows, Logged.call, planOut, runPlan, h, pyErr]) <;> rfl
  | ok v => (simp only [Follows, Logged.call, planOut, runPlan, h, pyErr, okVal]) <;> rfl

theorem follows_bind' {ε α β : Type} {err : ε → Option PyExc} {x : Logged ε α} {f : α → Logged ε β}
    {p q : List (Step ε)} {v : α} {u : β} (hx : Follows err x p v) (hf : Follows err (f v) q u) :
    Follows err (Logged.bind' x f) (p ++ q) u := by
  unfold Follows at *
  rw [hx, runPlan_append]
  cases h : (runPlan err p).2 with
  | some e => (simp only [Logged.bind', planOut, h]) <;> rfl
  | none =>
    simp only [Logged.bind', planOut, h]
    rw [hf]
    rfl

theorem follows_bind {ε α β : Type} {err : ε → Option PyExc} {x : Logged ε α} {f : α → Logged ε β}
    {p q : List (Step ε)} {v : α} {u : β} (hx : Follows err x p v) (hf : Follows err (f v) q u) :
    Follows err (x >>= f) (p ++ q) u := follows_bind' hx hf

theorem follows_bind_pure {ε α β : Type} {err : ε → Option PyExc} {x : Logged ε α} {p : List (Step ε)} {v : α}
    (hx : Follows err x p v) (g : α → β) : Follows err (x >>= fun a => pure (g a)) p (g v) := by
  have H := follows_bind (f := fun a => pure (g a)) hx (follows_pure err (g v))
  rwa [List.append_nil] at H

theorem follows_mapM {ε α β : Type} (err : ε → Option PyExc) (f : α → Logged ε β) (P : α → List (Step ε))
    (V : α → β) : ∀ (xs : List α), (∀ a ∈ xs, Follows err (f a) (P a) (V a)) →
    Follows err (Logged.mapM f xs) (xs.flatMap P) (xs.map V)
  | [], _ => rfl
  | a :: as, h => by
    have h1 := h a List.mem_cons_self
    have h2 := follows_mapM err f P V as (fun b hb => h b (List.mem_cons_of_mem a hb))
    have H := follows_bind' (f := fun b => Logged.bind' (Logged.mapM f as) (fun bs => Logged.pure' (b :: bs))) h1
      (follows_bind' (f := fun bs => Logged.pure' (V a :: bs)) h2 (follows_pure' err (V a :: as.map V)))
    rw [List.append_nil] at H
    exact H

theorem follows_genMapML {ε α β : Type} (err : ε → Option PyExc) (g : Gen α) (f : α → Logged ε β)
    (P : α → List (Step ε)) (V : α → β) (h : ∀ a ∈ g.items, Follows err (f a) (P a) (V a)) :
    Follows err (g.mapML f) (g.items.flatMap P ++ stopPlan g.stop) (g.items.map V) := by
  unfold Gen.mapML
  have H := follows_mapM err f P V g.items h
  cases hs : g.stop with
  | some e => exact follows_bind H (follows_raise err e _)
  | none => exact follows_bind H (follows_pure err _)

theorem flatMap_toList {α β : Type} (l : List α) (f : α → Option β) :
    l.flatMap (fun a => (f a).toList) = l.filterMap f := by
  induction l with
  | nil => rfl
  | cons a as ih => cases h : f a <;> simp [h, ih]

theorem flatMap_single {α β : Type} (l : List α) (f : α → β) : l.flatMap (fun a => [f a]) = l.map f := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [List.flatMap_cons, ih]

/-! ## The calls of one month row -/

/-- The calls of the week lines of a month row, Lib/calendar.py:450-461 (and :807-819), in order:
`max(len(cal) for cal in row)` raises `ValueError` on an empty row, before any; otherwise for each
line `j` and each column `k` whose month has a week `j`, `self.formatweek` of it (`fwEv k wk`). -/
def weeksPlan {ε : Type} (row : List (List (Gen (Int × Int)))) (fwEv : Nat → Gen (Int × Int) → ε) :
    List (Step ε) :=
  if row.isEmpty then [.raise (.valueError "max() iterable argument is empty")]
  else (List.range ((row.map List.length).foldr max 0)).flatMap (fun j =>
    row.zipIdx.filterMap (fun p => p.1[j]?.map (fun wk => .call (fwEv p.2 wk))))

/-- The calls of one pass of the row loop: `self.formatmonthname` of each month of the row, in
order, then the week lines. -/
def rowPlan {ε : Type} (fmnEv : Int → ε) (months : List Int) (row : List (List (Gen (Int × Int))))
    (fwEv : Nat → Gen (Int × Int) → ε) : List (Step ε) :=
  months.map (fun k => .call (fmnEv k)) ++ weeksPlan row fwEv

theorem follows_yearHeadL {ε : Type} (err : ε → Option PyExc) (fmnEv : Int → ε) (fmn : Int → Py Str)
    (months : List Int) (header : Str) (cw c l : Int) (h : ∀ k, err (fmnEv k) = pyErr (fmn k)) :
    Follows err (yearHeadL (fun k => Logged.call (fmnEv k) (fmn k)) months header cw c l)
      (months.map (fun k => .call (fmnEv k))) (yearHeadSpec (months.map (fun k => okVal (fmn k))) months header cw c l) := by
  have H := follows_bind_pure (follows_mapM err (fun k => Logged.call (fmnEv k) (fmn k)) (fun k => [.call (fmnEv k)])
    (fun k => okVal (fmn k)) months (fun k _ => follows_call err (fmnEv k) (fmn k) (h k)))
    (fun names => nl l ++ pyRstrip (formatstring names cw c) ++ nl l ++
      pyRstrip (formatstring (months.map (fun _ => header)) cw c) ++ nl l)
  rw [flatMap_single] at H
  exact H

theorem follows_yearWeeksL {ε : Type} (err : ε → Option PyExc) (fwEv : Nat → Gen (Int × Int) → ε)
    (fw : Nat → Gen (Int × Int) → Py Str) (row : List (List (Gen (Int × Int)))) (cw c l : Int)
    (h : ∀ k wk, err (fwEv k wk) = pyErr (fw k wk)) :
    Follows err (yearWeeksL row cw c l (fun k wk => Logged.call (fwEv k wk) (fw k wk)))
      (weeksPlan row fwEv) (yearWeeksSpec row (fun k wk => okVal (fw k wk)) cw c l) := by
  unfold yearWeeksL weeksPlan
  cases he : row.isEmpty with
  | true => exact follows_raise err _ _
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    have HL : ∀ j ∈ List.range ((row.map List.length).foldr max 0),
        Follows err (yearWeekLineL row cw c l (fun k wk => Logged.call (fwEv k wk) (fw k wk)) j)
          (row.zipIdx.filterMap (fun p => p.1[j]?.map (fun wk => .call (fwEv p.2 wk))))
          (pyRstrip (formatstring (row.zipIdx.map (wkAt (fun k wk => okVal (fw k wk)) j)) cw c) ++ nl l) := by
      intro j _
      have HE : ∀ p ∈ row.zipIdx, Follows err
          (match p.1[j]? with
            | none => pure []
            | some wk => Logged.call (fwEv p.2 wk) (fw p.2 wk))
          ((p.1[j]?.map (fun wk => Step.call (fwEv p.2 wk))).toList)
          (wkAt (fun k wk => okVal (fw k wk)) j p) := by
        intro p _
        unfold wkAt
        cases p.1[j]? with
        | none => exact follows_pure err _
        | some wk => exact follows_call err _ _ (h p.2 wk)
      have H := follows_bind_pure (follows_mapM err _ _ _ row.zipIdx HE)
        (fun weeks => pyRstrip (formatstring weeks cw c) ++ nl l)
      rw [flatMap_toList] at H
      exact H
    have H := follows_bind_pure (follows_mapM err _ _ _ _ HL) (fun lines => lines.flatten)
    exact H

theorem follows_yearRow {ε : Type} (err : ε → Option PyExc) (fmnEv : Int → ε) (fmn : Int → Py Str)
    (fwEv : Nat → Gen (Int × Int) → ε) (fw : Nat → Gen (Int × Int) → Py Str)
    (months : List Int) (header : Str) (row : List (List (Gen (Int × Int)))) (cw c l : Int)
    (h1 : ∀ k, err (fmnEv k) = pyErr (fmn k)) (h2 : ∀ k wk, err (fwEv k wk) = pyErr (fw k wk)) :
    Follows err (do
        let head ← yearHeadL (fun k => Logged.call (fmnEv k) (fmn k)) months header cw c l
        let weeks ← yearWeeksL row cw c l (fun k wk => Logged.call (fwEv k wk) (fw k wk))
        return head ++ weeks)
      (rowPlan fmnEv months row fwEv)
      (yearHeadSpec (months.map (fun k => okVal (fmn k))) months header cw c l ++
        yearWeeksSpec row (fun k wk => okVal (fw k wk)) cw c l) :=
  follows_bind (follows_yearHeadL err fmnEv fmn months header cw c l h1)
    (follows_bind_pure (follows_yearWeeksL err fwEv fw row cw c l h2) _)

/-! ## `TextCalendar.formatyear`, Lib/calendar.py:426-462 -/

/-- The exception a call on `S` raises. -/
def TCall.err (S : TextM) : TCall → Option PyExc
  | .formatweekheader w => pyErr (S.formatweekheader w)
  | .yeardays2calendar y m => pyErr (S.yeardays2calendar y m)
  | .formatmonthname y k cw wy => pyErr (S.formatmonthname y k cw wy)
  | .formatweek wk w => pyErr (S.formatweek wk w)

/-- Every call `TextCalendar.formatyear` makes on `self` after `self.yeardays2calendar(theyear, m)`
returned `rows`, in source order: for each row `i` (from `enumerate`), its months
`range(m*i+1, min(m*(i+1)+1, 13))`, `self.formatmonthname(theyear, k, colwidth, False)` for each,
then the week lines with `self.formatweek(cal[j], w)`; the iterator's own exception ends it. -/
def textYearPlan (y w cw m : Int) (rows : Gen (List (List (Gen (Int × Int))))) : List (Step TCall) :=
  rows.items.zipIdx.flatMap (fun p => rowPlan (fun k => .formatmonthname y k cw false) (textMonthRow m p.2) p.1
    (fun _ wk => .formatweek wk w)) ++ stopPlan rows.stop

/-- For any methods: the calls `TextCalendar.formatyear(theyear, w, l, c, m)` makes on `self`,
each with all its arguments, are exactly, in this order, `self.formatweekheader(w)` (after the
year line: a year past 4300 digits raises first, with no call), `self.yeardays2calendar(theyear,
m)`, then the calls of `textYearPlan`, up to and including the first that raises, and nothing
else; the outcome is that exception (or the empty-row `ValueError` or the iterator's exception
when reached first), and when nothing raises it is the year line and, per row, the names and
headers lines and the week lines built from the values those calls returned. -/
def TextFormatyearLog : Prop :=
  ∀ (S : TextM) (y w l c m : Int),
    TC.formatyearL S y w l c m =
      thenL (reprInt y) (fun yr =>
        match S.formatweekheader (max 2 w) with
        | .error e => ([.formatweekheader (max 2 w)], .error e)
        | .ok hdr =>
          match S.yeardays2calendar y m with
          | .error e => ([.formatweekheader (max 2 w), .yeardays2calendar y m], .error e)
          | .ok rows =>
            let cw := (max 2 w + 1) * 7 - 1
            let r := runPlan (TCall.err S) (textYearPlan y (max 2 w) cw m rows)
            planOut ([.formatweekheader (max 2 w), .yeardays2calendar y m] ++ r.1, r.2)
              (pyRstrip (center yr (cw * m + max 2 c * (m - 1))) ++ nl (max 1 l) ++
                (rows.items.zipIdx.map (fun p =>
                  yearHeadSpec ((textMonthRow m p.2).map (fun k => okVal (S.formatmonthname y k cw false)))
                    (textMonthRow m p.2) hdr cw (max 2 c) (max 1 l) ++
                  yearWeeksSpec p.1 (fun _ wk => okVal (S.formatweek wk (max 2 w))) cw (max 2 c) (max 1 l))).flatten))

theorem call_ok_bind {ε α β : Type} (ev : ε) (v : α) (f : α → Logged ε β) :
    (Logged.call ev (.ok v) >>= f) = (ev :: (f v).1, (f v).2) := rfl

theorem call_err_bind {ε α β : Type} (ev : ε) (e : PyExc) (f : α → Logged ε β) :
    (Logged.call ev (.error e) >>= f) = ([ev], .error e) := rfl

theorem textFormatyearLog_proven : TextFormatyearLog := by
  intro S y w l c m
  unfold TC.formatyearL
  simp only [Logged.lift_bind]
  cases hy : reprInt y with
  | error e => rfl
  | ok yr =>
    simp only [thenL]
    cases hh : S.formatweekheader (max 2 w) with
    | error e => exact call_err_bind _ _ _
    | ok hdr =>
      cases hr : S.yeardays2calendar y m with
      | error e => rw [call_ok_bind, call_err_bind]
      | ok rows =>
        rw [call_ok_bind, call_ok_bind]
        have H := follows_bind_pure (follows_genMapML (TCall.err S) rows.enum
          (TC.yearRowL S y (max 2 w) ((max 2 w + 1) * 7 - 1) (max 2 c) (max 1 l) m hdr)
          (fun p => rowPlan (fun k => TCall.formatmonthname y k ((max 2 w + 1) * 7 - 1) false) (textMonthRow m p.2) p.1
            (fun _ wk => TCall.formatweek wk (max 2 w)))
          (fun p => yearHeadSpec ((textMonthRow m p.2).map
              (fun k => okVal (S.formatmonthname y k ((max 2 w + 1) * 7 - 1) false)))
              (textMonthRow m p.2) hdr ((max 2 w + 1) * 7 - 1) (max 2 c) (max 1 l) ++
            yearWeeksSpec p.1 (fun _ wk => okVal (S.formatweek wk (max 2 w))) ((max 2 w + 1) * 7 - 1) (max 2 c) (max 1 l))
          (fun p _ => follows_yearRow (TCall.err S) _ _ _ _ _ hdr p.1 _ _ _ (fun _ => rfl) (fun _ _ => rfl)))
          (fun body => pyRstrip (center yr (((max 2 w + 1) * 7 - 1) * m + max 2 c * (m - 1))) ++ nl (max 1 l) ++
            body.flatten)
        unfold Follows at H
        rw [H]
        rfl

/-! ## `_CLIDemoCalendar.formatyear`, Lib/calendar.py:768-820 -/

/-- The exception a call on `S` raises. -/
def DCall.err (S : DemoM) : DCall → Option PyExc
  | .getTheme => pyErr S.getTheme
  | .formatweekheader w => pyErr (S.formatweekheader w)
  | .yeardays2calendar y m => pyErr (S.yeardays2calendar y m)
  | .formatmonthname y k cw wy => pyErr (S.formatmonthname y k cw wy)
  | .formatweek wk w hd => pyErr (S.formatweek wk w hd)

/-- As `textYearPlan`, with `self.formatweek(cal[j], w, highlight_day=d)`, where `d` is
`highlight_day.day` in the column `months.index(highlight_day.month)` when `highlight_day` is in this
row's months of `theyear` (Lib/calendar.py:795-814), and `None` in every other column. -/
def demoYearPlan (hl : Highlight) (y w cw m : Int) (rows : Gen (List (List (Gen (Int × Int))))) :
    List (Step DCall) :=
  rows.items.zipIdx.flatMap (fun p => rowPlan (fun k => .formatmonthname y k cw false) (textMonthRow m p.2) p.1
    (fun k wk => .formatweek wk w (colDay hl (monthPos hl y (textMonthRow m p.2)) k))) ++ stopPlan rows.stop

/-- For any methods: the calls `_CLIDemoCalendar.formatyear(theyear, w, l, c, m)` makes on
`self` are exactly, in this order, `self._get_theme()`, `self.formatweekheader(w)` (after the year
line), `self.yeardays2calendar(theyear, m)` and the calls of `demoYearPlan`, up to and including the
first that raises, and nothing else; the outcome is that exception, or the year line in the
theme's header colour and the rows built from the values the calls returned. -/
def DemoFormatyearLog : Prop :=
  ∀ (S : DemoM) (y w l c m : Int),
    DC.formatyearL S y w l c m =
      match S.getTheme with
      | .error e => ([.getTheme], .error e)
      | .ok t =>
        match reprInt y with
        | .error e => ([.getTheme], .error e)
        | .ok yr =>
          match S.formatweekheader (max 2 w) with
          | .error e => ([.getTheme, .formatweekheader (max 2 w)], .error e)
          | .ok hdr =>
            match S.yeardays2calendar y m with
            | .error e => ([.getTheme, .formatweekheader (max 2 w), .yeardays2calendar y m], .error e)
            | .ok rows =>
              let cw := (max 2 w + 1) * 7 - 1
              let r := runPlan (DCall.err S) (demoYearPlan S.highlightDay y (max 2 w) cw m rows)
              planOut ([.getTheme, .formatweekheader (max 2 w), .yeardays2calendar y m] ++ r.1, r.2)
                (t.header ++ pyRstrip (center yr (cw * m + max 2 c * (m - 1))) ++ t.reset ++ nl (max 1 l) ++
                  (rows.items.zipIdx.map (fun p =>
                    yearHeadSpec ((textMonthRow m p.2).map (fun k => okVal (S.formatmonthname y k cw false)))
                      (textMonthRow m p.2) hdr cw (max 2 c) (max 1 l) ++
                    yearWeeksSpec p.1 (fun k wk => okVal (S.formatweek wk (max 2 w)
                      (colDay S.highlightDay (monthPos S.highlightDay y (textMonthRow m p.2)) k)))
                      cw (max 2 c) (max 1 l))).flatten)

theorem demoFormatyearLog_proven : DemoFormatyearLog := by
  intro S y w l c m
  unfold DC.formatyearL
  cases ht : S.getTheme with
  | error e => exact call_err_bind _ _ _
  | ok t =>
    rw [call_ok_bind]
    simp only [Logged.lift_bind]
    cases hy : reprInt y with
    | error e => rfl
    | ok yr =>
      simp only [thenL]
      cases hh : S.formatweekheader (max 2 w) with
      | error e => rw [call_err_bind]
      | ok hdr =>
        cases hr : S.yeardays2calendar y m with
        | error e => rw [call_ok_bind, call_err_bind]
        | ok rows =>
          rw [call_ok_bind, call_ok_bind]
          have H := follows_bind_pure (follows_genMapML (DCall.err S) rows.enum
            (DC.yearRowL S y (max 2 w) ((max 2 w + 1) * 7 - 1) (max 2 c) (max 1 l) m hdr)
            (fun p => rowPlan (fun k => DCall.formatmonthname y k ((max 2 w + 1) * 7 - 1) false) (textMonthRow m p.2) p.1
              (fun k wk => DCall.formatweek wk (max 2 w) (colDay S.highlightDay (monthPos S.highlightDay y (textMonthRow m p.2)) k)))
            (fun p => yearHeadSpec ((textMonthRow m p.2).map
                (fun k => okVal (S.formatmonthname y k ((max 2 w + 1) * 7 - 1) false)))
                (textMonthRow m p.2) hdr ((max 2 w + 1) * 7 - 1) (max 2 c) (max 1 l) ++
              yearWeeksSpec p.1 (fun k wk => okVal (S.formatweek wk (max 2 w)
                (colDay S.highlightDay (monthPos S.highlightDay y (textMonthRow m p.2)) k)))
                ((max 2 w + 1) * 7 - 1) (max 2 c) (max 1 l))
            (fun p _ => follows_yearRow (DCall.err S) _ _ _ _ _ hdr p.1 _ _ _ (fun _ => rfl) (fun _ _ => rfl)))
            (fun body => t.header ++ pyRstrip (center yr (((max 2 w + 1) * 7 - 1) * m + max 2 c * (m - 1))) ++
              t.reset ++ nl (max 1 l) ++ body.flatten)
          unfold Follows at H
          rw [H]
          rfl

/-! ## The logged bodies have the outcomes of the unlogged ones -/

theorem Logged.bind_snd {ε α β : Type} (x : Logged ε α) (f : α → Logged ε β) :
    (x >>= f).2 = (x.2 >>= fun v => (f v).2) := by
  show (Logged.bind' x f).2 = _
  unfold Logged.bind'
  cases x.2 <;> rfl

theorem Logged.mapM_snd {ε α β : Type} (f : α → Logged ε β) :
    ∀ (xs : List α), (Logged.mapM f xs).2 = xs.mapM (fun a => (f a).2)
  | [] => rfl
  | a :: as => by
    rw [List.mapM_cons]
    show (Logged.bind' (f a) _).2 = _
    unfold Logged.bind'
    cases h : (f a).2 with
    | error e => rfl
    | ok b =>
      show (Logged.bind' (Logged.mapM f as) _).2 = _
      unfold Logged.bind'
      rw [Logged.mapM_snd f as]
      cases List.mapM (fun a => (f a).2) as <;> rfl

theorem genMapML_snd {ε α β : Type} (g : Gen α) (f : α → Logged ε β) :
    (g.mapML f).2 = g.mapM (fun a => (f a).2) := by
  unfold Gen.mapML Gen.mapM
  rw [Logged.bind_snd, Logged.mapM_snd]
  cases g.stop <;> rfl

theorem yearHeadL_snd {ε : Type} (fmnEv : Int → ε) (fmn : Int → Py Str) (months : List Int) (header : Str)
    (cw c l : Int) : (yearHeadL (fun k => Logged.call (fmnEv k) (fmn k)) months header cw c l).2 =
      yearHead fmn months header cw c l := by
  unfold yearHeadL yearHead
  rw [Logged.bind_snd, Logged.mapM_snd]
  rfl

theorem yearWeeksL_snd {ε : Type} (fwEv : Nat → Gen (Int × Int) → ε) (fw : Nat → Gen (Int × Int) → Py Str)
    (row : List (List (Gen (Int × Int)))) (cw c l : Int) :
    (yearWeeksL row cw c l (fun k wk => Logged.call (fwEv k wk) (fw k wk))).2 = yearWeeks row cw c l fw := by
  unfold yearWeeksL yearWeeks
  cases he : row.isEmpty with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    rw [Logged.bind_snd, Logged.mapM_snd]
    have : ∀ j, (yearWeekLineL row cw c l (fun k wk => Logged.call (fwEv k wk) (fw k wk)) j).2 =
        yearWeekLine row cw c l fw j := by
      intro j
      unfold yearWeekLineL yearWeekLine
      rw [Logged.bind_snd, Logged.mapM_snd]
      congr 1
      congr 1
      funext p
      cases p.1[j]? <;> rfl
    simp only [this]
    rfl

theorem tcYearRowL_snd (S : TextM) (y w cw c l m : Int) (hdr : Str) (p : List (List (Gen (Int × Int))) × Nat) :
    (TC.yearRowL S y w cw c l m hdr p).2 = TC.yearRow S y w cw c l m hdr p := by
  unfold TC.yearRowL TC.yearRow
  simp only [Logged.bind_snd, yearHeadL_snd, yearWeeksL_snd]
  rfl

theorem dcYearRowL_snd (S : DemoM) (y w cw c l m : Int) (hdr : Str) (p : List (List (Gen (Int × Int))) × Nat) :
    (DC.yearRowL S y w cw c l m hdr p).2 = DC.yearRow S y w cw c l m hdr p := by
  unfold DC.yearRowL DC.yearRow
  simp only [Logged.bind_snd, yearHeadL_snd, yearWeeksL_snd]
  rfl

theorem tcFormatyearL_snd (S : TextM) (y w l c m : Int) :
    (TC.formatyearL S y w l c m).2 = TC.formatyear S y w l c m := by
  unfold TC.formatyearL TC.formatyear
  simp only [Logged.bind_snd, genMapML_snd, tcYearRowL_snd]
  rfl

theorem dcFormatyearL_snd (S : DemoM) (y w l c m : Int) :
    (DC.formatyearL S y w l c m).2 = DC.formatyear S y w l c m := by
  unfold DC.formatyearL DC.formatyear
  simp only [Logged.bind_snd, genMapML_snd, dcYearRowL_snd]
  rfl

/-- The complete call log of `TextCalendar.formatyear` (`TextFormatyearLog`), its outcome being the
model `TC.formatyear`, with `TextFormatyearExact` (the text for a `TextCalendar`, and `pryear`). -/
def TextFormatyearComplete : Prop :=
  TextFormatyearLog ∧
  (∀ (S : TextM) (y w l c m : Int), (TC.formatyearL S y w l c m).2 = TC.formatyear S y w l c m) ∧
  TextFormatyearExact

theorem textFormatyearComplete_proven : TextFormatyearComplete :=
  ⟨textFormatyearLog_proven, tcFormatyearL_snd, textFormatyearExact_proven⟩

/-- The complete call log of `_CLIDemoCalendar.formatyear` (`DemoFormatyearLog`), its outcome
being the model `DC.formatyear`, with `DemoFormatyearExact` (the coloured text for a
`_CLIDemoCalendar`). -/
def DemoFormatyearComplete : Prop :=
  DemoFormatyearLog ∧
  (∀ (S : DemoM) (y w l c m : Int), (DC.formatyearL S y w l c m).2 = DC.formatyear S y w l c m) ∧
  DemoFormatyearExact

theorem demoFormatyearComplete_proven : DemoFormatyearComplete :=
  ⟨demoFormatyearLog_proven, dcFormatyearL_snd, demoFormatyearExact_proven⟩

end PyLean.CoreLibs.CalStat
