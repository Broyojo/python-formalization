import PyLean.Datetime.StrptimeLocale
import PyLean.StrSearch.Find
import PyLean.StrSearch.Replace

/-!
Properties of `LocaleTime`, `_findall`, `_fixmonths` and `_strptime_time`
(`StrptimeLocale.lean`), one whole-body statement per function, for every locale
environment `Env`.
-/

set_option linter.deprecated false

namespace PyLean.Datetime.StrpLoc

open PyLean PyLean.StrSearch

/-! ### Outcomes of a sequence of calls -/

/-- The first exception in a list of outcomes, evaluated left to right. -/
def firstErr {α : Type} : List (Py α) → Option PyExc
  | [] => none
  | .error e :: _ => some e
  | .ok _ :: rest => firstErr rest

theorem firstErr_append {α : Type} (a b : List (Py α)) :
    firstErr (a ++ b) = (firstErr a).or (firstErr b) := by
  induction a with
  | nil => simp [firstErr]
  | cons x xs ih => cases x <;> simp [firstErr, ih]

/-- `R` holds between corresponding elements of two lists of the same length. -/
def Forall2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | [], [] => True
  | a :: as, b :: bs => R a b ∧ Forall2 R as bs
  | _, _ => False

theorem mapM_ok_iff {α β : Type} (f : α → Py β) :
    ∀ (xs : List α) (ys : List β), xs.mapM f = .ok ys ↔ Forall2 (fun x y => f x = .ok y) xs ys
  | [], ys => by
    cases ys <;> simp [Forall2, pure, Except.pure]
  | x :: xs, ys => by
    rw [List.mapM_cons]
    have ih := mapM_ok_iff f xs
    cases hx : f x with
    | error e =>
      simp only [bind, Except.bind]
      cases ys with
      | nil => simp [Forall2]
      | cons y ys => simp [Forall2, hx]
    | ok y =>
      simp only [bind, Except.bind]
      cases hr : xs.mapM f with
      | error e =>
        cases ys with
        | nil => simp [Forall2]
        | cons y' ys =>
          simp only [Forall2, hx, Except.ok.injEq, reduceCtorEq, false_iff, not_and]
          intro _ h2; have := (ih ys).mpr h2; rw [hr] at this; cases this
      | ok zs =>
        simp only [pure, Except.pure, Except.ok.injEq]
        cases ys with
        | nil => simp [Forall2]
        | cons y' ys =>
          simp only [Forall2, hx, Except.ok.injEq, List.cons.injEq]
          rw [← ih ys, hr]
          simp only [Except.ok.injEq]

theorem mapM_error_iff {α β : Type} (f : α → Py β) :
    ∀ (xs : List α) (e : PyExc), xs.mapM f = .error e ↔ firstErr (xs.map f) = some e
  | [], e => by simp [pure, Except.pure, firstErr]
  | x :: xs, e => by
    rw [List.mapM_cons, List.map_cons]
    cases hx : f x with
    | error e' => simp [bind, Except.bind, firstErr]
    | ok y =>
      simp only [bind, Except.bind, firstErr]
      rw [← mapM_error_iff f xs e]
      cases xs.mapM f <;> simp [pure, Except.pure]

theorem firstErr_none_of_ok {α β : Type} (f : α → Py β) (xs : List α) (ys : List β)
    (h : xs.mapM f = .ok ys) : firstErr (xs.map f) = none := by
  cases hf : firstErr (xs.map f) with
  | none => rfl
  | some e => rw [← mapM_error_iff] at hf; rw [hf] at h; cases h

/-! ### `__calc_weekday`, `__calc_month`, `__calc_am_pm` -/

/-- `table[i].lower()`. -/
def lowerOf (f : Nat → Py S) (i : Nat) : Py S := do lower (← f i)

/-- Two list comprehensions in a row: both lists, or the first exception in call order. -/
theorem two_mapM {f g : Nat → Py S} (n : Nat) (a b : List S) :
    ((do let a ← (List.range n).mapM f; let b ← (List.range n).mapM g; return (a, b)) : Py _) = .ok (a, b) ↔
      Forall2 (fun i x => f i = .ok x) (List.range n) a ∧ Forall2 (fun i x => g i = .ok x) (List.range n) b := by
  rw [← mapM_ok_iff, ← mapM_ok_iff]
  cases (List.range n).mapM f <;> cases (List.range n).mapM g <;>
    simp [bind, Except.bind, pure, Except.pure]

theorem two_mapM_err {f g : Nat → Py S} (n : Nat) (e : PyExc) :
    ((do let a ← (List.range n).mapM f; let b ← (List.range n).mapM g; return (a, b)) : Py (List S × List S)) = .error e ↔
      firstErr ((List.range n).map f ++ (List.range n).map g) = some e := by
  rw [firstErr_append]
  cases ha : (List.range n).mapM f with
  | error e' =>
    have := (mapM_error_iff f _ e').mp ha
    simp [bind, Except.bind, this]
  | ok a =>
    have := firstErr_none_of_ok f _ _ ha
    simp only [bind, Except.bind, this, Option.none_or]
    rw [← mapM_error_iff]
    cases (List.range n).mapM g <;> simp [pure, Except.pure]

/-- `LocaleTime.__calc_weekday` for every environment: `a_weekday[i]` is
`calendar.day_abbr[i].lower()` and `f_weekday[i]` is `calendar.day_name[i].lower()` for
`i` in `range(7)`, and an exception is the first one in the order day_abbr[0..6], then
day_name[0..6] (each name read, then lowered). -/
def CalcWeekdayExact : Prop :=
  ∀ env : Env,
    (∀ a f, calcWeekday env = .ok (a, f) ↔
      Forall2 (fun i x => lowerOf env.dayAbbr i = .ok x) (List.range 7) a ∧
      Forall2 (fun i x => lowerOf env.dayName i = .ok x) (List.range 7) f) ∧
    (∀ e, calcWeekday env = .error e ↔
      firstErr ((List.range 7).map (lowerOf env.dayAbbr) ++ (List.range 7).map (lowerOf env.dayName)) = some e)

theorem calcWeekdayExact_proven : CalcWeekdayExact := fun _ =>
  ⟨fun a f => two_mapM 7 a f, fun e => two_mapM_err 7 e⟩

/-- `LocaleTime.__calc_month` for every environment: `a_month[i]` is
`calendar.month_abbr[i].lower()` and `f_month[i]` is `calendar.month_name[i].lower()` for
`i` in `range(13)` (index 0 included), and an exception is the first one in the order
month_abbr[0..12], then month_name[0..12]. -/
def CalcMonthExact : Prop :=
  ∀ env : Env,
    (∀ a f, calcMonth env = .ok (a, f) ↔
      Forall2 (fun i x => lowerOf env.monthAbbr i = .ok x) (List.range 13) a ∧
      Forall2 (fun i x => lowerOf env.monthName i = .ok x) (List.range 13) f) ∧
    (∀ e, calcMonth env = .error e ↔
      firstErr ((List.range 13).map (lowerOf env.monthAbbr) ++ (List.range 13).map (lowerOf env.monthName)) = some e)

theorem calcMonthExact_proven : CalcMonthExact := fun _ =>
  ⟨fun a f => two_mapM 13 a f, fun e => two_mapM_err 13 e⟩

/-- `time.strftime("%p", (1999,3,17,hour,44,55,2,76,0)).lower().strip()`. -/
def ampmProbe (env : Env) (hour : Int) : Py S := do strip (← lower (← env.strftime fmtP (ampmTT hour)))

/-- `LocaleTime.__calc_am_pm` for every environment: `[am, pm]` where `am` is the stripped
lower-case `%p` of 01:44:55 and `pm` that of 22:44:55 on 1999-03-17, or the first exception,
the 01:00 probe first. -/
def CalcAmPmExact : Prop :=
  ∀ env : Env,
    (∀ l, calcAmPm env = .ok l ↔ ∃ am pm, ampmProbe env 1 = .ok am ∧ ampmProbe env 22 = .ok pm ∧ l = [am, pm]) ∧
    (∀ e, calcAmPm env = .error e ↔ firstErr [ampmProbe env 1, ampmProbe env 22] = some e)

theorem calcAmPmExact_proven : CalcAmPmExact := by
  intro env
  have h : calcAmPm env = [1, 22].mapM (ampmProbe env) := rfl
  refine ⟨fun l => ?_, fun e => ?_⟩
  · rw [h, mapM_ok_iff]
    constructor
    · intro hf
      match l, hf with
      | [am, pm], ⟨h1, h2, _⟩ => exact ⟨am, pm, h1, h2, rfl⟩
    · rintro ⟨am, pm, h1, h2, rfl⟩
      exact ⟨h1, h2, trivial⟩
  · rw [h, mapM_error_iff]; rfl

/-! ### `_strptime_time` -/

/-- `_strptime_time` for every parse: the `struct_time`'s eleven fields are exactly the
eleven items of `_strptime`'s first result (`tm_zone` the parsed `%Z` text or `None`,
`tm_gmtoff` the parsed offset or `None`), and any exception of `_strptime` propagates; the
`struct_time` constructor never raises, since `time._STRUCT_TM_ITEMS` is 11. -/
def StrptimeTimeExact : Prop :=
  ∀ (lt : LocaleTimeV) (data : List Char) (endPos : Nat) (found : StrpFound) (colonZ : Option (Option String)),
    strptimeTimeStruct lt data endPos found colonZ =
      (fun r => [TItem.int r.year, .int r.month, .int r.day, .int r.hour, .int r.minute, .int r.second,
        .int r.weekday, .int r.julian, .int r.tz, (r.tzname.map TItem.str).getD .none,
        (r.gmtoff.map TItem.int).getD .none]) <$> strptimeTail lt data endPos found colonZ

theorem strptimeTimeExact_proven : StrptimeTimeExact := by
  intro lt data endPos found colonZ
  unfold strptimeTimeStruct
  cases strptimeTail lt data endPos found colonZ with
  | error e => rfl
  | ok r =>
    simp only [bind, Except.bind, Functor.map, Except.map]
    cases h1 : r.tzname <;> cases h2 : r.gmtoff <;>
      simp [strpTuple, h1, h2, structTimeNew, structTmItems]

/-! ### `__calc_timezone` -/

/-- `LocaleTime.__calc_timezone` for every environment whose frozenset order is a
permutation: an exception of `time.tzset()` other than `AttributeError` propagates;
otherwise `tzname` and `daylight` are `time.tzname` and `time.daylight` as read after
`tzset`, `timezone[0]` holds exactly `"utc"`, `"gmt"` and `tzname[0].lower()`, once each,
and `timezone[1]` is empty when `daylight` is 0 and otherwise holds exactly
`tzname[1].lower()`; an exception of `lower` propagates. -/
def CalcTimezoneExact : Prop :=
  ∀ env : Env, (∀ xs, (env.setOrder xs).Perm xs) →
    (∀ e, env.tzset = .error e → e.className ≠ "AttributeError" → calcTimezone env = .error e) ∧
    ((env.tzset = .ok () ∨ (∃ e, env.tzset = .error e ∧ e.className = "AttributeError")) →
      (∀ e, lower env.tzname0.1 = .error e → calcTimezone env = .error e) ∧
      (∀ l0, lower env.tzname0.1 = .ok l0 →
        (env.daylight0 ≠ 0 → ∀ e, lower env.tzname0.2 = .error e → calcTimezone env = .error e) ∧
        ∀ l1, (env.daylight0 ≠ 0 → lower env.tzname0.2 = .ok l1) →
          ∃ t, calcTimezone env = .ok t ∧ t.tzname = env.tzname0 ∧ t.daylight = env.daylight0 ∧
            (∀ x, x ∈ t.noSaving ↔ x = utc ∨ x = gmt ∨ x = l0) ∧ t.noSaving.Nodup ∧
            t.hasSaving = (if env.daylight0 = 0 then [] else [l1])))

theorem nodup_eraseDups : ∀ (l : List S), l.eraseDups.Nodup
  | [] => by simp
  | a :: as => by
    rw [List.eraseDups_cons]
    have ih := nodup_eraseDups (as.filter fun b => !b == a)
    refine List.nodup_cons.mpr ⟨?_, ih⟩
    rw [List.mem_eraseDups, List.mem_filter]; simp
termination_by l => l.length
decreasing_by simp; exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem calcTimezoneExact_proven : CalcTimezoneExact := by
  intro env hperm
  refine ⟨fun e he hne => ?_, fun htz => ?_⟩
  · simp [calcTimezone, tzsetCatch, he, hne, bind, Except.bind]
  · have hpass : tzsetCatch env.tzset = .ok () := by
      rcases htz with h | ⟨e0, h, hc⟩
      · simp [tzsetCatch, h]
      · simp [tzsetCatch, h, hc]
    refine ⟨fun e he => ?_, fun l0 hl0 => ⟨fun hd e he => ?_, fun l1 hl1 => ?_⟩⟩
    · simp [calcTimezone, hpass, he, bind, Except.bind]
    · simp [calcTimezone, hpass, hl0, hd, he, bind, Except.bind]
    · refine ⟨⟨env.tzname0, env.daylight0, env.setOrder [utc, gmt, l0].eraseDups,
          if env.daylight0 = 0 then env.setOrder [] else env.setOrder [l1]⟩, ?_, rfl, rfl, ?_, ?_, ?_⟩
      · by_cases hd : env.daylight0 = 0
        · simp [calcTimezone, hpass, hl0, hd, bind, Except.bind, pure, Except.pure]
        · simp [calcTimezone, hpass, hl0, hd, hl1 hd, bind, Except.bind, pure, Except.pure]
      · intro x
        show x ∈ env.setOrder [utc, gmt, l0].eraseDups ↔ _
        rw [(hperm _).mem_iff, List.mem_eraseDups]; simp
      · show (env.setOrder [utc, gmt, l0].eraseDups).Nodup
        rw [(hperm _).nodup_iff]; exact nodup_eraseDups _
      · show (if env.daylight0 = 0 then env.setOrder [] else env.setOrder [l1]) = _
        split
        · exact List.perm_nil.mp (hperm [])
        · exact List.perm_singleton.mp (hperm [l1])

/-! ### `LocaleTime.__init__` -/

/-- `LocaleTime()` for every environment: the methods run in the order of
_strptime.py:107-113 (`_getlang()`, weekday, month, AM/PM, alternative digits, time zone,
then date and time formats from what those set), the first exception propagating; then a
second `_getlang()` different from the first is `ValueError("locale changed during
initialization")`, and only then a changed `time.tzname` or `time.daylight` is
`ValueError("timezone changed during initialization")`. So a `LocaleTime` that is returned
never mixes two locales or two time zones (the docstring's promise): both `_getlang()` calls
gave its `lang`, and `time.tzname`/`time.daylight` read at the end equal the ones its
`timezone` was built from. -/
def InitExact : Prop :=
  ∀ env : Env,
    initLT env = (do
      let lang ← env.getlang 0
      let w ← calcWeekday env
      let mo ← calcMonth env
      let ap ← calcAmPm env
      let alt ← calcAltDigits env
      let tz ← calcTimezone env
      let dt ← calcDateTime env ⟨w.2, w.1, mo.2, mo.1, ap, alt, [tz.noSaving, tz.hasSaving]⟩
      let lang' ← env.getlang 1
      if lang' ≠ lang then throw localeChanged
      else if env.tzname1 ≠ tz.tzname ∨ env.daylight1 ≠ tz.daylight then throw timezoneChanged
      else return (⟨lang, w.1, w.2, mo.1, mo.2, ap, alt, tz, dt⟩ : LT)) ∧
    ∀ lt, initLT env = .ok lt →
      env.getlang 0 = .ok lt.lang ∧ env.getlang 1 = .ok lt.lang ∧
      calcTimezone env = .ok lt.tz ∧ env.tzname1 = lt.tz.tzname ∧ env.daylight1 = lt.tz.daylight

theorem initExact_proven : InitExact := by
  intro env
  have heq : initLT env = (do
      let lang ← env.getlang 0
      let w ← calcWeekday env
      let mo ← calcMonth env
      let ap ← calcAmPm env
      let alt ← calcAltDigits env
      let tz ← calcTimezone env
      let dt ← calcDateTime env ⟨w.2, w.1, mo.2, mo.1, ap, alt, [tz.noSaving, tz.hasSaving]⟩
      let lang' ← env.getlang 1
      if lang' ≠ lang then throw localeChanged
      else if env.tzname1 ≠ tz.tzname ∨ env.daylight1 ≠ tz.daylight then throw timezoneChanged
      else return (⟨lang, w.1, w.2, mo.1, mo.2, ap, alt, tz, dt⟩ : LT)) := by
    unfold initLT
    cases env.getlang 0 <;> simp only [bind, Except.bind]
    cases calcWeekday env <;> simp only
    cases calcMonth env <;> simp only
    cases calcAmPm env <;> simp only
    cases calcAltDigits env <;> simp only
    cases calcTimezone env <;> simp only
    cases calcDateTime _ _ <;> simp only
    cases env.getlang 1 <;> simp only
    split <;> split <;> simp_all [throw, throwThe, MonadExceptOf.throw, pure, Except.pure]
  refine ⟨heq, fun lt hlt => ?_⟩
  rw [heq] at hlt
  cases h0 : env.getlang 0 with
  | error e => rw [h0] at hlt; cases hlt
  | ok lang =>
    rw [h0] at hlt; simp only [bind, Except.bind] at hlt
    cases hw : calcWeekday env with
    | error e => rw [hw] at hlt; cases hlt
    | ok w =>
    rw [hw] at hlt; simp only at hlt
    cases hm : calcMonth env with
    | error e => rw [hm] at hlt; cases hlt
    | ok mo =>
    rw [hm] at hlt; simp only at hlt
    cases ha : calcAmPm env with
    | error e => rw [ha] at hlt; cases hlt
    | ok ap =>
    rw [ha] at hlt; simp only at hlt
    cases hal : calcAltDigits env with
    | error e => rw [hal] at hlt; cases hlt
    | ok alt =>
    rw [hal] at hlt; simp only at hlt
    cases ht : calcTimezone env with
    | error e => rw [ht] at hlt; cases hlt
    | ok tz =>
    rw [ht] at hlt; simp only at hlt
    cases hd : calcDateTime env ⟨w.2, w.1, mo.2, mo.1, ap, alt, [tz.noSaving, tz.hasSaving]⟩ with
    | error e => rw [hd] at hlt; cases hlt
    | ok dt =>
    rw [hd] at hlt; simp only at hlt
    cases h1 : env.getlang 1 with
    | error e => rw [h1] at hlt; cases hlt
    | ok lang' =>
    rw [h1] at hlt; simp only at hlt
    by_cases hl : lang' ≠ lang
    · simp [hl, throw, throwThe, MonadExceptOf.throw] at hlt
    · by_cases hz : env.tzname1 ≠ tz.tzname ∨ env.daylight1 ≠ tz.daylight
      · simp [hl, hz, throw, throwThe, MonadExceptOf.throw] at hlt
      · simp only [hl, hz, if_false, pure, Except.pure, Except.ok.injEq] at hlt
        subst hlt
        simp only [Decidable.not_not] at hl
        simp only [not_or, Decidable.not_not] at hz
        exact ⟨rfl, by rw [hl], rfl, hz.1, hz.2⟩

/-! ### `str.find` from a position, and `in` -/

theorem occ_drop {s p : S} {i j : Nat} (hi : i ≤ s.length) : Occ (s.drop i) p j ↔ Occ s p (i + j) := by
  simp only [Occ, List.length_drop, List.drop_drop]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩

/-- `s.find(sub, i)` for `0 ≤ i ≤ len(s)`: the first occurrence at or after `i`. -/
theorem strFind_from {s sub : S} {i : Nat} (hi : i ≤ s.length) (hs : (s.length : Int) < ssizeMax) :
    StrSearch.strFind s sub (some i) none = optOff i (findL sub (s.drop i)) := by
  rw [strFind_eq_any, anyFindSlice_eq]
  have hst : argStart (some (i : Int)) = i := by
    simp only [argStart, clampSsize, ssizeMin, ssizeMax] at hs ⊢; omega
  have hadj : adjustIndices (argStart (some (i : Int))) (argEnd none) s.length = ((i : Int), (s.length : Int)) := by
    rw [hst]; simp only [argEnd, adjustIndices]
    have : ¬ (i : Int) < 0 := by omega
    simp only [show ssizeMax > (s.length : Int) from hs, ↓reduceIte, this]
  rw [hadj]
  simp only
  have hw : window s i ((s.length : Int) - i) = s.drop i := by
    simp only [window]
    have : ((i : Int)).toNat = i := by omega
    rw [this]; apply List.take_of_length_le; simp
  split
  · next hc =>
    have : findL sub (s.drop i) = none := by
      rw [findL_eq_none]; intro j ho
      rcases hc with hk | hl
      · exact not_occ_of_kind hk (i + j) ((occ_drop hi).mp ho)
      · have := ho.1; simp at this; omega
    rw [this]; rfl
  · rw [hw]; rfl

/-- `sub in s`: a `str` of length below `PY_SSIZE_T_MAX` contains `sub` exactly when `sub`
occurs in it. -/
theorem contains_iff {s sub : S} (hs : (s.length : Int) < ssizeMax) :
    contains s sub = true ↔ ∃ j, Occ s sub j := by
  have h0 : StrSearch.strFind s sub none none = StrSearch.strFind s sub (some ((0 : Nat) : Int)) none := by
    simp only [StrSearch.strFind, argStart, clampSsize, ssizeMin, ssizeMax]; rfl
  unfold contains
  rw [h0, strFind_from (Nat.zero_le _) hs]
  simp only [List.drop_zero, decide_eq_true_eq]
  have hc := findL_correct sub s
  cases hf : findL sub s with
  | none => rw [hf] at hc; simp only [optOff]; constructor
            · intro h; omega
            · rintro ⟨j, hj⟩; exact absurd hj (hc j)
  | some k => rw [hf] at hc; simp only [optOff]; exact ⟨fun _ => ⟨k, hc.1⟩, fun _ => by omega⟩

/-! ### `_findall` -/

/-- `_findall(haystack, needle)` for every `str` (length below `PY_SSIZE_T_MAX`): an empty
needle yields nothing; otherwise the positions it yields are occurrences of the needle,
each at least `len(needle)` after the previous one, and every occurrence is yielded or lies
inside a yielded one: the leftmost non-overlapping occurrences, in order. -/
def FindallExact : Prop :=
  ∀ h n : S, (h.length : Int) < ssizeMax →
    (n = [] → findallPy h n = .ok []) ∧
    (n ≠ [] → ∃ L, findallPy h n = .ok L ∧ (∀ x ∈ L, Occ h n x) ∧
      L.Pairwise (fun a b => a + n.length ≤ b) ∧
      ∀ j, Occ h n j → j ∈ L ∨ ∃ x ∈ L, x < j ∧ j < x + n.length)

theorem findallLoop_spec (h n : S) (hn : n ≠ []) (hs : (h.length : Int) < ssizeMax) :
    ∀ (fuel i : Nat), i ≤ h.length → h.length + 1 ≤ i + fuel →
      ∃ L, findallLoop h n fuel (i : Int) = .ok L ∧ (∀ x ∈ L, i ≤ x ∧ Occ h n x) ∧
        L.Pairwise (fun a b => a + n.length ≤ b) ∧
        ∀ j, i ≤ j → Occ h n j → j ∈ L ∨ ∃ x ∈ L, x < j ∧ j < x + n.length
  | 0, i, hi, hf => by omega
  | fuel + 1, i, hi, hf => by
    have hnl : 1 ≤ n.length := List.length_pos_iff.mpr hn
    have hcor := findL_correct n (h.drop i)
    simp only [findallLoop, strFind_from hi hs]
    cases hk : findL n (h.drop i) with
    | none =>
      rw [hk] at hcor
      simp only [optOff, show (-1 : Int) < 0 by omega, ↓reduceIte]
      refine ⟨[], rfl, by simp, by simp, fun j hj ho => ?_⟩
      exact absurd ((occ_drop (j := j - i) hi).mpr (by rw [show i + (j - i) = j by omega]; exact ho)) (hcor _)
    | some k =>
      rw [hk] at hcor
      have hle := findL_le hk
      simp only [List.length_drop] at hle
      simp only [optOff, show ¬ ((i : Int) + k < 0) by omega, ↓reduceIte]
      obtain ⟨L, hL, h1, h2, h3⟩ :=
        findallLoop_spec h n hn hs fuel (i + k + n.length) (by omega) (by omega)
      have hcast : (i : Int) + k + n.length = ((i + k + n.length : Nat) : Int) := by omega
      rw [hcast, hL]
      refine ⟨(i + k) :: L, by simp [Functor.map, Except.map]; omega, ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨by omega, (occ_drop hi).mp hcor.1⟩
        · have := h1 x hx; exact ⟨by omega, this.2⟩
      · refine List.pairwise_cons.mpr ⟨fun x hx => (h1 x hx).1, h2⟩
      · intro j hj ho
        by_cases hlt : j < i + k
        · exact absurd ((occ_drop (j := j - i) hi).mpr (by rw [show i + (j - i) = j by omega]; exact ho))
            (hcor.2 _ (by omega))
        · by_cases heq : j = i + k
          · exact Or.inl (by simp [heq])
          · by_cases hin : j < i + k + n.length
            · exact Or.inr ⟨i + k, by simp, by omega, hin⟩
            · rcases h3 j (by omega) ho with hm | ⟨x, hx, hx1, hx2⟩
              · exact Or.inl (List.mem_cons_of_mem _ hm)
              · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, hx1, hx2⟩

theorem findallExact_proven : FindallExact := by
  intro h n hs
  refine ⟨fun hn => by simp [findallPy, hn], fun hn => ?_⟩
  obtain ⟨L, hL, h1, h2, h3⟩ := findallLoop_spec h n hn hs (h.length + 1) 0 (Nat.zero_le _) (by omega)
  refine ⟨L, by simp only [findallPy, hn, ↓reduceIte]; exact hL, fun x hx => (h1 x hx).2, h2,
    fun j ho => h3 j (Nat.zero_le _) ho⟩

/-! ### `_fixmonths` -/

/-- `_fixmonths(months)` for every list of `str` (each no longer than `PY_SSIZE_T_MAX / kind`,
the bound of `PyUnicode_New`): the months themselves, then, in order, each month in which
`'i̇'` occurs, with every (non-overlapping, leftmost) `'i̇'` replaced by `'İ'`. -/
def FixMonthsExact : Prop :=
  ∀ months : List S, (∀ s ∈ months, (s.length : Int) < ssizeMax / kindOf s) →
    fixMonthsPy months = .ok (months ++ (months.filter (fun s => (findL iDot s).isSome)).map
      (fun s => capIDot.intercalate (splitAll iDot s)))

theorem kind_ge_two_of_iDot {s : S} {j : Nat} (h : Occ s iDot j) : 2 ≤ kindOf s := by
  have hm : 0x307 ∈ s := h.mem (by simp [iDot])
  rcases kindOf_cases s with h1 | h1 | h1
  · have := kindOf_one h1 _ hm; omega
  · omega
  · omega

theorem fixReplace {s : S} (hs : (s.length : Int) < ssizeMax / kindOf s) {j : Nat} (ho : Occ s iDot j) :
    replace s iDot capIDot = .ok (capIDot.intercalate (splitAll iDot s)) := by
  have hk := kind_ge_two_of_iDot ho
  have hs' : (s.length : Int) < ssizeMax := by
    have : ssizeMax / (kindOf s : Int) ≤ ssizeMax := Int.ediv_le_self _ (by simp [ssizeMax])
    omega
  unfold replace
  rw [strReplace_eq (by simp [iDot]) hs' (by simp [ssizeMin]) (by simp [ssizeMax])]
  have hr : rounds (-1) s = s.length + 1 := by simp [rounds]
  rw [hr]
  have hlen := length_intercalate_splitN capIDot (p := iDot) (by simp [iDot]) (s.length + 1) s
  have hcap : kindOf capIDot = 2 := by decide
  have hmax : max (kindOf s : Int) (kindOf capIDot) = kindOf s := by rw [hcap]; omega
  rw [hmax]
  have hc : (countN iDot (s.length + 1) s : Int) ≥ 0 := by omega
  simp only [capIDot, iDot, List.length_cons, List.length_nil] at hlen
  have : ¬ (((capIDot.intercalate (splitN iDot (s.length + 1) s)).length : Int) > ssizeMax / kindOf s) := by
    simp only [capIDot, iDot] at *; omega
  simp only [this, and_false, ↓reduceIte]
  rfl

theorem fixLoop_eq (ms : List S) (hms : ∀ s ∈ ms, (s.length : Int) < ssizeMax / kindOf s) :
    fixLoop ms = .ok ((ms.filter (fun s => (findL iDot s).isSome)).map
      (fun s => capIDot.intercalate (splitAll iDot s))) := by
  induction ms with
  | nil => rfl
  | cons s rest ih =>
    have hs := hms s (by simp)
    have hs' : (s.length : Int) < ssizeMax := by
      have : ssizeMax / (kindOf s : Int) ≤ ssizeMax := Int.ediv_le_self _ (by simp [ssizeMax])
      omega
    have ih := ih (fun x hx => hms x (List.mem_cons_of_mem _ hx))
    have hc := findL_correct iDot s
    simp only [fixLoop]
    cases hf : findL iDot s with
    | none =>
      rw [hf] at hc
      have : contains s iDot = false := by
        cases hcs : contains s iDot
        · rfl
        · obtain ⟨j, hj⟩ := (contains_iff hs').mp hcs; exact absurd hj (hc j)
      simp [this, ih, hf]
    | some k =>
      rw [hf] at hc
      have : contains s iDot = true := (contains_iff hs').mpr ⟨k, hc.1⟩
      simp [this, ih, hf, fixReplace hs hc.1, bind, Except.bind, pure, Except.pure]

theorem fixMonthsExact_proven : FixMonthsExact := by
  intro ms hms
  simp [fixMonthsPy, fixLoop_eq ms hms, bind, Except.bind, pure, Except.pure]

/-! ### `__calc_alt_digits` -/

theorem mem_insUniq (x y : Nat) : ∀ l : List Nat, y ∈ insUniq x l ↔ y = x ∨ y ∈ l
  | [] => by simp [insUniq]
  | z :: zs => by
    unfold insUniq
    split
    · simp
    · split
      · next h => subst h; simp
      · rw [List.mem_cons, mem_insUniq x y zs, List.mem_cons]; exact or_left_comm

theorem sorted_insUniq (x : Nat) : ∀ l : List Nat, l.Pairwise (· < ·) → (insUniq x l).Pairwise (· < ·)
  | [] => fun _ => by simp [insUniq]
  | z :: zs => fun h => by
    unfold insUniq
    have hz := List.pairwise_cons.mp h
    split
    · next hxz =>
      refine List.pairwise_cons.mpr ⟨fun w hw => ?_, h⟩
      rcases List.mem_cons.mp hw with rfl | hw
      · exact hxz
      · exact Nat.lt_trans hxz (hz.1 w hw)
    · split
      · exact h
      · next h1 h2 =>
        refine List.pairwise_cons.mpr ⟨fun w hw => ?_, sorted_insUniq x zs hz.2⟩
        rcases (mem_insUniq x w zs).mp hw with rfl | hw
        · omega
        · exact hz.1 w hw

theorem mem_sortedSet (y : Nat) (cs : List Nat) : y ∈ sortedSet cs ↔ y ∈ cs := by
  induction cs with
  | nil => simp [sortedSet]
  | cons c cs ih => simp only [sortedSet, List.foldr_cons] at ih ⊢; rw [mem_insUniq, ih]; simp

theorem sorted_sortedSet (cs : List Nat) : (sortedSet cs).Pairwise (· < ·) := by
  induction cs with
  | nil => simp [sortedSet]
  | cons c cs ih => simp only [sortedSet, List.foldr_cons] at ih ⊢; exact sorted_insUniq c _ ih

/-- Two strictly increasing lists with the same elements are equal. -/
theorem eq_of_sorted_mem : ∀ (l1 l2 : List Nat), l1.Pairwise (· < ·) → l2.Pairwise (· < ·) →
    (∀ x, x ∈ l1 ↔ x ∈ l2) → l1 = l2
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, hm => absurd ((hm b).mpr (by simp)) (by simp)
  | a :: _, [], _, _, hm => absurd ((hm a).mp (by simp)) (by simp)
  | a :: as, b :: bs, h1, h2, hm => by
    have p1 := List.pairwise_cons.mp h1
    have p2 := List.pairwise_cons.mp h2
    have hab : a = b := by
      have ha := (hm a).mp (by simp)
      have hb := (hm b).mpr (by simp)
      rcases List.mem_cons.mp ha with h | h
      · exact h
      · rcases List.mem_cons.mp hb with h' | h'
        · exact h'.symm
        · have := p2.1 a h; have := p1.1 b h'; omega
    subst hab
    rw [eq_of_sorted_mem as bs p1.2 p2.2 (fun x => ?_)]
    have := hm x
    constructor
    · intro hx
      have hne : x ≠ a := fun h => by subst h; exact absurd (p1.1 x hx) (Nat.lt_irrefl _)
      rcases List.mem_cons.mp (this.mp (by simp [hx])) with h | h
      · exact absurd h hne
      · exact h
    · intro hx
      have hne : x ≠ a := fun h => by subst h; exact absurd (p2.1 x hx) (Nat.lt_irrefl _)
      rcases List.mem_cons.mp (this.mpr (by simp [hx])) with h | h
      · exact absurd h hne
      · exact h

theorem last_ge : ∀ (b : Nat) (t : List Nat), (b :: t).Pairwise (· < ·) → ∀ x, (b :: t).getLast? = some x →
    b + t.length ≤ x
  | b, [], _, x, hx => by simp at hx ⊢; omega
  | b, c :: t, h, x, hx => by
    have p := List.pairwise_cons.mp h
    have := last_ge c t p.2 x (by simpa using hx)
    have := p.1 c (by simp)
    simp; omega

theorem consec : ∀ (n a : Nat) (t : List Nat), (a :: t).Pairwise (· < ·) → t.length = n →
    (a :: t).getLast? = some (a + n) → a :: t = List.range' a (n + 1)
  | 0, a, t, _, hl, _ => by cases t <;> simp_all [List.range']
  | n + 1, a, t, h, hl, hx => by
    cases t with
    | nil => simp at hl
    | cons b t =>
      have p := List.pairwise_cons.mp h
      have hab := p.1 b (by simp)
      simp only [List.length_cons] at hl
      have hlast : (b :: t).getLast? = some (a + (n + 1)) := by simpa using hx
      have := last_ge b t p.2 _ hlast
      have hb : b = a + 1 := by omega
      subst hb
      have := consec n (a + 1) t p.2 (by omega) (by rw [hlast]; congr 1; omega)
      rw [this]; simp [List.range'_succ]

theorem range'_props (c0 : Nat) : (List.range' c0 10).Pairwise (· < ·) := by
  simp [List.range', List.pairwise_cons]; omega

/-- The decimal digits of `s`, sorted and once each. -/
theorem digits_eq (s : S) (c0 : Nat) (h : ∀ c, (c ∈ s ∧ isDecimal c = true) ↔ (c0 ≤ c ∧ c < c0 + 10)) :
    sortedSet (s.filter isDecimal) = List.range' c0 10 := by
  apply eq_of_sorted_mem _ _ (sorted_sortedSet _) (range'_props c0)
  intro x
  rw [mem_sortedSet, List.mem_filter, h, List.mem_range']
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨x - c0, by omega, by omega⟩
  · rintro ⟨i, h1, rfl⟩; omega

theorem pairsOf_range' (c0 : Nat) :
    pairsOf (List.range' c0 10) = (List.range 100).map fun k => [c0 + k / 10, c0 + k % 10] := by
  simp [pairsOf, List.range', List.range, List.range.loop]

theorem singles_range' (c0 : Nat) :
    (List.range' c0 10).map (fun d => [d]) ++ (pairsOf (List.range' c0 10)).drop 10 =
      (List.range 100).map fun k => if k < 10 then [c0 + k] else [c0 + k / 10, c0 + k % 10] := by
  simp [pairsOf, List.range', List.range, List.range.loop]

/-- `LocaleTime.__calc_alt_digits` for every environment. With `s` the locale's `%x%X` of
1998-01-27 10:43:56: an ASCII `s` gives `()`; when the decimal digits in `s` (Unicode `\d`)
are exactly ten consecutive code points `c0..c0+9`, they give `()` if ASCII and otherwise the
100 strings whose `k`-th is the two digits of `k` in that script, except that `0..9` are single
digits when the `%x %X` of 2000-01-01 01:01:01 does not contain the two-digit 01; any other
non-ASCII `s` gives `lzh_TW_alt_digits` when it holds 一, 七, 九, 十 and 廿, else `None`. The
two `strftime` exceptions propagate. -/
def AltDigitsExact : Prop :=
  ∀ env : Env,
    (∀ e, env.strftime fmtXX altTT = .error e → calcAltDigits env = .error e) ∧
    ∀ s, env.strftime fmtXX altTT = .ok s →
      (isAsciiS s = true → calcAltDigits env = .ok (.tup [])) ∧
      (isAsciiS s = false →
        (∀ c0, (∀ c, (c ∈ s ∧ isDecimal c = true) ↔ (c0 ≤ c ∧ c < c0 + 10)) →
          (c0 + 9 < 128 → calcAltDigits env = .ok (.tup [])) ∧
          (128 ≤ c0 + 9 →
            (∀ e, env.strftime fmtXsX altTT2 = .error e → calcAltDigits env = .error e) ∧
            ∀ s2, env.strftime fmtXsX altTT2 = .ok s2 → (s2.length : Int) < ssizeMax →
              ((∃ j, Occ s2 [c0, c0 + 1] j) →
                calcAltDigits env = .ok (.lst ((List.range 100).map fun k => [c0 + k / 10, c0 + k % 10]))) ∧
              ((¬ ∃ j, Occ s2 [c0, c0 + 1] j) →
                calcAltDigits env = .ok (.lst ((List.range 100).map fun k =>
                  if k < 10 then [c0 + k] else [c0 + k / 10, c0 + k % 10]))))) ∧
        ((¬ ∃ c0, ∀ c, (c ∈ s ∧ isDecimal c = true) ↔ (c0 ≤ c ∧ c < c0 + 10)) →
          calcAltDigits env = .ok (if lzhSigns.all (· ∈ s) then .tup lzhTW else .none)))

theorem altDigitsExact_proven : AltDigitsExact := by
  intro env
  refine ⟨fun e he => by simp [calcAltDigits, he, bind, Except.bind], fun s hs => ⟨fun ha => ?_, fun ha => ⟨?_, ?_⟩⟩⟩
  · simp [calcAltDigits, hs, ha, bind, Except.bind, pure, Except.pure]
  · intro c0 hc
    have hd := digits_eq s c0 hc
    have hcond : (List.range' c0 10).length = 10 ∧
        (List.range' c0 10).getLast? = (List.range' c0 10).head?.map (· + 9) := by
      simp [List.range']
    have hasc : isAsciiS (List.range' c0 10) = decide (c0 + 9 < 128) := by
      rw [Bool.eq_iff_iff]; simp [isAsciiS, List.range']; omega
    refine ⟨fun hlt => ?_, fun hge => ⟨fun e he => ?_, fun s2 hs2 hl2 => ⟨fun hocc => ?_, fun hno => ?_⟩⟩⟩
    · simp only [calcAltDigits, hs, bind, Except.bind, ha, hd, hcond, hasc, decide_eq_true hlt]
      simp [pure, Except.pure]
    · have hna : isAsciiS (List.range' c0 10) = false := by rw [hasc]; simp; omega
      simp only [calcAltDigits, hs, bind, Except.bind, ha, hd, hcond, hna]
      simp [he]
    · have hna : isAsciiS (List.range' c0 10) = false := by rw [hasc]; simp; omega
      have hc1 : (pairsOf (List.range' c0 10)).getD 1 [] = [c0, c0 + 1] := by
        simp [pairsOf, List.range']
      have hin : contains s2 [c0, c0 + 1] = true := (contains_iff hl2).mpr hocc
      simp only [calcAltDigits, hs, bind, Except.bind, ha, hd, hcond, hna, hs2, hc1, hin]
      simp [pure, Except.pure, pairsOf_range']
    · have hna : isAsciiS (List.range' c0 10) = false := by rw [hasc]; simp; omega
      have hc1 : (pairsOf (List.range' c0 10)).getD 1 [] = [c0, c0 + 1] := by
        simp [pairsOf, List.range']
      have hin : contains s2 [c0, c0 + 1] = false := by
        cases h : contains s2 [c0, c0 + 1]
        · rfl
        · exact absurd ((contains_iff hl2).mp h) hno
      simp only [calcAltDigits, hs, bind, Except.bind, ha, hd, hcond, hna, hs2, hc1, hin]
      simp [pure, Except.pure, singles_range']
  · intro hno
    have hcond : ¬ ((sortedSet (s.filter isDecimal)).length = 10 ∧
        (sortedSet (s.filter isDecimal)).getLast? = (sortedSet (s.filter isDecimal)).head?.map (· + 9)) := by
      rintro ⟨hl, hx⟩
      apply hno
      generalize hD : sortedSet (s.filter isDecimal) = D at hl hx
      have hsorted : D.Pairwise (· < ·) := hD ▸ sorted_sortedSet _
      match D, hl, hx, hsorted with
      | a :: t, hl, hx, hsorted =>
        have heq := consec 9 a t hsorted (by simpa using hl) (by simpa using hx)
        refine ⟨a, fun c => ?_⟩
        have := mem_sortedSet c (s.filter isDecimal)
        rw [hD, heq, List.mem_filter, List.mem_range'] at this
        rw [← this]
        constructor
        · rintro ⟨i, h1, rfl⟩; omega
        · rintro ⟨h1, h2⟩; exact ⟨c - a, by omega, by omega⟩
    simp only [calcAltDigits, hs, bind, Except.bind, ha]
    simp only [Bool.false_eq_true, ↓reduceIte, hcond]
    split <;> simp_all [pure, Except.pure]

end PyLean.Datetime.StrpLoc
