import PyLean.Datetime.StrptimeWhole
import PyLean.Datetime.MiscProps

/-!
What the helpers of `Lib/_strptime.py` return: `TimeRE.__seqToRE`, `_calc_julian_from_U_or_W` and `_parse_tz`. Each statement
is about a function `f` of the same type, holds of the mirror (`_is`), and holds of nothing else (`_unique`).
-/

namespace PyLean.Datetime

open PyLean

/-! ### `TimeRE.__seqToRE` -/

/-- `re.escape` puts a backslash before each of these and changes nothing else. -/
def reSpecial : List Char := "()[]{}?*+-|^$\\.&~# \t\n\r\x0b\x0c".toList

/-- `ys` is `sorted(xs, key=len, reverse=True)`: the same values, longest first, those of one length in the order they had. -/
def LongestFirst (xs ys : List String) : Prop :=
  ys.Perm xs ∧ ys.Pairwise (fun a b => a.length ≥ b.length) ∧
    ∀ n, ys.filter (fun y => y.length = n) = xs.filter (fun x => x.length = n)

/-- `f(to_convert, directive, altregex)` is `''` when no value has a character. Otherwise it is one group named by the
directive, whose alternatives are the values, longest first and each escaped, and then `altregex` as it is, if there is one. -/
def SeqToREIs (f : List String → String → Option String → String) : Prop :=
  ∀ (xs : List String) (directive : String) (alt : Option String),
    ((∀ x ∈ xs, x = "") → f xs directive alt = "") ∧
    ((∃ x ∈ xs, x ≠ "") → ∃ ys, LongestFirst xs ys ∧
      f xs directive alt = "(?P<" ++ directive ++ ">" ++
        "|".intercalate (ys.map fun y =>
          String.ofList (y.toList.flatMap fun c => if c ∈ reSpecial then ['\\', c] else [c])) ++
        (match alt with
          | none => ""
          | some a => "|" ++ a) ++ ")")

theorem insertByLen_filter (x : String) (n : Nat) (l : List String) (h : l.Pairwise (fun a b => a.length ≥ b.length)) :
    (insertByLen x l).filter (fun y => y.length = n) =
      l.filter (fun y => y.length = n) ++ [x].filter (fun y => y.length = n) := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    unfold insertByLen
    obtain ⟨hy, hys⟩ := List.pairwise_cons.mp h
    by_cases hc : y.length ≥ x.length
    · rw [if_pos hc, List.filter_cons, List.filter_cons, ih hys]
      split <;> simp
    · rw [if_neg hc]
      by_cases hn : x.length = n
      · have : (y :: ys).filter (fun y => y.length = n) = [] := by
          rw [List.filter_eq_nil_iff]
          intro a ha
          have : a.length ≤ y.length := by
            rcases List.mem_cons.mp ha with rfl | ha
            · omega
            · exact hy a ha
          simp only [decide_eq_true_eq]
          omega
        rw [List.filter_cons, this]
        simp [hn]
      · rw [List.filter_cons]
        simp [hn]

theorem sortByLen_filter (n : Nat) (l acc : List String) (h : acc.Pairwise (fun a b => a.length ≥ b.length)) :
    (l.foldl (fun acc x => insertByLen x acc) acc).filter (fun y => y.length = n) =
      acc.filter (fun y => y.length = n) ++ l.filter (fun y => y.length = n) := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih _ (insertByLen_sorted x acc h).1, insertByLen_filter x n acc h, List.append_assoc]
    congr 1
    rw [← List.filter_append]
    rfl

theorem sortByLenDesc_longestFirst (xs : List String) : LongestFirst xs (sortByLenDesc xs) := by
  obtain ⟨h1, h2⟩ := seqToRESorted_proven xs
  refine ⟨h2, h1, fun n => ?_⟩
  unfold sortByLenDesc
  rw [sortByLen_filter n xs [] List.Pairwise.nil]
  rfl

theorem sorted_filter_ext (ys zs : List String) (hy : ys.Pairwise (fun a b => a.length ≥ b.length))
    (hz : zs.Pairwise (fun a b => a.length ≥ b.length))
    (h : ∀ n, ys.filter (fun y => y.length = n) = zs.filter (fun y => y.length = n)) : ys = zs := by
  have mem {a : String} {l l' : List String} (h : ∀ n, l.filter (fun y => y.length = n) = l'.filter (fun y => y.length = n))
      (ha : a ∈ l) : a ∈ l' := by
    have : a ∈ l.filter (fun y => y.length = a.length) := List.mem_filter.mpr ⟨ha, by simp⟩
    rw [h] at this
    exact (List.mem_filter.mp this).1
  induction ys generalizing zs with
  | nil =>
    cases zs with
    | nil => rfl
    | cons z zs => exact nomatch mem (fun n => (h n).symm) (List.mem_cons_self (a := z) (l := zs))
  | cons y ys ih =>
    cases zs with
    | nil => exact nomatch mem h (List.mem_cons_self (a := y) (l := ys))
    | cons z zs =>
      obtain ⟨hy1, hy2⟩ := List.pairwise_cons.mp hy
      obtain ⟨hz1, hz2⟩ := List.pairwise_cons.mp hz
      have e : y.length = z.length := by
        have a1 : y.length ≤ z.length := by
          rcases List.mem_cons.mp (mem h (List.mem_cons_self (a := y) (l := ys))) with e | e
          · rw [e]; omega
          · exact hz1 y e
        have a2 : z.length ≤ y.length := by
          rcases List.mem_cons.mp (mem (fun n => (h n).symm) (List.mem_cons_self (a := z) (l := zs))) with e | e
          · rw [e]; omega
          · exact hy1 z e
        omega
      have e2 : y = z := by
        have := h y.length
        rw [List.filter_cons, List.filter_cons] at this
        simp only [e, decide_true, if_true] at this
        exact (List.cons.inj this).1
      subst e2
      congr 1
      refine ih zs hy2 hz2 fun n => ?_
      have := h n
      rw [List.filter_cons, List.filter_cons] at this
      split at this
      · exact (List.cons.inj this).2
      · exact this

theorem longestFirst_unique {xs ys zs : List String} (h : LongestFirst xs ys) (h' : LongestFirst xs zs) : ys = zs :=
  sorted_filter_ext ys zs h.2.1 h'.2.1 fun n => (h.2.2 n).trans (h'.2.2 n).symm

theorem reEscape_eq (y : String) :
    String.ofList (y.toList.flatMap fun c => if c ∈ reSpecial then ['\\', c] else [c]) = reEscape y := by
  unfold reEscape reSpecial
  simp

theorem seqToRE_is : SeqToREIs (fun xs d alt => seqToRE xs d alt) := by
  intro xs d alt
  have hp := (sortByLenDesc_longestFirst xs).1
  refine ⟨fun h => ?_, fun ⟨x, hx, hne⟩ => ⟨sortByLenDesc xs, sortByLenDesc_longestFirst xs, ?_⟩⟩ <;> show seqToRE xs d alt = _
  · unfold seqToRE
    rw [if_pos]
    rw [List.all_eq_true]
    intro a ha
    simp [h a (hp.mem_iff.mp ha)]
  · unfold seqToRE
    rw [if_neg]
    · simp only [reEscape_eq]
      cases alt <;> simp [String.append_assoc]
    · intro h
      rw [List.all_eq_true] at h
      exact hne (by simpa using h x (hp.mem_iff.mpr hx))

theorem seqToRE_unique {f : List String → String → Option String → String} (h : SeqToREIs f) (xs : List String)
    (d : String) (alt : Option String) : f xs d alt = seqToRE xs d alt := by
  by_cases hx : ∃ x ∈ xs, x ≠ ""
  · obtain ⟨ys, h1, h2⟩ := (h xs d alt).2 hx
    obtain ⟨zs, h3, h4⟩ := (seqToRE_is xs d alt).2 hx
    refine h2.trans (Eq.trans ?_ h4.symm)
    rw [longestFirst_unique h1 h3]
  · have hx : ∀ x ∈ xs, x = "" := fun x hm => Classical.byContradiction fun hn => hx ⟨x, hm, hn⟩
    exact ((h xs d alt).1 hx).trans ((seqToRE_is xs d alt).1 hx).symm

/-! ### `_calc_julian_from_U_or_W` -/

/-- For a year from 1 to 9999, let January `n` be its first Monday, or its first Sunday when weeks start on Sunday. Week 1
starts there, and week `w` starts `7 * (w - 1)` days later; the result is the day of the year `dow` days into the week, for a
weekday `dow` counted from the start of the week. Week 0 is the week before week 1, so the days before January 1 are 0 and less; but
when the year starts with week 1 (`n = 1`), week 0 is week 1. For any other year the exception is that of `date(year, 1, 1)`. -/
def JulianIs (f : Int → Int → Int → Bool → Py Int) : Prop :=
  ∀ (year w dow : Int) (mon : Bool),
    (1 ≤ year → year ≤ 9999 → ∀ n, 1 ≤ n → n ≤ 7 → dateWeekdayC year 1 n = (if mon then 0 else 6) →
      f year w dow mon = .ok (n + 7 * ((if w = 0 ∧ n = 1 then 1 else w) - 1) + (if mon then dow else (dow + 1) % 7))) ∧
    (¬(1 ≤ year ∧ year ≤ 9999) → f year w dow mon = .error (
      if fitsCInt year then .valueError s!"year must be in 1..9999, not {year}"
      else .overflowError "Python int too large to convert to C int"))

theorem weekday_january {year : Int} (h : 1 ≤ year) (n : Int) (hn : 1 ≤ n) :
    dateWeekdayC year 1 n = (dateWeekdayC year 1 1 + n - 1) % 7 ∧ 0 ≤ dateWeekdayC year 1 1 ∧ dateWeekdayC year 1 1 ≤ 6 := by
  have hy : 0 ≤ daysBeforeYearC year := by
    unfold daysBeforeYearC
    simp only
    rw [Int.tdiv_eq_ediv_of_nonneg (by omega), Int.tdiv_eq_ediv_of_nonneg (by omega), Int.tdiv_eq_ediv_of_nonneg (by omega)]
    omega
  have hm : daysBeforeMonth year 1 = 0 := by simp [daysBeforeMonth, daysBeforeMonthTable]
  unfold dateWeekdayC weekdayC ymdToOrdC
  rw [hm, Int.tmod_eq_emod_of_nonneg (by omega), Int.tmod_eq_emod_of_nonneg (by omega)]
  omega

theorem dateC_january (year : Int) :
    dateC year 1 1 = if ¬fitsCInt year then .error (.overflowError "Python int too large to convert to C int")
      else if 1 ≤ year ∧ year ≤ 9999 then .ok (year, 1, 1)
      else .error (.valueError s!"year must be in 1..9999, not {year}") := by
  have h1 : asCInt 1 = .ok 1 := rfl
  have hd : (31 : Int) = daysInMonth year 1 := by simp [daysInMonth, daysInMonthTable]
  unfold dateC
  by_cases hf : fitsCInt year
  · have : asCInt year = .ok year := by unfold asCInt; exact if_pos hf
    simp only [this, h1, bind, Except.bind, not_true_eq_false, if_false, hf]
    unfold checkDate MINYEAR MAXYEAR
    by_cases hy : 1 ≤ year ∧ year ≤ 9999
    · simp [hy, ← hd]
    · simp [hy]
  · have : asCInt year = .error (.overflowError "Python int too large to convert to C int") := by unfold asCInt; exact if_neg hf
    simp only [this, bind, Except.bind, hf, not_false_eq_true, if_true]

theorem calcJulian_is : JulianIs calcJulianFromUorW := by
  intro year w dow mon
  refine ⟨fun h1 h2 n hn hn' hw => ?_, fun h => ?_⟩
  · have hf : fitsCInt year := by unfold fitsCInt; omega
    obtain ⟨e, h3, h4⟩ := weekday_january h1 n hn
    rw [e] at hw
    unfold calcJulianFromUorW
    rw [dateC_january]
    simp only [hf, h1, h2, not_true_eq_false, if_false, and_self, if_true, bind, Except.bind, pure, Except.pure]
    generalize dateWeekdayC year 1 1 = q at hw h3 h4 ⊢
    cases mon <;> simp only [Bool.not_false, Bool.not_true, ite_true, ite_false, Bool.false_eq_true] at hw ⊢ <;>
      by_cases hw0 : w = 0 <;> simp only [hw0, if_true, if_false, true_and, false_and] <;> congr 1 <;>
      (try split) <;> omega
  · unfold calcJulianFromUorW
    rw [dateC_january]
    by_cases hf : fitsCInt year <;> simp [hf, h, bind, Except.bind]

theorem calcJulian_unique {f : Int → Int → Int → Bool → Py Int} (h : JulianIs f) (year w dow : Int) (mon : Bool) :
    f year w dow mon = calcJulianFromUorW year w dow mon := by
  by_cases hy : 1 ≤ year ∧ year ≤ 9999
  · have key : ∃ n, 1 ≤ n ∧ n ≤ 7 ∧ dateWeekdayC year 1 n = (if mon then 0 else 6) := by
      obtain ⟨_, h3, h4⟩ := weekday_january hy.1 1 (by omega)
      refine ⟨((if mon then 0 else 6) - dateWeekdayC year 1 1) % 7 + 1, by omega, by omega, ?_⟩
      rw [(weekday_january hy.1 _ (by omega)).1]
      cases mon <;> simp only [Bool.false_eq_true, if_true, if_false] <;> omega
    obtain ⟨n, h1, h2, h3⟩ := key
    exact ((h year w dow mon).1 hy.1 hy.2 n h1 h2 h3).trans ((calcJulian_is year w dow mon).1 hy.1 hy.2 n h1 h2 h3).symm
  · exact ((h year w dow mon).2 hy).trans ((calcJulian_is year w dow mon).2 hy).symm

/-! ### `_parse_tz` -/

/-- With `us` the microseconds of `timedelta(seconds=gmtoff, microseconds=gmtoff_fraction)`: an offset strictly inside one day
either way gives a `timezone` with exactly that offset, and with the name if it is not empty. `None` and `''` give one with no name of its own, and that
is `timezone.utc` itself (object 0) for no offset. An offset of a day or more is a `ValueError`, whatever the name, and one
that no `timedelta` holds is an `OverflowError`. -/
def ParseTzIs (f : Option String → Int → Int → Py Tz) : Prop :=
  ∀ (name : Option String) (gmtoff fraction : Int),
    let us := gmtoff * 1000000 + fraction
    let days := us / 1000000 / 86400
    let kept := name.filter (· ≠ "")
    (-86400000000 < us ∧ us < 86400000000 → f name gmtoff fraction = .ok (
      if us = 0 ∧ kept = none then tzUTC
      else ⟨1, .timezone ⟨days, us / 1000000 % 86400, us % 1000000⟩ kept⟩)) ∧
    (¬(-86400000000 < us ∧ us < 86400000000) → f name gmtoff fraction = .error (
      if ¬fitsCInt days then .overflowError "Python int too large to convert to C int"
      else if days < -999999999 ∨ 999999999 < days then
        .overflowError s!"days={days}; must have magnitude <= 999999999"
      else .valueError "~offset must be a timedelta strictly between -timedelta(hours=24) and timedelta(hours=24)"))

theorem timezoneNewC_eq (d : Delta) (hs : 0 ≤ d.seconds ∧ d.seconds < 86400) (hu : 0 ≤ d.us ∧ d.us < 1000000) :
    (timezoneNewC 1 d .omitted = if -86400000000 < d.toUs ∧ d.toUs < 86400000000 then
        .ok (if d.toUs = 0 then tzUTC else ⟨1, .timezone d none⟩)
      else .error (.valueError
        "~offset must be a timedelta strictly between -timedelta(hours=24) and timedelta(hours=24)")) ∧
    ∀ n, timezoneNewC 1 d (.str n) = if -86400000000 < d.toUs ∧ d.toUs < 86400000000 then .ok ⟨1, .timezone d (some n)⟩
      else .error (.valueError
        "~offset must be a timedelta strictly between -timedelta(hours=24) and timedelta(hours=24)") := by
  have hr : (-86400000000 < d.toUs ∧ d.toUs < 86400000000) ↔
      ¬((d.days = -1 ∧ d.seconds = 0 ∧ d.us < 1) ∨ d.days < -1 ∨ d.days ≥ 1) := by
    unfold Delta.toUs; omega
  have h0 : d.toUs = 0 ↔ d = ⟨0, 0, 0⟩ := by
    obtain ⟨a, b, c⟩ := d
    simp only [Delta.toUs, Delta.mk.injEq] at *
    omega
  constructor
  · by_cases hz : d = ⟨0, 0, 0⟩
    · subst hz; rfl
    · have hb : d.bool = true := by
        obtain ⟨a, b, c⟩ := d
        simp only [Delta.mk.injEq] at hz
        simp only [Delta.bool]
        simp
        omega
      have hz' := mt h0.mp hz
      unfold timezoneNewC newTimezoneC
      simp only [hb, Bool.not_true, Bool.false_eq_true, if_false, hz']
      by_cases hx : (d.days = -1 ∧ d.seconds = 0 ∧ d.us < 1) ∨ d.days < -1 ∨ d.days ≥ 1
      · rw [if_pos hx, if_neg (fun h => hr.mp h hx)]
      · rw [if_neg hx, if_pos (hr.mpr hx)]
        simp [createTimezoneC, lookUpTimezoneC, hz]
  · intro n
    unfold timezoneNewC
    by_cases hx : (d.days = -1 ∧ d.seconds = 0 ∧ d.us < 1) ∨ d.days < -1 ∨ d.days ≥ 1
    · simp only
      rw [if_pos hx, if_neg (fun h => hr.mp h hx)]
    · simp only
      rw [if_neg hx, if_pos (hr.mpr hx)]
      simp [createTimezoneC, lookUpTimezoneC]

theorem parseTz_is : ParseTzIs parseTz := by
  intro name g u
  simp only
  have hd : deltaC 0 g u 0 0 0 0 = usToDeltaC (g * 1000000 + u) := by
    unfold deltaC; congr 1; omega
  unfold parseTz
  rw [hd]
  generalize g * 1000000 + u = x
  have hm : usToDeltaC x = if ¬fitsCInt (x / 1000000 / 86400) then
        .error (.overflowError "Python int too large to convert to C int")
      else if x / 1000000 / 86400 < -999999999 ∨ 999999999 < x / 1000000 / 86400 then
        .error (.overflowError s!"days={x / 1000000 / 86400}; must have magnitude <= 999999999")
      else .ok ⟨x / 1000000 / 86400, x / 1000000 % 86400, x % 1000000⟩ := by
    simp only [usToDeltaC, asCInt]
    generalize x / 1000000 / 86400 = q
    by_cases h1 : fitsCInt q
    · have h1' : -2 ^ 31 ≤ q ∧ q ≤ 2 ^ 31 - 1 := h1
      by_cases h2 : q < -999999999 ∨ 999999999 < q
      · have : ¬(-999999999 ≤ q ∧ q ≤ 999999999) := by omega
        rw [if_pos h1']
        simp only [bind, Except.bind, h1, not_true_eq_false, if_false, if_pos h2]
        rw [show checkDeltaDayRange q = .error (.overflowError s!"days={q}; must have magnitude <= 999999999") from if_neg this]
      · have : -999999999 ≤ q ∧ q ≤ 999999999 := by omega
        rw [if_pos h1']
        simp only [bind, Except.bind, pure, Except.pure, h1, not_true_eq_false, if_false, if_neg h2]
        rw [show checkDeltaDayRange q = .ok () from if_pos this]
    · have h1' : ¬(-2 ^ 31 ≤ q ∧ q ≤ 2 ^ 31 - 1) := h1
      simp only [h1, h1', if_false, not_false_eq_true, if_true, bind, Except.bind]
  rw [hm]
  have ht : (⟨x / 1000000 / 86400, x / 1000000 % 86400, x % 1000000⟩ : Delta).toUs = x := by
    simp only [Delta.toUs]; omega
  obtain ⟨k1, k2⟩ := timezoneNewC_eq ⟨x / 1000000 / 86400, x / 1000000 % 86400, x % 1000000⟩ (by simp only; omega) (by simp only; omega)
  rw [ht] at k1 k2
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have a1 : fitsCInt (x / 1000000 / 86400) := by unfold fitsCInt; omega
    have a2 : ¬(x / 1000000 / 86400 < -999999999 ∨ 999999999 < x / 1000000 / 86400) := by omega
    simp only [a1, a2, not_true_eq_false, if_false, bind, Except.bind]
    rw [if_pos h] at k1
    cases name with
    | none => simp only [k1]; by_cases h0 : x = 0 <;> simp [h0]
    | some n =>
      by_cases hn : n = ""
      · subst hn; simp only [ne_eq, not_true_eq_false, if_false, k1]; by_cases h0 : x = 0 <;> simp [h0, Option.filter]
      · simp only [ne_eq, hn, not_false_eq_true, if_true, k2, if_pos h]; simp [hn, Option.filter]
  · by_cases a1 : fitsCInt (x / 1000000 / 86400)
    · by_cases a2 : x / 1000000 / 86400 < -999999999 ∨ 999999999 < x / 1000000 / 86400
      · simp only [a1, a2, not_true_eq_false, if_false, if_true, bind, Except.bind]
      · simp only [a1, a2, not_true_eq_false, if_false, bind, Except.bind]
        rw [if_neg h] at k1
        cases name with
        | none => simp only [k1]
        | some n => simp only [k2, if_neg h, k1, ite_self]
    · simp only [a1, not_false_eq_true, if_true, bind, Except.bind]

theorem parseTz_unique {f : Option String → Int → Int → Py Tz} (h : ParseTzIs f) (name : Option String) (g u : Int) :
    f name g u = parseTz name g u := by
  by_cases hx : -86400000000 < g * 1000000 + u ∧ g * 1000000 + u < 86400000000
  · exact ((h name g u).1 hx).trans ((parseTz_is name g u).1 hx).symm
  · exact ((h name g u).2 hx).trans ((parseTz_is name g u).2 hx).symm

end PyLean.Datetime
