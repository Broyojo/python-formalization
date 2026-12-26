import PyLean.Datetime.StrptimePatSpec

/-!
What `_strptime` (Lib/_strptime.py:534-807) does. `CoreIs` is the part after the match: it gives the outcome for the groups that
the match found, in the order of the pattern, with a `LocaleTime`. `StrptimeIs` is the whole call, over any world.
-/

namespace PyLean.Datetime

open PyLean PyLean.CoreLibs.Functools.Eff

section
variable {α β : Type}

/-- `r` is the outcome of the next operation: an exception of it is the outcome `R` of all, and for a value `k` holds. -/
def Next (r : Py α) (R : Py β) (k : α → Prop) : Prop := (∀ e, r = .error e → R = .error e) ∧ ∀ a, r = .ok a → k a

theorem next_of {r : Py α} {f : α → Py β} {R : Py β} {k : α → Prop} (hR : R = r >>= f) (h : ∀ a, R = f a → k a) : Next r R k := by
  subst hR
  refine ⟨fun e he => ?_, fun a ha => h a ?_⟩ <;> subst r <;> rfl

theorem Next.det {r : Py α} {R R' : Py β} {k k' : α → Prop} (h : Next r R k) (h' : Next r R' k')
    (hk : ∀ a, k a → k' a → R = R') : R = R' := by
  cases r with
  | error e => exact (h.1 e rfl).trans (h'.1 e rfl).symm
  | ok a => exact hk a (h.2 a rfl) (h'.2 a rfl)

/-! ### The value of one group -/

/-- `xs.index(x)`: the first position that has `x`, and the text of the `ValueError` when none has. -/
def IndexIs (xs : List String) (x : String) (r : Py Int) : Prop :=
  (∀ i : Nat, xs[i]? = some x → (∀ j < i, xs[j]? ≠ some x) → r = .ok i) ∧
  (x ∉ xs → r = .error (.valueError "list.index(x): x not in list"))

/-- `parse_int(s)`: the first position of `s` in the alternative digits, or `int(s)` when it is not there or there are none. -/
def ParseIntIs (alt : Option (List String)) (s : String) (r : Py Int) : Prop :=
  (∀ i : Nat, (alt.getD [])[i]? = some s → (∀ j < i, (alt.getD [])[j]? ≠ some s) → r = .ok i) ∧
  (s ∉ alt.getD [] → r = pyInt s.toList)

/-- `v` padded on the right with zeros to six characters, as a number: the microseconds of a fraction. -/
def micros (v : List Char) : Py Int := pyInt (v ++ List.replicate (6 - v.length) '0')

/-- The offset for a sign, the two digits of the hours and of the minutes, the characters for the seconds, none or two, and the digits of the
fraction: microseconds and seconds, both negative for `-`. -/
def OffsetIs (sign : Char) (hh mm ss fraction : List Char) (r : Py (Int × Option Int)) : Prop :=
  Next (pyInt hh) r fun h => Next (pyInt mm) r fun m => Next (if ss = [] then .ok 0 else pyInt ss) r fun s =>
    Next (micros fraction) r fun us =>
      r = .ok (if sign = '-' then (-us, some (-(h * 3600 + m * 60 + s))) else (us, some (h * 3600 + m * 60 + s)))

/-- What a text of `%z` or `%:z` is, as microseconds and seconds. `Z` is no offset. A colon after the hours needs one after the
minutes when anything follows them. Without a colon after the hours the two characters after the minutes are the seconds, so `+0530:15` is
the `ValueError` of `int(':1')`. The regular expressions match no text of another shape. -/
def ZoneIs (text : String) (r : Py (Int × Option Int)) : Prop :=
  match text.toList with
  | ['Z'] => r = .ok (0, some 0)
  | [sign, h1, h2, ':', m1, m2] => OffsetIs sign [h1, h2] [m1, m2] [] [] r
  | sign :: h1 :: h2 :: ':' :: m1 :: m2 :: c :: rest =>
    if c = ':' then OffsetIs sign [h1, h2] [m1, m2] (rest.take 2) (rest.drop 3) r
    else r = .error (.valueError s!"Inconsistent use of : in {text}")
  | sign :: h1 :: h2 :: m1 :: m2 :: rest =>
    if m1 = ':' then r = parseZ text else OffsetIs sign [h1, h2] [m1, m2] (rest.take 2) (rest.drop 3) r
  | _ => r = parseZ text

/-- The position in `timezone` of the first set that has the name `z`; -1 when none has, and also when the two names of the time
zone are the same though it has daylight saving time, except for `utc` and `gmt`. `old` stays in those two cases. -/
def ZoneNameIs (lt : LocaleTimeV) (z : String) (old new : Int) : Prop :=
  (∀ (i : Nat) (names : List String), lt.timezone[i]? = some names → z ∈ names →
    (∀ j < i, ∀ names', lt.timezone[j]? = some names' → z ∉ names') →
    new = if lt.ambiguousTz = true ∧ z ≠ "utc" ∧ z ≠ "gmt" then old else (i : Int)) ∧
  ((∀ names ∈ lt.timezone, z ∉ names) → new = old)

/-- The next step of the loop over the groups (:610-733): the group `key` sets its part of `st`. The text of a group is
`found[key]`. A group that took no part has none, and only `z` and `colon_z` can be such groups (`strptime-time-re-init`). -/
def GroupIs (lt : LocaleTimeV) (found : StrpFound) (st : StrpState) (key : String) (R : Py StrpState) : Prop :=
  let text := (foundGet found key).getD ""
  let number (R : Py StrpState) (k : Int → StrpState) : Prop := ∃ r, ParseIntIs lt.altDigits text r ∧ Next r R fun n => R = .ok (k n)
  let plain (R : Py StrpState) (k : Int → StrpState) : Prop := Next (pyInt text.toList) R fun n => R = .ok (k n)
  let name (names : List String) (R : Py StrpState) (k : Int → StrpState) : Prop :=
    Next (strLower text) R fun x => ∃ r, IndexIs names x r ∧ Next r R fun n => R = .ok (k n)
  match key with
  | "y" => ∃ r, ParseIntIs lt.altDigits text r ∧ Next r R fun y =>
      match foundGet found "C" with
      | some c => ∃ r, ParseIntIs lt.altDigits c r ∧ Next r R fun c => R = .ok { st with year := some (c * 100 + y) }
      | none => R = .ok { st with year := some (if y < 69 then 2000 + y else 1900 + y) }
  | "Y" => plain R fun n => { st with year := some n }
  | "G" => plain R fun n => { st with isoYear := some n }
  | "m" => number R fun n => { st with month := n }
  | "B" => name lt.fMonth R fun n => { st with month := n }
  | "b" => name lt.aMonth R fun n => { st with month := n }
  | "d" => number R fun n => { st with day := n }
  | "H" => number R fun n => { st with hour := n }
  | "I" => ∃ r, ParseIntIs lt.altDigits text r ∧ Next r R fun h =>
      Next (strLower ((foundGet found "p").getD "")) R fun ampm =>
        (∀ pm, lt.amPm[1]? = some pm → R = .ok { st with hour :=
          if ampm = pm then (if h = 12 then 12 else h + 12) else (if h = 12 then 0 else h) }) ∧
        (lt.amPm[1]? = none → R = .error (.indexError "list index out of range"))
  | "M" => number R fun n => { st with minute := n }
  | "S" => number R fun n => { st with second := n }
  | "f" => Next (micros text.toList) R fun n => R = .ok { st with fraction := n }
  | "A" => name lt.fWeekday R fun n => { st with weekday := some n }
  | "a" => name lt.aWeekday R fun n => { st with weekday := some n }
  | "w" => plain R fun n => { st with weekday := some (if n = 0 then 6 else n - 1) }
  | "u" => plain R fun n => { st with weekday := some (n - 1) }
  | "j" => plain R fun n => { st with julian := some n }
  | "U" => plain R fun n => { st with weekOfYear := some n, weekOfYearStart := some 6 }
  | "W" => plain R fun n => { st with weekOfYear := some n, weekOfYearStart := some 0 }
  | "V" => plain R fun n => { st with isoWeek := some n }
  | "z" | "colon_z" =>
    match foundGet found key with
    | none => R = .ok st
    | some z => ∃ r, ZoneIs z r ∧ Next r R fun p =>
        R = .ok { st with gmtoff := p.2, gmtoffFraction := if z = "Z" then st.gmtoffFraction else p.1 }
  | "Z" => Next (strLower text) R fun z => ∃ tz, ZoneNameIs lt z st.tz tz ∧ R = .ok { st with tz := tz }
  | _ => R = .ok st

/-- The loop: each group in turn, and an exception of one ends it. Then `k` holds of the state. -/
def GroupsThen (lt : LocaleTimeV) (found : StrpFound) (R : Py β) (k : StrpState → Prop) : List String → StrpState → Prop
  | [], st => k st
  | key :: keys, st => ∃ r, GroupIs lt found st key r ∧ Next r R fun st => GroupsThen lt found R k keys st

/-! ### The date -/

/-- The end (:794-807), for the date and the day of the year: the weekday is the one that was given, though it need not fit the date,
and otherwise that of the date; the year is 1900 when February 29 came without a year. -/
def FinishIs (st : StrpState) (tzname : Option String) (noYear : Bool) (R : Py StrpResult) (y m d julian : Int) : Prop :=
  let result (weekday : Int) : StrpResult := ⟨if noYear then 1900 else y, m, d, st.hour, st.minute, st.second, weekday, julian,
    st.tz, tzname, st.gmtoff, st.fraction, st.gmtoffFraction⟩
  match st.weekday with
  | some w => R = .ok (result w)
  | none => Next (dateC y m d) R fun _ => R = .ok (result (dateWeekdayC y m d))

/-- From a date: it has to be a date, and its day of the year is counted from January 1. -/
def FromDate (R : Py β) (k : Int → Int → Int → Int → Prop) (y m d : Int) : Prop :=
  Next (dateC y m d) R fun _ => Next (dateC y 1 1) R fun _ => k y m d (ymdToOrdC y m d - ymdToOrdC y 1 1 + 1)

/-- From the day `j` of the year `y`: the date is that many days after December 31, and can be in another year. -/
def FromDay (R : Py β) (k : Int → Int → Int → Int → Prop) (y j : Int) : Prop :=
  Next (dateC y 1 1) R fun _ => Next (fromordinalC (ymdToOrdC y 1 1 + (j - 1))) R fun p => k p.1 p.2.1 p.2.2 j

/-- After the loop (:735-793). First the combinations that are refused, in this order. Then the year: 1900 when there is none, but
1904 for February 29. Then the date: from the day of the year if that was given; else, with a weekday, from the week of
`%U` or `%W`, where a day before January 1 is counted in the year before, or from the ISO year and week; else from the month and day. -/
def EndIs (st : StrpState) (tzname : Option String) (R : Py StrpResult) : Prop :=
  if st.isoYear ≠ none ∧ st.julian ≠ none then
    R = .error (.valueError "Day of the year directive '%j' is not compatible with ISO year directive '%G'. Use '%Y' instead.")
  else if st.isoYear ≠ none ∧ (st.isoWeek = none ∨ st.weekday = none) then
    R = .error (.valueError "ISO year directive '%G' must be used with the ISO week directive '%V' and a weekday directive ('%A', '%a', '%w', or '%u').")
  else if st.isoYear = none ∧ st.isoWeek ≠ none ∧ (st.year = none ∨ st.weekday = none) then
    R = .error (.valueError "ISO week directive '%V' must be used with the ISO year directive '%G' and a weekday directive ('%A', '%a', '%w', or '%u').")
  else if st.isoYear = none ∧ st.isoWeek ≠ none then
    R = .error (.valueError "ISO week directive '%V' is incompatible with the year directive '%Y'. Use the ISO year '%G' instead.")
  else
    let leapDay := st.year = none ∧ st.month = 2 ∧ st.day = 29
    let year := st.year.getD (if st.month = 2 ∧ st.day = 29 then 1904 else 1900)
    let finish := FinishIs st tzname (decide leapDay) R
    match st.julian, st.weekday, st.weekOfYear, st.isoYear, st.isoWeek with
    | some j, _, _, _, _ => FromDay R finish year j
    | none, some weekday, some week, _, _ =>
      Next (calcJulianFromUorW year week weekday (decide (st.weekOfYearStart = some 0))) R fun j =>
        if 0 < j then FromDay R finish year j
        else FromDay R finish (year - 1) (j + if isLeap (year - 1) then 366 else 365)
    | none, some weekday, none, some isoYear, some isoWeek =>
      Next (fromisocalendarC isoYear isoWeek (weekday + 1)) R fun p => FromDate R finish p.1 p.2.1 p.2.2
    | none, _, _, _, _ => FromDate R finish year st.month st.day

/-- `f` gives, for the groups of a match, the result of `_strptime` or its exception: the loop over the groups, from the defaults
(January 1, midnight, time zone -1, nothing else set), and then the date. -/
def CoreIs (f : LocaleTimeV → StrpFound → Py StrpResult) : Prop :=
  ∀ (lt : LocaleTimeV) (found : StrpFound),
    GroupsThen lt found (f lt found) (fun st => EndIs st (foundGet found "Z") (f lt found)) (found.map (·.1))
      { isoYear := none, year := none, month := 1, day := 1, hour := 0, minute := 0, second := 0, fraction := 0, tz := -1,
        gmtoff := none, gmtoffFraction := 0, isoWeek := none, weekOfYear := none, weekOfYearStart := none, weekday := none,
        julian := none }

/-! ### The mirror does this -/

theorem findIdx_first (xs : List String) (x : String) :
    (∀ i : Nat, xs[i]? = some x → (∀ j < i, xs[j]? ≠ some x) → xs.findIdx? (· == x) = some i) ∧
    (x ∉ xs → xs.findIdx? (· == x) = none) := by
  constructor
  · intro i hi hj
    rw [List.findIdx?_eq_some_iff_getElem]
    obtain ⟨hl, he⟩ := List.getElem?_eq_some_iff.mp hi
    refine ⟨hl, by simp [he], fun j hji => ?_⟩
    have := hj j hji
    rw [List.getElem?_eq_getElem (by omega)] at this
    simpa using this
  · intro h
    rw [List.findIdx?_eq_none_iff]
    intro y hy
    simp only [beq_eq_false_iff_ne, ne_eq]
    rintro rfl
    exact h hy

theorem first_exists (xs : List String) (x : String) (h : x ∈ xs) :
    ∃ i : Nat, xs[i]? = some x ∧ ∀ j < i, xs[j]? ≠ some x := by
  induction xs with
  | nil => exact nomatch h
  | cons y ys ih =>
    by_cases e : y = x
    · exact ⟨0, by simp [e], by simp⟩
    · obtain ⟨i, h1, h2⟩ := ih (by rcases List.mem_cons.mp h with h | h; exact absurd h.symm e; exact h)
      refine ⟨i + 1, by simpa using h1, fun j hj => ?_⟩
      cases j with
      | zero => simpa using e
      | succ j => simpa using h2 j (by omega)

theorem index_is (xs : List String) (x : String) : IndexIs xs x (listIndex xs x) := by
  obtain ⟨a, b⟩ := findIdx_first xs x
  unfold listIndex
  exact ⟨fun i h1 h2 => by rw [a i h1 h2], fun h => by rw [b h]⟩

theorem index_det {xs : List String} {x : String} {r r' : Py Int} (h : IndexIs xs x r) (h' : IndexIs xs x r') : r = r' := by
  by_cases hx : x ∈ xs
  · obtain ⟨i, h1, h2⟩ := first_exists xs x hx
    exact (h.1 i h1 h2).trans (h'.1 i h1 h2).symm
  · exact (h.2 hx).trans (h'.2 hx).symm

theorem parseInt_is (lt : LocaleTimeV) (s : String) : ParseIntIs lt.altDigits s (parseIntLt lt s) := by
  unfold parseIntLt ParseIntIs
  cases lt.altDigits with
  | none => simp
  | some ds =>
    obtain ⟨a, b⟩ := findIdx_first ds s
    simp only [Option.getD_some]
    cases ds with
    | nil => simp
    | cons d ds =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, if_false]
      exact ⟨fun i h1 h2 => by rw [a i h1 h2], fun h => by rw [b h]⟩

theorem parseInt_det {alt : Option (List String)} {s : String} {r r' : Py Int} (h : ParseIntIs alt s r)
    (h' : ParseIntIs alt s r') : r = r' := by
  by_cases hx : s ∈ alt.getD []
  · obtain ⟨i, h1, h2⟩ := first_exists _ s hx
    exact (h.1 i h1 h2).trans (h'.1 i h1 h2).symm
  · exact (h.2 hx).trans (h'.2 hx).symm

theorem findZone_is (amb : Bool) (z : String) (l : List (List String)) (n : Nat) (old : Int) :
    (∀ (i : Nat) (names : List String), l[i]? = some names → z ∈ names →
      (∀ j < i, ∀ names', l[j]? = some names' → z ∉ names') →
      (findZone amb z n l).getD old = if amb = true ∧ z ≠ "utc" ∧ z ≠ "gmt" then old else ((n + i : Nat) : Int)) ∧
    ((∀ names ∈ l, z ∉ names) → (findZone amb z n l).getD old = old) := by
  induction l generalizing n with
  | nil => simp [findZone]
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := ih (n + 1)
    unfold findZone
    by_cases ha : z ∈ a
    · have hc : a.contains z = true := by simpa using ha
      rw [if_pos hc]
      refine ⟨fun i names hi hz hj => ?_, fun h => absurd ha (h a List.mem_cons_self)⟩
      cases i with
      | zero => split <;> simp
      | succ i => exact absurd ha (hj 0 (by omega) a rfl)
    · have hc : ¬a.contains z = true := by simpa using ha
      rw [if_neg hc]
      refine ⟨fun i names hi hz hj => ?_, fun h => h2 fun names hn => h names (List.mem_cons_of_mem _ hn)⟩
      cases i with
      | zero => cases hi; exact absurd hz ha
      | succ i =>
        have := h1 i names hi hz fun j hji names' hn => hj (j + 1) (by omega) names' hn
        rw [this, show n + 1 + i = n + (i + 1) by omega]

theorem zoneName_det {lt : LocaleTimeV} {z : String} {old a b : Int} (h : ZoneNameIs lt z old a) (h' : ZoneNameIs lt z old b) :
    a = b := by
  by_cases hz : ∀ names ∈ lt.timezone, z ∉ names
  · exact (h.2 hz).trans (h'.2 hz).symm
  · have key : ∀ l : List (List String), (¬∀ names ∈ l, z ∉ names) → ∃ (i : Nat) (names : List String), l[i]? = some names ∧ z ∈ names ∧
        ∀ j < i, ∀ names', l[j]? = some names' → z ∉ names' := by
      intro l
      induction l with
      | nil => intro h; exact absurd (fun _ h => nomatch h) h
      | cons a l ih =>
        intro h
        by_cases ha : z ∈ a
        · exact ⟨0, a, rfl, ha, fun j hj => absurd hj (by omega)⟩
        · obtain ⟨i, names, h1, h2, h3⟩ := ih fun hl => h fun names hn => by
            rcases List.mem_cons.mp hn with rfl | hn
            · exact ha
            · exact hl names hn
          refine ⟨i + 1, names, h1, h2, fun j hj names' hn => ?_⟩
          cases j with
          | zero => cases hn; exact ha
          | succ j => exact h3 j (by omega) names' hn
    obtain ⟨i, names, h1, h2, h3⟩ := key _ hz
    exact (h.1 i names h1 h2 h3).trans (h'.1 i names h1 h2 h3).symm

theorem offset_det {sign : Char} {hh mm ss fr : List Char} {r r' : Py (Int × Option Int)} (h : OffsetIs sign hh mm ss fr r)
    (h' : OffsetIs sign hh mm ss fr r') : r = r' :=
  h.det h' fun _ h h' => h.det h' fun _ h h' => h.det h' fun _ h h' => h.det h' fun _ h h' => h.trans h'.symm

theorem zone_det {z : String} {r r' : Py (Int × Option Int)} (h : ZoneIs z r) (h' : ZoneIs z r') : r = r' := by
  revert h h'
  unfold ZoneIs
  split
  · exact fun h h' => h.trans h'.symm
  · exact offset_det
  · split
    · exact offset_det
    · exact fun h h' => h.trans h'.symm
  · split
    · exact fun h h' => h.trans h'.symm
    · exact offset_det
  · exact fun h h' => h.trans h'.symm

theorem offsetOf_is (sign h1 h2 m1 m2 : Char) (rest : List Char) :
    OffsetIs sign [h1, h2] [m1, m2] (rest.take 2) (rest.drop 3) (offsetOf (sign :: h1 :: h2 :: m1 :: m2 :: rest)) := by
  refine next_of rfl fun h hR => ?_
  refine next_of hR fun m hR => ?_
  refine next_of hR fun s hR => ?_
  refine next_of hR fun us hR => ?_
  rw [hR]
  have e : h * 60 * 60 + m * 60 + s = h * 3600 + m * 60 + s := by omega
  simp only [List.head?_cons, Option.some.injEq, e]
  split <;> rfl

theorem zone_is (z : String) : ZoneIs z (parseZ z) := by
  have head : z.toList ≠ ['Z'] → parseZ z = (dropColons z z.toList >>= offsetOf) := fun h => by
    unfold parseZ; rw [if_neg h]
  unfold ZoneIs
  split
  · rename_i heq
    unfold parseZ
    rw [if_pos heq]
  · rename_i sign h1 h2 m1 m2 heq
    rw [head (by rw [heq]; simp), heq]
    exact offsetOf_is sign h1 h2 m1 m2 []
  · rename_i sign h1 h2 m1 m2 c rest heq
    rw [head (by rw [heq]; simp), heq]
    have e : dropColons z (sign :: h1 :: h2 :: ':' :: m1 :: m2 :: c :: rest) =
        if c = ':' then .ok (sign :: h1 :: h2 :: m1 :: m2 :: rest)
        else .error (.valueError s!"Inconsistent use of : in {z}") := by
      unfold dropColons
      by_cases hc : c = ':' <;> simp [hc]
    rw [e]
    by_cases hc : c = ':'
    · rw [if_pos hc, if_pos hc]
      exact offsetOf_is sign h1 h2 m1 m2 rest
    · rw [if_neg hc, if_neg hc]
      rfl
  · rename_i sign h1 h2 m1 m2 rest _ _ heq
    split
    · rfl
    · rename_i hc
      rw [head (by rw [heq]; simp), heq]
      have e : dropColons z (sign :: h1 :: h2 :: m1 :: m2 :: rest) = .ok (sign :: h1 :: h2 :: m1 :: m2 :: rest) := by
        unfold dropColons
        simp [hc]
      rw [e]
      exact offsetOf_is sign h1 h2 m1 m2 rest
  · rfl

/-! ### The loop -/

theorem group_is (lt : LocaleTimeV) (found : StrpFound) (st : StrpState) (key : String) :
    GroupIs lt found st key (strpStep lt found st key) := by
  unfold GroupIs
  have num : ∀ (t : String) (k : Int → Py StrpState) (P : Int → Py StrpState → Prop), (∀ n, P n (k n)) →
      ∀ R, R = (parseIntLt lt t >>= k) → ∃ r, ParseIntIs lt.altDigits t r ∧ Next r R fun n => P n R := by
    intro t k P h R hR
    exact ⟨_, parseInt_is lt t, next_of hR fun n hn => by rw [hn]; exact h n⟩
  have nam : ∀ (t : String) (names : List String) (k : Int → StrpState) (R : Py StrpState),
      R = (strLower t >>= fun x => listIndex names x >>= fun n => pure (k n)) →
      Next (strLower t) R fun x => ∃ r, IndexIs names x r ∧ Next r R fun n => R = .ok (k n) := by
    intro t names k R hR
    exact next_of hR fun x hR => ⟨_, index_is names x, next_of hR fun _ h => h⟩
  simp only
  split
  · refine ⟨_, parseInt_is lt _, next_of rfl fun y hR => ?_⟩
    cases hc : foundGet found "C" with
    | none =>
      simp only [hc] at hR
      rw [hR]
      by_cases h : y < 69
      · have h' : y ≤ 68 := by omega
        simp only [h, h', if_true, Int.add_comm]; rfl
      · have h' : ¬y ≤ 68 := by omega
        simp only [h, h', if_false, Int.add_comm]; rfl
    | some c =>
      simp only [hc] at hR
      refine ⟨_, parseInt_is lt _, next_of hR fun c hR => ?_⟩
      rw [hR, Int.add_comm]; rfl
  · exact next_of rfl fun _ h => h
  · exact next_of rfl fun _ h => h
  · exact num _ _ (fun _ R => R = _) (fun _ => rfl) _ rfl
  · exact nam _ _ _ _ rfl
  · exact nam _ _ _ _ rfl
  · exact num _ _ (fun _ R => R = _) (fun _ => rfl) _ rfl
  · exact num _ _ (fun _ R => R = _) (fun _ => rfl) _ rfl
  · refine ⟨_, parseInt_is lt _, next_of rfl fun h hR => next_of hR fun ampm hR => ?_⟩
    cases hp : lt.amPm[1]? with
    | none =>
      simp only [hp] at hR
      exact ⟨fun _ h => (nomatch h), fun _ => hR⟩
    | some pm =>
      simp only [hp] at hR
      refine ⟨fun pm' h' => ?_, fun h => nomatch h⟩
      cases h'
      rw [hR]
      by_cases ha : ampm = pm <;> by_cases h12 : h = 12 <;> simp [ha, h12] <;> rfl
  · exact num _ _ (fun _ R => R = _) (fun _ => rfl) _ rfl
  · exact num _ _ (fun _ R => R = _) (fun _ => rfl) _ rfl
  · exact next_of rfl fun _ h => h
  · exact nam _ _ _ _ rfl
  · exact nam _ _ _ _ rfl
  · exact next_of rfl fun _ h => h
  · exact next_of rfl fun _ h => h
  · exact next_of rfl fun _ h => h
  · exact next_of rfl fun _ h => h
  · exact next_of rfl fun _ h => h
  · exact next_of rfl fun _ h => h
  · cases hz : foundGet found "z" with
    | none => simp only [strpStep, hz]; rfl
    | some z => 
      refine ⟨_, zone_is z, next_of (f := fun p => .ok { st with gmtoff := p.2, gmtoffFraction := if z = "Z" then st.gmtoffFraction else p.1 }) ?_ fun _ h => h⟩
      simp [strpStep, hz]; rfl
  · cases hz : foundGet found "colon_z" with
    | none => simp only [strpStep, hz]; rfl
    | some z => 
      refine ⟨_, zone_is z, next_of (f := fun p => .ok { st with gmtoff := p.2, gmtoffFraction := if z = "Z" then st.gmtoffFraction else p.1 }) ?_ fun _ h => h⟩
      simp [strpStep, hz]; rfl
  · refine next_of rfl fun z hR => ⟨_, ?_, hR⟩
    have := findZone_is lt.ambiguousTz z lt.timezone 0 st.tz
    simpa [ZoneNameIs] using this
  · unfold strpStep
    split <;> first | contradiction | rfl

theorem group_det {lt : LocaleTimeV} {found : StrpFound} {st : StrpState} {key : String} {R R' : Py StrpState}
    (h : GroupIs lt found st key R) (h' : GroupIs lt found st key R') : R = R' := by
  have num : ∀ {t : String} {k : Int → StrpState},
      (∃ r, ParseIntIs lt.altDigits t r ∧ Next r R fun n => R = .ok (k n)) →
      (∃ r, ParseIntIs lt.altDigits t r ∧ Next r R' fun n => R' = .ok (k n)) → R = R' := by
    rintro t k ⟨r, h1, h2⟩ ⟨r', h1', h2'⟩
    cases parseInt_det h1 h1'
    exact h2.det h2' fun _ h h' => h.trans h'.symm
  have pl : ∀ {r : Py Int} {k : Int → StrpState}, Next r R (fun n => R = .ok (k n)) → Next r R' (fun n => R' = .ok (k n)) → R = R' :=
    fun h h' => h.det h' fun _ h h' => h.trans h'.symm
  have nam : ∀ {t : String} {names : List String} {k : Int → StrpState},
      Next (strLower t) R (fun x => ∃ r, IndexIs names x r ∧ Next r R fun n => R = .ok (k n)) →
      Next (strLower t) R' (fun x => ∃ r, IndexIs names x r ∧ Next r R' fun n => R' = .ok (k n)) → R = R' := by
    intro t names k h h'
    refine h.det h' ?_
    rintro x ⟨r, h1, h2⟩ ⟨r', h1', h2'⟩
    cases index_det h1 h1'
    exact pl h2 h2'
  have zon : ∀ {o : Option String},
      (match o with
        | none => R = .ok st
        | some z => ∃ r, ZoneIs z r ∧ Next r R fun p =>
            R = .ok { st with gmtoff := p.2, gmtoffFraction := if z = "Z" then st.gmtoffFraction else p.1 }) →
      (match o with
        | none => R' = .ok st
        | some z => ∃ r, ZoneIs z r ∧ Next r R' fun p =>
            R' = .ok { st with gmtoff := p.2, gmtoffFraction := if z = "Z" then st.gmtoffFraction else p.1 }) → R = R' := by
    intro o h h'
    cases o with
    | none => exact h.trans h'.symm
    | some z =>
      obtain ⟨r, h1, h2⟩ := h
      obtain ⟨r', h1', h2'⟩ := h'
      cases zone_det h1 h1'
      exact h2.det h2' fun _ h h' => h.trans h'.symm
  revert h h'
  unfold GroupIs
  simp only
  split
  · rintro ⟨r, h1, h2⟩ ⟨r', h1', h2'⟩
    cases parseInt_det h1 h1'
    refine h2.det h2' fun y => ?_
    cases foundGet found "C" with
    | none => exact fun h h' => h.trans h'.symm
    | some c => 
      rintro ⟨r, h1, h2⟩ ⟨r', h1', h2'⟩
      cases parseInt_det h1 h1'
      exact h2.det h2' fun _ h h' => h.trans h'.symm
  · exact pl
  · exact pl
  · exact num
  · exact nam
  · exact nam
  · exact num
  · exact num
  · rintro ⟨r, h1, h2⟩ ⟨r', h1', h2'⟩
    cases parseInt_det h1 h1'
    refine h2.det h2' fun y h h' => h.det h' fun a h h' => ?_
    cases hp : lt.amPm[1]? with
    | none => exact (h.2 hp).trans (h'.2 hp).symm
    | some pm => exact (h.1 pm hp).trans (h'.1 pm hp).symm
  · exact num
  · exact num
  · exact pl
  · exact nam
  · exact nam
  · exact pl
  · exact pl
  · exact pl
  · exact pl
  · exact pl
  · exact pl
  · exact zon
  · exact zon
  · intro h h'
    refine h.det h' ?_
    rintro z ⟨tz, h1, h2⟩ ⟨tz', h1', h2'⟩
    cases zoneName_det h1 h1'
    exact h2.trans h2'.symm
  · exact fun h h' => h.trans h'.symm

theorem groups_of {lt : LocaleTimeV} {found : StrpFound} {R : Py β} {k : StrpState → Prop} {g : StrpState → Py β}
    (hk : ∀ st, R = g st → k st) : ∀ (keys : List String) (st : StrpState),
    R = (keys.foldlM (strpStep lt found) st >>= g) → GroupsThen lt found R k keys st
  | [], _, hR => hk _ hR
  | key :: keys, st, hR => by
    refine ⟨_, group_is lt found st key, next_of (f := fun st => keys.foldlM (strpStep lt found) st >>= g) (hR.trans ?_)
      fun st hR => groups_of hk keys st hR⟩
    rw [List.foldlM_cons]
    cases strpStep lt found st key <;> rfl

theorem groups_det {lt : LocaleTimeV} {found : StrpFound} {R R' : Py β} {k k' : StrpState → Prop}
    (hk : ∀ st, k st → k' st → R = R') : ∀ (keys : List String) (st : StrpState),
    GroupsThen lt found R k keys st → GroupsThen lt found R' k' keys st → R = R'
  | [], _, h, h' => hk _ h h'
  | key :: keys, st, ⟨r, h1, h2⟩, ⟨r', h1', h2'⟩ => by
    cases group_det h1 h1'
    exact h2.det h2' fun st h h' => groups_det hk keys st h h'

/-! ### The end -/

theorem finish_det {st : StrpState} {tzname : Option String} {b : Bool} {R R' : Py StrpResult} {y m d j : Int}
    (h : FinishIs st tzname b R y m d j) (h' : FinishIs st tzname b R' y m d j) : R = R' := by
  revert h h'
  unfold FinishIs
  cases st.weekday with
  | none => exact fun h h' => h.det h' fun _ h h' => h.trans h'.symm
  | some w => exact fun h h' => h.trans h'.symm

theorem end_det {st : StrpState} {tzname : Option String} {R R' : Py StrpResult} (h : EndIs st tzname R)
    (h' : EndIs st tzname R') : R = R' := by
  have day : ∀ {b : Bool} {y j : Int}, FromDay R (FinishIs st tzname b R) y j → FromDay R' (FinishIs st tzname b R') y j → R = R' :=
    fun h h' => Next.det h h' fun _ h h' => h.det h' fun _ h h' => finish_det h h'
  have date : ∀ {b : Bool} {y m d : Int}, FromDate R (FinishIs st tzname b R) y m d →
      FromDate R' (FinishIs st tzname b R') y m d → R = R' :=
    fun h h' => Next.det h h' fun _ h h' => h.det h' fun _ h h' => finish_det h h'
  revert h h'
  unfold EndIs
  split
  · exact fun h h' => h.trans h'.symm
  split
  · exact fun h h' => h.trans h'.symm
  split
  · exact fun h h' => h.trans h'.symm
  split
  · exact fun h h' => h.trans h'.symm
  simp only
  split
  · exact day
  · intro h h'
    refine h.det h' fun j => ?_
    split
    · exact day
    · exact day
  · exact fun h h' => h.det h' fun _ => date
  · exact date

theorem end_is (st : StrpState) (tzname : Option String) : EndIs st tzname (strptimeEnd st tzname) := by
  unfold EndIs
  split
  · rename_i h
    obtain ⟨a, b⟩ := h
    have : refuseCombination st = .error (.valueError "Day of the year directive '%j' is not compatible with ISO year directive '%G'. Use '%Y' instead.") := by
      unfold refuseCombination
      rw [if_pos (Option.isSome_iff_ne_none.mpr a), if_pos (Option.isSome_iff_ne_none.mpr b)]
    unfold strptimeEnd; rw [this]; rfl
  rename_i n1
  split
  · rename_i h
    obtain ⟨a, b⟩ := h
    have hj : ¬st.julian.isSome = true := fun hj => n1 ⟨a, Option.isSome_iff_ne_none.mp hj⟩
    have : refuseCombination st = .error (.valueError "ISO year directive '%G' must be used with the ISO week directive '%V' and a weekday directive ('%A', '%a', '%w', or '%u').") := by
      unfold refuseCombination
      rw [if_pos (Option.isSome_iff_ne_none.mpr a), if_neg hj, if_pos (by simpa using b)]
    unfold strptimeEnd; rw [this]; rfl
  rename_i n2
  split
  · rename_i h
    obtain ⟨a, b, c⟩ := h
    have : refuseCombination st = .error (.valueError "ISO week directive '%V' must be used with the ISO year directive '%G' and a weekday directive ('%A', '%a', '%w', or '%u').") := by
      unfold refuseCombination
      rw [if_neg (by simp [a]), if_pos (Option.isSome_iff_ne_none.mpr b), if_pos (by simpa using c)]
    unfold strptimeEnd; rw [this]; rfl
  rename_i n3
  split
  · rename_i h
    obtain ⟨a, b⟩ := h
    have : refuseCombination st = .error (.valueError "ISO week directive '%V' is incompatible with the year directive '%Y'. Use the ISO year '%G' instead.") := by
      unfold refuseCombination
      rw [if_neg (by simp [a]), if_pos (Option.isSome_iff_ne_none.mpr b), if_neg (fun c => n3 ⟨a, b, by simpa using c⟩)]
    unfold strptimeEnd; rw [this]; rfl
  rename_i n4
  have ok : refuseCombination st = .ok () := by
    unfold refuseCombination
    by_cases a : st.isoYear = none
    · rw [if_neg (by simp [a]), if_neg (fun b => n4 ⟨a, Option.isSome_iff_ne_none.mp b⟩)]
    · rw [if_pos (Option.isSome_iff_ne_none.mpr a), if_neg (fun hj => n1 ⟨a, Option.isSome_iff_ne_none.mp hj⟩),
        if_neg (fun b => n2 ⟨a, by simpa using b⟩)]
  have year : yearOrDefault st =
      (st.year.getD (if st.month = 2 ∧ st.day = 29 then 1904 else 1900), decide (st.year = none ∧ st.month = 2 ∧ st.day = 29)) := by
    unfold yearOrDefault
    cases st.year with
    | some y => simp
    | none => by_cases h : st.month = 2 ∧ st.day = 29 <;> simp [h]
  have eq : strptimeEnd st tzname = (weekToDate st (yearOrDefault st).1 >>= fun p => julianAndDate p >>=
      strptimeFinish st tzname (yearOrDefault st).2) := by
    unfold strptimeEnd
    rw [ok]
    rfl
  rw [year] at eq
  simp only at eq ⊢
  generalize strptimeEnd st tzname = R at eq ⊢
  generalize decide (st.year = none ∧ st.month = 2 ∧ st.day = 29) = b at eq ⊢
  generalize st.year.getD (if st.month = 2 ∧ st.day = 29 then 1904 else 1900) = y at eq ⊢
  have fin : ∀ {y m d j : Int}, R = strptimeFinish st tzname b (y, m, d, j) → FinishIs st tzname b R y m d j := by
    intro y m d j hR
    unfold FinishIs
    unfold strptimeFinish at hR
    cases hw : st.weekday with
    | some w => rw [hw] at hR; exact hR
    | none =>
      rw [hw] at hR
      refine next_of (f := fun _ => .ok _) (hR.trans ?_) fun _ h => h
      simp only
      cases dateC y m d <;> rfl
  have day : ∀ {y m d j : Int}, R = (julianAndDate (y, m, d, some j) >>= strptimeFinish st tzname b) →
      FromDay R (FinishIs st tzname b R) y j := by
    intro y m d j hR
    refine next_of (f := fun _ => fromordinalC (ymdToOrdC y 1 1 + (j - 1)) >>= fun p =>
      strptimeFinish st tzname b (p.1, p.2.1, p.2.2, j)) (hR.trans ?_) fun _ hR => next_of hR fun p hR => fin hR
    rw [Int.add_comm]
    simp only [julianAndDate, bind, Except.bind]
    cases dateC y 1 1 with
    | error e => rfl
    | ok v => 
      simp only
      cases fromordinalC (j - 1 + ymdToOrdC y 1 1) <;> rfl
  have date : ∀ {y m d : Int}, R = (julianAndDate (y, m, d, none) >>= strptimeFinish st tzname b) →
      FromDate R (FinishIs st tzname b R) y m d := by
    intro y m d hR
    refine next_of (f := fun _ => dateC y 1 1 >>= fun _ =>
      strptimeFinish st tzname b (y, m, d, ymdToOrdC y m d - ymdToOrdC y 1 1 + 1)) (hR.trans ?_)
      fun _ hR => next_of hR fun p hR => fin hR
    simp only [julianAndDate, bind, Except.bind]
    cases dateC y m d with
    | error e => rfl
    | ok v => 
      simp only
      cases dateC y 1 1 <;> rfl
  unfold weekToDate at eq
  split
  · rename_i j h
    simp only [h] at eq
    exact day eq
  · rename_i weekday week h1 h2 h3
    simp only [h1, h2, h3] at eq
    have hb : (st.weekOfYearStart == some 0) = decide (st.weekOfYearStart = some 0) := by
      cases h : st.weekOfYearStart with
      | none => rfl
      | some w => by_cases h0 : w = 0 <;> simp [h0]
    rw [hb] at eq
    refine ⟨fun e h => ?_, fun j h => ?_⟩
    · rw [h] at eq; exact eq
    · rw [h] at eq
      by_cases hj : 0 < j
      · rw [if_pos hj]
        have hj' : ¬j ≤ 0 := by omega
        simp only [bind, Except.bind, hj', if_false] at eq
        exact day eq
      · rw [if_neg hj]
        have hj' : j ≤ 0 := by omega
        simp only [bind, Except.bind, hj', if_true] at eq
        exact day eq
  · rename_i weekday isoYear isoWeek h1 h2 h3 h4 h5
    simp only [h1, h2, h3, h4, h5] at eq
    refine ⟨fun e h => ?_, fun p h => ?_⟩
    · rw [h] at eq; exact eq
    · rw [h] at eq
      exact date eq
  · rename_i h1 h2 h3
    have : weekToDate st y = .ok (y, st.month, st.day, none) := by
      unfold weekToDate
      rw [h1]
      cases hw : st.weekday with
      | none => rfl
      | some w =>
        cases hk : st.weekOfYear with
        | some k => exact (h2 w k hw hk).elim
        | none =>
          cases hy : st.isoYear with
          | none => rfl
          | some iy =>
            cases hz : st.isoWeek with
            | none => rfl
            | some iw => exact (h3 w iy iw hw hk hy hz).elim
    unfold weekToDate at this
    rw [this] at eq
    exact date eq

theorem core_is : CoreIs strptimeCore := fun lt found =>
  groups_of (R := strptimeCore lt found) (g := fun st => strptimeEnd st (foundGet found "Z")) (fun st hR => by rw [hR]; exact end_is st _) (found.map (·.1)) {} rfl

theorem core_unique {f : LocaleTimeV → StrpFound → Py StrpResult} (h : CoreIs f) (lt : LocaleTimeV) (found : StrpFound) :
    f lt found = strptimeCore lt found :=
  groups_det (fun _ h h' => end_det h h') _ _ (h lt found) (core_is lt found)

end

/-! ### The whole call -/

section
variable {σ Rx : Type}

/-- What `_strptime` does when the match is `m` (:576-807): a match that ends before the text does is a `ValueError` with the rest
of the text, which blames `%:z` when that directive took part and the rest starts with no colon. Otherwise it is `strptimeCore` for the groups of the
match (`CoreIs`), where the time zone names are the current ones. -/
def AfterMatch (lt : LocaleTimeV) (now : (String × String) × Int) (data : String) (m : StrpMatch) (r : Py StrpResult) : Prop :=
  if data.length = m.endPos then
    r = strptimeCore { lt with ambiguousTz := decide (now.1.1 = now.1.2 ∧ now.2 ≠ 0) } m.groups
  else match data.toList.drop m.endPos, foundGet m.groups "colon_z" with
    | [], some _ => r = .error (.indexError "string index out of range")
    | c :: rest, some _ =>
      if c = ':' then r = .error (.valueError s!"unconverted data remains: {String.ofList (c :: rest)}")
      else r = .error (.valueError s!"Missing colon in %:z before '{String.ofList (c :: rest)}', got '{data}'")
    | rest, none => r = .error (.valueError s!"unconverted data remains: {String.ofList rest}")

/-- The text of the `ValueError` for the unknown directive `key` (:560-569): every `\s` is taken out of it, and nothing left means a `%` at
the end or before white space; otherwise the first backslash is taken out. -/
def badDirectiveText (key format : String) : String :=
  let bad := replaceF ['\\', 's'] [] key.length key.toList
  if bad = [] then s!"stray % in format '{format}'"
  else s!"'{String.ofList (bad.takeWhile (· ≠ '\\') ++ (bad.dropWhile (· ≠ '\\')).drop 1)}' is a bad directive in format '{format}'"

/-- `_strptime(data_string, format)`. Both arguments have to be a `str`, the first one first. Then, for the globals `g`:

* the cached `TimeRE` is used if its locale has the language, the time zone names and the daylight flag of now, and otherwise a new
  `TimeRE()` takes its place, which empties the cache of regular expressions; an exception while it is made leaves both as they were;
* a cache of more than five regular expressions is emptied;
* the regular expression of the format comes from the cache, or from `compile`, and then goes into the cache. A `KeyError` of `compile` is the `ValueError` of
  `badDirectiveText`, and any other exception, such as `re.PatternError` for a format that has a group twice, is the outcome as it is;
* then the match: none is a `ValueError` with both texts as `repr` writes them, and otherwise it is `AfterMatch`. -/
def StrptimeIs (f : {σ Rx : Type} → SWorld σ Rx → StrArg → StrArg → EM (StrpGlobals Rx × σ) StrpResult) : Prop :=
  ∀ {σ Rx : Type} (w : SWorld σ Rx) (g : StrpGlobals Rx) (s : σ),
    (∀ cls format, f w (.other cls) format (g, s) =
      (.error (.typeError s!"strptime() argument 0 must be str, not {cls}"), g, s)) ∧
    (∀ data cls, f w (.str data) (.other cls) (g, s) =
      (.error (.typeError s!"strptime() argument 1 must be str, not {cls}"), g, s)) ∧
    ∀ data format R, R = f w (.str data) (.str format) (g, s) →
      let matched (rx : Rx) (g : StrpGlobals Rx) (s : σ) : Prop :=
        Then (up (w.rxMatch rx data) (g, s)) R fun found s' =>
          match found with
          | none => R = (.error (.valueError s!"time data {reprText data} does not match format {reprText format}"), s')
          | some m => ∃ r, AfterMatch g.timeRE.locale.v (w.tz s'.2) data m r ∧ R = (r, s')
      let regex (tre : TimeREObj) (cache : List (String × Rx)) (s : σ) : Prop :=
        let cache := if 5 < cache.length then [] else cache
        match cache.lookup format, compileE w tre.map format s with
        | some rx, _ => matched rx ⟨tre, cache⟩ s
        | none, (.ok rx, s) => matched rx ⟨tre, cache ++ [(format, rx)]⟩ s
        | none, (.error (.keyError key), s) => R = (.error (.valueError (badDirectiveText key format)), ⟨tre, cache⟩, s)
        | none, (.error e, s) => R = (.error e, ⟨tre, cache⟩, s)
      Then (up w.getlang (g, s)) R fun lang s =>
        if lang = g.timeRE.locale.lang ∧ w.tz s.2 = (g.timeRE.locale.tzname, g.timeRE.locale.daylight) then
          regex g.timeRE g.regexes s.2
        else Then (up (timeREInit w (pure false, g.timeRE.locale)) (g, s.2)) R fun tre s => regex tre [] s.2

theorem badDirective_text (key format : String) :
    badDirectiveError key format = .valueError (badDirectiveText key format) := by
  have e : (strReplace key "\\s" "").toList = replaceF ['\\', 's'] [] key.length key.toList := by
    unfold strReplace; simp
  unfold badDirectiveError badDirectiveText
  simp only
  rw [← e]
  generalize strReplace key "\\s" "" = bad
  by_cases hb : bad.toList = []
  · have : bad.isEmpty = true := by simpa [String.isEmpty_iff] using hb
    rw [if_pos this, if_pos hb]
  · have : ¬bad.isEmpty = true := by simpa [String.isEmpty_iff] using hb
    rw [if_neg this, if_neg hb]

theorem after_is (lt : LocaleTimeV) (now : (String × String) × Int) (data : String) (m : StrpMatch) :
    AfterMatch lt now data m (strptimeTail { lt with ambiguousTz := decide (now.1.1 = now.1.2 ∧ now.2 ≠ 0) } data.toList m.endPos
      m.groups (m.groups.lookup "colon_z")) := by
  have hl : data.length = data.toList.length := String.length_toList.symm
  unfold AfterMatch strptimeTail strptimeEndCheck foundGet
  by_cases h : data.length = m.endPos
  · rw [if_pos h, if_neg (by rw [← hl]; exact fun c => c h)]
    rfl
  · rw [if_neg h, if_pos (by rw [← hl]; exact h)]
    simp only
    rcases m.groups.lookup "colon_z" with _ | _ | z
    · cases data.toList.drop m.endPos <;> rfl
    · cases data.toList.drop m.endPos <;> rfl
    · cases data.toList.drop m.endPos with
      | nil => rfl
      | cons c r =>
        by_cases hc : c = ':'
        · simp only [Option.join, hc, if_true]; rfl
        · simp only [Option.join, hc, if_false]; simp [hc]; rfl

theorem after_det {lt : LocaleTimeV} {now : (String × String) × Int} {data : String} {m : StrpMatch} {r r' : Py StrpResult}
    (h : AfterMatch lt now data m r) (h' : AfterMatch lt now data m r') : r = r' := by
  revert h h'
  unfold AfterMatch
  split
  · exact fun h h' => h.trans h'.symm
  · split
    · exact fun h h' => h.trans h'.symm
    · split <;> exact fun h h' => h.trans h'.symm
    · exact fun h h' => h.trans h'.symm

/-- `strptimeE` after the regular expression is there. -/
def matchE (w : SWorld σ Rx) (data format : String) (p : Rx × LocaleObj) : EM (StrpGlobals Rx × σ) StrpResult := do
  match ← up (w.rxMatch p.1 data) with
  | none => raise (.valueError s!"time data {reprText data} does not match format {reprText format}")
  | some m => do
    let now ← up fun s => (.ok (w.tz s), s)
    let v := { p.2.v with ambiguousTz := decide (now.1.1 = now.1.2 ∧ now.2 ≠ 0) }
    fun s => (strptimeTail v data.toList m.endPos m.groups (m.groups.lookup "colon_z"), s)

theorem strptimeE_eq (w : SWorld σ Rx) (data format : String) :
    strptimeE w (.str data) (.str format) = (cachedRegex w format >>= matchE w data format) := rfl

/-- `cachedRegex` after the check of the locale. -/
def regexE (w : SWorld σ Rx) (format : String) : EM (StrpGlobals Rx × σ) (Rx × LocaleObj) := do
  let g ← getGlobals
  if g.regexes.length > CACHE_MAX_SIZE then setGlobals ⟨g.timeRE, []⟩
  let g ← getGlobals
  match g.regexes.lookup format with
  | some rx => pure (rx, g.timeRE.locale)
  | none => do
    let rx ← up (badDirective format (compileE w g.timeRE.map format))
    setGlobals ⟨g.timeRE, g.regexes ++ [(format, rx)]⟩
    pure (rx, g.timeRE.locale)

theorem cachedRegex_run (w : SWorld σ Rx) (format : String) (g : StrpGlobals Rx) (s : σ) {α : Type}
    (k : Rx × LocaleObj → EM (StrpGlobals Rx × σ) α) :
    (cachedRegex w format >>= k) (g, s) =
      match w.getlang s with
      | (.error e, s) => (.error e, g, s)
      | (.ok lang, s) =>
        if lang = g.timeRE.locale.lang ∧ w.tz s = (g.timeRE.locale.tzname, g.timeRE.locale.daylight) then
          (regexE w format >>= k) (g, s)
        else
          match timeREInit w (pure false, g.timeRE.locale) s with
          | (.error e, s) => (.error e, g, s)
          | (.ok tre, s) => (regexE w format >>= k) (⟨tre, []⟩, s) := by
  have hb : cachedRegex w format = (do
      let g ← getGlobals
      let lang ← up w.getlang
      let now ← up fun s => (.ok (w.tz s), s)
      if lang ≠ g.timeRE.locale.lang ∨ now.1 ≠ g.timeRE.locale.tzname ∨ now.2 ≠ g.timeRE.locale.daylight then
        (up (timeREInit w (pure false, g.timeRE.locale)) >>= fun tre => setGlobals ⟨tre, []⟩ >>= fun _ => regexE w format)
      else regexE w format) := by
    unfold cachedRegex regexE
    funext s
    simp only [bind_run, getGlobals, up]
    rcases w.getlang s.2 with ⟨_ | lang, _⟩
    · rfl
    · simp only
      split <;> rfl
  rw [hb]
  simp only [bind_run, getGlobals, up]
  rcases w.getlang s with ⟨e | lang, s'⟩
  · rfl
  · simp only
    have hc : (lang ≠ g.timeRE.locale.lang ∨ (w.tz s').1 ≠ g.timeRE.locale.tzname ∨ (w.tz s').2 ≠ g.timeRE.locale.daylight) ↔
        ¬(lang = g.timeRE.locale.lang ∧ w.tz s' = (g.timeRE.locale.tzname, g.timeRE.locale.daylight)) := by
      rw [Prod.ext_iff (x := w.tz s')]
      constructor
      · rintro (h | h | h) ⟨a, b, c⟩ <;> contradiction
      · intro h
        by_cases a : lang = g.timeRE.locale.lang
        · by_cases b : (w.tz s').1 = g.timeRE.locale.tzname
          · exact .inr (.inr fun c => h ⟨a, b, c⟩)
          · exact .inr (.inl b)
        · exact .inl a
    by_cases h : lang = g.timeRE.locale.lang ∧ w.tz s' = (g.timeRE.locale.tzname, g.timeRE.locale.daylight)
    · rw [if_pos h, if_neg (fun c => hc.mp c h)]
    · rw [if_neg h, if_pos (hc.mpr h)]
      simp only [bind_run, up, setGlobals]
      rcases timeREInit w (pure false, g.timeRE.locale) s' with ⟨_ | _, _⟩ <;> rfl

theorem then_up {G α β : Type} {m : EM σ α} {g : G} {s : σ} {R : Py β × (G × σ)} {k : α → G × σ → Prop}
    (he : ∀ e s', m s = (.error e, s') → R = (.error e, g, s')) (h : ∀ a s', m s = (.ok a, s') → k a (g, s')) :
    Then (up m (g, s)) R k := by
  unfold up
  rcases hm : m s with ⟨e | a, s'⟩
  · exact ⟨fun _ _ h => by cases h; exact he _ _ hm, fun _ _ h => nomatch congrArg Prod.fst h⟩
  · exact ⟨fun _ _ h => (nomatch congrArg Prod.fst h), fun _ _ h' => by cases h'; exact h _ _ hm⟩

theorem regexE_run (w : SWorld σ Rx) (data format : String) (tre : TimeREObj) (cache : List (String × Rx)) (s : σ) :
    (regexE w format >>= matchE w data format) (⟨tre, cache⟩, s) =
      let cache := if 5 < cache.length then [] else cache
      match cache.lookup format, badDirective format (compileE w tre.map format) s with
      | some rx, _ => matchE w data format (rx, tre.locale) (⟨tre, cache⟩, s)
      | none, (.ok rx, s) => matchE w data format (rx, tre.locale) (⟨tre, cache ++ [(format, rx)]⟩, s)
      | none, (.error e, s) => (.error e, ⟨tre, cache⟩, s) := by
  unfold regexE
  by_cases hc : 5 < cache.length
  · simp only [bind_run, getGlobals, setGlobals, ite_run, gt_iff_lt, CACHE_MAX_SIZE, hc, if_true, up, List.lookup_nil]
    rcases badDirective format (compileE w tre.map format) s with ⟨_ | _, _⟩ <;> rfl
  · simp only [bind_run, getGlobals, setGlobals, ite_run, gt_iff_lt, CACHE_MAX_SIZE, hc, if_false, up, pure_run]
    cases cache.lookup format with
    | some rx => rfl
    | none =>
      simp only [bind_run, up, setGlobals, getGlobals]
      rcases badDirective format (compileE w tre.map format) s with ⟨_ | _, _⟩ <;> rfl

theorem strptime_is : StrptimeIs strptimeE := by
  intro σ Rx w g s
  refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun data format R hR => ?_⟩
  have matched : ∀ (rx : Rx) (g : StrpGlobals Rx) (s : σ), R = matchE w data format (rx, g.timeRE.locale) (g, s) →
      Then (up (w.rxMatch rx data) (g, s)) R fun found s' =>
          match found with
          | none => R = (.error (.valueError s!"time data {reprText data} does not match format {reprText format}"), s')
          | some m => ∃ r, AfterMatch g.timeRE.locale.v (w.tz s'.2) data m r ∧ R = (r, s') := by
    intro rx g s hR
    refine next_step hR fun found s' hR => ?_
    cases found with
    | none => exact hR
    | some m => exact ⟨_, after_is _ _ _ _, hR⟩
  have regex : ∀ (tre : TimeREObj) (cache : List (String × Rx)) (s : σ),
      R = (regexE w format >>= matchE w data format) (⟨tre, cache⟩, s) →
      let cache := if 5 < cache.length then [] else cache
      match cache.lookup format, compileE w tre.map format s with
      | some rx, _ => Then (up (w.rxMatch rx data) (⟨tre, cache⟩, s)) R fun found s' =>
          match found with
          | none => R = (.error (.valueError s!"time data {reprText data} does not match format {reprText format}"), s')
          | some m => ∃ r, AfterMatch tre.locale.v (w.tz s'.2) data m r ∧ R = (r, s')
      | none, (.ok rx, s) => Then (up (w.rxMatch rx data) (⟨tre, cache ++ [(format, rx)]⟩, s)) R fun found s' =>
          match found with
          | none => R = (.error (.valueError s!"time data {reprText data} does not match format {reprText format}"), s')
          | some m => ∃ r, AfterMatch tre.locale.v (w.tz s'.2) data m r ∧ R = (r, s')
      | none, (.error (.keyError key), s) => R = (.error (.valueError (badDirectiveText key format)), ⟨tre, cache⟩, s)
      | none, (.error e, s) => R = (.error e, ⟨tre, cache⟩, s) := by
    intro tre cache s hR
    rw [regexE_run] at hR
    revert hR
    simp only
    generalize (if 5 < cache.length then [] else cache) = cache
    cases cache.lookup format with
    | some rx => exact matched rx ⟨tre, cache⟩ s
    | none =>
      unfold badDirective
      rcases compileE w tre.map format s with ⟨e | rx, s'⟩
      · cases e <;> first | exact fun h => h | (intro h; simp only [badDirective_text] at h; exact h)
      · exact matched rx ⟨tre, cache ++ [(format, rx)]⟩ s'
  have hR : R = (cachedRegex w format >>= matchE w data format) (g, s) := hR
  rw [cachedRegex_run] at hR
  refine then_up (fun e s' h => by rw [h] at hR; exact hR) fun lang s' h => ?_
  rw [h] at hR
  simp only at hR ⊢
  split at hR
  · rename_i h; rw [if_pos h]; exact regex _ _ _ hR
  · rename_i h; rw [if_neg h]
    refine then_up (fun e s'' h => by rw [h] at hR; exact hR) fun tre s'' h => ?_
    rw [h] at hR
    exact regex _ _ _ hR

theorem strptime_unique {f : {σ Rx : Type} → SWorld σ Rx → StrArg → StrArg → EM (StrpGlobals Rx × σ) StrpResult}
    (h : StrptimeIs f) (w : SWorld σ Rx) (data format : StrArg) (s : StrpGlobals Rx × σ) :
    f w data format s = strptimeE w data format s := by
  obtain ⟨g, s⟩ := s
  obtain ⟨a, b, c⟩ := h w g s
  obtain ⟨a', b', c'⟩ := strptime_is w g s
  cases data with
  | other cls => exact (a cls format).trans (a' cls format).symm
  | str data =>
    cases format with
    | other cls => exact (b data cls).trans (b' data cls).symm
    | str format =>
      have c := c data format _ rfl
      have c' := c' data format _ rfl
      have matched : ∀ {R R' : Py StrpResult × (StrpGlobals Rx × σ)} {lt : LocaleTimeV} {o : Py (Option StrpMatch) × (StrpGlobals Rx × σ)},
          (Then o R fun found s' =>
            match found with
            | none => R = (.error (.valueError s!"time data {reprText data} does not match format {reprText format}"), s')
            | some m => ∃ r, AfterMatch lt (w.tz s'.2) data m r ∧ R = (r, s')) →
          (Then o R' fun found s' =>
            match found with
            | none => R' = (.error (.valueError s!"time data {reprText data} does not match format {reprText format}"), s')
            | some m => ∃ r, AfterMatch lt (w.tz s'.2) data m r ∧ R' = (r, s')) → R = R' := by
        intro R R' lt o h h'
        refine next_det h h' fun found s' h h' => ?_
        cases found with
        | none => exact h.trans h'.symm
        | some m =>
          obtain ⟨r, h1, h2⟩ := h
          obtain ⟨r', h1', h2'⟩ := h'
          cases after_det h1 h1'
          exact h2.trans h2'.symm
      refine next_det c c' fun lang s' h h' => ?_
      split at h
      · rename_i hc
        rw [if_pos hc] at h'
        revert h'; revert h
        simp only
        split <;> first | (intro h h'; exact matched h h') | exact fun h h' => h.trans h'.symm
      · rename_i hc
        rw [if_neg hc] at h'
        refine next_det h h' fun tre s'' h h' => ?_
        revert h'; revert h
        simp only
        split <;> first | (intro h h'; exact matched h h') | exact fun h h' => h.trans h'.symm

end

end PyLean.Datetime
