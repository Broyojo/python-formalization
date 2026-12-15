import PyLean.Datetime.StrptimeLocaleFind

/-!
`LocaleTime.__calc_date_time` (Lib/_strptime.py:181-258) for every environment, and the
refutation that `LC_date` does not depend on the time zone names.
-/

set_option linter.deprecated false

namespace PyLean.Datetime.StrpLoc

open PyLean PyLean.StrSearch

/-- A run of `s = s.replace(old, new, count)`. -/
def applyEdits (s : S) (es : List (S × S × Int)) : Py S :=
  es.foldlM (fun s e => replace s e.1 e.2.1 e.2.2) s

/-- The `%Z` edits of _strptime.py:235-238: every nonempty name, in iteration order. -/
def tzEdits (tzs : List S) : List (S × S × Int) :=
  (tzs.filter (· ≠ [])).map fun tz => (tz, [37, 90], -1)

theorem tzReplace_eq : ∀ (s : S) (tzs : List S), tzReplace s tzs = applyEdits s (tzEdits tzs)
  | s, [] => rfl
  | s, tz :: tzs => by
    unfold tzReplace applyEdits tzEdits
    by_cases h : tz ≠ []
    · have h' : decide (tz ≠ []) = true := by simpa using h
      simp only [List.foldlM_cons, if_pos h, List.filter_cons, h', ↓reduceIte, List.map_cons]
      cases replace s tz [37, 90] with
      | error e => rfl
      | ok s' => exact tzReplace_eq s' tzs
    · have h' : decide (tz ≠ []) = false := by simpa using h
      simp only [List.foldlM_cons, if_neg h, List.filter_cons, h']
      exact tzReplace_eq s tzs

theorem pairsReplace_eq : ∀ (s : S) (ps : List (S × S)),
    pairsReplace s ps = applyEdits s (ps.map fun p => (p.1, p.2, -1))
  | s, [] => rfl
  | s, p :: ps => by
    unfold pairsReplace applyEdits
    simp only [List.foldlM_cons, List.map_cons]
    cases replace s p.1 p.2 with
    | error e => rfl
    | ok s' => exact pairsReplace_eq s' ps

/-- The `(n, d)` pairs a non-`None` `LC_alt_digits` gives: its `n`-th entry when it has one,
else `time.strftime(d, magic)`. -/
def altEntry (env : Env) (xs : List S) (nd : Nat × S) : Py (S × S) :=
  if nd.1 < xs.length then .ok (xs.getD nd.1 [], nd.2) else (·, nd.2) <$> env.strftime nd.2 magicTT

/-- The pairs `LC_alt_digits = None` gives: the two Arabic-Indic digits of `n`, and the last one
alone when `n < 10`. -/
def arabicPairs : List (S × S) :=
  altDirectives.flatMap fun nd =>
    ([0x660 + nd.1 / 10, 0x660 + nd.1 % 10], nd.2) :: if nd.1 < 10 then [([0x660 + nd.1 % 10], nd.2)] else []

/-- One round of the `for directive` loop, with the `%Z` replacements (nonempty names only) and
the `replacement_pairs` each as one run of edits. -/
def roundSpec (env : Env) (st : DTIn) (p : List (S × S)) (d : S) : Py S := do
  let cf ← lower (← env.strftime d magicTT)
  let cf ← replace cf [37] [37, 37]
  let cf ← match ← findWeekdayFormat env st.fWeekday st.aWeekday d with
    | some (lst, fmt) => if lst ≠ [] then do replace cf (← getIdx lst 2) fmt 1 else pure cf
    | none => pure cf
  let cf ← match ← findMonthFormat env st.fMonth st.aMonth d with
    | some (lst, fmt) => if lst ≠ [] then do replace cf (← getIdx lst 3) fmt 1 else pure cf
    | none => pure cf
  let pm ← getIdx st.amPm 1
  let cf ← if pm ≠ [] then replace cf pm [37, 112] else pure cf
  let cf ← applyEdits cf (tzEdits st.timezone.flatten)
  let cf := if !isAsciiS cf ∧ st.alt = .none then normDigits cf else cf
  let cf ← applyEdits cf (p.map fun q => (q.1, q.2, -1))
  let s2 ← env.strftime d magicTT2
  replace cf [49, 49] (if contains s2 [48, 48] then [37, 87] else [37, 85])

/-- `LocaleTime.__calc_date_time` for every environment and every attribute state.
`replacement_pairs` is `arabicPairs ++ fixed` when `LC_alt_digits` is `None`, just the eleven
fixed pairs when it is `()` or `[]`, and otherwise `altEntry` for each of the nine
directives (the first `strftime` failure propagating) followed by the fixed pairs. Each of
`%c`, `%x`, `%X`, `%r` then goes through `roundSpec`, in that order, the first exception
propagating; the four results are `(LC_date_time, LC_date, LC_time, LC_time_ampm)`. -/
def DateTimeExact : Prop :=
  ∀ (env : Env) (st : DTIn),
    replacementPairs env .none = .ok (arabicPairs ++ fixedPairs) ∧
    replacementPairs env (.tup []) = .ok fixedPairs ∧
    replacementPairs env (.lst []) = .ok fixedPairs ∧
    (∀ xs, xs ≠ [] →
      replacementPairs env (.tup xs) = (fun l => l ++ fixedPairs) <$> altDirectives.mapM (altEntry env xs) ∧
      replacementPairs env (.lst xs) = (fun l => l ++ fixedPairs) <$> altDirectives.mapM (altEntry env xs)) ∧
    (∀ e, replacementPairs env st.alt = .error e → calcDateTime env st = .error e) ∧
    (∀ p, replacementPairs env st.alt = .ok p →
      calcDateTime env st = do
        let c ← roundSpec env st p dirC
        let x ← roundSpec env st p dirX
        let bx ← roundSpec env st p dirBigX
        let r ← roundSpec env st p dirR
        return ⟨c, x, bx, r⟩)

theorem dateTimeOne_eq (env : Env) (st : DTIn) (p : List (S × S)) (d : S) :
    dateTimeOne env st p d = roundSpec env st p d := by
  have h1 : tzReplace = fun s tzs => applyEdits s (tzEdits tzs) := funext fun s => funext (tzReplace_eq s)
  have h2 : pairsReplace = fun s ps => applyEdits s (ps.map fun q => (q.1, q.2, -1)) :=
    funext fun s => funext (pairsReplace_eq s)
  unfold dateTimeOne roundSpec
  rw [h1, h2]; rfl

theorem altPairs_some (env : Env) (xs : List S) (h : xs ≠ []) (nd : Nat × S) :
    altPairs env (.tup xs) nd = (fun q => [q]) <$> altEntry env xs nd ∧
    altPairs env (.lst xs) nd = (fun q => [q]) <$> altEntry env xs nd := by
  obtain ⟨n, d⟩ := nd
  unfold altPairs altEntry
  by_cases hn : n < xs.length
  · simp [hn, Functor.map, Except.map]
  · have : ¬ xs.length > n := by omega
    simp only [this, ↓reduceIte, hn, bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
    constructor <;> (cases env.strftime d magicTT <;> rfl)

theorem mapM_singletons {α β : Type} (f : α → Py β) :
    ∀ xs : List α, (xs.mapM (fun a => (fun q => [q]) <$> f a)).map List.flatten = xs.mapM f
  | [] => rfl
  | a :: as => by
    have ih := mapM_singletons f as
    simp only [List.mapM_cons]
    cases hfa : f a with
    | error e => rfl
    | ok b =>
      cases hr : List.mapM (fun a => (fun q => [q]) <$> f a) as with
      | error e => rw [hr] at ih; rw [← ih]; rfl
      | ok v => rw [hr] at ih; rw [← ih]; rfl

theorem dateTimeExact_proven : DateTimeExact := by
  intro env st
  refine ⟨?_, ?_, ?_, fun xs hxs => ?_, fun e he => ?_, fun p hp => ?_⟩
  · rfl
  · simp [replacementPairs, Alt.truthy, pure, Except.pure, bind, Except.bind]
  · simp [replacementPairs, Alt.truthy, pure, Except.pure, bind, Except.bind]
  · have ht : (Alt.tup xs).truthy = true := by simp [Alt.truthy, List.isEmpty_iff, hxs]
    have hl : (Alt.lst xs).truthy = true := by simp [Alt.truthy, List.isEmpty_iff, hxs]
    have e1 : altPairs env (.tup xs) = fun nd => (fun q => [q]) <$> altEntry env xs nd :=
      funext fun nd => (altPairs_some env xs hxs nd).1
    have e2 : altPairs env (.lst xs) = fun nd => (fun q => [q]) <$> altEntry env xs nd :=
      funext fun nd => (altPairs_some env xs hxs nd).2
    constructor
    · simp only [replacementPairs, ht, true_or, ↓reduceIte, e1, mapM_singletons]
      cases altDirectives.mapM (altEntry env xs) <;> rfl
    · simp only [replacementPairs, hl, true_or, ↓reduceIte, e2, mapM_singletons]
      cases altDirectives.mapM (altEntry env xs) <;> rfl
  · simp [calcDateTime, he, bind, Except.bind]
  · have hf : dateTimeOne env st p = roundSpec env st p := funext (dateTimeOne_eq env st p)
    simp only [calcDateTime, hp, bind, Except.bind, hf]

/-! ### The time zone names leak into `LC_date` -/

/-- `LC_date` (the `%x` format `strptime` uses) is the same whatever the time zone names are:
`%x` prints no time zone, so its format should not depend on one. -/
def DateFormatTzIndependent : Prop :=
  ∀ (env : Env) (st : DTIn) (tz1 tz2 : List (List S)),
    (fun o => o.date) <$> calcDateTime env { st with timezone := tz1 } =
      (fun o => o.date) <$> calcDateTime env { st with timezone := tz2 }

def digits2 (n : Int) : S := [48 + (n / 10 % 10).toNat, 48 + (n % 10).toNat]

/-- glibc's sv_SE.UTF-8 (`d_fmt "%Y-%m-%d"`, `t_fmt "%H:%M:%S"`), as far as these four
directives go; `%c` keeps only its date and time. -/
def svStrftime (fmt : S) (tt : List Int) : Py S :=
  let y := tt.getD 0 0
  let date : S := digits2 (y / 100) ++ digits2 y ++ [45] ++ digits2 (tt.getD 1 0) ++ [45] ++ digits2 (tt.getD 2 0)
  let time : S := digits2 (tt.getD 3 0) ++ [58] ++ digits2 (tt.getD 4 0) ++ [58] ++ digits2 (tt.getD 5 0)
  if fmt = dirX then .ok date
  else if fmt = dirC then .ok (date ++ [32] ++ time)
  else .ok time

def svEnv : Env :=
  { strftime := svStrftime, dayAbbr := fun _ => .ok [], dayName := fun _ => .ok [],
    monthAbbr := fun _ => .ok [], monthName := fun _ => .ok [], getlang := fun _ => .ok (none, none),
    tzset := .ok (), tzname0 := ([45, 48, 51], [45, 48, 51]), daylight0 := 0,
    tzname1 := ([45, 48, 51], [45, 48, 51]), daylight1 := 0, setOrder := id }

/-- Names as sv_SE has them (ASCII spellings), `am_pm` empty as in sv_SE, `LC_alt_digits`
`()`, time zone `-03` as `TZ=America/Sao_Paulo` gives. -/
def svDT : DTIn :=
  { fWeekday := [[109, 97, 110], [116, 105, 115], [111, 110, 115], [116, 111, 114], [102, 114, 101],
      [108, 111, 114], [115, 111, 110]],
    aWeekday := [[109, 97, 110], [116, 105, 115], [111, 110, 115], [116, 111, 114], [102, 114, 101],
      [108, 111, 114], [115, 111, 110]],
    fMonth := [[], [106, 97, 110], [102, 101, 98], [109, 97, 114], [97, 112, 114], [109, 97, 106],
      [106, 117, 110], [106, 117, 108], [97, 117, 103], [115, 101, 112], [111, 107, 116], [110, 111, 118],
      [100, 101, 99]],
    aMonth := [[], [106, 97, 110], [102, 101, 98], [109, 97, 114], [97, 112, 114], [109, 97, 106],
      [106, 117, 110], [106, 117, 108], [97, 117, 103], [115, 101, 112], [111, 107, 116], [110, 111, 118],
      [100, 101, 99]],
    amPm := [[], []], alt := .tup [], timezone := [] }

/-- With `-03` among the names, `%x` (`1999-03-17`) becomes `%Y%Z-%d` instead of `%Y-%m-%d`. -/
theorem svDate_witness :
    (fun o => o.date) <$> calcDateTime svEnv { svDT with timezone := [[utc, gmt, [45, 48, 51]], []] } =
      .ok [37, 89, 37, 90, 45, 37, 100] ∧
    (fun o => o.date) <$> calcDateTime svEnv { svDT with timezone := [[utc, gmt, [45, 48, 51]], []] } ≠
      (fun o => o.date) <$> calcDateTime svEnv { svDT with timezone := [[utc, gmt], []] } := by
  decide +kernel

theorem dateFormatTzIndependent_refuted : ¬ DateFormatTzIndependent := fun h =>
  svDate_witness.2 (h svEnv svDT _ _)

end PyLean.Datetime.StrpLoc
