import PyLean.Datetime.StrptimeLocaleProps

/-!
`LocaleTime.__find_month_format` and `LocaleTime.__find_weekday_format`
(Lib/_strptime.py:260-320) for every environment.
-/

set_option linter.deprecated false

namespace PyLean.Datetime.StrpLoc

open PyLean PyLean.StrSearch

/-- The loop body of both methods, given the positions `(full, abbr)` one probe yields. -/
def stepOf (probe : Nat → Py (List Nat × List Nat)) (m : Nat) (st : Idx) : Py (Option Idx) := do
  let (F, A) ← probe m
  let full := meet st.1 F
  let abbr := meet st.2 A
  if full.isEmpty ∧ abbr.isEmpty then return none
  return some (some full, some abbr)

/-- The loop when every probe succeeds, `P m` being probe `m`'s positions. -/
def pureLoop (P : Nat → List Nat × List Nat) : List Nat → Idx → Option Idx
  | [], st => some st
  | m :: ms, st =>
    let full := meet st.1 (P m).1
    let abbr := meet st.2 (P m).2
    if full.isEmpty ∧ abbr.isEmpty then none else pureLoop P ms (some full, some abbr)

theorem loop_ok (probe : Nat → Py (List Nat × List Nat)) (P : Nat → List Nat × List Nat) :
    ∀ (ms : List Nat) (st : Idx), (∀ m ∈ ms, probe m = .ok (P m)) →
      loopIdx (stepOf probe) ms st = .ok (pureLoop P ms st)
  | [], st, _ => rfl
  | m :: ms, st, h => by
    have hm := h m (by simp)
    by_cases hb : (meet st.1 (P m).1).isEmpty = true ∧ (meet st.2 (P m).2).isEmpty = true
    · simp [loopIdx, stepOf, hm, bind, Except.bind, pureLoop, hb, pure, Except.pure]
    · simp only [loopIdx, stepOf, hm, bind, Except.bind, pureLoop, hb, ↓reduceIte, pure, Except.pure]
      exact loop_ok probe P ms _ (fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem loop_err (probe : Nat → Py (List Nat × List Nat)) (P : Nat → List Nat × List Nat) (e : PyExc) :
    ∀ (ms₁ : List Nat) (m0 : Nat) (ms₂ : List Nat) (st : Idx), (∀ m ∈ ms₁, probe m = .ok (P m)) →
      probe m0 = .error e →
      loopIdx (stepOf probe) (ms₁ ++ m0 :: ms₂) st =
        match pureLoop P ms₁ st with
        | none => .ok none
        | some _ => .error e
  | [], m0, ms₂, st, _, he => by simp [loopIdx, stepOf, he, bind, Except.bind, pureLoop]
  | m :: ms, m0, ms₂, st, h, he => by
    have hm := h m (by simp)
    by_cases hb : (meet st.1 (P m).1).isEmpty = true ∧ (meet st.2 (P m).2).isEmpty = true
    · simp [loopIdx, stepOf, hm, bind, Except.bind, pureLoop, hb, pure, Except.pure]
    · simp only [List.cons_append, loopIdx, stepOf, hm, bind, Except.bind, pureLoop, hb, ↓reduceIte, pure,
        Except.pure]
      exact loop_err probe P e ms m0 ms₂ _ (fun x hx => h x (List.mem_cons_of_mem _ hx)) he

/-- The positions common to every probe of `ms`, as `meet` accumulates them. -/
def inters (sel : List Nat × List Nat → List Nat) (P : Nat → List Nat × List Nat) (ms : List Nat)
    (acc : Option (List Nat)) : Option (List Nat) :=
  ms.foldl (fun a m => some (meet a (sel (P m)))) acc

theorem mem_inters (sel : List Nat × List Nat → List Nat) (P : Nat → List Nat × List Nat) (i : Nat) :
    ∀ (ms : List Nat) (xs : List Nat), i ∈ (inters sel P ms (some xs)).getD [] ↔ i ∈ xs ∧ ∀ m ∈ ms, i ∈ sel (P m)
  | [], xs => by simp [inters]
  | m :: ms, xs => by
    have := mem_inters sel P i ms (inter xs (sel (P m)))
    simp only [inters, List.foldl_cons, meet] at this ⊢
    rw [this]; simp only [inter, List.mem_filter, decide_eq_true_eq, List.mem_cons, forall_eq_or_imp]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩

theorem inters_nil_stays (sel : List Nat × List Nat → List Nat) (P : Nat → List Nat × List Nat) :
    ∀ (ms : List Nat), inters sel P ms (some []) = some []
  | [] => rfl
  | m :: ms => by
    simp only [inters, List.foldl_cons, meet, inter, List.filter_nil] at *
    exact inters_nil_stays sel P ms

/-- After at least one probe, the loop exits early exactly when both accumulated lists end up empty. -/
theorem pureLoop_eq (P : Nat → List Nat × List Nat) :
    ∀ (ms : List Nat) (sf sa : Option (List Nat)), ms ≠ [] →
      pureLoop P ms (sf, sa) =
        if (inters Prod.fst P ms sf).getD [] = [] ∧ (inters Prod.snd P ms sa).getD [] = [] then none
        else some (inters Prod.fst P ms sf, inters Prod.snd P ms sa)
  | [], _, _, h => absurd rfl h
  | m :: ms, sf, sa, _ => by
    simp only [pureLoop]
    by_cases hb : (meet sf (P m).1).isEmpty = true ∧ (meet sa (P m).2).isEmpty = true
    · rw [if_pos hb]
      have h1 : meet sf (P m).1 = [] := List.isEmpty_iff.mp hb.1
      have h2 : meet sa (P m).2 = [] := List.isEmpty_iff.mp hb.2
      have e1 : inters Prod.fst P (m :: ms) sf = some [] := by
        simp only [inters, List.foldl_cons, h1]; exact inters_nil_stays _ P ms
      have e2 : inters Prod.snd P (m :: ms) sa = some [] := by
        simp only [inters, List.foldl_cons, h2]; exact inters_nil_stays _ P ms
      rw [e1, e2]; simp
    · rw [if_neg hb]
      cases ms with
      | nil =>
        simp only [pureLoop, inters, List.foldl_cons, List.foldl_nil, Option.getD_some]
        simp only [List.isEmpty_iff] at hb
        simp [hb]
      | cons m' ms' =>
        rw [pureLoop_eq P (m' :: ms') _ _ (by simp)]
        rfl

/-- Probe `m` of `__find_month_format`, _strptime.py:274-282: the lowered `strftime` of
1999-m-17 22:44:55, then the positions of `f_month[m]` and of `a_month[m]` in it. -/
def monthProbe (env : Env) (fMonth aMonth : List S) (directive : S) (m : Nat) : Py (List Nat × List Nat) := do
  let dt ← lower (← env.strftime directive (monthTT m))
  let f ← getIdx fMonth m
  let F ← findallPy dt f
  let a ← getIdx aMonth m
  let A ← findallPy dt a
  return (F, A)

/-- Probe `wd` of `__find_weekday_format`, _strptime.py:302-310: the abbreviated positions are
the full ones when the two names are equal. -/
def weekdayProbe (env : Env) (fWeekday aWeekday : List S) (directive : S) (wd : Nat) :
    Py (List Nat × List Nat) := do
  let dt ← lower (← env.strftime directive (weekdayTT wd))
  let f ← getIdx fWeekday wd
  let F ← findallPy dt f
  let a ← getIdx aWeekday wd
  let A ← if f ≠ a then findallPy dt a else pure F
  return (F, A)

theorem monthStep_eq (env : Env) (f a : List S) (d : S) (m : Nat) (st : Idx) :
    monthStep env f a d m st = stepOf (monthProbe env f a d) m st := by
  unfold monthStep stepOf monthProbe
  cases env.strftime d (monthTT m) <;> simp only [bind, Except.bind]
  rename_i x
  cases lower x <;> simp only
  cases getIdx f m <;> simp only
  rename_i fm
  cases findallPy _ fm <;> simp only
  cases getIdx a m <;> simp only
  rename_i am
  cases findallPy _ am <;> simp [pure, Except.pure]

theorem weekdayStep_eq (env : Env) (f a : List S) (d : S) (wd : Nat) (st : Idx) :
    weekdayStep env f a d wd st = stepOf (weekdayProbe env f a d) wd st := by
  unfold weekdayStep stepOf weekdayProbe
  cases env.strftime d (weekdayTT wd) <;> simp only [bind, Except.bind]
  rename_i x
  cases lower x <;> simp only
  cases getIdx f wd <;> simp only
  rename_i fw
  cases findallPy _ fw <;> simp only
  cases getIdx a wd <;> simp only
  rename_i aw
  by_cases hne : fw ≠ aw
  · rw [if_pos hne, if_pos hne]
    cases findallPy _ aw <;> simp [pure, Except.pure]
  · have heq : fw = aw := Decidable.not_not.mp hne
    subst heq
    simp [pure, Except.pure]

theorem ite1_congr {α : Type} {p p' : Prop} [Decidable p] [Decidable p'] (hp : p ↔ p') (x y : α) :
    (if p then x else y) = (if p' then x else y) := by
  by_cases h : p
  · rw [if_pos h, if_pos (hp.mp h)]
  · rw [if_neg h, if_neg (fun h' => h (hp.mpr h'))]

theorem ite2_congr {α : Type} {p p' q q' : Prop} [Decidable p] [Decidable p'] [Decidable q] [Decidable q']
    (hp : p ↔ p') (hq : q ↔ q') (x y z : α) :
    (if p then x else if q then y else z) = (if p' then x else if q' then y else z) := by
  rw [ite1_congr hp, ite1_congr hq]

theorem mem_range'_iff (a b m : Nat) : m ∈ List.range' a b ↔ a ≤ m ∧ m < a + b := by
  rw [List.mem_range']; constructor
  · rintro ⟨i, h1, rfl⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨m - a, by omega, by omega⟩

theorem memI (sel : List Nat × List Nat → List Nat) (P : Nat → List Nat × List Nat) (ms : List Nat) (x : Nat)
    (hms : ms ≠ []) : x ∈ (inters sel P ms none).getD [] ↔ ∀ m ∈ ms, x ∈ sel (P m) := by
  cases ms with
  | nil => exact absurd rfl hms
  | cons m ms =>
    have := mem_inters sel P x ms (sel (P m))
    have hm0 : meet none (sel (P m)) = sel (P m) := rfl
    simp only [inters] at this
    simp only [inters, List.foldl_cons, hm0]
    rw [this]; simp

theorem exI (sel : List Nat × List Nat → List Nat) (P : Nat → List Nat × List Nat) (ms : List Nat)
    (hms : ms ≠ []) : (inters sel P ms none).getD [] ≠ [] ↔ ∃ i, ∀ m ∈ ms, i ∈ sel (P m) := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ h
    exact ⟨x, (memI sel P ms x hms).mp hx⟩
  · rintro ⟨x, hx⟩ h
    have := (memI sel P ms x hms).mpr hx
    rw [h] at this; simp at this

/-- The method body over the loop. -/
def runFind (probe : Nat → Py (List Nat × List Nat)) (ms : List Nat) (fl al : List S) (fd ad : S) :
    Py (Option (List S × S)) := do
  match ← loopIdx (stepOf probe) ms (none, none) with
  | none => return none
  | some (full, abbr) =>
    if !(full.getD []).isEmpty then return some (fl, fd)
    if !(abbr.getD []).isEmpty then return some (al, ad)
    return none

theorem bounded_iff (P : Nat → List Nat × List Nat) (sel : List Nat × List Nat → List Nat) (lo k : Nat) :
    (∃ i, ∀ m, lo ≤ m → m < lo + k → i ∈ sel (P m)) ↔ ∃ i, ∀ m ∈ List.range' lo k, i ∈ sel (P m) := by
  constructor
  · rintro ⟨i, hi⟩; exact ⟨i, fun m hm => by rw [mem_range'_iff] at hm; exact hi m hm.1 hm.2⟩
  · rintro ⟨i, hi⟩; exact ⟨i, fun m h1 h2 => hi m (by rw [mem_range'_iff]; omega)⟩

open Classical in
theorem find_ok (probe : Nat → Py (List Nat × List Nat)) (lo n : Nat) (fl al : List S) (fd ad : S)
    (P : Nat → List Nat × List Nat) (hP : ∀ m, lo ≤ m → m < lo + (n + 1) → probe m = .ok (P m)) :
    runFind probe (List.range' lo (n + 1)) fl al fd ad =
      .ok (if ∃ i, ∀ m, lo ≤ m → m < lo + (n + 1) → i ∈ (P m).1 then some (fl, fd)
         else if ∃ i, ∀ m, lo ≤ m → m < lo + (n + 1) → i ∈ (P m).2 then some (al, ad) else none) := by
  have hok := loop_ok probe P (List.range' lo (n + 1)) (none, none)
    (fun m hm => by rw [mem_range'_iff] at hm; exact hP m hm.1 hm.2)
  have hne : List.range' lo (n + 1) ≠ [] := by simp [List.range']
  simp only [runFind, hok, bind, Except.bind]
  rw [pureLoop_eq P _ _ _ hne]
  have ef := exI Prod.fst P _ hne
  have ea := exI Prod.snd P _ hne
  have cf := bounded_iff P Prod.fst lo (n + 1)
  have ca := bounded_iff P Prod.snd lo (n + 1)
  by_cases h1 : ∃ i, ∀ m, lo ≤ m → m < lo + (n + 1) → i ∈ (P m).1
  · have := ef.mpr (cf.mp h1)
    simp [h1, this, pure, Except.pure]
  · have hf : (inters Prod.fst P (List.range' lo (n + 1)) none).getD [] = [] := by
      by_cases hc : (inters Prod.fst P (List.range' lo (n + 1)) none).getD [] = []
      · exact hc
      · exact absurd (cf.mpr (ef.mp hc)) h1
    by_cases h2 : ∃ i, ∀ m, lo ≤ m → m < lo + (n + 1) → i ∈ (P m).2
    · have := ea.mpr (ca.mp h2)
      simp [h1, h2, hf, this, pure, Except.pure]
    · have ha : (inters Prod.snd P (List.range' lo (n + 1)) none).getD [] = [] := by
        by_cases hc : (inters Prod.snd P (List.range' lo (n + 1)) none).getD [] = []
        · exact hc
        · exact absurd (ca.mpr (ea.mp hc)) h2
      simp [h1, h2, hf, ha, pure, Except.pure]

open Classical in
theorem find_err (probe : Nat → Py (List Nat × List Nat)) (lo n : Nat) (fl al : List S) (fd ad : S)
    (m0 : Nat) (e : PyExc) (P : Nat → List Nat × List Nat) (hlo : lo ≤ m0) (hhi : m0 < lo + (n + 1))
    (hP : ∀ m, lo ≤ m → m < m0 → probe m = .ok (P m)) (he : probe m0 = .error e) :
    runFind probe (List.range' lo (n + 1)) fl al fd ad =
      if lo < m0 ∧ (¬ ∃ i, ∀ m, lo ≤ m → m < m0 → i ∈ (P m).1) ∧ (¬ ∃ i, ∀ m, lo ≤ m → m < m0 → i ∈ (P m).2)
      then .ok none else .error e := by
  have hsplit : List.range' lo (n + 1) =
      List.range' lo (m0 - lo) ++ m0 :: List.range' (m0 + 1) (lo + n - m0) := by
    rw [show n + 1 = (m0 - lo) + ((lo + n - m0) + 1) by omega, ← List.range'_append_1,
      show lo + (m0 - lo) = m0 by omega, List.range'_succ]
  have herr := loop_err probe P e (List.range' lo (m0 - lo)) m0 (List.range' (m0 + 1) (lo + n - m0)) (none, none)
    (fun m hm => by rw [mem_range'_iff] at hm; exact hP m hm.1 (by omega)) he
  simp only [runFind, hsplit, herr]
  have cf := bounded_iff P Prod.fst lo (m0 - lo)
  have ca := bounded_iff P Prod.snd lo (m0 - lo)
  rw [show lo + (m0 - lo) = m0 by omega] at cf ca
  by_cases hlt : lo < m0
  · have hne : List.range' lo (m0 - lo) ≠ [] := by
      cases h : m0 - lo with
      | zero => omega
      | succ k => simp [List.range']
    rw [pureLoop_eq P _ _ _ hne]
    have ef := exI Prod.fst P _ hne
    have ea := exI Prod.snd P _ hne
    by_cases hb : (inters Prod.fst P (List.range' lo (m0 - lo)) none).getD [] = [] ∧
        (inters Prod.snd P (List.range' lo (m0 - lo)) none).getD [] = []
    · have n1 : ¬ ∃ i, ∀ m, lo ≤ m → m < m0 → i ∈ (P m).1 := fun h => ef.mpr (cf.mp h) hb.1
      have n2 : ¬ ∃ i, ∀ m, lo ≤ m → m < m0 → i ∈ (P m).2 := fun h => ea.mpr (ca.mp h) hb.2
      rw [if_pos hb, if_pos ⟨hlt, n1, n2⟩]
      simp [bind, Except.bind, pure, Except.pure]
    · rw [if_neg hb]
      have : ¬ (lo < m0 ∧ (¬ ∃ i, ∀ m, lo ≤ m → m < m0 → i ∈ (P m).1) ∧
          (¬ ∃ i, ∀ m, lo ≤ m → m < m0 → i ∈ (P m).2)) := by
        rintro ⟨_, n1, n2⟩
        apply hb
        constructor
        · by_cases hc : (inters Prod.fst P (List.range' lo (m0 - lo)) none).getD [] = []
          · exact hc
          · exact absurd (cf.mpr (ef.mp hc)) n1
        · by_cases hc : (inters Prod.snd P (List.range' lo (m0 - lo)) none).getD [] = []
          · exact hc
          · exact absurd (ca.mpr (ea.mp hc)) n2
      rw [if_neg this]; rfl
  · have h0 : m0 - lo = 0 := by omega
    simp only [h0, List.range'_zero, pureLoop]
    rw [if_neg (by omega)]; rfl

open Classical in
/-- `LocaleTime.__find_month_format(directive)` for every environment and every `f_month`,
`a_month`. When probe `m` (the lowered `strftime(directive)` of 1999-m-17 22:44:55, then the
positions of `f_month[m]` and `a_month[m]` in it, by `_findall`) succeeds for every month
1..12: `(f_month, '%B')` if some position holds the full name in all twelve, else
`(a_month, '%b')` if some position holds the abbreviation in all twelve, else `(None,
None)`. When probe `m0` is the first to raise: `(None, None)` if before it the common full
and the common abbreviated positions both ran out, else its exception. -/
def FindMonthExact : Prop :=
  ∀ (env : Env) (f a : List S) (d : S),
    (∀ P : Nat → List Nat × List Nat, (∀ m, 1 ≤ m → m ≤ 12 → monthProbe env f a d m = .ok (P m)) →
      findMonthFormat env f a d = .ok
        (if ∃ i, ∀ m, 1 ≤ m → m ≤ 12 → i ∈ (P m).1 then some (f, [37, 66])
         else if ∃ i, ∀ m, 1 ≤ m → m ≤ 12 → i ∈ (P m).2 then some (a, [37, 98]) else none)) ∧
    (∀ (m0 : Nat) (e : PyExc) (P : Nat → List Nat × List Nat), 1 ≤ m0 → m0 ≤ 12 →
      (∀ m, 1 ≤ m → m < m0 → monthProbe env f a d m = .ok (P m)) → monthProbe env f a d m0 = .error e →
      findMonthFormat env f a d =
        if 1 < m0 ∧ (¬ ∃ i, ∀ m, 1 ≤ m → m < m0 → i ∈ (P m).1) ∧ (¬ ∃ i, ∀ m, 1 ≤ m → m < m0 → i ∈ (P m).2)
        then .ok none else .error e)

open Classical in
/-- `LocaleTime.__find_weekday_format(directive)`, the same over the weekdays `wd` in 0..6
(the strftime of 1999-03-17 22:44:55 with weekday field `wd`), where an abbreviation equal to
the full name reuses the full name's positions. -/
def FindWeekdayExact : Prop :=
  ∀ (env : Env) (f a : List S) (d : S),
    (∀ P : Nat → List Nat × List Nat, (∀ wd, wd < 7 → weekdayProbe env f a d wd = .ok (P wd)) →
      findWeekdayFormat env f a d = .ok
        (if ∃ i, ∀ wd, wd < 7 → i ∈ (P wd).1 then some (f, [37, 65])
         else if ∃ i, ∀ wd, wd < 7 → i ∈ (P wd).2 then some (a, [37, 97]) else none)) ∧
    (∀ (w0 : Nat) (e : PyExc) (P : Nat → List Nat × List Nat), w0 < 7 →
      (∀ wd, wd < w0 → weekdayProbe env f a d wd = .ok (P wd)) → weekdayProbe env f a d w0 = .error e →
      findWeekdayFormat env f a d =
        if 0 < w0 ∧ (¬ ∃ i, ∀ wd, wd < w0 → i ∈ (P wd).1) ∧ (¬ ∃ i, ∀ wd, wd < w0 → i ∈ (P wd).2)
        then .ok none else .error e)

theorem findMonth_run (env : Env) (f a : List S) (d : S) :
    findMonthFormat env f a d = runFind (monthProbe env f a d) (List.range' 1 (11 + 1)) f a [37, 66] [37, 98] := by
  have hfun : monthStep env f a d = stepOf (monthProbe env f a d) := by
    funext m st; exact monthStep_eq env f a d m st
  unfold findMonthFormat runFind; rw [hfun]; rfl

theorem findWeekday_run (env : Env) (f a : List S) (d : S) :
    findWeekdayFormat env f a d = runFind (weekdayProbe env f a d) (List.range' 0 (6 + 1)) f a [37, 65] [37, 97] := by
  have hfun : weekdayStep env f a d = stepOf (weekdayProbe env f a d) := by
    funext wd st; exact weekdayStep_eq env f a d wd st
  unfold findWeekdayFormat runFind; rw [hfun]; rfl

open Classical in
theorem findMonthExact_proven : FindMonthExact := by
  intro env f a d
  rw [findMonth_run]
  refine ⟨fun P hP => ?_, fun m0 e P h1 h2 hP he => ?_⟩
  · rw [find_ok _ 1 11 f a _ _ P (fun m h1 h2 => hP m h1 (by omega))]
    have e1 : (∃ i, ∀ m, 1 ≤ m → m < 1 + (11 + 1) → i ∈ (P m).1) ↔ (∃ i, ∀ m, 1 ≤ m → m ≤ 12 → i ∈ (P m).1) :=
      ⟨fun ⟨i, h⟩ => ⟨i, fun m a b => h m a (by omega)⟩, fun ⟨i, h⟩ => ⟨i, fun m a b => h m a (by omega)⟩⟩
    have e2 : (∃ i, ∀ m, 1 ≤ m → m < 1 + (11 + 1) → i ∈ (P m).2) ↔ (∃ i, ∀ m, 1 ≤ m → m ≤ 12 → i ∈ (P m).2) :=
      ⟨fun ⟨i, h⟩ => ⟨i, fun m a b => h m a (by omega)⟩, fun ⟨i, h⟩ => ⟨i, fun m a b => h m a (by omega)⟩⟩
    exact congrArg Except.ok (ite2_congr e1 e2 _ _ _)
  · exact find_err _ 1 11 f a _ _ m0 e P h1 (by omega) hP he

open Classical in
theorem findWeekdayExact_proven : FindWeekdayExact := by
  intro env f a d
  rw [findWeekday_run]
  refine ⟨fun P hP => ?_, fun w0 e P h1 hP he => ?_⟩
  · rw [find_ok _ 0 6 f a _ _ P (fun m _ h2 => hP m (by omega))]
    have e1 : (∃ i, ∀ m, 0 ≤ m → m < 0 + (6 + 1) → i ∈ (P m).1) ↔ (∃ i, ∀ wd, wd < 7 → i ∈ (P wd).1) :=
      ⟨fun ⟨i, h⟩ => ⟨i, fun m b => h m (by omega) (by omega)⟩, fun ⟨i, h⟩ => ⟨i, fun m a b => h m (by omega)⟩⟩
    have e2 : (∃ i, ∀ m, 0 ≤ m → m < 0 + (6 + 1) → i ∈ (P m).2) ↔ (∃ i, ∀ wd, wd < 7 → i ∈ (P wd).2) :=
      ⟨fun ⟨i, h⟩ => ⟨i, fun m b => h m (by omega) (by omega)⟩, fun ⟨i, h⟩ => ⟨i, fun m a b => h m (by omega)⟩⟩
    exact congrArg Except.ok (ite2_congr e1 e2 _ _ _)
  · rw [find_err _ 0 6 f a _ _ w0 e P (Nat.zero_le _) (by omega) (fun m _ h2 => hP m h2) he]
    have e1 : (∃ i, ∀ m, 0 ≤ m → m < w0 → i ∈ (P m).1) ↔ (∃ i, ∀ wd, wd < w0 → i ∈ (P wd).1) :=
      ⟨fun ⟨i, h⟩ => ⟨i, fun m b => h m (by omega) b⟩, fun ⟨i, h⟩ => ⟨i, fun m _ b => h m b⟩⟩
    have e2 : (∃ i, ∀ m, 0 ≤ m → m < w0 → i ∈ (P m).2) ↔ (∃ i, ∀ wd, wd < w0 → i ∈ (P wd).2) :=
      ⟨fun ⟨i, h⟩ => ⟨i, fun m b => h m (by omega) b⟩, fun ⟨i, h⟩ => ⟨i, fun m _ b => h m b⟩⟩
    exact ite1_congr (and_congr Iff.rfl (and_congr (not_congr e1) (not_congr e2))) _ _

end PyLean.Datetime.StrpLoc
