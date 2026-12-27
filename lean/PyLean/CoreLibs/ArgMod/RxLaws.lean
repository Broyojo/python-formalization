import PyLean.CoreLibs.ArgMod.Rx

/-! What a match of the patterns of `nargs` is, said without a search: the counts are possible, and no other possible counts are before them in the order of `re`. -/

namespace PyLean.CoreLibs.ArgMod

open PyLean PyLean.CoreLibs.Cli

/-- The item can take the first `n` letters. -/
def Fits (it : Item) (l : List L) (n : Nat) : Prop := it.lo ≤ n ∧ (∀ h ∈ it.hi, n ≤ h) ∧ n ≤ l.length ∧ ∀ c ∈ l.take n, c ∈ it.cls
/-- The items can take these counts, one after the other. -/
def Matches : List Item → List L → List Nat → Prop
  | [], _, ns => ns = []
  | it :: is, l, ns => ∃ n r, ns = n :: r ∧ Fits it l n ∧ Matches is (l.drop n) r
/-- `a` is `b`, or has the greater count at the first place where they differ. -/
def Before : List Nat → List Nat → Prop
  | [], [] => True
  | a :: l, b :: m => b < a ∨ a = b ∧ Before l m
  | _, _ => False
/-- `re.match`: possible counts with no other possible ones before them; none if there are no possible counts. -/
def Best (is : List Item) (l : List L) (r : Option (List Nat)) : Prop :=
  match r with
  | none => ∀ ns, ¬ Matches is l ns
  | some ns => Matches is l ns ∧ ∀ ms, Matches is l ms → Before ns ms

theorem down_some {α : Type} (f : Nat → Option α) (lo : Nat) (a : α) : ∀ m, down f lo m = some a → ∃ n, lo ≤ n ∧ n ≤ m ∧ f n = some a ∧ ∀ k, n < k → k ≤ m → f k = none
  | 0, h => by
    unfold down at h
    split at h
    · next e => exact ⟨0, by omega, Nat.le_refl _, h, fun k h1 h2 => by omega⟩
    · cases h
  | m + 1, h => by
    unfold down at h
    split at h
    · next e =>
      cases g : f (m + 1) with
      | some b => rw [g] at h; cases h; exact ⟨m + 1, e, Nat.le_refl _, g, fun k h1 h2 => by omega⟩
      | none =>
        rw [g] at h
        obtain ⟨n, h1, h2, h3, h4⟩ := down_some f lo a m h
        refine ⟨n, h1, by omega, h3, fun k hk hm => ?_⟩
        by_cases e : k = m + 1
        · subst e; exact g
        · exact h4 k hk (by omega)
    · cases h
theorem down_none {α : Type} (f : Nat → Option α) (lo : Nat) : ∀ m, down f lo m = none → ∀ k, lo ≤ k → k ≤ m → f k = none
  | 0, h, k, h1, h2 => by
    have : k = 0 := by omega
    subst this
    unfold down at h; rwa [if_pos (by omega)] at h
  | m + 1, h, k, h1, h2 => by
    unfold down at h
    rw [if_pos (by omega)] at h
    cases g : f (m + 1) with
    | some b => rw [g] at h; cases h
    | none =>
      rw [g] at h
      by_cases e : k = m + 1
      · subst e; exact g
      · exact down_none f lo m h k h1 (by omega)
/-- How many letters at the front are of the class. -/
def lead (cls : List L) (l : List L) : Nat := (l.takeWhile fun c => decide (c ∈ cls)).length
theorem le_lead (cls : List L) : ∀ (l : List L) (n : Nat), n ≤ lead cls l ↔ n ≤ l.length ∧ ∀ c ∈ l.take n, c ∈ cls
  | [], n => by simp [lead]
  | x :: l, 0 => by simp
  | x :: l, n + 1 => by
    have ih := le_lead cls l n
    unfold lead at ih ⊢
    by_cases h : x ∈ cls
    · simp only [List.takeWhile_cons, h, decide_true, ite_true, List.length_cons, Nat.add_le_add_iff_right, ih, List.take_succ_cons, List.mem_cons, forall_eq_or_imp, true_and]
    · simp [h]
theorem le_most (it : Item) (l : List L) (n : Nat) : n ≤ most it l ↔ (∀ h ∈ it.hi, n ≤ h) ∧ n ≤ l.length ∧ ∀ c ∈ l.take n, c ∈ it.cls := by
  have := le_lead it.cls l n
  unfold lead at this
  unfold most
  cases it.hi with
  | none => simp only [Option.mem_def, reduceCtorEq, false_implies, implies_true, true_and]; exact this
  | some h => simp only [Option.mem_def, Option.some.injEq, forall_eq', Nat.le_min]; rw [this]; exact And.comm
theorem fits_iff (it : Item) (l : List L) (n : Nat) : Fits it l n ↔ it.lo ≤ n ∧ n ≤ most it l := by unfold Fits; rw [le_most]
theorem runs_best : ∀ (is : List Item) (l : List L), Best is l (runs is l)
  | [], l => by
    unfold runs Best
    refine ⟨rfl, fun ms h => ?_⟩
    unfold Matches at h; subst h; exact trivial
  | it :: is, l => by
    unfold runs
    cases h : down (fun n => (runs is (l.drop n)).map (n :: ·)) it.lo (most it l) with
    | none =>
      intro ns hm
      obtain ⟨n, r, rfl, hf, hr⟩ := hm
      rw [fits_iff] at hf
      have := down_none _ _ _ h n hf.1 hf.2
      have hb := runs_best is (l.drop n)
      cases g : runs is (l.drop n) with
      | none => rw [g] at hb; exact hb r hr
      | some x => rw [g] at this; cases this
    | some ns =>
      obtain ⟨n, h1, h2, h3, h4⟩ := down_some _ _ _ _ h
      have hb := runs_best is (l.drop n)
      cases g : runs is (l.drop n) with
      | none => rw [g] at h3; cases h3
      | some x =>
        rw [g] at h3 hb; cases h3
        refine ⟨⟨n, x, rfl, (fits_iff ..).2 ⟨h1, h2⟩, hb.1⟩, fun ms hm => ?_⟩
        obtain ⟨k, r, rfl, hf, hr⟩ := hm
        rw [fits_iff] at hf
        by_cases e : k = n
        · subst e; exact .inr ⟨rfl, hb.2 r hr⟩
        · by_cases e : n < k
          · have := h4 k e hf.2
            have hb := runs_best is (l.drop k)
            cases g : runs is (l.drop k) with
            | none => rw [g] at hb; exact absurd hr (hb r)
            | some y => rw [g] at this; cases this
          · exact .inl (by omega)
theorem before_antisymm : ∀ a b, Before a b → Before b a → a = b
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => h.elim
  | _ :: _, [], h, _ => h.elim
  | a :: l, b :: m, h, g => by
    rcases h with h | ⟨rfl, h⟩
    · rcases g with g | ⟨rfl, _⟩ <;> omega
    · rcases g with g | ⟨_, g⟩
      · omega
      · rw [before_antisymm l m h g]
/-- There is one best match, so that `Best` says which it is. -/
theorem best_iff (is : List Item) (l : List L) (r : Option (List Nat)) : Best is l r ↔ r = runs is l := by
  constructor
  · intro h
    have g := runs_best is l
    cases r with
    | none => cases e : runs is l with
      | none => rfl
      | some y => rw [e] at g; exact absurd g.1 (h y)
    | some x => cases e : runs is l with
      | none => rw [e] at g; exact absurd h.1 (g x)
      | some y => rw [e] at g; rw [before_antisymm x y (h.2 y g.1) (g.2 x h.1)]
  · rintro rfl; exact runs_best is l
theorem matches_length : ∀ (is : List Item) (l : List L) (ns : List Nat), Matches is l ns → ns.length = is.length ∧ ns.sum ≤ l.length
  | [], l, ns, h => by unfold Matches at h; subst h; simp
  | it :: is, l, ns, h => by
    obtain ⟨n, r, rfl, hf, hr⟩ := h
    have := matches_length is _ r hr
    have h3 := hf.2.2.1
    simp only [List.length_drop] at this
    simp only [List.length_cons, List.sum_cons]; omega

/-! ### `_match_argument` for an option -/

theorem down_total {α : Type} (g : Nat → α) (lo m : Nat) : down (fun n => some (g n)) lo m = if lo ≤ m then some (g m) else none := by
  cases m with
  | zero => unfold down; by_cases h : lo = 0 <;> simp [h]
  | succ m => unfold down; rfl
theorem runs_one (it : Item) (l : List L) : runs [it] l = if it.lo ≤ most it l then some [most it l] else none := by
  unfold runs; simp only [runs, Option.map_some]; exact down_total (fun n => [n]) _ _
/-- How many arguments an option takes: `A` counts the plain arguments right after it. None: 1; `'?'`: 1 or 0; `'*'`: all; `'+'`: all, at least 1; `'...'`: everything that is left, options
and `--` too; `'A...'`: one plain argument and then all up to a `--`, options too; an int: that many, options too, but no `--`; SUPPRESS: 0. Else it is an error. -/
def OptionCount : Prop := ∀ (U : Type) (a : Act U) (l : List L), a.opts ≠ [] →
  let n := lead [.A] l
  let m := lead [.A, .O] l
  matchArgument a l = match a.nargs with
    | .one => if 1 ≤ n then some 1 else none
    | .opt => some (min n 1)
    | .star => some n
    | .plus => if 1 ≤ n then some n else none
    | .rem => some l.length
    | .parser => if 1 ≤ n then some m else none
    | .sup => some 0
    | .num k => if 0 ≤ k ∧ k ≤ m then some k.toNat else none
    | .bad => none
theorem optionCount : OptionCount := by
  intro U a l h
  dsimp only
  unfold matchArgument
  have hd : decide (a.opts ≠ []) = true := by simpa using h
  rw [hd]
  cases a.nargs with
  | one =>
    simp only [items, ite_true, Option.bind_some, runs_one, most]
    change Option.map List.sum (if 1 ≤ min (lead [.A] l) 1 then some [min (lead [.A] l) 1] else none) = _
    by_cases g : 1 ≤ lead [.A] l
    · rw [if_pos (by omega), if_pos g]; simp; omega
    · rw [if_neg (by omega), if_neg g]; rfl
  | opt =>
    simp only [items, ite_true, Option.bind_some, runs_one, most]
    simp [lead]
  | star =>
    simp only [items, ite_true, Option.bind_some, runs_one, most]
    simp [lead]
  | plus =>
    simp only [items, ite_true, Option.bind_some, runs_one, most]
    change Option.map List.sum (if 1 ≤ lead [.A] l then some [lead [.A] l] else none) = _
    split <;> simp
  | rem =>
    have e : most ⟨[.A, .O, .D], 0, none⟩ l = l.length := Nat.le_antisymm ((le_most ..).1 (Nat.le_refl _)).2.1 ((le_most ..).2 ⟨by simp, Nat.le_refl _, fun c _ => by cases c <;> decide⟩)
    simp only [items, Option.bind_some, runs_one, e]; simp
  | parser =>
    simp only [items, ite_true, Option.bind_some]
    cases l with
    | nil => rfl
    | cons c l =>
      cases c with
      | A =>
        have e1 : most ⟨[.A], 1, some 1⟩ (L.A :: l) = 1 := by simp [most]
        unfold runs; rw [e1]
        simp only [runs_one, Nat.zero_le, ite_true, List.drop_succ_cons, List.drop_zero, down, Nat.le_refl]
        simp [lead, most]; omega
      | O => simp [runs, most, down, lead]
      | D => simp [runs, most, down, lead]
  | sup => simp [items, runs]
  | num k =>
    simp only [items]
    by_cases g : k < 0
    · rw [if_pos g, if_neg (by omega)]; rfl
    · rw [if_neg g]
      simp only [ite_true, Option.bind_some, runs_one, most]
      change Option.map List.sum (if k.toNat ≤ min (lead [.A, .O] l) k.toNat then some [min (lead [.A, .O] l) k.toNat] else none) = _
      by_cases e : k ≤ lead [.A, .O] l
      · rw [if_pos (by omega), if_pos ⟨by omega, e⟩]; simp; omega
      · rw [if_neg (by omega), if_neg (fun x => e x.2)]; rfl
  | bad => rfl

/-! ### `_match_arguments_partial` -/

/-- Zeros at the end are gone, and nothing else. -/
theorem trim_spec (l : List Nat) : ∃ k, l = trim l ++ List.replicate k 0 ∧ (trim l).getLast? ≠ some 0 := by
  have key : ∀ l : List Nat, ∃ k, l = List.replicate k 0 ++ l.dropWhile (· = 0) ∧ (l.dropWhile (· = 0)).head? ≠ some 0 := by
    intro l
    induction l with
    | nil => exact ⟨0, rfl, by simp⟩
    | cons x l ih =>
      by_cases h : x = 0
      · obtain ⟨k, h1, h2⟩ := ih
        subst h
        refine ⟨k + 1, ?_, by simpa using h2⟩
        simp only [decide_true, List.dropWhile_cons_of_pos, List.replicate_succ, List.cons_append]
        exact congrArg _ h1
      · refine ⟨0, by simp [h], by simp [h]⟩
  obtain ⟨k, h1, h2⟩ := key l.reverse
  refine ⟨k, ?_, ?_⟩
  · have := congrArg List.reverse h1
    simpa [trim] using this
  · unfold trim; rw [List.getLast?_reverse]; exact h2
/-- All patterns of `acts`, in a row. -/
def patterns {U : Type} (acts : List (Act U)) : Option (List (List Item)) := acts.mapM fun a => items a.nargs (decide (a.opts ≠ []))
/-- The counts of `_match_arguments_partial`: as many of the actions from the front as there is a match for at all, with the best match for these. If the letter after it is an `O`, the
actions at the end that get nothing are left for later. -/
def PartialIs {U : Type} (acts : List (Act U)) (l : List L) (r : List Nat) : Prop :=
  let No (n : Nat) := ∀ gs, patterns (acts.take n) = some gs → ∀ ns, ¬ Matches gs.flatten l ns
  (r = [] ∧ ∀ n, 1 ≤ n → n ≤ acts.length → No n) ∨
  ∃ n gs ns, 1 ≤ n ∧ n ≤ acts.length ∧ (∀ m, n < m → m ≤ acts.length → No m) ∧ patterns (acts.take n) = some gs ∧ Best gs.flatten l (some ns) ∧
    r = if l[(groups gs ns).sum]? = some .O then trim (groups gs ns) else groups gs ns
theorem matchAll_some {U : Type} (acts : List (Act U)) (l : List L) (r : List Nat) (h : matchAll acts l = some r) :
    ∃ gs ns, patterns acts = some gs ∧ Best gs.flatten l (some ns) ∧ r = if l[(groups gs ns).sum]? = some .O then trim (groups gs ns) else groups gs ns := by
  unfold matchAll at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨gs, h1, ns, h2, h3⟩ := h
  exact ⟨gs, ns, h1, h2 ▸ runs_best _ _, by simpa using h3.symm⟩
theorem matchAll_none {U : Type} (acts : List (Act U)) (l : List L) (h : matchAll acts l = none) : ∀ gs, patterns acts = some gs → ∀ ns, ¬ Matches gs.flatten l ns := by
  intro gs hg ns
  unfold matchAll at h
  unfold patterns at hg
  simp only [hg, Option.bind_eq_bind, Option.bind_some] at h
  have hb := runs_best gs.flatten l
  cases e : runs gs.flatten l with
  | none => rw [e] at hb; exact hb ns
  | some x => rw [e] at h; simp at h
theorem partial_law {U : Type} (acts : List (Act U)) (l : List L) : PartialIs acts l (matchPartial acts l acts.length) := by
  have key : ∀ n, n ≤ acts.length → (∀ m, n < m → m ≤ acts.length → ∀ gs, patterns (acts.take m) = some gs → ∀ ns, ¬ Matches gs.flatten l ns) → PartialIs acts l (matchPartial acts l n) := by
    intro n
    induction n with
    | zero => intro _ h; exact .inl ⟨rfl, fun n h1 h2 => h n h1 h2⟩
    | succ n ih =>
      intro hn h
      unfold matchPartial
      cases e : matchAll (acts.take (n + 1)) l with
      | some r =>
        obtain ⟨gs, ns, h1, h2, h3⟩ := matchAll_some _ _ _ e
        exact .inr ⟨n + 1, gs, ns, by omega, hn, h, h1, h2, h3⟩
      | none =>
        refine ih (by omega) fun m h1 h2 => ?_
        by_cases g : m = n + 1
        · subst g; exact matchAll_none _ _ e
        · exact h m (by omega) h2
  exact key _ (Nat.le_refl _) fun m h1 h2 => by omega
theorem groups_sum : ∀ (gs : List (List Item)) (ns : List Nat), ns.length = gs.flatten.length → (groups gs ns).sum = ns.sum
  | [], ns, h => by simp at h; simp [groups, h]
  | g :: gs, ns, h => by
    simp only [List.flatten_cons, List.length_append] at h
    have := groups_sum gs (ns.drop g.length) (by rw [List.length_drop]; omega)
    unfold groups
    rw [List.sum_cons, this, ← List.sum_append, List.take_append_drop]
theorem groups_length : ∀ (gs : List (List Item)) (ns : List Nat), (groups gs ns).length = gs.length
  | [], ns => rfl
  | g :: gs, ns => by unfold groups; simp [groups_length gs]
theorem trim_sum (l : List Nat) : (trim l).sum = l.sum := by
  obtain ⟨k, h, _⟩ := trim_spec l
  have := congrArg List.sum h
  simp at this; exact this.symm
theorem trim_length (l : List Nat) : (trim l).length ≤ l.length := by
  obtain ⟨k, h, _⟩ := trim_spec l
  have := congrArg List.length h
  simp at this; omega
/-- The counts are at most as many as the actions, and no more than there are arguments. -/
theorem partial_bound {U : Type} (acts : List (Act U)) (l : List L) : (matchPartial acts l acts.length).length ≤ acts.length ∧ (matchPartial acts l acts.length).sum ≤ l.length := by
  rcases partial_law acts l with ⟨h, _⟩ | ⟨n, gs, ns, h1, h2, h3, h4, h5, h6⟩
  · rw [h]; simp
  · have hl : gs.length = (acts.take n).length := by
      have : ∀ (acts : List (Act U)) gs, patterns acts = some gs → gs.length = acts.length := by
        intro acts
        induction acts with
        | nil => intro gs h; simp [patterns] at h; subst h; rfl
        | cons a acts ih =>
          intro gs h
          simp only [patterns, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
          obtain ⟨g, _, gs', h2, h3⟩ := h
          cases h3
          simp [ih gs' h2]
      exact this _ _ h4
    have hm := matches_length _ _ _ h5.1
    have hs := groups_sum gs ns hm.1
    rw [h6]
    have hlen : (groups gs ns).length = (acts.take n).length := by rw [groups_length, hl]
    simp only [List.length_take] at hlen
    split
    · have := trim_length (groups gs ns); have := trim_sum (groups gs ns); omega
    · omega
end PyLean.CoreLibs.ArgMod
