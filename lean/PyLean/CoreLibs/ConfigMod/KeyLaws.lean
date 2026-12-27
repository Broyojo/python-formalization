import PyLean.CoreLibs.ConfigMod.LineLaws

/-! What the expressions for `%(name)s`, `${name}` and `get...` match, said without an expression. -/

namespace PyLean.CoreLibs.ConfigMod

open PyLean PyLean.CoreLibs.Cli

theorem lit_app {A : Type} (d t : PStr) (p : Nat) (c : List (String × PStr)) (k : Pos → Option A) : (lit d).m ⟨p, d ++ t, c⟩ k = k ⟨p + d.length, t, c⟩ := by
  rw [lit_m, if_pos (List.isPrefixOf_iff_prefix.2 ⟨t, rfl⟩)]; simp [adv]
theorem take_span (c : Nat) : ∀ (n t : PStr), c ∉ n → (n ++ c :: t).takeWhile (fun x => x != c) = n
  | [], t, _ => by simp
  | a :: n, t, h => by
    have : a ≠ c := fun e => h (by simp [e])
    simp [this, take_span c n t fun m => h (by simp [m])]
theorem take_free (c : Nat) (s : PStr) (i : Nat) (h : i ≤ (s.takeWhile fun x => x != c).length) : c ∉ s.take i := by
  intro m
  have p : s.take i <+: s.takeWhile fun x => x != c := by
    refine List.prefix_of_prefix_length_le (List.take_prefix _ _) (List.takeWhile_prefix _) ?_
    rw [List.length_take]; omega
  have := List.all_takeWhile (p := fun x => x != c) (l := s)
  rw [List.all_eq_true] at this
  simpa using this c (p.subset m)
theorem plus_sat (p : Nat → Bool) {A : Type} (s : Pos) (k : Pos → Option A) : (plus (.sat p)).m s k =
    if 0 < (s.rest.takeWhile p).length then downFrom (fun i => k (adv s (i + 1))) ((s.rest.takeWhile p).length - 1) else none := by
  rw [plus_m (step_sat _), runLen_sat]
  obtain ⟨pos, rest, caps⟩ := s
  cases rest with
  | nil => rfl
  | cons c t => by_cases h : p c = true <;> simp [h]
/-- `o`, a name with one character or more and none of them `c`, and `c z`. -/
theorem key_law (o z : PStr) (c : Nat) (s t : PStr) (g : List (String × PStr)) :
    (Rx.seq (lit o) (.seq (.grp "1" (plus (.sat fun x => x != c))) (lit (c :: z)))).matchEnd s = some (g, t) ↔
      ∃ name, g = [("1", name)] ∧ name ≠ [] ∧ c ∉ name ∧ s = o ++ name ++ c :: z ++ t := by
  have body : ∀ u : PStr, (Rx.seq (.grp "1" (plus (.sat fun x => x != c))) (lit (c :: z))).m ⟨o.length, u, []⟩ (fun p => some (p.caps, p.rest)) = some (g, t) ↔
      ∃ name, g = [("1", name)] ∧ name ≠ [] ∧ c ∉ name ∧ u = name ++ c :: z ++ t := by
    intro u
    rw [seq_m, grp_m, plus_sat]
    dsimp only
    constructor
    · intro e
      split at e
      · next pos =>
        obtain ⟨i, h1, h2, _⟩ := downFrom_some _ _ _ e
        have hi : i + 1 ≤ (u.takeWhile fun x => x != c).length := by omega
        have hl : i + 1 ≤ u.length := Nat.le_trans hi (List.takeWhile_prefix _).length_le
        rw [lit_m] at h2
        split at h2
        · next w =>
          obtain ⟨r, hr⟩ := List.isPrefixOf_iff_prefix.1 w
          simp only [adv, Option.some.injEq, Prod.mk.injEq, Nat.add_sub_cancel_left] at h2 hr
          obtain ⟨rfl, h3⟩ := h2
          rw [← hr] at h3
          have h3 : r = t := by simpa using h3
          subst h3
          refine ⟨u.take (i + 1), rfl, ?_, take_free c u _ hi, ?_⟩
          · intro e; have := congrArg List.length e; rw [List.length_take, List.length_nil] at this; omega
          · rw [List.append_assoc, hr, List.take_append_drop]
        · cases h2
      · cases e
    · rintro ⟨name, rfl, h1, h2, rfl⟩
      rw [List.append_assoc, List.cons_append, take_span c name _ h2]
      cases name with
      | nil => exact absurd rfl h1
      | cons a n =>
        have : (a != c) = true := by simp; intro e; exact h2 (by simp [e])
        rw [if_pos (by simp)]
        refine downFrom_top _ _ _ ?_
        have e : List.length (a :: n) - 1 + 1 = (a :: n).length := by simp
        rw [e]
        simp only [adv, Nat.add_sub_cancel_left, List.take_left, List.drop_left]
        rw [← List.cons_append, lit_app]
  unfold Rx.matchEnd
  rw [seq_m, lit_m]
  split
  · next w =>
    obtain ⟨u, rfl⟩ := List.isPrefixOf_iff_prefix.1 w
    simp only [adv, Nat.zero_add, List.drop_left]
    rw [body u]
    simp only [List.append_assoc, List.append_cancel_left_eq]
  · next w =>
    constructor
    · intro e; cases e
    · rintro ⟨name, _, _, _, rfl⟩
      exact absurd (List.isPrefixOf_iff_prefix.2 ⟨name ++ (c :: z ++ t), by simp only [List.append_assoc]⟩) w
/-- `get`, then one character or more without a newline, which are the name, then the end or a last newline. -/
theorem getter_law (s name : PStr) : getterMatch s = some name ↔ name ≠ [] ∧ 10 ∉ name ∧ (s = cs "get" ++ name ∨ s = cs "get" ++ name ++ [10]) := by
  unfold getterMatch Rx.match_ getterRx
  rw [seq_m, bol_m, if_pos rfl, seq_m, lit_m]
  split
  · next w =>
    obtain ⟨u, rfl⟩ := List.isPrefixOf_iff_prefix.1 w
    unfold dot
    simp only [adv, Nat.zero_add, List.drop_left, List.append_assoc, List.append_cancel_left_eq]
    rw [seq_m, grp_m, plus_sat]
    dsimp only
    constructor
    · intro e
      split at e
      · next pos =>
        rw [Option.bind_eq_some_iff] at e
        obtain ⟨g, e, e'⟩ := e
        obtain ⟨i, h1, h2, _⟩ := downFrom_some _ _ _ e
        have hi : i + 1 ≤ (u.takeWhile fun x => x != 10).length := by omega
        have hl : i + 1 ≤ u.length := Nat.le_trans hi (List.takeWhile_prefix _).length_le
        rw [eol_m] at h2
        split at h2
        · next w =>
          simp only [adv, Option.some.injEq, Nat.add_sub_cancel_left] at h2 w
          subst h2
          simp [List.lookup] at e'
          subst e'
          refine ⟨?_, take_free 10 u _ hi, ?_⟩
          · intro e; have := congrArg List.length e; rw [List.length_take, List.length_nil] at this; omega
          · have := List.take_append_drop (i + 1) u
            rcases w with w | w <;> rw [w] at this
            · left; simpa using this.symm
            · right; exact this.symm
        · cases h2
      · cases e
    · rintro ⟨h1, h2, h3⟩
      cases name with
      | nil => exact absurd rfl h1
      | cons a n =>
        have q : (a != 10) = true := by simp; intro e; exact h2 (by simp [e])
        have : ∃ e, u = (a :: n) ++ e ∧ (e = [] ∨ e = [10]) := by
          rcases h3 with h | h
          · exact ⟨[], by simpa using h, .inl rfl⟩
          · exact ⟨[10], h, .inr rfl⟩
        obtain ⟨e, rfl, he⟩ := this
        have l : (((a :: n) ++ e).takeWhile fun x => x != 10) = a :: n := by
          rcases he with rfl | rfl
          · rw [List.append_nil]; exact noNl_all _ h2
          · exact take_span 10 (a :: n) [] h2
        rw [l, if_pos (by simp)]
        have key := downFrom_top (fun i => Rx.eol.m { adv ⟨(cs "get").length, (a :: n) ++ e, []⟩ (i + 1) with
          caps := ("name", ((a :: n) ++ e).take ((adv ⟨(cs "get").length, (a :: n) ++ e, []⟩ (i + 1)).pos - (cs "get").length)) :: [] } fun p => some p.caps)
          ((a :: n).length - 1) [("name", a :: n)] (by
            have e1 : List.length (a :: n) - 1 + 1 = (a :: n).length := by simp
            dsimp only
            rw [e1, eol_m]
            simp only [adv, Nat.add_sub_cancel_left, List.take_left, List.drop_left]
            rw [if_pos he])
        refine (congrArg (fun o => Option.bind o fun g => List.lookup "name" g) key).trans ?_
        simp [List.lookup]
  · next w =>
    constructor
    · intro e; cases e
    · rintro ⟨_, _, rfl | rfl⟩
      · exact absurd (List.isPrefixOf_iff_prefix.2 ⟨_, rfl⟩) w
      · exact absurd (List.isPrefixOf_iff_prefix.2 ⟨name ++ [10], by simp only [List.append_assoc]⟩) w
end PyLean.CoreLibs.ConfigMod
