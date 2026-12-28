import PyLean.CoreLibs.NetMod.LawWorld
import PyLean.CoreLibs.NetMod.RpRules

/-! The law of `Entry.allowance`: the longest rule that applies decides, and an Allow wins over a Disallow that is as long -/

namespace PyLean.CoreLibs.NetMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod (overE)
open PyLean.CoreLibs.Cli (raise cs bind_run pure_run raise_run)

/-- A rule: what `applies_to(filename)` gives, 0 for a rule that does not apply, and `allowance` -/
abbrev Rule := Nat × Bool
/-- The state is what is left of the iterator over `rulelines`. -/
def aW (rules : List Rule) : World (List Rule) (P Rule) := { pW id with
  attr := fun n o => match n, o with
    | "rulelines", .name "entry" => return .name "rulelines"
    | "allowance", .ref r => return .bool r.2
    | _, _ => unmodelled
  call := fun n a => match n, a with
    | "iter(_)", [.name "rulelines"] => fun _ => (.ok (.name "iterator"), rules)
    | "_.applies_to(_)", [.ref r, .name "filename"] => return .int r.1
    | _, _ => unmodelled
  next := fun o => match o with
    | .name "iterator" => fun l => match l with | [] => (.ok none, []) | r :: l => (.ok (some (.ref r)), l)
    | _ => unmodelled }
/-- No rule applies, or one that allows is at least as long as every rule. -/
def Allowed (rules : List Rule) : Prop := (∀ r ∈ rules, r.1 = 0) ∨ ∃ r ∈ rules, r.1 ≠ 0 ∧ r.2 = true ∧ ∀ q ∈ rules, q.1 ≤ r.1
def AllowanceLawOf (f : World (List Rule) (P Rule) → Nat → P Rule × P Rule → M (List Rule) (P Rule) (P Rule)) : Prop :=
  ∀ (rules s : List Rule) (n : Nat), rules.length < n → ∃ b s', f (aW rules) n (.name "entry", .name "filename") s = (.ok (.bool b), s') ∧ (b = true ↔ Allowed rules)
def AllowanceLaw : Prop := AllowanceLawOf fun W n a => entryAllowance W n a

/-- `best_match` and `allowance` after a rule -/
def pass (st : Int × Bool) (r : Rule) : Int × Bool :=
  if r.1 = 0 then st else if (r.1 : Int) > st.1 then (r.1, r.2) else if (r.1 : Int) = st.1 ∧ st.2 = false then (st.1, r.2) else st
/-- What the two are after the rules `seen` -/
def Good (seen : List Rule) (st : Int × Bool) : Prop :=
  (st = (-1, true) ∧ ∀ r ∈ seen, r.1 = 0) ∨
  (0 < st.1 ∧ (∃ r ∈ seen, (r.1 : Int) = st.1) ∧ (∀ r ∈ seen, (r.1 : Int) ≤ st.1) ∧ (st.2 = true ↔ ∃ r ∈ seen, (r.1 : Int) = st.1 ∧ r.2 = true))
theorem good_pass {seen : List Rule} {st : Int × Bool} (h : Good seen st) (r : Rule) : Good (seen ++ [r]) (pass st r) := by
  obtain ⟨m, al⟩ := r
  obtain ⟨b, a⟩ := st
  unfold pass
  by_cases h0 : m = 0
  · subst h0; rw [if_pos rfl]
    rcases h with ⟨e, h⟩ | ⟨h1, ⟨r, hr, h2⟩, h3, h4⟩
    · left; refine ⟨e, ?_⟩; intro r hr; simp at hr; rcases hr with hr | hr
      · exact h r hr
      · rw [hr]
    · right; refine ⟨h1, ⟨r, by simp [hr], h2⟩, ?_, ?_⟩
      · intro q hq; simp at hq; rcases hq with hq | hq
        · exact h3 q hq
        · rw [hq]; simp at *; omega
      · rw [h4]; constructor
        · rintro ⟨q, hq, h⟩; exact ⟨q, by simp [hq], h⟩
        · rintro ⟨q, hq, h⟩; simp at hq; rcases hq with hq | hq
          · exact ⟨q, hq, h⟩
          · rw [hq] at h; simp at *; omega
  · rw [if_neg h0]
    have hle : ∀ q ∈ seen, (q.1 : Int) ≤ max b 0 := by
      rcases h with ⟨e, h⟩ | ⟨h1, _, h3, _⟩
      · intro q hq; rw [h q hq]; simp; omega
      · intro q hq; have := h3 q hq; simp at *; omega
    by_cases hgt : (m : Int) > b
    · simp only [hgt, if_true]; right
      refine ⟨by simp; omega, ⟨(m, al), by simp, rfl⟩, ?_, ?_⟩
      · intro q hq; simp at hq; rcases hq with hq | hq
        · have := hle q hq; simp; omega
        · rw [hq]; simp
      · constructor
        · intro h; exact ⟨(m, al), by simp, rfl, h⟩
        · rintro ⟨q, hq, h, h'⟩; simp at hq; rcases hq with hq | hq
          · have := hle q hq; simp at h; omega
          · rw [hq] at h'; exact h'
    · rcases h with ⟨e, _⟩ | ⟨h1, ⟨r, hr, h2⟩, h3, h4⟩
      · simp at e; omega
      · simp only [hgt, if_false]
        simp only at h1 h2 h3 h4
        by_cases he : (m : Int) = b ∧ a = false
        · rw [if_pos he]; right
          refine ⟨h1, ⟨r, by simp [hr], h2⟩, ?_, ?_⟩
          · intro q hq; simp at hq; rcases hq with hq | hq
            · exact h3 q hq
            · rw [hq]; simp; omega
          · constructor
            · intro h; exact ⟨(m, al), by simp, he.1, h⟩
            · rintro ⟨q, hq, h, h'⟩; simp at hq; rcases hq with hq | hq
              · rw [he.2] at h4; exact absurd (h4.2 ⟨q, hq, h, h'⟩) (by simp)
              · rw [hq] at h'; exact h'
        · rw [if_neg he]; right
          refine ⟨h1, ⟨r, by simp [hr], h2⟩, ?_, ?_⟩
          · intro q hq; simp at hq; rcases hq with hq | hq
            · exact h3 q hq
            · rw [hq]; simp; omega
          · rw [h4]; constructor
            · rintro ⟨q, hq, h⟩; exact ⟨q, by simp [hq], h⟩
            · rintro ⟨q, hq, h, h'⟩; simp at hq; rcases hq with hq | hq
              · exact ⟨q, hq, h, h'⟩
              · rw [hq] at h; simp at h
                have : a = true := by cases a with | true => rfl | false => exact absurd ⟨h, rfl⟩ he
                exact h4.1 this
theorem good_all (l : List Rule) : ∀ seen st, Good seen st → Good (seen ++ l) (l.foldl pass st) := by
  induction l with
  | nil => intro seen st h; simpa using h
  | cons r l ih => intro seen st h; have := ih _ _ (good_pass h r); simpa using this
theorem good_allowed {l : List Rule} {st : Int × Bool} (h : Good l st) : st.2 = true ↔ Allowed l := by
  unfold Allowed
  rcases h with ⟨e, h⟩ | ⟨h1, ⟨r, hr, h2⟩, h3, h4⟩
  · subst e; simp; exact .inl fun a => ⟨fun h' => h _ h', fun h' => h _ h'⟩
  · rw [h4]; constructor
    · rintro ⟨q, hq, h, h'⟩; right; exact ⟨q, hq, by omega, h', fun p hp => by have := h3 p hp; omega⟩
    · rintro (h | ⟨q, hq, h, h', h''⟩)
      · have := h r hr; omega
      · refine ⟨q, hq, ?_, h'⟩; have := h'' r hr; have := h3 q hq; omega
theorem allowance_loop (rules : List Rule) (body : P Rule × P Rule → P Rule → M (List Rule) (P Rule) ((P Rule × P Rule) ⊕ (P Rule × P Rule)))
    (H : ∀ b a r s, body (.int b, .bool a) (.ref r) s = (.ok (.inl (.int (pass (b, a) r).1, .bool (pass (b, a) r).2)), s)) :
    ∀ (l : List Rule) (n : Nat) (b : Int) (a : Bool), l.length < n → whileX (aW rules) (fun b => do
      match ← (aW rules).next (.name "iterator") with
      | some x => body b x
      | none => return .inr b) n (.int b, .bool a) l = (.ok (.int (l.foldl pass (b, a)).1, .bool (l.foldl pass (b, a)).2), [])
  | [], n + 1, b, a, _ => rfl
  | r :: l, n + 1, b, a, h => by
    have ih := allowance_loop rules body H l n (pass (b, a) r).1 (pass (b, a) r).2 (by simp at h; omega)
    unfold whileX
    simp only [bind_run]
    have e : (aW rules).next (.name "iterator") (r :: l) = (.ok (some (.ref r)), l) := rfl
    simp only [e, H]
    exact ih
theorem allowance_over {rules s : List Rule} {body : P Rule × P Rule → P Rule → M (List Rule) (P Rule) ((P Rule × P Rule) ⊕ (P Rule × P Rule))} {n : Nat} (hn : rules.length < n)
    (H : ∀ b a r s, body (.int b, .bool a) (.ref r) s = (.ok (.inl (.int (pass (b, a) r).1, .bool (pass (b, a) r).2)), s)) :
    overE (aW rules) n (.name "rulelines") (.int (-1), .bool true) body (fun st => st) s = (.ok (.int (rules.foldl pass (-1, true)).1, .bool (rules.foldl pass (-1, true)).2), []) := by
  unfold overE; rw [bind_run]
  have e2 : (aW rules).call "iter(_)" [.name "rulelines"] s = (.ok (.name "iterator"), rules) := rfl
  rw [e2]; dsimp only; refine Eq.trans (congrFun (congrFun (congrFun (congrArg (whileX (aW rules)) (funext fun b => ?_)) n) _) _) (allowance_loop rules body H rules n (-1) true hn)
  apply congrArg; funext x; cases x <;> rfl
theorem allowanceLaw_proven : AllowanceLaw := by
  intro rules s n hn
  refine ⟨(rules.foldl pass (-1, true)).2, [], ?_, good_allowed (by simpa using good_all rules [] (-1, true) (.inl ⟨rfl, by simp⟩))⟩
  unfold entryAllowance
  have e1 : (aW rules).attr "rulelines" (.name "entry") s = (.ok (.name "rulelines"), s) := rfl
  have e2 : (aW rules).int (-1) = .int (-1) ∧ (aW rules).bool true = .bool true := ⟨rfl, rfl⟩
  simp only [joined, bind_run, e1, e2.1, e2.2]
  rw [allowance_over hn]
  · rfl
  · intro b a r s
    obtain ⟨m, al⟩ := r
    have a1 : (aW rules).call "_.applies_to(_)" [.ref (m, al), .name "filename"] s = (.ok (.int m), s) := rfl
    have a2 : ∀ v s, (aW rules).truth v s = (.ok (truthP v), s) := fun _ _ => rfl
    have a3 : ∀ i j s, (aW rules).test "_ > _" [.int i, .int j] s = (.ok (decide (i > j)), s) := fun _ _ _ => rfl
    have a4 : ∀ i j s, (aW rules).test "_ == _" [.int i, .int j] s = (.ok (i == j), s) := fun _ _ _ => rfl
    have a5 : ∀ s, (aW rules).attr "allowance" (.ref (m, al)) s = (.ok (.bool al), s) := fun _ => rfl
    have ir : ∀ {α : Type} {c : Prop} [Decidable c] {x y : M (List Rule) (P Rule) α} {s}, (if c then x else y) s = if c then x s else y s := by intros; split <;> rfl
    simp only [bind_run, a1, a2, a3, a4, a5, ir, pure_run, truthP, pass]
    by_cases h0 : m = 0
    · subst h0; simp
    · by_cases h1 : (m : Int) > b
      · simp [h0, h1]
      · by_cases h2 : (m : Int) = b
        · subst h2; cases a <;> simp [h0]
        · simp [h0, h1, h2]
end PyLean.CoreLibs.NetMod
