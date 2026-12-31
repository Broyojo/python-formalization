import PyLean.CoreLibs.Tbo.Proofs

/-! What the setter of tb_next means for a program: no chain of tracebacks ever comes back to itself. -/

namespace PyLean.CoreLibs.Tbo

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt PyLean.CoreLibs.Exs
open PyLean.CoreLibs.Wkr (opt_some)

/-- The assignment `t.tb_next = v` changes that field of that object, and no other tb_next. In Tbo/Real.lean it holds for each traceback and each value that is one (field_world). -/
def Field {O S : Type} [DecidableEq O] (W : World O S) (t : O) (v : Option O) (s : St O S) : Prop := ∀ a, W.next a (W.setNext t v s) = if a = t then v else W.next a s
/-- Each chain of tb_next has an end, as in a new process: a traceback begins with an older one or None. -/
def Ends {O S : Type} [DecidableEq O] (W : World O S) (s : St O S) : Prop := ∀ a, ∃ n, chain W (some a) s n = none
structure Deep (F : Fns) : Prop where
  /-- After an assignment that succeeds, each chain still ends, and the attribute reads as the value that was given, None for None. -/
  keeps : ∀ {O S : Type} [DecidableEq O] (W : World O S) t v s s', (v = W.none → Field W t none s) → (W.isTb v s = true → Field W t (some v) s) → Ends W s → Gives (F.setNext W t (some v)) s (.ok 0, s') → Ends W s' ∧ F.getNext W t s' = v
  /-- When the chains end, the loop ends: a traceback whose chain does not come to t is taken. -/
  takes : ∀ {O S : Type} [DecidableEq O] (W : World O S) t v s, Ends W s → v ≠ W.none → W.isTb v s = true → (∀ n, chain W (some v) s n ≠ some t) → Gives (F.setNext W t (some v)) s (.ok 0, W.setNext t (some v) s)

section
variable {O S : Type} [DecidableEq O] {W : World O S} {s s' : St O S} {t : O} {v : Option O}
theorem same (h : ∀ a, W.next a s' = if a = t then v else W.next a s) {a : O} : ∀ n, (∀ k < n, chain W (some a) s k ≠ some t) → chain W (some a) s' n = chain W (some a) s n
  | 0, _ => rfl
  | n + 1, g => by
    have ih := same h n fun k q => g k (Nat.lt_succ_of_lt q)
    show (chain W (some a) s' n).bind _ = (chain W (some a) s n).bind _
    rw [ih]
    cases q : chain W (some a) s n with
    | none => rfl
    | some x =>
      show W.next x s' = W.next x s
      rw [h, if_neg fun e => g n (Nat.lt_succ_self n) (by rw [q, e])]
theorem first {p : Nat → Prop} [DecidablePred p] : ∀ {n}, p n → ∃ m, p m ∧ ∀ k < m, ¬p k := fun {n} h => by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases q : ∃ k < n, p k
    · obtain ⟨k, a, b⟩ := q; exact ih k a b
    · exact ⟨n, h, fun k a b => q ⟨k, a, b⟩⟩
theorem behind {a : O} {m : Nat} (h : chain W (some a) s m = some t) : ∀ k, chain W (some a) s (m + 1 + k) = chain W (W.next t s) s k
  | 0 => by
    show (chain W (some a) s m).bind _ = _
    rw [h]; show W.next t s = _; cases W.next t s <;> rfl
  | k + 1 => by
    show (chain W (some a) s (m + 1 + k)).bind _ = _
    rw [behind h k]; cases W.next t s <;> rfl
theorem keeps {v : Option O} (h : ∀ a, W.next a s' = if a = t then v else W.next a s) (e : Ends W s) (no : ∀ n, chain W v s n ≠ some t) : Ends W s' := by
  intro a
  by_cases q : ∃ m, chain W (some a) s m = some t
  · obtain ⟨m, hm⟩ := q
    obtain ⟨m, hm, l⟩ := first (p := fun m => chain W (some a) s m = some t) hm
    have hm' : chain W (some a) s' m = some t := (same h m l).trans hm
    have nx : W.next t s' = v := by rw [h, if_pos rfl]
    cases v with
    | none => exact ⟨m + 1 + 0, by rw [behind hm' 0, nx]; rfl⟩
    | some w =>
      obtain ⟨k, g⟩ := e w
      exact ⟨m + 1 + k, by rw [behind hm' k, nx, same h k fun k _ => no k]; exact g⟩
  · obtain ⟨n, g⟩ := e a
    exact ⟨n, (same h n fun k _ x => q ⟨k, x⟩).trans g⟩
theorem says_no {c : O} {f : List (Pc O)} (h : Says W c f (-1 : Int) s (.ok 0, s')) : False := by
  obtain ⟨⟨r, s1⟩, _, h⟩ := h
  cases r with
  | error _ => cases h
  | ok _ => have h : ((.ok 0, s') : R O S Int) = (.ok (-1), s1) := h; cases h
theorem deep : Deep fns where
  keeps {O S} _ W t v s s' f0 f1 e h := by
    have h : Gives (setNext_ W t (some v)) s (.ok 0, s') := h
    have h := setNext_iff.2 h
    have go {w : Option O} (f : Field W t w s) (h : ((∃ n, chain W w s n = some t) ∧ Says W W.valueError [.t "traceback loop detected"] (-1) s (.ok 0, s')) ∨
        ((∀ n, chain W w s n ≠ some t) ∧ (∃ n, chain W w s n = none) ∧ ((.ok 0, s') : R O S Int) = (.ok 0, W.setNext t w s))) : Ends W s' ∧ W.next t s' = w := by
      rcases h with ⟨_, h⟩ | ⟨a, _, h⟩
      · exact (says_no h).elim
      · cases h; exact ⟨PyLean.CoreLibs.Tbo.keeps f e a, by rw [f, if_pos rfl]⟩
    have h := h.2 v rfl
    by_cases n : v = W.none
    · obtain ⟨a, b⟩ := go (f0 n) (h.1 n)
      exact ⟨a, by show (W.next t s').getD _ = _; rw [b]; exact n.symm⟩
    · cases q : W.isTb v s with
      | false => exact (says_no ((h.2 n).1 q)).elim
      | true => obtain ⟨a, b⟩ := go (f1 q) ((h.2 n).2 q); exact ⟨a, by show (W.next t s').getD _ = _; rw [b]; rfl⟩
  takes W t v s e n b g := by
    show Gives (setNext_ W t (some v)) s _
    refine setNext_iff.1 ((opt_some rfl).2 ⟨fun h => absurd h n, fun _ => ⟨fun h => ?_, fun _ => .inr ⟨g, e v, rfl⟩⟩⟩)
    rw [b] at h; cases h
end
end PyLean.CoreLibs.Tbo
