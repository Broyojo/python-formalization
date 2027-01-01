import PyLean.CoreLibs.Ilz.Laws

/-! Ilz: each law holds for exactly one answer, the one of the function as it is written. -/

namespace PyLean.CoreLibs.Ilz
open PyLean.CoreLibs.Flp (T cs)

section
variable {O S : Type} [DecidableEq O] {W : World O S}

theorem ready_iff {spec : O} {s : St O S} : Ready W spec s ↔ ready_ W spec s = true := by
  unfold Ready ready_
  rcases W.inlineValues spec s.out with _ | _
  · simp
  · rcases W.inlineAttr spec (W.id (cs "_initializing")) s.out with _ | _ | i <;> simp
theorem add_iff {wants name s r} : AddSays W wants name s r ↔ r = add_ W wants name s := by
  unfold AddSays add_
  rcases hm : W.call (.lookup name) s with ⟨m, u⟩
  have hs : (∀ stored : Option (Option O), (wants = true → stored = some m) → (wants = false → stored = none) → stored = if wants = true then some m else none) := by
    intro x a b; cases wants <;> simp_all
  have hl : ∀ (P : Option (Option O) → Prop), (∀ stored, (wants = true → stored = some m) → (wants = false → stored = none) → P stored) ↔ P (if wants = true then some m else none) :=
    fun P => ⟨fun h => h _ (fun e => by simp [e]) (fun e => by simp [e]), fun h x a b => by rw [hs x a b]; exact h⟩
  simp only [hl]
  generalize (if wants = true then some m else none) = stored
  unfold Loaded Finds
  cases m with
  | none =>
    by_cases he : u.exc = none
    · rcases hz : u.lazyModules with _ | l <;> simp [he, hz]
    · simp [he]
  | some o =>
    by_cases hn : o = W.nothing
    · rcases hz : u.lazyModules with _ | l <;> simp [hn, hz]
    · rcases hi : W.isModule o u.out with _ | _
      · simp [hn, hi]
      · dsimp only
        rcases hg : W.get (.item (W.dict o) (W.id (cs "__spec__"))) u with ⟨_ | _ | spec, v⟩
        · simp [hn, hi, hg]
        · simp [hn, hi, hg]
        · by_cases hq : spec = W.nothing
          · simp [hn, hi, hg, hq]
          · rcases hr : ready_ W spec v with _ | _
            · have key : ¬Ready W spec v := fun h => by rw [ready_iff.1 h] at hr; cases hr
              rcases hz : v.lazyModules with _ | l <;> simp [hn, hi, hg, hq, hz, hr, key]
            · have key := ready_iff.2 hr
              simp [hn, hi, hg, hq, hr, key]
theorem ensure_iff {pending parent s r} : EnsureSays W pending parent s r ↔ r = ensure_ W pending parent s := by
  unfold EnsureSays ensure_ Finds
  rcases e3 : W.get (.item pending parent) s with ⟨_ | _ | d, u⟩
  · simp
  · rcases h : W.call .newDict u with ⟨_ | d, v⟩
    · simp [Then, h]
    · rcases h2 : W.num (.setItem pending parent d) v with ⟨n, w⟩
      by_cases c : n < 0
      · have c2 : ¬0 ≤ n := by omega
        simp [Then, Works, h, h2, c, c2]
      · have c2 : 0 ≤ n := by omega
        simp [Then, Works, h, h2, c, c2]
  · simp
theorem works_iff {c : Int × St O S} {bad next : St O S → Prop} : Works c bad next ↔ if c.1 < 0 then bad c.2 else next c.2 := by
  unfold Works
  by_cases h : c.1 < 0
  · have h2 : ¬0 ≤ c.1 := by omega
    simp [h, h2]
  · have h2 : 0 ≤ c.1 := by omega
    simp [h, h2]
theorem level_iff {pending name source : O} {dot stop : Nat} {s : St O S} {bad next : St O S → Prop} :
    Level W (ensure_ W) pending name source dot stop s bad next ↔ (let e := level_ W pending name source dot stop s; if e.1 < 0 then bad e.2 else next e.2) := by
  unfold Level level_ Cut
  rcases e4 : W.sub name 0 dot s.out with x | parent
  · simp
  · rcases e5 : W.sub name (dot + 1) stop s.out with x | child
    · simp
    · rcases hd : ensure_ W pending parent s with ⟨d, u⟩
      rcases hf : W.sub name 0 stop u.out with x | full
      · cases d <;> simp [hd, hf]
      · rcases hc : W.call (.lookup full) u with ⟨c, v⟩
        cases d with
        | none => simp [hd, hf, hc]
        | some subs =>
          by_cases he : v.exc = none
          · have hv : ∀ (P : O → Prop), (∀ value, (c = none ∨ c = some W.nothing → value = source) → (∀ m, c = some m → m ≠ W.nothing → value = W.nothing) → P value) ↔ P (if c ≠ none ∧ c ≠ some W.nothing then W.nothing else source) := by
              intro P
              rcases c with _ | m
              · simp
              · by_cases hm : m = W.nothing <;> simp [hm]
            simp only [hd, hf, hc, reduceCtorEq, false_imp_iff, implies_true, true_and, Except.ok.injEq, forall_eq', he, ne_eq, not_true_eq_false, or_self, Option.some.injEq, forall_const, hv, if_false, works_iff]
            by_cases hq : source = W.nothing <;> simp [hq]
          · simp [hd, hf, hc, he]

theorem lastDot_some {t : List Nat} : ∀ {n d}, lastDot t n = some d → d < n ∧ t[d]? = some 46 ∧ ∀ i, d < i → i < n → t[i]? ≠ some 46
  | 0, _, h => by cases h
  | n + 1, d, h => by
    unfold lastDot at h
    by_cases c : t[n]? = some 46
    · rw [if_pos c] at h; cases h
      exact ⟨Nat.lt_succ_self _, c, fun i a b => absurd b (by omega)⟩
    · rw [if_neg c] at h
      obtain ⟨a, b, e⟩ := lastDot_some h
      refine ⟨by omega, b, fun i p q => ?_⟩
      by_cases z : i = n
      · rw [z]; exact c
      · exact e i p (by omega)
theorem lastDot_none {t : List Nat} : ∀ {n}, lastDot t n = none → ∀ i, i < n → t[i]? ≠ some 46
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h, i, p => by
    unfold lastDot at h
    by_cases c : t[n]? = some 46
    · rw [if_pos c] at h; cases h
    · rw [if_neg c] at h
      by_cases z : i = n
      · rw [z]; exact c
      · exact lastDot_none h i (by omega)
theorem dots_nil {t : List Nat} {stop} (h : Dots t stop []) : lastDot t stop = none := by
  cases e : lastDot t stop with
  | none => rfl
  | some d =>
    obtain ⟨a, b, _⟩ := lastDot_some e
    exact absurd ((h.2 d).2 ⟨a, b⟩) List.not_mem_nil
theorem dots_cons {t : List Nat} {stop d l} (h : Dots t stop (d :: l)) : lastDot t stop = some d ∧ d < stop ∧ Dots t d l := by
  obtain ⟨p, q⟩ := h
  have hd := (q d).1 List.mem_cons_self
  have hp := List.pairwise_cons.1 p
  have e : lastDot t stop = some d := by
    cases e : lastDot t stop with
    | none => exact absurd hd.2 (lastDot_none e d hd.1)
    | some x =>
      obtain ⟨a, b, c⟩ := lastDot_some e
      rcases List.mem_cons.1 ((q x).2 ⟨a, b⟩) with z | z
      · rw [z]
      · exact absurd hd.2 (c d (hp.1 x z) hd.1)
  refine ⟨e, hd.1, hp.2, fun i => ⟨fun m => ⟨hp.1 i m, ((q i).1 (List.mem_cons_of_mem _ m)).2⟩, fun m => ?_⟩⟩
  rcases List.mem_cons.1 ((q i).2 ⟨by omega, m.2⟩) with z | z
  · omega
  · exact z
theorem dots_exist (t : List Nat) : ∀ stop, ∃ l, Dots t stop l
  | 0 => ⟨[], .nil, fun i => by simp⟩
  | n + 1 => by
    obtain ⟨l, p, q⟩ := dots_exist t n
    by_cases c : t[n]? = some 46
    · refine ⟨n :: l, List.pairwise_cons.2 ⟨fun i m => ((q i).1 m).1, p⟩, fun i => ?_⟩
      rw [List.mem_cons, q]
      constructor
      · rintro (z | z)
        · rw [z]; exact ⟨by omega, c⟩
        · exact ⟨by omega, z.2⟩
      · intro z
        by_cases y : i = n
        · exact .inl y
        · exact .inr ⟨by omega, z.2⟩
    · refine ⟨l, p, fun i => ?_⟩
      rw [q]
      constructor
      · intro z; exact ⟨by omega, z.2⟩
      · intro z
        by_cases y : i = n
        · rw [y] at z; exact absurd z.2 c
        · exact ⟨by omega, z.2⟩
theorem walk_is {pending name source : O} {r : Int × St O S} : ∀ (n stop : Nat) (l : List Nat) (s : St O S), stop < n → Dots (W.text name) stop l →
    (Walk W (ensure_ W) pending name source l stop s r ↔ r = walk_ W pending name source n stop s)
  | 0, _, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, stop, l, s, h, hd => by
    unfold walk_
    rcases hf : W.findFails name stop s.out with _ | x
    · cases l with
      | nil => simp [Walk, hf, dots_nil hd]
      | cons d l =>
        unfold Walk
        rw [hf]
        obtain ⟨a, b, c⟩ := dots_cons hd
        simp only [reduceCtorEq, false_imp_iff, implies_true, true_and, forall_const, a, level_iff]
        rcases e6 : level_ W pending name source d stop s with ⟨e, u⟩
        by_cases z : e < 0
        · simp [z]
        · simp only [z, if_false]
          exact walk_is n d l u (by omega) c
    · cases l <;> simp [Walk, hf]
theorem register_iff {name source : O} {s : St O S} {r} : RegisterSays W (ensure_ W) name source s r ↔ r = register_ W name source s := by
  unfold RegisterSays register_
  rcases s.pending with _ | p
  · simp
  · simp only [reduceCtorEq, false_imp_iff, true_and, Option.some.injEq, forall_eq']
    obtain ⟨l, h⟩ := dots_exist (W.text name) (W.text name).length
    exact ⟨fun k => (walk_is _ _ l s (Nat.lt_succ_self _) h).1 (k l h), fun k l h => (walk_is _ _ l s (Nat.lt_succ_self _) h).2 k⟩
theorem from_iff {existing absName frm s r} : FromSays W (add_ W) (register_ W) existing absName frm s r ↔ r = registerFrom_ W existing absName frm s := by
  have rest : ∀ u : St O S, (Then (W.call (.join absName frm) u) (fun s => r = (-1, s)) fun full s =>
      (((add_ W false full s).1 ≠ 0 → r = ((add_ W false full s).1, (add_ W false full s).2.2)) ∧ ((add_ W false full s).1 = 0 → r = register_ W full W.nothing (add_ W false full s).2.2))) ↔
      r = match W.call (.join absName frm) u with
        | (none, s) => (-1, s)
        | (some full, s) => let a := add_ W false full s; if a.1 = 0 then register_ W full W.nothing a.2.2 else (a.1, a.2.2) := by
    intro u
    unfold Then
    rcases e7 : W.call (.join absName frm) u with ⟨_ | full, v⟩
    · simp
    · by_cases c : (add_ W false full v).1 = 0 <;> simp [c]
  unfold FromSays registerFrom_
  dsimp only
  simp only [rest]
  rcases existing with _ | m
  · simp <;> exact Iff.rfl
  · rcases hi : W.isModule m s.out with _ | _
    · simp [hi] <;> exact Iff.rfl
    · rcases e8 : W.num (.contains (W.dict m) frm) s with ⟨c, u⟩
      rcases Int.lt_trichotomy c 0 with h | h | h
      · have h2 : ¬0 < c := by omega
        have h3 : c ≠ 0 := by omega
        simp [hi, h, h2, h3, *] <;> exact Iff.rfl
      · simp [hi, h, *] <;> exact Iff.rfl
      · have h2 : ¬c < 0 := by omega
        have h3 : c ≠ 0 := by omega
        simp [hi, h, h2, h3, *] <;> exact Iff.rfl
end
end PyLean.CoreLibs.Ilz
