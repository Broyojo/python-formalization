import PyLean.CoreLibs.ArgMod.Plan
import PyLean.CoreLibs.ArgMod.RxLaws

/-! Laws of the plan of `_parse_known_args`: it ends, and every argument is used exactly once, in order. -/

namespace PyLean.CoreLibs.ArgMod

open PyLean PyLean.CoreLibs.Cli
set_option linter.unusedSectionVars false

section
variable {ω U : Type} (P : Parser U)

theorem lead_le (cls : List L) (l : List L) : lead cls l ≤ l.length := (le_lead cls l _).1 (Nat.le_refl _) |>.1
theorem matchArgument_le (a : Act U) (l : List L) (n : Nat) (h : matchArgument a l = some n) : n ≤ l.length := by
  unfold matchArgument at h
  simp only [Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
  obtain ⟨ns, ⟨g, _, h1⟩, rfl⟩ := h
  have := (runs_best g l); rw [h1] at this
  exact (matches_length _ _ _ this.1).2

/-- What a piece takes from the arguments. -/
def Piece.used : Piece U → List PStr
  | .opt w u _ _ => w :: words u
  | .pos u _ => words u
  | .loose u => words u
def usedAll (l : List (Piece U)) : List PStr := l.flatMap Piece.used
theorem usedAll_append (a b : List (Piece U)) : usedAll (a ++ b) = usedAll a ++ usedAll b := List.flatMap_append ..

theorem chainEnd_used (l : List (Tok U)) (acc : List (Take U)) (a : Act U) (os : PStr) (c : Chain U) (h : chainEnd l acc a os = .ok c) : c.used ≤ l.length := by
  unfold chainEnd at h
  split at h
  · cases h
  · next n hn => cases h; simpa using matchArgument_le a _ n hn
theorem chain_used (l : List (Tok U)) : ∀ (n : Nat) (acc : List (Take U)) (a : Act U) (os : PStr) (sep : Bool) (e : PStr) (c : Chain U), e.length ≤ n → chain P l acc a os sep e = .ok c → c.used ≤ l.length := by
  intro n
  induction n with
  | zero =>
    intro acc a os sep e c he h
    have : e = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    unfold chain at h
    split at h
    · cases h
    · split at h
      · split at h
        · split at h <;> cases h
        · cases h
      · split at h
        · cases h; simp
        · cases h
  | succ n ih =>
    intro acc a os sep e c he h
    unfold chain at h
    split at h
    · cases h
    · split at h
      · split at h
        · split at h
          · cases h
          · split at h
            · cases h
            · next c' e' =>
              split at h
              · cases h
              · dsimp only at h
                split at h
                · cases h; simp
                · split at h
                  · exact chainEnd_used _ _ _ _ _ h
                  · next d e'' =>
                    simp only [List.length_cons] at he
                    split at h
                    · exact ih _ _ _ _ _ _ (by omega) h
                    · exact ih _ _ _ _ _ _ (by simp only [List.length_cons]; omega) h
        · cases h
      · split at h
        · cases h; simp
        · cases h
theorem planOptional_used (w : PStr) (ts : List (Tup U)) (l : List (Tok U)) (p : Piece U) (n : Nat) (h : planOptional P w ts l = .ok (p, n)) :
    n ≤ l.length ∧ p.used = w :: words (l.take n) := by
  unfold planOptional at h
  split at h
  · cases h; exact ⟨Nat.zero_le _, by simp [Piece.used]⟩
  · next a os sep ex =>
    split at h
    · cases h
    · next c hc =>
      cases h
      refine ⟨?_, rfl⟩
      cases ex with
      | none => exact chainEnd_used _ _ _ _ _ hc
      | some e => exact chain_used P l _ _ _ _ _ _ _ (Nat.le_refl _) hc
  · cases h

theorem deal_used : ∀ (acts : List (Act U)) (ns : List Nat) (l : List (Tok U)), usedAll (deal acts ns l).1 ++ words (deal acts ns l).2 = words l ∧
    (deal acts ns l).2 = l.drop (l.length - (deal acts ns l).2.length)
  | [], ns, l => by unfold deal; simp [usedAll]
  | _ :: _, [], l => by unfold deal; simp [usedAll]
  | a :: acts, n :: ns, l => by
    obtain ⟨h1, h2⟩ := deal_used acts ns (l.drop n)
    unfold deal
    refine ⟨?_, ?_⟩
    · show usedAll ([_] ++ _) ++ _ = _
      rw [usedAll_append, List.append_assoc, h1]
      simp [usedAll, Piece.used, ← List.map_append]
    · dsimp only
      have hle : (deal acts ns (l.drop n)).2.length ≤ (l.drop n).length := by
        have := congrArg List.length h1
        simp only [List.length_append, List.length_map] at this; omega
      generalize (deal acts ns (l.drop n)).2 = r at h2 hle
      rw [List.length_drop] at hle
      by_cases hn : n ≤ l.length
      · have e : n + ((l.drop n).length - r.length) = l.length - r.length := by rw [List.length_drop]; omega
        rw [List.drop_drop, e] at h2; exact h2
      · have : r = [] := List.eq_nil_of_length_eq_zero (by omega)
        rw [this]; simp
theorem planPositionals_used (acts : List (Act U)) (l : List (Tok U)) :
    usedAll (planPositionals acts l).1 ++ words (planPositionals acts l).2.1 = words l ∧ (planPositionals acts l).2.1 = l.drop (l.length - (planPositionals acts l).2.1.length) :=
  deal_used _ _ _

theorem chain_fuel (rest : List (Tok U)) (e : Exc U) : ∀ n acc a os sep e', e'.length ≤ n → chain P rest acc a os sep e' = .error (.exc e) → e ≠ .py "~fuel" [] := by
  have hce : ∀ l acc a os, chainEnd (U := U) l acc a os ≠ .error (.exc e) := by intro l acc a os h; unfold chainEnd at h; split at h <;> cases h
  intro n
  induction n with
  | zero =>
    intro acc a os sep e' he h
    have : e' = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    unfold chain ignored at h
    split at h
    · cases h
    · split at h
      · split at h
        · split at h <;> cases h
        · cases h; simp
      · split at h <;> cases h
  | succ n ih =>
    intro acc a os sep e' he h
    unfold chain ignored at h
    split at h
    · cases h
    · split at h
      · split at h
        · split at h
          · cases h
          · split at h
            · cases h
            · split at h
              · cases h
              · dsimp only at h
                split at h
                · cases h
                · split at h
                  · exact absurd h (hce _ _ _ _)
                  · simp only [List.length_cons] at he
                    split at h
                    · exact ih _ _ _ _ _ (by omega) h
                    · exact ih _ _ _ _ _ (by simp only [List.length_cons]; omega) h
        · cases h; simp
      · split at h <;> cases h
theorem planOptional_fuel (w : PStr) (ts : List (Tup U)) (rest : List (Tok U)) (e : Exc U) (hx : planOptional P w ts rest = .error (.exc e)) : e ≠ .py "~fuel" [] := by
  have hce : ∀ l acc a os, chainEnd (U := U) l acc a os ≠ .error (.exc e) := by intro l acc a os h; unfold chainEnd at h; split at h <;> cases h
  unfold planOptional at hx
  split at hx
  · cases hx
  · next a os sep ex =>
    split at hx
    · next x hc =>
      cases hx
      cases ex with
      | none => exact absurd hc (hce _ _ _ _)
      | some e' => exact chain_fuel P _ _ _ _ _ _ _ _ (Nat.le_refl _) hc
    · cases hx
  · cases hx
theorem words_cut (n : Nat) (l : List (Tok U)) : words (l.take n) ++ words (l.drop n) = words l := by
  unfold words; rw [← List.map_append, List.take_append_drop]

/-- The pieces of `loop` are the arguments cut in parts: all of them, or up to where the error is. And the fuel is enough. -/
theorem loop_law (mixed : Bool) : ∀ (fuel : Nat) (acts : List (Act U)) (l : List (Tok U)), l.length < fuel →
    (∃ rest, usedAll (loop P mixed fuel acts l).1 ++ rest = words l ∧ ((loop P mixed fuel acts l).2.isNone = true → rest = [])) ∧
    ∀ e, (loop P mixed fuel acts l).2 = some (.exc e) → e ≠ .py "~fuel" [] := by
  intro fuel
  induction fuel with
  | zero => intro acts l h; omega
  | succ fuel ih =>
    intro acts l hl
    unfold loop
    cases hd : l.dropWhile fun t => decide (t.l ≠ .O) with
    | nil =>
      dsimp only
      split
      · exact ⟨⟨[], by simp [usedAll, Piece.used], fun _ => rfl⟩, by simp⟩
      · refine ⟨⟨[], ?_, fun _ => rfl⟩, by simp⟩
        rw [usedAll_append, List.append_nil]
        simpa [usedAll, Piece.used] using (planPositionals_used acts l).1
    | cons t rest =>
      dsimp only
      have hsplit : l = (l.takeWhile fun t => decide (t.l ≠ .O)) ++ t :: rest := by rw [← hd]; exact List.takeWhile_append_dropWhile.symm
      generalize hf : (l.takeWhile fun t => decide (t.l ≠ .O)) = front at hsplit ⊢
      obtain ⟨hp1, hp2⟩ := planPositionals_used acts l
      split
      · next hc =>
        obtain ⟨⟨r, h1, h2⟩, h3⟩ := ih (planPositionals acts l).2.2 (planPositionals acts l).2.1 (by omega)
        unfold before
        refine ⟨⟨r, ?_, h2⟩, h3⟩
        dsimp only
        rw [usedAll_append, List.append_assoc, h1, hp1]
      · next hc =>
        -- the pieces before the option take what is in front of it
        have hpre : usedAll ((if ¬ mixed = true ∧ front ≠ [] then (planPositionals acts l).1 else []) ++ (if front ≠ [] then [.loose front] else [])) = words front := by
          rw [usedAll_append]
          have h2 : usedAll (U := U) (if front ≠ [] then [.loose front] else []) = words front := by
            by_cases g : front = []
            · simp [g, usedAll]
            · simp [g, usedAll, Piece.used]
          have h1 : usedAll (if ¬ mixed = true ∧ front ≠ [] then (planPositionals acts l).1 else []) = [] := by
            split
            · next g =>
              have : ¬ (planPositionals acts l).2.1.length < l.length := fun x => hc ⟨g.1, g.2, x⟩
              have hlen := congrArg List.length hp1
              simp only [List.length_append, List.length_map] at hlen
              exact List.eq_nil_of_length_eq_zero (by omega)
            · rfl
          rw [h1, h2, List.nil_append]
        generalize ((if ¬ mixed = true ∧ front ≠ [] then (planPositionals acts l).1 else []) ++ (if front ≠ [] then [.loose front] else [])) = ps at hpre ⊢
        cases hpo : planOptional P t.str t.tups rest with
        | error e =>
          refine ⟨⟨t.str :: words rest, ?_, fun h => by cases h⟩, fun e' he => ?_⟩
          · dsimp only; rw [hpre]; conv => rhs; rw [hsplit]
            simp
          · dsimp only at he; cases he; exact planOptional_fuel P _ _ _ _ hpo
        | ok q =>
          obtain ⟨p, n⟩ := q
          obtain ⟨h1, h2⟩ := planOptional_used P _ _ _ _ _ hpo
          dsimp only
          have hlen := congrArg List.length hsplit
          simp only [List.length_append, List.length_cons] at hlen
          obtain ⟨⟨r, h3, h4⟩, h5⟩ := ih (if ¬ mixed = true ∧ front ≠ [] then (planPositionals acts l).2.2 else acts) (rest.drop n) (by simp only [List.length_drop]; omega)
          unfold before
          refine ⟨⟨r, ?_, h4⟩, h5⟩
          dsimp only
          rw [usedAll_append, usedAll_append, hpre, List.append_assoc, List.append_assoc, h3]
          have e1 : usedAll [p] = t.str :: words (rest.take n) := by unfold usedAll; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, h2]
          rw [e1, List.cons_append, words_cut]
          conv => rhs; rw [hsplit]
          simp
end
end PyLean.CoreLibs.ArgMod
