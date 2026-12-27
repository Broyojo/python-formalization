import PyLean.CoreLibs.TypingMod.Rows12

/-! What the registry names for Lib/typing.py, thirteenth part: `__mro_entries__`, repr and `==` of aliases, the decorators, `overload`, NewType, and the bodies that do nothing. -/

namespace PyLean.CoreLibs.TypingMod

open PyLean.CoreLibs.Cli (PStr cs)
open PyLean.CoreLibs.InspectMod (OnlyP notOnlyP)

/-! ### `__mro_entries__` -/

section
variable (gsub : Ob → Bool) (entries : Ob → R (Option (List Ob)))
/-- A base after the alias at which the search ends: another alias; a class under Generic; an object whose `__mro_entries__` gives a tuple with such a class. -/
def Stops (b : Ob) : Prop := isAlias b = true ∨ (isAlias b = false ∧ isType b = true ∧ gsub b = true) ∨ (isAlias b = false ∧ isType b = false ∧ ∃ t, entries b = .ok (some t) ∧ ∃ c ∈ t, isType c = true ∧ gsub c = true)
def Raises (b : Ob) (e : Er) : Prop := isAlias b = false ∧ isType b = false ∧ entries b = .error e
def Quiet (b : Ob) : Prop := ¬ Stops gsub entries b ∧ ∀ e, ¬ Raises entries b e
/-- An alias, its origin and the bases. -/
abbrev MroIn := Ob × Ob × List Ob
/-- The origin, if nothing among the bases is equal to it; then Generic, if no base after the alias stops the search; the exception of `__mro_entries__` of a base before that passes. A ValueError if the alias is not among the bases. -/
def BaseMroIs (i : MroIn) (r : R (List Ob)) : Prop :=
  ((∀ b ∈ i.2.2, peq i.1 b = false) → r = .error ("ValueError", cs "tuple.index(x): x not in tuple")) ∧
  ∀ u s v, i.2.2 = u ++ s :: v → (∀ b ∈ u, peq i.1 b = false) → peq i.1 s = true →
    ∀ fst, ((∃ b ∈ i.2.2, peq b i.2.1 = true) → fst = []) → ((∀ b ∈ i.2.2, peq b i.2.1 = false) → fst = [i.2.1]) →
      (∀ p b q, v = p ++ b :: q → (∀ x ∈ p, Quiet gsub entries x) → (Stops gsub entries b → r = .ok fst) ∧ ∀ e, Raises entries b e → r = .error e) ∧ ((∀ x ∈ v, Quiet gsub entries x) → r = .ok (fst ++ [generic]))
theorem loop_step (b : Ob) (l : List Ob) : (Stops gsub entries b → baseMro.loop gsub entries (b :: l) = .ok false) ∧ (∀ e, Raises entries b e → baseMro.loop gsub entries (b :: l) = .error e) ∧ (Quiet gsub entries b → baseMro.loop gsub entries (b :: l) = baseMro.loop gsub entries l) := by
  rw [baseMro.loop]
  by_cases ha : isAlias b = true
  · rw [if_pos ha]; exact ⟨fun _ => rfl, fun e h => (by have := h.1; rw [ha] at this; cases this), fun h => absurd (.inl ha) h.1⟩
  rw [if_neg ha]; have ha' := eq_false_of_ne_true ha
  by_cases ht : isType b = true
  · rw [if_neg fun h => h ht]
    have hr : ∀ e, ¬ Raises entries b e := fun e h => by have := h.2.1; rw [ht] at this; cases this
    by_cases hg : gsub b = true
    · rw [if_pos hg]; exact ⟨fun _ => rfl, fun e h => absurd h (hr e), fun h => absurd (.inr (.inl ⟨ha', ht, hg⟩)) h.1⟩
    · rw [if_neg hg]
      refine ⟨fun h => ?_, fun e h => absurd h (hr e), fun _ => rfl⟩
      rcases h with h | h | h
      · exact absurd h ha
      · exact absurd h.2.2 hg
      · have := h.2.1; rw [ht] at this; cases this
  · rw [if_pos ht]; have ht' := eq_false_of_ne_true ht
    have hs : Stops gsub entries b ↔ ∃ t, entries b = .ok (some t) ∧ ∃ c ∈ t, isType c = true ∧ gsub c = true := by unfold Stops; simp [ha', ht']
    have hr : ∀ e, Raises entries b e ↔ entries b = .error e := fun e => by unfold Raises; simp [ha', ht']
    unfold Quiet; rw [hs]; simp only [hr]
    rcases entries b with e | _ | t
    · exact ⟨fun ⟨_, h, _⟩ => (by cases h), fun e' h => (by cases h; rfl), fun h => absurd rfl (h.2 e)⟩
    · exact ⟨fun ⟨_, h, _⟩ => (by cases h), fun e' h => (by cases h), fun _ => rfl⟩
    · have hc : (t.any fun c => isType c && gsub c) = true ↔ ∃ c ∈ t, isType c = true ∧ gsub c = true := by simp
      rw [okB]; dsimp only
      by_cases h : (t.any fun c => isType c && gsub c) = true
      · rw [if_pos h]; exact ⟨fun _ => rfl, fun e' h => (by cases h), fun k => absurd ⟨t, rfl, hc.1 h⟩ k.1⟩
      · rw [if_neg h]; exact ⟨fun ⟨t', h1, h2⟩ => (by cases h1; exact absurd (hc.2 h2) h), fun e' h => (by cases h), fun _ => rfl⟩
theorem split_or (P : Ob → Prop) : ∀ v : List Ob, (∀ x ∈ v, P x) ∨ ∃ p b q, v = p ++ b :: q ∧ (∀ x ∈ p, P x) ∧ ¬ P b
  | [] => .inl fun _ h => by cases h
  | a :: v => by
    by_cases h : P a
    · rcases split_or P v with h1 | ⟨p, b, q, rfl, h1, h2⟩
      · exact .inl fun x hx => by
          rcases List.mem_cons.1 hx with rfl | hx
          · exact h
          · exact h1 x hx
      · exact .inr ⟨a :: p, b, q, rfl, fun x hx => by
          rcases List.mem_cons.1 hx with rfl | hx
          · exact h
          · exact h1 x hx, h2⟩
    · exact .inr ⟨[], a, v, rfl, fun _ h => (by cases h), h⟩
theorem loop_skip : ∀ (p l : List Ob), (∀ x ∈ p, Quiet gsub entries x) → baseMro.loop gsub entries (p ++ l) = baseMro.loop gsub entries l
  | [], _, _ => rfl
  | a :: p, l, h => by rw [List.cons_append, (loop_step gsub entries a _).2.2 (h a (.head _)), loop_skip p l fun x hx => h x (.tail _ hx)]
theorem findIdx_split (p : Ob → Bool) : ∀ (u : List Ob) (s : Ob) (v : List Ob), (∀ b ∈ u, p b = false) → p s = true → (u ++ s :: v).findIdx p = u.length
  | [], s, v, _, h => by simp [List.findIdx_cons, h]
  | a :: u, s, v, h, h' => by rw [List.cons_append, List.findIdx_cons, h a (.head _), findIdx_split p u s v (fun b hb => h b (.tail _ hb)) h']; rfl
theorem first_uniq (p : Ob → Bool) : ∀ (u u' : List Ob) (s s' : Ob) (v v' : List Ob), u ++ s :: v = u' ++ s' :: v' → (∀ b ∈ u, p b = false) → p s = true → (∀ b ∈ u', p b = false) → p s' = true → u = u' ∧ s = s' ∧ v = v'
  | [], [], _, _, _, _, e, _, _, _, _ => by cases e; exact ⟨rfl, rfl, rfl⟩
  | [], x :: u', s, _, _, _, e, _, h, h', _ => by cases e; rw [h' _ (by simp)] at h; cases h
  | x :: u, [], _, s', _, _, e, h, _, _, h' => by cases e; rw [h _ (by simp)] at h'; cases h'
  | x :: u, y :: u', s, s', v, v', e, h1, h2, h3, h4 => by
    rw [List.cons_append, List.cons_append] at e; injection e with e1 e2
    have := first_uniq p u u' s s' v v' e2 (fun b hb => h1 b (.tail _ hb)) h2 (fun b hb => h3 b (.tail _ hb)) h4
    exact ⟨by rw [e1, this.1], this.2⟩
theorem baseMroE : OnlyP (BaseMroIs gsub entries) (fun i => baseMro gsub entries i.1 i.2.1 i.2.2) := by
  rintro ⟨self, o, bases⟩ r; unfold BaseMroIs baseMro; dsimp only
  rcases split_or (fun b => peq self b = false) bases with h | ⟨u, s, v, rfl, h1, h2⟩
  · have hn : ¬ bases.any (peq self) = true := by simpa using h
    rw [if_pos hn]
    exact ⟨fun k => k.1 h, fun k => ⟨fun _ => k, fun u s v e _ h3 => by rw [h s (by rw [e]; simp)] at h3; cases h3⟩⟩
  · have hs : peq self s = true := by simpa using h2
    have hn : ¬ ¬ (u ++ s :: v).any (peq self) = true := by simp [hs]
    rw [if_neg hn]
    have hi := findIdx_split (peq self) u s v h1 hs
    rw [hi]
    have hd : (u ++ s :: v).drop (u.length + 1) = v := by simp
    rw [hd]
    have hf : ∀ f, ((∃ b ∈ u ++ s :: v, peq b o = true) → f = []) → ((∀ b ∈ u ++ s :: v, peq b o = false) → f = [o]) → f = if (u ++ s :: v).any (peq · o) = true then [] else [o] := by
      intro f k1 k2; by_cases h : (u ++ s :: v).any (peq · o) = true
      · rw [if_pos h]; exact k1 (List.any_eq_true.1 h)
      · rw [if_neg h]; exact k2 fun b hb => eq_false_of_ne_true fun k => h (List.any_eq_true.2 ⟨b, hb, k⟩)
    generalize hF : (if (u ++ s :: v).any (peq · o) = true then [] else [o] : List Ob) = F at hf ⊢
    have h1F : (∃ b ∈ u ++ s :: v, peq b o = true) → F = [] := fun h => by rw [← hF, if_pos (List.any_eq_true.2 h)]
    have h2F : (∀ b ∈ u ++ s :: v, peq b o = false) → F = [o] := fun h => by rw [← hF, if_neg fun k => by obtain ⟨b, hb, k⟩ := List.any_eq_true.1 k; rw [h b hb] at k; cases k]
    have red : ((∀ p b q, v = p ++ b :: q → (∀ x ∈ p, Quiet gsub entries x) → (Stops gsub entries b → r = .ok F) ∧ ∀ e, Raises entries b e → r = .error e) ∧ ((∀ x ∈ v, Quiet gsub entries x) → r = .ok (F ++ [generic]))) ↔
        r = (do let g ← baseMro.loop gsub entries v; pure (F ++ if g = true then [generic] else [])) := by
      rcases split_or (Quiet gsub entries) v with hq | ⟨p, b, q, rfl, hp, hb⟩
      · have := loop_skip gsub entries v [] hq; rw [List.append_nil] at this; rw [this]
        refine ⟨fun k => k.2 hq, fun k => ⟨fun p b q e _ => ?_, fun _ => k⟩⟩
        have := hq b (by rw [e]; simp)
        exact ⟨fun h => absurd h this.1, fun e h => absurd h (this.2 e)⟩
      · rw [loop_skip gsub entries p _ hp]
        have uq : ∀ p' b' q', p ++ b :: q = p' ++ b' :: q' → (∀ x ∈ p', Quiet gsub entries x) → ¬ Quiet gsub entries b' → b = b' := by
          intro p' b' q' e hp' hb'
          clear hf hF h1F h2F h1 hi hd h2 hs hn
          induction p generalizing p' with
          | nil => cases p' with
            | nil => cases e; rfl
            | cons x p' => cases e; exact absurd (hp' b (by simp)) hb
          | cons y p ih => cases p' with
            | nil => cases e; exact absurd (hp b' (by simp)) hb'
            | cons x p' => rw [List.cons_append, List.cons_append] at e; injection e with _ e; exact ih (fun x hx => hp x (.tail _ hx)) p' e fun x hx => hp' x (.tail _ hx)
        have hv : ¬ ∀ x ∈ p ++ b :: q, Quiet gsub entries x := fun h => hb (h b (by simp))
        by_cases hS : Stops gsub entries b
        · rw [(loop_step gsub entries b q).1 hS]
          have e0 : (do let g ← (Except.ok false : R Bool); pure (F ++ if g = true then [generic] else [])) = (.ok F : R (List Ob)) := by simp [bind, Except.bind, pure, Except.pure]
          rw [e0]
          refine ⟨fun k => (k.1 p b q rfl hp).1 hS, fun k => ⟨fun p' b' q' e hp' => ⟨fun _ => k, fun e' hr => ?_⟩, fun h => absurd h hv⟩⟩
          cases uq p' b' q' e hp' fun h => h.2 e' hr
          rcases hS with h | h | h
          · rw [hr.1] at h; cases h
          · have := h.2.1; rw [hr.2.1] at this; cases this
          · obtain ⟨t, h, _⟩ := h.2.2; rw [hr.2.2] at h; cases h
        · have : ∃ e, Raises entries b e := Classical.byContradiction fun k => hb ⟨hS, fun e h => k ⟨e, h⟩⟩
          obtain ⟨e, he⟩ := this
          rw [(loop_step gsub entries b q).2.1 e he]
          refine ⟨fun k => (k.1 p b q rfl hp).2 e he, fun k => ⟨fun p' b' q' e1 hp' => ⟨fun h => ?_, fun e' hr => ?_⟩, fun h => absurd h hv⟩⟩
          · cases uq p' b' q' e1 hp' fun k => k.1 h; exact absurd h hS
          · cases uq p' b' q' e1 hp' fun h => h.2 e' hr
            have h1 := he.2.2; rw [hr.2.2] at h1; cases h1; exact k
    rw [← red]
    constructor
    · intro k; exact k.2 u s v rfl h1 hs F h1F h2F
    · intro k
      refine ⟨fun h => (by rw [h s (by simp)] at hs; cases hs), fun u' s' v' e h1' hs' f k1 k2 => ?_⟩
      obtain ⟨rfl, rfl, rfl⟩ := first_uniq _ _ _ _ _ _ _ e h1 hs h1' hs'
      rw [hf f k1 k2]; exact k
end

section
variable (E : Env) (gsub : Ob → Bool) (entries : Ob → R (Option (List Ob)))
/-- `Annotated[C, ...]` gives C. Of a special form no class can be made: a TypeError. A named alias goes by `_BaseGenericAlias.__mro_entries__`. `Generic[...]` gives nothing beside Protocol, and nothing if another alias comes after it; a ValueError if it is not among the bases. Each other alias gives its origin. -/
def MroIs (i : Alias × List Ob) (r : R (List Ob)) : Prop :=
  (∀ o md, i.1.1 = .ann o md → r = .ok [o]) ∧
  ∀ k o l n b, i.1.1 = .gen k o l n b →
    ((∃ s, o = .form s) → After (rep E i.1.1) r fun t => r = .error ("TypeError", cs "Cannot subclass " ++ t)) ∧
    ((∀ s, o ≠ .form s) → ((∃ s, n = some s ∧ s ≠ "") → BaseMroIs gsub entries (i.1.1, o, i.2) r) ∧
      ((∀ s, n = some s → s = "") → (o ≠ generic → r = .ok [o]) ∧ (o = generic → ((∃ x ∈ i.2, peq x protocol = true) → r = .ok []) ∧ ((∀ x ∈ i.2, peq x protocol = false) →
        ((∀ x ∈ i.2, peq i.1.1 x = false) → r = .error ("ValueError", cs "tuple.index(x): x not in tuple")) ∧
        ∀ u s v, i.2 = u ++ s :: v → (∀ x ∈ u, peq i.1.1 x = false) → peq i.1.1 s = true → ((∃ x ∈ v, isAlias x = true ∧ x ≠ i.1.1) → r = .ok []) ∧ ((∀ x ∈ v, isAlias x = true → x = i.1.1) → r = .ok [generic])))))
theorem any_neg (p : Ob → Bool) (l : List Ob) : (∀ x ∈ l, p x = false) ↔ ¬ l.any p = true := by simp
theorem mroE : OnlyP (MroIs E gsub entries) (fun i => aliasMro E gsub entries i.1.1 i.2) := by
  rintro ⟨⟨a, ha⟩, bases⟩ r; unfold MroIs; dsimp only
  cases a with
  | ann o md => exact ⟨fun k => k.1 o md rfl, fun k => ⟨fun _ _ h => (by cases h; exact k), fun _ _ _ _ _ h => (by cases h)⟩⟩
  | gen k o l n b =>
    clear ha
    have e : aliasMro E gsub entries (.gen k o l n b) bases = if isForm o then (do let t ← rep E (.gen k o l n b); .error ("TypeError", cs "Cannot subclass " ++ t)) else if n.isSome ∧ n ≠ some "" then baseMro gsub entries (.gen k o l n b) o bases
        else if o = generic then (if bases.any (peq · protocol) then .ok [] else if ¬ bases.any (peq (.gen k o l n b)) then .error ("ValueError", cs "tuple.index(x): x not in tuple")
          else if (bases.drop (bases.findIdx (peq (.gen k o l n b)) + 1)).any (fun x => isAlias x && !decide (x = .gen k o l n b)) then .ok [] else .ok [o]) else .ok [o] := rfl
    refine Iff.trans ⟨fun h => h.2 _ _ _ _ _ rfl, fun h => ⟨fun _ _ e => (by cases e), fun _ _ _ _ _ e => (by cases e; exact h)⟩⟩ ?_
    rw [e]
    by_cases hf : isForm o = true
    · have h1 := (isForm_iff o).1 hf
      have h2 : ¬ ∀ s, o ≠ .form s := fun h => h1.elim fun s hs => h s hs
      rw [if_pos hf]; simp only [h1, true_implies, h2, false_implies, and_true]; exact after_iff _ _ _
    have h1 : ¬ ∃ s, o = .form s := fun h => hf ((isForm_iff o).2 h)
    have h2 : ∀ s, o ≠ .form s := fun s hs => h1 ⟨s, hs⟩
    rw [if_neg hf]; refine Iff.trans ⟨fun h => h.2 h2, fun h => ⟨fun h' => absurd h' h1, fun _ => h⟩⟩ ?_
    have hn : (∃ s, n = some s ∧ s ≠ "") ↔ n.isSome = true ∧ n ≠ some "" := by cases n <;> simp
    have hn' : (∀ s, n = some s → s = "") ↔ ¬ (n.isSome = true ∧ n ≠ some "") := by cases n <;> simp
    rw [hn, hn', baseMroE gsub entries (_, o, bases) r]
    by_cases h3 : n.isSome = true ∧ n ≠ some ""
    · rw [if_pos h3]; exact ⟨fun h => h.1 h3, fun h => ⟨fun _ => h, fun h' => absurd h3 h'⟩⟩
    rw [if_neg h3]; refine Iff.trans ⟨fun h => h.2 h3, fun h => ⟨fun h' => absurd h' h3, fun _ => h⟩⟩ ?_
    by_cases ho : o = generic
    · subst ho
      rw [if_pos rfl]; refine Iff.trans ⟨fun h => h.2 rfl, fun h => ⟨fun h' => absurd rfl h', fun _ => h⟩⟩ ?_
      rw [any_neg (peq · protocol), show (∃ x ∈ bases, peq x protocol = true) ↔ bases.any (peq · protocol) = true by simp]
      by_cases h4 : bases.any (peq · protocol) = true
      · rw [if_pos h4]; exact ⟨fun h => h.1 h4, fun h => ⟨fun _ => h, fun h' => absurd h4 h'⟩⟩
      rw [if_neg h4]; refine Iff.trans ⟨fun h => h.2 h4, fun h => ⟨fun h' => absurd h' h4, fun _ => h⟩⟩ ?_
      generalize Ob.gen k generic l n b = self
      rcases split_or (fun x => peq self x = false) bases with h5 | ⟨u, s, v, rfl, h5, h6⟩
      · rw [if_pos ((any_neg _ _).1 h5)]
        exact ⟨fun h => h.1 h5, fun h => ⟨fun _ => h, fun u s v e _ h' => (by rw [h5 s (by rw [e]; simp)] at h'; cases h')⟩⟩
      · have hs : peq self s = true := by simpa using h6
        rw [if_neg (by simp [hs]), findIdx_split (peq self) u s v h5 hs, show (u ++ s :: v).drop (u.length + 1) = v by simp]
        have h7 : (v.any fun x => isAlias x && !decide (x = self)) = true ↔ ∃ x ∈ v, isAlias x = true ∧ x ≠ self := by simp
        have h8 : (∀ x ∈ v, isAlias x = true → x = self) ↔ ¬ ∃ x ∈ v, isAlias x = true ∧ x ≠ self := by simp
        rw [← iteE, h7]
        constructor
        · intro h; have := h.2 u s v rfl h5 hs; rw [h8] at this; exact this
        · intro h; refine ⟨fun h' => (by rw [h' s (by simp)] at hs; cases hs), fun u' s' v' e h1' h2' => ?_⟩
          obtain ⟨rfl, rfl, rfl⟩ := first_uniq _ _ _ _ _ _ _ e h5 hs h1' h2'
          rw [h8]; exact h
    · rw [if_neg ho]; exact ⟨fun h => h.1 ho, fun h => ⟨fun _ => h, fun h' => absurd h' ho⟩⟩
  | _ => cases ha
end
def g3 (b : Ob) : Bool := b = generic ∨ b = protocol ∨ b = c20
def e3 (b : Ob) : R (Option (List Ob)) := if b = .val 1 0 then .ok (some [c20]) else if b = .val 2 0 then .error ("ValueError", []) else .ok none
def lT : Ob := .gen .plain listT [.tv 1] (some "List") false
def gT : Alias := aGen .plain generic [.tv 1]
/-- Wrong ones for a named alias: Generic always; never; the origin again beside itself; `__mro_entries__` of the bases is not called; the bases before the alias stop the search too. For an alias: a form gives its origin; `Generic[T]` is Generic beside Protocol, and beside another alias; the metadata too. -/
theorem mroWrong : (let S := BaseMroIs g3 e3; let f := fun (i : MroIn) => baseMro g3 e3 i.1 i.2.1 i.2.2;
      ¬ OnlyP S (fun i => do let _ ← f i; pure [i.2.1, generic]) ∧ ¬ OnlyP S (fun i => do let l ← f i; pure (l.filter (· ≠ generic))) ∧ ¬ OnlyP S (fun i => do let l ← f i; pure (if l.head? = some i.2.1 then l else i.2.1 :: l)) ∧ ¬ OnlyP S (fun i => baseMro g3 (fun _ => .ok none) i.1 i.2.1 i.2.2) ∧
      ¬ OnlyP S (fun i => do let l ← f i; pure (if i.2.2.any g3 then l.filter (· ≠ generic) else l))) ∧
    (let S := MroIs E0 g3 e3; let f := fun (i : Alias × List Ob) => aliasMro E0 g3 e3 i.1.1 i.2;
      ¬ OnlyP S (fun i => .ok [originOf i.1.1]) ∧ ¬ OnlyP S (fun i => f (i.1, i.2.filter (· ≠ protocol))) ∧ ¬ OnlyP S (fun i => f (i.1, i.2.filter fun x => !isAlias x || x = i.1.1)) ∧ ¬ OnlyP S (fun i => match i.1.1 with | .ann o m => .ok (o :: m) | _ => f i)) :=
  ⟨⟨notOnlyP (baseMroE g3 e3) (lT, listT, [lT, c20]) (by decide +kernel), notOnlyP (baseMroE g3 e3) (lT, listT, [lT]) (by decide +kernel), notOnlyP (baseMroE g3 e3) (lT, listT, [listT, lT]) (by decide +kernel), notOnlyP (baseMroE g3 e3) (lT, listT, [lT, .val 1 0]) (by decide +kernel), notOnlyP (baseMroE g3 e3) (lT, listT, [c20, lT]) (by decide +kernel)⟩,
    ⟨notOnlyP (mroE E0 g3 e3) (aGen .plain (.form "Final") [intT], []) (by decide +kernel), notOnlyP (mroE E0 g3 e3) (gT, [protocol, gT.1]) (by decide +kernel), notOnlyP (mroE E0 g3 e3) (gT, [gT.1, lT]) (by decide +kernel), notOnlyP (mroE E0 g3 e3) (⟨.ann intT [.none], rfl⟩, []) (by decide +kernel)⟩⟩
def MroRow : Prop := (∀ gsub entries, OnlyP (BaseMroIs gsub entries) (fun i => baseMro gsub entries i.1 i.2.1 i.2.2) ∧ ∀ E : Env, OnlyP (MroIs E gsub entries) (fun i => aliasMro E gsub entries i.1.1 i.2)) ∧ (type_of% mroWrong)
theorem mroRow_proven : MroRow := ⟨fun g e => ⟨baseMroE g e, fun E => mroE E g e⟩, mroWrong⟩

/-! ### repr -/

variable (E : Env)
/-- `typing.` and the name, or the text of the origin; the texts by `_type_repr` of the arguments, or `()` without any. A `Callable` without a parameter expression has the texts of all but the last in brackets of their own. `Unpack` writes its first argument alone. `Annotated` writes the type by `_type_repr` and the metadata by repr. -/
def RepIs (a : Alias) (r : R PStr) : Prop :=
  (∀ o md, a.1 = .ann o md → After (typeRepr E o) r fun t => After (md.mapM (rep E)) r fun m => r = .ok (cs "typing.Annotated[" ++ t ++ cs ", " ++ sjoin (cs ", ") m ++ cs "]")) ∧
  ∀ k o l n b, a.1 = .gen k o l n b →
    (k = .unpack → (∀ x m, l = x :: m → After (typeRepr E x) r fun t => r = .ok (cs "typing.Unpack[" ++ t ++ cs "]")) ∧ (l = [] → r = .error ("IndexError", cs "tuple index out of range"))) ∧
    (k = .callable → (∀ p q, l = [p, q] → ¬ IsParamExpr p) → (∀ u q, l = u ++ [q] → After (u.mapM (typeRepr E)) r fun t => After (typeRepr E q) r fun s => r = .ok (cs "typing.Callable[[" ++ sjoin (cs ", ") t ++ cs "], " ++ s ++ cs "]")) ∧ (l = [] → r = .error ("IndexError", cs "tuple index out of range"))) ∧
    (k ≠ .unpack → (k = .callable → ∃ p q, l = [p, q] ∧ IsParamExpr p) → ∀ w, (∀ s, n = some s → w = .ok (cs "typing." ++ cs s)) → (n = none → w = typeRepr E o) → After w r fun w =>
      (l = [] → r = .ok (w ++ cs "[()]")) ∧ (l ≠ [] → After (l.mapM (typeRepr E)) r fun t => r = .ok (w ++ cs "[" ++ sjoin (cs ", ") t ++ cs "]")))
end PyLean.CoreLibs.TypingMod
