import PyLean.CoreLibs.InspectMod.CallLaws

/-! `BoundArguments.kwargs` for any `arguments`: a tuple of `*args` that comes after a gap goes into the keywords too. For the outcome of a call this does not happen. -/

namespace PyLean.CoreLibs.InspectMod

open PyLean PyLean.CoreLibs.Cli

section
variable {U : Type}
def ones (l : List (PStr × U)) : List (PStr × Arg U) := l.map fun x => (x.1, .one x.2)
/-- `kwargs`, :2884-2911. -/
def kwargsAll (ar : Args U) : List (Param U) → Bool → List (PStr × Arg U) → List (PStr × Arg U)
  | [], _, kw => kw
  | p :: ps, started, kw =>
    if started = false ∧ p.kind ≠ .varKw ∧ p.kind ≠ .kwOnly then kwargsAll ar ps (!has p.name ar) kw
    else match ar.lookup p.name with
      | none => kwargsAll ar ps true kw
      | some (.dict d) => kwargsAll ar ps true (d.foldl (fun kw x => put x.1 (.one x.2) kw) kw)
      | some a => kwargsAll ar ps true (put p.name a kw)
/-- No tuple is met after the keywords have begun. -/
def Clean (ar : Args U) : List (Param U) → Bool → Prop
  | [], _ => True
  | p :: ps, st => if st = false ∧ p.kind ≠ .varKw ∧ p.kind ≠ .kwOnly then Clean ar ps (!has p.name ar) else (∀ l, ar.lookup p.name ≠ some (.tup l)) ∧ Clean ar ps true
theorem ones_put (n : PStr) (v : U) : ∀ kw : List (PStr × U), put n (.one v) (ones kw) = ones (put n v kw)
  | [] => rfl
  | (m, w) :: kw => by
    have ih := ones_put n v kw
    unfold ones at ih ⊢
    simp only [List.map_cons, put]
    split
    · rfl
    · rw [ih]; rfl
theorem ones_update : ∀ (d kw : List (PStr × U)), d.foldl (fun kw x => put x.1 (.one x.2) kw) (ones kw) = ones (update d kw)
  | [], _ => rfl
  | (n, v) :: d, kw => by
    have ih := ones_update d (put n v kw)
    unfold update at ih ⊢
    rw [List.foldl_cons, List.foldl_cons, ones_put]; exact ih
theorem kwargsAll_eq (ar : Args U) : ∀ (ps : List (Param U)) (st : Bool) (kw : List (PStr × U)), Clean ar ps st → kwargsAll ar ps st (ones kw) = ones (kwargsOf ar ps st kw)
  | [], _, _, _ => rfl
  | p :: ps, st, kw, h => by
    unfold Clean at h; unfold kwargsAll kwargsOf
    split
    · rename_i hc; rw [if_pos hc] at h; exact kwargsAll_eq ar ps _ kw h
    · rename_i hc; rw [if_neg hc] at h
      cases hl : ar.lookup p.name with
      | none => exact kwargsAll_eq ar ps _ kw h.2
      | some a => cases a with
        | one u => dsimp only; rw [ones_put]; exact kwargsAll_eq ar ps _ _ h.2
        | tup l => exact absurd hl (h.1 l)
        | dict d => dsimp only; rw [ones_update]; exact kwargsAll_eq ar ps _ _ h.2

theorem given_lookup : ∀ {es : List (PStr × Slot U)}, (es.map (·.1)).Nodup → ∀ x ∈ es, (given es).lookup x.1 = (match x.2 with | .given a => some a | _ => none)
  | [], _, _, h => by simp at h
  | (m, s) :: es, hn, x, h => by
    have hn2 := List.nodup_cons.1 (by simpa using hn : (m :: es.map (·.1)).Nodup)
    rcases List.mem_cons.1 h with rfl | h
    · cases s with
      | given a => simp [given]
      | dflt a => exact lookup_none.2 fun h => hn2.1 (given_keys h)
      | open_ => exact lookup_none.2 fun h => hn2.1 (given_keys h)
    · have ih := given_lookup hn2.2 x h
      have e : (x.1 == m) = false := by simp only [beq_eq_false_iff_ne]; exact fun e => hn2.1 (e ▸ List.mem_map.2 ⟨x, h, rfl⟩)
      cases s with
      | given a => rw [given, List.lookup_cons, e]; exact ih
      | dflt a => exact ih
      | open_ => exact ih
theorem values_lookup : ∀ {es : List (PStr × Slot U)}, (es.map (·.1)).Nodup → ∀ x ∈ es, (values es).lookup x.1 = (match x.2 with | .given a => some a | .dflt a => some a | .open_ => none)
  | [], _, _, h => by simp at h
  | (m, s) :: es, hn, x, h => by
    have hn2 := List.nodup_cons.1 (by simpa using hn : (m :: es.map (·.1)).Nodup)
    rcases List.mem_cons.1 h with rfl | h
    · cases s with
      | given a => simp [values]
      | dflt a => simp [values]
      | open_ => exact lookup_none.2 fun h => hn2.1 (values_keys h)
    · have ih := values_lookup hn2.2 x h
      have e : (x.1 == m) = false := by simp only [beq_eq_false_iff_ne]; exact fun e => hn2.1 (e ▸ List.mem_map.2 ⟨x, h, rfl⟩)
      cases s with
      | given a => rw [values, List.lookup_cons, e]; exact ih
      | dflt a => rw [values, List.lookup_cons, e]; exact ih
      | open_ => exact ih

theorem clean_given {ar : Args U} {ex : List (PStr × U)} : ∀ (ps : List (Param U)) (es : List (PStr × Slot U)) (op st : Bool), Fit ex op ps es →
    (∀ x ∈ es, ar.lookup x.1 = (match x.2 with | .given a => some a | _ => none)) → (op = true → st = false) → Clean ar ps st
  | [], _, _, _, _, _, _ => trivial
  | _ :: _, [], _, _, h, _, _ => h.elim
  | p :: ps, (n, s) :: es, op, st, hff, hl, ho => by
    obtain ⟨hn, hs, hf⟩ := hff
    subst hn
    have h0 := hl _ (List.mem_cons_self ..)
    dsimp only at h0
    have ih := fun st h => clean_given (ar := ar) ps es (nxt op p s) st hf (fun x hx => hl x (List.mem_cons_of_mem _ hx)) h
    unfold Clean
    split
    · refine ih _ fun h => ?_
      unfold nxt at h
      cases s <;> simp [Slot.isGiven] at h
      simp [has, h0]
    · rename_i hc
      refine ⟨fun l h => ?_, ih _ fun h => ?_⟩
      · rw [h0] at h
        cases k : p.kind <;> rw [k] at hs <;> dsimp only at hs
        · rcases hs with ⟨v, rfl, _⟩ | ⟨d, rfl, _⟩ <;> simp at h
        · rcases hs with ⟨v, rfl⟩ | ⟨d, rfl, _⟩ <;> simp at h
        · rcases hs with ⟨v, l, rfl, h9⟩ | rfl
          · exact hc ⟨ho h9, by simp [k], by simp [k]⟩
          · simp at h
        · rcases hs with ⟨v, rfl⟩ | ⟨d, rfl, _⟩ <;> simp at h
        · rcases hs with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp at h
      · unfold nxt at h
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
        exact absurd ⟨ho h.1.1, by rcases h.1.2 with h | h <;> simp [h], by rcases h.1.2 with h | h <;> simp [h]⟩ hc
theorem clean_values {ar : Args U} {ex : List (PStr × U)} : ∀ (ps : List (Param U)) (es : List (PStr × Slot U)) (op st : Bool), Valid ps → Fit ex op ps es →
    (∀ x ∈ es, ar.lookup x.1 = (match x.2 with | .given a => some a | .dflt a => some a | .open_ => none)) → (st = true → ∀ q ∈ ps, q.kind = .kwOnly ∨ q.kind = .varKw) → Clean ar ps st
  | [], _, _, _, _, _, _, _ => trivial
  | _ :: _, [], _, _, _, h, _, _ => h.elim
  | p :: ps, (n, s) :: es, op, st, hv, hff, hl, ho => by
    obtain ⟨hn, hs, hf⟩ := hff
    subst hn
    have h0 := hl _ (List.mem_cons_self ..)
    dsimp only at h0
    have ih := fun st h => clean_values (ar := ar) ps es (nxt op p s) st (valid_tail hv) hf (fun x hx => hl x (List.mem_cons_of_mem _ hx)) h
    unfold Clean
    split
    · refine ih _ fun h => ?_
      have : has p.name ar = true := by
        unfold has; rw [h0]
        cases k : p.kind <;> rw [k] at hs <;> dsimp only at hs
        · rcases hs with ⟨v, rfl, _⟩ | ⟨d, rfl, _⟩ <;> rfl
        · rcases hs with ⟨v, rfl⟩ | ⟨d, rfl, _⟩ <;> rfl
        · rcases hs with ⟨v, l, rfl, h⟩ | rfl <;> rfl
        · rcases hs with ⟨v, rfl⟩ | ⟨d, rfl, _⟩ <;> rfl
        · rcases hs with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
      rw [this] at h; simp at h
    · rename_i hc
      have hk : p.kind = .kwOnly ∨ p.kind = .varKw := by
        cases st with
        | true => exact ho rfl p (List.mem_cons_self ..)
        | false => cases k : p.kind <;> simp [k] at hc ⊢
      refine ⟨fun l h => ?_, ih _ fun _ q hq => ?_⟩
      · rw [h0] at h
        rcases hk with k | k <;> rw [k] at hs <;> dsimp only at hs
        · rcases hs with ⟨v, rfl⟩ | ⟨d, rfl, _⟩ <;> simp at h
        · rcases hs with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp at h
      · have := ((List.pairwise_cons.1 hv.sorted).1 q hq).1
        rcases hk with k | k <;> cases k' : q.kind <;> simp [k, k', Kind.num] at this ⊢

/-- The keywords of the arguments that a call gives, before and after `apply_defaults`. -/
theorem kwargs_given {ps : List (Param U)} {args : List U} {kw : List (PStr × U)} {es : List (PStr × Slot U)} (hv : Valid ps) (hk : (kw.map (·.1)).Nodup) (h : call false ps args kw = some es) :
    kwargsAll (given es) ps false [] = ones (kwargsOf (given es) ps false []) ∧ kwargsAll (values es) ps false [] = ones (kwargsOf (values es) ps false []) := by
  obtain ⟨hf, _⟩ := call_data hk h
  have hn : (es.map (·.1)).Nodup := by rw [fit_names ps es true hf]; exact hv.names
  exact ⟨kwargsAll_eq _ ps false [] (clean_given ps es true false hf (given_lookup hn) fun _ => rfl), kwargsAll_eq _ ps false [] (clean_values ps es true false hv hf (values_lookup hn) (by simp))⟩
end
end PyLean.CoreLibs.InspectMod
