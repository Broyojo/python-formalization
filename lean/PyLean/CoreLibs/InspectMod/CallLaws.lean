import PyLean.CoreLibs.InspectMod.BindLaws

/-! `BoundArguments.args`, `kwargs` and `apply_defaults`: the call they make is the one that was bound. -/

namespace PyLean.CoreLibs.InspectMod

open PyLean PyLean.CoreLibs.Cli

section
variable {U : Type}

def Slot.isGiven : Slot U → Bool | .given _ => true | _ => false
/-- The value of a plain parameter that the call gave. -/
def Slot.val : Slot U → Option U | .given (.one v) => some v | _ => none
/-- Every positional parameter so far got a value from the call. -/
def nxt (op : Bool) (p : Param U) (s : Slot U) : Bool := op && (decide (p.kind = .posOnly) || decide (p.kind = .posKw)) && s.isGiven

/-- What a call can give to the parameters. -/
def Fit (ex : List (PStr × U)) : Bool → List (Param U) → List (PStr × Slot U) → Prop
  | _, [], [] => True
  | _, [], _ :: _ => False
  | _, _ :: _, [] => False
  | op, p :: ps, (n, s) :: es => n = p.name ∧ (match p.kind with
      | .posOnly => (∃ v, s = .given (.one v) ∧ op = true) ∨ ∃ d, s = .dflt (.one d) ∧ p.dflt = some d
      | .posKw | .kwOnly => (∃ v, s = .given (.one v)) ∨ ∃ d, s = .dflt (.one d) ∧ p.dflt = some d
      | .varPos => (∃ a as, s = .given (.tup (a :: as)) ∧ op = true) ∨ s = .dflt (.tup [])
      | .varKw => (s = .given (.dict ex) ∧ ex ≠ []) ∨ s = .dflt (.dict []) ∧ ex = []) ∧ Fit ex (nxt op p s) ps es

theorem unfilled_false {p : Param U} {s : Slot U} (h : unfilled false p = some s) : ∃ d, s = .dflt (.one d) ∧ p.dflt = some d := by
  unfold unfilled at h
  cases hd : p.dflt with
  | none => rw [hd] at h; simp at h
  | some d => rw [hd] at h; simp at h; exact ⟨d, h.symm, rfl⟩
theorem byKw_false {kw : List (PStr × U)} {p : Param U} {s : Slot U} (h : byKw false kw p = some s) : (∃ v, s = .given (.one v)) ∨ ∃ d, s = .dflt (.one d) ∧ p.dflt = some d := by
  unfold byKw at h
  split at h
  · rename_i v _; simp at h; exact .inl ⟨v, h.symm⟩
  · exact .inr (unfilled_false h)
theorem map_some {α β : Type} {f : α → β} {o : Option α} {b : β} (h : o.map f = some b) : ∃ a, o = some a ∧ f a = b := by simpa using h

theorem slots_fit (kw ex : List (PStr × U)) : ∀ (ps : List (Param U)) (as : List U) (es : List (PStr × Slot U)) (op : Bool), (as ≠ [] → op = true) → slots false kw ex ps as = some es →
    Fit ex op ps es
  | [], [], es, _, _, h => by unfold slots at h; simp at h; subst h; trivial
  | [], _ :: _, _, _, _, h => by unfold slots at h; simp at h
  | p :: ps, as, es, op, ho, h => by
    unfold slots at h
    cases hk : p.kind with
    | varPos =>
      rw [hk] at h
      obtain ⟨es, h1, rfl⟩ := map_some h
      have ih := slots_fit kw ex ps [] es (nxt op p (if as.isEmpty then Slot.dflt (.tup []) else Slot.given (.tup as))) (by simp) h1
      refine ⟨rfl, ?_, ih⟩
      rw [hk]; cases as with
      | nil => exact .inr rfl
      | cons a as => exact .inl ⟨a, as, rfl, ho (by simp)⟩
    | varKw =>
      rw [hk] at h
      cases as with
      | cons a as => simp at h
      | nil =>
        obtain ⟨es, h1, rfl⟩ := map_some h
        refine ⟨rfl, ?_, slots_fit kw ex ps [] es _ (by simp) h1⟩
        rw [hk]; cases ex with
        | nil => exact .inr ⟨rfl, rfl⟩
        | cons a as => exact .inl ⟨rfl, by simp⟩
    | kwOnly =>
      rw [hk] at h
      cases as with
      | cons a as => simp at h
      | nil =>
        obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨es, h1, rfl⟩ := map_some h
        refine ⟨rfl, ?_, slots_fit kw ex ps [] es _ (by simp) h1⟩
        rw [hk]; exact byKw_false hs
    | posKw =>
      rw [hk] at h
      cases as with
      | cons a as =>
        dsimp only at h
        split at h
        · simp at h
        · obtain ⟨es, h1, rfl⟩ := map_some h
          refine ⟨rfl, ?_, slots_fit kw ex ps as es _ (fun _ => by simp [nxt, hk, ho, Slot.isGiven]) h1⟩
          rw [hk]; exact .inl ⟨a, rfl⟩
      | nil =>
        obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨es, h1, rfl⟩ := map_some h
        refine ⟨rfl, ?_, slots_fit kw ex ps [] es _ (by simp) h1⟩
        rw [hk]; exact byKw_false hs
    | posOnly =>
      rw [hk] at h
      cases as with
      | cons a as =>
        obtain ⟨es, h1, rfl⟩ := map_some h
        refine ⟨rfl, ?_, slots_fit kw ex ps as es _ (fun _ => by simp [nxt, hk, ho, Slot.isGiven]) h1⟩
        rw [hk]; exact .inl ⟨a, rfl, ho (by simp)⟩
      | nil =>
        obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨es, h1, rfl⟩ := map_some h
        refine ⟨rfl, ?_, slots_fit kw ex ps [] es _ (by simp) h1⟩
        rw [hk]; exact .inr (unfilled_false hs)

/-- `ar` holds what the call gave; the empty tuple or dict of a variadic parameter may be there or not. -/
def Holds (ar : Args U) : List (Param U) → List (PStr × Slot U) → Prop
  | p :: ps, (_, s) :: es => (match s with
      | .given a => ar.lookup p.name = some a
      | .dflt (.tup []) => ar.lookup p.name = none ∨ ar.lookup p.name = some (.tup [])
      | .dflt (.dict []) => ar.lookup p.name = none ∨ ar.lookup p.name = some (.dict [])
      | _ => ar.lookup p.name = none) ∧ Holds ar ps es
  | _, _ => True

/-- The keywords have the values of the parameters that are not in `args`, and no others. -/
def Named (kw : List (PStr × U)) : Bool → List (Param U) → List (PStr × Slot U) → Prop
  | op, p :: ps, (_, s) :: es => (match p.kind with
      | .posKw => kw.lookup p.name = if op then none else s.val
      | .kwOnly => kw.lookup p.name = s.val
      | _ => True) ∧ Named kw (nxt op p s) ps es
  | _, _, _ => True

theorem slots_named {kw ex : List (PStr × U)} : ∀ (ps : List (Param U)) (es : List (PStr × Slot U)), Fit ex false ps es → Named kw false ps es → slots false kw ex ps [] = some es
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => h.elim
  | _ :: _, [], h, _ => h.elim
  | p :: ps, (n, s) :: es, ⟨hn, hs, hf⟩, ⟨hk, hr⟩ => by
    subst hn
    have hx : nxt false p s = false := by simp [nxt]
    rw [hx] at hf hr
    have ih := slots_named ps es hf hr
    unfold slots
    cases k : p.kind <;> rw [k] at hs hk <;> dsimp only at hs hk ⊢
    · rcases hs with ⟨v, _, h⟩ | ⟨d, rfl, hd⟩
      · simp at h
      · unfold unfilled; rw [hd]; simp [ih]
    · unfold byKw; rw [hk]
      rcases hs with ⟨v, rfl⟩ | ⟨d, rfl, hd⟩
      · simp [Slot.val, ih]
      · unfold unfilled; rw [hd]; simp [Slot.val, ih]
    · rcases hs with ⟨a, as, _, h⟩ | rfl
      · simp at h
      · simp [ih]
    · unfold byKw; rw [hk]
      rcases hs with ⟨v, rfl⟩ | ⟨d, rfl, hd⟩
      · simp [Slot.val, ih]
      · unfold unfilled; rw [hd]; simp [Slot.val, ih]
    · rcases hs with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · cases ex with
        | nil => simp at h
        | cons => simp [ih]
      · subst h; simp [ih]

theorem kinds_after {p : Param U} {ps : List (Param U)} (h : Valid (p :: ps)) (hk : p.kind ≠ .posOnly ∧ p.kind ≠ .posKw) : ∀ q ∈ ps, q.kind = .kwOnly ∨ q.kind = .varKw := by
  intro q hq
  have := (List.pairwise_cons.1 h.1).1 q hq
  cases hp : p.kind <;> cases hq : q.kind <;> simp [hp, hq, Kind.num] at this hk ⊢
theorem argsOf_kw (ar : Args U) : ∀ (ps : List (Param U)), (∀ q ∈ ps, q.kind = .kwOnly ∨ q.kind = .varKw) → argsOf ar ps = []
  | [], _ => rfl
  | p :: ps, h => by unfold argsOf; rw [if_pos (h p (List.mem_cons_self ..)).symm]

theorem slots_args {kw ex : List (PStr × U)} {ar : Args U} : ∀ (ps : List (Param U)) (es : List (PStr × Slot U)), Valid ps → Fit ex true ps es → Holds ar ps es → Named kw true ps es →
    slots false kw ex ps (argsOf ar ps) = some es
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, h, _, _ => h.elim
  | _ :: _, [], _, h, _, _ => h.elim
  | p :: ps, (n, s) :: es, hv, hff, ⟨ha, hr'⟩, hnn => by
    obtain ⟨hn, hs, hf⟩ := hff
    obtain ⟨hk, hr⟩ := hnn
    subst hn
    have stop : nxt true p s = false → argsOf ar (p :: ps) = [] → slots false kw ex (p :: ps) [] = some ((p.name, s) :: es) → slots false kw ex (p :: ps) (argsOf ar (p :: ps)) = some ((p.name, s) :: es) :=
      fun _ h1 h2 => by rw [h1]; exact h2
    cases k : p.kind <;> rw [k] at hs hk <;> dsimp only at hs hk
    · rcases hs with ⟨v, rfl, _⟩ | ⟨d, rfl, hd⟩
      · have hx : nxt true p (.given (.one v)) = true := by simp [nxt, k, Slot.isGiven]
        rw [hx] at hf hr
        have ih := slots_args ps es (valid_tail hv) hf hr' hr
        unfold argsOf slots; simp [k, ha, ih]
      · have hx : nxt true p (.dflt (.one d)) = false := by simp [nxt, Slot.isGiven]
        rw [hx] at hf hr
        have ih := slots_named ps es hf hr
        unfold argsOf slots unfilled; simp [k, ha, hd, ih]
    · rcases hs with ⟨v, rfl⟩ | ⟨d, rfl, hd⟩
      · have hx : nxt true p (.given (.one v)) = true := by simp [nxt, k, Slot.isGiven]
        rw [hx] at hf hr
        have ih := slots_args ps es (valid_tail hv) hf hr' hr
        rw [if_pos rfl] at hk; unfold argsOf slots; simp only [k, ha, has, hk]; simp [ih]
      · have hx : nxt true p (.dflt (.one d)) = false := by simp [nxt, Slot.isGiven]
        rw [hx] at hf hr
        have ih := slots_named ps es hf hr
        rw [if_pos rfl] at hk; unfold argsOf slots byKw unfilled; simp only [k, ha, hd, hk]; simp [ih]
    · have hx : nxt true p s = false := by simp [nxt, k]
      rw [hx] at hf hr
      have ih := slots_named ps es hf hr
      have e := argsOf_kw ar ps (kinds_after hv (by simp [k]))
      rcases hs with ⟨a, as, rfl, _⟩ | rfl
      · unfold argsOf slots; simp [k, ha, ih, e]
      · rcases ha with ha | ha <;> · unfold argsOf slots; simp [k, ha, ih, e]
    · have hx : nxt true p s = false := by simp [nxt, k]
      rw [hx] at hf hr
      have ih := slots_named ps es hf hr
      unfold argsOf slots byKw
      rcases hs with ⟨v, rfl⟩ | ⟨d, rfl, hd⟩
      · simp [k, hk, Slot.val, ih]
      · unfold unfilled; simp [k, hk, hd, Slot.val, ih]
    · have hx : nxt true p s = false := by simp [nxt, k]
      rw [hx] at hf hr
      have ih := slots_named ps es hf hr
      unfold argsOf slots
      rcases hs with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · cases ex with
        | nil => simp at h
        | cons => simp [k, ih]
      · subst h; simp [k, ih]

/-- The keywords that `kwargs` gives. -/
def toKw (ex : List (PStr × U)) : Bool → List (Param U) → List (PStr × Slot U) → List (PStr × U)
  | op, p :: ps, (_, s) :: es => (match p.kind with
      | .posKw => if op then [] else (s.val.map fun v => (p.name, v)).toList
      | .kwOnly => (s.val.map fun v => (p.name, v)).toList
      | .varKw => ex
      | _ => []) ++ toKw ex (nxt op p s) ps es
  | _, _, _ => []

theorem toKw_keys {ex : List (PStr × U)} {n : PStr} : ∀ (op : Bool) (ps : List (Param U)) (es : List (PStr × Slot U)), n ∈ (toKw ex op ps es).map (·.1) → n ∈ reach ps ∨ n ∈ ex.map (·.1)
  | _, [], _, h => by simp [toKw] at h
  | _, _ :: _, [], h => by simp [toKw] at h
  | op, p :: ps, (_, s) :: es, h => by
    unfold toKw at h
    rw [List.map_append, List.mem_append] at h
    have hm : n ∈ reach ps → n ∈ reach (p :: ps) := fun h => by
      by_cases hk : p.kind = .posKw ∨ p.kind = .kwOnly
      · rw [reach_yes ps hk]; exact List.mem_cons_of_mem _ h
      · rw [reach_no ps hk]; exact h
    rcases h with h | h
    · cases k : p.kind <;> rw [k] at h <;> dsimp only at h
      · simp at h
      · left; rw [reach_yes ps (.inl k)]
        cases op <;> cases hs : s.val <;> simp [hs] at h; simp [h]
      · simp at h
      · left; rw [reach_yes ps (.inr k)]
        cases hs : s.val <;> simp [hs] at h; simp [h]
      · exact .inr h
    · exact (toKw_keys _ ps es h).imp hm id

theorem lookup_append {A : Type} {k : PStr} {d e : List (PStr × A)} (h : k ∉ d.map (·.1)) : (d ++ e).lookup k = e.lookup k := by
  rw [List.lookup_append, lookup_none.2 h]; rfl

theorem toKw_named {ex : List (PStr × U)} : ∀ (ps : List (Param U)) (es : List (PStr × Slot U)) (op : Bool) (pre : List (PStr × U)), Valid ps → (∀ n ∈ reach ps, n ∉ ex.map (·.1)) →
    (∀ n ∈ ps.map (·.name), n ∉ pre.map (·.1)) → Named (pre ++ toKw ex op ps es) op ps es
  | [], _, _, _, _, _, _ => by simp [Named]
  | _ :: _, [], _, _, _, _, _ => by simp [Named]
  | p :: ps, (_, s) :: es, op, pre, hv, hx, hp => by
    have hx' : ∀ n ∈ reach ps, n ∉ ex.map (·.1) := fun n h => hx n (by
      by_cases hk : p.kind = .posKw ∨ p.kind = .kwOnly
      · rw [reach_yes ps hk]; exact List.mem_cons_of_mem _ h
      · rw [reach_no ps hk]; exact h)
    have hnp := hp p.name (List.mem_cons_self ..)
    have hp' : ∀ n ∈ ps.map (·.name), n ∉ pre.map (·.1) := fun n h => hp n (List.mem_cons_of_mem _ h)
    have fresh : ∀ op, p.kind = .posKw ∨ p.kind = .kwOnly → p.name ∉ (toKw ex op ps es).map (·.1) := fun op hk h => by
      rcases toKw_keys _ ps es h with h | h
      · exact valid_name hv (reach_sub h)
      · exact hx _ (by rw [reach_yes ps hk]; exact List.mem_cons_self ..) h
    have ih := fun pre h => toKw_named ps es (nxt op p s) pre (valid_tail hv) hx' h
    have one : ∀ v : U, ∀ n ∈ ps.map (·.name), n ∉ (pre ++ [(p.name, v)]).map (·.1) := fun v n h => by
      simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton, not_or]
      exact ⟨hp' n h, fun e => valid_name hv (e ▸ h)⟩
    unfold Named toKw
    cases k : p.kind <;> dsimp only
    · exact ⟨trivial, by simpa using ih pre hp'⟩
    · have hf := fresh (nxt op p s) (.inl k)
      cases op with
      | true => exact ⟨by simp [lookup_append hnp, lookup_none.2 hf], by simpa using ih pre hp'⟩
      | false =>
        cases hs : s.val with
        | none => exact ⟨by simp [lookup_append hnp, lookup_none.2 hf], by simpa using ih pre hp'⟩
        | some v => exact ⟨by simp [lookup_append hnp], by simpa using ih _ (one v)⟩
    · exact ⟨trivial, by simpa using ih pre hp'⟩
    · have hf := fresh (nxt op p s) (.inr k)
      cases hs : s.val with
      | none => exact ⟨by simp [lookup_append hnp, lookup_none.2 hf], by simpa using ih pre hp'⟩
      | some v => exact ⟨by simp [lookup_append hnp], by simpa using ih _ (one v)⟩
    · obtain rfl := varKw_last hv k
      exact ⟨trivial, by simp [Named]⟩

theorem update_new : ∀ (d kw : List (PStr × U)), (d.map (·.1)).Nodup → (∀ n ∈ d.map (·.1), n ∉ kw.map (·.1)) → update d kw = kw ++ d
  | [], kw, _, _ => by simp [update]
  | (n, v) :: d, kw, h, h' => by
    have h1 := h' n (by simp)
    simp only [List.map_cons, List.nodup_cons] at h
    have := update_new d (kw ++ [(n, v)]) h.2 (fun m hm => by
      simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton, not_or]
      exact ⟨h' m (by simp only [List.map_cons]; exact List.mem_cons_of_mem _ hm), fun e => h.1 (e ▸ hm)⟩)
    unfold update at this ⊢
    rw [List.foldl_cons, put_new h1, this]; simp

theorem kwargs_eq {ex : List (PStr × U)} {ar : Args U} (hex : (ex.map (·.1)).Nodup) : ∀ (ps : List (Param U)) (es : List (PStr × Slot U)) (op st : Bool) (pre : List (PStr × U)),
    Valid ps → Fit ex op ps es → Holds ar ps es → (∀ n ∈ ps.map (·.name), n ∉ pre.map (·.1)) → (∀ n ∈ ex.map (·.1), n ∉ pre.map (·.1)) → (∀ n ∈ reach ps, n ∉ ex.map (·.1)) →
    (op = true → st = false) → (op = false → st = true ∨ ∀ q ∈ ps, q.kind = .kwOnly ∨ q.kind = .varKw) → kwargsOf ar ps st pre = pre ++ toKw ex op ps es
  | [], [], _, _, _, _, _, _, _, _, _, _, _ => by simp [kwargsOf, toKw]
  | [], _ :: _, _, _, _, _, h, _, _, _, _, _, _ => h.elim
  | _ :: _, [], _, _, _, _, h, _, _, _, _, _, _ => h.elim
  | p :: ps, (n, s) :: es, op, st, pre, hv, hff, ⟨ha, hh⟩, hp, he, hx, h1, h2 => by
    obtain ⟨hn, hs, hf⟩ := hff
    subst hn
    have hnp := hp p.name (List.mem_cons_self ..)
    have hp' : ∀ n ∈ ps.map (·.name), n ∉ pre.map (·.1) := fun n h => hp n (List.mem_cons_of_mem _ h)
    have hx' : ∀ n ∈ reach ps, n ∉ ex.map (·.1) := fun n h => hx n (by
      by_cases hk : p.kind = .posKw ∨ p.kind = .kwOnly
      · rw [reach_yes ps hk]; exact List.mem_cons_of_mem _ h
      · rw [reach_no ps hk]; exact h)
    have ih := fun st' pre' a b c d => kwargs_eq hex ps es (nxt op p s) st' pre' (valid_tail hv) hf hh a b hx' c d
    have one : ∀ v : U, ∀ n ∈ ps.map (·.name), n ∉ (pre ++ [(p.name, v)]).map (·.1) := fun v n h => by
      simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton, not_or]
      exact ⟨hp' n h, fun e => valid_name hv (e ▸ h)⟩
    have one' : p.kind = .posKw ∨ p.kind = .kwOnly → ∀ v : U, ∀ n ∈ ex.map (·.1), n ∉ (pre ++ [(p.name, v)]).map (·.1) := fun hk v n h => by
      simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton, not_or]
      exact ⟨he n h, fun e => hx p.name (by rw [reach_yes ps hk]; exact List.mem_cons_self ..) (e ▸ h)⟩
    -- A plain parameter whose value goes to the keywords.
    have named : (p.kind = .posKw ∨ p.kind = .kwOnly) → nxt op p s = false → (st = true ∨ p.kind = .kwOnly) → ((∃ v, s = .given (.one v)) ∨ ∃ d, s = .dflt (.one d) ∧ p.dflt = some d) →
        kwargsOf ar (p :: ps) st pre = pre ++ ((s.val.map fun v => (p.name, v)).toList ++ toKw ex (nxt op p s) ps es) := by
      intro hk hnx hst hs
      have hc : ¬ (st = false ∧ p.kind ≠ .varKw ∧ p.kind ≠ .kwOnly) := by rcases hst with h | h <;> simp [h]
      unfold kwargsOf; rw [if_neg hc]
      rcases hs with ⟨v, rfl⟩ | ⟨d, rfl, _⟩
      · dsimp only at ha
        rw [ha]; dsimp only
        rw [put_new hnp, ih true _ (one v) (one' hk v) (by simp [hnx]) (by simp)]; simp [Slot.val]
      · dsimp only at ha
        rw [ha]; dsimp only
        rw [ih true pre hp' he (by simp [hnx]) (by simp)]; simp [Slot.val]
    have posit : p.kind ≠ .varKw → p.kind ≠ .kwOnly → st = false → kwargsOf ar (p :: ps) st pre = kwargsOf ar ps (!has p.name ar) pre := by
      intro a b c; conv => lhs; unfold kwargsOf
      rw [if_pos ⟨c, a, b⟩]
    unfold toKw
    cases k : p.kind <;> rw [k] at hs <;> dsimp only at hs ⊢
    · -- positional-only
      cases op with
      | true =>
        rw [posit (by simp [k]) (by simp [k]) (h1 rfl)]
        rcases hs with ⟨v, rfl, _⟩ | ⟨d, rfl, _⟩ <;> dsimp only at ha
        · rw [ih _ pre hp' he (by simp [has, ha]) (by simp [nxt, k, Slot.isGiven])]; simp
        · rw [ih _ pre hp' he (by simp [nxt, Slot.isGiven]) (by simp [has, ha])]; simp
      | false =>
        rcases h2 rfl with h | h
        · rcases hs with ⟨v, _, h⟩ | ⟨d, rfl, _⟩
          · simp at h
          · dsimp only at ha
            unfold kwargsOf; rw [if_neg (by simp [h]), ha]; dsimp only
            rw [ih true pre hp' he (by simp [nxt]) (by simp)]; simp
        · have := h p (List.mem_cons_self ..); simp [k] at this
    · cases op with
      | true =>
        rw [posit (by simp [k]) (by simp [k]) (h1 rfl)]
        rcases hs with ⟨v, rfl⟩ | ⟨d, rfl, _⟩ <;> dsimp only at ha
        · rw [ih _ pre hp' he (by simp [has, ha]) (by simp [nxt, k, Slot.isGiven])]; simp
        · rw [ih _ pre hp' he (by simp [nxt, Slot.isGiven]) (by simp [has, ha])]; simp
      | false =>
        rcases h2 rfl with h | h
        · rw [named (.inl k) (by simp [nxt]) (.inl h) hs]; simp
        · have := h p (List.mem_cons_self ..); simp [k] at this
    · have hnx : nxt op p s = false := by simp [nxt, k]
      have hq := kinds_after hv (by simp [k])
      cases hst : st with
      | false =>
        rw [← hst, posit (by simp [k]) (by simp [k]) hst, ih _ pre hp' he (by simp [hnx]) (fun _ => .inr hq)]; simp
      | true =>
        unfold kwargsOf; rw [if_neg (by simp)]
        have : (match ar.lookup p.name with
            | some (.dict d) => kwargsOf ar ps true (update d pre)
            | some (.one u) => kwargsOf ar ps true (put p.name u pre)
            | _ => kwargsOf ar ps true pre) = kwargsOf ar ps true pre := by
          rcases hs with ⟨a, as, rfl, _⟩ | rfl
          · dsimp only at ha; rw [ha]
          · rcases ha with ha | ha <;> rw [ha]
        refine this.trans ?_; rw [ih true pre hp' he (by simp [hnx]) (by simp)]; simp
    · rw [named (.inr k) (by simp [nxt, k]) (.inr k) hs]
    · obtain rfl := varKw_last hv k
      have hnil : toKw ex (nxt op p s) [] es = [] := by unfold toKw; rfl
      rw [hnil]
      unfold kwargsOf; rw [if_neg (by simp [k])]
      rcases hs with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
      · dsimp only at ha; rw [ha]; simp [kwargsOf, update_new ex pre hex he]
      · rcases ha with ha | ha <;> · rw [ha]; simp [kwargsOf, update]

theorem extra_toKw {ex : List (PStr × U)} : ∀ (ps : List (Param U)) (es : List (PStr × Slot U)) (op : Bool) (l : List (Param U)), Fit ex op ps es → (∀ n ∈ ex.map (·.1), n ∉ reach l) →
    (∀ n ∈ reach ps, n ∈ reach l) → Valid ps → ((ps.all fun p => p.kind ≠ .varKw) = true → ex = []) → extra l (toKw ex op ps es) = ex
  | [], _, _, _, _, _, _, _, h => by simp [toKw, extra]; exact h (by simp)
  | _ :: _, [], _, _, h, _, _, _, _ => h.elim
  | p :: ps, (_, s) :: es, op, l, hff, h1, h2, hv, h3 => by
    obtain ⟨_, _, hf⟩ := hff
    have h2' : ∀ n ∈ reach ps, n ∈ reach l := fun n h => h2 n (by
      by_cases hk : p.kind = .posKw ∨ p.kind = .kwOnly
      · rw [reach_yes ps hk]; exact List.mem_cons_of_mem _ h
      · rw [reach_no ps hk]; exact h)
    have hsplit : ∀ a b : List (PStr × U), extra l (a ++ b) = extra l a ++ extra l b := fun a b => by simp [extra]
    unfold toKw
    rw [hsplit]
    by_cases k : p.kind = .varKw
    · obtain rfl := varKw_last hv k
      rw [k]; simp only [toKw]
      have : extra l ([] : List (PStr × U)) = [] := rfl
      rw [this, List.append_nil]; unfold extra
      exact List.filter_eq_self.2 fun x hx => by simpa using h1 x.1 (List.mem_map.2 ⟨x, hx, rfl⟩)
    · rw [extra_toKw ps es _ l hf h1 h2' (valid_tail hv) (fun h => h3 (by simp only [List.all_cons, h, Bool.and_true]; simpa using k))]
      have none_ : ∀ v : Option U, (p.kind = .posKw ∨ p.kind = .kwOnly) → extra l (v.map fun v => (p.name, v)).toList = [] := fun v hk => by
        have := h2 p.name (by rw [reach_yes ps hk]; exact List.mem_cons_self ..)
        cases v <;> simp [extra, this]
      cases k' : p.kind <;> dsimp only
      · rfl
      · cases op
        · simp [none_ _ (.inl k')]
        · rfl
      · rfl
      · simp [none_ _ (.inr k')]
      · exact absurd k' k

/-- The call that is made of arguments which hold the outcome of a call has this outcome. -/
theorem call_again {ps : List (Param U)} {ex : List (PStr × U)} {es : List (PStr × Slot U)} {ar : Args U} (hv : Valid ps) (hf : Fit ex true ps es) (hh : Holds ar ps es)
    (hex : (ex.map (·.1)).Nodup) (hx : ∀ n ∈ ex.map (·.1), n ∉ reach ps) (h0 : (ps.all fun p => p.kind ≠ .varKw) = true → ex = []) :
    call false ps (argsOf ar ps) (kwargsOf ar ps false []) = some es := by
  have hx' : ∀ n ∈ reach ps, n ∉ ex.map (·.1) := fun n h h' => hx n h' h
  have e : kwargsOf ar ps false [] = toKw ex true ps es := by
    simpa using kwargs_eq hex ps es true false [] hv hf hh (by simp) (by simp) hx' (fun _ => rfl) (by simp)
  rw [e]; unfold call
  rw [extra_toKw ps es true ps hf hx (fun _ h => h) hv h0]
  rw [if_neg (fun h => h.1 (h0 h.2))]
  exact slots_args ps es hv hf hh (by simpa using toKw_named ps es true [] hv hx' (by simp))

theorem fit_names {ex : List (PStr × U)} : ∀ (ps : List (Param U)) (es : List (PStr × Slot U)) (op : Bool), Fit ex op ps es → es.map (·.1) = ps.map (·.name)
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h => h.elim
  | p :: ps, (n, s) :: es, op, hff => by
    obtain ⟨h, _, hf⟩ := hff
    simp [h, fit_names ps es _ hf]
theorem given_keys {n : PStr} : ∀ {es : List (PStr × Slot U)}, n ∈ (given es).map (·.1) → n ∈ es.map (·.1)
  | [], h => h
  | (m, .given a) :: es, h => by simp only [given, List.map_cons, List.mem_cons] at h ⊢; exact h.imp id given_keys
  | (m, .dflt a) :: es, h => by simp only [given] at h; exact List.mem_cons_of_mem _ (given_keys h)
  | (m, .open_) :: es, h => by simp only [given] at h; exact List.mem_cons_of_mem _ (given_keys h)
theorem values_keys {n : PStr} : ∀ {es : List (PStr × Slot U)}, n ∈ (values es).map (·.1) → n ∈ es.map (·.1)
  | [], h => h
  | (m, .given a) :: es, h => by simp only [values, List.map_cons, List.mem_cons] at h ⊢; exact h.imp id values_keys
  | (m, .dflt a) :: es, h => by simp only [values, List.map_cons, List.mem_cons] at h ⊢; exact h.imp id values_keys
  | (m, .open_) :: es, h => by simp only [values] at h; exact List.mem_cons_of_mem _ (values_keys h)

/-- Values for the defaults too. -/
def Slot.full : Slot U → Slot U | .dflt (.one d) => .given (.one d) | s => s
def full (es : List (PStr × Slot U)) : List (PStr × Slot U) := es.map fun x => (x.1, x.2.full)
theorem values_full : ∀ es : List (PStr × Slot U), values (full es) = values es
  | [] => rfl
  | (n, s) :: es => by
    have ih := values_full es
    show values ((n, s.full) :: full es) = _
    rcases s with a | (d | l | d) | _ <;> simp only [Slot.full, values, ih]

theorem holds_given {ex : List (PStr × U)} {ar : Args U} : ∀ (ps : List (Param U)) (es : List (PStr × Slot U)) (op : Bool) (pre : Args U), Valid ps → Fit ex op ps es →
    ar = pre ++ given es → (∀ n ∈ ps.map (·.name), n ∉ pre.map (·.1)) → Holds ar ps es
  | [], _, _, _, _, _, _, _ => by simp [Holds]
  | _ :: _, [], _, _, _, h, _, _ => h.elim
  | p :: ps, (n, s) :: es, op, pre, hv, hff, ha, hp => by
    have hns := fit_names _ _ _ hff
    obtain ⟨hn, hs, hf⟩ := hff
    subst hn
    have hnp := hp p.name (List.mem_cons_self ..)
    have hp' : ∀ n ∈ ps.map (·.name), n ∉ pre.map (·.1) := fun n h => hp n (List.mem_cons_of_mem _ h)
    have hfresh : p.name ∉ (given es).map (·.1) := fun h => valid_name hv (by have := given_keys h; rwa [fit_names _ _ _ hf] at this)
    have gone : given ((p.name, s) :: es) = given es → ar.lookup p.name = none ∧ Holds ar ps es := fun h => by
      rw [h] at ha
      exact ⟨by rw [ha, lookup_append hnp, lookup_none.2 hfresh], holds_given ps es _ pre (valid_tail hv) hf ha hp'⟩
    rcases s with a | a | _
    · refine ⟨by rw [ha, lookup_append hnp]; simp [given], holds_given ps es _ (pre ++ [(p.name, a)]) (valid_tail hv) hf (by rw [ha]; simp [given]) fun n h => ?_⟩
      simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton, not_or]
      exact ⟨hp' n h, fun e => valid_name hv (e ▸ h)⟩
    · obtain ⟨g1, g2⟩ := gone rfl
      refine ⟨?_, g2⟩
      rcases a with d | (_ | ⟨x, l⟩) | (_ | ⟨x, l⟩) <;> simp [g1]
    · obtain ⟨g1, g2⟩ := gone rfl
      exact ⟨g1, g2⟩

theorem holds_values {ex : List (PStr × U)} {ar : Args U} : ∀ (ps : List (Param U)) (es : List (PStr × Slot U)) (op : Bool) (pre : Args U), Valid ps → Fit ex op ps es →
    ar = pre ++ values es → (∀ n ∈ ps.map (·.name), n ∉ pre.map (·.1)) → Holds ar ps (full es)
  | [], _, _, _, _, _, _, _ => by simp [Holds]
  | _ :: _, [], _, _, _, h, _, _ => h.elim
  | p :: ps, (n, s) :: es, op, pre, hv, hff, ha, hp => by
    obtain ⟨hn, hs, hf⟩ := hff
    subst hn
    have hnp := hp p.name (List.mem_cons_self ..)
    have next : ∀ a, values ((p.name, s) :: es) = (p.name, a) :: values es → ar.lookup p.name = some a ∧ Holds ar ps (full es) := fun a h => by
      rw [h] at ha
      refine ⟨by rw [ha, lookup_append hnp]; simp, holds_values ps es _ (pre ++ [(p.name, a)]) (valid_tail hv) hf (by rw [ha]; simp) fun n h => ?_⟩
      simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton, not_or]
      exact ⟨hp n (List.mem_cons_of_mem _ h), fun e => valid_name hv (e ▸ h)⟩
    unfold full
    rw [List.map_cons]
    unfold Holds
    cases k : p.kind <;> rw [k] at hs <;> dsimp only at hs
    · rcases hs with ⟨v, rfl, _⟩ | ⟨d, rfl, _⟩ <;> exact next _ rfl
    · rcases hs with ⟨v, rfl⟩ | ⟨d, rfl, _⟩ <;> exact next _ rfl
    · rcases hs with ⟨v, l, rfl, _⟩ | rfl
      · exact next _ rfl
      · exact ⟨.inr (next _ rfl).1, (next _ rfl).2⟩
    · rcases hs with ⟨v, rfl⟩ | ⟨d, rfl, _⟩ <;> exact next _ rfl
    · rcases hs with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact next _ rfl
      · exact ⟨.inr (next _ rfl).1, (next _ rfl).2⟩

theorem fit_full {ex : List (PStr × U)} : ∀ (ps : List (Param U)) (es : List (PStr × Slot U)) (op op' : Bool), Valid ps → Fit ex op ps es →
    (op' = true ∨ ∀ q ∈ ps, q.kind = .kwOnly ∨ q.kind = .varKw) → Fit ex op' ps (full es)
  | [], [], _, _, _, _, _ => trivial
  | [], _ :: _, _, _, _, h, _ => h.elim
  | _ :: _, [], _, _, _, h, _ => h.elim
  | p :: ps, (n, s) :: es, op, op', hv, hff, ho => by
    obtain ⟨hn, hs, hf⟩ := hff
    have ih : (nxt op' p s.full = true ∨ ∀ q ∈ ps, q.kind = .kwOnly ∨ q.kind = .varKw) → Fit ex (nxt op' p s.full) ps (full es) := fit_full ps es _ _ (valid_tail hv) hf
    unfold full at ih ⊢
    rw [List.map_cons]
    refine ⟨hn, ?_, ih ?_⟩
    · cases k : p.kind <;> rw [k] at hs <;> dsimp only at hs ⊢
      · have : op' = true := ho.resolve_right fun h => by have := h p (List.mem_cons_self ..); simp [k] at this
        rcases hs with ⟨v, rfl, _⟩ | ⟨d, rfl, _⟩ <;> exact .inl ⟨_, rfl, this⟩
      · rcases hs with ⟨v, rfl⟩ | ⟨d, rfl, _⟩ <;> exact .inl ⟨_, rfl⟩
      · have : op' = true := ho.resolve_right fun h => by have := h p (List.mem_cons_self ..); simp [k] at this
        rcases hs with ⟨v, l, rfl, _⟩ | rfl
        · exact .inl ⟨_, _, rfl, this⟩
        · exact .inr rfl
      · rcases hs with ⟨v, rfl⟩ | ⟨d, rfl, _⟩ <;> exact .inl ⟨_, rfl⟩
      · rcases hs with ⟨rfl, h⟩ | ⟨rfl, h⟩
        · exact .inl ⟨rfl, h⟩
        · exact .inr ⟨rfl, h⟩
    · by_cases hk : p.kind ≠ .posOnly ∧ p.kind ≠ .posKw
      · exact .inr (kinds_after hv hk)
      · have hop : op' = true := ho.resolve_right fun h => by have := h p (List.mem_cons_self ..); rcases this with h | h <;> simp [h] at hk
        left; subst hop
        cases k : p.kind <;> rw [k] at hs hk <;> dsimp only at hs <;> simp at hk
        · rcases hs with ⟨v, rfl, _⟩ | ⟨d, rfl, _⟩ <;> simp [nxt, k, Slot.full, Slot.isGiven]
        · rcases hs with ⟨v, rfl⟩ | ⟨d, rfl, _⟩ <;> simp [nxt, k, Slot.full, Slot.isGiven]

theorem defaults_eq {ex : List (PStr × U)} {ar : Args U} : ∀ (ps : List (Param U)) (es : List (PStr × Slot U)) (op : Bool), Valid ps → Fit ex op ps es → Holds ar ps es →
    withDefaults ar ps = values es
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, _, h, _ => h.elim
  | _ :: _, [], _, _, h, _ => h.elim
  | p :: ps, (n, s) :: es, op, hv, hff, hh => by
    obtain ⟨hn, hs, hf⟩ := hff
    obtain ⟨ha, hh⟩ := hh
    subst hn
    have ih := defaults_eq ps es _ (valid_tail hv) hf hh
    unfold withDefaults at ih ⊢
    have hd := hv.3 p (List.mem_cons_self ..)
    rw [List.filterMap_cons]
    cases k : p.kind <;> rw [k] at hs <;> dsimp only at hs
    · rcases hs with ⟨v, rfl, _⟩ | ⟨d, rfl, h⟩ <;> dsimp only at ha <;> simp [ha, values, ih]
      simp [h]
    · rcases hs with ⟨v, rfl⟩ | ⟨d, rfl, h⟩ <;> dsimp only at ha <;> simp [ha, values, ih]
      simp [h]
    · have hd := hd (.inl k)
      rcases hs with ⟨v, l, rfl, _⟩ | rfl
      · dsimp only at ha; simp [ha, values, ih]
      · rcases ha with ha | ha <;> simp [ha, values, ih, hd, k]
    · rcases hs with ⟨v, rfl⟩ | ⟨d, rfl, h⟩ <;> dsimp only at ha <;> simp [ha, values, ih]
      simp [h]
    · have hd := hd (.inr k)
      rcases hs with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · dsimp only at ha; simp [ha, values, ih]
      · rcases ha with ha | ha <;> simp [ha, values, ih, hd, k]

theorem call_data {ps : List (Param U)} {args : List U} {kw : List (PStr × U)} {es : List (PStr × Slot U)} (hk : (kw.map (·.1)).Nodup) (h : call false ps args kw = some es) :
    Fit (extra ps kw) true ps es ∧ ((extra ps kw).map (·.1)).Nodup ∧ (∀ n ∈ (extra ps kw).map (·.1), n ∉ reach ps) ∧ ((ps.all fun p => p.kind ≠ .varKw) = true → extra ps kw = []) := by
  unfold call at h
  split at h
  · simp at h
  · rename_i h0
    refine ⟨slots_fit kw _ ps args es true (fun _ => rfl) h, ?_, ?_, fun h => ?_⟩
    · unfold extra; exact hk.sublist (List.filter_sublist.map _)
    · intro n hn
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hn
      simpa using (List.mem_filter.1 hx).2
    · exact Classical.byContradiction fun h' => h0 ⟨h', h⟩

/-- `f(*ba.args, **ba.kwargs)` is the call that was bound: every parameter gets the same value from the same place. -/
theorem args_kwargs_call {ps : List (Param U)} {args : List U} {kw : List (PStr × U)} {es : List (PStr × Slot U)} (hv : Valid ps) (hk : (kw.map (·.1)).Nodup)
    (h : call false ps args kw = some es) : call false ps (argsOf (given es) ps) (kwargsOf (given es) ps false []) = some es := by
  obtain ⟨hf, h1, h2, h3⟩ := call_data hk h
  exact call_again hv hf (holds_given ps es true [] hv hf (by simp) (by simp)) h1 h2 h3
/-- After `apply_defaults` the arguments are the values that the parameters have in the body, -/
theorem apply_defaults_values {ps : List (Param U)} {args : List U} {kw : List (PStr × U)} {es : List (PStr × Slot U)} (hv : Valid ps) (hk : (kw.map (·.1)).Nodup)
    (h : call false ps args kw = some es) : withDefaults (given es) ps = values es := by
  obtain ⟨hf, _⟩ := call_data hk h
  exact defaults_eq ps es true hv hf (holds_given ps es true [] hv hf (by simp) (by simp))
/-- and the call that they make gives the same values. -/
theorem apply_defaults_call {ps : List (Param U)} {args : List U} {kw : List (PStr × U)} {es : List (PStr × Slot U)} (hv : Valid ps) (hk : (kw.map (·.1)).Nodup)
    (h : call false ps args kw = some es) : (call false ps (argsOf (values es) ps) (kwargsOf (values es) ps false [])).map values = some (values es) := by
  obtain ⟨hf, h1, h2, h3⟩ := call_data hk h
  rw [call_again hv (fit_full ps es true true hv hf (.inl rfl)) (holds_values ps es true [] hv hf (by simp) (by simp)) h1 h2 h3]
  simp [values_full]
end
end PyLean.CoreLibs.InspectMod
