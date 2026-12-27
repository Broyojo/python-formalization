import PyLean.CoreLibs.ArgMod.HelpRows4

/-! The usage of `HelpFormatter`: each action once, the wrapping of the parts, and the exact texts. -/

namespace PyLean.CoreLibs.ArgMod.Help

open PyLean PyLean.CoreLibs.Cli PyLean.CoreLibs.ArgMod
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

section
variable {U : Type}

/-! ### Each action once -/

theorem lookup_mem {A : Type} (k : Nat) : ∀ l : List (Nat × A), k ∈ l.map (·.1) ↔ (l.lookup k).isSome
  | [] => by simp
  | (n, v) :: l => by
    rw [List.map_cons, List.mem_cons, List.lookup_cons, lookup_mem k l]
    by_cases h : k = n
    · subst h; simp
    · have : (k == n) = false := by simpa using h
      simp [h, this]
theorem put_keysN {A : Type} (k : Nat) (v : A) : ∀ l : List (Nat × A), (put k v l).map (·.1) = if k ∈ l.map (·.1) then l.map (·.1) else l.map (·.1) ++ [k]
  | [] => by simp [put]
  | (n, w) :: l => by
    unfold put
    by_cases h : n = k
    · subst h; simp
    · have h' : ¬ k = n := fun e => h e.symm
      simp only [h, if_false, List.map_cons, put_keysN k v l, List.mem_cons, h', false_or]
      split <;> simp
theorem drop_key {A : Type} (k : Nat) : ∀ m : List (Nat × A), (m.map (·.1)).Nodup → k ∈ m.map (·.1) → (m.map (·.1)).Perm (k :: (m.filter fun q => decide (q.1 ≠ k)).map (·.1))
  | [], _, h => by simp at h
  | (n, v) :: m, hn, h => by
    simp only [List.map_cons, List.nodup_cons, List.mem_cons] at hn h
    by_cases e : n = k
    · subst e
      have : m.filter (fun q => decide (q.1 ≠ n)) = m := by
        rw [List.filter_eq_self]; intro q hq; simp; intro e; exact hn.1 (e ▸ List.mem_map_of_mem hq)
      simp only [List.map_cons, List.filter_cons, ne_eq, not_true, decide_false, Bool.false_eq_true, if_false]
      rw [this]
    · have ih := drop_key k m hn.2 (h.resolve_left fun x => e x.symm)
      simp only [List.map_cons, List.filter_cons, ne_eq, e, not_false_eq_true, decide_true, if_true]
      exact (ih.cons n).trans (List.Perm.swap _ _ _)
theorem lookup_drop {A : Type} (k n : Nat) (v : A) : ∀ m : List (Nat × A), (m.filter fun q => decide (q.1 ≠ k)).lookup n = some v → m.lookup n = some v
  | [], h => by simp at h
  | (j, w) :: m, h => by
    rw [List.lookup_cons]
    by_cases e : j = k
    · rw [List.filter_cons, if_neg (by simp [e])] at h
      have h' := lookup_drop k n v m h
      have : (n == j) = false := by
        subst e
        simp only [beq_eq_false_iff_ne, ne_eq]
        intro e
        have := (lookup_mem n (m.filter fun q => decide (q.1 ≠ j))).2 (by rw [h]; rfl)
        rw [List.mem_map] at this
        obtain ⟨q, hq, hh⟩ := this
        rw [List.mem_filter] at hq
        exact absurd (hh.trans e) (by simpa using hq.2)
      rw [this]; exact h'
    · rw [List.filter_cons, if_pos (by simp [e]), List.lookup_cons] at h
      split at h
      · exact h
      · exact lookup_drop k n v m h
theorem nodup_drop {A : Type} (k : Nat) (m : List (Nat × A)) (h : (m.map (·.1)).Nodup) : ((m.filter fun q => decide (q.1 ≠ k)).map (·.1)).Nodup := h.sublist (List.filter_sublist.map _)
/-- An action that is in a group of the map stands in the map with a group. -/
def Inv (m : Map U) : Prop := ∀ k g, m.lookup k = some (some g) → ∀ a ∈ g.acts, ∀ v, m.lookup a.id = some v → v.isSome
theorem inv_drop (k : Nat) (m : Map U) (h : Inv m) : Inv (m.filter fun q => decide (q.1 ≠ k)) := fun n g hg a ha v hv => h n g (lookup_drop k n _ m hg) a ha v (lookup_drop k _ _ m hv)
theorem take_once : ∀ (l : List (Act U)) (m : Map U), (m.map (·.1)).Nodup → Inv m → (∀ a ∈ l, ∀ v, m.lookup a.id = some v → v.isSome) →
    (m.map (·.1)).Perm ((takeOpts l m).1.map (·.id) ++ (takeOpts l m).2.map (·.1)) ∧ ((takeOpts l m).2.map (·.1)).Nodup ∧ Inv (takeOpts l m).2
  | [], m, hn, hi, _ => ⟨by simp [takeOpts], hn, hi⟩
  | a :: l, m, hn, hi, hs => by
    have ht := fun x (hx : x ∈ l) => hs x (List.mem_cons_of_mem a hx)
    unfold takeOpts
    split
    · exact take_once l m hn hi ht
    · split
      · rename_i g hg
        have hg' : g.isSome := hs a (List.mem_cons_self ..) g hg
        have ih := take_once l (m.filter fun q => decide (q.1 ≠ a.id)) (nodup_drop _ m hn) (inv_drop _ m hi) (fun x hx v hv => ht x hx v (lookup_drop _ _ _ m hv))
        dsimp only
        rw [if_pos hg']
        refine ⟨(drop_key a.id m hn ((lookup_mem _ _).2 (by rw [hg]; rfl))).trans ?_, ih.2⟩
        simpa using ih.1.cons a.id
      · exact take_once l m hn hi ht
def ids (l : List (Ent U)) : List Nat := (l.flatMap (·.2)).map (·.id)
theorem entries_once (pos : Bool) : ∀ (l : List (Act U)) (m : Map U), (m.map (·.1)).Nodup → Inv m →
    (m.map (·.1)).Perm (ids (entries pos l m).1 ++ (entries pos l m).2.map (·.1)) ∧ ((entries pos l m).2.map (·.1)).Nodup ∧ Inv (entries pos l m).2 ∧
    ∀ a ∈ l, decide (a.opts = []) = pos → a.id ∉ (entries pos l m).2.map (·.1)
  | [], m, hn, hi => ⟨by simp [entries, ids], hn, hi, by simp⟩
  | a :: l, m, hn, hi => by
    unfold entries
    split
    · rename_i h
      have ih := entries_once pos l m hn hi
      exact ⟨ih.1, ih.2.1, ih.2.2.1, fun x hx hp => by
        rcases List.mem_cons.1 hx with e | hx
        · subst e; exact absurd hp h
        · exact ih.2.2.2 x hx hp⟩
    · split
      · rename_i hk
        have ih := entries_once pos l m hn hi
        refine ⟨ih.1, ih.2.1, ih.2.2.1, fun x hx hp hm => ?_⟩
        rcases List.mem_cons.1 hx with e | hx
        · subst e
          have := (lookup_mem x.id m).1 (ih.1.mem_iff.2 (List.mem_append_right _ hm))
          rw [hk] at this; exact absurd this (by simp)
        · exact ih.2.2.2 x hx hp hm
      · rename_i hk
        have ih := entries_once pos l (m.filter fun q => decide (q.1 ≠ a.id)) (nodup_drop _ m hn) (inv_drop _ m hi)
        dsimp only
        refine ⟨(drop_key a.id m hn ((lookup_mem _ _).2 (by rw [hk]; rfl))).trans ?_, ih.2.1, ih.2.2.1, fun x hx hp hm => ?_⟩
        · simpa [ids] using ih.1.cons a.id
        · rcases List.mem_cons.1 hx with e | hx
          · subst e
            have := ih.1.mem_iff.2 (List.mem_append_right _ hm)
            simp at this
          · exact ih.2.2.2 x hx hp hm
      · rename_i g hk
        have ht := take_once g.acts (m.filter fun q => decide (q.1 ≠ a.id)) (nodup_drop _ m hn) (inv_drop _ m hi) (fun x hx v hv => hi a.id g hk x hx v (lookup_drop _ _ _ m hv))
        have ih := entries_once pos l _ ht.2.1 ht.2.2
        dsimp only
        have h0 := ((drop_key a.id m hn ((lookup_mem _ _).2 (by rw [hk]; rfl))).trans (ht.1.cons a.id)).trans ((ih.1.append_left _).cons a.id)
        refine ⟨h0.trans ?_, ih.2.1, ih.2.2.1, fun x hx hp hm => ?_⟩
        · split
          · simp only [ids, List.flatMap_cons, List.map_append, List.map_cons, List.map_nil, List.append_assoc]
            exact (List.perm_middle (a := a.id)).symm
          · simp [ids]
        · rcases List.mem_cons.1 hx with e | hx
          · subst e
            have h2 := ht.1.mem_iff.2 (List.mem_append_right _ (ih.1.mem_iff.2 (List.mem_append_right _ hm)))
            simp at h2
          · exact ih.2.2.2 x hx hp hm
theorem keys_fold (l : List (Act U)) : ∀ m : Map U, (l.map (·.id)).Nodup → (∀ a ∈ l, a.id ∉ m.map (·.1)) → (l.foldl (fun m a => put a.id none m) m).map (·.1) = m.map (·.1) ++ l.map (·.id) := by
  induction l with
  | nil => intro m _ _; simp
  | cons a l ih =>
    intro m hn hm
    rw [List.map_cons, List.nodup_cons] at hn
    have hk := put_keysN a.id (none : Option (Group U)) m
    rw [if_neg (hm a (by simp))] at hk
    rw [List.foldl_cons, ih _ hn.2, hk]
    · simp
    · intro x hx; rw [hk]; simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨hm x (by simp [hx]), fun e => hn.1 (e ▸ List.mem_map_of_mem hx)⟩
def inGroup (g : Group U) (m : Map U) : Map U := g.acts.foldl (fun m a => if (m.lookup a.id).isSome then put a.id (some g) m else m) m
theorem inGroup_keys (h : Group U) (l : List (Act U)) : ∀ m : Map U, (l.foldl (fun m a => if (m.lookup a.id).isSome then put a.id (some h) m else m) m).map (·.1) = m.map (·.1) := by
  induction l with
  | nil => intro m; rfl
  | cons a l ih =>
    intro m; rw [List.foldl_cons, ih]
    split
    · rename_i h; rw [put_keysN, if_pos ((lookup_mem _ _).2 h)]
    · rfl
theorem inGroup_lookup (h : Group U) (l : List (Act U)) (k : Nat) : ∀ m : Map U,
    (l.foldl (fun m a => if (m.lookup a.id).isSome then put a.id (some h) m else m) m).lookup k = if (m.lookup k).isSome ∧ ∃ a ∈ l, a.id = k then some (some h) else m.lookup k := by
  induction l with
  | nil => intro m; simp
  | cons a l ih =>
    intro m; rw [List.foldl_cons, ih]
    have hl : ((if (m.lookup a.id).isSome then put a.id (some h) m else m) : Map U).lookup k = if (m.lookup k).isSome ∧ a.id = k then some (some h) else m.lookup k := by
      split
      · rename_i hs; rw [Build.lookup_put]
        by_cases e : k = a.id
        · subst e; simp [hs]
        · have : ¬ a.id = k := fun x => e x.symm
          simp [e, this]
      · rename_i hs
        by_cases e : a.id = k
        · subst e; simp [hs]
        · simp [e]
    rw [hl]
    by_cases h1 : (m.lookup k).isSome <;> by_cases h2 : a.id = k <;> simp [h1, h2]
theorem groups_inv (gs : List (Group U)) : ∀ (done : List (Group U)) (m : Map U), (∀ k g, m.lookup k = some (some g) → g ∈ done) → (∀ g ∈ done, ∀ a ∈ g.acts, ∀ v, m.lookup a.id = some v → v.isSome) → Inv (gs.foldl (fun m g => inGroup g m) m) := by
  induction gs with
  | nil => intro d m h1 h2 k g hk a ha v hv; exact h2 g (h1 k g hk) a ha v hv
  | cons g gs ih =>
    intro d m h1 h2
    rw [List.foldl_cons]
    apply ih (g :: d)
    · intro k g' hk
      unfold inGroup at hk; rw [inGroup_lookup] at hk
      split at hk
      · cases hk; simp
      · exact List.mem_cons_of_mem _ (h1 k g' hk)
    · intro g' hg a ha v hv
      unfold inGroup at hv; rw [inGroup_lookup] at hv
      split at hv
      · cases hv; rfl
      · rename_i hn
        rcases List.mem_cons.1 hg with e | hg
        · subst e; exact absurd ⟨by rw [hv]; rfl, a, ha, rfl⟩ hn
        · exact h2 g' hg a ha v hv
/-- Every action that is given to the usage is in exactly one of its entries, once: whatever the exclusive groups are, also if an action is in several of them, or a group has actions that are not
given. The actions are different objects. -/
def OnceLaw (f : ∀ {U : Type}, List (Act U) → List (Group U) → List (Ent U) × List (Ent U)) : Prop := ∀ {U : Type} (acts : List (Act U)) (groups : List (Group U)), (acts.map (·.id)).Nodup →
  (ids (f acts groups).1 ++ ids (f acts groups).2).Perm (acts.map (·.id))
/-- The entries of the options, and those of the positionals. -/
def bothEntries (acts : List (Act U)) (groups : List (Group U)) : List (Ent U) × List (Ent U) :=
  let p := entries true acts (groupMap acts groups)
  ((entries false acts p.2).1, p.1)
theorem once_law : OnceLaw bothEntries := by
  intro U acts groups hn
  have hk : ((groupMap acts groups).map (·.1)) = acts.map (·.id) := by
    have : ∀ (gs : List (Group U)) (m : Map U), (gs.foldl (fun m g => inGroup g m) m).map (·.1) = m.map (·.1) := by
      intro gs; induction gs with
      | nil => intro m; rfl
      | cons g gs ih => intro m; rw [List.foldl_cons, ih]; exact inGroup_keys g g.acts m
    exact (this groups _).trans ((keys_fold acts [] hn (by simp)).trans (by simp))
  have hi : Inv (groupMap acts groups) := by
    refine groups_inv groups [] _ (fun k g hg => ?_) (by simp)
    have : ∀ (l : List (Act U)) (m : Map U), (∀ k g, m.lookup k ≠ some (some g)) → ∀ k g, (l.foldl (fun m a => put a.id none m) m).lookup k ≠ some (some g) := by
      intro l; induction l with
      | nil => intro m h; exact h
      | cons a l ih => intro m h; rw [List.foldl_cons]; apply ih; intro k g; rw [Build.lookup_put]; split; simp; exact h k g
    exact absurd hg (this acts [] (by simp) k g)
  have h1 := entries_once true acts _ (hk ▸ hn) hi
  have h2 := entries_once false acts _ h1.2.1 h1.2.2.1
  have h3 : (entries false acts (entries true acts (groupMap acts groups)).2).2.map (·.1) = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro k hkm
    have hm1 := h2.1.mem_iff.2 (List.mem_append_right _ hkm)
    have hm := h1.1.mem_iff.2 (List.mem_append_right _ hm1)
    rw [hk, List.mem_map] at hm
    obtain ⟨a, ha, e⟩ := hm
    subst e
    by_cases ho : a.opts = []
    · exact h1.2.2.2 a ha (by simp [ho]) hm1
    · exact h2.2.2.2 a ha (by simp [ho]) hkm
  rw [h3, List.append_nil] at h2
  have := h1.1.trans (h2.1.append_left _)
  rw [hk] at this
  exact (List.perm_append_comm.trans this.symm)
end
def A3 (n : Nat) (o : Bool) : Act Nat := { id := n, opts := if o then [cs "-a"] else [] }
theorem once_wrong : ¬ OnceLaw (fun a _ => bothEntries (a.filter fun x => decide (x.opts ≠ [])) []) ∧ ¬ OnceLaw (fun a g => ((bothEntries a g).1, [])) ∧
    ¬ OnceLaw (fun a g => (g.map fun x => (some x.required, x.acts), a.map fun x => (none, [x]))) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (h [A3 1 false] [] (by decide)).length_eq (by decide +kernel)
  · exact absurd (h [A3 1 false] [] (by decide)).length_eq (by decide +kernel)
  · exact absurd (h [A3 1 false] [⟨true, [A3 1 false]⟩] (by decide)).length_eq (by decide +kernel)

/-! ### Wrapping -/

section
variable {U : Type} (E : Env U)
/-- The columns that the parts of a line take, with a space before each. -/
def cost (l : List PStr) : Int := (l.map fun p => ((E.decolor p).length : Int) + 1).sum
/-- What is true of wrapped lines: `start` is the column of the first, `n` that of the others. -/
def Wraps (width n start : Int) (parts : List PStr) : List (List PStr) → Prop
  | [] => parts = []
  | l :: r => l ≠ [] ∧ (∃ rest, parts = l ++ rest ∧ Wraps width n n rest r) ∧ (l.length = 1 ∨ start - 1 + cost E l ≤ width) ∧
    ∀ m r', r = m :: r' → ∃ p m', m = p :: m' ∧ width < start - 1 + cost E (l ++ [p])
theorem cost_snoc (l : List PStr) (p : PStr) : cost E (l ++ [p]) = cost E l + ((E.decolor p).length + 1) := by simp [cost]
theorem getLines_head (width n : Int) : ∀ (l : List PStr) (len : Int) (p : PStr) (line : List PStr), ∃ m r, getLines E width n l len (p :: line) = (p :: m) :: r
  | [], _, p, line => ⟨line, [], by simp [getLines]⟩
  | q :: l, len, p, line => by
    unfold getLines; dsimp only
    split
    · exact ⟨line, _, rfl⟩
    · exact getLines_head width n l _ p (line ++ [q])
theorem getLines_wraps (width n : Int) : ∀ (l : List PStr) (start len : Int) (line : List PStr), len = start - 1 + cost E line → line ≠ [] → (line.length = 1 ∨ len ≤ width) →
    Wraps E width n start (line ++ l) (getLines E width n l len line)
  | [], start, len, line, hl, hne, hf => by
    simp only [getLines, hne, if_false, List.append_nil]
    exact ⟨hne, ⟨[], by simp, rfl⟩, hl ▸ hf, by simp⟩
  | p :: l, start, len, line, hl, hne, hf => by
    unfold getLines; dsimp only
    split
    · rename_i h
      refine ⟨hne, ⟨p :: l, rfl, ?_⟩, hl ▸ hf, fun m r' hr => ?_⟩
      · exact getLines_wraps width n l n _ [p] (by simp [cost]; omega) (by simp) (.inl rfl)
      · obtain ⟨m', r2, h2⟩ := getLines_head E width n l (n - 1 + ((E.decolor p).length : Int) + 1) p []
        rw [h2] at hr; cases hr
        exact ⟨p, m', rfl, by rw [cost_snoc]; omega⟩
    · rename_i h
      have := getLines_wraps width n l start (len + ((E.decolor p).length : Int) + 1) (line ++ [p]) (by rw [cost_snoc]; omega) (by simp) (.inr (by
        have : ¬ len + 1 + ((E.decolor p).length : Int) > width := fun x => h ⟨x, hne⟩
        omega))
      simpa using this
/-- The parts in lines: none is lost, doubled or moved; a line with more than one part ends within the width; and the first part of a line had no room in the line before. This leaves one way to
cut. -/
theorem lines_wrap (width n start : Int) (parts : List PStr) : Wraps E width n start parts (getLines E width n parts (start - 1) []) := by
  cases parts with
  | nil => simp [getLines, Wraps]
  | cons p l =>
    unfold getLines; dsimp only
    rw [if_neg (by simp)]
    exact getLines_wraps E width n l start _ [p] (by simp [cost]; omega) (by simp) (.inl rfl)
theorem wraps_unique (width n : Int) : ∀ (a b : List (List PStr)) (start : Int) (parts : List PStr), Wraps E width n start parts a → Wraps E width n start parts b → a = b := by
  have mono : ∀ (l m : List PStr), cost E l ≤ cost E (l ++ m) := by
    have h0 : ∀ m, 0 ≤ cost E m := by
      intro m; induction m with
      | nil => simp [cost]
      | cons p m ih => simp only [cost, List.map_cons, List.sum_cons] at ih ⊢; omega
    intro l m; have := h0 m; simp only [cost, List.map_append, List.sum_append] at this ⊢; omega
  have step : ∀ (l l' : List PStr) (rest rest' : List PStr) (r : List (List PStr)) (start : Int), l ++ rest = l' ++ rest' → l.length < l'.length → l ≠ [] → Wraps E width n n rest r →
      (∀ m r', r = m :: r' → ∃ p m', m = p :: m' ∧ width < start - 1 + cost E (l ++ [p])) → (l'.length = 1 ∨ start - 1 + cost E l' ≤ width) → False := by
    intro l l' rest rest' r start he hlen hne hw hg hf
    obtain ⟨t, ht⟩ : ∃ t, l' = l ++ t := by
      rcases List.append_eq_append_iff.1 he with ⟨t, h1, _⟩ | ⟨t, h1, _⟩
      · exact ⟨t, h1⟩
      · exfalso; rw [h1] at hlen; simp at hlen; try omega
    cases t with
    | nil => rw [ht] at hlen; simp at hlen
    | cons p t =>
      have h0 : 0 < l.length := List.length_pos_iff.2 hne
      have hrest : rest = p :: (t ++ rest') := by rw [ht] at he; simpa using he
      cases r with
      | nil => rw [Wraps] at hw; rw [hw] at hrest; cases hrest
      | cons m r =>
        obtain ⟨q, m', hm, hc⟩ := hg m r rfl
        obtain ⟨_, ⟨x, hx, _⟩, _⟩ := hw
        rw [hm, hrest] at hx
        have hq : q = p := by simp at hx; exact hx.1.symm
        subst hq
        rcases hf with hf | hf
        · rw [ht] at hf; simp at hf; omega
        · have := mono (l ++ [q]) t
          rw [List.append_assoc, List.singleton_append, ← ht] at this
          omega
  intro a
  induction a with
  | nil =>
    intro b start parts ha hb
    rw [Wraps] at ha; subst ha
    cases b with
    | nil => rfl
    | cons l r => obtain ⟨h1, ⟨x, hx, _⟩, _⟩ := hb; exact absurd (List.append_eq_nil_iff.1 hx.symm).1 h1
  | cons l r ih =>
    intro b start parts ha hb
    cases b with
    | nil => rw [Wraps] at hb; subst hb; obtain ⟨h1, ⟨x, hx, _⟩, _⟩ := ha; exact absurd (List.append_eq_nil_iff.1 hx.symm).1 h1
    | cons l' r' =>
      obtain ⟨h1, ⟨x, hx, hw⟩, hf, hg⟩ := ha
      obtain ⟨h1', ⟨x', hx', hw'⟩, hf', hg'⟩ := hb
      have he := hx.symm.trans hx'
      have hl : l.length = l'.length := by
        rcases Nat.lt_trichotomy l.length l'.length with h | h | h
        · exact (step l l' x x' r start he h h1 hw hg hf').elim
        · exact h
        · exact (step l' l x' x r' start he.symm h h1' hw' hg' hf).elim
      obtain ⟨e1, e2⟩ := List.append_inj he hl
      subst e1; subst e2
      rw [ih r' n x hw hw']
end
end PyLean.CoreLibs.ArgMod.Help
