import PyLean.CoreLibs.InspectMod.BindExact
import PyLean.CoreLibs.InspectMod.Partial

/-! Lib/inspect.py, CPython 3.15.2: which calls the signature of a partial object accepts, and which the object itself. -/

namespace PyLean.CoreLibs.InspectMod

open PyLean PyLean.CoreLibs.Cli

section
variable {U : Type}

/-- Whether every parameter gets a value, and no positional argument stays over; the keywords that reach nothing are not looked at. -/
def acc (m : List (PStr × U)) : List (Param U) → List U → Bool
  | [], as => as.isEmpty
  | p :: ps, as => match p.kind, as with
    | .varPos, _ => acc m ps []
    | .varKw, [] => acc m ps []
    | .varKw, _ :: _ => false
    | .kwOnly, [] => (has p.name m || p.dflt.isSome) && acc m ps []
    | .kwOnly, _ :: _ => false
    | .posKw, [] => (has p.name m || p.dflt.isSome) && acc m ps []
    | .posKw, _ :: as => !has p.name m && acc m ps as
    | .posOnly, [] => p.dflt.isSome && acc m ps []
    | .posOnly, _ :: as => acc m ps as
theorem byKw_some (m : List (PStr × U)) (p : Param U) : (byKw false m p).isSome = (has p.name m || p.dflt.isSome) := by
  unfold byKw unfilled has; cases m.lookup p.name <;> cases p.dflt <;> rfl
theorem unf_some (p : Param U) : (unfilled false p).isSome = p.dflt.isSome := by unfold unfilled; cases p.dflt <;> rfl
theorem bind_isSome {A B : Type} (o : Option A) (r : Option B) (g : A → B → B) : (o.bind fun s => r.map (g s)).isSome = (o.isSome && r.isSome) := by cases o <;> cases r <;> rfl
theorem slots_acc (m ex : List (PStr × U)) : ∀ (ps : List (Param U)) (as : List U), (slots false m ex ps as).isSome = acc m ps as
  | [], [] => rfl
  | [], _ :: _ => rfl
  | p :: ps, as => by
    unfold slots acc
    cases p.kind <;> cases as <;> simp only [bind_isSome, Option.isSome_map, byKw_some, unf_some, slots_acc m ex ps, Option.isSome_none]
    cases has p.name m <;> simp [slots_acc m ex ps]
def hasKw (ps : List (Param U)) : Prop := ∃ p ∈ ps, p.kind = .varKw
/-- A call is good if `acc` holds and the keywords that reach nothing have a `**kwargs`. -/
theorem call_acc (ps : List (Param U)) (as : List U) (m : List (PStr × U)) : (call false ps as m).isSome = true ↔ acc m ps as = true ∧ ((∀ x ∈ m, x.1 ∈ reach ps) ∨ hasKw ps) := by
  have he : extra ps m = [] ↔ ∀ x ∈ m, x.1 ∈ reach ps := by unfold extra; rw [List.filter_eq_nil_iff]; simp
  have hk : (ps.all fun p => p.kind ≠ .varKw) = true ↔ ¬ hasKw ps := by unfold hasKw; simp
  unfold call
  rw [← slots_acc m (extra ps m), ← he]
  by_cases h1 : extra ps m = [] <;> by_cases h2 : hasKw ps
  · simp [h1, h2]
  · simp [h1, h2]
  · have : ¬ (extra ps m ≠ [] ∧ (ps.all fun p => p.kind ≠ .varKw) = true) := fun h => hk.1 h.2 h2
    rw [if_neg this]; simp [h2]
  · rw [if_pos ⟨h1, hk.2 h2⟩]; simp [h1, h2]
theorem has_cons (q k : PStr) (v : U) (l : List (PStr × U)) : has q ((k, v) :: l) = (decide (q = k) || has q l) := by
  unfold has
  by_cases h : q = k
  · subst h; simp [List.lookup]
  · have : (q == k) = false := beq_false_of_ne h
    simp only [List.lookup, this, h, decide_false, Bool.false_or]
theorem has_put (k q : PStr) (v : U) : ∀ d : List (PStr × U), has q (put k v d) = (decide (q = k) || has q d)
  | [] => by unfold put; rw [has_cons]
  | (k', v') :: l => by
    unfold put; split
    · rename_i h; subst h; rw [has_cons, has_cons]; cases decide (q = k') <;> rfl
    · rw [has_cons, has_cons, has_put k q v l]; cases decide (q = k') <;> cases decide (q = k) <;> rfl
/-- The keywords of the call go over those of the partial object. -/
theorem has_update (q : PStr) : ∀ (m k : List (PStr × U)), has q (update m k) = (has q m || has q k)
  | [], k => by simp [update, has]
  | (n, v) :: m, k => by
    have : update ((n, v) :: m) k = update m (put n v k) := rfl
    rw [this, has_update q m, has_put, has_cons]; cases has q m <;> cases decide (q = n) <;> rfl

variable [DecidableEq U]
/-- What the names of `ps` have in `ar` is what the slots give them. -/
def Agree (ar : Args U) (ps : List (Param U)) (l : List (PStr × Slot U)) : Prop := ∀ n ∈ ps.map (·.name), ar.lookup n = (given l).lookup n
theorem given_cons (n q : PStr) (s : Slot U) (l : List (PStr × Slot U)) (h : q ≠ n) : (given ((n, s) :: l)).lookup q = (given l).lookup q := by
  cases s with
  | given a => show ((n, a) :: given l).lookup q = _; rw [List.lookup_cons, beq_false_of_ne h]
  | dflt a => exact rfl
  | open_ => exact rfl
theorem agree_tail {ar : Args U} {p : Param U} {ps : List (Param U)} {s : Slot U} {l : List (PStr × Slot U)} (hn : ((p :: ps).map (·.name)).Nodup) (h : Agree ar (p :: ps) ((p.name, s) :: l)) : Agree ar ps l := fun n hm => by
  rw [List.map_cons, List.nodup_cons] at hn
  rw [h n (by simp [hm]), given_cons _ _ _ _ (fun e => hn.1 (by rw [← e]; exact hm))]
def Slot.got : Slot U → Option (Arg U) | .given a => some a | .dflt _ => none | .open_ => none
theorem got_none {s : Slot U} (h : ∀ a, s ≠ .given a) : s.got = none := by cases s <;> first | rfl | exact absurd rfl (h _)
/-- The value of the first name: that of its slot. -/
theorem agree_head {ar : Args U} {p : Param U} {ps : List (Param U)} {s : Slot U} {l : List (PStr × Slot U)} (hn : ((p :: ps).map (·.name)).Nodup) (hsub : ∀ n ∈ (given l).map (·.1), n ∈ ps.map (·.name)) (h : Agree ar (p :: ps) ((p.name, s) :: l)) :
    ar.lookup p.name = s.got := by
  rw [List.map_cons, List.nodup_cons] at hn
  rw [h p.name (by simp)]
  have : (given l).lookup p.name = none := lookup_none.2 fun hm => hn.1 (hsub _ hm)
  cases s <;> unfold given Slot.got <;> first | exact this | simp [List.lookup]
theorem byKw_slot {k : List (PStr × U)} {p : Param U} {s : Slot U} (h : byKw true k p = some s) : (has p.name k = true ∧ ∃ v, s = .given (.one v)) ∨ (has p.name k = false ∧ ∀ a, s ≠ .given a) := by
  unfold byKw at h; unfold has
  cases hl : k.lookup p.name with
  | some v => rw [hl] at h; cases h; exact .inl ⟨rfl, v, rfl⟩
  | none => rw [hl] at h; right; refine ⟨rfl, fun a e => ?_⟩; subst e; unfold unfilled at h; cases hd : p.dflt <;> rw [hd] at h <;> simp at h
theorem unf_slot {p : Param U} {s : Slot U} (h : unfilled true p = some s) : ∀ a, s ≠ .given a := fun a e => by
  subst e; unfold unfilled at h; cases hd : p.dflt <;> rw [hd] at h <;> simp at h
/-- All behind the first keyword for a positional parameter: they are keyword-only now. -/
theorem parts_true (ph : U) (k ex : List (PStr × U)) (ar : Args U) : ∀ (ps : List (Param U)) (l : List (PStr × Slot U)), (ps.map (·.name)).Nodup → (∀ q ∈ ps, q.kind ≠ .posOnly) → slots true k ex ps [] = some l → Agree ar ps l →
    ∃ L, parts ph k ar true ps = some ([], L) ∧ (∀ m kk, (∀ n, has n kk = (has n m || has n k)) → acc m L [] = acc kk ps []) ∧ (∀ q ∈ L, q.kind = .kwOnly ∨ q.kind = .varKw) ∧ reach L = reach ps ∧ (hasKw L ↔ hasKw ps)
  | [], l, _, _, _, _ => ⟨[], rfl, fun _ _ _ => rfl, fun _ h => (by cases h), rfl, Iff.rfl⟩
  | p :: ps, l, hn, hk, hs, ha => by
    have hn' := (List.nodup_cons.1 (List.map_cons ▸ hn)).2
    have hk' : ∀ q ∈ ps, q.kind ≠ .posOnly := fun q hq => hk q (by simp [hq])
    have kwCase : (p.kind = .posKw ∨ p.kind = .kwOnly) → ∃ s l', byKw true k p = some s ∧ slots true k ex ps [] = some l' ∧ l = (p.name, s) :: l' := fun h => by
      unfold slots at hs
      rcases h with h | h <;> rw [h] at hs <;> simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hs <;> obtain ⟨s, h1, l', h2, h3⟩ := hs <;> exact ⟨s, l', h1, h2, h3.symm⟩
    have step : (p.kind = .posKw ∨ p.kind = .kwOnly) → ∃ q L, parts ph k ar true (p :: ps) = some ([], q :: L) ∧ q.kind = .kwOnly ∧ q.name = p.name ∧ q.dflt.isSome = (has p.name k || p.dflt.isSome) ∧ (∀ m kk, (∀ n, has n kk = (has n m || has n k)) → acc m L [] = acc kk ps []) ∧ (∀ q ∈ L, q.kind = .kwOnly ∨ q.kind = .varKw) ∧ reach L = reach ps ∧ (hasKw L ↔ hasKw ps) := fun h => by
      obtain ⟨s, l', h1, h2, rfl⟩ := kwCase h
      obtain ⟨L, i1, i2, i3, i4, i5⟩ := parts_true ph k ex ar ps l' hn' hk' h2 (agree_tail hn ha)
      have hv := agree_head hn (given_sub ps [] l' h2) ha
      unfold parts; dsimp only; rw [hv]
      rcases byKw_slot h1 with ⟨h3, v, rfl⟩ | ⟨h3, h4⟩
      · rcases h with h | h
        · exact ⟨{ p with kind := .kwOnly, dflt := some v, id := 0 }, L, by simp [h, h3, one?, i1, Slot.got], rfl, rfl, by simp [h3], i2, i3, i4, i5⟩
        · exact ⟨{ p with dflt := some v, id := 0 }, L, by simp [h, one?, i1, Slot.got], h, rfl, by simp [h3], i2, i3, i4, i5⟩
      · rw [got_none h4]
        rcases h with h | h
        · exact ⟨{ p with kind := .kwOnly, id := 0 }, L, by simp [h, i1], rfl, rfl, by simp [h3], i2, i3, i4, i5⟩
        · exact ⟨p, L, by simp [h, i1], h, rfl, by simp [h3], i2, i3, i4, i5⟩
    have fin : (p.kind = .posKw ∨ p.kind = .kwOnly) → ∃ L, parts ph k ar true (p :: ps) = some ([], L) ∧ (∀ m kk, (∀ n, has n kk = (has n m || has n k)) → acc m L [] = acc kk (p :: ps) []) ∧ (∀ q ∈ L, q.kind = .kwOnly ∨ q.kind = .varKw) ∧ reach L = reach (p :: ps) ∧ (hasKw L ↔ hasKw (p :: ps)) := fun h => by
      obtain ⟨q, L, j1, j2, j3, j4, i2, i3, i4, i5⟩ := step h
      refine ⟨q :: L, j1, fun m kk hm => ?_, fun x hx => ?_, by rw [reach_yes _ h, reach_yes _ (.inr j2), i4, j3], ?_⟩
      · have e1 : acc m (q :: L) [] = ((has q.name m || q.dflt.isSome) && acc m L []) := by conv => lhs; unfold acc; rw [j2]
        have e2 : acc kk (p :: ps) [] = ((has p.name kk || p.dflt.isSome) && acc kk ps []) := by (conv => lhs; unfold acc); rcases h with h | h <;> rw [h]
        rw [e1, e2, i2 m kk hm, j3, j4, hm]; cases has p.name m <;> cases has p.name k <;> rfl
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact .inl j2
        · exact i3 x hx
      · unfold hasKw at i5 ⊢; rcases h with h | h <;> simp [j2, h, i5]
    cases hp : p.kind with
    | posOnly => exact absurd hp (hk p (by simp))
    | posKw => exact fin (.inl hp)
    | kwOnly => exact fin (.inr hp)
    | varPos =>
      unfold slots at hs; rw [hp] at hs; obtain ⟨l', h2, rfl⟩ := Option.map_eq_some_iff.1 hs
      obtain ⟨L, i1, i2, i3, i4, i5⟩ := parts_true ph k ex ar ps l' hn' hk' h2 (agree_tail hn ha)
      refine ⟨L, ?_, fun m kk hm => ?_, i3, by rw [reach_no _ (by simp [hp]), i4], ?_⟩
      · unfold parts; simp [hp, i1]
      · rw [i2 m kk hm]; conv => rhs; unfold acc; rw [hp]
      · unfold hasKw at i5 ⊢; simp [hp, i5]
    | varKw =>
      unfold slots at hs; rw [hp] at hs; obtain ⟨l', h2, rfl⟩ := Option.map_eq_some_iff.1 hs
      obtain ⟨L, i1, i2, i3, i4, i5⟩ := parts_true ph k ex ar ps l' hn' hk' h2 (agree_tail hn ha)
      refine ⟨p :: L, ?_, fun m kk hm => ?_, fun x hx => ?_, by rw [reach_no _ (by simp [hp]), reach_no _ (by simp [hp]), i4], ?_⟩
      · unfold parts; simp [hp, i1]
      · have e1 : ∀ m (L : List (Param U)), acc m (p :: L) [] = acc m L [] := fun m L => by conv => lhs; unfold acc; rw [hp]
        rw [e1, e1, i2 m kk hm]
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact .inr hp
        · exact i3 x hx
      · unfold hasKw; simp [hp]
theorem ex_cons {A : Type} {P : A → Prop} {a : A} {l : List A} : (∃ p ∈ a :: l, P p) ↔ P a ∨ ∃ p ∈ l, P p := by simp
/-- The parameters among the first `n` that take a positional argument and that a keyword may name. -/
def taken (ps : List (Param U)) (n : Nat) (m : List (PStr × U)) : Prop := ∃ p ∈ ps.take n, p.kind = .posKw ∧ has p.name m = true
/-- The parameters of the partial object, from the start: `a` are its positional arguments that are left. -/
theorem parts_false (ph : U) (k ex : List (PStr × U)) (ar : Args U) : ∀ (ps : List (Param U)) (a : List U) (l : List (PStr × Slot U)), Valid ps → ph ∉ a → slots true k ex ps a = some l → Agree ar ps l →
    ∃ r, parts ph k ar false ps = some r ∧ (∀ m kk b, (∀ n, has n kk = (has n m || has n k)) → ((acc m (r.1 ++ r.2) b = true ∧ ¬ taken ps a.length m) ↔ acc kk ps (a ++ b) = true)) ∧
      (∀ n ∈ reach (r.1 ++ r.2), n ∈ reach ps) ∧ (∀ n ∈ reach ps, n ∈ reach (r.1 ++ r.2) ∨ ∃ p ∈ ps.take a.length, p.kind = .posKw ∧ p.name = n) ∧ (hasKw (r.1 ++ r.2) ↔ hasKw ps)
  | [], a, l, _, _, hs, _ => by
    cases a with
    | nil => exact ⟨([], []), rfl, fun m kk b _ => ⟨fun h => h.1, fun h => ⟨h, fun ⟨_, h, _⟩ => by cases h⟩⟩, fun _ h => h, fun _ h => .inl h, Iff.rfl⟩
    | cons x a => simp [slots] at hs
  | p :: ps, a, l, hv, hph, hs, ha => by
    have hn := hv.names
    have hv' := valid_tail hv
    have hn' := hv'.names
    -- the parameter stays as `p` and nothing is taken from here on
    have stay : ∀ (q : Param U) s l', q.kind = p.kind → q.name = p.name → a = [] ∨ p.kind = .varPos → slots true k ex ps [] = some l' → l = (p.name, s) :: l' → parts ph k ar false (p :: ps) = (parts ph k ar false ps).map (fun r => (q :: r.1, r.2)) →
        (∀ (m kk : List (PStr × U)) (L : List (Param U)) (b : List U), (∀ n, has n kk = (has n m || has n k)) → (∀ b, acc m L b = true ↔ acc kk ps b = true) → (acc m (q :: L) b = true ↔ acc kk (p :: ps) (a ++ b) = true)) →
        ∃ r, parts ph k ar false (p :: ps) = some r ∧ (∀ m kk b, (∀ n, has n kk = (has n m || has n k)) → ((acc m (r.1 ++ r.2) b = true ∧ ¬ taken (p :: ps) a.length m) ↔ acc kk (p :: ps) (a ++ b) = true)) ∧
          (∀ n ∈ reach (r.1 ++ r.2), n ∈ reach (p :: ps)) ∧ (∀ n ∈ reach (p :: ps), n ∈ reach (r.1 ++ r.2) ∨ ∃ q ∈ (p :: ps).take a.length, q.kind = .posKw ∧ q.name = n) ∧ (hasKw (r.1 ++ r.2) ↔ hasKw (p :: ps)) := fun q0 s l' hqk hqn hc h2 hl h3 h4 => by
      subst hl
      obtain ⟨r, i1, i2, i3, i4, i5⟩ := parts_false ph k ex ar ps [] l' hv' (by simp) h2 (agree_tail hn ha)
      have nt : ∀ m, ¬ taken (p :: ps) a.length m := fun m ⟨q, h5, h6, _⟩ => by
        rcases hc with rfl | hc
        · cases h5
        · rcases List.mem_cons.1 (List.mem_of_mem_take h5) with rfl | h5
          · rw [hc] at h6; cases h6
          · have := (List.pairwise_cons.1 hv.sorted).1 q h5; rw [hc, h6] at this; exact absurd this.1 (by decide)
      have nt' : ∀ m, ¬ taken ps ([] : List U).length m := fun m ⟨q, h5, _⟩ => by cases h5
      refine ⟨(q0 :: r.1, r.2), by rw [h3, i1]; rfl, fun m kk b hm => ?_, ?_, ?_, ?_⟩
      · have e : ∀ b, acc m (r.1 ++ r.2) b = true ↔ acc kk ps b = true := fun b => ⟨fun h => (i2 m kk b hm).1 ⟨h, nt' m⟩, fun h => ((i2 m kk b hm).2 h).1⟩
        rw [and_iff_left (nt m)]; exact h4 m kk _ b hm e
      · intro n hn2
        by_cases hq : p.kind = .posKw ∨ p.kind = .kwOnly
        · rw [List.cons_append, reach_yes _ (hqk ▸ hq), hqn] at hn2; rw [reach_yes _ hq]
          rcases List.mem_cons.1 hn2 with rfl | h
          · simp
          · exact List.mem_cons_of_mem _ (i3 n h)
        · rw [List.cons_append, reach_no _ (hqk ▸ hq)] at hn2; rw [reach_no _ hq]; exact i3 n hn2
      · intro n hn2; left
        have i4' : ∀ n ∈ reach ps, n ∈ reach (r.1 ++ r.2) := fun n h => (i4 n h).elim id fun ⟨_, h, _⟩ => by cases h
        by_cases hq : p.kind = .posKw ∨ p.kind = .kwOnly
        · rw [reach_yes _ hq] at hn2; rw [List.cons_append, reach_yes _ (hqk ▸ hq), hqn]
          rcases List.mem_cons.1 hn2 with rfl | h
          · simp
          · exact List.mem_cons_of_mem _ (i4' n h)
        · rw [reach_no _ hq] at hn2; rw [List.cons_append, reach_no _ (hqk ▸ hq)]; exact i4' n hn2
      · unfold hasKw at i5 ⊢; rw [List.cons_append]; simp only [ex_cons, i5, hqk]
    -- the parameter took the argument `x`
    have gone : ∀ x a' l', a = x :: a' → (p.kind = .posOnly ∨ p.kind = .posKw ∧ has p.name k = false) → slots true k ex ps a' = some l' → l = (p.name, .given (.one x)) :: l' →
        ∃ r, parts ph k ar false (p :: ps) = some r ∧ (∀ m kk b, (∀ n, has n kk = (has n m || has n k)) → ((acc m (r.1 ++ r.2) b = true ∧ ¬ taken (p :: ps) a.length m) ↔ acc kk (p :: ps) (a ++ b) = true)) ∧
          (∀ n ∈ reach (r.1 ++ r.2), n ∈ reach (p :: ps)) ∧ (∀ n ∈ reach (p :: ps), n ∈ reach (r.1 ++ r.2) ∨ ∃ q ∈ (p :: ps).take a.length, q.kind = .posKw ∧ q.name = n) ∧ (hasKw (r.1 ++ r.2) ↔ hasKw (p :: ps)) := fun x a' l' hx hk h2 hl => by
      subst hx; subst hl
      have hlk := agree_head hn (given_sub ps a' l' h2) ha
      obtain ⟨r, i1, i2, i3, i4, i5⟩ := parts_false ph k ex ar ps a' l' hv' (fun h => hph (List.mem_cons_of_mem _ h)) h2 (agree_tail hn ha)
      have hxp : x ≠ ph := fun e => hph (e ▸ List.mem_cons_self)
      refine ⟨r, ?_, fun m kk b hm => ?_, ?_, ?_, ?_⟩
      · conv => lhs; unfold parts
        dsimp only at hlk ⊢; rw [hlk, i1]; simp [hk, hxp, Slot.got]
      · have ht : taken (p :: ps) (x :: a').length m ↔ (p.kind = .posKw ∧ has p.name m = true) ∨ taken ps a'.length m := by
          unfold taken; rw [List.length_cons, List.take_succ_cons]; simp only [ex_cons]
        rw [ht]
        rcases hk with hk | ⟨hk, hk2⟩
        · have : acc kk (p :: ps) (x :: a' ++ b) = acc kk ps (a' ++ b) := by rw [List.cons_append]; conv => lhs; unfold acc; rw [hk]
          rw [this, ← i2 m kk b hm]; simp [hk]
        · have : acc kk (p :: ps) (x :: a' ++ b) = (!has p.name m && acc kk ps (a' ++ b)) := by rw [List.cons_append]; (conv => lhs; unfold acc; rw [hk]); dsimp only; rw [hm, hk2, Bool.or_false]
          rw [this, Bool.and_eq_true, ← i2 m kk b hm]; cases has p.name m <;> simp [hk]
      · intro n h
        by_cases hq : p.kind = .posKw ∨ p.kind = .kwOnly
        · rw [reach_yes _ hq]; exact List.mem_cons_of_mem _ (i3 n h)
        · rw [reach_no _ hq]; exact i3 n h
      · intro n h
        rw [List.length_cons, List.take_succ_cons]
        have tl : n ∈ reach ps → n ∈ reach (r.1 ++ r.2) ∨ ∃ q ∈ p :: ps.take a'.length, q.kind = .posKw ∧ q.name = n := fun h => (i4 n h).imp id fun ⟨q, h1, h2⟩ => ⟨q, List.mem_cons_of_mem _ h1, h2⟩
        rcases hk with hk | ⟨hk, -⟩
        · rw [reach_no _ (by simp [hk])] at h; exact tl h
        · rw [reach_yes _ (by simp [hk])] at h
          rcases List.mem_cons.1 h with rfl | h
          · exact .inr ⟨p, by simp, hk, rfl⟩
          · exact tl h
      · rw [i5]; unfold hasKw; rcases hk with hk | ⟨hk, -⟩ <;> simp [hk]
    unfold slots at hs
    cases hp : p.kind with
    | posOnly =>
      rw [hp] at hs
      cases a with
      | nil =>
        obtain ⟨s, h1, h0⟩ := Option.bind_eq_some_iff.1 hs; obtain ⟨l', h2, h3⟩ := Option.map_eq_some_iff.1 h0
        have hlk : ar.lookup p.name = none := by rw [agree_head hn (given_sub ps [] l' h2) (h3 ▸ ha), got_none (unf_slot h1)]
        refine stay p s l' rfl rfl (.inl rfl) h2 h3.symm (by rw [parts]; simp [hlk]) fun m kk L b hm e => ?_
        rw [List.nil_append]; unfold acc; rw [hp]
        cases b with
        | nil => simp only [Bool.and_eq_true, e]
        | cons y b => exact e b
      | cons x a' => obtain ⟨l', h2, h3⟩ := Option.map_eq_some_iff.1 hs; exact gone x a' l' rfl (.inl hp) h2 h3.symm
    | posKw =>
      rw [hp] at hs
      cases a with
      | cons x a' =>
        dsimp only at hs
        cases hh : has p.name k with
        | true => rw [hh] at hs; simp at hs
        | false => rw [hh] at hs; simp only [Bool.false_eq_true, if_false] at hs; obtain ⟨l', h2, h3⟩ := Option.map_eq_some_iff.1 hs; exact gone x a' l' rfl (.inr ⟨hp, hh⟩) h2 h3.symm
      | nil =>
        obtain ⟨s, h1, h0⟩ := Option.bind_eq_some_iff.1 hs; obtain ⟨l', h2, h3⟩ := Option.map_eq_some_iff.1 h0
        have hlk := agree_head hn (given_sub ps [] l' h2) (h3 ▸ ha)
        rcases byKw_slot h1 with ⟨hh, v, hv1⟩ | ⟨hh, h4⟩
        · -- from here on all are keyword-only
          subst hv1
          obtain ⟨L, i1, i2, i3, i4, i5⟩ := parts_true ph k ex ar ps l' hn' (posOnly_first hv (by simp [hp])) h2 (agree_tail hn (h3 ▸ ha))
          refine ⟨([], { p with kind := .kwOnly, dflt := some v, id := 0 } :: L), ?_, fun m kk b hm => ?_, ?_, ?_, ?_⟩
          · unfold parts; dsimp only; rw [hlk]; simp [hp, hh, one?, i1, Slot.got]
          · have nt : ¬ taken (p :: ps) ([] : List U).length m := fun ⟨q, h5, _⟩ => by cases h5
            rw [and_iff_left nt, List.nil_append, List.nil_append]
            unfold acc; rw [hp]
            cases b with
            | nil => simp [hm, hh, i2 m kk hm]
            | cons y b => simp [hm, hh]
          · intro n hn2; rw [List.nil_append, reach_yes _ (by simp), i4] at hn2; rw [reach_yes _ (by simp [hp])]; exact hn2
          · intro n hn2; left; rw [List.nil_append, reach_yes _ (by simp), i4]; rw [reach_yes _ (by simp [hp])] at hn2; exact hn2
          · unfold hasKw at i5 ⊢; rw [List.nil_append]; simp [hp, i5]
        · rw [got_none h4] at hlk
          refine stay p s l' rfl rfl (.inl rfl) h2 h3.symm (by rw [parts]; simp [hlk]) fun m kk L b hm e => ?_
          rw [List.nil_append]; unfold acc; rw [hp]
          cases b with
          | nil => simp only [Bool.and_eq_true, e, hm, hh, Bool.or_false]
          | cons y b => simp only [Bool.and_eq_true, e, hm, hh, Bool.or_false]
    | varPos =>
      rw [hp] at hs; obtain ⟨l', h2, h3⟩ := Option.map_eq_some_iff.1 hs
      refine stay p _ l' rfl rfl (.inr hp) h2 h3.symm (by rw [parts]; simp [hp]) fun m kk L b hm e => ?_
      unfold acc; rw [hp]; exact e []
    | kwOnly =>
      rw [hp] at hs
      cases a with
      | cons x a' => cases hs
      | nil =>
        obtain ⟨s, h1, h0⟩ := Option.bind_eq_some_iff.1 hs; obtain ⟨l', h2, h3⟩ := Option.map_eq_some_iff.1 h0
        have hlk := agree_head hn (given_sub ps [] l' h2) (h3 ▸ ha)
        rcases byKw_slot h1 with ⟨hh, v, hv1⟩ | ⟨hh, h4⟩
        · subst hv1
          refine stay { p with dflt := some v, id := 0 } _ l' rfl rfl (.inl rfl) h2 h3.symm (by rw [parts]; simp [hlk, hp, one?, Slot.got]) fun m kk L b hm e => ?_
          rw [List.nil_append]; unfold acc; dsimp only; rw [hp]
          cases b with
          | nil => simp [e, hm, hh]
          | cons y b => exact Iff.rfl
        · rw [got_none h4] at hlk
          refine stay p s l' rfl rfl (.inl rfl) h2 h3.symm (by rw [parts]; simp [hlk]) fun m kk L b hm e => ?_
          rw [List.nil_append]; unfold acc; rw [hp]
          cases b with
          | nil => simp only [Bool.and_eq_true, e, hm, hh, Bool.or_false]
          | cons y b => exact Iff.rfl
    | varKw =>
      rw [hp] at hs
      cases a with
      | cons x a' => cases hs
      | nil =>
        obtain ⟨l', h2, h3⟩ := Option.map_eq_some_iff.1 hs
        refine stay p _ l' rfl rfl (.inl rfl) h2 h3.symm (by rw [parts]; simp [hp]) fun m kk L b hm e => ?_
        rw [List.nil_append]; unfold acc; rw [hp]
        cases b with
        | nil => exact e []
        | cons y b => exact Iff.rfl
theorem withParams_ok {s g : Sig U} {ps : List (Param U)} (h : withParams s ps = .ok g) : g.params = ps := by
  unfold withParams at h
  rcases (build_iff ps none _).2 rfl with ⟨_, _, _, _, _, _, _, h1⟩ | ⟨_, _, h1⟩
  · rw [h1] at h; cases h
  · rw [h1 rfl] at h; cases h; rfl
/-- `g` is the signature of `partial(f, *args, **kw)`, for a function `f` with the parameters of `s`, and no argument is `Placeholder`. The partial object accepts the call `(*b, **m)` exactly if `g` does, and no keyword of `m` names a positional-or-keyword parameter of `f` that an argument of `args` has filled. Hypotheses: no keyword of the
partial object names an omitted positional-only parameter without a default, or behind another omitted one that none names. -/
def PartialLaw : Prop := ∀ (U : Type) (_ : DecidableEq U) (ph : U) (text : PStr) (s g : Sig U) (args : List U) (kw : List (PStr × U)), Valid s.params → ph ∉ args → PosOk true kw s.params args → getPartial ph text s args kw [] = .ok g →
  ∀ (b : List U) (m : List (PStr × U)), (call false s.params (args ++ b) (update m kw)).isSome = true ↔ (call false g.params b m).isSome = true ∧ ¬ taken s.params args.length m
theorem partialLaw_proven : PartialLaw := by
  intro U _ ph text s g args kw hv hph hp hg b m
  rw [partial_is ph text s args kw [] hv.names, List.nil_append] at hg
  have hb := bind_call true s.params args kw hv hp
  cases h : bind true s.params args kw with
  | error e => rw [h] at hg; cases hg
  | ok ar =>
    rw [h] at hg hb; dsimp only at hg
    obtain ⟨l, h1, h2⟩ := Option.map_eq_some_iff.1 hb.symm
    unfold call at h1
    split at h1
    · cases h1
    rename_i hx
    obtain ⟨r, i1, i2, i3, i4, i5⟩ := parts_false ph kw _ ar s.params args l hv hph h1 (fun n _ => by rw [← h2])
    rw [i1] at hg
    rw [withParams_ok hg, call_acc, call_acc]
    have hm : ∀ n, has n (update m kw) = (has n m || has n kw) := fun n => has_update n m kw
    have hkw : (∀ x ∈ kw, x.1 ∈ reach s.params) ∨ hasKw s.params := by
      by_cases h3 : hasKw s.params
      · exact .inr h3
      · left
        have h4 : extra s.params kw = [] := Classical.byContradiction fun h4 => hx ⟨h4, by unfold hasKw at h3; simpa using h3⟩
        intro x h5; unfold extra at h4; simpa using List.filter_eq_nil_iff.1 h4 x h5
    have key : ∀ (d : List (PStr × U)) (n : PStr), has n d = true → ∃ x ∈ d, x.1 = n := fun d n h => by
      have : n ∈ d.map (·.1) := Classical.byContradiction fun h' => by rw [has_false.2 h'] at h; cases h
      obtain ⟨x, h5, h6⟩ := List.mem_map.1 this; exact ⟨x, h5, h6⟩
    have ex : ¬ taken s.params args.length m → (((∀ x ∈ update m kw, x.1 ∈ reach s.params) ∨ hasKw s.params) ↔ ((∀ x ∈ m, x.1 ∈ reach (r.1 ++ r.2)) ∨ hasKw (r.1 ++ r.2))) := fun ht => by
      rw [i5]
      by_cases h3 : hasKw s.params
      · simp [h3]
      · have hkw := hkw.resolve_right h3
        simp only [h3, or_false]
        constructor
        · intro H x hxm
          have : has x.1 (update m kw) = true := by rw [hm, mem_has hxm]; rfl
          obtain ⟨y, h5, h6⟩ := key _ _ this
          rcases i4 x.1 (h6 ▸ H y h5) with h7 | ⟨q, h7, h8, h9⟩
          · exact h7
          · exact absurd ⟨q, h7, h8, h9 ▸ mem_has hxm⟩ ht
        · intro H x hxm
          have := mem_has hxm; rw [hm, Bool.or_eq_true] at this
          rcases this with h5 | h5
          · obtain ⟨y, h5, h6⟩ := key _ _ h5; exact h6 ▸ i3 _ (H y h5)
          · obtain ⟨y, h5, h6⟩ := key _ _ h5; exact h6 ▸ hkw y h5
    rw [← i2 m _ b hm]
    constructor
    · rintro ⟨⟨h3, h4⟩, h5⟩; exact ⟨⟨h3, (ex h4).1 h5⟩, h4⟩
    · rintro ⟨⟨h3, h5⟩, h4⟩; exact ⟨⟨h3, h4⟩, (ex h4).2 h5⟩
end
end PyLean.CoreLibs.InspectMod
