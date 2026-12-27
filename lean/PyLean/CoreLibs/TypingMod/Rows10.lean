import PyLean.CoreLibs.TypingMod.Rows9
import PyLean.CoreLibs.TypingMod.Eval

/-! What the registry names for Lib/typing.py, tenth part: `_tp_cache`, `_generic_init_subclass`, `_eval_type`, `evaluate_forward_ref`. -/

namespace PyLean.CoreLibs.TypingMod

open PyLean.CoreLibs.Cli (PStr cs)
open PyLean.CoreLibs.InspectMod (OnlyP notOnlyP)

/-! ### `_tp_cache` -/

/-- The cache before the call, the number of calls of the function before it, and the argument. -/
abbrev CacheIn (α β : Type) := List (α × β) × Nat × α
/-- With an equal key in the cache its value, and no call; the entry becomes the first. Without one the function is called; a value goes to the front of the cache, which keeps 128. A TypeError, of the hash or of the function, is not looked at: the function is called (again), what it gives now, a value or an exception, is the result, and it is not kept. Another exception passes, and nothing is kept. -/
def CacheIs {α β : Type} (hash : α → Option Er) (eq : α → α → Bool) (func : Nat → α → R β) (i : CacheIn α β) (r : R β × List (α × β) × Nat) : Prop :=
  (∀ t, hash i.2.2 = some ("TypeError", t) → r = (func i.2.1 i.2.2, i.1, i.2.1 + 1)) ∧
  (∀ c t, hash i.2.2 = some (c, t) → c ≠ "TypeError" → r = (.error (c, t), i.1, i.2.1)) ∧
  (hash i.2.2 = none → (∀ u p v, i.1 = u ++ p :: v → (∀ q ∈ u, eq q.1 i.2.2 = false) → eq p.1 i.2.2 = true → r = (.ok p.2, p :: (u ++ v), i.2.1)) ∧
    ((∀ q ∈ i.1, eq q.1 i.2.2 = false) → (∀ v, func i.2.1 i.2.2 = .ok v → r = (.ok v, ((i.2.2, v) :: i.1).take 128, i.2.1 + 1)) ∧
      (∀ t, func i.2.1 i.2.2 = .error ("TypeError", t) → r = (func (i.2.1 + 1) i.2.2, i.1, i.2.1 + 2)) ∧
      (∀ c t, func i.2.1 i.2.2 = .error (c, t) → c ≠ "TypeError" → r = (.error (c, t), i.1, i.2.1 + 1))))
theorem cacheE {α β : Type} (hash : α → Option Er) (eq : α → α → Bool) (func : Nat → α → R β) : OnlyP (CacheIs hash eq func) (fun i => tpInner hash eq func i.1 i.2.1 i.2.2) := by
  rintro ⟨cache, k, a⟩ r; unfold CacheIs tpInner; dsimp only
  cases hh : hash a with
  | some e =>
    obtain ⟨c, t⟩ := e; dsimp only
    by_cases h : c = "TypeError"
    · subst h; simp
    · simp [h]
  | none =>
    simp only [reduceCtorEq, false_implies, implies_true, true_implies, true_and]
    rcases hf : cache.find? (fun p => eq p.1 a) with _ | p
    · have hn : ∀ q ∈ cache, eq q.1 a = false := fun q hq => by have := List.find?_eq_none.1 hf q hq; simpa using this
      have h0 : ∀ P : Prop, ((∀ u p v, cache = u ++ p :: v → (∀ q ∈ u, eq q.1 a = false) → eq p.1 a = true → r = (.ok p.2, p :: (u ++ v), k)) ∧ ((∀ q ∈ cache, eq q.1 a = false) → P)) ↔ P := fun P =>
        ⟨fun h => h.2 hn, fun h => ⟨fun u p v e _ h3 => (by rw [hn p (by rw [e]; simp)] at h3; cases h3), fun _ => h⟩⟩
      rw [h0]; simp only [hf]
      cases func k a with
      | ok v => simp
      | error e =>
        obtain ⟨c, t⟩ := e; dsimp only
        by_cases h : c = "TypeError"
        · subst h; simp
        · simp [h]
    · obtain ⟨h1, u, v, e, h2⟩ := List.find?_eq_some_iff_append.1 hf
      have h2' : ∀ q ∈ u, eq q.1 a = false := fun q hq => by simpa using h2 q hq
      have he : cache.eraseP (fun p => eq p.1 a) = u ++ v := by
        rw [e, List.eraseP_append_right _ (fun q hq => by rw [h2' q hq]; decide), List.eraseP_cons_of_pos (p := fun q : α × β => eq q.1 a) h1]
      simp only [hf]; rw [he]
      constructor
      · intro h; exact h.1 u p v e h2' h1
      · rintro rfl
        refine ⟨fun u' p' v' e' h2'' h1' => ?_, fun h => by rw [h p (by rw [e]; simp)] at h1; cases h1⟩
        have : u = u' ∧ p = p' ∧ v = v' := by
          rw [e] at e'; clear hf e he
          induction u generalizing u' with
          | nil => cases u' with
            | nil => cases e'; exact ⟨rfl, rfl, rfl⟩
            | cons x u' => cases e'; rw [h2'' p (by simp)] at h1; cases h1
          | cons y u ih => cases u' with
            | nil => cases e'; rw [h2' p' (by simp)] at h1'; cases h1'
            | cons x u' =>
              rw [List.cons_append, List.cons_append] at e'; injection e' with e1 e2
              have := ih (fun q hq => h2 q (.tail _ hq)) (fun q hq => h2' q (.tail _ hq)) u' e2 (fun q hq => h2'' q (.tail _ hq))
              exact ⟨by rw [e1, this.1], this.2⟩
        rw [this.1, this.2.1, this.2.2]
/-- The k-th call: a TypeError for 0 and even k, a ValueError for 1. -/
def fT (k a : Nat) : R Nat := if a = 0 ∧ k % 2 = 0 then .error ("TypeError", cs "t") else if a = 1 then .error ("ValueError", cs "v") else .ok (k + a)
abbrev CR := R Nat × List (Nat × Nat) × Nat
/-- Wrong: no cache; an exception is not tried again; each exception is tried again; the value of the second call is kept; an exception of the hash passes; the old entry stays at its place; the cache has no limit. -/
theorem cacheWrong : let S := CacheIs h10 eq10 fT; let f := fun (i : CacheIn Nat Nat) => (tpInner h10 eq10 fT i.1 i.2.1 i.2.2 : CR)
    ¬ OnlyP S (fun i => (fT i.2.1 i.2.2, i.1, i.2.1 + 1)) ∧ ¬ OnlyP S (fun i => match fT i.2.1 i.2.2 with | .error e => (.error e, i.1, i.2.1 + 1) | _ => f i) ∧ ¬ OnlyP S (fun i => match f i with | (.error _, c, _) => (fT (i.2.1 + 1) i.2.2, c, i.2.1 + 2) | r => r) ∧
    ¬ OnlyP S (fun i => match f i with | (.ok v, c, k) => if k = i.2.1 + 2 then (.ok v, (i.2.2, v) :: c, k) else (.ok v, c, k) | r => r) ∧ ¬ OnlyP S (fun i => match h10 i.2.2 with | some e => (.error e, i.1, i.2.1) | none => f i) ∧
    ¬ OnlyP S (fun i => match i.1.find? (fun p => eq10 p.1 i.2.2) with | some p => (.ok p.2, i.1, i.2.1) | none => f i) ∧ ¬ OnlyP S (fun i => if i.1.length ≥ 128 then (.ok (i.2.1 + i.2.2), (i.2.2, i.2.1 + i.2.2) :: i.1, i.2.1 + 1) else f i) :=
  ⟨notOnlyP (cacheE h10 eq10 fT) ([(5, 9)], 0, 5) (by decide +kernel), notOnlyP (cacheE h10 eq10 fT) ([], 0, 0) (by decide +kernel), notOnlyP (cacheE h10 eq10 fT) ([], 0, 1) (by decide +kernel), notOnlyP (cacheE h10 eq10 fT) ([], 0, 0) (by decide +kernel), notOnlyP (cacheE h10 eq10 fT) ([], 0, 100) (by decide +kernel),
    notOnlyP (cacheE h10 eq10 fT) ([(4, 1), (5, 9)], 0, 5) (by decide +kernel), notOnlyP (cacheE h10 eq10 fT) (List.replicate 128 (4, 1), 0, 5) (by decide +kernel)⟩
def CacheRow : Prop := (∀ (α β : Type) (hash : α → Option Er) (eq : α → α → Bool) (func : Nat → α → R β), OnlyP (CacheIs hash eq func) (fun i => tpInner hash eq func i.1 i.2.1 i.2.2)) ∧ (type_of% cacheWrong)
theorem cacheRow_proven : CacheRow := ⟨fun _ _ => cacheE, cacheWrong⟩

/-! ### `_generic_init_subclass` -/

variable (E : Env)
/-- `Generic[...]` or `Protocol[...]`. -/
def IsBase (a : Ob) : Prop := (∃ k l n b, a = .gen k generic l n b ∨ a = .gen k protocol l n b) ∨ ∃ m, a = .ann generic m ∨ a = .ann protocol m
/-- The texts of type parameters, joined by a comma and a blank. -/
def names (l : List Ob) : PStr := initSub.joinC (l.map fun t => E.pRep (paramId t))
/-- `super().__init_subclass__(...)` first. Then a TypeError for `Generic` among the bases as they were written, or, if these are not kept, among `__bases__`, but not for the class Protocol and for a TypedDict. Without written bases no type parameters. Else those of `_collect_type_parameters` with `validate_all`; with one `Generic[...]` or `Protocol[...]` among the bases its own ones, and a TypeError if one of the others is not among them; two of these are a TypeError. -/
def InitIs (s : Sub) (r : R (List Ob)) : Prop := After s.sup r fun _ =>
  let bad := (∃ l, s.orig = some l ∧ generic ∈ l) ∨ (s.orig = none ∧ s.inBases = true ∧ s.named = false ∧ s.typed = false)
  (bad → r = .error ("TypeError", cs "Cannot inherit from plain Generic")) ∧
  (¬ bad → (s.orig = none → r = .ok []) ∧ ∀ l, s.orig = some l → ∀ m, CollectIs E (true, true, l) m → After m r fun ts =>
    ((∀ b ∈ l, ¬ IsBase b) → r = .ok ts) ∧
    (∀ u g v, l = u ++ g :: v → IsBase g → (∀ b ∈ u, ¬ IsBase b) → ((∃ b ∈ v, IsBase b) → r = .error ("TypeError", cs "Cannot inherit from Generic[...] multiple times.")) ∧
      ((∀ b ∈ v, ¬ IsBase b) → ((∀ t ∈ ts, t ∈ params E g) → r = .ok (params E g)) ∧
        ((∃ t ∈ ts, t ∉ params E g) → r = .error ("TypeError", cs "Some type variables (" ++ names E (ts.filter fun t => decide (t ∉ params E g)) ++ cs ") are not listed in " ++ originName g ++ cs "[" ++ names E (params E g) ++ cs "]")))))
theorem genBase_iff (a : Ob) : genBase a = true ↔ IsBase a := by
  constructor
  · intro h; cases a with
    | gen k o l n b =>
      rcases (by simpa [genBase, isGP] using h : o = generic ∨ o = protocol) with rfl | rfl
      · exact .inl ⟨k, l, n, b, .inl rfl⟩
      · exact .inl ⟨k, l, n, b, .inr rfl⟩
    | ann o m =>
      rcases (by simpa [genBase, isGP] using h : o = generic ∨ o = protocol) with rfl | rfl
      · exact .inr ⟨m, .inl rfl⟩
      · exact .inr ⟨m, .inr rfl⟩
    | _ => cases h
  · rintro (⟨_, _, _, _, h | h⟩ | ⟨_, h | h⟩) <;> subst h <;> rfl
theorem filter_none {l : List Ob} (h : ∀ b ∈ l, ¬ IsBase b) : l.filter genBase = [] := List.filter_eq_nil_iff.2 fun b hb => fun k => h b hb ((genBase_iff b).1 k)
theorem initE : OnlyP (InitIs E) (initSub E) := by
  rintro ⟨sup, orig, inb, nm, td⟩ r; unfold InitIs initSub; dsimp only
  rw [← after_iff]; refine after_congr fun _ => ?_
  cases orig with
  | none =>
    by_cases h : inb = true ∧ nm = false ∧ td = false
    · obtain ⟨rfl, rfl, rfl⟩ := h; simp [tErr]
    · have h' : (inb && !nm && !td) = false := by cases inb <;> cases nm <;> cases td <;> simp_all
      simp [h, h']; rfl
  | some l =>
    dsimp only
    by_cases h : generic ∈ l
    · have h' : l.contains generic = true := by simpa using h
      rw [if_pos h']; simp [h, tErr]
    · have h' : ¬ l.contains generic = true := by simpa using h
      rw [if_neg h']
      simp only [Option.some.injEq, exists_eq_left', h, reduceCtorEq, false_and, or_self, false_implies, not_false_eq_true, true_implies, true_and, forall_eq']
      rw [viaE (collectE E) (true, true, l) fun m => After m r _, ← after_iff]; refine after_congr fun ts => ?_
      by_cases hb : ∀ b ∈ l, ¬ IsBase b
      · rw [filter_none hb]
        exact ⟨fun k => k.1 hb, fun k => ⟨fun _ => k, fun u g v e hg _ => absurd hg (hb g (by rw [e]; simp))⟩⟩
      · have : ∃ u g v, l = u ++ g :: v ∧ IsBase g ∧ ∀ b ∈ u, ¬ IsBase b := by
          clear h h'; induction l with
          | nil => exact absurd (fun _ h => by cases h) hb
          | cons a l ih =>
            by_cases ha : IsBase a
            · exact ⟨[], a, l, rfl, ha, fun _ h => by cases h⟩
            · obtain ⟨u, g, v, e, h1, h2⟩ := ih fun k => hb fun b hb => by
                rcases List.mem_cons.1 hb with rfl | hb
                · exact ha
                · exact k b hb
              exact ⟨a :: u, g, v, by rw [e]; rfl, h1, fun b hb => by
                rcases List.mem_cons.1 hb with rfl | hb
                · exact ha
                · exact h2 b hb⟩
        obtain ⟨u, g, v, rfl, hg, hu⟩ := this
        have huniq : ∀ u' g' v', u ++ g :: v = u' ++ g' :: v' → IsBase g' → (∀ b ∈ u', ¬ IsBase b) → u = u' ∧ g = g' ∧ v = v' := by
          clear h h' hb; induction u with
          | nil => intro u' g' v' e h1 h2; cases u' with
            | nil => cases e; exact ⟨rfl, rfl, rfl⟩
            | cons x u' => cases e; exact absurd hg (h2 g (by simp))
          | cons y u ih => intro u' g' v' e h1 h2; cases u' with
            | nil => cases e; exact absurd h1 (hu _ (by simp))
            | cons x u' =>
              rw [List.cons_append, List.cons_append] at e; injection e with e1 e2
              have := ih (fun b hb => hu b (.tail _ hb)) u' g' v' e2 h1 fun b hb => h2 b (.tail _ hb)
              exact ⟨by rw [e1, this.1], this.2⟩
        refine Iff.trans ⟨fun k => k.2 u g v rfl hg hu, fun k => ⟨fun h => absurd h hb, fun u' g' v' e h1 h2 => by obtain ⟨rfl, rfl, rfl⟩ := huniq u' g' v' e h1 h2; exact k⟩⟩ ?_
        rw [List.filter_append, filter_none hu, List.nil_append, List.filter_cons_of_pos ((genBase_iff g).2 hg)]
        by_cases hv : ∀ b ∈ v, ¬ IsBase b
        · rw [filter_none hv]; dsimp only
          have hv' : ¬ ∃ b ∈ v, IsBase b := fun ⟨b, h1, h2⟩ => hv b h1 h2
          refine Iff.trans ⟨fun k => k.2 hv, fun k => ⟨fun h => absurd h hv', fun _ => k⟩⟩ ?_
          have e1 : (ts.all ((params E g).contains ·)) = true ↔ ∀ t ∈ ts, t ∈ params E g := by simp
          have e2 : (∃ t ∈ ts, t ∉ params E g) ↔ ¬ (∀ t ∈ ts, t ∈ params E g) := by simp
          have e3 : (ts.filter fun t => !(params E g).contains t) = ts.filter fun t => decide (t ∉ params E g) := List.filter_congr fun t _ => by simp
          rw [e2, e3]
          by_cases ha : ∀ t ∈ ts, t ∈ params E g
          · rw [if_neg fun k => k (e1.2 ha)]; exact ⟨fun k => k.1 ha, fun k => ⟨fun _ => k, fun h => absurd ha h⟩⟩
          · rw [if_pos fun k => ha (e1.1 k)]; exact ⟨fun k => k.2 ha, fun k => ⟨fun h => absurd h ha, fun _ => k⟩⟩
        · have hv' : ∃ b ∈ v, IsBase b := Classical.byContradiction fun k => hv fun b h1 h2 => k ⟨b, h1, h2⟩
          refine Iff.trans ⟨fun k => k.1 hv', fun k => ⟨fun _ => k, fun h => absurd h hv⟩⟩ ?_
          cases hf : v.filter genBase with
          | nil => obtain ⟨b, h1, h2⟩ := hv'; exact absurd ((genBase_iff b).2 h2) (List.filter_eq_nil_iff.1 hf b h1)
          | cons a w => rfl
def subI (l : List Ob) : Sub := ⟨.ok (), some l, true, false, false⟩
/-- Wrong: `super` is not called; plain Generic is good; `Generic` among `__bases__` is good; it is bad for a TypedDict too; the parameters of all bases, in place of those of `Generic[...]`; one that is not listed is good; the first of two `Generic[...]` counts. -/
theorem initWrong2 : let S := InitIs E0; let f := initSub E0
    ¬ OnlyP S (fun s => f { s with sup := .ok () }) ∧ ¬ OnlyP S (fun s => f { s with orig := s.orig.map (·.filter (· != generic)) }) ∧ ¬ OnlyP S (fun s => f { s with inBases := false }) ∧ ¬ OnlyP S (fun s => f { s with typed := false }) ∧
    ¬ OnlyP S (fun s => do let _ ← f s; collect E0 true true (s.orig.getD [])) ∧ ¬ OnlyP S (fun s => match f s with | .error _ => .ok [] | r => r) ∧ ¬ OnlyP S (fun s => f { s with orig := s.orig.map (·.take 1) }) :=
  ⟨notOnlyP (initE E0) { subI [] with sup := .error ("ValueError", []) } (by decide +kernel), notOnlyP (initE E0) (subI [generic]) (by decide +kernel), notOnlyP (initE E0) { subI [] with orig := none } (by decide +kernel), notOnlyP (initE E0) { subI [] with orig := none, typed := true } (by decide +kernel),
    notOnlyP (initE E0) (subI [gI c20 [.tv 1], gI generic [.tv 2, .tv 1]]) (by decide +kernel), notOnlyP (initE E0) (subI [gI c20 [.tv 1], gI generic [.tv 2]]) (by decide +kernel), notOnlyP (initE E0) (subI [gI generic [.tv 1], gI protocol [.tv 1]]) (by decide +kernel)⟩
def InitSubRow : Prop := (∀ E : Env, OnlyP (InitIs E) (initSub E)) ∧ (type_of% initWrong2)
theorem initSubRow_proven : InitSubRow := ⟨initE, initWrong2⟩
end PyLean.CoreLibs.TypingMod
