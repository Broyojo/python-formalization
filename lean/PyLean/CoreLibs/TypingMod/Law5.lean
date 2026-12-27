import PyLean.CoreLibs.TypingMod.Law4

/-! Laws for Lib/typing.py: the equality of Union and Literal, the registered overloads, the merge of the annotations of a class, and the arguments for a TypeVarTuple. -/

namespace PyLean.CoreLibs.TypingMod.Law

open PyLean.CoreLibs.Cli (PStr cs)

variable (E : Env)

/-! ### Union and Literal are sets -/

/-- What `Union[...]` takes for its arguments: those of a union in its place, each as it is checked. -/
def Members (l : List Ob) (ps : List Ob) : Prop := ∃ qs, (l.mapM fun a => (match a with | .union m => m | a => [a]).mapM (unionCheck E)) = .ok qs ∧ ps = qs.flatten
/-- Two unions are equal exactly if each member of one is equal to one of the other; where Union gives the only member, the same is so. The members have a hash, and none is a union. -/
def UnionSets : Prop := ∀ l m ps qs a b, Members E l ps → Members E m qs → (∀ x ∈ ps ++ qs, hashErr E x = none ∧ ∀ u, x ≠ .union u) → unionOf E l = .ok a → unionOf E m = .ok b →
  (oeq a b = true ↔ Same (fun x y => oeq x y = true) ps qs)
theorem firsts_distinct {α : Type} {eq : α → α → Bool} (h : Equiv eq) (l : List α) : (firstItems eq l).Pairwise fun a b => eq a b = false := by
  induction l using snocInd with
  | h0 => exact .nil
  | h1 l x ih =>
    rw [firstItems_snoc]; split
    · rw [List.append_nil]; exact ih
    · rename_i hx; refine List.pairwise_append.2 ⟨ih, by simp, fun a ha b hb => ?_⟩
      rw [List.mem_singleton.1 hb]; cases he : eq a x with
      | false => rfl
      | true => exact absurd ((firstItems_any h l x).symm.trans (List.any_eq_true.2 ⟨a, ha, h.symm _ _ he⟩)) hx
theorem firsts_mem {α : Type} (eq : α → α → Bool) (l : List α) : ∀ x ∈ firstItems eq l, x ∈ l := by
  induction l using snocInd with
  | h0 => exact fun _ h => h
  | h1 l x ih =>
    intro y hy; rw [firstItems_snoc] at hy; rcases List.mem_append.1 hy with h | h
    · exact List.mem_append_left _ (ih y h)
    · split at h
      · cases h
      · exact List.mem_append_right _ h
theorem firsts_same {eq : Ob → Ob → Bool} (h : Equiv eq) (l : List Ob) : Same (fun a b => eq a b = true) l (firstItems eq l) :=
  ⟨fun a ha => by
    obtain ⟨b, hb, hab⟩ := List.any_eq_true.1 ((firstItems_any h l a).trans (List.any_eq_true.2 ⟨a, ha, h.refl a⟩)); exact ⟨b, hb, hab⟩, fun b hb => ⟨b, firsts_mem eq l b hb, h.refl b⟩⟩
theorem same_mono {P R : Ob → Ob → Prop} (h : ∀ a b, P a b → R a b) {l m : List Ob} (k : Same P l m) : Same R l m :=
  ⟨fun a ha => (k.1 a ha).elim fun b hb => ⟨b, hb.1, h _ _ hb.2⟩, fun a ha => (k.2 a ha).elim fun b hb => ⟨b, hb.1, h _ _ hb.2⟩⟩
theorem union_ne (x : Ob) (u : List Ob) (h : ∀ u, x ≠ .union u) : ¬ oeq x (.union u) = true := fun k => by
  rw [oeq_step] at k; cases x <;> simp [Step] at k; exact h _ rfl
theorem unionSets : UnionSets E := by
  intro l m ps qs a b ⟨ps', hp, ep⟩ ⟨qs', hq, eq⟩ hh ha hb
  have T := fun a b c => oeqEquiv.trans a b c
  have S := fun a b => oeqEquiv.symm a b
  -- `K` is the relation by which an argument is there already
  let K : Ob → Ob → Bool := fun a b => oeq a b && ((hashErr E a).isSome == (hashErr E b).isSome)
  have hK : ∀ a b, K a b = true → oeq a b = true := fun a b h => (Bool.and_eq_true _ _ ▸ h : _ ∧ _).1
  have side : ∀ l ps ps' a, (l.mapM fun a => (match a with | .union m => m | a => [a]).mapM (unionCheck E)) = .ok ps' → ps = ps'.flatten → unionOf E l = .ok a → ∃ d, Same (fun x y => oeq x y = true) ps d ∧ (∀ x ∈ d, x ∈ ps) ∧ d.Pairwise (fun a b => K a b = false) ∧
      ((∃ x, d = [x] ∧ a = x) ∨ (d.length ≥ 2 ∧ a = .union d)) := fun l ps ps' a hp e ha => by
    have h1 := ((unionE E l (.ok a)).2 ha.symm).2 _ hp _ rfl
    refine ⟨firstItems K ps, same_mono hK (firsts_same (keyEquiv E) ps), firsts_mem _ _, firsts_distinct (keyEquiv E) ps, ?_⟩
    rw [← e] at h1
    match hd : firstItems K ps with
    | [] => have := h1.1 hd; cases this
    | [x] => have := h1.2.1 x hd; cases this; exact .inl ⟨_, rfl, rfl⟩
    | x :: y :: d => have := h1.2.2 (by show (firstItems K ps).length ≥ 2; rw [hd]; simp); right; refine ⟨by simp, ?_⟩; injection this with this; rw [this]; exact congrArg _ hd
  obtain ⟨d, h1, h2, h3, h4⟩ := side l ps ps' a hp ep ha
  obtain ⟨d', h1', h2', h3', h4'⟩ := side m qs qs' b hq eq hb
  have hs : Same (fun x y => oeq x y = true) ps qs ↔ Same (fun x y => oeq x y = true) d d' :=
    ⟨fun h => same_trans T (same_trans T (same_symm S h1) h) h1', fun h => same_trans T (same_trans T h1 h) (same_symm S h1')⟩
  rw [hs]
  have two : ∀ (x : Ob) (e : List Ob), e.length ≥ 2 → e.Pairwise (fun a b => K a b = false) → (∀ y ∈ e, hashErr E y = none) → ¬ (∀ y ∈ e, oeq x y = true) := fun x e hl hp hn k => by
    match e, hl with
    | y :: z :: e, _ =>
      have h5 := (List.pairwise_cons.1 hp).1 z (.head _)
      have h6 : oeq y z = true := T _ _ _ (S _ _ (k y (.head _))) (k z (.tail _ (.head _)))
      simp [K, h6, hn y (.head _), hn z (.tail _ (.head _))] at h5
  rcases h4 with ⟨x, rfl, rfl⟩ | ⟨hl, rfl⟩ <;> rcases h4' with ⟨y, rfl, rfl⟩ | ⟨hl', rfl⟩
  · simp [Same]
  · refine iff_of_false (union_ne _ _ (hh a (List.mem_append_left _ (h2 a (.head _)))).2) fun h => ?_
    exact two a d' hl' h3' (fun y hy => (hh y (List.mem_append_right _ (h2' y hy))).1) fun y hy => by obtain ⟨z, hz, h⟩ := h.2 y hy; rw [List.mem_singleton.1 hz] at h; exact h
  · refine iff_of_false (fun h => union_ne _ _ (hh b (List.mem_append_right _ (h2' b (.head _)))).2 (S _ _ h)) fun h => ?_
    exact two b d hl h3 (fun y hy => (hh y (List.mem_append_left _ (h2 y hy))).1) fun y hy => by obtain ⟨z, hz, h⟩ := h.1 y hy; rw [List.mem_singleton.1 hz] at h; exact S _ _ h
  · rw [oeq_step]; rfl
/-- The same value with the same type: 1, True and 1.0 are three. -/
def SameLit (a b : Ob) : Prop := oeq a b = true ∧ sameTy a b = true
/-- `Literal[p...]` and `Literal[q...]`, where the arguments of an inner Literal are in its place and each value has a hash: they can be compared, they are equal exactly if they have the same values with the same types, and equal ones have one hash, for each hash of sets. `_TypingEllipsis`, which becomes `...`, is no such value. -/
def LiteralSets : Prop := ∀ (H : List Ob → Int), (∀ l m, Same SameLit l m → H l = H m) → ∀ ps qs a b, literalForm E "Literal" ps = .ok a → literalForm E "Literal" qs = .ok b → (∀ x ∈ flattenLit ps ++ flattenLit qs, hashErr E x = none ∧ x ≠ typingEll) →
  ∃ l m r, a = .gen .literal (.form "Literal") l none true ∧ b = .gen .literal (.form "Literal") m none true ∧ litEq E l m = .ok r ∧ (r = true ↔ Same SameLit (flattenLit ps) (flattenLit qs)) ∧ (r = true → litHash E H l = litHash E H m)
theorem literal_args (ps : List Ob) (a : Ob) (h : literalForm E "Literal" ps = .ok a) (hh : ∀ x ∈ flattenLit ps, hashErr E x = none ∧ x ≠ typingEll) :
    a = .gen .literal (.form "Literal") (firstItems pairEq (flattenLit ps)) none true := by
  unfold literalForm dedup at h
  rw [List.findSome?_eq_none_iff.2 fun x hx => (hh x hx).1] at h
  rw [show firstsBy pairEq [] (flattenLit ps) = _ from firstsBy_eq pairEquiv _] at h
  have h1 : (do let d ← (Except.ok (.inl (firstItems pairEq (flattenLit ps))) : R (List Ob ⊕ List Ob)); mkGen E .literal (.form "Literal") (match d with | .inl l | .inr l => l)) = .ok a := h
  rw [okB] at h1; dsimp only at h1; unfold mkGen at h1
  cases hc : collect E (isGP (.form "Literal")) false (firstItems pairEq (flattenLit ps)) with
  | error e => rw [hc] at h1; cases h1
  | ok c =>
    rw [hc, okB] at h1; injection h1 with h1; rw [← h1]; congr 1
    exact (List.map_congr_left fun x hx => if_neg (hh x (firsts_mem _ _ x hx)).2).trans (List.map_id _)
theorem literalSets : LiteralSets E := by
  intro H hH ps qs a b ha hb hh
  have h1 := literal_args E ps a ha fun x hx => hh x (List.mem_append_left _ hx)
  have h2 := literal_args E qs b hb fun x hx => hh x (List.mem_append_right _ hx)
  have hn : ∀ x ∈ firstItems pairEq (flattenLit ps) ++ firstItems pairEq (flattenLit qs), hashErr E x = none := fun x hx => (hh x ((List.mem_append.1 hx).elim (fun h => List.mem_append_left _ (firsts_mem _ _ x h)) fun h => List.mem_append_right _ (firsts_mem _ _ x h))).1
  obtain ⟨r, e, hr⟩ := ((litEqE E (firstItems pairEq (flattenLit ps), firstItems pairEq (flattenLit qs)) _).2 rfl).2 hn
  refine ⟨_, _, r, h1, h2, e, hr.trans ?_, fun h => litAgree E H hH _ _ (h ▸ e)⟩
  have hp : ∀ a b, pairEq a b = true ↔ SameLit a b := fun a b => by unfold pairEq SameLit; rw [Bool.and_eq_true]
  have T : ∀ a b c, SameLit a b → SameLit b c → SameLit a c := fun a b c h k => (hp a c).1 (pairEquiv.trans a b c ((hp a b).2 h) ((hp b c).2 k))
  have S : ∀ a b, SameLit a b → SameLit b a := fun a b h => (hp b a).1 (pairEquiv.symm a b ((hp a b).2 h))
  have F := fun l => same_mono (fun a b => (hp a b).1) (firsts_same pairEquiv l)
  exact ⟨fun h => same_trans T (same_trans T (F _) h) (same_symm S (F _)), fun h => same_trans T (same_trans T (same_symm S (F _)) h) (F _)⟩
def v1 (t : Nat) : Ob := .val 1 t
/-- Wrong: two unions are equal if they have the same members in the same order; two Literals if the values are equal, whatever their types are; or if the values are the same in the same order. -/
theorem setsWrong : (¬ ∀ l m a b, unionOf E0 l = .ok a → unionOf E0 m = .ok b → (oeq a b = true ↔ Each (fun x y => oeq x y = true) l m)) ∧
    (¬ ∀ ps qs a b, literalForm E0 "Literal" ps = .ok a → literalForm E0 "Literal" qs = .ok b → (oeq a b = true ↔ Same (fun x y => oeq x y = true) ps qs)) ∧ (¬ ∀ ps qs a b, literalForm E0 "Literal" ps = .ok a → literalForm E0 "Literal" qs = .ok b → (oeq a b = true ↔ Each SameLit ps qs)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := ((h [intT, strT] [strT, intT] (.union [intT, strT]) (.union [strT, intT]) (by decide +kernel) (by decide +kernel)).1 (by decide +kernel)).2 0 intT strT rfl rfl
    revert this; decide +kernel
  · have := (h [v1 0] [v1 1] (.gen .literal (.form "Literal") [v1 0] none true) (.gen .literal (.form "Literal") [v1 1] none true) (by decide +kernel) (by decide +kernel)).2 (by simp [Same]; decide +kernel)
    revert this; decide +kernel
  · have := ((h [v1 0, v1 1] [v1 1, v1 0] (.gen .literal (.form "Literal") [v1 0, v1 1] none true) (.gen .literal (.form "Literal") [v1 1, v1 0] none true) (by decide +kernel) (by decide +kernel)).1 (by decide +kernel)).2 0 _ _ rfl rfl
    revert this; unfold SameLit; decide +kernel
def SetsLaw : Prop := (∀ E : Env, UnionSets E ∧ LiteralSets E) ∧ OptionalUnion ∧ (type_of% setsWrong)
theorem setsLaw_proven : SetsLaw := ⟨fun E => ⟨unionSets E, literalSets E⟩, optionalUnion, setsWrong⟩

/-! ### Overloads -/

/-- The definitions of `q` in the module `m`, each with its first line. -/
def mine (m q : PStr) (fs : List Fn) : List (Nat × Nat) := fs.filterMap fun h => if h.module = some m ∧ h.qual = some q then h.line.map (·, h.id) else none
theorem look_overload (g : Reg) (h : Fn) (m q : PStr) : (look (overloadF g h) m q).getD [] = (mine m q [h]).foldl (fun l p => lset l p.1 p.2) ((look g m q).getD []) := by
  have hs := (stepE (g, h, m, q) _).2 rfl
  unfold StepIs at hs; dsimp only at hs; unfold mine
  by_cases hc : h.module = some m ∧ h.qual = some q
  · obtain ⟨l, h1, h2⟩ := hs.2 hc.1 hc.2
    have h3 := h2 ((look g m q).getD []) (fun e => by rw [e]; rfl) (fun o e => by rw [e]; rfl)
    show (stepF (g, h, m, q)).getD [] = _
    rw [h1]; simp only [List.filterMap_cons, List.filterMap_nil, if_pos hc]
    cases hl : h.line with
    | none => exact h3.1 hl
    | some n => exact (addedE _ _ _ _).1 (h3.2 n hl)
  · show (stepF (g, h, m, q)).getD [] = _
    rw [hs.1 hc]; simp only [List.filterMap_cons, List.filterMap_nil, if_neg hc]; rfl
theorem mine_cons (m q : PStr) (h : Fn) (fs : List Fn) : mine m q (h :: fs) = mine m q [h] ++ mine m q fs := by
  unfold mine; rw [show h :: fs = [h] ++ fs from rfl, List.filterMap_append]
theorem look_all (m q : PStr) : ∀ (fs : List Fn) (g : Reg), (look (fs.foldl overloadF g) m q).getD [] = (mine m q fs).foldl (fun l p => lset l p.1 p.2) ((look g m q).getD [])
  | [], g => rfl
  | h :: fs, g => by rw [List.foldl_cons, look_all m q fs, look_overload, mine_cons m q h fs, List.foldl_append]
theorem lset_new : ∀ (l d : Lines), ((d ++ l).map (·.1)).Nodup → l.foldl (fun l p => lset l p.1 p.2) d = d ++ l
  | [], d, _ => by simp
  | (n, v) :: l, d, h => by
    have hn : ¬ d.any (·.1 = n) = true := fun k => by
      obtain ⟨p, hp, e⟩ := List.any_eq_true.1 k
      rw [List.map_append, List.nodup_append] at h
      exact h.2.2 n (List.mem_map.2 ⟨p, hp, by simpa using e⟩) n (by simp) rfl
    rw [List.foldl_cons]; show List.foldl _ (lset d n v) l = _
    rw [show lset d n v = d ++ [(n, v)] by unfold lset; rw [if_neg hn], lset_new l _ (by simpa using h)]; simp
/-- After `clear_overloads()` and `@overload` of the functions `fs` in this order, `get_overloads(f)` gives those with the module and the qualified name of f, in this order, if no two of them begin at one line; and after `clear_overloads()` again it gives none. A function without a `__module__`, `__qualname__` or `__code__` is not among them. -/
def OverloadLawP (reg : Reg → List Fn → Reg) : Prop := ∀ g fs f m q, f.module = some m → f.qual = some q → ((mine m q fs).map (·.1)).Nodup →
  getOverloads (reg (clearOverloads g) fs) f = .ok ((mine m q fs).map (·.2)) ∧ getOverloads (clearOverloads (reg (clearOverloads g) fs)) f = .ok []
def regAll (g : Reg) (fs : List Fn) : Reg := fs.foldl (fun g h => (overload g h).1) g
theorem get_look (g : Reg) (f : Fn) (m q : PStr) (h1 : f.module = some m) (h2 : f.qual = some q) : getOverloads g f = .ok (((look g m q).getD []).map (·.2)) := by
  have h := ((getOvE (g, f) _).2 rfl).2 m h1; dsimp only at h
  by_cases hm : g.any (·.1 = m) = true
  · have h3 := (h.2 hm).2 q h2; cases hl : look g m q with
    | none => exact h3.1 hl
    | some l => exact h3.2 l hl
  · rw [h.1 hm]; have : look g m q = none := by
      unfold look; rw [show g.lookup m = none from ?_]; rfl
      refine List.lookup_eq_none_iff.2 fun p hp => ?_
      have := fun e => hm (List.any_eq_true.2 ⟨p, hp, by simpa using e⟩)
      simpa using fun e : m = p.1 => this e.symm
    rw [this]; rfl
theorem overloadLaw : OverloadLawP regAll := by
  intro g fs f m q h1 h2 hn
  refine ⟨?_, by rw [get_look _ f m q h1 h2]; rfl⟩
  rw [get_look _ f m q h1 h2]; show Except.ok (((look (fs.foldl overloadF []) m q).getD []).map (·.2)) = _
  rw [look_all m q fs [], show (look [] m q).getD [] = [] from rfl, lset_new _ [] (by simpa using hn)]; rfl
/-- Wrong: the last one first; only the last one; nothing is registered; those of other names too, here all under one name. -/
theorem overloadLawWrong : ¬ OverloadLawP (fun g fs => regAll g fs.reverse) ∧ ¬ OverloadLawP (fun g fs => regAll g (fs.drop 1)) ∧ ¬ OverloadLawP (fun g _ => g) ∧ ¬ OverloadLawP (fun g fs => regAll g (fs.map fun f => { f with qual := some (cs "q") })) := by
  have hf : (fnI 1 5).module = some (cs "m") ∧ (fnI 1 5).qual = some (cs "q") := by decide +kernel
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := (h [] [fnI 1 5, fnI 2 6] _ _ _ hf.1 hf.2 (by decide +kernel)).1; revert this; decide +kernel
  · have := (h [] [fnI 1 5, fnI 2 6] _ _ _ hf.1 hf.2 (by decide +kernel)).1; revert this; decide +kernel
  · have := (h [] [fnI 1 5, fnI 2 6] _ _ _ hf.1 hf.2 (by decide +kernel)).1; revert this; decide +kernel
  · have := (h [] [{ fnI 1 5 with qual := some (cs "r") }, fnI 2 6] _ _ _ hf.1 hf.2 (by decide +kernel)).1; revert this; decide +kernel
def OverloadLaw : Prop := OverloadLawP regAll ∧ (type_of% overloadLawWrong)
theorem overloadLaw_proven : OverloadLaw := ⟨overloadLaw, overloadLawWrong⟩

/-! ### `get_type_hints` of a class -/

/-- For classes whose annotations `A b` can be read and evaluated, with `val b v` as the value of `v` in the class `b`. The names are in the order of their first appearance, from the last class of the MRO to the first. The value of a name is that of the first class of the MRO that has it, as for an attribute. Without `include_extras` each value goes through `_strip_annotations`, and nothing else is different. -/
def HintsLawP (f : (O : Outer) → Nat → Opt → List Base → R Ns) : Prop := ∀ (O : Outer) (n : Nat) (o : Opt) (mro : List Base) (A : Base → Ns) (val : Base → Ob → Ob), o.fmt ≠ 4 →
  (∀ b ∈ mro, b.ann = .ok (A b) ∧ ((A b).map (·.1)).Nodup ∧ ∀ p ∈ A b, hintValue E O n o false true (baseNs o b).1 (baseNs o b).2 p.2 = .ok (val b p.2)) →
  ∃ d : Ns, (∀ k, d.lookup k = mro.findSome? fun b => ((A b).lookup k).map (val b)) ∧ d.map (·.1) = DictOf.firstNames (mro.reverse.flatMap fun b => (A b).map (·.1)) ∧
    (o.extras = true → f O n o mro = .ok d) ∧ (o.extras = false → f O n o mro = stripHints E d)
theorem lookup_upd_new : ∀ (l h : Ns) (k : PStr), (l.map (·.1)).Nodup → (upd h l).lookup k = (l.lookup k).or (h.lookup k)
  | [], _, _, _ => rfl
  | (a, b) :: l, h, k, hn => by
    rw [List.map_cons, List.nodup_cons] at hn
    show (upd (dset h a b) l).lookup k = _
    rw [lookup_upd_new l _ k hn.2, lookup_dset, List.lookup_cons]
    by_cases e : a = k
    · subst e
      have : l.lookup a = none := List.lookup_eq_none_iff.2 fun p hp => by simpa using fun e : a = p.1 => hn.1 (List.mem_map.2 ⟨p, hp, e.symm⟩)
      simp [this]
    · rw [if_neg e, show (k == a) = false by simpa using Ne.symm e]
theorem lookup_map (f : Ob → Ob) : ∀ (l : Ns) (k : PStr), (l.map fun p => (p.1, f p.2)).lookup k = (l.lookup k).map f
  | [], _ => rfl
  | (a, b) :: l, k => by rw [List.map_cons, List.lookup_cons, List.lookup_cons, lookup_map f l k]; cases k == a <;> rfl
theorem merged (A : Base → Ns) (val : Base → Ob → Ob) (k : PStr) : ∀ mro : List Base, (∀ b ∈ mro, ((A b).map (·.1)).Nodup) →
    (upd [] (mro.reverse.map fun b => (A b).map fun p => (p.1, val b p.2)).flatten).lookup k = mro.findSome? fun b => ((A b).lookup k).map (val b)
  | [], _ => rfl
  | b :: mro, h => by
    rw [List.reverse_cons, List.map_append, List.flatten_append, upd_app, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
      lookup_upd_new _ _ _ (by rw [List.map_map]; exact h b (.head _)), lookup_map, merged A val k mro fun c hc => h c (.tail _ hc), List.findSome?_cons]
    cases ((A b).lookup k).map (val b) <;> rfl
theorem mapM_pure {α β : Type} (f : α → R β) (g : α → β) : ∀ l : List α, (∀ a ∈ l, f a = .ok (g a)) → l.mapM f = .ok (l.map g)
  | [], _ => rfl
  | a :: l, h => by rw [List.mapM_cons, h a (.head _), mapM_pure f g l fun b hb => h b (.tail _ hb)]; rfl
def classH (O : Outer) (n : Nat) (o : Opt) (mro : List Base) : R Ns := typeHints E O n false o (some o.fmt) (.inl mro)
theorem hintsLaw : HintsLawP E (classH E) := by
  intro O n o mro A val h4 h
  have hi : ∀ b ∈ mro.reverse, baseItems E O n o b = .ok ((A b).map fun p => (p.1, val b p.2)) := fun b hb => by
    have hb := h b (List.mem_reverse.1 hb)
    unfold baseItems; rw [hb.1, okB, if_neg h4]
    exact mapM_pure _ _ _ fun p hp => by rw [hb.2.2 p hp]; rfl
  refine ⟨upd [] (mro.reverse.map fun b => (A b).map fun p => (p.1, val b p.2)).flatten, fun k => merged A val k mro fun b hb => (h b hb).2.1, ?_, ?_⟩
  · rw [show ([] : Ns) = [] from rfl, keys_upd]; unfold DictOf.firstNames; congr 1
    rw [List.map_flatten, List.map_map, List.flatMap_def]; congr 1; refine List.map_congr_left fun b _ => ?_; simp
  · have hc : classH E O n o mro = (do let h ← baseLoop E O n o mro.reverse []; if o.extras ∨ o.fmt = 4 then pure h else stripHints E h) := rfl
    rw [hc, baseLoop_eq, mapM_pure _ _ _ hi, okB, pure_bind]
    exact ⟨fun h => by rw [if_pos (.inl h)]; rfl, fun hx => by rw [if_neg (by simp [hx, h4])]⟩
def bZ : Base := { bX intT intT intT with ann := .ok [(cs "z", intT)] }
def annsOf (b : Base) : Ns := match b.ann with | .ok l => l | .error _ => []
/-- Wrong: from the first class to the last, so that a base wins; only the class itself; the extras always stay; they never do. -/
theorem hintsLawWrong : (let N := fun f => ¬ HintsLawP E0 f; N (fun O n o mro => classH E0 O n o mro.reverse) ∧ N (fun O n o mro => classH E0 O n o (mro.take 1)) ∧ N (fun O n o mro => classH E0 O n { o with extras := true } mro) ∧ N (fun O n o mro => classH E0 O n { o with extras := false } mro)) := by
  have key : ∀ (f : (O : Outer) → Nat → Opt → List Base → R Ns) (ex : Bool) (mro : List Base), (∀ b ∈ mro, b ∈ [bX intT intT intT, bX (.ann intT [.none]) strT strT, bZ]) → f O0 9 { oX with extras := ex } mro ≠ classH E0 O0 9 { oX with extras := ex } mro → ¬ HintsLawP E0 f := fun f ex mro hm hne k => by
    have hh : ∀ b ∈ mro, b.ann = .ok (annsOf b) ∧ ((annsOf b).map (·.1)).Nodup ∧
        ∀ p ∈ (annsOf b), hintValue E0 O0 9 { oX with extras := ex } false true (baseNs { oX with extras := ex } b).1 (baseNs { oX with extras := ex } b).2 p.2 = .ok p.2 := fun b hb => by
      have := hm b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl | rfl <;> cases ex <;> (refine ⟨rfl, by decide +kernel, ?_⟩; decide +kernel)
    obtain ⟨d, h1, h2, h3, h4⟩ := k O0 9 { oX with extras := ex } mro annsOf (fun _ v => v) (show oX.fmt ≠ 4 by decide) hh
    obtain ⟨d', h1', h2', h3', h4'⟩ := hintsLaw E0 O0 9 { oX with extras := ex } mro annsOf (fun _ v => v) (show oX.fmt ≠ 4 by decide) hh
    have hd : d = d' := by
      have hn : (d.map (·.1)).Nodup := by
        rw [h2, ← show (upd [] ((mro.reverse.flatMap fun b => (annsOf b))) ).map (·.1) = DictOf.firstNames (mro.reverse.flatMap fun b => (annsOf b).map (·.1)) by rw [keys_upd]; unfold DictOf.firstNames; congr 1; rw [List.map_flatMap]]
        exact nodup_upd _ _ (by simp)
      have hn' : (d'.map (·.1)).Nodup := by rw [h2', ← h2]; exact hn
      apply List.ext_getElem?; intro i
      have h7 : (d.map (·.1))[i]? = (d'.map (·.1))[i]? := by rw [h2, h2']
      rw [List.getElem?_map, List.getElem?_map] at h7
      cases h8 : d[i]? with
      | none => rw [h8] at h7; cases h9 : d'[i]? with
        | none => rfl
        | some q => rw [h9] at h7; cases h7
      | some p => rw [h8] at h7; cases h9 : d'[i]? with
        | none => rw [h9] at h7; cases h7
        | some q =>
          rw [h9] at h7; obtain ⟨a, b⟩ := p; obtain ⟨a', b'⟩ := q; simp at h7; subst h7
          have h10 := lookup_of_mem _ _ _ hn (List.mem_of_getElem? h8)
          rw [h1, ← h1', lookup_of_mem _ _ _ hn' (List.mem_of_getElem? h9)] at h10; cases h10; rfl
    subst hd; apply hne; cases ex with
    | true => rw [h3 rfl, h3' rfl]
    | false => rw [h4 rfl, h4' rfl]
  exact ⟨key _ true [bX intT intT intT, bX (.ann intT [.none]) strT strT] (by simp) (by decide +kernel), key _ true [bX intT intT intT, bZ] (by simp) (by decide +kernel), key _ false [bX (.ann intT [.none]) strT strT] (by simp) (by decide +kernel), key _ true [bX (.ann intT [.none]) strT strT] (by simp) (by decide +kernel)⟩
def HintsLaw : Prop := (∀ E : Env, HintsLawP E (classH E)) ∧ (type_of% hintsLawWrong)
theorem hintsLaw_proven : HintsLaw := ⟨hintsLaw, hintsLawWrong⟩

/-! ### The arguments for a TypeVarTuple -/

/-- If `_typevartuple_prepare_subst` gives a result, it has one argument for each parameter exactly if no argument is an unpacked tuple of any length, or no parameter or no argument is before it, or as many arguments come after it as there are parameters after the TypeVarTuple. So the class of typing-prepare-count-part is the largest. -/
def PrepLargest : Prop := ∀ (E : Env) (name : R PStr) (p q : List Ob) (s : Ob) (args a : Args) (v : Found), s ∉ p → tvtPrepare E name (p ++ s :: q) s args = .ok a → findAny none 0 args.l = .ok v →
  (a.l.length = p.length + 1 + q.length ↔ ∀ k x, v = some (k, x) → p = [] ∨ k = 0 ∨ q.length ≤ args.l.length - k - 1)
theorem prepLargest_proven : PrepLargest := by
  intro E name p q s args a v hp h hv
  refine ⟨fun hl k x e => ?_, prepFullPart_proven E name p q s args a v hp h hv⟩
  subst e
  rw [tvtPrepare_eq E name p q s args hp] at h
  split at h
  · cases name <;> cases h
  rw [hv, okB] at h; have hk := findAny_lt _ _ _ hv
  unfold tvtRest at h; dsimp only at h; unfold cut at h
  cases hm : mid E s args.isList ((args.l.take (args.l.length - min q.length (args.l.length - k - 1))).drop (min p.length k)) with
  | error e => rw [hm] at h; cases h
  | ok c =>
    rw [hm, okB] at h; cases h
    by_cases h0 : p = []
    · exact .inl h0
    have := List.length_pos_iff.2 h0
    simp only [List.length_append, List.length_take, List.length_drop, List.length_replicate, List.length_cons, List.length_nil] at hl; right; omega
end PyLean.CoreLibs.TypingMod.Law
