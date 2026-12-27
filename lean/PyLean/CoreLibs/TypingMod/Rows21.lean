import PyLean.CoreLibs.TypingMod.Rows20
import PyLean.CoreLibs.TypingMod.NTuple

/-! What the registry names for Lib/typing.py, twenty-first part: `NamedTuple`. -/

namespace PyLean.CoreLibs.TypingMod

open PyLean.CoreLibs.Cli (PStr cs)
open PyLean.CoreLibs.InspectMod (OnlyP notOnlyP)

variable (E : Env) {α : Type}

/-- `_make_eager_annotate(types)`: the first exception of `_type_check` passes, at once and not when the function is called. The function gives the checked types for VALUE and FORWARDREF, the texts of the types for STRING, and a NotImplementedError for any other format. -/
def EagerIs (i : Ns × R Ns) (r : R Annot) : Prop := After (checkFields E i.1) r fun c => ∃ a : Annot, r = .ok a ∧ a 1 = .ok c ∧ a 3 = .ok c ∧ a 4 = i.2 ∧ ∀ f, f ≠ 1 → f ≠ 3 → f ≠ 4 → a f = .error ("NotImplementedError", cs (toString f))
theorem eagerE : OnlyP (EagerIs E) (fun i => eager E i.1 i.2) := fun i r => afterC fun c => by
  constructor
  · rintro ⟨a, rfl, h1, h2, h3, h4⟩; refine congrArg Except.ok (funext fun f => ?_)
    by_cases e1 : f = 1
    · subst e1; exact h1
    by_cases e3 : f = 3
    · subst e3; exact h2
    by_cases e4 : f = 4
    · subst e4; exact h3
    · rw [h4 f e1 e3 e4, if_neg (by simp [e1, e3]), if_neg e4]
  · rintro rfl; exact ⟨_, rfl, by simp, by simp, by simp, fun f e1 e3 e4 => by simp [e1, e3, e4]⟩
/-- `NamedTuple(name, fields)`: the pairs one by one, each type through `_type_check` with the name of its field in the text before the next pair is read, so that a type that is refused hides an exception of the argument after it; one dict of the pairs, where a later one with the same name wins; `_make_eager_annotate` of it; the module of the caller; then `_make_nmtuple` with these names, no defaults and this module. `__orig_bases__` is `(NamedTuple,)`. The first exception passes, in this order. -/
def NtCallIs (mk : Mk α) (self : Ob) (texts : Ns → R Ns) (i : R (Option PStr) × PStr × Pairs) (r : R (Nm α × List Ob)) : Prop :=
  After (checkFields E i.2.2.1) r fun c => (∀ e, i.2.2.2 = some e → r = .error e) ∧ (i.2.2.2 = none → ∀ d, DictOf c d → ∀ a, EagerIs E (d, texts d) a → After a r fun a => After i.1 r fun m => After (mk i.2.1 (d.map (·.1)) [] m) r fun x => r = .ok ((x, a, a), [self]))
theorem ntCallE (mk : Mk α) (self : Ob) (texts : Ns → R Ns) : OnlyP (NtCallIs E mk self texts) (fun i => namedTuple E mk self texts i.1 i.2.1 i.2.2) := by
  rintro ⟨c, n, f, stop⟩ r; unfold NtCallIs namedTuple checkPairs makeNm; dsimp only
  rw [bind_assoc]; refine afterC fun c => ?_
  cases stop with
  | some e => simp only [Option.some.injEq, forall_eq', reduceCtorEq, false_implies, and_true]; rfl
  | none =>
  simp only [reduceCtorEq, false_implies, implies_true, true_and, true_implies, pure_bind]
  simp only [dictE, forall_eq]
  refine (viaE (eagerE E) (upd [] c, texts (upd [] c)) (fun a => After a r _)).trans (afterC fun a => afterC fun m => ?_)
  refine (afterC fun x => Iff.rfl).trans ?_
  cases mk n _ [] m <;> rfl
/-- The class statement asks `__mro_entries__`: `_NamedTuple` stands for NamedTuple; the assertion fails if NamedTuple is not there. -/
def NtMroIs (self cls : Ob) (bases : List Ob) (r : R (List Ob)) : Prop := (self ∈ bases → r = .ok [cls]) ∧ (¬ self ∈ bases → r = .error ("AssertionError", []))
/-- The names of the fields are those of the annotations, in their order, and the new `__annotate__`. For `__annotations__` it is that of `_make_eager_annotate`. For a function the FORWARDREF annotations are checked at once, with a text without the name of the field; later the function is called again for the format, and what it gives is checked with the name of the field, unless the format is STRING. Without annotations there are no fields, and it gives {}. -/
def FieldsIs (o : Own) (r : R (List PStr × Annot)) : Prop :=
  (∀ l t, o = .dict l t → ∀ a, EagerIs E (l, t) a → After a r fun a => r = .ok (l.map (·.1), a)) ∧ (∀ f, o = .fn f → After (f 3) r fun l => After (l.mapM fun p => typeCheck E p.2 { msg := cs "field annotation must be a type" }) r fun _ =>
    ∃ a : Annot, r = .ok (l.map (·.1), a) ∧ a 4 = f 4 ∧ ∀ k, k ≠ 4 → After (f k) (a k) fun l => a k = checkFields E l) ∧ (o = .none → ∃ a : Annot, r = .ok ([], a) ∧ ∀ k, a k = .ok [])
theorem fieldsE : OnlyP (FieldsIs E) (ownFields E) := by
  intro o r; unfold FieldsIs ownFields; cases o with
  | dict l t =>
    simp only [Own.dict.injEq, and_imp, forall_eq', reduceCtorEq, false_implies, implies_true, and_true]
    rw [forall_comm]; simp only [forall_eq']
    exact (viaE (eagerE E) (l, t) (fun a => After a r _)).trans (after_iff _ _ _)
  | fn f =>
    simp only [Own.fn.injEq, forall_eq', reduceCtorEq, false_implies, implies_true, and_true, true_and]
    refine afterC fun l => afterC fun _ => ⟨?_, ?_⟩
    · rintro ⟨a, rfl, h1, h2⟩; refine congrArg (fun x : Annot => (Except.ok (l.map (·.1), x) : R (List PStr × Annot))) (funext fun k => ?_)
      by_cases e : k = 4
      · subst e; rw [h1]; cases f 4 <;> rfl
      · rw [(after_iff _ _ _).1 (h2 k e)]; simp [e]
    · rintro rfl; refine ⟨_, rfl, by cases f 4 <;> rfl, fun k e => (after_iff _ _ _).2 (by simp [e])⟩
  | none =>
    simp only [reduceCtorEq, false_implies, implies_true, true_and, true_implies]; constructor
    · rintro ⟨a, rfl, h⟩; exact congrArg (fun x : Annot => (Except.ok ([], x) : R (List PStr × Annot))) (funext h)
    · rintro rfl; exact ⟨_, rfl, fun _ => rfl⟩
def Has (ns : List Item) (n : PStr) : Prop := ∃ i ∈ ns, i.key = n
/-- The fields without a value in the class body come first. If so, the others are the names with a default. Else the first field without a value after one with a value is a TypeError, which names all fields with a value before it. -/
def DefaultsIs (ns : List Item) (fields : List PStr) (r : R (List PStr)) : Prop := ∀ p q, (∀ n ∈ p, ¬ Has ns n) → (∀ n ∈ q, Has ns n) → (fields = p ++ q → r = .ok q) ∧
  ∀ n w, fields = p ++ q ++ n :: w → q ≠ [] → ¬ Has ns n → r = .error ("TypeError", cs "Non-default namedtuple field " ++ n ++ cs " cannot follow default field" ++ (if q.length > 1 then cs "s" else []) ++ cs " " ++ joinS q)
theorem has_any (ns : List Item) (n : PStr) : Has ns n ↔ ns.any (·.key = n) = true := by unfold Has; simp
theorem defaults_go (ns : List Item) : ∀ (q ds w : List PStr), (∀ n ∈ q, Has ns n) → defaultsF ns (q ++ w) ds = defaultsF ns w (ds ++ q)
  | [], ds, w, _ => by simp
  | n :: q, ds, w, h => by rw [List.cons_append, defaultsF, if_pos ((has_any ns n).1 (h n (.head _))), defaults_go ns q _ w fun x hx => h x (.tail _ hx)]; simp
theorem defaults_skip (ns : List Item) : ∀ (p w : List PStr), (∀ n ∈ p, ¬ Has ns n) → defaultsF ns (p ++ w) [] = defaultsF ns w []
  | [], _, _ => rfl
  | n :: p, w, h => by rw [List.cons_append, defaultsF, if_neg fun k => h n (.head _) ((has_any ns n).2 k), if_neg (by simp), defaults_skip ns p w fun x hx => h x (.tail _ hx)]
theorem split_by (P : PStr → Prop) : ∀ l : List PStr, ∃ p w, l = p ++ w ∧ (∀ n ∈ p, P n) ∧ (w = [] ∨ ∃ n v, w = n :: v ∧ ¬ P n)
  | [] => ⟨[], [], rfl, by simp, .inl rfl⟩
  | n :: l => by
    by_cases h : P n
    · obtain ⟨p, w, e, h1, h2⟩ := split_by P l; exact ⟨n :: p, w, by rw [e]; rfl, List.forall_mem_cons.2 ⟨h, h1⟩, h2⟩
    · exact ⟨[], n :: l, rfl, by simp, .inr ⟨n, l, rfl, h⟩⟩
theorem defaultsE (ns : List Item) : OnlyP (DefaultsIs ns) (fun l => defaultsF ns l []) := by
  intro l r; show _ ↔ r = defaultsF ns l []
  have hs : DefaultsIs ns l (defaultsF ns l []) := by
    intro p q hp hq; refine ⟨?_, ?_⟩
    · rintro rfl; rw [defaults_skip ns p q hp]; have := defaults_go ns q [] [] hq; simpa [defaultsF] using this
    · rintro n w rfl h1 h2; rw [List.append_assoc, defaults_skip ns p _ hp, defaults_go ns q [] _ hq, List.nil_append, defaultsF, if_neg fun k => h2 ((has_any ns n).2 k), if_pos h1]; rfl
  constructor
  · intro h
    obtain ⟨p, w, e, h1, h2⟩ := split_by (fun n => ¬ Has ns n) l
    obtain ⟨q, v, e', h3, h4⟩ := split_by (Has ns) w
    have h5 := h p q h1 h3; have h6 := hs p q h1 h3
    rcases h4 with rfl | ⟨n, v, rfl, h4⟩
    · have e2 : l = p ++ q := by rw [e, e']; simp
      rw [h5.1 e2, h6.1 e2]
    · have e2 : l = p ++ q ++ n :: v := by rw [e, e']; simp
      have hq : q ≠ [] := by
        rintro rfl; rcases h2 with rfl | ⟨m, u, rfl, h2⟩
        · cases e'
        · cases e'; exact h2 h4
      rw [h5.2 n v e2 hq h4, h6.2 n v e2 hq h4]
  · rintro rfl; exact hs
/-- An item that ends the loop over the class body, with the exception and the note that is added to it: a prohibited name; or one that is not special, where the look-up of `__set_name__` raises something else than an AttributeError, or its call raises, and only that gets a note. -/
def Ends (tn : PStr) (i : Item) (e : Er × Option PStr) : Prop := (i.key ∈ prohibited ∧ e = (("AttributeError", cs "Cannot overwrite NamedTuple attribute " ++ i.key), none)) ∨
  (i.key ∉ prohibited ∧ i.key ∉ special ∧ ((∃ x, i.setName = .fails x ∧ e = (x, none)) ∨ ∃ x, i.setName = .call (some x) ∧ e = (x, some (cs "Error calling __set_name__ on " ++ E.sRep i.tname ++ cs " instance " ++ E.sRep i.key ++ cs " in " ++ E.sRep tn))))
def isCall : Look → Bool
  | .call _ => true
  | _ => false
/-- The class, its name, its fields, the class body. -/
abbrev FillIn (α : Type) := α × PStr × List PStr × List Item
/-- Of the items before the first that ends the loop: each name that is neither special nor a field is assigned its value, and `__set_name__` is called for each that has it and is not special, fields too, with the value, the class and the name. The item that ends it is assigned as well, and called if its `__set_name__` could be read, unless its name is prohibited. -/
def FillIs (i : FillIn α) (r : List (PStr × Ob) × List (Ob × α × PStr) × Option (Er × Option PStr)) : Prop :=
  let (c, tn, fs, ns) := i
  let As := fun (l : List Item) => (l.filter fun x => x.key ∉ special ∧ x.key ∉ fs).map fun x => (x.key, x.val)
  let Ca := fun (l : List Item) => (l.filter fun x => x.key ∉ special ∧ isCall x.setName = true).map fun x => (x.val, c, x.key)
  ((∀ x ∈ ns, ∀ e, ¬ Ends E tn x e) → r = (As ns, Ca ns, none)) ∧
  ∀ u x w e, ns = u ++ x :: w → (∀ y ∈ u, ∀ e, ¬ Ends E tn y e) → Ends E tn x e → r = (As (u ++ if x.key ∈ prohibited then [] else [x]), Ca (u ++ if x.key ∈ prohibited then [] else [x]), some e)
theorem fill_go (c : α) (tn : PStr) (fs : List PStr) (x : Item) (l : List Item) (h : ∀ e, ¬ Ends E tn x e) : fill E c tn fs (x :: l) = ((([x].filter fun x => x.key ∉ special ∧ x.key ∉ fs).map fun x => (x.key, x.val)) ++ (fill E c tn fs l).1, (([x].filter fun x => x.key ∉ special ∧ isCall x.setName = true).map fun x => (x.val, c, x.key)) ++ (fill E c tn fs l).2.1, (fill E c tn fs l).2.2) := by
  have hp : x.key ∉ prohibited := fun k => h _ (.inl ⟨k, rfl⟩)
  rw [fill, if_neg hp]
  by_cases hs : x.key ∈ special
  · rw [if_pos hs]; simp [hs]
  · rw [if_neg hs]; rcases hn : x.setName with _ | e | _ | e
    · by_cases hf : x.key ∈ fs <;> simp [hs, hn, hf, isCall]
    · exact absurd (.inr ⟨hp, hs, .inl ⟨_, hn, rfl⟩⟩) (h _)
    · by_cases hf : x.key ∈ fs <;> simp [hs, hn, hf, isCall]
    · exact absurd (.inr ⟨hp, hs, .inr ⟨_, hn, rfl⟩⟩) (h _)
theorem fillE : OnlyP (FillIs E (α := α)) (fun i => fill E i.1 i.2.1 i.2.2.1 i.2.2.2) := by
  rintro ⟨c, tn, fs, l⟩ r; show _ ↔ r = fill E c tn fs l
  have hu : ∀ u w : List Item, (∀ y ∈ u, ∀ e, ¬ Ends E tn y e) → fill E c tn fs (u ++ w) = ((u.filter fun x => x.key ∉ special ∧ x.key ∉ fs).map (fun x => (x.key, x.val)) ++ (fill E c tn fs w).1, (u.filter fun x => x.key ∉ special ∧ isCall x.setName = true).map (fun x => (x.val, c, x.key)) ++ (fill E c tn fs w).2.1, (fill E c tn fs w).2.2) := by
    intro u w; induction u with
    | nil => intro _; rfl
    | cons x u ih =>
      intro h; rw [List.cons_append, fill_go E c tn fs x _ (h x (.head _)), ih fun y hy => h y (.tail _ hy)]
      rw [show x :: u = [x] ++ u from rfl, List.filter_append, List.filter_append, List.map_append, List.map_append]; simp only [List.append_assoc]
  have hs : FillIs E (c, tn, fs, l) (fill E c tn fs l) := by
    refine ⟨fun h => ?_, ?_⟩
    · have := hu l [] h; simpa [fill] using this
    · rintro u x w e h h1 h2; subst h
      rw [hu u _ h1]; rcases h2 with ⟨h2, rfl⟩ | ⟨h2, h3, h4⟩
      · rw [if_pos h2, fill, if_pos h2]; simp
      · rw [if_neg h2, fill, if_neg h2, if_neg h3]
        rcases h4 with ⟨x', h4, rfl⟩ | ⟨x', h4, rfl⟩ <;> rw [h4] <;> by_cases hf : x.key ∈ fs <;> simp [h3, h4, hf, isCall, noteOf]
  constructor
  · intro h
    have hc : ∀ l : List Item, (∀ x ∈ l, ∀ e, ¬ Ends E tn x e) ∨ ∃ u x w e, l = u ++ x :: w ∧ (∀ y ∈ u, ∀ e, ¬ Ends E tn y e) ∧ Ends E tn x e := by
      intro l; induction l with
      | nil => exact .inl fun _ h => by cases h
      | cons a l ih =>
        by_cases k : ∃ e, Ends E tn a e
        · obtain ⟨e, k⟩ := k; exact .inr ⟨[], a, l, e, rfl, by simp, k⟩
        · rcases ih with h | ⟨u, x, w, e, h, h1, h2⟩
          · exact .inl (List.forall_mem_cons.2 ⟨fun e he => k ⟨e, he⟩, h⟩)
          · exact .inr ⟨a :: u, x, w, e, by rw [h]; rfl, List.forall_mem_cons.2 ⟨fun e he => k ⟨e, he⟩, h1⟩, h2⟩
    rcases hc l with k | ⟨u, x, w, e, k, h1, h2⟩
    · rw [h.1 k, hs.1 k]
    · rw [h.2 u x w e k h1 h2, hs.2 u x w e k h1 h2]
  · rintro rfl; exact hs
abbrev NtNewIn := PStr × List NB × Bool × R (Option PStr) × Own × List Item
/-- The class statement. The assertion that NamedTuple is a base; a TypeError for a method with `super()` or `__class__`; a TypeError for a base that is neither NamedTuple nor Generic; the fields; the defaults; `__module__`; `_make_nmtuple` with the values of the fields with a default, in the order of the fields; the loop over the class body, whose exception passes, with the note if it is one of a call of `__set_name__`. The bases of the class are those of the statement with tuple in the place of NamedTuple. With Generic among them `__class_getitem__` is assigned before the loop, the class method of `_generic_class_getitem`, and `__init_subclass__` of the class is called after it, whose exception passes. -/
def NtNewIs (mk : Mk α) (init : α → R Unit) (i : NtNewIn) (r : R (Made α)) : Prop := let (name, bases, cell, module, own, ns) := i
  (.nt ∉ bases → r = .error ("AssertionError", [])) ∧ (¬ .nt ∉ bases → (cell = true → r = .error (TE "uses of super() and __class__ are unsupported in methods of NamedTuple subclasses")) ∧ (¬ cell = true →
  ((∃ b ∈ bases, b ≠ .nt ∧ b ≠ .generic) → r = .error (TE "can only inherit from a NamedTuple type and Generic")) ∧ (¬ (∃ b ∈ bases, b ≠ .nt ∧ b ≠ .generic) → ∀ f, FieldsIs E own f → After f r fun f => ∀ d, DefaultsIs ns f.1 d → After d r fun d => After module r fun m =>
  After (mk name f.1 (d.filterMap fun d => (ns.find? (·.key = d)).map (·.val)) m) r fun c => ∀ l, FillIs E (c, name, f.1, ns) l → (∀ e, l.2.2 = some (e, none) → r = .error e) ∧ (∀ e n, l.2.2 = some (e, some n) → r = .ok (.noted e n)) ∧ (l.2.2 = none →
    ∃ bs : List NB, bs.length = bases.length ∧ (∀ j : Nat, (bases[j]? = some .nt → bs[j]? = some .tup) ∧ (bases[j]? = some .generic → bs[j]? = some .generic)) ∧
    (.generic ∈ bases → After (init c) r fun _ => r = .ok (.cls ⟨(c, f.2, f.2), bs, some (.of "_generic_class_getitem"), l.1, l.2.1, true⟩)) ∧ (¬ .generic ∈ bases → r = .ok (.cls ⟨(c, f.2, f.2), bs, none, l.1, l.2.1, false⟩))))))
theorem basesE (bases bs : List NB) (h : ¬ ∃ b ∈ bases, b ≠ .nt ∧ b ≠ .generic) : (bs.length = bases.length ∧ ∀ j : Nat, (bases[j]? = some .nt → bs[j]? = some .tup) ∧ (bases[j]? = some .generic → bs[j]? = some .generic)) ↔ bs = bases.map fun b => if b = .nt then .tup else b := by
  constructor
  · rintro ⟨h1, h2⟩; apply List.ext_getElem?; intro j; rw [List.getElem?_map]
    cases hj : bases[j]? with
    | none => rw [List.getElem?_eq_none_iff] at hj; exact List.getElem?_eq_none_iff.2 (by omega)
    | some b =>
      by_cases h3 : b = .nt
      · subst h3; rw [(h2 j).1 hj]; rfl
      by_cases h4 : b = .generic
      · subst h4; rw [(h2 j).2 hj]; rfl
      · exact absurd ⟨b, List.mem_of_getElem? hj, h3, h4⟩ h
  · rintro rfl; refine ⟨by simp, fun j => ⟨fun h => ?_, fun h => ?_⟩⟩ <;> rw [List.getElem?_map, h] <;> rfl
theorem ntNewE (mk : Mk α) (init : α → R Unit) : OnlyP (NtNewIs E mk init) (fun i => ntNew E mk init i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2.1 i.2.2.2.2.2) := by
  rintro ⟨n, bs, cell, m, own, ns⟩ r; unfold NtNewIs ntNew makeNm; dsimp only
  have hb : (∃ b ∈ bs, b ≠ .nt ∧ b ≠ .generic) ↔ (bs.any fun b => b ≠ .nt ∧ b ≠ .generic) = true := by simp
  refine iteC Iff.rfl (iteC Iff.rfl ?_)
  by_cases h : ∃ b ∈ bs, b ≠ .nt ∧ b ≠ .generic
  · rw [if_pos (hb.1 h)]; exact ⟨fun k => k.1 h, fun k => ⟨fun _ => k, fun k' => absurd h k'⟩⟩
  rw [if_neg (fun k => h (hb.2 k))]
  refine Iff.trans ⟨fun k => k.2 h, fun k => ⟨fun k' => absurd k' h, fun _ => k⟩⟩ ?_
  have hg : (.generic ∈ bs.map fun b => if b = .nt then .tup else b) ↔ .generic ∈ bs := by
    rw [List.mem_map]; constructor
    · rintro ⟨b, hb, e⟩; split at e; cases e; exact e ▸ hb
    · intro h; exact ⟨_, h, rfl⟩
  refine (viaE (fieldsE E) own (fun f => After f r _)).trans (afterC fun f => ?_)
  refine (viaE (defaultsE ns) f.1 (fun d => After d r _)).trans (afterC fun d => afterC fun m => ?_)
  simp only [bind_assoc, pure_bind]
  refine afterC fun c => (viaE (fillE E) (c, n, f.1, ns) (fun l => _ ∧ _)).trans ?_
  dsimp only; rcases (fill E c n f.1 ns).2.2 with _ | ⟨e, _ | t⟩
  · simp only [reduceCtorEq, false_implies, implies_true, true_and, true_implies, ← and_assoc]
    simp only [and_assoc, hg]
    refine Iff.trans (b := (NB.generic ∈ bs → _) ∧ (NB.generic ∉ bs → _)) ⟨?_, fun k => ⟨_, ((basesE bs _ h).2 rfl).1, ((basesE bs _ h).2 rfl).2, k⟩⟩ ?_
    · rintro ⟨x, h1, h2, h3⟩; have := (basesE bs x h).1 ⟨h1, h2⟩; subst this; exact h3
    by_cases k : NB.generic ∈ bs
    · simp only [k, true_implies, not_true_eq_false, false_implies, and_true, if_true]; exact after_iff _ _ _
    · simp only [k, false_implies, not_false_eq_true, true_implies, true_and, if_false]; rfl
  · simp
  · simp [pure, Except.pure]

/-! ### Wrong functions -/

/-- A result at one format, so that it can be compared. -/
def at1 {β γ : Type} (g : β → Annot) (h : β → γ) (f : Nat) (r : R β) : R (γ × R Ns) := r.map fun b => (h b, g b f)
theorem notAt {ι β γ : Type} {S : ι → R β → Prop} {F : ι → R β} (hS : OnlyP S F) {G : ι → R β} (g : β → Annot) (h : β → γ) (f : Nat) (i : ι) (k : at1 g h f (G i) ≠ at1 g h f (F i)) : ¬ OnlyP S G := fun x => k (by rw [(hS i _).1 ((x i _).2 rfl)])
/-- A class that is its name, its fields, its defaults and its module. -/
abbrev C0 := PStr × List PStr × List Ob × Option PStr
def mk0 : Mk C0 := fun n f d m => .ok (n, f, d, m)
def aa (v : Ob) : Ns := [(cs "a", v)]
def badT : Ob := .tup [intT]
def it (k : String) (v : Ob := intT) (n : Look := .absent) : Item := ⟨cs k, v, cs "t", n⟩
def ntB : NtNewIn := ([], [.nt], false, .ok none, .none, [])
def inI (_ : C0) : R Unit := .error ("I", [])
def fN (init : C0 → R Unit) (i : NtNewIn) : R (Made C0) := ntNew E0 mk0 init i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2.1 i.2.2.2.2.2
abbrev NCv := (C0 × R Ns × R Ns) × List NB × Option ClassMethod × List (PStr × Ob) × List (Ob × C0 × PStr) × Bool
/-- The outcome, with the two `__annotate__` at the format STRING. -/
def pNC : Made C0 → (Er × PStr) ⊕ NCv
  | .noted e n => .inl (e, n)
  | .cls r => .inr ((r.cls.1, r.cls.2.1 4, r.cls.2.2 4), r.bases, r.getitem, r.assigned, r.named, r.inited)
def onC (g : NC C0 → NC C0) : Made C0 → Made C0
  | .cls c => .cls (g c)
  | m => m
def badA : Annot := fun _ => .error ("lost", [])
/-- Wrong for `_make_eager_annotate`: no check; the checked types for STRING too; an answer for every format. For NamedTuple: the fields are not checked; the module is not used; the pairs are not made into one dict; an exception of the argument passes before a type is checked; it is dropped; `__annotate__` of `__new__` is lost. For `__mro_entries__`: without the assertion. For the class: the assertion, the `__classcell__` or the other bases are not looked at; the annotations of a function are not checked at once, or without the name of the field later; the defaults of the whole body; only the last field before counts; prohibited names pass; special names are assigned; a field is assigned; each value is None; `__set_name__` is not called for a field, or gets the class before the value's name; its exception does not pass, or has no note; an exception of its look-up is dropped; `__init_subclass__` never, or always; NamedTuple stays among the bases; no `__class_getitem__`; `__annotate__` of the class, or of its `__new__`, is lost. -/
def NtWrong : Prop :=
  (let S := EagerIs E0; ¬ OnlyP S (fun i => .ok fun f => if f = 1 ∨ f = 3 then .ok i.1 else i.2) ∧ ¬ OnlyP S (fun i => do let c ← checkFields E0 i.1; pure fun f => if f = 1 ∨ f = 3 ∨ f = 4 then .ok c else .error ("NotImplementedError", cs (toString f))) ∧ ¬ OnlyP S (fun i => do let c ← checkFields E0 i.1; pure fun f => if f = 4 then i.2 else .ok c)) ∧
  (let S := NtCallIs E0 mk0 intT (fun _ => .ok []); let f := fun (i : R (Option PStr) × PStr × Pairs) => namedTuple E0 mk0 intT (fun _ => .ok []) i.1 i.2.1 i.2.2; ¬ OnlyP S (fun i => f (i.1, i.2.1, i.2.2.1.map fun p => (p.1, intT), i.2.2.2)) ∧ ¬ OnlyP S (fun i => f (.ok none, i.2)) ∧
    ¬ OnlyP S (fun i => (f i).map fun r => (((r.1.1.1, i.2.2.1.map (·.1), r.1.1.2.2), r.1.2), r.2)) ∧ ¬ OnlyP S (fun i => match i.2.2.2 with | some e => .error e | none => f i) ∧ ¬ OnlyP S (fun i => f (i.1, i.2.1, i.2.2.1, none)) ∧
    ¬ OnlyP S (fun i => (f i).map fun r => ((r.1.1, r.1.2.1, badA), r.2))) ∧
  ¬ (∀ a b l r, NtMroIs a b l r ↔ r = .ok [b]) ∧
  (let N := fun (init : C0 → R Unit) (g : NtNewIn → NtNewIn) (h : Made C0 → Made C0) => ¬ OnlyP (NtNewIs E0 mk0 init) (fun i => (fN init (g i)).map h); let ok : C0 → R Unit := fun _ => .ok ();
    N inI (fun (a, b, c) => (a, .nt :: b, c)) id ∧ N inI (fun (a, b, _, c) => (a, b, false, c)) id ∧ N inI (fun (a, b, c) => (a, b.filter (· ≠ .other), c)) id ∧
    N inI (fun (a, b, c, d, _, f) => (a, b, c, d, .none, f)) id ∧ N inI (fun (a, b, c, d, e, f) => (a, b, c, d, e, f.filter fun x => x.key ∉ prohibited)) id ∧ N inI (fun (a, b, c, d, e, f) => (a, b, c, d, e, f.map fun x => { x with setName := .absent })) id ∧ N inI (fun (a, b, c) => (a, b.filter (· ≠ .generic), c)) id ∧ N inI (fun (a, b, c) => (a, .generic :: b, c)) id ∧
    N ok id (onC fun c => { c with bases := c.bases.map fun b => if b = .tup then .nt else b }) ∧ N ok id (onC fun c => { c with getitem := none }) ∧ N ok id (onC fun c => { c with cls := (c.cls.1, badA, c.cls.2.2) }) ∧ N ok id (onC fun c => { c with cls := (c.cls.1, c.cls.2.1, badA) }) ∧
    N ok id (onC fun c => { c with assigned := c.assigned.map fun p => (p.1, .none) }) ∧ N ok id (onC fun c => { c with inited := false })) ∧
  (let S := FieldsIs E0; ¬ OnlyP S (fun o => match o with | .fn f => do let l ← f 3; pure (l.map (·.1), fun k => do let a ← f k; if k ≠ 4 then checkFields E0 a else pure a) | o => ownFields E0 o) ∧ ¬ OnlyP S (fun o => match o with | .fn f => do let r ← ownFields E0 (.fn f); pure (r.1, f) | o => ownFields E0 o)) ∧
  (let ns := [it "a"]; let S := DefaultsIs ns; let f := fun (l : List PStr) => defaultsF ns l []; ¬ OnlyP S (fun _ => .ok (ns.map (·.key))) ∧ ¬ OnlyP S (fun l => .ok (l.filter fun n => ns.any (·.key = n))) ∧ ¬ OnlyP S (fun l => f l.reverse)) ∧
  (let S := FillIs (α := Nat) E0; let f := fun (i : FillIn Nat) => fill E0 i.1 i.2.1 i.2.2.1 i.2.2.2; ¬ OnlyP S (fun (c, n, l, i) => f (c, n, l, i.map fun x => if x.key ∈ special then { x with key := cs "q" } else x)) ∧ ¬ OnlyP S (fun (c, n, _, i) => f (c, n, [], i)) ∧ ¬ OnlyP S (fun (c, n, l, i) => f (c, n, l, i.filter fun x => x.key ∉ l)) ∧
    ¬ OnlyP S (fun i => ((f i).1, (f i).2.1.map fun p => (.str p.2.2, p.2.1, p.2.2), (f i).2.2)) ∧ ¬ OnlyP S (fun i => ((f i).1, (f i).2.1, (f i).2.2.map fun e => (e.1, none))) ∧ ¬ OnlyP S (fun (c, n, l, i) => f (c, n, l, i.map fun x => match x.setName with | .fails _ => { x with setName := .absent } | _ => x)))
instance iC0 : DecidableEq C0 := inferInstance
instance iNs : DecidableEq (R Ns) := inferInstance
instance iNamed : DecidableEq (List (Ob × C0 × PStr)) := inferInstance
instance iAs : DecidableEq (List (PStr × Ob)) := inferInstance
instance iHead : DecidableEq (C0 × R Ns × R Ns) := inferInstance
instance iGet : DecidableEq (Option ClassMethod) := inferInstance
instance iTail : DecidableEq (List (PStr × Ob) × List (Ob × C0 × PStr) × Bool) := inferInstance
instance iTail2 : DecidableEq (List NB × Option ClassMethod × List (PStr × Ob) × List (Ob × C0 × PStr) × Bool) := instDecidableEqProd
instance iNCv : DecidableEq NCv := instDecidableEqProd
instance : DecidableEq (Except Er ((Er × PStr) ⊕ NCv)) := inferInstance
set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem ntWrong : NtWrong := by
  have hN : ∀ (init : C0 → R Unit) (g : NtNewIn → NtNewIn) (h : Made C0 → Made C0) (i : NtNewIn), ((fN init (g i)).map h).map pNC ≠ (fN init i).map pNC → ¬ OnlyP (NtNewIs E0 mk0 init) (fun i => (fN init (g i)).map h) := fun init g h i k x => k (congrArg (Except.map pNC) ((ntNewE E0 mk0 init i _).1 ((x i _).2 rfl)))
  let ok : C0 → R Unit := fun _ => .ok ()
  let gB : NtNewIn := ([], [.nt, .generic], false, .ok none, .none, [it "x"])
  let P := fun (b : Nm C0 × List Ob) => (b.1.1, b.2)
  refine ⟨⟨notAt (eagerE E0) id (fun _ => ()) 1 (aa badT, .ok []) (by decide +kernel), notAt (eagerE E0) id (fun _ => ()) 4 (aa intT, .ok []) (by decide +kernel), notAt (eagerE E0) id (fun _ => ()) 2 (aa intT, .ok []) (by decide +kernel)⟩,
    ⟨notAt (ntCallE E0 mk0 intT _) (fun b => b.1.2.1) P 4 (.ok none, [], aa badT, none) (by decide +kernel), notAt (ntCallE E0 mk0 intT _) (fun b => b.1.2.1) P 4 (.ok (some []), [], [], none) (by decide +kernel), notAt (ntCallE E0 mk0 intT _) (fun b => b.1.2.1) P 4 (.ok none, [], aa intT ++ aa intT, none) (by decide +kernel),
      notAt (ntCallE E0 mk0 intT _) (fun b => b.1.2.1) P 4 (.ok none, [], aa badT, some ("X", [])) (by decide +kernel), notAt (ntCallE E0 mk0 intT _) (fun b => b.1.2.1) P 4 (.ok none, [], [], some ("X", [])) (by decide +kernel), notAt (ntCallE E0 mk0 intT _) (fun b => b.1.2.2) P 4 (.ok none, [], [], none) (by decide +kernel)⟩,
    fun h => absurd ((h intT strT [] _).2 rfl) (fun k => absurd (k.2 (by decide)) (by decide +kernel)),
    ⟨hN _ _ _ ([], [], ntB.2.2) (by decide +kernel), hN _ _ _ ([], [.nt], true, ntB.2.2.2) (by decide +kernel), hN _ _ _ ([], [.nt, .other], ntB.2.2) (by decide +kernel), hN _ _ _ ([], [.nt], false, .ok none, .dict (aa intT) (.ok []), []) (by decide +kernel), hN _ _ _ ([], [.nt], false, .ok none, .none, [it "_make"]) (by decide +kernel),
      hN _ _ _ ([], [.nt], false, .ok none, .none, [it "a" intT (.call none)]) (by decide +kernel), hN _ _ _ ([], [.nt, .generic], ntB.2.2) (by decide +kernel), hN _ _ _ ntB (by decide +kernel),
      hN _ _ _ gB (by decide +kernel), hN _ _ _ gB (by decide +kernel), hN _ _ _ gB (by decide +kernel), hN _ _ _ gB (by decide +kernel), hN _ _ _ gB (by decide +kernel), hN _ _ _ gB (by decide +kernel)⟩,
    ⟨notAt (fieldsE E0) (·.2) (·.1) 4 (.fn fun k => if k = 3 then .ok (aa badT) else .ok []) (by decide +kernel), notAt (fieldsE E0) (·.2) (·.1) 1 (.fn fun k => if k = 3 then .ok [] else .ok (aa badT)) (by decide +kernel)⟩,
    ⟨notOnlyP (defaultsE _) [] (by decide +kernel), notOnlyP (defaultsE _) [cs "a", cs "b"] (by decide +kernel), notOnlyP (defaultsE _) [cs "a", cs "b"] (by decide +kernel)⟩,
    notOnlyP (fillE E0) (0, [], [], [it "__name__"]) (by decide +kernel), notOnlyP (fillE E0) (0, [], [cs "a"], [it "a"]) (by decide +kernel), notOnlyP (fillE E0) (0, [], [cs "a"], [it "a" intT (.call none)]) (by decide +kernel),
    notOnlyP (fillE E0) (0, [], [], [it "a" intT (.call none)]) (by decide +kernel), notOnlyP (fillE E0) (0, [], [], [it "a" intT (.call (some ("X", [])))]) (by decide +kernel), notOnlyP (fillE E0) (0, [], [], [it "a" intT (.fails ("X", []))]) (by decide +kernel)⟩
/-- `_make_nmtuple` hands its arguments to `collections.namedtuple`, whose exception passes, and gives the function to the class and to its `__new__`. -/
def MakeIs : Prop := ∀ (α : Type) (mk : Mk α) n f (a : Annot) m d (r : R (Nm α)), After (mk n f d m) r (fun x => r = .ok (x, a, a)) ↔ r = makeNm mk n f a m d
theorem makeIs : MakeIs := fun _ _ _ _ _ _ _ _ => after_iff _ _ _
/-- Wrong for `_make_nmtuple`: no defaults; no module; other fields; `__annotate__` of the class or of `__new__` is lost. -/
def MakeWrong : Prop := let N := fun (g : PStr → List PStr → Option PStr → List Ob → PStr × List PStr × List Ob × Option PStr) => ¬ ∀ n f a m d, (makeNm mk0 n f a m d).map (·.1) = .ok (g n f m d)
  N (fun n f m _ => (n, f, [], m)) ∧ N (fun n f _ d => (n, f, d, none)) ∧ N (fun n f m d => (n, f.reverse, d, m)) ∧
  ¬ (∀ n f a m d, (makeNm mk0 n f a m d).map (fun r => r.2.1 1) = .ok (badA 1)) ∧ ¬ (∀ n f a m d, (makeNm mk0 n f a m d).map (fun r => r.2.2 1) = .ok (badA 1))
theorem makeWrong : MakeWrong := ⟨fun h => absurd (h [] [] (fun _ => .ok []) none [intT]) (by decide +kernel), fun h => absurd (h [] [] (fun _ => .ok []) (some []) []) (by decide +kernel), fun h => absurd (h [] [[1], [2]] (fun _ => .ok []) none []) (by decide +kernel), fun h => absurd (h [] [] (fun _ => .ok []) none []) (by decide +kernel), fun h => absurd (h [] [] (fun _ => .ok []) none []) (by decide +kernel)⟩
def NtRow : Prop := MakeIs ∧ (∀ E, OnlyP (EagerIs E) (fun i => eager E i.1 i.2)) ∧ (∀ (α : Type) (E : Env) (mk : Mk α) self texts, OnlyP (NtCallIs E mk self texts) (fun i => namedTuple E mk self texts i.1 i.2.1 i.2.2)) ∧ (∀ a b l r, NtMroIs a b l r ↔ r = ntMro a b l) ∧
  (∀ (α : Type) (E : Env) (mk : Mk α) init, OnlyP (NtNewIs E mk init) (fun i => ntNew E mk init i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2.1 i.2.2.2.2.2)) ∧ (∀ E, OnlyP (FieldsIs E) (ownFields E)) ∧ (∀ ns, OnlyP (DefaultsIs ns) (fun l => defaultsF ns l [])) ∧ (∀ (α : Type) E, OnlyP (FillIs (α := α) E) (fun i => fill E i.1 i.2.1 i.2.2.1 i.2.2.2)) ∧ MakeWrong ∧ NtWrong
theorem ntRow_proven : NtRow := ⟨makeIs, eagerE, fun _ E mk s t => ntCallE E mk s t, fun _ _ _ _ => iteE .., fun _ E mk i => ntNewE E mk i, fieldsE, defaultsE, fun _ E => fillE E, makeWrong, ntWrong⟩
end PyLean.CoreLibs.TypingMod
