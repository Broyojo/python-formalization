import PyLean.CoreLibs.TypingMod.Rows5
import PyLean.CoreLibs.TypingMod.Forms

/-! `oeq`, that two objects are one key of a dict, is an equivalence. -/

namespace PyLean.CoreLibs.TypingMod

/-- Each item of one list has a partner in the other. -/
def Same (P : Ob → Ob → Prop) (l m : List Ob) : Prop := (∀ a ∈ l, ∃ b ∈ m, P a b) ∧ ∀ b ∈ m, ∃ a ∈ l, P a b
abbrev Q (n : Nat) (a b : Ob) : Prop := eqF false n a b = true
theorem all2_iff (f : Ob → Ob → Bool) (l m : List Ob) : (decide (l.length = m.length) && (l.zip m).all fun p => f p.1 p.2) = true ↔ Each (fun a b => f a b = true) l m := by
  rw [Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true]; unfold Each
  refine and_congr_right fun h => ⟨fun k i a b h1 h2 => k (a, b) (List.mem_of_getElem? (i := i) (by rw [List.getElem?_zip_eq_some]; exact ⟨h1, h2⟩)), fun k p hp => ?_⟩
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hp
  rw [List.getElem?_zip_eq_some] at hi; exact k i _ _ hi.1 hi.2
theorem same_iff (f : Ob → Ob → Bool) (l m : List Ob) : ((l.all fun a => m.any (f a)) && m.all fun b => l.any (f · b)) = true ↔ Same (fun a b => f a b = true) l m := by
  unfold Same; simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true]
theorem all2_and (f : Ob → Ob → Bool) (l m : List Ob) : (l.length = m.length ∧ ((l.zip m).all fun p => f p.1 p.2) = true) ↔ Each (fun a b => f a b = true) l m := by rw [← all2_iff, Bool.and_eq_true, decide_eq_true_iff]
theorem all2_dec (f : Ob → Ob → Bool) (l m : List Ob) : (decide (l.length = m.length) = true ∧ ((l.zip m).all fun p => f p.1 p.2) = true) ↔ Each (fun a b => f a b = true) l m := by rw [← all2_iff, Bool.and_eq_true]
theorem same_and (f : Ob → Ob → Bool) (l m : List Ob) : ((l.all fun a => m.any (f a)) = true ∧ (m.all fun b => l.any (f · b)) = true) ↔ Same (fun a b => f a b = true) l m := by rw [← same_iff, Bool.and_eq_true]
theorem each_refl {P : Ob → Ob → Prop} (l : List Ob) (h : ∀ a ∈ l, P a a) : Each P l l := ⟨rfl, fun i a b h1 h2 => by rw [h1] at h2; cases h2; exact h a (List.mem_of_getElem? h1)⟩
theorem each_symm {P : Ob → Ob → Prop} (h : ∀ a b, P a b → P b a) {l m : List Ob} (k : Each P l m) : Each P m l := ⟨k.1.symm, fun i a b h1 h2 => h _ _ (k.2 i b a h2 h1)⟩
theorem each_trans {P : Ob → Ob → Prop} (h : ∀ a b c, P a b → P b c → P a c) {l m o : List Ob} (k : Each P l m) (k' : Each P m o) : Each P l o := by
  refine ⟨k.1.trans k'.1, fun i a c h1 h2 => ?_⟩
  have hi : i < m.length := by rw [← k.1]; exact (List.getElem?_eq_some_iff.1 h1).1
  exact h _ _ _ (k.2 i a _ h1 (List.getElem?_eq_getElem hi)) (k'.2 i _ c (List.getElem?_eq_getElem hi) h2)
theorem same_refl {P : Ob → Ob → Prop} (l : List Ob) (h : ∀ a ∈ l, P a a) : Same P l l := ⟨fun a ha => ⟨a, ha, h a ha⟩, fun a ha => ⟨a, ha, h a ha⟩⟩
theorem same_symm {P : Ob → Ob → Prop} (h : ∀ a b, P a b → P b a) {l m : List Ob} (k : Same P l m) : Same P m l := ⟨fun b hb => (k.2 b hb).elim fun a ha => ⟨a, ha.1, h _ _ ha.2⟩, fun a ha => (k.1 a ha).elim fun b hb => ⟨b, hb.1, h _ _ hb.2⟩⟩
theorem same_trans {P : Ob → Ob → Prop} (h : ∀ a b c, P a b → P b c → P a c) {l m o : List Ob} (k : Same P l m) (k' : Same P m o) : Same P l o :=
  ⟨fun a ha => by obtain ⟨b, hb, h1⟩ := k.1 a ha; obtain ⟨c, hc, h2⟩ := k'.1 b hb; exact ⟨c, hc, h _ _ _ h1 h2⟩, fun c hc => by obtain ⟨b, hb, h1⟩ := k'.2 c hc; obtain ⟨a, ha, h2⟩ := k.2 b hb; exact ⟨a, ha, h _ _ _ h2 h1⟩⟩
/-- One step of `oeq`, as a relation. -/
def Step (P : Ob → Ob → Prop) : Ob → Ob → Prop
  | .val v _, .val w _ => v = w
  | .tup l, .tup m | .lst l, .lst m => Each P l m
  | .gen k o l _ _, .gen k' o' m _ _ => (k = .literal ∧ k' = .literal ∧ Same (fun a b => P a b ∧ sameTy a b = true) l m) ∨ (k ≠ .literal ∧ k' ≠ .literal ∧ P o o' ∧ Each P l m)
  | .ann o l, .ann o' m => P o o' ∧ Each P l m
  | .ga o l s, .ga o' m s' => s = s' ∧ P o o' ∧ Each P l m
  | .union l, .union m => Same P l m
  | .fwd a m o _ c, .fwd a' m' o' _ c' => a = a' ∧ m = m' ∧ o = o' ∧ c = c'
  | a, b => a = b
theorem step_iff (n : Nat) (a b : Ob) : Q (n + 1) a b ↔ Step (Q n) a b := by
  cases a <;> cases b <;> simp only [Q, eqF, Step, Bool.false_and, Bool.false_eq_true, reduceCtorEq, decide_eq_true_eq, decide_false, Bool.and_eq_true] <;> try rfl
  · exact all2_and (eqF false n) ..
  · exact all2_and (eqF false n) ..
  · rename_i k o l _ _ k' o' m _ _
    by_cases h1 : k = .literal <;> by_cases h2 : k' = .literal
    · rw [if_pos (.inl h1)]; simp only [h1, h2, decide_true, Bool.true_and, ne_eq, not_true_eq_false, false_and, or_false, true_and]
      rw [same_iff]; simp only [Bool.and_eq_true]
    · rw [if_pos (.inl h1)]; simp [h1, h2, Ne.symm h2]
    · rw [if_pos (.inr h2)]; simp [h1, h2]
    · rw [if_neg (by simp [h1, h2])]; simp only [h1, h2, false_and, false_or, ne_eq, not_false_eq_true, true_and, Bool.and_eq_true]; exact and_congr_right fun _ => all2_dec (eqF false n) ..
  · exact and_congr_right fun _ => all2_and (eqF false n) ..
  · rw [and_assoc]; exact and_congr_right fun _ => and_congr_right fun _ => all2_and (eqF false n) ..
  · exact same_and (eqF false n) ..
theorem sameTy_refl (a : Ob) : sameTy a a = true := by cases a <;> simp [sameTy]
theorem sameTy_symm (a b : Ob) (h : sameTy a b = true) : sameTy b a = true := by cases a <;> cases b <;> simp [sameTy] at * <;> exact h.symm
theorem step_gen {P : Ob → Ob → Prop} {k o l n i} {b : Ob} (h : Step P (.gen k o l n i) b) : ∃ k' o' l' n' i', b = .gen k' o' l' n' i' := by cases b <;> simp [Step] at h ⊢
theorem step_refl {P : Ob → Ob → Prop} (a : Ob) (h : ∀ b, depth b < depth a → P b b) : Step P a a := by
  have hl : ∀ (l : List Ob) x, x ∈ l → depth x ≤ depths l := by
    intro l; induction l with
    | nil => intro x h; cases h
    | cons b l ih => intro x hx; rw [depths]; rcases List.mem_cons.1 hx with rfl | hx
                     · exact Nat.le_max_left ..
                     · exact Nat.le_trans (ih x hx) (Nat.le_max_right ..)
  cases a with
  | tup l => exact each_refl l fun x hx => h x (by have := hl l x hx; simp only [depth]; omega)
  | lst l => exact each_refl l fun x hx => h x (by have := hl l x hx; simp only [depth]; omega)
  | gen k o l n i =>
    have ho := h o (by simp only [depth]; omega)
    have hx : ∀ x ∈ l, P x x := fun x hx => h x (by have := hl l x hx; simp only [depth]; omega)
    by_cases hk : k = .literal
    · exact .inl ⟨hk, hk, same_refl l fun x hx' => ⟨hx x hx', sameTy_refl x⟩⟩
    · exact .inr ⟨hk, hk, ho, each_refl l hx⟩
  | ann o l => exact ⟨h o (by simp only [depth]; omega), each_refl l fun x hx => h x (by have := hl l x hx; simp only [depth]; omega)⟩
  | ga o l s => exact ⟨rfl, h o (by simp only [depth]; omega), each_refl l fun x hx => h x (by have := hl l x hx; simp only [depth]; omega)⟩
  | union l => exact same_refl l fun x hx => h x (by have := hl l x hx; simp only [depth]; omega)
  | fwd => exact ⟨rfl, rfl, rfl, rfl⟩
  | _ => exact rfl
theorem step_symm {P : Ob → Ob → Prop} (h : ∀ a b, P a b → P b a) (a b : Ob) (k : Step P a b) : Step P b a := by
  cases a <;> cases b <;> simp only [Step, reduceCtorEq] at k ⊢ <;> try exact k.symm
  · exact each_symm h k
  · exact each_symm h k
  · rcases k with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩
    · exact .inl ⟨h2, h1, same_symm (fun a b k => ⟨h a b k.1, sameTy_symm a b k.2⟩) h3⟩
    · exact .inr ⟨h2, h1, h _ _ h3, each_symm h h4⟩
  · exact ⟨h _ _ k.1, each_symm h k.2⟩
  · exact ⟨k.1.symm, h _ _ k.2.1, each_symm h k.2.2⟩
  · exact same_symm h k
  · exact ⟨k.1.symm, k.2.1.symm, k.2.2.1.symm, k.2.2.2.symm⟩
theorem step_val {P : Ob → Ob → Prop} (v t : Nat) (b : Ob) : Step P (.val v t) b ↔ ∃ u, b = .val v u := by cases b <;> simp [Step, eq_comm]
theorem step_trans {P : Ob → Ob → Prop} (h : ∀ a b c, P a b → P b c → P a c) (h' : ∀ a b c, P a b ∧ sameTy a b = true → P b c ∧ sameTy b c = true → P a c ∧ sameTy a c = true) (a b c : Ob) (k : Step P a b) (k' : Step P b c) : Step P a c := by
  cases a <;> cases b <;> simp only [Step, reduceCtorEq] at k <;> first
    | (subst k; exact k')
    | (cases k; exact k')
    | (cases c <;> simp only [Step, reduceCtorEq] at k' ⊢ <;> first
      | exact k.trans k'
      | exact each_trans h k k'
      | exact same_trans h k k'
      | exact ⟨h _ _ _ k.1 k'.1, each_trans h k.2 k'.2⟩
      | exact ⟨k.1.trans k'.1, h _ _ _ k.2.1 k'.2.1, each_trans h k.2.2 k'.2.2⟩
      | exact ⟨k.1.trans k'.1, k.2.1.trans k'.2.1, k.2.2.1.trans k'.2.2.1, k.2.2.2.trans k'.2.2.2⟩
      | (rcases k with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ <;> rcases k' with ⟨g1, g2, g3⟩ | ⟨g1, g2, g3, g4⟩
         · exact .inl ⟨h1, g2, same_trans h' h3 g3⟩
         · exact absurd h2 g1
         · exact absurd g1 h2
         · exact .inr ⟨h1, g2, h _ _ _ h3 g3, each_trans h h4 g4⟩))
theorem q_trans : ∀ n a b c, Q n a b → Q n b c → Q n a c
  | 0, _, _, _, h, _ => by cases h
  | n + 1, a, b, c, h, h' => by
    rw [step_iff] at *
    refine step_trans (q_trans n) (fun a b c h1 h2 => ⟨q_trans n a b c h1.1 h2.1, ?_⟩) a b c h h'
    cases n with
    | zero => cases h1.1
    | succ n =>
      have g1 := h1.1; have g2 := h2.1; rw [step_iff] at g1 g2
      cases a with
      | val v t =>
        obtain ⟨u, rfl⟩ := (step_val v t b).1 g1; obtain ⟨w, rfl⟩ := (step_val v u c).1 g2
        have e1 := h1.2; have e2 := h2.2; simp only [sameTy, decide_eq_true_eq] at *; exact e1.trans e2
      | gen k o l n i =>
        obtain ⟨_, _, _, _, _, rfl⟩ := step_gen g1; obtain ⟨_, _, _, _, _, rfl⟩ := step_gen g2
        have e1 := h1.2; have e2 := h2.2; simp only [sameTy, decide_eq_true_eq] at *; exact e1.trans e2
      | _ => rfl
theorem q_symm : ∀ n a b, Q n a b → Q n b a
  | 0, _, _, h => by cases h
  | n + 1, a, b, h => by rw [step_iff] at *; exact step_symm (q_symm n) a b h
theorem q_refl : ∀ n a, depth a ≤ n → Q n a a
  | 0, a, h => by cases a <;> simp [depth] at h
  | n + 1, a, h => by rw [step_iff]; exact step_refl a fun b hb => q_refl n b (by omega)
theorem step_mono {P R : Ob → Ob → Prop} (a b : Ob) (h : ∀ x y, depth x < depth a → (P x y ↔ R x y)) : Step P a b ↔ Step R a b := by
  have hl : ∀ (l : List Ob) x, x ∈ l → depth x ≤ depths l := by
    intro l; induction l with
    | nil => intro x h; cases h
    | cons b l ih => intro x hx; rw [depths]; rcases List.mem_cons.1 hx with rfl | hx
                     · exact Nat.le_max_left ..
                     · exact Nat.le_trans (ih x hx) (Nat.le_max_right ..)
  have e : ∀ {P R : Ob → Ob → Prop} (l m : List Ob), (∀ x y, x ∈ l → (P x y ↔ R x y)) → (Each P l m ↔ Each R l m) := fun l m k => and_congr_right fun _ => forall_congr' fun i => forall_congr' fun a => forall_congr' fun b => forall_congr' fun h1 => forall_congr' fun _ => k a b (List.mem_of_getElem? h1)
  have s : ∀ {P R : Ob → Ob → Prop} (l m : List Ob), (∀ x y, x ∈ l → (P x y ↔ R x y)) → (Same P l m ↔ Same R l m) := fun l m k => and_congr (forall_congr' fun a => forall_congr' fun ha => exists_congr fun b => and_congr_right fun _ => k a b ha) (forall_congr' fun b => forall_congr' fun _ => exists_congr fun a => and_congr_right fun ha => k a b ha)
  cases a <;> cases b <;> simp only [Step, reduceCtorEq]
  · rename_i l m; exact e l m fun x y hx => h x y (by have := hl l x hx; simp only [depth]; omega)
  · rename_i l m; exact e l m fun x y hx => h x y (by have := hl l x hx; simp only [depth]; omega)
  · rename_i k o l _ _ k' o' m _ _
    have hx : ∀ x y, x ∈ l → (P x y ↔ R x y) := fun x y hx => h x y (by have := hl l x hx; simp only [depth]; omega)
    rw [s l m fun x y k => and_congr_left fun _ => hx x y k, e l m hx, h o o' (by simp only [depth]; omega)]
  · rename_i o l o' m; rw [h o o' (by simp only [depth]; omega), e l m fun x y hx => h x y (by have := hl l x hx; simp only [depth]; omega)]
  · rename_i o l _ o' m _; rw [h o o' (by simp only [depth]; omega), e l m fun x y hx => h x y (by have := hl l x hx; simp only [depth]; omega)]
  · rename_i l m; exact s l m fun x y hx => h x y (by have := hl l x hx; simp only [depth]; omega)
/-- The bound on the nesting has no effect once it is as large as the depth of the first object. -/
theorem q_stable : ∀ n m a b, depth a ≤ n → depth a ≤ m → (Q n a b ↔ Q m a b)
  | 0, _, a, _, h, _ => by cases a <;> simp [depth] at h
  | _ + 1, 0, a, _, _, h => by cases a <;> simp [depth] at h
  | n + 1, m + 1, a, b, h, h' => by rw [step_iff, step_iff]; exact step_mono a b fun x y hx => q_stable n m x y (by omega) (by omega)
theorem oeq_at (n : Nat) (a b : Ob) (h : depth a ≤ n) : oeq a b = true ↔ Q n a b := q_stable _ _ a b (Nat.le_max_left ..) h
theorem oeqEquiv : Equiv oeq where
  refl a := (oeq_at (depth a) a a (Nat.le_refl _)).2 (q_refl _ a (Nat.le_refl _))
  symm a b h := (oeq_at (max (depth a) (depth b)) b a (Nat.le_max_right ..)).2 (q_symm _ a b ((oeq_at _ a b (Nat.le_max_left ..)).1 h))
  trans a b c h h' := by
    have ha : depth a ≤ depth a + depth b := by omega
    have hb : depth b ≤ depth a + depth b := by omega
    exact (oeq_at _ a c ha).2 (q_trans _ a b c ((oeq_at _ a b ha).1 h) ((oeq_at _ b c hb).1 h'))
/-- One step of `oeq`: how two objects are compared, by the class of each. -/
theorem oeq_step (a b : Ob) : oeq a b = true ↔ Step (fun x y => oeq x y = true) a b := by
  rw [oeq_at (depth a + 1) a b (by omega), step_iff]
  exact step_mono a b fun x y hx => (oeq_at (depth a) x y (by omega)).symm
theorem pairEquiv : Equiv pairEq where
  refl a := by unfold pairEq; rw [oeqEquiv.refl, sameTy_refl]; rfl
  symm a b h := by unfold pairEq at *; rw [Bool.and_eq_true] at *; exact ⟨oeqEquiv.symm _ _ h.1, sameTy_symm _ _ h.2⟩
  trans a b c h h' := by
    unfold pairEq at *; rw [Bool.and_eq_true] at *
    refine ⟨oeqEquiv.trans _ _ _ h.1 h'.1, ?_⟩
    cases a with
    | val v t =>
      obtain ⟨u, rfl⟩ := (step_val v t b).1 ((oeq_step _ _).1 h.1); obtain ⟨w, rfl⟩ := (step_val v u c).1 ((oeq_step _ _).1 h'.1)
      have e1 := h.2; have e2 := h'.2; simp only [sameTy, decide_eq_true_eq] at *; exact e1.trans e2
    | gen k o l n i =>
      obtain ⟨_, _, _, _, _, rfl⟩ := step_gen ((oeq_step _ _).1 h.1); obtain ⟨_, _, _, _, _, rfl⟩ := step_gen ((oeq_step _ _).1 h'.1)
      have e1 := h.2; have e2 := h'.2; simp only [sameTy, decide_eq_true_eq] at *; exact e1.trans e2
    | _ => rfl
/-- `==` of the aliases of typing.py is transitive. -/
def EqTrans : Prop := ∀ a b c : Ob, peq a b = true → peq b c = true → peq a c = true
/-- `Annotated[list, 1] == List[list] == Annotated[list, 2]`. -/
theorem eqTrans_refuted : ¬ EqTrans := fun h => by
  have := h (.ann listT [.val 1 0]) (.gen .plain listT [listT] (some "List") false) (.ann listT [.val 2 0]) (by decide +kernel) (by decide +kernel); revert this; decide +kernel
end PyLean.CoreLibs.TypingMod
