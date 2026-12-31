import PyLean.CoreLibs.Hamt.Shape

/-! hamt_node_assoc(): what it gives, for each well-formed tree -/

namespace PyLean.CoreLibs.Hamt

open PyLean.CoreLibs.Blt (Op Exc Res up)

set_option linter.unusedSectionVars false
variable {O E S α β : Type} [DecidableEq O]

/-- There is an array node on the way that a hash takes from the node. -/
def onPath : Nat → Node O → Nat → H32 → Bool
  | 0, _, _, _ => false
  | _ + 1, .array _ _, _, _ => true
  | _ + 1, .collision _ _, _, _ => false
  | n + 1, .bitmap bm l, s, hash => if bm.getLsbD (mask_ hash s) = true then match l[bitindex_ bm (bitpos_ hash s)]? with
      | some (.inr c) => onPath n c (s + 5) hash
      | _ => false
    else false

/-- What comes of storing v under k in the tree t: the same node and no new key, when a key like k is there with the very value v and no array
node is on the way; else a new well-formed tree, which has either v in the place of the old value of a key like k, and this old key, or, when no key of
the same hash is like k, the pair (k, v) more, between two old ones, and then added_leaf is set. -/
def AsPost (h : O → H32) (q : O → O → Bool) (n s : Nat) (h0 : H32) (t : Node O) (k v : O) (a : Bool) (r : AsV O) : Prop :=
  (r = (none, a) ∧ onPath n t s (h k) = false ∧ ∃ A k0 B, t.pairs = A ++ (k0, v) :: B ∧ Like q k k0) ∨
  ∃ t', r.1 = some t' ∧ Shape h n s h0 t' ∧
    ((r.2 = a ∧ ∃ A k0 v0 B, t.pairs = A ++ (k0, v0) :: B ∧ t'.pairs = A ++ (k0, v) :: B ∧ Like q k k0 ∧ (v0 = v → onPath n t s (h k) = true)) ∨
     (r.2 = true ∧ (∃ A B, t.pairs = A ++ B ∧ t'.pairs = A ++ (k, v) :: B) ∧ ∀ p ∈ t.pairs, h p.1 = h k → ¬Like q k p.1))

variable {h : O → H32} {q : O → O → Bool} {N : Keys O E S} {H : O → Prop} {A : O → O → Prop}

theorem bits_zero : bits 0#32 = [] := by decide
theorem low_zero {m} : low 0#32 m = [] := List.filter_eq_nil_iff.2 fun i _ => by simp
theorem high_zero {m} : high 0#32 m = [] := List.filter_eq_nil_iff.2 fun i _ => by simp
theorem bits_one {m} (l : m < 32) : bits (1#32 <<< m) = [m] := by
  have := or_bits (bm := 0#32) l; rwa [BitVec.zero_or, low_zero, high_zero] at this
theorem empty_shape {n s h0} (l : s ≤ 30) (g : 40 ≤ s + 5 * n) : Shape h n s h0 (emptyNode : Node O) := by
  cases n with
  | zero => omega
  | succ n => exact ⟨l, Nat.zero_le _, by rw [bits_zero]; trivial⟩
theorem leaf_shape {n s h0 k v} (l : s ≤ 30) (g : 40 ≤ s + 5 * n) (a : Agree s (h k) h0) : Shape h n s h0 (.bitmap (bitpos_ (h k) s) [.inl (k, v)]) := by
  cases n with
  | zero => omega
  | succ n => exact ⟨l, by simp, by unfold bitpos_; rw [bits_one mask_lt]; exact ⟨⟨a, rfl⟩, trivial⟩⟩
/-- A pair goes into the empty node. -/
theorem into_empty {rec : AsF E S O} {hash s} {k v : O} {a} : bitmapAssoc_ N rec 0#32 [] s hash k v a = pure (some (.bitmap (bitpos_ hash s) [.inl (k, v)]), true) := by
  unfold bitmapAssoc_
  simp only [BitVec.zero_and, ne_eq, not_true_eq_false, ite_false, BitVec.zero_or]
  rw [ite_eq_right (by decide)]; simp
theorem node_empty {n s hash} {k v : O} {a} (l : s ≤ 30) (g : 40 ≤ s + 5 * n) : nodeAssoc N n emptyNode s hash k v a = pure (some (.bitmap (bitpos_ hash s) [.inl (k, v)]), true) := by
  cases n with
  | zero => omega
  | succ n => unfold emptyNode nodeAssoc; rw [ite_eq_right (by omega)]; exact into_empty

/-- The law of hamt_node_assoc() at one depth -/
def AsLaw (h : O → H32) (q : O → O → Bool) (N : Keys O E S) (H : O → Prop) (A : O → O → Prop) (n s : Nat) : Prop :=
  ∀ t h0 k v a, Shape h n s h0 t → Agree s (h k) h0 → H k → (∀ p ∈ t.pairs, H p.1) → (∀ p ∈ t.pairs, A k p.1) → Tri N H A (nodeAssoc N n t s (h k) k v a) (AsPost h q n s h0 t k v a)

theorem pair_eq {A B : List α} {p} (e : [p] = A ++ B) : A ++ B = [p] ∧ (A = [] ∧ B = [p] ∨ A = [p] ∧ B = []) := by
  refine ⟨e.symm, ?_⟩
  cases A with
  | nil => exact .inl ⟨rfl, e.symm⟩
  | cons x A => cases A with
    | nil => simp at e; exact .inr ⟨by rw [e.1], e.2⟩
    | cons y A => simp at e
theorem newBoc_tri (st : Steady N h q H A) {n s h0} {k1 v1 k2 v2 : O} (m5 : s % 5 = 0) (g : 40 ≤ s + 5 * n) (ls : s ≤ 35) (ih : AsLaw h q N H A n s)
    (a1 : Agree s (h k1) h0) (a2 : Agree s (h k2) h0) (hn : ¬Like q k2 k1) (h1 : H k1) (h2 : H k2) (ha : A k2 k1) :
    Tri N H A (newBitmapOrCollision_ N (nodeAssoc N n) s k1 v1 (h k2) k2 v2) fun c => Shape h n s h0 c ∧ (c.pairs = [(k1, v1), (k2, v2)] ∨ c.pairs = [(k2, v2), (k1, v1)]) := by
  unfold newBitmapOrCollision_
  refine tri_bind (tri_hash st h1) fun h' e => ?_
  subst e
  by_cases c : h k1 = h k2
  · rw [ite_eq_left c]; refine tri_pure ⟨?_, .inl pairs_collision⟩
    cases n with
    | zero => omega
    | succ n => exact ⟨a1, by simp, fun p m => by rcases List.mem_cons.1 m with m | m; · rw [m]
                                                  · rw [List.mem_singleton.1 m]; exact c.symm⟩
  · rw [ite_eq_right c]
    have l : s ≤ 30 := by
      by_cases l : 32 ≤ s
      · exact absurd ((a1.trans a2.symm).eq l) c
      · omega
    rw [node_empty l g]
    refine tri_bind (tri_pure (Q := fun r => r = (some (.bitmap (bitpos_ (h k1) s) [.inl (k1, v1)]), true)) rfl) fun r e => ?_
    subst e; dsimp only [got, Option.getD]
    have pe : (Node.bitmap (bitpos_ (h k1) s) [.inl (k1, v1)]).pairs = [(k1, v1)] := by rw [pairs_bitmap]; rfl
    refine tri_bind (ih _ h0 k2 v2 true (leaf_shape l g a1) a2 h2 (by rw [pe]; intro p m; rw [List.mem_singleton.1 m]; exact h1) (by rw [pe]; intro p m; rw [List.mem_singleton.1 m]; exact ha)) fun r e => ?_
    unfold AsPost at e; rw [pe] at e
    rcases e with ⟨_, _, A', k0, B, e, lk⟩ | ⟨t', e1, w, ⟨_, A', k0, v0, B, e, _, lk, _⟩ | ⟨_, ⟨A', B, e, e'⟩, _⟩⟩
    · have : (k0, v2) ∈ [(k1, v1)] := by rw [e]; simp
      cases List.mem_singleton.1 this; exact absurd lk hn
    · have : (k0, v0) ∈ [(k1, v1)] := by rw [e]; simp
      cases List.mem_singleton.1 this; exact absurd lk hn
    · refine tri_pure ?_
      rw [e1]; dsimp only; refine ⟨w, ?_⟩
      rcases (pair_eq e).2 with ⟨x, y⟩ | ⟨x, y⟩ <;> rw [e', x, y]
      · exact .inr rfl
      · exact .inl rfl

theorem all2_left {P : Nat → α → Prop} {i : Nat} : ∀ {A : List Nat} {l : List α}, All2 P A l → i ∈ A → ∃ x, x ∈ l ∧ P i x
  | [], _, _, q => by cases q
  | _ :: _, [], h, _ => h.elim
  | _ :: _, x :: _, h, q => by
    rcases List.mem_cons.1 q with q | q
    · subst q; exact ⟨x, .head _, h.1⟩
    · obtain ⟨y, a, b⟩ := all2_left h.2 q; exact ⟨y, .tail _ a, b⟩
theorem kids_none {l : List (Option (Node O))} : kids (none :: l) = kids l := by simp [kids]
theorem kids_some {n} {l : List (Option (Node O))} : kids (some n :: l) = kids l + 1 := by simp [kids]
theorem kids_app {l l' : List (Option (Node O))} : kids (l ++ l') = kids l + kids l' := by simp [kids, List.filter_append]
/-- The loop that makes the array: it keeps the pairs in order and puts the new one between two of them. -/
theorem grow_tri (st : Steady N h q H A) {n s h0 bm m} {new : Node O} {k v : O} (ls : s + 5 ≤ 30) (g : 40 ≤ s + 5 + 5 * n) (hm : bm.getLsbD m = false) (ag : Agree s (h k) h0) (mk : mask_ (h k) s = m)
    (nw : Shape h n (s + 5) (h k) new) (np : new.pairs = [(k, v)]) : ∀ (is : List Nat) (l : List (Slot O)), is.Nodup → All2 (SlotOk h (Shape h n (s + 5)) s h0) (is.filter fun i => bm.getLsbD i) l → (∀ p ∈ l.flatMap slotP, H p.1) →
    Tri N H A (grow_ N (nodeAssoc N n) (s + 5) bm m new is l true) fun r => r.2 = true ∧ All2 (KidOk (Shape h n (s + 5)) s h0) is r.1 ∧
      (m ∉ is → r.1.flatMap kidP = l.flatMap slotP ∧ kids r.1 = l.length) ∧ (m ∈ is → (∃ C D, l.flatMap slotP = C ++ D ∧ r.1.flatMap kidP = C ++ (k, v) :: D) ∧ kids r.1 = l.length + 1)
  | [], l, _, w, _ => by
    cases l with
    | nil => exact tri_pure ⟨rfl, trivial, fun _ => ⟨rfl, rfl⟩, nofun⟩
    | cons _ _ => exact w.elim
  | i :: is, l, nd, w, hh => by
    have nd' := List.nodup_cons.1 nd
    unfold grow_
    by_cases b : bm.getLsbD i = true
    · have im : m ≠ i := fun e => by rw [← e, hm] at b; cases b
      rw [ite_eq_left b]; rw [List.filter_cons, ite_eq_left b] at w
      cases l with
      | nil => exact w.elim
      | cons x l =>
        have hh' : ∀ p ∈ l.flatMap slotP, H p.1 := fun p z => hh p (by rw [List.flatMap_cons]; exact List.mem_append_right _ z)
        have next := grow_tri st ls g hm ag mk nw np is l nd'.2 w.2 hh'
        have fin : ∀ (c : Node O) (r : List (Option (Node O)) × Bool), KidOk (Shape h n (s + 5)) s h0 i (some c) → c.pairs = slotP x →
            (r.2 = true ∧ All2 (KidOk (Shape h n (s + 5)) s h0) is r.1 ∧ (m ∉ is → r.1.flatMap kidP = l.flatMap slotP ∧ kids r.1 = l.length) ∧ (m ∈ is → (∃ C D, l.flatMap slotP = C ++ D ∧ r.1.flatMap kidP = C ++ (k, v) :: D) ∧ kids r.1 = l.length + 1)) →
            (r.2 = true ∧ All2 (KidOk (Shape h n (s + 5)) s h0) (i :: is) (some c :: r.1) ∧ (m ∉ i :: is → (some c :: r.1).flatMap kidP = (x :: l).flatMap slotP ∧ kids (some c :: r.1) = (x :: l).length) ∧
              (m ∈ i :: is → (∃ C D, (x :: l).flatMap slotP = C ++ D ∧ (some c :: r.1).flatMap kidP = C ++ (k, v) :: D) ∧ kids (some c :: r.1) = (x :: l).length + 1)) := by
          intro c r ok pc ⟨r2, al, no, yes⟩
          refine ⟨r2, ⟨ok, al⟩, fun e => ?_, fun e => ?_⟩
          · obtain ⟨a, b⟩ := no fun z => e (.tail _ z)
            exact ⟨by rw [List.flatMap_cons, List.flatMap_cons, a]; show c.pairs ++ _ = _; rw [pc], by rw [kids_some, b, List.length_cons]⟩
          · obtain ⟨⟨C, D, a, b⟩, d⟩ := yes ((List.mem_cons.1 e).resolve_left im)
            exact ⟨⟨slotP x ++ C, D, by rw [List.flatMap_cons, a, List.append_assoc], by rw [List.flatMap_cons, b, ← List.append_assoc]; show c.pairs ++ _ ++ _ = _; rw [pc]⟩, by rw [kids_some, d, List.length_cons]⟩
        cases x with
        | inr c =>
          refine tri_bind next fun r e => tri_pure (fin c r ?_ rfl e)
          obtain ⟨h1, a, b, c, d⟩ := w.1; exact ⟨h1, a, b, c, by omega⟩
        | inl p =>
          obtain ⟨k', v'⟩ := p
          refine tri_bind (tri_hash st (hh (k', v') (by simp [slotP]))) fun h' e => ?_
          subst e
          rw [node_empty ls g]
          refine tri_bind (tri_pure (Q := fun r => r = (some (.bitmap (bitpos_ (h k') (s + 5)) [.inl (k', v')]), true)) rfl) fun r e => ?_
          subst e
          have pe : (Node.bitmap (bitpos_ (h k') (s + 5)) [.inl (k', v')]).pairs = [(k', v')] := by rw [pairs_bitmap]; rfl
          exact tri_bind next fun r e => tri_pure (fin (.bitmap (bitpos_ (h k') (s + 5)) [.inl (k', v')]) r ⟨h k', w.1.1, w.1.2, leaf_shape ls g .refl, by rw [pe]; exact Nat.le_refl 1⟩ pe e)
    · rw [ite_eq_right b]; rw [List.filter_cons, ite_eq_right b] at w
      refine tri_bind (grow_tri st ls g hm ag mk nw np is l nd'.2 w hh) fun r ⟨r2, al, no, yes⟩ => tri_pure ?_
      by_cases im : i = m
      · subst im; rw [ite_eq_left rfl]
        obtain ⟨a, b⟩ := no nd'.1
        refine ⟨r2, ⟨⟨h k, ag, mk, nw, by rw [np]; exact Nat.le_refl 1⟩, al⟩, fun e => absurd (.head _) e, fun _ => ⟨⟨[], l.flatMap slotP, rfl, ?_⟩, by rw [kids_some, b]⟩⟩
        rw [List.flatMap_cons, a]; show new.pairs ++ _ = _; rw [np]; rfl
      · rw [ite_eq_right im]
        refine ⟨r2, ⟨trivial, al⟩, fun e => ?_, fun e => ?_⟩
        · rw [kids_none, List.flatMap_cons]; exact no fun z => e (.tail _ z)
        · rw [kids_none, List.flatMap_cons]; exact yes ((List.mem_cons.1 e).resolve_left fun z => im z.symm)

/-- The law of hamt_node_bitmap_assoc() from the one of the next level -/
theorem bitmap_tri (st : Steady N h q H A) {n s h0} {bm : H32} {l : List (Slot O)} {k v : O} {a : Bool} (m5 : s % 5 = 0) (g : 40 ≤ s + 5 * (n + 1)) (ih : AsLaw h q N H A n (s + 5))
    (w : Shape h (n + 1) s h0 (.bitmap bm l)) (ag : Agree s (h k) h0) (hk : H k) (hh : ∀ p ∈ l.flatMap slotP, H p.1) (ha : ∀ p ∈ l.flatMap slotP, A k p.1) :
    Tri N H A (bitmapAssoc_ N (nodeAssoc N n) bm l s (h k) k v a) (AsPost h q (n + 1) s h0 (.bitmap bm l) k v a) := by
  obtain ⟨ls, lc, w⟩ := w
  have ml : mask_ (h k) s < 32 := mask_lt
  have ix : bitindex_ bm (bitpos_ (h k) s) = (low bm (mask_ (h k) s)).length := index_pos
  unfold bitmapAssoc_ AsPost onPath; rw [ix]
  by_cases b : bm.getLsbD (mask_ (h k) s) = true
  · rw [ite_eq_left (show bm &&& bitpos_ (h k) s ≠ 0#32 from fun e => by rw [has_pos.1 e] at b; cases b), ite_eq_left b]
    have be := bits_at (bm := bm) ml; rw [ite_eq_left b] at be; rw [be] at w
    obtain ⟨C, x, D, rfl, len, wc, wx, wd⟩ := all2_cut w
    rw [cut_get len]
    have pt : (C ++ x :: D).flatMap slotP = C.flatMap slotP ++ (slotP x ++ D.flatMap slotP) := by rw [List.flatMap_append, List.flatMap_cons]
    have oc := others wc (m := mask_ (h k) s) fun i z => Nat.ne_of_lt (low_lt z)
    have od := others wd (m := mask_ (h k) s) fun i z => Nat.ne_of_gt (high_gt z)
    have mem : ∀ p ∈ slotP x, p ∈ (C ++ x :: D).flatMap slotP := fun p z => by rw [pt]; exact List.mem_append_right _ (List.mem_append_left _ z)
    have rest : (∀ p ∈ slotP x, h p.1 = h k → ¬Like q k p.1) → ∀ p ∈ (C ++ x :: D).flatMap slotP, h p.1 = h k → ¬Like q k p.1 := by
      intro f p z e; rw [pt] at z
      rcases List.mem_append.1 z with z | z
      · exact absurd (by rw [e]) (oc p z)
      · rcases List.mem_append.1 z with z | z
        · exact f p z e
        · exact absurd (by rw [e]) (od p z)
    have ok : ∀ y : Slot O, SlotOk h (Shape h n (s + 5)) s h0 (mask_ (h k) s) y → Shape h (n + 1) s h0 (.bitmap bm (C ++ y :: D)) := fun y z => by
      refine ⟨ls, by simpa using lc, ?_⟩
      rw [be]; exact (all2_app len).2 ⟨wc, z, wd⟩
    have pn : ∀ y : Slot O, (Node.bitmap bm (C ++ y :: D)).pairs = C.flatMap slotP ++ (slotP y ++ D.flatMap slotP) := fun y => by rw [pairs_bitmap, List.flatMap_append, List.flatMap_cons]
    cases x with
    | inr c =>
      obtain ⟨h1, a1, m1, wc', two⟩ := wx
      have ak : Agree (s + 5) (h k) h1 := agree_more (ag.trans a1.symm) m1.symm
      dsimp only
      refine tri_bind (ih c h1 k v a wc' ak hk (fun p z => hh p (mem p z)) fun p z => ha p (mem p z)) fun r e => ?_
      unfold AsPost at e
      rcases e with ⟨e, pa, X, k0, Y, e1, lk⟩ | ⟨t', e, w', c'⟩
      · subst e; refine tri_pure (.inl ⟨rfl, pa, C.flatMap slotP ++ X, k0, Y ++ D.flatMap slotP, ?_, lk⟩)
        rw [pn]; show _ ++ (c.pairs ++ _) = _; rw [e1]; simp
      · obtain ⟨r1, r2⟩ := r; dsimp only at e c'; subst e
        dsimp only; rw [cut_set len]
        refine tri_pure (.inr ⟨_, rfl, ok _ ⟨h1, a1, m1, w', ?_⟩, ?_⟩)
        · rcases c' with ⟨_, X, k0, v0, Y, e1, e2, _⟩ | ⟨_, ⟨X, Y, e1, e2⟩, _⟩ <;> rw [e1] at two <;> rw [e2] <;> simp at two ⊢ <;> omega
        · rcases c' with ⟨e, X, k0, v0, Y, e1, e2, lk, pa⟩ | ⟨e, ⟨X, Y, e1, e2⟩, no⟩
          · refine .inl ⟨e, C.flatMap slotP ++ X, k0, v0, Y ++ D.flatMap slotP, ?_, ?_, lk, pa⟩
            · rw [pn]; show _ ++ (c.pairs ++ _) = _; rw [e1]; simp
            · rw [pn]; show _ ++ (t'.pairs ++ _) = _; rw [e2]; simp
          · refine .inr ⟨e, ⟨C.flatMap slotP ++ X, Y ++ D.flatMap slotP, ?_, ?_⟩, by rw [pairs_bitmap]; exact rest no⟩
            · rw [pn]; show _ ++ (c.pairs ++ _) = _; rw [e1]; simp
            · rw [pn]; show _ ++ (t'.pairs ++ _) = _; rw [e2]; simp
    | inl p =>
      obtain ⟨k0, v0⟩ := p
      dsimp only
      have mp : (k0, v0) ∈ slotP (.inl (k0, v0) : Slot O) := List.mem_singleton.2 rfl
      refine tri_bind (tri_same st (ha _ (mem _ mp))) fun r e => ?_
      by_cases lk : Like q k k0
      · rw [ite_eq_left (e.2 lk)]
        by_cases ev : v = v0
        · subst ev; rw [ite_eq_left rfl]
          exact tri_pure (.inl ⟨rfl, rfl, C.flatMap slotP, k0, D.flatMap slotP, by rw [pn]; rfl, lk⟩)
        · rw [ite_eq_right ev, cut_set len]
          exact tri_pure (.inr ⟨_, rfl, ok _ wx, .inl ⟨rfl, C.flatMap slotP, k0, v0, D.flatMap slotP, by rw [pn]; rfl, by rw [pn]; rfl, lk, fun z => absurd z.symm ev⟩⟩)
      · rw [ite_eq_right fun z => lk (e.1 z)]
        have ak : Agree (s + 5) (h k0) (h k) := agree_more (wx.1.trans ag.symm) wx.2
        refine tri_bind (newBoc_tri st (by omega) (by omega) (by omega) ih ak .refl lk (hh _ (mem _ mp)) hk (ha _ (mem _ mp))) fun c ⟨w', pc⟩ => ?_
        rw [cut_set len]
        refine tri_pure (.inr ⟨_, rfl, ok _ ⟨h k, ag, rfl, w', by rcases pc with pc | pc <;> rw [pc] <;> exact Nat.le_refl 2⟩, .inr ⟨rfl, ?_, by rw [pairs_bitmap]; exact rest fun p z _ => by rw [List.mem_singleton.1 z]; exact lk⟩⟩)
        rcases pc with pc | pc
        · exact ⟨C.flatMap slotP ++ [(k0, v0)], D.flatMap slotP, by rw [pn]; simp [slotP], by rw [pn]; show _ ++ (c.pairs ++ _) = _; rw [pc]; simp⟩
        · exact ⟨C.flatMap slotP, (k0, v0) :: D.flatMap slotP, by rw [pn]; simp [slotP], by rw [pn]; show _ ++ (c.pairs ++ _) = _; rw [pc]; simp⟩
  · rw [ite_eq_right (show ¬(bm &&& bitpos_ (h k) s ≠ 0#32) from fun e => e (has_pos.2 (by simpa using b)))]
    have be := bits_at (bm := bm) ml; rw [ite_eq_right b] at be
    have wl := all2_length w
    have w0 := w
    rw [be] at w
    obtain ⟨C, D, rfl, len, wc, wd⟩ := all2_split w
    have none_like : ∀ p ∈ (Node.bitmap bm (C ++ D)).pairs, h p.1 = h k → ¬Like q k p.1 := by
      intro p z e; rw [pairs_bitmap, List.flatMap_append] at z
      rcases List.mem_append.1 z with z | z
      · exact absurd (by rw [e]) (others wc (m := mask_ (h k) s) (fun i z => Nat.ne_of_lt (low_lt z)) p z)
      · exact absurd (by rw [e]) (others wd (m := mask_ (h k) s) (fun i z => Nat.ne_of_gt (high_gt z)) p z)
    by_cases big : popcount bm ≥ 16
    · rw [ite_eq_left big]
      have l25 : s ≤ 25 := by
        by_cases z : s = 30
        · subst z
          have : (bits bm).length ≤ 4 := few_bits fun i hi => by
            obtain ⟨x, _, gx⟩ := all2_left w0 hi
            cases x with
            | inl p => rw [← gx.2]; exact mask_top
            | inr c => obtain ⟨h1, _, e, _⟩ := gx; rw [← e]; exact mask_top
          rw [popcount_bits] at big; omega
        · omega
      rw [node_empty (by omega) (by omega), show arraySize = 32 from rfl]
      refine tri_bind (tri_pure (Q := fun r => r = (some (.bitmap (bitpos_ (h k) (s + 5)) [.inl (k, v)]), true)) rfl) fun r e => ?_
      subst e
      refine tri_bind (grow_tri st (new := .bitmap (bitpos_ (h k) (s + 5)) [.inl (k, v)]) (m := mask_ (h k) s) (by omega) (by omega) (by simpa using b) ag rfl (leaf_shape (n := n) (by omega) (by omega) .refl) (by rw [pairs_bitmap]; rfl) (List.range 32) (C ++ D) List.nodup_range w0 hh) fun r e => ?_
      obtain ⟨r2, al, _, yes⟩ := e
      obtain ⟨⟨X, Y, e1, e2⟩, ek⟩ := yes (List.mem_range.2 ml)
      refine tri_pure (.inr ⟨_, rfl, ⟨l25, ?_, ?_, al⟩, .inr ⟨r2, ⟨X, Y, by rw [pairs_bitmap, e1], by rw [pairs_array, e2]⟩, none_like⟩⟩)
      · rw [ek, ← wl, popcount_bits]; simp
      · rw [ek, ← wl, ← popcount_bits]; omega
    · rw [ite_eq_right big, cut_take len, cut_drop len]
      refine tri_pure (.inr ⟨_, rfl, ⟨ls, ?_, ?_⟩, .inr ⟨rfl, ⟨C.flatMap slotP, D.flatMap slotP, by rw [pairs_bitmap, List.flatMap_append], by rw [pairs_bitmap, List.flatMap_append, List.flatMap_cons]; rfl⟩, none_like⟩⟩)
      · rw [popcount_bits, wl] at big; simp at big ⊢; omega
      · rw [or_pos]; exact (all2_app len).2 ⟨wc, ⟨ag, rfl⟩, wd⟩

theorem index_tri (st : Steady N h q H A) {k : O} : ∀ (l : List (O × O)) (i : Nat), (∀ p ∈ l, A k p.1) → Tri N H A (findIndex_ N k l i) fun r => match r with
    | none => ∀ p ∈ l, ¬Like q k p.1
    | some j => ∃ X p Y, l = X ++ p :: Y ∧ j = i + X.length ∧ Like q k p.1 ∧ ∀ p ∈ X, ¬Like q k p.1
  | [], i, _ => tri_pure (by intro p z; cases z)
  | (el, v) :: l, i, ha => by
    unfold findIndex_
    refine tri_bind (tri_same st (ha _ (.head _))) fun r e => ?_
    by_cases lk : Like q k el
    · rw [ite_eq_left (e.2 lk)]; exact tri_pure ⟨[], (el, v), l, rfl, rfl, lk, nofun⟩
    · rw [ite_eq_right fun z => lk (e.1 z)]
      refine tri_imp (index_tri st l (i + 1) fun p z => ha p (.tail _ z)) fun r e => ?_
      cases r with
      | none => intro p z; rcases List.mem_cons.1 z with z | z
                · rw [z]; exact lk
                · exact e p z
      | some j => obtain ⟨X, p, Y, e1, e2, e3, e4⟩ := e; exact ⟨(el, v) :: X, p, Y, by rw [e1]; rfl, by rw [e2, List.length_cons]; omega, e3, fun p z => by
          rcases List.mem_cons.1 z with z | z
          · rw [z]; exact lk
          · exact e4 p z⟩

theorem assoc_tri (st : Steady N h q H A) : ∀ {n s}, s % 5 = 0 → 40 ≤ s + 5 * n → AsLaw h q N H A n s := by
  intro n; induction n with
  | zero => intro s _ _ t h0 k v a w; exact w.elim
  | succ n ih =>
    intro s m5 g t h0 k v a w ag hk hh ha
    have ih' : AsLaw h q N H A n (s + 5) := ih (by omega) (by omega)
    cases t with
    | bitmap bm l =>
      unfold nodeAssoc; rw [ite_eq_right (by have := w.1; omega)]
      rw [pairs_bitmap] at hh ha
      exact bitmap_tri st m5 g ih' w ag hk hh ha
    | collision c l =>
      rw [pairs_collision] at hh ha
      unfold nodeAssoc collisionAssoc_
      by_cases e : h k = c
      · rw [ite_eq_left e]
        refine tri_bind (index_tri st l 0 ha) fun r e' => ?_
        cases r with
        | none =>
          refine tri_pure (.inr ⟨_, rfl, ⟨w.1, by have := w.2.1; simp; omega, fun p z => ?_⟩, .inr ⟨rfl, ⟨l, [], by rw [pairs_collision]; simp, by rw [pairs_collision]⟩, fun p z _ => ?_⟩⟩)
          · rcases List.mem_append.1 z with z | z
            · exact w.2.2 p z
            · rw [List.mem_singleton.1 z]; exact e
          · rw [pairs_collision] at z; exact e' p z
        | some i =>
          obtain ⟨X, ⟨k0, v0⟩, Y, rfl, ei, lk, _⟩ := e'
          have ei : i = X.length := by omega
          dsimp only; rw [cut_get ei]; dsimp only
          by_cases ev : v0 = v
          · subst ev; rw [ite_eq_left rfl]; exact tri_pure (.inl ⟨rfl, rfl, X, k0, Y, pairs_collision, lk⟩)
          · rw [ite_eq_right ev, cut_set ei]
            refine tri_pure (.inr ⟨_, rfl, ⟨w.1, by simpa using w.2.1, fun p z => ?_⟩, .inl ⟨rfl, X, k0, v0, Y, pairs_collision, pairs_collision, lk, fun z => absurd z ev⟩⟩)
            rcases List.mem_append.1 z with z | z
            · exact w.2.2 p (List.mem_append_left _ z)
            · rcases List.mem_cons.1 z with z | z
              · rw [z]; exact w.2.2 (k0, v0) (by simp)
              · exact w.2.2 p (List.mem_append_right _ (.tail _ z))
      · rw [ite_eq_right e]
        have ls : s ≤ 30 := by
          by_cases z : 32 ≤ s
          · exact absurd ((ag.trans w.1.symm).eq z) e
          · omega
        have wn : Shape h (n + 1) s h0 (.bitmap (bitpos_ c s) [.inr (.collision c l)]) := by
          refine ⟨ls, by simp, ?_⟩
          unfold bitpos_; rw [bits_one mask_lt]
          refine ⟨⟨c, w.1, rfl, ?_, by rw [pairs_collision]; exact w.2.1⟩, trivial⟩
          cases n with
          | zero => omega
          | succ n => exact ⟨.refl, w.2⟩
        have pn : (Node.bitmap (bitpos_ c s) [.inr (.collision c l)]).pairs = l := by rw [pairs_bitmap]; simp [slotP, pairs_collision]
        have fl : ([.inr (.collision c l)] : List (Slot O)).flatMap slotP = l := by simp [slotP, pairs_collision]
        refine tri_bind (bitmap_tri st m5 g ih' wn ag hk (by rw [fl]; exact hh) (by rw [fl]; exact ha)) fun r e' => tri_pure ?_
        have ne : ∀ X k0 v0 Y, l = X ++ (k0, v0) :: Y → ¬Like q k k0 := fun X k0 v0 Y z y => e (by rw [like_hash st (ha (k0, v0) (by rw [z]; simp)) y]; exact w.2.2 (k0, v0) (by rw [z]; simp))
        unfold AsPost at e' ⊢; rw [pn] at e'
        rw [pairs_collision]
        obtain ⟨r1, r2⟩ := r
        rcases e' with ⟨z, pa, X, k0, Y, e1, lk⟩ | ⟨t', z, w', c'⟩
        · exact absurd lk (ne _ _ _ _ e1)
        · dsimp only at z; subst z
          refine .inr ⟨t', rfl, w', ?_⟩
          rcases c' with ⟨z, X, k0, v0, Y, e1, e2, lk, pa⟩ | ⟨z, c'⟩
          · exact absurd lk (ne _ _ _ _ e1)
          · exact .inr ⟨z, c'⟩
    | array c l =>
      obtain ⟨ls, lc, lk16, w⟩ := w
      rw [pairs_array] at hh ha
      unfold nodeAssoc arrayAssoc_; rw [ite_eq_right (by omega)]; dsimp only
      have ml : mask_ (h k) s < 32 := mask_lt
      rw [range_at ml] at w
      obtain ⟨C, x, D, rfl, len, wc, wx, wd⟩ := all2_cut w
      rw [List.length_range] at len
      rw [cut_get len]
      have pt : ∀ y : Option (Node O), (C ++ y :: D).flatMap kidP = C.flatMap kidP ++ (kidP y ++ D.flatMap kidP) := fun y => by rw [List.flatMap_append, List.flatMap_cons]
      have oc := otherKids wc (m := mask_ (h k) s) fun i z => Nat.ne_of_lt (List.mem_range.1 z)
      have od := otherKids wd (m := mask_ (h k) s) fun i z => by have := (List.mem_range'_1.1 z).1; omega
      have rest : (∀ p ∈ kidP x, h p.1 = h k → ¬Like q k p.1) → ∀ p ∈ (C ++ x :: D).flatMap kidP, h p.1 = h k → ¬Like q k p.1 := by
        intro f p z e; rw [pt] at z
        rcases List.mem_append.1 z with z | z
        · exact absurd (by rw [e]) (oc p z)
        · rcases List.mem_append.1 z with z | z
          · exact f p z e
          · exact absurd (by rw [e]) (od p z)
      have ok : ∀ (y : Node O), KidOk (Shape h n (s + 5)) s h0 (mask_ (h k) s) (some y) → All2 (KidOk (Shape h n (s + 5)) s h0) (List.range 32) (C ++ some y :: D) := fun y z => by
        rw [range_at ml]; exact (all2_app (by rw [List.length_range]; exact len)).2 ⟨wc, z, wd⟩
      cases x with
      | none =>
        dsimp only; rw [into_empty]
        refine tri_bind (tri_pure (Q := fun r => r = (some (.bitmap (bitpos_ (h k) (s + 5)) [.inl (k, v)]), true)) rfl) fun r e => ?_
        subst e; rw [cut_set len]
        have pe : (Node.bitmap (bitpos_ (h k) (s + 5)) [.inl (k, v)]).pairs = [(k, v)] := by rw [pairs_bitmap]; rfl
        have kc : kids (C ++ some (Node.bitmap (bitpos_ (h k) (s + 5)) [.inl (k, v)]) :: D) = kids (C ++ none :: D) + 1 := by rw [kids_app, kids_app, kids_some, kids_none]; omega
        refine tri_pure (.inr ⟨_, rfl, ⟨ls, by dsimp only [got, Option.getD]; rw [kc, lc]; simp, by dsimp only [got, Option.getD]; rw [kc]; omega, ok _ ⟨h k, ag, rfl, leaf_shape (by omega) (by omega) .refl, by dsimp only [got, Option.getD]; rw [pe]; exact Nat.le_refl 1⟩⟩, .inr ⟨rfl, ⟨C.flatMap kidP, D.flatMap kidP, ?_, ?_⟩, by rw [pairs_array]; exact rest nofun⟩⟩)
        · rw [pairs_array, pt]; rfl
        · rw [pairs_array, pt]; show _ ++ (Node.pairs _ ++ _) = _; dsimp only [got, Option.getD]; rw [pe]; rfl
      | some c' =>
        obtain ⟨h1, a1, m1, wc', one⟩ := wx
        have ak : Agree (s + 5) (h k) h1 := agree_more (ag.trans a1.symm) m1.symm
        dsimp only
        have mem : ∀ p ∈ c'.pairs, p ∈ (C ++ some c' :: D).flatMap kidP := fun p z => by rw [pt]; exact List.mem_append_right _ (List.mem_append_left _ z)
        refine tri_bind (ih' c' h1 k v a wc' ak hk (fun p z => hh p (mem p z)) fun p z => ha p (mem p z)) fun r e => ?_
        rw [cut_set len]
        have kc : ∀ y, kids (C ++ some y :: D) = kids (C ++ some c' :: D) := fun y => by rw [kids_app, kids_app, kids_some, kids_some]
        unfold AsPost at e
        obtain ⟨r1, r2⟩ := r
        rcases e with ⟨e, pa, X, k0, Y, e1, lk⟩ | ⟨t', e, w', c2⟩
        · cases e; dsimp only [got, Option.getD]
          refine tri_pure (.inr ⟨_, rfl, ⟨ls, lc, lk16, ok _ ⟨h1, a1, m1, wc', one⟩⟩, .inl ⟨rfl, C.flatMap kidP ++ X, k0, v, Y ++ D.flatMap kidP, ?_, ?_, lk, fun _ => rfl⟩⟩) <;>
            (rw [pairs_array, pt]; show _ ++ (c'.pairs ++ _) = _; rw [e1]; simp)
        · dsimp only at e; subst e; dsimp only [got, Option.getD]
          have l1 : 1 ≤ t'.pairs.length := by rcases c2 with ⟨_, X, k0, v0, Y, e1, e2, _⟩ | ⟨_, ⟨X, Y, e1, e2⟩, _⟩ <;> rw [e2] <;> simp <;> omega
          refine tri_pure (.inr ⟨_, rfl, ⟨ls, by rw [kc]; exact lc, by rw [kc]; exact lk16, ok _ ⟨h1, a1, m1, w', l1⟩⟩, ?_⟩)
          rcases c2 with ⟨e, X, k0, v0, Y, e1, e2, lk, pa⟩ | ⟨e, ⟨X, Y, e1, e2⟩, no⟩
          · refine .inl ⟨e, C.flatMap kidP ++ X, k0, v0, Y ++ D.flatMap kidP, ?_, ?_, lk, fun _ => rfl⟩
            · rw [pairs_array, pt]; show _ ++ (c'.pairs ++ _) = _; rw [e1]; simp
            · rw [pairs_array, pt]; show _ ++ (t'.pairs ++ _) = _; rw [e2]; simp
          · refine .inr ⟨e, ⟨C.flatMap kidP ++ X, Y ++ D.flatMap kidP, ?_, ?_⟩, by rw [pairs_array]; exact rest no⟩
            · rw [pairs_array, pt]; show _ ++ (c'.pairs ++ _) = _; rw [e1]; simp
            · rw [pairs_array, pt]; show _ ++ (t'.pairs ++ _) = _; rw [e2]; simp
end PyLean.CoreLibs.Hamt
