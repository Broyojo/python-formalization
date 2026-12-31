import PyLean.CoreLibs.Hamt.Assoc

/-! hamt_node_without() and hamt_node_find(): what they give, for each well-formed tree -/

namespace PyLean.CoreLibs.Hamt

open PyLean.CoreLibs.Blt (Op Exc Res up)

set_option linter.unusedSectionVars false
variable {O E S α β : Type} [DecidableEq O]

/-- What comes of taking k out of the tree t: nothing is found when no key is like k; a tree of one pair is empty then; else a new node
without the pair whose key is like k, and all others in the same order. The new node is well-formed; only one of the last level, which begins behind the
hash, may be a bitmap node with one pair, which the level above takes in. -/
def WoPost (h : O → H32) (q : O → O → Bool) (n s : Nat) (h0 : H32) (t : Node O) (k : O) : Wo O → Prop
  | .notFound => ∀ p ∈ t.pairs, ¬Like q k p.1
  | .empty => ∃ p, t.pairs = [p] ∧ Like q k p.1
  | .new t' => (∃ X p Y, t.pairs = X ++ p :: Y ∧ t'.pairs = X ++ Y ∧ Like q k p.1) ∧ t'.pairs ≠ [] ∧ (Shape h n s h0 t' ∨ s = 35 ∧ ∃ p, single t' = some p)
def FiPost (q : O → O → Bool) (t : Node O) (k : O) : Option O → Prop
  | none => ∀ p ∈ t.pairs, ¬Like q k p.1
  | some v => ∃ k0, (k0, v) ∈ t.pairs ∧ Like q k k0

variable {h : O → H32} {q : O → O → Bool} {N : Keys O E S} {H : O → Prop} {A : O → O → Prop}
theorem like_sym {a b} (sy : q a b = q b a) : Like q a b ↔ Like q b a := by unfold Like; rw [sy]; exact or_congr eq_comm Iff.rfl

theorem tri_false {p : M E S α} {Q : α → Prop} (h : False) : Tri N H A p Q := h.elim
/-- A child goes into a bitmap node. -/
theorem inlined_ok {n s h0 h1 i} {c : Node O} (a1 : Agree s h1 h0) (m1 : mask_ h1 s = i) (ks : ∀ p ∈ c.pairs, Agree s (h p.1) h0 ∧ mask_ (h p.1) s = i)
    (ne : c.pairs ≠ []) (w : Shape h n (s + 5) h1 c ∨ s + 5 = 35 ∧ ∃ p, single c = some p) : SlotOk h (Shape h n (s + 5)) s h0 i (inlined c) ∧ slotP (inlined c) = c.pairs := by
  unfold inlined
  cases e : single c with
  | some p =>
    have := single_pairs e
    exact ⟨ks p (by rw [this]; exact .head _), this.symm⟩
  | none =>
    rcases w with w | ⟨_, p, z⟩
    · refine ⟨⟨h1, a1, m1, w, ?_⟩, rfl⟩
      have l0 : c.pairs.length ≠ 0 := fun z => ne (List.length_eq_zero_iff.1 z)
      have l1 : c.pairs.length ≠ 1 := fun z => by obtain ⟨p, z, _⟩ := one_pair w z; rw [e] at z; cases z
      omega
    · rw [e] at z; cases z

/-- The law of hamt_node_without() at one depth -/
def WoLaw (h : O → H32) (q : O → O → Bool) (N : Keys O E S) (H : O → Prop) (A : O → O → Prop) (n s : Nat) : Prop :=
  ∀ t h0 k, Shape h n s h0 t → Agree s (h k) h0 → (∀ p ∈ t.pairs, A k p.1 ∧ A p.1 k) → Tri N H A (nodeWithout N n t s (h k) k) (WoPost h q n s h0 t k)

/-- The loop that makes a bitmap node of an array node, for the children from i on -/
theorem shrink_ok {n s h0 idx} (ls : s ≤ 25) : ∀ (l : List (Option (Node O))) (i : Nat), i + l.length ≤ 32 → All2 (KidOk (Shape h n (s + 5)) s h0) (List.range' i l.length) l →
    (∀ j ∈ bits (shrink idx i l).1, i ≤ j) ∧ All2 (SlotOk h (Shape h n (s + 5)) s h0) (bits (shrink idx i l).1) (shrink idx i l).2 ∧
    (idx < i → (shrink idx i l).2.flatMap slotP = l.flatMap kidP ∧ (shrink idx i l).2.length = kids l) ∧
    (∀ C x D, l = C ++ x :: D → idx = i + C.length → (shrink idx i l).2.flatMap slotP = C.flatMap kidP ++ D.flatMap kidP ∧ (shrink idx i l).2.length = kids C + kids D)
  | [], i, _, _ => by
    unfold shrink; rw [bits_zero]
    exact ⟨nofun, trivial, fun _ => ⟨rfl, rfl⟩, fun C x D e => by cases C <;> cases e⟩
  | x :: l, i, le, w => by
    rw [List.length_cons] at le
    rw [List.length_cons, List.range'_succ] at w
    obtain ⟨p1, p2, p3, p4⟩ := shrink_ok (idx := idx) ls l (i + 1) (by omega) w.2
    by_cases e : i = idx
    · have sh : shrink idx i (x :: l) = shrink idx (i + 1) l := by
        cases x with
        | none => rw [shrink]
        | some c => rw [shrink, ite_eq_left e]
      rw [sh]
      obtain ⟨a, b⟩ := p3 (by omega)
      refine ⟨fun j z => Nat.le_of_succ_le (p1 j z), p2, fun z => by omega, fun C y D e1 e2 => ?_⟩
      cases C with
      | nil => cases e1; exact ⟨by rw [a]; rfl, by rw [b]; simp [kids]⟩
      | cons c C => rw [List.length_cons] at e2; omega
    · have shift : ∀ C y D, x :: l = C ++ y :: D → idx = i + C.length → ∃ C', C = x :: C' ∧ l = C' ++ y :: D ∧ idx = i + 1 + C'.length := fun C y D e1 e2 => by
        cases C with
        | nil => simp at e2; omega
        | cons c C => cases e1; exact ⟨C, rfl, rfl, by rw [List.length_cons] at e2; omega⟩
      cases x with
      | none =>
        rw [shrink]
        refine ⟨fun j z => Nat.le_of_succ_le (p1 j z), p2, fun z => ?_, fun C y D e1 e2 => ?_⟩
        · rw [kids_none, List.flatMap_cons]; exact p3 (by omega)
        · obtain ⟨C', rfl, e3, e4⟩ := shift C y D e1 e2
          rw [kids_none, List.flatMap_cons]; exact p4 C' y D e3 e4
      | some c =>
        rw [shrink, ite_eq_right e]
        have li : i < 32 := by omega
        have gb : (shrink idx (i + 1) l).1.getLsbD i = false := by
          cases z : (shrink idx (i + 1) l).1.getLsbD i with
          | false => rfl
          | true => have := p1 i (List.mem_filter.2 ⟨List.mem_range.2 li, z⟩); omega
        have lo : low (shrink idx (i + 1) l).1 i = [] := by
          refine List.eq_nil_iff_forall_not_mem.2 fun j z => ?_
          have a := low_lt z
          have := p1 j (List.mem_filter.2 ⟨List.mem_range.2 (by omega), (List.mem_filter.1 z).2⟩); omega
        have be : bits (1#32 <<< i ||| (shrink idx (i + 1) l).1) = i :: bits (shrink idx (i + 1) l).1 := by
          rw [BitVec.or_comm, or_bits li, bits_at (bm := (shrink idx (i + 1) l).1) li, ite_eq_right (by rw [gb]; decide), lo]; rfl
        obtain ⟨h1, a1, m1, wc, one⟩ := w.1
        obtain ⟨so, sp⟩ := inlined_ok (n := n) a1 m1 (fun p z => ⟨((shape_keys wc p z).less (by omega)).trans a1, by rw [agree_mask (shape_keys wc p z)]; exact m1⟩) (fun z => by rw [z] at one; cases one) (.inl wc)
        rw [be]
        refine ⟨fun j z => ?_, ⟨so, p2⟩, fun z => ?_, fun C y D e1 e2 => ?_⟩
        · rcases List.mem_cons.1 z with z | z
          · omega
          · exact Nat.le_of_succ_le (p1 j z)
        · obtain ⟨a, b⟩ := p3 (by omega)
          rw [kids_some, List.flatMap_cons, List.flatMap_cons, a, sp, List.length_cons, b]; exact ⟨rfl, rfl⟩
        · obtain ⟨C', rfl, e3, e4⟩ := shift C y D e1 e2
          obtain ⟨a, b⟩ := p4 C' y D e3 e4
          rw [kids_some, List.flatMap_cons, List.flatMap_cons, a, sp, List.length_cons, b, List.append_assoc]; exact ⟨rfl, by omega⟩

theorem without_tri (st : Steady N h q H A) (sy : ∀ a b, A a b → q a b = q b a) : ∀ {n s}, s % 5 = 0 → 40 ≤ s + 5 * n → s ≤ 35 → WoLaw h q N H A n s := by
  intro n; induction n with
  | zero => intro s _ _ _ t h0 k w; exact w.elim
  | succ n ih =>
    intro s m5 g l35 t h0 k w ag ha
    have ml : mask_ (h k) s < 32 := mask_lt
    cases t with
    | bitmap bm l =>
      obtain ⟨ls, lc, w⟩ := w
      have ih' : WoLaw h q N H A n (s + 5) := ih (by omega) (by omega) (by omega)
      have ix : bitindex_ bm (bitpos_ (h k) s) = (low bm (mask_ (h k) s)).length := index_pos
      unfold nodeWithout bitmapWithout_ WoPost; rw [ite_eq_right (by omega), ix]
      rw [pairs_bitmap] at ha ⊢
      by_cases b : bm.getLsbD (mask_ (h k) s) = true
      · rw [ite_eq_right (show ¬bm &&& bitpos_ (h k) s = 0#32 from fun e => by rw [has_pos.1 e] at b; cases b)]
        have be := bits_at (bm := bm) ml; rw [ite_eq_left b] at be
        have w0 := w; rw [be] at w
        obtain ⟨C, x, D, rfl, len, wc, wx, wd⟩ := all2_cut w
        rw [cut_get len]
        have pt : ∀ y : Slot O, (C ++ y :: D).flatMap slotP = C.flatMap slotP ++ (slotP y ++ D.flatMap slotP) := fun y => by rw [List.flatMap_append, List.flatMap_cons]
        have oc := others wc (m := mask_ (h k) s) fun i z => Nat.ne_of_lt (low_lt z)
        have od := others wd (m := mask_ (h k) s) fun i z => Nat.ne_of_gt (high_gt z)
        have mem : ∀ p ∈ slotP x, p ∈ (C ++ x :: D).flatMap slotP := fun p z => by rw [pt]; exact List.mem_append_right _ (List.mem_append_left _ z)
        have rest : (∀ p ∈ slotP x, ¬Like q k p.1) → ∀ p ∈ (C ++ x :: D).flatMap slotP, ¬Like q k p.1 := by
          intro f p z e; have e' := like_hash st (ha p z).1 e; rw [pt] at z
          rcases List.mem_append.1 z with z | z
          · exact absurd (by rw [e']) (oc p z)
          · rcases List.mem_append.1 z with z | z
            · exact f p z e
            · exact absurd (by rw [e']) (od p z)
        cases x with
        | inr c =>
          obtain ⟨h1, a1, m1, wc', two⟩ := wx
          have ak : Agree (s + 5) (h k) h1 := agree_more (ag.trans a1.symm) m1.symm
          dsimp only
          refine tri_bind (ih' c h1 k wc' ak fun p z => ha p (mem p z)) fun r e => ?_
          cases r with
          | notFound => exact tri_pure (rest e)
          | empty => obtain ⟨p, e, _⟩ := e; rw [e] at two; simp at two
          | new c' =>
            obtain ⟨⟨X, p, Y, e1, e2, lk⟩, ne, w'⟩ := e
            have ks : ∀ p ∈ c'.pairs, Agree s (h p.1) h0 ∧ mask_ (h p.1) s = mask_ (h k) s := fun p z => by
              have z : p ∈ c.pairs := by rw [e2] at z; rw [e1]; rcases List.mem_append.1 z with z | z
                                         · exact List.mem_append_left _ z
                                         · exact List.mem_append_right _ (.tail _ z)
              have := shape_keys wc' p z
              exact ⟨(this.less (by omega)).trans a1, by rw [agree_mask this]; exact m1⟩
            obtain ⟨so, sp⟩ := inlined_ok a1 m1 ks ne w'
            dsimp only; rw [cut_set len]
            refine tri_pure ⟨⟨C.flatMap slotP ++ X, p, Y ++ D.flatMap slotP, ?_, ?_, lk⟩, ?_, .inl ⟨ls, by simpa using lc, by rw [be]; exact (all2_app len).2 ⟨wc, so, wd⟩⟩⟩
            · rw [pt]; show _ ++ (c.pairs ++ _) = _; rw [e1]; simp
            · rw [pairs_bitmap, pt, sp, e2]; simp
            · rw [pairs_bitmap, pt, sp]; intro z; exact ne (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 z).2).1
        | inl p =>
          obtain ⟨k0, v0⟩ := p
          dsimp only
          have mp : (k0, v0) ∈ slotP (.inl (k0, v0) : Slot O) := List.mem_singleton.2 rfl
          refine tri_bind (tri_same st (ha _ (mem _ mp)).2) fun r e => ?_
          by_cases lk : Like q k0 k
          · rw [ite_eq_left (e.2 lk)]
            by_cases one : bitmapCount_ (C ++ .inl (k0, v0) :: D) = 1
            · rw [ite_eq_left one]
              unfold bitmapCount_ at one
              have c0 : C = [] := List.length_eq_zero_iff.1 (by simp at one; omega)
              have d0 : D = [] := List.length_eq_zero_iff.1 (by simp at one; omega)
              subst c0 d0
              exact tri_pure ⟨(k0, v0), rfl, (like_sym (sy _ _ (ha _ (mem _ mp)).2)).1 lk⟩
            · rw [ite_eq_right one]
              have wn : All2 (SlotOk h (Shape h n (s + 5)) s h0) (bits (bm &&& ~~~bitpos_ (h k) s)) (C ++ D) := by rw [not_pos]; exact (all2_app len).2 ⟨wc, wd⟩
              unfold cloneWithout_; rw [ix, cut_take len, cut_drop1 len]
              refine tri_pure ⟨⟨C.flatMap slotP, (k0, v0), D.flatMap slotP, pt _, by rw [pairs_bitmap, List.flatMap_append], (like_sym (sy _ _ (ha _ (mem _ mp)).2)).1 lk⟩, ?_, .inl ⟨ls, by simp at lc ⊢; omega, wn⟩⟩
              rw [pairs_bitmap]; intro z
              have := slots_many wn; rw [z, List.length_nil, List.length_append] at this; unfold bitmapCount_ at one; rw [List.length_append, List.length_cons] at one; omega
          · rw [ite_eq_right fun z => lk (e.1 z)]
            exact tri_pure (rest fun p z => by rw [List.mem_singleton.1 z]; exact fun y => lk ((like_sym (sy _ _ (ha _ (mem _ mp)).1)).1 y))
      · rw [ite_eq_left (show bm &&& bitpos_ (h k) s = 0#32 from has_pos.2 (by simpa using b))]
        have be := bits_at (bm := bm) ml; rw [ite_eq_right b] at be; rw [be] at w
        refine tri_pure fun p z e => ?_
        refine absurd (by rw [like_hash st (ha p z).1 e]) (others w (m := mask_ (h k) s) (fun i z => ?_) p z)
        rcases List.mem_append.1 z with z | z
        · exact Nat.ne_of_lt (low_lt z)
        · exact Nat.ne_of_gt (high_gt z)
    | collision c l =>
      unfold nodeWithout collisionWithout_ WoPost
      rw [pairs_collision] at ha ⊢
      by_cases e : h k = c
      · rw [ite_eq_right (fun z => z e)]
        refine tri_bind (index_tri st l 0 fun p z => (ha p z).1) fun r e' => ?_
        cases r with
        | none => exact tri_pure e'
        | some i =>
          obtain ⟨X, p, Y, rfl, ei, lk, _⟩ := e'
          have ei : i = X.length := by omega
          have l2 := w.2.1
          have sub : ∀ p' ∈ X ++ Y, h p'.1 = c := fun p' z => w.2.2 p' (by
            rcases List.mem_append.1 z with z | z
            · exact List.mem_append_left _ z
            · exact List.mem_append_right _ (.tail _ z))
          have cc : collisionCount_ (X ++ p :: Y) = X.length + Y.length + 1 := by unfold collisionCount_; simp; omega
          dsimp only; rw [cc]
          rw [ite_eq_right (by simp at l2; omega)]
          by_cases two : X.length + Y.length + 1 - 1 = 1
          · rw [ite_eq_left two]
            have : ∃ p', (X ++ p :: Y)[if i = 0 then 1 else 0]? = some p' ∧ X ++ Y = [p'] := by
              match X, Y with
              | [], [y] => exact ⟨y, by rw [ei]; rfl, rfl⟩
              | [x], [] => exact ⟨x, by rw [ei]; rfl, rfl⟩
              | [], [] => simp at two
              | [], _ :: _ :: _ => simp at two
              | [_], _ :: _ => simp at two
              | _ :: _ :: _, _ => simp at two; omega
            obtain ⟨p', e1, e2⟩ := this
            rw [e1]; dsimp only
            have pp : (Node.bitmap (bitpos_ (h k) s) [.inl p']).pairs = X ++ Y := by rw [pairs_bitmap, e2]; rfl
            refine tri_pure ⟨⟨X, p, Y, rfl, pp, lk⟩, by rw [pp, e2]; nofun, ?_⟩
            by_cases l : s ≤ 30
            · have hp : h k = h p'.1 := by rw [e]; exact (sub p' (by rw [e2]; exact .head _)).symm
              rw [hp]; exact .inl (leaf_shape l (by omega) (by rw [← hp]; exact ag))
            · exact .inr ⟨by omega, p', rfl⟩
          · rw [ite_eq_right two, cut_take ei, cut_drop1 ei]
            refine tri_pure ⟨⟨X, p, Y, rfl, pairs_collision, lk⟩, ?_, .inl ⟨w.1, by simp at l2 ⊢; omega, sub⟩⟩
            rw [pairs_collision]; intro z; have := congrArg List.length z; simp at this l2; simp [this] at two l2
      · rw [ite_eq_left e]
        exact tri_pure fun p z y => e (by rw [like_hash st (ha p z).1 y]; exact w.2.2 p z)
    | array c l =>
      obtain ⟨ls, lc, lk16, w⟩ := w
      have ih' : WoLaw h q N H A n (s + 5) := ih (by omega) (by omega) (by omega)
      have w0 := w
      unfold nodeWithout arrayWithout_ WoPost; rw [ite_eq_right (by omega)]
      rw [pairs_array] at ha ⊢
      rw [range_at ml] at w
      obtain ⟨C, x, D, rfl, len, wc, wx, wd⟩ := all2_cut w
      have len' := len
      rw [List.length_range] at len
      rw [cut_get len]
      have pt : ∀ y : Option (Node O), (C ++ y :: D).flatMap kidP = C.flatMap kidP ++ (kidP y ++ D.flatMap kidP) := fun y => by rw [List.flatMap_append, List.flatMap_cons]
      have oc := otherKids wc (m := mask_ (h k) s) fun i z => Nat.ne_of_lt (List.mem_range.1 z)
      have od := otherKids wd (m := mask_ (h k) s) fun i z => by have := (List.mem_range'_1.1 z).1; omega
      have rest : (∀ p ∈ kidP x, ¬Like q k p.1) → ∀ p ∈ (C ++ x :: D).flatMap kidP, ¬Like q k p.1 := by
        intro f p z e; have e' := like_hash st (ha p z).1 e; rw [pt] at z
        rcases List.mem_append.1 z with z | z
        · exact absurd (by rw [e']) (oc p z)
        · rcases List.mem_append.1 z with z | z
          · exact f p z e
          · exact absurd (by rw [e']) (od p z)
      have ok : ∀ (y : Option (Node O)), KidOk (Shape h n (s + 5)) s h0 (mask_ (h k) s) y → All2 (KidOk (Shape h n (s + 5)) s h0) (List.range 32) (C ++ y :: D) := fun y z => by
        rw [range_at ml]; exact (all2_app len').2 ⟨wc, z, wd⟩
      cases x with
      | none => exact tri_pure (rest nofun)
      | some c' =>
        obtain ⟨h1, a1, m1, wc', one⟩ := wx
        have ak : Agree (s + 5) (h k) h1 := agree_more (ag.trans a1.symm) m1.symm
        have mem : ∀ p ∈ c'.pairs, p ∈ (C ++ some c' :: D).flatMap kidP := fun p z => by rw [pt]; exact List.mem_append_right _ (List.mem_append_left _ z)
        have kc : ∀ y, kids (C ++ some y :: D) = kids C + kids D + 1 := fun y => by rw [kids_app, kids_some]; omega
        dsimp only
        refine tri_bind (ih' c' h1 k wc' ak fun p z => ha p (mem p z)) fun r e => ?_
        cases r with
        | notFound => exact tri_pure (rest e)
        | new d =>
          obtain ⟨⟨X, p, Y, e1, e2, lk⟩, ne, w'⟩ := e
          have w' : Shape h n (s + 5) h1 d := by
            rcases w' with w' | ⟨z, _⟩
            · exact w'
            · omega
          have l1 : 1 ≤ d.pairs.length := by cases z : d.pairs with
            | nil => exact absurd z ne
            | cons _ _ => simp
          dsimp only; rw [cut_set len]
          refine tri_pure ⟨⟨C.flatMap kidP ++ X, p, Y ++ D.flatMap kidP, ?_, ?_, lk⟩, ?_, .inl ⟨ls, by rw [kc]; rw [kc] at lc; exact lc, by rw [kc]; rw [kc] at lk16; exact lk16, ok _ ⟨h1, a1, m1, w', l1⟩⟩⟩
          · rw [pt]; show _ ++ (c'.pairs ++ _) = _; rw [e1]; simp
          · rw [pairs_array, pt]; show _ ++ (d.pairs ++ _) = _; rw [e2]; simp
          · rw [pairs_array, pt]; intro z; exact ne (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 z).2).1
        | empty =>
          obtain ⟨p, e, lk⟩ := e
          rw [kc] at lc lk16
          dsimp only
          rw [ite_eq_right (by omega)]
          have p1 : (C ++ some c' :: D).flatMap kidP = C.flatMap kidP ++ p :: D.flatMap kidP := by rw [pt]; show _ ++ (c'.pairs ++ _) = _; rw [e]; rfl
          have big := kids_many wc; have big' := kids_many wd
          by_cases l16 : c - 1 ≥ 16
          · rw [ite_eq_left l16, cut_set len]
            have k0 : kids (C ++ none :: D) = kids C + kids D := by rw [kids_app, kids_none]
            have pn : (Node.array (c - 1) (C ++ none :: D)).pairs = C.flatMap kidP ++ D.flatMap kidP := by rw [pairs_array, pt]; rfl
            refine tri_pure ⟨⟨C.flatMap kidP, p, D.flatMap kidP, p1, pn, lk⟩, ?_, .inl ⟨ls, by rw [k0]; omega, by rw [k0]; omega, ok _ trivial⟩⟩
            rw [pn]; intro z; have := congrArg List.length z; rw [List.length_append] at this; simp only [List.length_nil] at this; omega
          · rw [ite_eq_right l16]
            have l32 := (all2_length w0).symm; rw [List.length_range] at l32
            obtain ⟨_, s2, _, s4⟩ := shrink_ok (h := h) (n := n) (h0 := h0) (idx := mask_ (h k) s) ls (C ++ some c' :: D) 0 (by omega) (by rw [l32, ← List.range_eq_range']; exact w0)
            obtain ⟨s5, s6⟩ := s4 C _ D rfl (by omega)
            have pn : (Node.bitmap (shrink (mask_ (h k) s) 0 (C ++ some c' :: D)).1 (shrink (mask_ (h k) s) 0 (C ++ some c' :: D)).2).pairs = C.flatMap kidP ++ D.flatMap kidP := by rw [pairs_bitmap, s5]
            refine tri_pure ⟨⟨C.flatMap kidP, p, D.flatMap kidP, p1, pn, lk⟩, ?_, .inl ⟨by omega, by rw [s6]; omega, s2⟩⟩
            rw [pn]; intro z; have := congrArg List.length z; rw [List.length_append] at this; simp only [List.length_nil] at this; omega

/-- The law of hamt_node_find() at one depth -/
theorem find_tri (st : Steady N h q H A) : ∀ {n s}, s % 5 = 0 → 40 ≤ s + 5 * n → ∀ (t : Node O) h0 k, Shape h n s h0 t → Agree s (h k) h0 → (∀ p ∈ t.pairs, A k p.1) →
    Tri N H A (nodeFind N n t s (h k) k) (FiPost q t k) := by
  intro n; induction n with
  | zero => intro s _ _ t h0 k w; exact w.elim
  | succ n ih =>
    intro s m5 g t h0 k w ag ha
    have ml : mask_ (h k) s < 32 := mask_lt
    cases t with
    | bitmap bm l =>
      obtain ⟨ls, lc, w⟩ := w
      have ix : bitindex_ bm (bitpos_ (h k) s) = (low bm (mask_ (h k) s)).length := index_pos
      unfold nodeFind bitmapFind_ FiPost; rw [ite_eq_right (by omega), ix]
      rw [pairs_bitmap] at ha ⊢
      by_cases b : bm.getLsbD (mask_ (h k) s) = true
      · rw [ite_eq_right (show ¬bm &&& bitpos_ (h k) s = 0#32 from fun e => by rw [has_pos.1 e] at b; cases b)]
        have be := bits_at (bm := bm) ml; rw [ite_eq_left b] at be; rw [be] at w
        obtain ⟨C, x, D, rfl, len, wc, wx, wd⟩ := all2_cut w
        rw [cut_get len]
        have pt : (C ++ x :: D).flatMap slotP = C.flatMap slotP ++ (slotP x ++ D.flatMap slotP) := by rw [List.flatMap_append, List.flatMap_cons]
        have oc := others wc (m := mask_ (h k) s) fun i z => Nat.ne_of_lt (low_lt z)
        have od := others wd (m := mask_ (h k) s) fun i z => Nat.ne_of_gt (high_gt z)
        have mem : ∀ p ∈ slotP x, p ∈ (C ++ x :: D).flatMap slotP := fun p z => by rw [pt]; exact List.mem_append_right _ (List.mem_append_left _ z)
        have rest : (∀ p ∈ slotP x, ¬Like q k p.1) → ∀ p ∈ (C ++ x :: D).flatMap slotP, ¬Like q k p.1 := by
          intro f p z e; have e' := like_hash st (ha p z) e; rw [pt] at z
          rcases List.mem_append.1 z with z | z
          · exact absurd (by rw [e']) (oc p z)
          · rcases List.mem_append.1 z with z | z
            · exact f p z e
            · exact absurd (by rw [e']) (od p z)
        cases x with
        | inr c =>
          obtain ⟨h1, a1, m1, wc', two⟩ := wx
          have ak : Agree (s + 5) (h k) h1 := agree_more (ag.trans a1.symm) m1.symm
          refine tri_imp (ih (by omega) (by omega) c h1 k wc' ak fun p z => ha p (mem p z)) fun r e => ?_
          cases r with
          | none => exact rest e
          | some v => obtain ⟨k0, z, lk⟩ := e; exact ⟨k0, mem _ z, lk⟩
        | inl p =>
          obtain ⟨k0, v0⟩ := p
          have mp : (k0, v0) ∈ slotP (.inl (k0, v0) : Slot O) := List.mem_singleton.2 rfl
          refine tri_bind (tri_same st (ha _ (mem _ mp))) fun r e => ?_
          by_cases lk : Like q k k0
          · rw [ite_eq_left (e.2 lk)]; exact tri_pure ⟨k0, mem _ mp, lk⟩
          · rw [ite_eq_right fun z => lk (e.1 z)]; exact tri_pure (rest fun p z => by rw [List.mem_singleton.1 z]; exact lk)
      · rw [ite_eq_left (show bm &&& bitpos_ (h k) s = 0#32 from has_pos.2 (by simpa using b))]
        have be := bits_at (bm := bm) ml; rw [ite_eq_right b] at be; rw [be] at w
        refine tri_pure fun p z e => ?_
        refine absurd (by rw [like_hash st (ha p z) e]) (others w (m := mask_ (h k) s) (fun i z => ?_) p z)
        rcases List.mem_append.1 z with z | z
        · exact Nat.ne_of_lt (low_lt z)
        · exact Nat.ne_of_gt (high_gt z)
    | collision c l =>
      unfold nodeFind collisionFind_ FiPost
      rw [pairs_collision] at ha ⊢
      refine tri_bind (index_tri st l 0 ha) fun r e' => ?_
      cases r with
      | none => exact tri_pure e'
      | some i =>
        obtain ⟨X, ⟨k0, v⟩, Y, rfl, ei, lk, _⟩ := e'
        dsimp only; rw [cut_get (show i = X.length by omega)]
        exact tri_pure ⟨k0, by simp, lk⟩
    | array c l =>
      obtain ⟨ls, _, _, w⟩ := w
      unfold nodeFind arrayFind_ FiPost; rw [ite_eq_right (by omega)]
      rw [pairs_array] at ha ⊢
      rw [range_at ml] at w
      obtain ⟨C, x, D, rfl, len, wc, wx, wd⟩ := all2_cut w
      rw [List.length_range] at len
      rw [cut_get len]
      have pt : (C ++ x :: D).flatMap kidP = C.flatMap kidP ++ (kidP x ++ D.flatMap kidP) := by rw [List.flatMap_append, List.flatMap_cons]
      have oc := otherKids wc (m := mask_ (h k) s) fun i z => Nat.ne_of_lt (List.mem_range.1 z)
      have od := otherKids wd (m := mask_ (h k) s) fun i z => by have := (List.mem_range'_1.1 z).1; omega
      have rest : (∀ p ∈ kidP x, ¬Like q k p.1) → ∀ p ∈ (C ++ x :: D).flatMap kidP, ¬Like q k p.1 := by
        intro f p z e; have e' := like_hash st (ha p z) e; rw [pt] at z
        rcases List.mem_append.1 z with z | z
        · exact absurd (by rw [e']) (oc p z)
        · rcases List.mem_append.1 z with z | z
          · exact f p z e
          · exact absurd (by rw [e']) (od p z)
      cases x with
      | none => exact tri_pure (rest nofun)
      | some c' =>
        obtain ⟨h1, a1, m1, wc', one⟩ := wx
        have ak : Agree (s + 5) (h k) h1 := agree_more (ag.trans a1.symm) m1.symm
        have mem : ∀ p ∈ c'.pairs, p ∈ (C ++ some c' :: D).flatMap kidP := fun p z => by rw [pt]; exact List.mem_append_right _ (List.mem_append_left _ z)
        refine tri_imp (ih (by omega) (by omega) c' h1 k wc' ak fun p z => ha p (mem p z)) fun r e => ?_
        cases r with
        | none => exact rest e
        | some v => obtain ⟨k0, z, lk⟩ := e; exact ⟨k0, mem _ z, lk⟩
end PyLean.CoreLibs.Hamt
