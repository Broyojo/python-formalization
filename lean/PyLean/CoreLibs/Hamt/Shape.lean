import PyLean.CoreLibs.Hamt.Bits

/-! What a well-formed tree is, and how a law about a piece of the program is stated -/

namespace PyLean.CoreLibs.Hamt

open PyLean.CoreLibs.Blt (Op Exc Res up)

variable {O E S α β : Type}

def slotP : Slot O → List (O × O) | .inl p => [p] | .inr n => n.pairs
theorem slotPairs_eq : ∀ l : List (Slot O), slotPairs l = l.flatMap slotP
  | [] => by simp [slotPairs]
  | .inl p :: l => by rw [slotPairs, slotPairs_eq l]; simp [slotP]
  | .inr n :: l => by rw [slotPairs, slotPairs_eq l]; simp [slotP]
def kidP : Option (Node O) → List (O × O) | none => [] | some n => n.pairs
theorem kidPairs_eq : ∀ l : List (Option (Node O)), kidPairs l = l.flatMap kidP
  | [] => by simp [kidPairs]
  | none :: l => by rw [kidPairs, kidPairs_eq l]; simp [kidP]
  | some n :: l => by rw [kidPairs, kidPairs_eq l]; simp [kidP]
theorem pairs_bitmap {bm} {l : List (Slot O)} : (Node.bitmap bm l).pairs = l.flatMap slotP := by rw [Node.pairs, slotPairs_eq]
theorem pairs_array {c} {l : List (Option (Node O))} : (Node.array c l).pairs = l.flatMap kidP := by rw [Node.pairs, kidPairs_eq]
theorem pairs_collision {c} {l : List (O × O)} : (Node.collision c l).pairs = l := by rw [Node.pairs]
theorem pairs_empty : (emptyNode : Node O).pairs = [] := by unfold emptyNode; rw [pairs_bitmap]; rfl

/-- One entry of a bitmap node at the bit i, at the level that begins at bit s of the hash: C holds of the children. -/
def SlotOk (h : O → H32) (C : H32 → Node O → Prop) (s : Nat) (h0 : H32) (i : Nat) : Slot O → Prop
  | .inl p => Agree s (h p.1) h0 ∧ mask_ (h p.1) s = i
  | .inr n => ∃ h1, Agree s h1 h0 ∧ mask_ h1 s = i ∧ C h1 n ∧ 2 ≤ n.pairs.length
def KidOk (C : H32 → Node O → Prop) (s : Nat) (h0 : H32) (i : Nat) : Option (Node O) → Prop
  | none => True
  | some n => ∃ h1, Agree s h1 h0 ∧ mask_ h1 s = i ∧ C h1 n ∧ 1 ≤ n.pairs.length
/-- The number of the children that are there -/
def kids (l : List (Option (Node O))) : Nat := (l.filter Option.isSome).length
/-- A tree is well-formed at the level that begins at bit s, for keys whose hash (of 32 bits) begins as h0 does: a bitmap node has one entry
for each bit that is set, in order, and not more than 16; a key stands at the bit that the five bits of its hash say; a child of a bitmap
node has two pairs at least; an array node has 16 children at least, and a_count is their number; all keys of a collision node have its
hash, and they are two at least. The number bounds the depth. -/
def Shape (h : O → H32) : Nat → Nat → H32 → Node O → Prop
  | 0, _, _, _ => False
  | n + 1, s, h0, .bitmap bm l => s ≤ 30 ∧ l.length ≤ 16 ∧ All2 (SlotOk h (Shape h n (s + 5)) s h0) (bits bm) l
  | n + 1, s, h0, .array c l => s ≤ 25 ∧ c = (kids l : Nat) ∧ 16 ≤ kids l ∧ All2 (KidOk (Shape h n (s + 5)) s h0) (List.range 32) l
  | _ + 1, s, h0, .collision c l => Agree s c h0 ∧ 2 ≤ l.length ∧ ∀ p ∈ l, h p.1 = c

variable {h : O → H32}
theorem shape_move {n s h0 h1} {t : Node O} (a : Agree s h0 h1) (w : Shape h n s h0 t) : Shape h n s h1 t := by
  have sl : ∀ {C : H32 → Node O → Prop} i x, SlotOk h C s h0 i x → SlotOk h C s h1 i x := fun i x q => by
    cases x with
    | inl p => exact ⟨q.1.trans a, q.2⟩
    | inr n => obtain ⟨h2, b, c⟩ := q; exact ⟨h2, b.trans a, c⟩
  cases n with
  | zero => exact w
  | succ n => cases t with
    | bitmap bm l => exact ⟨w.1, w.2.1, all2_imp (fun i x _ => sl i x) w.2.2⟩
    | array c l => exact ⟨w.1, w.2.1, w.2.2.1, all2_imp (fun i x _ q => by
        cases x with
        | none => trivial
        | some n => obtain ⟨h2, b, c⟩ := q; exact ⟨h2, b.trans a, c⟩) w.2.2.2⟩
    | collision c l => exact ⟨w.1.trans a, w.2⟩
/-- All keys of a tree begin as it says. -/
theorem shape_keys {n} : ∀ {s h0} {t : Node O}, Shape h n s h0 t → ∀ p ∈ t.pairs, Agree s (h p.1) h0 := by
  induction n with
  | zero => exact fun w => w.elim
  | succ n ih =>
    intro s h0 t w p q
    cases t with
    | bitmap bm l =>
      rw [pairs_bitmap] at q; obtain ⟨x, hx, q⟩ := List.mem_flatMap.1 q
      obtain ⟨i, _, g⟩ := all2_mem w.2.2 hx
      cases x with
      | inl p' => rw [slotP, List.mem_singleton] at q; subst q; exact g.1
      | inr c => obtain ⟨h1, a, _, c, _⟩ := g; exact ((ih c p q).less (by omega)).trans a
    | array c l =>
      rw [pairs_array] at q; obtain ⟨x, hx, q⟩ := List.mem_flatMap.1 q
      obtain ⟨i, _, g⟩ := all2_mem w.2.2.2 hx
      cases x with
      | none => cases q
      | some c => obtain ⟨h1, a, _, c, _⟩ := g; exact ((ih c p q).less (by omega)).trans a
    | collision c l => rw [pairs_collision] at q; rw [w.2.2 p q]; exact w.1
theorem slot_keys {n s h0 i} {x : Slot O} (g : SlotOk h (Shape h n (s + 5)) s h0 i x) : ∀ p ∈ slotP x, mask_ (h p.1) s = i := by
  intro p q; cases x with
  | inl p' => rw [slotP, List.mem_singleton] at q; subst q; exact g.2
  | inr c => obtain ⟨h1, _, b, c, _⟩ := g; rw [agree_mask (shape_keys c p q)]; exact b
theorem kid_keys {n s h0 i} {x : Option (Node O)} (g : KidOk (Shape h n (s + 5)) s h0 i x) : ∀ p ∈ kidP x, mask_ (h p.1) s = i := by
  intro p q; cases x with
  | none => cases q
  | some c => obtain ⟨h1, _, b, c, _⟩ := g; rw [agree_mask (shape_keys c p q)]; exact b
/-- The keys behind other bits have another hash. -/
theorem others {n s h0} {A : List Nat} {l : List (Slot O)} (g : All2 (SlotOk h (Shape h n (s + 5)) s h0) A l) {m} (d : ∀ i ∈ A, i ≠ m) : ∀ p ∈ l.flatMap slotP, mask_ (h p.1) s ≠ m := by
  intro p q; obtain ⟨x, hx, q⟩ := List.mem_flatMap.1 q
  obtain ⟨i, hi, g⟩ := all2_mem g hx
  rw [slot_keys g p q]; exact d i hi
theorem otherKids {n s h0} {A : List Nat} {l : List (Option (Node O))} (g : All2 (KidOk (Shape h n (s + 5)) s h0) A l) {m} (d : ∀ i ∈ A, i ≠ m) : ∀ p ∈ l.flatMap kidP, mask_ (h p.1) s ≠ m := by
  intro p q; obtain ⟨x, hx, q⟩ := List.mem_flatMap.1 q
  obtain ⟨i, hi, g⟩ := all2_mem g hx
  rw [kid_keys g p q]; exact d i hi
theorem slot_some {C : H32 → Node O → Prop} {s h0 i} {x : Slot O} (g : SlotOk h C s h0 i x) : 1 ≤ (slotP x).length := by
  cases x with
  | inl p => exact Nat.le_refl 1
  | inr c => obtain ⟨_, _, _, _, l⟩ := g; exact Nat.le_of_succ_le l
theorem slots_many {C : H32 → Node O → Prop} {s h0} : ∀ {A : List Nat} {l : List (Slot O)}, All2 (SlotOk h C s h0) A l → l.length ≤ (l.flatMap slotP).length
  | [], [], _ => Nat.le_refl 0
  | _ :: _, _ :: _, g => by
    have := slots_many g.2; have := slot_some g.1
    simp only [List.flatMap_cons, List.length_append, List.length_cons]; omega
theorem kids_many {C : H32 → Node O → Prop} {s h0} : ∀ {A : List Nat} {l : List (Option (Node O))}, All2 (KidOk C s h0) A l → kids l ≤ (l.flatMap kidP).length
  | [], [], _ => Nat.le_refl 0
  | _ :: _, none :: _, g => by have := kids_many g.2; simpa [kids, kidP] using this
  | _ :: _, some n :: _, g => by
    have := kids_many g.2; obtain ⟨_, _, _, _, q⟩ := g.1
    simp only [kids, List.flatMap_cons, List.length_append, kidP, List.filter_cons, Option.isSome_some, ite_true, List.length_cons] at this ⊢; omega
/-- A well-formed tree with one pair is a bitmap node with this pair. -/
theorem one_pair {n s h0} {t : Node O} (w : Shape h n s h0 t) (l : t.pairs.length = 1) : ∃ p, single t = some p ∧ t.pairs = [p] := by
  cases n with
  | zero => exact w.elim
  | succ n => cases t with
    | bitmap bm sl =>
      rw [pairs_bitmap] at l ⊢
      have := slots_many w.2.2
      match sl, hb : bits bm, w.2.2 with
      | [], _, _ => cases l
      | _ :: _ :: _, _, _ => rw [l] at this; simp at this
      | [.inl p], _, _ => exact ⟨p, rfl, rfl⟩
      | [.inr c], [], g => exact g.elim
      | [.inr c], _ :: _, g => obtain ⟨_, _, _, _, q⟩ := g.1; simp [slotP] at l; omega
    | array c l' => rw [pairs_array] at l; have := kids_many w.2.2.2; have := w.2.2.1; omega
    | collision c l' => rw [pairs_collision] at l; have := w.2.1; omega
theorem single_pairs {t : Node O} {p} (e : single t = some p) : t.pairs = [p] := by
  unfold single at e; split at e
  · cases e; rw [pairs_bitmap]; rfl
  · cases e

/-! ### Laws of a piece of the program -/
/-- An answer of the outside is the one that h and q say, for the keys that are asked: the hash of a key (H) and `==` of two keys (A) do not
change, and equal keys have the same hash. They can raise at any time. -/
structure Steady (N : Keys O E S) (h : O → H32) (q : O → O → Bool) (H : O → Prop) (A : O → O → Prop) : Prop where
  hash : ∀ k s i s', H k → N.hash k s = (.ok i, s') → fold32 i = h k
  eq : ∀ a b s r s', A a b → N.eq a b s = (.ok r, s') → r = q a b
  respects : ∀ a b, A a b → q a b = true → h a = h b
/-- What is asked: the hash of a key for which H holds, and `==` of two keys for which A holds -/
inductive Asks (N : Keys O E S) (H : O → Prop) (A : O → O → Prop) : S → S → Prop
  | refl {s} : Asks N H A s s
  | hash {s s' k i s''} : Asks N H A s s' → H k → N.hash k s' = (.ok i, s'') → Asks N H A s s''
  | eq {s s' a b r s''} : Asks N H A s s' → A a b → N.eq a b s' = (.ok r, s'') → Asks N H A s s''
/-- The step that raised e -/
def Raised (N : Keys O E S) (H : O → Prop) (A : O → O → Prop) (e : E) (s s' : S) : Prop :=
  (∃ k, H k ∧ N.hash k s = (.error e, s')) ∨ ∃ a b, A a b ∧ N.eq a b s = (.error e, s')
/-- From each state p gives an answer for which Q holds after such steps, or the exception of such a step, which was the last one. -/
def Tri (N : Keys O E S) (H : O → Prop) (A : O → O → Prop) (p : M E S α) (Q : α → Prop) : Prop :=
  ∀ s, (∃ a s', p s = (.ok a, s') ∧ Q a ∧ Asks N H A s s') ∨ ∃ e s0 s', p s = (.error (.out e), s') ∧ Asks N H A s s0 ∧ Raised N H A e s0 s'

variable {N : Keys O E S} {H : O → Prop} {A : O → O → Prop}
theorem Asks.trans {s s' s'' : S} (a : Asks N H A s s') (b : Asks N H A s' s'') : Asks N H A s s'' := by
  induction b with
  | refl => exact a
  | hash _ h e ih => exact .hash ih h e
  | eq _ h e ih => exact .eq ih h e
theorem bind_ok {p : M E S α} {k : α → M E S β} {s a s'} (h : p s = (.ok a, s')) : (p >>= k) s = k a s' := by
  show (match p s with | (.ok a, s) => k a s | (.error e, s) => (.error e, s)) = _; rw [h]
theorem bind_error {p : M E S α} {k : α → M E S β} {s e s'} (h : p s = (.error e, s')) : (p >>= k) s = (.error e, s') := by
  show (match p s with | (.ok a, s) => k a s | (.error e, s) => (.error e, s)) = _; rw [h]
theorem ask_ok {f : Op E S α} {s a s'} (h : f s = (.ok a, s')) : ask f s = (.ok a, s') := by unfold ask; rw [h]; rfl
theorem ask_error {f : Op E S α} {s e s'} (h : f s = (.error e, s')) : ask f s = (.error (.out e), s') := by unfold ask; rw [h]; rfl
theorem tri_pure {a : α} {Q : α → Prop} (h : Q a) : Tri N H A (pure a) Q := fun s => .inl ⟨a, s, rfl, h, .refl⟩
theorem tri_bind {p : M E S α} {k : α → M E S β} {P : α → Prop} {Q : β → Prop} (h : Tri N H A p P) (g : ∀ a, P a → Tri N H A (k a) Q) : Tri N H A (p >>= k) Q := by
  intro s
  rcases h s with ⟨a, s', e, pa, r⟩ | ⟨e, s0, s', q, r, x⟩
  · rw [bind_ok e]
    rcases g a pa s' with ⟨b, s'', e', qb, r'⟩ | ⟨e', s0, s'', q, r', x⟩
    · exact .inl ⟨b, s'', e', qb, r.trans r'⟩
    · exact .inr ⟨e', s0, s'', q, r.trans r', x⟩
  · exact .inr ⟨e, s0, s', bind_error q, r, x⟩
theorem tri_imp {p : M E S α} {P Q : α → Prop} (h : Tri N H A p P) (g : ∀ a, P a → Q a) : Tri N H A p Q := fun s => by
  rcases h s with ⟨a, s', e, pa, r⟩ | r
  · exact .inl ⟨a, s', e, g a pa, r⟩
  · exact .inr r
theorem tri_hash {h : O → H32} {q} (st : Steady N h q H A) {k} (hk : H k) : Tri N H A (hash_ N k) (· = h k) := fun s => by
  unfold hash_
  rcases e : N.hash k s with ⟨x | i, s'⟩
  · exact .inr ⟨x, s, s', bind_error (ask_error e), .refl, .inl ⟨k, hk, e⟩⟩
  · exact .inl ⟨fold32 i, s', bind_ok (ask_ok e), st.hash _ _ _ _ hk e, .hash .refl hk e⟩
/-- a is b, or `a == b` -/
def Like [DecidableEq O] (q : O → O → Bool) (a b : O) : Prop := a = b ∨ q a b = true
instance [DecidableEq O] {q : O → O → Bool} {a b} : Decidable (Like q a b) := inferInstanceAs (Decidable (_ ∨ _))
theorem like_hash [DecidableEq O] {h : O → H32} {q} (st : Steady N h q H A) {a b} (hk : A a b) (l : Like q a b) : h a = h b := by
  rcases l with l | l
  · rw [l]
  · exact st.respects a b hk l
theorem tri_same [DecidableEq O] {h : O → H32} {q} (st : Steady N h q H A) {a b} (hk : A a b) : Tri N H A (same_ N a b) (fun r => r = true ↔ Like q a b) := fun s => by
  unfold same_ Like
  by_cases e : a = b
  · rw [ite_eq_left e]; exact .inl ⟨true, s, rfl, by simp [e], .refl⟩
  · rw [ite_eq_right e]
    rcases g : N.eq a b s with ⟨x | i, s'⟩
    · exact .inr ⟨x, s, s', ask_error g, .refl, .inr ⟨a, b, hk, g⟩⟩
    · exact .inl ⟨i, s', ask_ok g, by rw [st.eq _ _ _ _ _ hk g]; simp [e], .eq .refl hk g⟩
end PyLean.CoreLibs.Hamt
