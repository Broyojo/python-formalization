import PyLean.CoreLibs.Hamt.NodeLaws

/-! The parts that the proofs of the laws on nodes share -/

namespace PyLean.CoreLibs.Hamt

open PyLean.CoreLibs.Blt

variable {O E S α β : Type}
theorem empty_eq : (emptyNode : Node O) = .bitmap 0#32 [] := rfl
theorem mask_digit {h s} : mask_ h s = digit h s := by
  unfold mask_ digit; rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; exact Nat.and_two_pow_sub_one_eq_mod _ 5
theorem digit_lt {h s} : digit h s < 32 := Nat.mod_lt _ (by decide)
theorem pos_digit {h s} : bitpos_ h s = 1#32 <<< digit h s := by unfold bitpos_; rw [mask_digit]
theorem on_bind {p : M E S α} {k : α → M E S β} {s y} {K : α → S → Prop} (h : ∀ a s, K a s ↔ y = k a s) : On (p s) y K ↔ y = (p >>= k) s := by
  rcases e : p s with ⟨x | a, s'⟩
  · rw [bind_error e]; exact Iff.rfl
  · rw [bind_ok e]; exact h a s'
theorem ofInt_bit {h : Int} {i : Nat} (l : i < 32) : (BitVec.ofInt 32 h).getLsbD i = ibit h i := by
  unfold ibit
  rw [BitVec.getLsbD, BitVec.toNat_ofInt, Nat.testBit_eq_decide_div_mod_eq]
  refine decide_eq_decide.2 ?_
  have p : (0 : Int) < 2 ^ i := Int.pow_pos (by decide)
  have e : (2 : Int) ^ 32 = 2 ^ i * (2 ^ (31 - i) * 2) := by rw [← Int.pow_succ, ← Int.pow_add]; congr 1; omega
  have d : h / 2 ^ i = h % 2 ^ 32 / 2 ^ i + 2 ^ (31 - i) * (h / 2 ^ 32) * 2 := by
    have q := Int.emod_add_mul_ediv h (2 ^ 32)
    have : h % 2 ^ 32 + 2 ^ 32 * (h / 2 ^ 32) = h % 2 ^ 32 + 2 ^ i * (2 ^ (31 - i) * (h / 2 ^ 32) * 2) := by
      congr 1; generalize h / 2 ^ 32 = z; rw [e, Int.mul_assoc, Int.mul_assoc, Int.mul_comm 2 z, ← Int.mul_assoc (2 ^ (31 - i))]
    rw [← Int.add_mul_ediv_left _ _ (Int.ne_of_gt p), ← this, q]
  have nn : 0 ≤ h % 2 ^ 32 := Int.emod_nonneg _ (by decide)
  rw [d, Int.add_mul_emod_self_right]
  have c : (((h % 2 ^ 32).toNat / 2 ^ i % 2 : Nat) : Int) = h % 2 ^ 32 / 2 ^ i % 2 := by
    rw [Int.natCast_emod, Int.natCast_ediv, Int.toNat_of_nonneg nn, Int.natCast_pow]; rfl
  constructor
  · intro g; rw [← c]; exact congrArg Int.ofNat g
  · intro g; rw [← c] at g; exact Int.ofNat.inj g
theorem fold_bits (h : Int) (i : Nat) (l : i < 32) : (BitVec.ofInt 32 h ^^^ BitVec.ofInt 32 (h >>> 32)).getLsbD i = (ibit h i ^^ ibit h (32 + i)) := by
  rw [BitVec.getLsbD_xor, ofInt_bit l, ofInt_bit l]
  congr 1; unfold ibit
  rw [Int.shiftRight_eq_div_pow, Int.pow_add]
  refine decide_eq_decide.2 (by rw [Int.ediv_ediv_of_nonneg (by decide)]; exact Iff.rfl)
theorem fold_iff {h : Int} {x : H32} : (x ≠ -1#32 ∧ ((∀ i, i < 32 → x.getLsbD i = (ibit h i ^^ ibit h (32 + i))) ∨ (x = -2#32 ∧ ∀ i, i < 32 → ibit h i ≠ ibit h (32 + i)))) ↔ x = fold32 h := by
  have ones : ∀ i, i < 32 → (-1#32 : H32).getLsbD i = true := by decide
  have b := fold_bits h
  unfold fold32; dsimp only
  generalize BitVec.ofInt 32 h ^^^ BitVec.ofInt 32 (h >>> 32) = z at b ⊢
  by_cases c : z = -1#32
  · rw [ite_eq_left c]
    constructor
    · rintro ⟨n, g | g⟩
      · exact absurd ((BitVec.eq_of_getLsbD_eq fun i l => (g i l).trans (b i l).symm).trans c) n
      · exact g.1
    · intro e; subst e; refine ⟨by decide, .inr ⟨rfl, fun i l => ?_⟩⟩
      have := b i l; rw [c, ones i l] at this; intro q; rw [q] at this; simp at this
  · rw [ite_eq_right c]
    constructor
    · rintro ⟨n, g | g⟩
      · exact BitVec.eq_of_getLsbD_eq fun i l => (g i l).trans (b i l).symm
      · refine absurd (BitVec.eq_of_getLsbD_eq fun i l => ?_) c
        rw [b i l, ones i l]; have := g.2 i l; revert this; cases ibit h i <;> cases ibit h (32 + i) <;> simp
    · intro e; subst e; exact ⟨c, .inl b⟩
theorem hash_bind {N : Keys O E S} {o} {k : H32 → M E S β} {s y} {K : H32 → S → Prop} (h : ∀ a s, K a s ↔ y = k a s) : HashAt N o s y K ↔ y = (hash_ N o >>= k) s := by
  unfold HashAt
  rcases e : N.hash o s with ⟨x | i, s'⟩
  · rw [bind_error (show hash_ N o s = (.error (.out x), s') from bind_error (ask_error e))]; exact Iff.rfl
  · rw [bind_ok (show hash_ N o s = (.ok (fold32 i), s') from bind_ok (ask_ok e))]
    show (∀ x : H32, _ → _ → _) ↔ _
    rw [← h]
    exact ⟨fun g => (fun q => g _ q.1 q.2) (fold_iff.2 rfl), fun g x a b => by rw [fold_iff.1 ⟨a, b⟩]; exact g⟩
theorem hash_last {N : Keys O E S} {o} {s y} : (HashAt N o s y fun x s => y = (.ok x, s)) ↔ y = hash_ N o s := by
  have : hash_ N o = (hash_ N o >>= fun x => pure x) := funext fun s => by
    rcases e : hash_ N o s with ⟨x | i, s'⟩
    · rw [bind_error e]
    · rw [bind_ok e]; rfl
  rw [this]; exact hash_bind fun _ _ => Iff.rfl
theorem same_bind [DecidableEq O] {N : Keys O E S} {a b} {k : Bool → M E S β} {s y} {K : Bool → S → Prop} (h : ∀ a s, K a s ↔ y = k a s) : SameK N a b s y K ↔ y = (same_ N a b >>= k) s := by
  unfold SameK
  by_cases c : a = b
  · rw [bind_ok (show same_ N a b s = (.ok true, s) by unfold same_; rw [ite_eq_left c]; rfl), ← h]; exact ⟨fun g => g.1 c, fun g => ⟨fun _ => g, fun n => absurd c n⟩⟩
  · refine (⟨fun g => g.2 c, fun g => ⟨fun e => absurd e c, fun _ => g⟩⟩ : _ ↔ Ask (N.eq a b s) y K).trans ?_
    rcases e : N.eq a b s with ⟨x | i, s'⟩
    · rw [bind_error (show same_ N a b s = (.error (.out x), s') by unfold same_; rw [ite_eq_right c]; exact ask_error e)]; exact Iff.rfl
    · rw [bind_ok (show same_ N a b s = (.ok i, s') by unfold same_; rw [ite_eq_right c]; exact ask_ok e)]; exact h i s'
theorem ifb {c : Bool} {A B : Prop} {p q : M E S β} {s y} (h1 : A ↔ y = p s) (h2 : B ↔ y = q s) : ((c = true → A) ∧ (c = false → B)) ↔ y = (if c = true then p else q) s := by
  cases c
  · exact ⟨fun g => h2.1 (g.2 rfl), fun g => ⟨nofun, fun _ => h2.2 g⟩⟩
  · exact ⟨fun g => h1.1 (g.1 rfl), fun g => ⟨fun _ => h1.2 g, nofun⟩⟩
theorem ifp {c : Prop} [Decidable c] {A B : Prop} {p q : M E S β} {s y} (h1 : c → (A ↔ y = p s)) (h2 : ¬c → (B ↔ y = q s)) : ((c → A) ∧ (¬c → B)) ↔ y = (if c then p else q) s := by
  by_cases h : c
  · rw [ite_eq_left h]; exact ⟨fun g => (h1 h).1 (g.1 h), fun g => ⟨fun _ => (h1 h).2 g, fun n => absurd h n⟩⟩
  · rw [ite_eq_right h]; exact ⟨fun g => (h2 h).1 (g.2 h), fun g => ⟨fun n => absurd n h, fun _ => (h2 h).2 g⟩⟩
theorem bind_as {γ} {p : M E S α} {f : α → M E S γ} {g : γ → M E S β} {s} : ((p >>= f) >>= g) s = (p >>= fun a => f a >>= g) s := by
  rcases e : p s with ⟨x | a, s'⟩
  · rw [bind_error e, bind_error (bind_error e)]
  · rw [bind_ok e]; rcases e2 : f a s' with ⟨x | b, s''⟩
    · rw [bind_error (by rw [bind_ok e]; exact e2), bind_error e2]
    · rw [bind_ok (show (p >>= f) s = _ by rw [bind_ok e]; exact e2), bind_ok e2]
theorem boc_bind {N : Keys O E S} {rec shift k1 v1 h2 k2 v2} {k : Node O → M E S β} {s y} {K : Node O → S → Prop} (h : ∀ a s, K a s ↔ y = k a s) :
    BocAt N rec shift k1 v1 h2 k2 v2 s y K ↔ y = (newBitmapOrCollision_ N rec shift k1 v1 h2 k2 v2 >>= k) s := by
  unfold newBitmapOrCollision_; rw [bind_as]
  refine hash_bind fun h1 s => ?_
  by_cases c : h1 = h2
  · rw [ite_eq_left c, c]; exact ⟨fun g => (h _ _).1 (g.1 rfl), fun g => ⟨fun _ => (h _ _).2 g, fun n => absurd rfl n⟩⟩
  · rw [ite_eq_right c]
    refine (⟨fun g => g.2 c, fun g => ⟨fun e => absurd e c, fun _ => g⟩⟩ : _ ↔ On (rec (.bitmap 0#32 []) shift h1 k1 v1 false s) y _).trans ?_
    rw [bind_as]
    refine on_bind fun r s => ?_
    rw [bind_as]
    exact on_bind fun r' s => h _ _
theorem bind_pure' {p : M E S α} {s} : (p >>= pure) s = p s := by
  rcases e : p s with ⟨x | a, s'⟩
  · exact bind_error e
  · exact bind_ok e
theorem boc_last {N : Keys O E S} {rec shift k1 v1 h2 k2 v2 s y} : (BocAt N rec shift k1 v1 h2 k2 v2 s y fun n s => y = (.ok n, s)) ↔ y = newBitmapOrCollision_ N rec shift k1 v1 h2 k2 v2 s := by
  exact (boc_bind (k := pure) fun _ _ => Iff.rfl).trans (by rw [bind_pure'])
theorem grow_bind {N : Keys O E S} {rec shift bm m new} {y : Res E S β} : ∀ {is : List Nat} {l : List (Slot O)} {a s} {k : List (Option (Node O)) × Bool → M E S β} {K : List (Option (Node O)) → Bool → S → Prop},
    (is.filter fun i => bm.getLsbD i).length = l.length → (∀ r a s, K r a s ↔ y = k (r, a) s) → (GrowAt N rec shift bm m new y is l a s K ↔ y = (grow_ N rec shift bm m new is l a >>= k) s)
  | [], l, a, s, k, K, _, h => by unfold GrowAt grow_; exact h _ _ _
  | i :: is, l, a, s, k, K, e, h => by
    unfold GrowAt grow_
    by_cases c : bm.getLsbD i = true
    · rw [List.filter_cons, ite_eq_left c] at e
      rw [ite_eq_left c]
      cases l with
      | nil => cases e
      | cons x l =>
        have e' : (is.filter fun i => bm.getLsbD i).length = l.length := Nat.succ.inj e
        rcases x with ⟨k0, v0⟩ | n
        · refine (⟨fun g => (g.2 c _ _ rfl).2 _ _ rfl, fun g => ⟨fun n => (by rw [c] at n; cases n), fun _ x l' q => by cases q; exact ⟨nofun, fun _ _ q => by cases q; exact g⟩⟩⟩ : _ ↔ HashAt N k0 s y _).trans ?_
          rw [bind_as]
          refine hash_bind fun h1 s => ?_
          rw [bind_as]
          refine on_bind fun r s => ?_
          rw [bind_as]
          exact grow_bind e' fun _ _ _ => h _ _ _
        · refine (⟨fun g => (g.2 c _ _ rfl).1 _ rfl, fun g => ⟨fun n => (by rw [c] at n; cases n), fun _ x l' q => by cases q; exact ⟨fun _ q => by cases q; exact g, nofun⟩⟩⟩ : _ ↔ GrowAt N rec shift bm m new y is l a s _).trans ?_
          rw [bind_as]
          exact grow_bind e' fun _ _ _ => h _ _ _
    · rw [List.filter_cons, ite_eq_right c] at e
      rw [ite_eq_right c, bind_as]
      refine (⟨fun g => g.1 (Bool.eq_false_iff.2 c), fun g => ⟨fun _ => g, fun n => absurd n c⟩⟩ : _ ↔ GrowAt N rec shift bm m new y is l a s _).trans ?_
      exact grow_bind e fun _ _ _ => h _ _ _
theorem split_at {l : List α} {n} (h : n < l.length) : ∃ C x D, l = C ++ x :: D ∧ C.length = n := ⟨l.take n, l[n], l.drop (n + 1), by rw [← List.drop_eq_getElem_cons h, List.take_append_drop], by rw [List.length_take]; omega⟩
theorem cut_same {C C' D D' : List α} {x x'} (h : C ++ x :: D = C' ++ x' :: D') (l : C.length = C'.length) : C = C' ∧ x = x' ∧ D = D' := by
  obtain ⟨a, b⟩ := List.append_inj h l; cases b; exact ⟨a, rfl, rfl⟩
/-- A law for each cut of a list is one for the cut at the place n. -/
theorem cut_iff {l : List α} {n} {P : List α → α → List α → Prop} {C x D} (e : l = C ++ x :: D) (h : C.length = n) : (∀ C x D, l = C ++ x :: D → C.length = n → P C x D) ↔ P C x D :=
  ⟨fun g => g C x D e h, fun g C' x' D' e' h' => by obtain ⟨a, b, c⟩ := cut_same (e.symm.trans e') (h.trans h'.symm); subst a b c; exact g⟩
theorem rank_lt {bm : H32} {l : List (Slot O)} {m} (e : (bits bm).length = l.length) (h : m < 32) (b : bm.getLsbD m = true) : (low bm m).length < l.length := by
  rw [← e, bits_at h, ite_eq_left b]; simp
theorem bmassoc_bind [DecidableEq O] {N : Keys O E S} {rec bm} {l : List (Slot O)} {shift hash k v a} {f : AsV O → M E S β} {s y} {K : AsV O → S → Prop} (e : (bits bm).length = l.length) (h : ∀ a s, K a s ↔ y = f a s) :
    BmAssocAt N rec bm l shift hash k v a s y K ↔ y = (bitmapAssoc_ N rec bm l shift hash k v a >>= f) s := by
  have m32 : digit hash shift < 32 := digit_lt
  unfold BmAssocAt bitmapAssoc_
  rw [pos_digit, index_low m32, mask_digit]
  generalize digit hash shift = m at m32 ⊢
  by_cases c : bm.getLsbD m = true
  · rw [ite_eq_left (by intro z; rw [(has_bit m32).1 z] at c; cases c)]
    obtain ⟨C, x, D, q, r⟩ := split_at (rank_lt e m32 c)
    refine (⟨fun g => g.1 c, fun g => ⟨fun _ => g, fun n => by rw [c] at n; cases n⟩⟩ : _ ↔ ∀ C x D, l = C ++ x :: D → C.length = (low bm m).length → _).trans ?_
    rw [cut_iff q r, q, ← r, cut_get rfl]
    have st : ∀ z, (C ++ x :: D).set C.length z = C ++ z :: D := fun z => cut_set rfl
    simp only [st]
    rcases x with ⟨k0, v0⟩ | n
    · refine (⟨fun g => g.2 _ _ rfl, fun g => ⟨nofun, fun _ _ q => by cases q; exact g⟩⟩ : _ ↔ SameK N k k0 s y _).trans ?_
      dsimp only; rw [bind_as]
      refine same_bind fun b s => ?_
      cases b
      · refine (⟨fun g => g.2 rfl, fun g => ⟨nofun, fun _ => g⟩⟩ : _ ↔ BocAt N rec (shift + 5) k0 v0 hash k v s y _).trans ?_
        rw [ite_eq_right (by decide), bind_as]; exact boc_bind fun _ _ => h _ _
      · refine (⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, nofun⟩⟩ : _ ↔ (v = v0 → _) ∧ (v ≠ v0 → _)).trans ?_
        rw [ite_eq_left rfl]
        by_cases vv : v = v0
        · rw [ite_eq_left vv]; exact ⟨fun g => (h _ _).1 (g.1 vv), fun g => ⟨fun _ => (h _ _).2 g, fun n => absurd vv n⟩⟩
        · rw [ite_eq_right vv]; exact ⟨fun g => (h _ _).1 (g.2 vv), fun g => ⟨fun n => absurd n vv, fun _ => (h _ _).2 g⟩⟩
    · refine (⟨fun g => g.1 _ rfl, fun g => ⟨fun _ q => by cases q; exact g, nofun⟩⟩ : _ ↔ On (rec n (shift + 5) hash k v a s) y _).trans ?_
      dsimp only; rw [bind_as]
      refine on_bind fun r s => ?_
      obtain ⟨r, a'⟩ := r
      cases r <;> exact h _ _
  · have c' := Bool.eq_false_iff.2 c
    rw [ite_eq_right (not_not_intro ((has_bit m32).2 c')), popcount_bits, e, show arraySize = 32 from rfl]
    refine (⟨fun g => g.2 c', fun g => ⟨fun n => absurd n c, fun _ => g⟩⟩ : _ ↔ (l.length < 16 → _) ∧ (16 ≤ l.length → _)).trans ?_
    by_cases z : l.length ≥ 16
    · have e' : ((List.range 32).filter fun i => bm.getLsbD i).length = l.length := e
      generalize List.range 32 = is at e' ⊢
      rw [ite_eq_left z, bind_as, ← empty_eq]
      generalize (emptyNode : Node O) = E0
      refine (⟨fun g => g.2 z, fun g => ⟨fun n => absurd z (Nat.not_le_of_lt n), fun _ => g⟩⟩ : _ ↔ On (rec E0 (shift + 5) hash k v a s) y _).trans ?_
      refine on_bind fun r s => ?_
      obtain ⟨r, a'⟩ := r
      rw [bind_as]
      have L : ∀ (ks : List (Option (Node O))) a s, K (some (.array (l.length + 1) ks), a) s ↔ y = ((pure (some (.array (l.length + 1) ks), a) : M E S (AsV O)) >>= f) s := fun _ _ _ => h _ _
      exact grow_bind (N := N) (rec := rec) (shift := shift + 5) (bm := bm) (m := m) (new := got E0 r) (is := is) (l := l) (a := a') (s := s) (k := fun x => (pure (some (.array (l.length + 1) x.1), x.2) : M E S (AsV O)) >>= f) (K := fun ks a s => K (some (.array (l.length + 1) ks), a) s) e' L
    · rw [ite_eq_right z]
      have ln : (low bm m).length ≤ l.length := by rw [← e, bits_at m32, List.length_append]; omega
      refine (⟨fun g => g.1 (by omega) (l.take (low bm m).length) (l.drop (low bm m).length) (List.take_append_drop _ _).symm (by show (l.take _).length = _; rw [List.length_take]; exact Nat.min_eq_left ln), fun g => ⟨fun _ C D q r => ?_, fun n => absurd n z⟩⟩ : _ ↔ K _ s).trans (h _ _)
      have r : C.length = (low bm m).length := r
      subst q; rw [cut_take r.symm, cut_drop r.symm] at g; exact g
theorem bmassoc_last [DecidableEq O] {N : Keys O E S} {rec bm} {l : List (Slot O)} {shift hash k v a} {s y} (e : (bits bm).length = l.length) :
    (BmAssocAt N rec bm l shift hash k v a s y fun r s => y = (.ok r, s)) ↔ y = bitmapAssoc_ N rec bm l shift hash k v a s := by
  exact (bmassoc_bind (f := pure) e fun _ _ => Iff.rfl).trans (by rw [bind_pure'])
theorem index_bind [DecidableEq O] {N : Keys O E S} {k} {y : Res E S β} : ∀ {l : List (O × O)} {i s} {f : Option Nat → M E S β} {K : Option Nat → S → Prop}, (∀ a s, (∀ j, a = some j → i ≤ j ∧ j < i + l.length) → (K a s ↔ y = f a s)) →
    (IndexAt N k y l i s K ↔ y = (findIndex_ N k l i >>= f) s)
  | [], i, s, f, K, h => h _ _ nofun
  | p :: l, i, s, f, K, h => by
    unfold IndexAt findIndex_; rw [bind_as]
    refine same_bind fun b s => ?_
    cases b
    · refine (⟨fun g => g.2 rfl, fun g => ⟨nofun, fun _ => g⟩⟩ : _ ↔ IndexAt N k y l (i + 1) s K).trans ?_
      rw [ite_eq_right (by decide)]; exact index_bind fun a s q => h a s fun j e => by have := q j e; rw [List.length_cons]; omega
    · refine (⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, nofun⟩⟩ : _ ↔ K (some i) s).trans ?_
      rw [ite_eq_left rfl]; exact h _ _ fun j e => by cases e; rw [List.length_cons]; omega
theorem single_some {n : Node O} {p} : single n = some p ↔ ∃ bm, n = .bitmap bm [.inl p] := by
  constructor
  · intro e; unfold single at e; split at e
    · cases e; exact ⟨_, rfl⟩
    · cases e
  · rintro ⟨bm, rfl⟩; rfl
theorem inlined_eq (c : Node O) : inlined c = taken c := by
  unfold inlined single taken
  split <;> rename_i h
  · split at h
    · cases h; rfl
    · cases h
  · split at h
    · cases h
    · rename_i n; split
      · rename_i q; exact absurd rfl (n _ _)
      · rfl
theorem shrink_all {idx : Nat} : ∀ {l : List (Option (Node O))} {i}, i ≤ idx → i + l.length ≤ 32 →
    (∀ j, (shrink idx i l).1.getLsbD j = (decide (i ≤ j ∧ j ≠ idx) && (l[j - i]?.join).isSome)) ∧
    (shrink idx i l).2 = (l.eraseIdx (idx - i)).filterMap fun c => c.map inlined
  | [], i, _, _ => ⟨fun j => by unfold shrink; simp, rfl⟩
  | x :: l, i, h, k => by
    rw [List.length_cons] at k
    have big : ∀ {l : List (Option (Node O))} {i}, idx < i → i + l.length ≤ 32 → (∀ j, (shrink idx i l).1.getLsbD j = (decide (i ≤ j) && (l[j - i]?.join).isSome)) ∧ (shrink idx i l).2 = l.filterMap fun c => c.map inlined := by
      intro l; induction l with
      | nil => intro i _ _; exact ⟨fun j => by unfold shrink; simp, rfl⟩
      | cons x l ih =>
        intro i h k; rw [List.length_cons] at k
        obtain ⟨a, b⟩ := ih (i := i + 1) (by omega) (by omega)
        cases x with
        | none =>
          unfold shrink; refine ⟨fun j => ?_, by rw [b]; rfl⟩
          rw [a]; rcases Nat.lt_trichotomy j i with z | z | z
          · rw [decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
          · subst z; rw [decide_eq_false (by omega)]; simp
          · rw [decide_eq_true (by omega), decide_eq_true (by omega), show j - i = (j - (i + 1)) + 1 by omega]; rfl
        | some n =>
          unfold shrink; rw [ite_eq_right (by omega)]; refine ⟨fun j => ?_, by rw [b]; rfl⟩
          show ((1#32 <<< i) ||| _).getLsbD j = _
          rw [BitVec.getLsbD_or, a, one_bit (by omega)]; rcases Nat.lt_trichotomy j i with z | z | z
          · rw [decide_eq_false (by omega), decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
          · subst z; simp
          · rw [decide_eq_false (by omega), decide_eq_true (by omega), decide_eq_true (by omega), show j - i = (j - (i + 1)) + 1 by omega]; rfl
    by_cases e : i = idx
    · subst e
      obtain ⟨a, b⟩ := big (l := l) (i := i + 1) (by omega) (by omega)
      have s1 : shrink i i (x :: l) = shrink i (i + 1) l := by cases x with | none => rfl | some n => show (if i = i then _ else _) = _; rw [ite_eq_left rfl]
      rw [s1]; refine ⟨fun j => ?_, by rw [b, Nat.sub_self]; rfl⟩
      rw [a]; rcases Nat.lt_trichotomy j i with z | z | z
      · rw [decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
      · rw [decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
      · rw [decide_eq_true (by omega), decide_eq_true (by omega), show j - i = (j - (i + 1)) + 1 by omega]; rfl
    · obtain ⟨a, b⟩ := shrink_all (idx := idx) (l := l) (i := i + 1) (by omega) (by omega)
      have er : (x :: l).eraseIdx (idx - i) = x :: l.eraseIdx (idx - (i + 1)) := by rw [show idx - i = (idx - (i + 1)) + 1 by omega]; rfl
      cases x with
      | none =>
        unfold shrink; refine ⟨fun j => ?_, by rw [b, er]; rfl⟩
        rw [a]; rcases Nat.lt_trichotomy j i with z | z | z
        · rw [decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
        · subst z; rw [decide_eq_false (by omega)]; simp
        · rw [show decide (i + 1 ≤ j ∧ j ≠ idx) = decide (i ≤ j ∧ j ≠ idx) from decide_eq_decide.2 (by omega), show j - i = (j - (i + 1)) + 1 by omega]; rfl
      | some n =>
        unfold shrink; rw [ite_eq_right e]; refine ⟨fun j => ?_, by rw [b, er]; rfl⟩
        show ((1#32 <<< i) ||| _).getLsbD j = _
        rw [BitVec.getLsbD_or, a, one_bit (by omega)]; rcases Nat.lt_trichotomy j i with z | z | z
        · rw [decide_eq_false (by omega), decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
        · subst z; simp [e]
        · rw [decide_eq_false (by omega), show decide (i + 1 ≤ j ∧ j ≠ idx) = decide (i ≤ j ∧ j ≠ idx) from decide_eq_decide.2 (by omega), show j - i = (j - (i + 1)) + 1 by omega]; rfl

end PyLean.CoreLibs.Hamt
