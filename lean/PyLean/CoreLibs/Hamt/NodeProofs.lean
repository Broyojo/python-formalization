import PyLean.CoreLibs.Hamt.NodeSteps

/-! Each function on nodes gives what its law says. -/

namespace PyLean.CoreLibs.Hamt

open PyLean.CoreLibs.Blt

variable {O E S α β : Type}
theorem one_len {m : Nat} (h : m < 32) : (bits (1#32 <<< m)).length = 1 := by
  have a : low (1#32 <<< m) m = [] := by
    unfold low; rw [List.filter_eq_nil_iff]; intro i q; rw [one_bit h, decide_eq_true_iff]; have := List.mem_range.1 q; omega
  have b : high (1#32 <<< m) m = [] := by
    unfold high; rw [List.filter_eq_nil_iff]; intro i q; rw [one_bit h, decide_eq_true_iff]; have := List.mem_range'_1.1 q; omega
  rw [bits_at h, a, b, ite_eq_left (by rw [one_bit h]; simp)]; rfl
theorem nLaw : NLaw nFns where
  hash _ _ _ _ := hash_last
  mask _ _ := mask_digit
  bitpos h s i := by show (bitpos_ h s).getLsbD i = _; rw [pos_digit]; exact one_bit digit_lt
  bitindex _ _ h := index_low h
  bitmapNew n := by
    show bitmapNew_ n = _
    unfold bitmapNew_
    by_cases h : n = 0
    · rw [ite_eq_left h, h]; rfl
    · rw [ite_eq_right h]
  bitmapCount l := by show (2 * l.length) / 2 = _; omega
  bitmapClone bm l := clone_ok (bm, l)
  cloneWithout bm m C D a b h l := by
    show (cloneWithoutRaw_ _ _).2 = _ ∧ ∀ i, i < 32 → (cloneWithoutRaw_ _ _).1.getLsbD i = _
    rw [cloneWithout_ok (by rw [index_low h]; exact l)]
    refine ⟨rfl, fun i q => ?_⟩
    show (bm &&& ~~~(1#32 <<< m)).getLsbD i = _
    rw [BitVec.getLsbD_and, BitVec.getLsbD_not, one_bit h]; simp [q]
  collisionNew _ _ := rfl
  collisionCount l := by show (2 * l.length) / 2 = _; omega
  arrayNew _ := rfl
  arrayClone n l h := arrayClone_ok (n, l) h
  newBoc _ _ _ _ _ _ _ _ _ _ := boc_last
  bitmapAssoc _ _ _ _ _ _ _ _ _ _ _ e := bmassoc_last e
  findIndex N k l s y := by show _ ↔ y = findIndex_ N k l 0 s; exact (index_bind (f := pure) fun _ _ _ => Iff.rfl).trans (by rw [bind_pure'])
  collisionAssoc N rec c l shift h k v a s y := by
    show _ ↔ y = collisionAssoc_ N rec c l shift h k v a s
    unfold collisionAssoc_
    refine ifp (fun _ => ?_) fun _ => ?_
    · refine index_bind fun r s q => ?_
      cases r with
      | none => exact ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, nofun⟩⟩
      | some i =>
        obtain ⟨C, ⟨k0, v0⟩, D, e, z⟩ := split_at (l := l) (n := i) (by have := q i rfl; omega)
        subst z; rw [e]; dsimp only; rw [cut_get rfl]; dsimp only; rw [cut_set rfl]
        refine (⟨fun g => g.2 _ _ _ _ rfl rfl, fun g => ⟨nofun, fun C' k' v' D' e' z' => ?_⟩⟩ : _ ↔ (v0 = v → _) ∧ (v0 ≠ v → _)).trans (ifp (fun _ => Iff.rfl) fun _ => Iff.rfl)
        obtain ⟨a, b, c⟩ := cut_same e' (Option.some.inj z'); cases b; subst a c; exact g
    · rw [pos_digit]
      refine bmassoc_bind (one_len digit_lt) fun _ _ => Iff.rfl
  arrayAssoc N rec n l shift h k v a s y e := by
    show _ ↔ y = arrayAssoc_ N rec n l shift h k v a s
    unfold arrayAssoc_; rw [mask_digit]
    obtain ⟨C, x, D, q, z⟩ := split_at (l := l) (n := digit h shift) (by rw [e]; exact digit_lt)
    rw [cut_iff q z, q, ← z, cut_get rfl]
    cases x with
    | none =>
      refine (⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, nofun⟩⟩ : _ ↔ BmAssocAt N rec 0#32 [] (shift + 5) h k v a s y _).trans ?_
      refine bmassoc_bind (show (bits 0#32).length = 0 by decide) fun r s => ?_
      dsimp only; rw [cut_set rfl]; exact Iff.rfl
    | some c =>
      refine (⟨fun g => g.2 _ rfl, fun g => ⟨nofun, fun _ q => by cases q; exact g⟩⟩ : _ ↔ On (rec c (shift + 5) h k v a s) y _).trans ?_
      refine on_bind fun r s => ?_
      dsimp only; rw [cut_set rfl]; exact Iff.rfl
  nodeAssoc N n shift := ⟨fun h => ⟨fun bm l => by funext a b c d; show (if 32 ≤ shift then never else _) = _; rw [ite_eq_right (by omega)]; rfl, fun c l => by funext a b c d; show (if 32 ≤ shift then never else _) = _; rw [ite_eq_right (by omega)]; rfl⟩, fun _ _ => rfl⟩
  bitmapWithout N rec bm l shift h k s y e := by
    show _ ↔ y = bitmapWithout_ N rec bm l shift h k s
    unfold bitmapWithout_
    have m32 : digit h shift < 32 := digit_lt
    rw [pos_digit, index_low m32]
    generalize digit h shift = m at m32 ⊢
    by_cases c : bm.getLsbD m = true
    · rw [ite_eq_right (by intro z; rw [(has_bit m32).1 z] at c; cases c)]
      obtain ⟨C, x, D, q, r⟩ := split_at (rank_lt e m32 c)
      refine (⟨fun g => g.2 c, fun g => ⟨fun n => by (rw [c] at n; cases n), fun _ => g⟩⟩ : _ ↔ ∀ C x D, l = C ++ x :: D → C.length = (low bm m).length → _).trans ?_
      rw [cut_iff q r]
      have cw : cloneWithout_ bm l (1#32 <<< m) = .bitmap (bm &&& ~~~(1#32 <<< m)) (C ++ D) := by unfold cloneWithout_; rw [index_low m32, q, cut_take r.symm, cut_drop1 r.symm]
      rw [show bitmapCount_ l = l.length by unfold bitmapCount_; omega, cw]
      have gt : l[(low bm m).length]? = some x := by rw [q]; exact cut_get r.symm
      have st : ∀ z, l.set (low bm m).length z = C ++ z :: D := fun z => by rw [q]; exact cut_set r.symm
      rw [gt]
      rcases x with ⟨k0, v0⟩ | n
      · refine (⟨fun g => g.2 _ _ rfl, fun g => ⟨nofun, fun _ _ q => by cases q; exact g⟩⟩ : _ ↔ SameK N k0 k s y _).trans ?_
        refine same_bind fun b s => ?_
        cases b
        · exact ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, nofun⟩⟩
        · refine (⟨fun g => g.2 rfl, fun g => ⟨nofun, fun _ => g⟩⟩ : _ ↔ (l.length = 1 → _) ∧ (l.length ≠ 1 → _)).trans ?_
          rw [ite_eq_left rfl]; exact ifp (fun _ => Iff.rfl) fun _ => Iff.rfl
      · refine (⟨fun g => g.1 _ rfl, fun g => ⟨fun _ q => by cases q; exact g, nofun⟩⟩ : _ ↔ On (rec n (shift + 5) h k s) y _).trans ?_
        dsimp only
        rcases rr : rec n (shift + 5) h k s with ⟨er | r', s'⟩
        · rw [bind_error rr]; exact Iff.rfl
        · rw [bind_ok rr]
          cases r' with
          | empty => exact ⟨fun g => g.2.1 rfl, fun g => ⟨nofun, fun _ => g, nofun⟩⟩
          | notFound => exact ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, nofun, nofun⟩⟩
          | new n' =>
            dsimp only; rw [st]
            refine (⟨fun g => g.2.2 _ rfl, fun g => ⟨nofun, nofun, fun _ q => by cases q; exact g⟩⟩ : _ ↔ (∀ bm' p, n' = .bitmap bm' [.inl p] → _) ∧ _).trans ?_
            unfold inlined
            cases z : single n' with
            | none =>
              have no : ∀ bm' p, n' ≠ .bitmap bm' [.inl p] := fun bm' p w => by rw [w] at z; cases z
              exact ⟨fun g => g.2 no, fun g => ⟨fun b p w => absurd w (no b p), fun _ => g⟩⟩
            | some p =>
              obtain ⟨b, w⟩ := single_some.1 z
              exact ⟨fun g => g.1 b p w, fun g => ⟨fun b' p' w' => by rw [w] at w'; cases w'; exact g, fun no => absurd w (no b p)⟩⟩
    · have c' := Bool.eq_false_iff.2 c
      rw [ite_eq_left ((has_bit m32).2 c')]; exact ⟨fun g => g.1 c', fun g => ⟨fun _ => g, fun n => absurd n c⟩⟩
  collisionWithout N c l shift h k s y p := by
    show _ ↔ y = collisionWithout_ N c l shift h k s
    unfold collisionWithout_
    by_cases e : h = c
    · rw [ite_eq_right (not_not_intro e)]
      refine (⟨fun g => g.2 e, fun g => ⟨fun n => absurd e n, fun _ => g⟩⟩ : _ ↔ IndexAt N k y l 0 s _).trans ?_
      refine index_bind fun r s q => ?_
      cases r with
      | none => exact ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, nofun⟩⟩
      | some i =>
        obtain ⟨C, p, D, w, z⟩ := split_at (l := l) (n := i) (by have := q i rfl; omega)
        subst z
        have cc : collisionCount_ l - 1 = (C ++ D).length := by unfold collisionCount_; rw [w]; simp only [List.length_append, List.length_cons]; omega
        dsimp only; rw [cc, pos_digit]
        have tk : l.take C.length ++ l.drop (C.length + 1) = C ++ D := by rw [w, cut_take rfl, cut_drop1 rfl]
        rw [tk]
        refine (⟨fun g => g.2 _ _ _ w rfl, fun g => ⟨nofun, fun C' p' D' e' z' => ?_⟩⟩ : _ ↔ (C ++ D = [] → _) ∧ (∀ p', C ++ D = [p'] → _) ∧ (1 < (C ++ D).length → _)).trans ?_
        rotate_left
        · obtain ⟨a, b, c⟩ := cut_same (w.symm.trans e') (Option.some.inj z'); subst a b c; exact g
        · have gp : ∀ p', C ++ D = [p'] → l[if C.length = 0 then 1 else 0]? = some p' := fun p' h => by
            rw [w]
            cases C with
            | nil => rw [show D = [p'] from h]; rfl
            | cons d C =>
              obtain ⟨h1, h2⟩ := List.cons.inj h
              rw [h1]; rfl
          generalize C ++ D = L at gp ⊢
          match L, gp with
          | [], _ => exact ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, nofun, fun n => absurd n (by simp)⟩⟩
          | [d], gp => rw [gp d rfl]; exact ⟨fun g => g.2.1 _ rfl, fun g => ⟨nofun, fun _ q => by cases q; exact g, fun n => absurd n (by simp)⟩⟩
          | d :: d' :: L, _ =>
            rw [ite_eq_right (show ¬(d :: d' :: L).length = 0 from nofun), ite_eq_right (show ¬(d :: d' :: L).length = 1 by simp)]
            exact ⟨fun g => g.2.2 (by simp), fun g => ⟨nofun, nofun, fun _ => g⟩⟩
    · rw [ite_eq_left e]; exact ⟨fun g => g.1 e, fun g => ⟨fun _ => g, fun n => absurd n e⟩⟩
  arrayWithout rec n l shift h k s y e := by
    show _ ↔ y = arrayWithout_ rec n l shift h k s
    unfold arrayWithout_; rw [mask_digit]
    obtain ⟨C, x, D, q, z⟩ := split_at (l := l) (n := digit h shift) (by rw [e]; exact digit_lt)
    have dl : digit h shift < 32 := digit_lt
    rw [cut_iff q z]
    generalize digit h shift = m at z dl ⊢
    have gt : l[m]? = some x := by rw [q]; exact cut_get z.symm
    have st : ∀ w, l.set m w = C ++ w :: D := fun w => by rw [q]; exact cut_set z.symm
    simp only [st]; rw [gt]
    cases x with
    | none => exact ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, nofun⟩⟩
    | some c =>
      refine (⟨fun g => g.2 _ rfl, fun g => ⟨nofun, fun _ q => by cases q; exact g⟩⟩ : _ ↔ On (rec c (shift + 5) h k s) y _).trans ?_
      refine on_bind fun r s => ?_
      cases r with
      | notFound => exact ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, nofun, nofun⟩⟩
      | new c' => exact ⟨fun g => g.2.1 _ rfl, fun g => ⟨nofun, fun _ q => by cases q; exact g, nofun⟩⟩
      | empty =>
        refine (⟨fun g => g.2.2 rfl, fun g => ⟨nofun, nofun, fun _ => g⟩⟩ : _ ↔ (n = 1 → _) ∧ (17 ≤ n → _) ∧ (n ≠ 1 → n < 17 → _)).trans ?_
        dsimp only
        by_cases n1 : n = 1
        · rw [ite_eq_left (by omega)]; exact ⟨fun g => g.1 n1, fun g => ⟨fun _ => g, fun _ => by omega, fun _ => by omega⟩⟩
        · rw [ite_eq_right (by omega)]
          by_cases n2 : 17 ≤ n
          · rw [ite_eq_left (by omega)]; exact ⟨fun g => g.2.1 n2, fun g => ⟨fun _ => by omega, fun _ => g, fun _ => by omega⟩⟩
          · rw [ite_eq_right (by omega)]
            obtain ⟨a, b⟩ := shrink_all (idx := m) (l := l) (i := 0) (Nat.zero_le _) (by rw [e]; exact Nat.le_refl _)
            have er : l.eraseIdx m = C ++ D := by rw [q, List.eraseIdx_append_of_length_le (by omega), z, Nat.sub_self]; rfl
            rw [Nat.sub_zero, er] at b
            have b : (shrink m 0 l).2 = (C ++ D).filterMap fun c => c.map taken := by
              rw [b]; congr 1; funext c; cases c with
              | none => rfl
              | some c => exact congrArg some (inlined_eq c)
            have a : ∀ i, i < 32 → (shrink m 0 l).1.getLsbD i = ((C ++ none :: D)[i]?.join).isSome := fun i li => by
              rw [a, q]
              by_cases im : i = m
              · subst im; rw [cut_get z.symm]; simp
              · rw [decide_eq_true (by omega), Nat.sub_zero]
                rcases Nat.lt_or_ge i C.length with u | u
                · rw [List.getElem?_append_left u, List.getElem?_append_left u]; rfl
                · rw [List.getElem?_append_right u, List.getElem?_append_right u, show i - C.length = (i - C.length - 1) + 1 by omega]; rfl
            refine ⟨fun g => ?_, fun g => ⟨fun _ => by omega, fun _ => by omega, fun _ _ => ⟨_, _, g, a, b⟩⟩⟩
            obtain ⟨bm, sl, g1, g2, g3⟩ := g.2.2 n1 (by omega)
            rw [g1, g3, ← b, show bm = (shrink m 0 l).1 from BitVec.eq_of_getLsbD_eq fun i li => (g2 i li).trans (a i li).symm]; rfl
  nodeWithout N n shift := ⟨fun h => ⟨fun bm l => by funext a b; show (if 32 ≤ shift then never else _) = _; rw [ite_eq_right (by omega)]; rfl, fun c l => by funext a b; show (if 32 ≤ shift then never else _) = _; rw [ite_eq_right (by omega)]; rfl⟩, fun _ _ => rfl⟩
  bitmapFind N rec bm l shift h k s y e := by
    show _ ↔ y = bitmapFind_ N rec bm l shift h k s
    unfold bitmapFind_
    have m32 : digit h shift < 32 := digit_lt
    rw [pos_digit, index_low m32]
    generalize digit h shift = m at m32 ⊢
    by_cases c : bm.getLsbD m = true
    · rw [ite_eq_right (by intro z; rw [(has_bit m32).1 z] at c; cases c)]
      obtain ⟨C, x, D, q, r⟩ := split_at (rank_lt e m32 c)
      refine (⟨fun g => g.2 c, fun g => ⟨fun n => by (rw [c] at n; cases n), fun _ => g⟩⟩ : _ ↔ ∀ C x D, l = C ++ x :: D → C.length = (low bm m).length → _).trans ?_
      rw [cut_iff q r]
      have gt : l[(low bm m).length]? = some x := by rw [q]; exact cut_get r.symm
      rw [gt]
      rcases x with ⟨k0, v0⟩ | n
      · refine (⟨fun g => g.2 _ _ rfl, fun g => ⟨nofun, fun _ _ q => by cases q; exact g⟩⟩ : _ ↔ SameK N k k0 s y _).trans ?_
        refine same_bind fun b s => ?_
        cases b <;> exact Iff.rfl
      · exact ⟨fun g => g.1 _ rfl, fun g => ⟨fun _ q => by cases q; exact g, nofun⟩⟩
    · have c' := Bool.eq_false_iff.2 c
      rw [ite_eq_left ((has_bit m32).2 c')]; exact ⟨fun g => g.1 c', fun g => ⟨fun _ => g, fun n => absurd n c⟩⟩
  collisionFind N l k s y := by
    show _ ↔ y = collisionFind_ N l k s
    unfold collisionFind_
    refine index_bind fun r s q => ?_
    cases r with
    | none => exact ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, nofun⟩⟩
    | some i =>
      obtain ⟨C, ⟨k0, v0⟩, D, w, z⟩ := split_at (l := l) (n := i) (by have := q i rfl; omega)
      dsimp only; subst z; rw [w, cut_get rfl]
      refine ⟨fun g => g.2 _ _ _ _ rfl rfl, fun g => ⟨nofun, fun C' k' v' D' e' z' => ?_⟩⟩
      obtain ⟨a, b, c⟩ := cut_same e' (Option.some.inj z'); cases b; exact g
  arrayFind rec l shift h k s y e := by
    show _ ↔ y = arrayFind_ rec l shift h k s
    unfold arrayFind_; rw [mask_digit]
    obtain ⟨C, x, D, q, z⟩ := split_at (l := l) (n := digit h shift) (by rw [e]; exact digit_lt)
    rw [cut_iff q z, q, ← z, cut_get rfl]
    cases x with
    | none => exact ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, nofun⟩⟩
    | some c => exact ⟨fun g => g.2 _ rfl, fun g => ⟨nofun, fun _ q => by cases q; exact g⟩⟩
  nodeFind N n shift h k := ⟨fun q => ⟨fun bm l => by show (if 32 ≤ shift then never else _) = _; rw [ite_eq_right (by omega)]; rfl, fun c l => by show (if 32 ≤ shift then never else _) = _; rw [ite_eq_right (by omega)]; rfl⟩, fun _ _ => rfl⟩
end PyLean.CoreLibs.Hamt
