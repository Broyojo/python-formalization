import PyLean.CoreLibs.Imx.Laws

/-! Imx: the functions as they are written have the laws, and the laws leave one answer. -/

namespace PyLean.CoreLibs.Imx
open PyLean.CoreLibs.Flp (T cs)

section
variable {O D : Type} {W : World O D}
theorem fill_is : ∀ (n : Nat) (l : List O), Filled W l (l.length + n) (fun m => fill_ W n l = (none, m)) fun e m => fill_ W n l = (some e, m)
  | 0, l => ⟨fun _ => by simp [fill_], fun k _ h1 h2 => by omega⟩
  | n + 1, l => by
    have i := fill_is n (l ++ [W.nothing])
    have le : (l ++ [W.nothing]).length = l.length + 1 := by simp
    unfold Filled at i ⊢
    rw [le] at i
    refine ⟨fun h => ?_, fun k e h1 h2 h3 h4 => ?_⟩
    · have a := i.1 fun k h1 h2 => h k (by omega) (by omega)
      rw [fill_, h l.length (Nat.le_refl _) (by omega)]
      dsimp only
      rw [a, show l.length + (n + 1) - l.length = (l.length + 1 + n - (l.length + 1)) + 1 by omega, List.replicate_succ, List.append_assoc]
      rfl
    · by_cases c : k = l.length
      · subst c
        rw [fill_, h4]
        simp
      · have a := i.2 k e (by omega) (by omega) (fun j j1 j2 => h3 j (by omega) j2) h4
        rw [fill_, h3 l.length (Nat.le_refl _) (by omega)]
        dsimp only
        rw [a, show k - l.length = (k - (l.length + 1)) + 1 by omega, List.replicate_succ, List.append_assoc]
        rfl
theorem stored_is (i : Int) (m : O) (l : List O) (s : St O D) : Stored W i m l s (match fill_ W (i + 1 - l.length).toNat l with
    | (some e, l) => (-1, { s with modules := some l, exc := some (.other e) })
    | (none, l) => setItem_ l i m s) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [show (i + 1 - l.length).toNat = 0 by omega]
    exact if_pos (.inl h)
  · by_cases c : i.toNat + 1 ≤ l.length
    · rw [show (i + 1 - l.length).toNat = 0 by omega]
      refine ⟨fun _ => ?_, fun k e h1 h2 => by omega⟩
      rw [show i.toNat + 1 - l.length = 0 by omega, List.replicate_zero, List.append_nil]
      exact if_neg (by omega)
    · have f := fill_is (W := W) (i + 1 - l.length).toNat l
      rw [show l.length + (i + 1 - l.length).toNat = i.toNat + 1 by omega] at f
      refine ⟨fun a => ?_, fun k e h1 h2 h3 h4 => ?_⟩
      · rw [f.1 a]
        refine if_neg ?_
        rw [List.length_append, List.length_replicate]
        omega
      · rw [f.2 k e h1 h2 h3 h4]
theorem filled_one {A : Type} {l : List O} {n : Nat} {r r' : A} {x : List O → A} {y : O → List O → A} (h : Filled W l n (fun m => r = x m) fun e m => r = y e m) (k : Filled W l n (fun m => r' = x m) fun e m => r' = y e m) : r = r' := by
  have p : ∀ q, (∀ j, l.length ≤ j → j < l.length + q → W.append j = none) ∨ ∃ j e, l.length ≤ j ∧ j < l.length + q ∧ (∀ a, l.length ≤ a → a < j → W.append a = none) ∧ W.append j = some e := by
    intro q
    induction q with
    | zero => exact .inl fun j _ _ => by omega
    | succ q ih =>
      rcases ih with a | ⟨j, e, h1, h2, h3, h4⟩
      · cases c : W.append (l.length + q) with
        | none =>
          refine .inl fun j h1 h2 => ?_
          by_cases z : j = l.length + q
          · rw [z]; exact c
          · exact a j h1 (by omega)
        | some e => exact .inr ⟨l.length + q, e, by omega, by omega, fun j h1 h2 => a j h1 h2, c⟩
      · exact .inr ⟨j, e, h1, by omega, h3, h4⟩
  by_cases c : l.length ≤ n
  · rcases p (n - l.length) with a | ⟨j, e, h1, h2, h3, h4⟩
    · have a := fun j (h1 : l.length ≤ j) (h2 : j < n) => a j h1 (by omega)
      exact (h.1 a).trans (k.1 a).symm
    · exact (h.2 j e h1 (by omega) h3 h4).trans (k.2 j e h1 (by omega) h3 h4).symm
  · exact (h.1 fun j h1 h2 => by omega).trans (k.1 fun j h1 h2 => by omega).symm
theorem stored_one {i : Int} {m : O} {l : List O} {s : St O D} {r r' : Int × St O D} (h : Stored W i m l s r) (k : Stored W i m l s r') : r = r' := by
  rcases Int.lt_or_le i 0 with c | c
  · exact (h.1 c).trans (k.1 c).symm
  · exact filled_one (h.2 c) (k.2 c)
variable [DecidableEq D]
theorem copies_is : ∀ (l : List O) (c : D → Option O) (d : D), ((∃ m ∈ l, W.isModule m = true ∧ W.defOf m = some d) → copies_ W l c d = none) ∧ ((¬∃ m ∈ l, W.isModule m = true ∧ W.defOf m = some d) → copies_ W l c d = c d)
  | [], c, d => ⟨fun ⟨_, h, _⟩ => absurd h List.not_mem_nil, fun _ => rfl⟩
  | m :: l, c, d => by
    have i := fun c => copies_is l c d
    by_cases t : ∃ m ∈ l, W.isModule m = true ∧ W.defOf m = some d
    · obtain ⟨x, h1, h2⟩ := t
      exact ⟨fun _ => (i _).1 ⟨x, h1, h2⟩, fun h => absurd ⟨x, List.mem_cons_of_mem _ h1, h2⟩ h⟩
    · unfold copies_
      rw [(i _).2 t]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨x, h1, h2, h3⟩ := h
        rcases List.mem_cons.1 h1 with e | e
        · subst e
          rw [if_pos h2, h3]
          exact if_pos rfl
        · exact absurd ⟨x, e, h2, h3⟩ t
      · by_cases a : W.isModule m = true
        · rw [if_pos a]
          cases b : W.defOf m with
          | none => rfl
          | some e => exact if_neg fun q => h ⟨m, List.mem_cons_self, a, by rw [b, q]⟩
        · rw [if_neg a]
end

theorem law : Law fns where
  next _ := rfl
  getIndex _ _ := rfl
  setIndex d i s f h1 h2 := by
    dsimp only [fns, setIndex_]
    have e : (fun x => if x = d then i else s.index x) = f := funext fun x => by
      by_cases c : x = d
      · rw [if_pos c, c, h1]
      · rw [if_neg c, h2 x c]
    rw [e, ite_self]
    split
    · rename_i h
      have : s.index = f := funext fun x => by
        by_cases c : x = d
        · rw [c, h1, h]
        · rw [h2 x c]
      rw [← this]
    · rfl
  check i s := by
    dsimp only [fns, check_]
    refine ⟨fun h => if_pos h, fun h => ?_⟩
    rw [if_neg (by omega)]
    refine ⟨fun e => by rw [e], fun l e => ?_⟩
    rw [e]
    exact ⟨fun h => if_pos h, fun h => if_neg (by omega)⟩
  get W i s m := by
    dsimp only [fns, get_]
    by_cases c : (check_ i s).isSome = true
    · rw [if_pos c]
      refine ⟨fun h => (by cases h), fun ⟨_, h1, l, h2, h3⟩ => ?_⟩
      have b := (List.getElem?_eq_some_iff.1 h3).1
      unfold check_ at c
      rw [if_neg (by omega), h2] at c
      dsimp only at c
      rw [if_neg (by omega)] at c
      cases c
    · rw [if_neg c]
      have h1 : 0 < i := by
        refine Int.not_le.1 fun q => c ?_
        unfold check_
        rw [if_pos q]; rfl
      cases hl : s.modules with
      | none => exact absurd (by unfold check_; rw [if_neg (by omega), hl]; rfl) c
      | some l =>
        rw [Option.getD_some]
        cases hg : l[i.toNat]? with
        | none => exact ⟨fun h => (by cases h), fun ⟨_, _, k, h2, h3⟩ => by cases h2; rw [hg] at h3; cases h3⟩
        | some x =>
          dsimp only
          by_cases z : x = W.nothing
          · rw [if_pos z]
            exact ⟨fun h => (by cases h), fun ⟨h0, _, k, h2, h3⟩ => by cases h2; rw [hg] at h3; cases h3; exact absurd z h0⟩
          · rw [if_neg z]
            exact ⟨fun h => by cases h; exact ⟨z, h1, l, rfl, hg⟩, fun ⟨_, _, k, h2, h3⟩ => by cases h2; rw [hg] at h3; exact h3⟩
  set W i m s := by
    dsimp only [fns, set_]
    refine ⟨fun l h => ?_, fun h => ⟨fun e he => ?_, fun he => ?_⟩⟩
    · rw [h]; exact stored_is i m l s
    · rw [h, he]
    · rw [h, he]; exact stored_is i m [] s
  clearOne W i s := by
    dsimp only [fns, clearOne_]
    refine ⟨fun t h => by rw [h], fun h l hl => ?_⟩
    rw [h, hl]
    have c : 0 < i ∧ i < l.length := by
      unfold check_ at h
      by_cases z : i ≤ 0
      · rw [if_pos z] at h; cases h
      · rw [if_neg z, hl] at h
        dsimp only at h
        by_cases y : i ≥ l.length
        · rw [if_pos y] at h; cases h
        · omega
    dsimp only [setItem_, Option.getD_some]
    rw [if_neg (by omega)]
  find W d s := by
    dsimp only [fns, find_, getIndex_]
    exact ⟨fun h => if_pos h, fun h => by rw [h]; rfl⟩
  addOld W m s := ⟨rfl, fun d => ⟨fun h => if_pos h, fun h => by dsimp only [fns, addOld_, getIndex_]; rw [h]; rfl⟩⟩
  add W m s := by
    refine ⟨rfl, fun d => ⟨fun h => if_pos h, fun h p => ?_⟩⟩
    dsimp only [fns, add_, getIndex_]
    rw [h]
    simp only [Bool.false_eq_true, if_false]
    refine ⟨fun ⟨l, h1, h2⟩ => ?_, fun n => ?_⟩
    · have b := (List.getElem?_eq_some_iff.1 h2).1
      rw [h1]
      exact if_pos ⟨rfl, by rw [Option.getD_some]; omega, h2⟩
    · refine if_neg fun ⟨a, _, c⟩ => ?_
      cases hl : s.modules with
      | none => rw [hl] at a; cases a
      | some l => rw [hl] at c; exact n l hl c
  remove W d s := by
    dsimp only [fns, remove_, getIndex_]
    exact ⟨fun h => if_pos h, fun h => by rw [h]; rfl⟩
  clear W s := by
    dsimp only [fns, clear_]
    refine ⟨fun h => by rw [h], fun l h c c1 c2 => ?_⟩
    have e : copies_ W l s.copy = c := funext fun d => by
      by_cases t : ∃ m ∈ l, W.isModule m = true ∧ W.defOf m = some d
      · rw [(copies_is l s.copy d).1 t, c1 d t]
      · rw [(copies_is l s.copy d).2 t, c2 d t]
    rw [h]
    dsimp only
    rw [e]
    exact ⟨fun h => by rw [h], fun x h => by rw [h]⟩

section
variable {F : Fns} (q : Law F) {O D : Type}
include q
theorem next_det (s : St O D) : F.next s = next_ s := q.next s
theorem getIndex_det (d : D) (s : St O D) : F.getIndex d s = getIndex_ d s := q.getIndex d s
theorem setIndex_det [DecidableEq D] (d : D) (i : Int) (s : St O D) : F.setIndex d i s = setIndex_ d i s := by
  have h1 : (fun x => if x = d then i else s.index x) d = i := if_pos rfl
  have h2 : ∀ x, x ≠ d → (fun x => if x = d then i else s.index x) x = s.index x := fun x h => if_neg h
  exact (q.setIndex d i s _ h1 h2).trans (law.setIndex d i s _ h1 h2).symm
theorem check_det (i : Int) (s : St O D) : F.check i s = check_ i s := by
  have a := q.check i s
  have b := law.check i s
  rcases Int.lt_or_le 0 i with h | h
  · cases hl : s.modules with
    | none => exact ((a.2 h).1 hl).trans ((b.2 h).1 hl).symm
    | some l =>
      rcases Int.lt_or_le i l.length with z | z
      · exact (((a.2 h).2 l hl).2 z).trans (((b.2 h).2 l hl).2 z).symm
      · exact (((a.2 h).2 l hl).1 z).trans (((b.2 h).2 l hl).1 z).symm
  · exact (a.1 h).trans (b.1 h).symm
theorem get_det [DecidableEq O] (W : World O D) (i : Int) (s : St O D) : F.get W i s = get_ W i s :=
  Option.ext fun m => (q.get W i s m).trans (law.get W i s m).symm
theorem set_det (W : World O D) (i : Int) (m : O) (s : St O D) : F.set W i m s = set_ W i m s := by
  have a := q.set W i m s
  have b := law.set W i m s
  cases hl : s.modules with
  | none => cases hn : W.newList with
    | none => exact stored_one ((a.2 hl).2 hn) ((b.2 hl).2 hn)
    | some e => exact ((a.2 hl).1 e hn).trans ((b.2 hl).1 e hn).symm
  | some l => exact stored_one (a.1 l hl) (b.1 l hl)
theorem clearOne_det (W : World O D) (i : Int) (s : St O D) : F.clearOne W i s = clearOne_ W i s := by
  have a := q.clearOne W i s
  have b := law.clearOne W i s
  rw [check_det q] at a
  cases hc : check_ i s with
  | some t => exact (a.1 t hc).trans (b.1 t hc).symm
  | none =>
    cases hl : s.modules with
    | none =>
      unfold check_ at hc
      rw [hl] at hc
      split at hc <;> cases hc
    | some l => exact (a.2 hc l hl).trans (b.2 hc l hl).symm
theorem find_det [DecidableEq O] (W : World O D) (d : D) (s : St O D) : F.find W d s = find_ W d s := by
  cases h : W.slots d with
  | true => exact ((q.find W d s).1 h).trans ((law.find W d s).1 h).symm
  | false => exact (((q.find W d s).2 h).trans (by rw [get_det q]; rfl)).trans ((law.find W d s).2 h).symm
theorem addOld_det (W : World O D) (m : O) (d : Option D) (s : St O D) : F.addOld W m d s = addOld_ W m d s := by
  cases d with
  | none => exact (q.addOld W m s).1
  | some d => cases h : W.slots d with
    | true => exact (((q.addOld W m s).2 d).1 h).trans (((law.addOld W m s).2 d).1 h).symm
    | false => exact ((((q.addOld W m s).2 d).2 h).trans (set_det q W _ m s)).trans (((law.addOld W m s).2 d).2 h).symm
theorem add_det [DecidableEq O] (W : World O D) (m : O) (d : Option D) (s : St O D) (p : ∀ x, d = some x → 0 ≤ s.index x) : F.add W m d s = add_ W m d s := by
  cases d with
  | none => exact (q.add W m s).1
  | some d => cases h : W.slots d with
    | true => exact (((q.add W m s).2 d).1 h).trans (((law.add W m s).2 d).1 h).symm
    | false =>
      have a := ((q.add W m s).2 d).2 h (p d rfl)
      have b := ((law.add W m s).2 d).2 h (p d rfl)
      by_cases z : ∃ l, s.modules = some l ∧ l[(s.index d).toNat]? = some m
      · exact (a.1 z).trans (b.1 z).symm
      · have n : ∀ l, s.modules = some l → l[(s.index d).toNat]? ≠ some m := fun l h1 h2 => z ⟨l, h1, h2⟩
        have a := a.2 n
        dsimp only at a
        rw [set_det q] at a
        exact a.trans (b.2 n).symm
theorem remove_det (W : World O D) (d : D) (s : St O D) : F.remove W d s = remove_ W d s := by
  cases h : W.slots d with
  | true => exact ((q.remove W d s).1 h).trans ((law.remove W d s).1 h).symm
  | false => exact (((q.remove W d s).2 h).trans (clearOne_det q W _ s)).trans ((law.remove W d s).2 h).symm
theorem clear_det [DecidableEq D] (W : World O D) (s : St O D) : F.clear W s = clear_ W s := by
  cases hl : s.modules with
  | none => exact ((q.clear W s).1 hl).trans ((law.clear W s).1 hl).symm
  | some l =>
    have a := (q.clear W s).2 l hl _ (fun d => (copies_is l s.copy d).1) fun d => (copies_is l s.copy d).2
    have b := (law.clear W s).2 l hl _ (fun d => (copies_is l s.copy d).1) fun d => (copies_is l s.copy d).2
    cases he : W.setSlice with
    | none => exact (a.1 he).trans (b.1 he).symm
    | some e => exact (a.2 e he).trans (b.2 e he).symm
end
end PyLean.CoreLibs.Imx
