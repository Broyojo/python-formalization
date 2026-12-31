import PyLean.CoreLibs.Gcl.Laws
import PyLean.CoreLibs.Flp.Proofs

/-! The laws of Gcl hold for the functions as they are written. -/

namespace PyLean.CoreLibs.Gcl
set_option linter.unusedSectionVars false
set_option linter.deprecated false
open PyLean.CoreLibs.Flp (Exc T cs)

variable {O S : Type} [DecidableEq O]
theorem dropLoop_len : ∀ (n : Nat) (l : List (Option O)), (dropLoop_ n l).length = l.length
  | 0, _ => rfl
  | n + 1, l => by rw [dropLoop_, dropLoop_len n, List.length_set]
theorem dropLoop_get : ∀ (n : Nat) (l : List (Option O)) (j : Nat), j < l.length → (j < n → (dropLoop_ n l)[j]? = some none) ∧ (n ≤ j → (dropLoop_ n l)[j]? = l[j]?)
  | 0, l, j, _ => ⟨fun h => absurd h (by omega), fun _ => rfl⟩
  | n + 1, l, j, h => by
    have ih := dropLoop_get n (l.set n none) j (by rwa [List.length_set])
    refine ⟨fun a => ?_, fun a => ?_⟩
    · by_cases e : j = n
      · subst e; rw [dropLoop_, ih.2 (Nat.le_refl _), List.getElem?_set_self h]
      · exact ih.1 (by omega)
    · rw [dropLoop_, ih.2 (by omega), List.getElem?_set_ne (by omega)]
theorem emptied (r : IFr O) : Emptied r (dropLoop_ (r.sp.getD 0) r.fast) := ⟨dropLoop_len _ _, fun j h => dropLoop_get _ _ j (by rwa [dropLoop_len] at h)⟩
theorem copyLoop_len (src : List (Option O)) : ∀ (n i : Nat) (l : List (Option O)), (copyLoop_ src n i l).length = l.length
  | 0, _, _ => rfl
  | n + 1, i, l => by rw [copyLoop_, copyLoop_len src n, List.length_set]
theorem copyLoop_get (src : List (Option O)) : ∀ (n i : Nat) (l : List (Option O)) (j : Nat), j < l.length → (i ≤ j → j < i + n → (copyLoop_ src n i l)[j]? = some (src.getD j none)) ∧ (j < i ∨ i + n ≤ j → (copyLoop_ src n i l)[j]? = l[j]?)
  | 0, i, l, j, _ => ⟨fun a b => absurd b (by omega), fun _ => rfl⟩
  | n + 1, i, l, j, h => by
    have ih := copyLoop_get src n (i + 1) (l.set i (src.getD i none)) j (by rwa [List.length_set])
    refine ⟨fun a b => ?_, fun a => ?_⟩
    · by_cases e : j = i
      · subst e; rw [copyLoop_, ih.2 (by omega), List.getElem?_set_self h]
      · exact ih.1 (by omega) (by omega)
    · rw [copyLoop_, ih.2 (by omega), List.getElem?_set_ne (by omega)]
theorem taken (r : IFr O) (old : List (Option O)) : Taken r old (copyLoop_ r.fast (r.sp.getD 0) 0 old) := ⟨copyLoop_len _ _ _ _, fun j h => by
  have g := copyLoop_get r.fast (r.sp.getD 0) 0 old j (by rwa [copyLoop_len] at h)
  exact ⟨fun a => g.1 (by omega) (by omega), fun a => g.2 (by omega)⟩⟩

theorem frame_frame (s : St O S) (f : O) (g g' : IFr O → IFr O) : (s.onFrame f g).onFrame f g' = s.onFrame f fun r => g' (g r) := by
  unfold St.onFrame; congr; funext x; simp only [if_true]; split <;> rfl
theorem obj_obj (s : St O S) (o : O) (g g' : FObj O → FObj O) : (s.onObj o g).onObj o g' = s.onObj o fun r => g' (g r) := by
  unfold St.onObj; congr; funext x; simp only [if_true]; split <;> rfl
theorem frame_obj (s : St O S) (f o : O) (g : IFr O → IFr O) (h : FObj O → FObj O) : (s.onObj o h).onFrame f g = (s.onFrame f g).onObj o h := rfl
theorem frame_self (s : St O S) (f : O) (g : IFr O → IFr O) : (s.onFrame f g).ifr f = g (s.ifr f) := by simp [St.onFrame]
theorem frame_ne (s : St O S) {f x : O} (h : x ≠ f) (g : IFr O → IFr O) : (s.onFrame f g).ifr x = s.ifr x := by simp [St.onFrame, h]
theorem frame_congr (s : St O S) (f : O) (g g' : IFr O → IFr O) (h : g (s.ifr f) = g' (s.ifr f)) : s.onFrame f g = s.onFrame f g' := by unfold St.onFrame; rw [h]

section
variable (W : World O S)
theorem clearLocals_ok (f : O) (s : St O S) : Lost f s (clearLocals_ f s) := ⟨_, emptied _, frame_congr _ _ _ _ rfl⟩
theorem unshown_iff (r : IFr O) : incomplete_ W r = true ↔ Unshown W r := by
  unfold incomplete_ Unshown; split
  · next h => exact ⟨fun _ => .inl h, fun _ => rfl⟩
  · next h => rw [decide_eq_true_iff]; exact ⟨.inr, fun x => x.elim (fun a => absurd a h) id⟩
/-- The first half of take_ownership(): the copy, the owner and the instruction -/
def moved_ (o f : O) (s : St O S) : St O S := (s.onFrame (W.data o) fun _ => held W (s.ifr f) (copyLoop_ (s.ifr f).fast ((s.ifr f).sp.getD 0) 0 (s.ifr (W.data o)).fast)).onObj o fun q => { q with frame := W.data o }
theorem take_eq (o f : O) (s : St O S) (n : W.data o ≠ f) : takeOwnership_ W o f s = link_ W o (s.ifr f).prev (moved_ W o f s) := by
  have k : copyIn_ W o f s = moved_ W o f s := by
    unfold copyIn_ moved_
    simp only [frame_obj, frame_frame]
    have e' : ∀ (g : IFr O → IFr O) (k : FObj O → FObj O), ((s.onFrame (W.data o) g).onObj o k).ifr (W.data o) = g (s.ifr (W.data o)) := fun g k => frame_self s _ g
    simp only [e']
    by_cases c : (s.ifr f).lasti < W.first (s.ifr f).code
    · rw [if_pos (by simp [incomplete_, c])]
      exact congrArg (fun x => St.onObj x o _) (frame_congr _ _ _ _ (by simp [held, c]))
    · rw [if_neg (by simp [incomplete_, c])]
      exact congrArg (fun x => St.onObj x o _) (frame_congr _ _ _ _ (by simp [held, c]))
  unfold takeOwnership_; rw [k]
  have e : (moved_ W o f s).ifr f = s.ifr f := frame_ne s (Ne.symm n) (fun _ => held W (s.ifr f) (copyLoop_ (s.ifr f).fast ((s.ifr f).sp.getD 0) 0 (s.ifr (W.data o)).fast))
  show link_ W o ((moved_ W o f s).ifr f).prev _ = _
  rw [e]
theorem moved_ok (o f : O) (s : St O S) : Moved W o f s (moved_ W o f s) := ⟨_, taken _ _, rfl⟩
theorem link_ok (o : O) (prev : List O) (s : St O S) : Linked W o prev s (link_ W o prev s) := by
  have none_ : ∀ l : List O, (∀ p ∈ l, Unshown W (s.ifr p)) → firstComplete_ W s l = none := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons p l ih => intro h; rw [firstComplete_, if_pos ((unshown_iff W _).2 (h p (List.mem_cons_self ..)))]; exact ih fun x hx => h x (List.mem_cons_of_mem _ hx)
  have some_ : ∀ (l1 : List O) p l2, (∀ x ∈ l1, Unshown W (s.ifr x)) → ¬Unshown W (s.ifr p) → firstComplete_ W s (l1 ++ p :: l2) = some p := by
    intro l1; induction l1 with
    | nil => intro p l2 _ h; exact if_neg fun x => h ((unshown_iff W _).1 x)
    | cons q l1 ih => intro p l2 h h'; show firstComplete_ W s (q :: (l1 ++ p :: l2)) = _; rw [firstComplete_, if_pos ((unshown_iff W _).2 (h q (List.mem_cons_self ..)))]; exact ih p l2 (fun x hx => h x (List.mem_cons_of_mem _ hx)) h'
  refine ⟨fun h => by unfold link_; rw [none_ _ h], ?_⟩
  intro l1 p l2 e a b
  have x : firstComplete_ W s prev = some p := e ▸ some_ l1 p l2 a b
  refine ⟨fun b s1 m => ?_, fun e s1 m => ?_⟩
  · have m : frameObject_ W p s = (.ok b, s1) := m
    unfold link_; simp only [x, m, obj_obj]
  · have m : frameObject_ W p s = (.error e, s1) := m
    unfold link_; simp only [x, m]
theorem takeOwnership_ok (o f : O) (s : St O S) (n : W.data o ≠ f) : ∃ s1, Moved W o f s s1 ∧ Linked W o (s.ifr f).prev s1 (takeOwnership_ W o f s) :=
  ⟨_, moved_ok W o f s, take_eq W o f s n ▸ link_ok W o _ _⟩
theorem bare_out (f : O) (s : St O S) (g : IFr O → IFr O) : (s.onFrame f g).out = s.out := rfl
theorem clearExceptCode_ok (f : O) (s : St O S) : let bare := s.onFrame f fun r => { r with obj := none }
    (∀ o, (s.ifr f).obj = some o → W.shared s.out o = true → clearExceptCode_ W f s = takeOwnership_ W o f bare) ∧
    ((∀ o, (s.ifr f).obj = some o → W.shared s.out o = false) → ∃ l, Emptied (s.ifr f) l ∧ clearExceptCode_ W f s = bare.onFrame f fun r => { r with fast := l, sp := some 0, locals := none, func := none }) := by
  refine ⟨fun o h k => ?_, fun h => ⟨_, emptied _, ?_⟩⟩
  · unfold clearExceptCode_; simp only [h, bare_out, k, if_true]
  · unfold clearExceptCode_
    cases e : (s.ifr f).obj with
    | none =>
      simp only [clearLocals_, frame_frame]
      exact frame_congr _ _ _ _ (by show IFr.mk .. = IFr.mk ..; simp only [e])
    | some o =>
      simp only [bare_out, h o e, Bool.false_eq_true, if_false, clearLocals_, frame_frame]
      exact frame_congr _ _ _ _ rfl
theorem link_nil (o : O) (s : St O S) : link_ W o [] s = s.onObj o fun q => { q with tracked := true } := rfl
theorem cleared_ok (f : O) (s : St O S) (n : ∀ o, W.data o ≠ f) : Cleared W f s (clearExceptCode_ W f (s.onFrame f fun r => { r with prev := [] })) := by
  have o1 : ((s.onFrame f fun r => { r with prev := [] }).ifr f) = { (s.ifr f) with prev := [] } := frame_self ..
  have c := clearExceptCode_ok W f (s.onFrame f fun r => { r with prev := [] })
  simp only [o1, frame_frame] at c
  refine ⟨fun o h k => ?_, fun h => ?_⟩
  · refine ⟨_, taken _ _, ?_⟩
    have p : ((s.onFrame f fun r => { r with obj := none, prev := [] }).ifr f).prev = [] := by rw [frame_self]
    rw [c.1 o h k, take_eq W o f _ (n o), p, link_nil]; unfold moved_; rw [obj_obj]
  · obtain ⟨l, a, b⟩ := c.2 h
    exact ⟨l, a, by rw [b, frame_frame]⟩
theorem clearFrame_ok (g : O) (s : St O S) (n : ∀ o, W.data o ≠ W.frameOf g) : Gone W g s (clearFrame_ W g s) := by
  refine ⟨_, cleared_ok W (W.frameOf g) (passed (W.frameOf g) s) n, ?_⟩
  unfold clearFrame_ passed; simp only [List.head?_eq_getElem?]
theorem genClear_ok (g : O) (s : St O S) (n : ∀ o, W.data o ≠ W.frameOf g) :
    ((s.gens g).state = 5 → genClear_ W g s = (.ok (), s)) ∧
    ((s.gens g).state = 4 → genClear_ W g s = (.error (.msg "RuntimeError" (cs "cannot clear an executing frame")), s)) ∧
    ((s.gens g).state = 1 ∨ (s.gens g).state = 2 ∨ (s.gens g).state = 3 → genClear_ W g s = (.error (.msg "RuntimeError" (cs "cannot clear an suspended frame")), s)) ∧
    ((s.gens g).state = 0 → ∃ s1, genClear_ W g s = (.ok (), s1) ∧
      (W.coroutine (s.ifr (W.frameOf g)).code = true → Gone W g (W.warn g (closed g s)) s1) ∧ (W.coroutine (s.ifr (W.frameOf g)).code = false → Gone W g (closed g s) s1)) := by
  unfold genClear_
  refine ⟨fun h => by simp [h], fun h => by simp [h], fun h => by rcases h with h | h | h <;> simp [h], fun h => ?_⟩
  simp only [h]
  refine ⟨_, rfl, fun c => ?_, fun c => ?_⟩
  · have c : W.coroutine ((s.onGen g fun q => { q with state := 5 }).ifr (W.frameOf g)).code = true := c
    rw [if_pos c]; exact clearFrame_ok W g _ n
  · have c : W.coroutine ((s.onGen g fun q => { q with state := 5 }).ifr (W.frameOf g)).code = false := c
    rw [if_neg (by rw [c]; decide)]; exact clearFrame_ok W g _ n
theorem running_eq (k : Nat) : runningText_ k = (match k with | 1 => "coroutine already executing" | 2 => "async generator already executing" | _ => "generator already executing") := by
  unfold runningText_; split
  · next h => subst h; rfl
  · split
    · next h => subst h; rfl
    · next a b => split <;> simp_all
theorem ignored_eq (k : Nat) : ignoredText_ k = (match k with | 1 => "coroutine ignored GeneratorExit" | 2 => "async generator ignored GeneratorExit" | _ => "generator ignored GeneratorExit") := by
  unfold ignoredText_; split
  · next h => subst h; rfl
  · split
    · next h => subst h; rfl
    · next a b => split <;> simp_all
theorem bit3 (n : Nat) : (n &&& 8 ≠ 0) ↔ n.testBit 3 = true := Flp.and_pow n 3
theorem tail_ok (g : O) (err : Option (Exc O)) (s : St O S) (n : ∀ o, W.data o ≠ W.frameOf g) : Closing W g err s (closeRest_ W g err s) := by
  have q : Quick W g s ↔ (isResume_ (W.unit s.out (s.ifr (W.frameOf g)).code (s.ifr (W.frameOf g)).lasti).1 = true ∧ (W.unit s.out (s.ifr (W.frameOf g)).code (s.ifr (W.frameOf g)).lasti).2 &&& 8 ≠ 0 ∧ W.noTools s.out (W.frameOf g) = true) := by
    unfold Quick isResume_; rw [bit3, decide_eq_true_iff]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · unfold closeRest_; simp only [if_pos (q.1 h)]; exact ⟨trivial, clearFrame_ok W g _ n⟩
  · unfold closeRest_; simp only [if_neg fun x => h (q.2 x)]
    have p : pending_ err = some (err.getD (.msg "GeneratorExit" [])) := by cases err <;> rfl
    rw [p]; generalize W.send g _ s = y
    obtain ⟨y, s1⟩ := y
    refine ⟨fun v e => ?_, fun v e => ?_, fun e => ?_, fun x e => ⟨fun k => ?_, fun k => ?_⟩⟩ <;> simp only at e <;> subst e
    · rfl
    · simp only [ignored_eq]; rfl
    · rfl
    · simp only [k, if_true]
    · simp only [k, Bool.false_eq_true, if_false]
theorem close_ok (g : O) (s : St O S) (n : ∀ o, W.data o ≠ W.frameOf g) :
    ((s.gens g).state = 0 → ∃ s1, close_ W g s = (.value W.none none, s1) ∧ Gone W g (closed g s) s1) ∧
    ((s.gens g).state = 5 → close_ W g s = (.value W.none none, s)) ∧
    ((s.gens g).state = 4 → close_ W g s = (.null (some (.msg "ValueError" (cs (match W.kind g with | 1 => "coroutine already executing" | 2 => "async generator already executing" | _ => "generator already executing")))), s)) ∧
    let run := s.onGen g fun q => { q with state := 4 }
    let r := s.ifr (W.frameOf g)
    ((s.gens g).state = 1 ∨ (s.gens g).state = 3 → Closing W g none run (close_ W g s)) ∧
    ((s.gens g).state = 2 → (∀ s1, W.closeIter (r.fast.getD (r.sp.getD 0 - 2) none) run = (.ok (), s1) → Closing W g none s1 (close_ W g s)) ∧
      ∀ e s1, W.closeIter (r.fast.getD (r.sp.getD 0 - 2) none) run = (.error e, s1) → Closing W g (some e) s1 (close_ W g s)) := by
  refine ⟨fun h => ⟨_, by unfold close_; simp only [h, if_true]; rfl, clearFrame_ok W g _ n⟩, fun h => by simp [close_, h], fun h => by simp [close_, h, running_eq], ?_, fun h => ⟨fun s1 e => ?_, fun x s1 e => ?_⟩⟩
  · intro h
    have t : close_ W g s = closeRest_ W g none (s.onGen g fun q => { q with state := 4 }) := by
      rcases h with h | h <;> (unfold close_; simp [h])
    rw [t]; exact tail_ok W g _ _ n
  · have t : close_ W g s = closeRest_ W g none s1 := by rw [List.getD_eq_getElem?_getD] at e; unfold close_; simp [h, e]
    rw [t]; exact tail_ok W g _ _ n
  · have t : close_ W g s = closeRest_ W g (some x) s1 := by rw [List.getD_eq_getElem?_getD] at e; unfold close_; simp [h, e]
    rw [t]; exact tail_ok W g _ _ n
end
theorem law : Law fns where
  clearLocals f s := clearLocals_ok f s
  takeOwnership W o f s n := takeOwnership_ok W o f s n
  clearExceptCode W f s := clearExceptCode_ok W f s
  clearFrame W g s n := clearFrame_ok W g s n
  genClear W g s n := genClear_ok W g s n
  close W g s n := close_ok W g s n
end PyLean.CoreLibs.Gcl
