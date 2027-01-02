import PyLean.CoreLibs.Thn.Laws

/-! The functions of a thread handle follow their laws. -/

namespace PyLean.CoreLibs.Thn
variable {S : Type}

theorem filter_absent (me : Nat) (l : List Nat) (h : l.contains me = false) : l.filter (· ≠ me) = l := by
  apply List.filter_eq_self.2
  intro a ha
  simp only [ne_eq, decide_eq_true_eq]
  rintro rfl
  simp at h
  exact h ha
theorem removeAll_nil (is l : List Nat) (h : ∀ x ∈ l, x ∈ is) : removeAll is l = [] := by
  induction is generalizing l with
  | nil => exact List.eq_nil_iff_forall_not_mem.2 fun x hx => by simpa using h x hx
  | cons i is ih =>
    apply ih
    intro x hx
    simp only [List.mem_filter, decide_eq_true_eq] at hx
    exact (List.mem_cons.1 (h x hx.1)).resolve_left hx.2
theorem clear_eq (W : World S) (m : Mem S) : clearShutdown W m = listed W (fun m => { m with shutdown := [] }) m := by
  unfold clearShutdown listed World.act
  simp only [removeAll_nil _ _ (fun _ h => h)]
theorem remove_eq (W : World S) (me : Nat) (m : Mem S) : removeShutdown W me m = listed W (fun m => { m with shutdown := unlisted me m.shutdown }) m := by
  unfold removeShutdown listed unlisted World.act
  dsimp only
  cases h : (W.int .headLock m).2.shutdown.contains me with
  | true => rfl
  | false => rw [filter_absent _ _ h]; rfl
theorem new_eq (W : World S) (me : Nat) (m : Mem S) : new W me m = New W me m := by
  unfold new New
  dsimp only
  split <;> rfl
theorem detach_eq (W : World S) (m : Mem S) : detachThread W m = Detached W m := by
  unfold detachThread Detached
  cases h : m.h.hasOs with
  | false => simp
  | true =>
    by_cases c : (W.int (.detachThread m.h.os) m).1 = 0 <;> simp [c, World.act]
theorem detached_cases (W : World S) (m : Mem S) : (Detached W m).1 = 0 ∨ (Detached W m).1 = -1 := by
  unfold Detached; dsimp only; split <;> simp
theorem decref_eq (W : World S) (me : Nat) (m : Mem S) : decref W me m = Dropped W me m := by
  have e : ∀ m : Mem S, (if m.handles.contains me then { m with handles := m.handles.filter (· ≠ me) } else m) = { m with handles := unlisted me m.handles } := by
    intro m
    cases h : m.handles.contains me with
    | true => rfl
    | false => unfold unlisted; rw [filter_absent _ _ h]; rfl
  unfold decref Dropped listed World.act
  simp only [e, detach_eq]
  split
  · rfl
  · congr 1
    congr 1
    generalize (W.int .headUnlock _).2 = o
    by_cases c : o.h.state = 3
    · rw [if_pos (show o.h.state = RUNNING from c), if_neg (show ¬ o.h.state ≠ 3 from fun h => h c)]; rfl
    · rw [if_neg (show ¬ o.h.state = RUNNING from c), if_pos c]
theorem forkOne_eq (W : World S) (c me : Nat) (m : Mem S) : forkOne W c me m = if m.h.ident = c ∨ m.h.state = 1 then m else forgotten W me m := by
  unfold forkOne
  by_cases a : m.h.ident = c
  · simp [a]
  · by_cases b : m.h.state = 1
    · simp [b, NOT_STARTED]
    · rw [if_neg a, if_neg (show ¬ m.h.state = NOT_STARTED from b), if_neg (by simp [a, b]), remove_eq]; rfl
theorem forkLoop_eq (W : World S) (c : Nat) (l : List (Nat × Handle)) (done : List Handle) (m : Mem S) :
    l.foldl (fun (done, m) (me, h) =>
      let m := if h.ident = c ∨ h.state = 1 then { m with h := h } else forgotten W me { m with h := h }
      (done ++ [m.h], m)) (done, m) = (done ++ (forkLoop W c l m).1, (forkLoop W c l m).2) := by
  induction l generalizing done m with
  | nil => simp [forkLoop]
  | cons x l ih =>
    obtain ⟨me, h⟩ := x
    rw [List.foldl_cons]
    dsimp only
    rw [ih]
    simp only [forkLoop, forkOne_eq, List.append_assoc, List.singleton_append]
theorem fork_eq (W : World S) (l : List (Nat × Handle)) (m : Mem S) : afterFork W l m = Forked W l m := by
  unfold Forked; dsimp only
  rw [forkLoop_eq]; rfl
theorem once_eq (W : World S) (f : Mem S → Int × Mem S) (m : Mem S) : callOnce W f m = Once W f m := by
  unfold callOnce Once once; rfl
theorem joined_eq (W : World S) (m : Mem S) : joinThread W m = Joined W m := by
  obtain ⟨int, seconds⟩ := W
  unfold joinThread Joined getOs held freed raised World.act setState marked held freed World.act
  dsimp only
  cases h : (int .lock m).2.h.hasOs with
  | false => rfl
  | true =>
    by_cases c : (int (.joinThread (int .lock m).2.h.os) (int .detach (int .unlock (int .lock m).2).2).2).1 = 0 <;> simp [c] <;> rfl
theorem started_eq (W : World S) (m : Mem S) : checkStarted W m = Started W m := by
  obtain ⟨int, seconds⟩ := W
  unfold checkStarted Started getState held freed raised World.act RUNNING
  dsimp only
  by_cases c : 3 ≤ (int .lock m).2.h.state
  · rw [if_pos c, if_neg (by omega)]
  · rw [if_neg c, if_pos (by omega)]
theorem started_cases (W : World S) (m : Mem S) : (Started W m).1 = 0 ∨ (Started W m).1 = -1 := by unfold Started; split <;> simp
theorem ended_eq (W : World S) (m : Mem S) : setDoneOnce W m = Ended W m := by
  unfold setDoneOnce Ended
  simp only [detach_eq]
  rcases detached_cases W m with h | h
  · rw [h]; rfl
  · rw [h]; rfl
theorem once_cases (W : World S) (f : Mem S → Int × Mem S) (m : Mem S) : (Once W f m).1 = 0 ∨ (Once W f m).1 = -1 := by
  unfold Once; dsimp only; repeat' split
  all_goals simp
theorem setDone_eq (W : World S) (m : Mem S) : setDone W m = if (Started W m).1 < 0 then Started W m else Once W (Ended W) (Started W m).2 := by
  unfold setDone
  simp only [started_eq, once_eq, show setDoneOnce W = Ended W from funext (ended_eq W)]
  rcases started_cases W m with h | h
  · simp only [h, show ¬ (0 : Int) < 0 by decide, if_false]
    rcases once_cases W (Ended W) (Started W m).2 with h | h <;> simp [h, Prod.ext_iff]
  · simp [h, Prod.ext_iff]
theorem waitable_eq (W : World S) (m : Mem S) : checkOther W m = Waitable W m := by
  obtain ⟨int, seconds⟩ := W
  unfold checkOther Waitable getIdent held freed raised World.act
  cases h : m.h.exiting with
  | true => rfl
  | false =>
    simp only [Bool.not_false, if_true, Bool.false_eq_true, if_false]
    generalize int .myIdent (int .unlock (int .lock m).2).2 = a
    generalize int .finalizing a.2 = b
    by_cases c : a.1 = (int .lock m).2.h.ident
    · rw [if_pos c, if_pos c.symm]
    · rw [if_neg c, if_neg (fun h => c h.symm)]
      by_cases d : b.1 = 0 <;> simp [d]
theorem waitable_cases (W : World S) (m : Mem S) : (Waitable W m).1 = 0 ∨ (Waitable W m).1 = -1 := by
  unfold Waitable; dsimp only; repeat' split
  all_goals simp
theorem left_eq (W : World S) (d ns : Int) (m : Mem S) : (if d ≠ 0 then timeLeft W d m else (ns, m)) = left W d ns m := by
  obtain ⟨int, seconds⟩ := W
  unfold left timeLeft
  by_cases h : d = 0
  · simp [h]
  · dsimp only
    rw [if_pos h, if_neg h]
    by_cases c : (int (.deadlineGet d) m).1 > 0
    · rw [if_pos c, if_neg (by omega)]
    · rw [if_neg c, if_pos (by omega)]
theorem waitLoop_step (W : World S) (d : Int) (n : Nat) (ns : Int) (m : Mem S) : waitLoop W d (n + 1) ns m =
    (let a := W.int (.waitTimed ns 1) m
     if a.1 ≠ 0 then some (1, a.2)
     else
      let b := left W d ns a.2
      if b.1 ≠ 0 then
        let r := W.int .pendingCalls b.2
        if r.1 < 0 then some (-1, r.2) else waitLoop W d n b.1 r.2
      else some (0, b.2)) := by
  rw [waitLoop]
  simp only [← left_eq]
theorem waited_of (W : World S) (d : Int) (n : Nat) (ns : Int) (m : Mem S) (q : Int × Mem S) (h : waitLoop W d n ns m = some q) : Waited W d ns m q := by
  induction n generalizing ns m with
  | zero => cases h
  | succ n ih =>
    rw [waitLoop_step] at h
    dsimp only at h
    by_cases a : (W.int (.waitTimed ns 1) m).1 = 0
    · have e : W.int (.waitTimed ns 1) m = (0, (W.int (.waitTimed ns 1) m).2) := Prod.ext a rfl
      rw [if_neg (fun h => h a)] at h
      by_cases b : (left W d ns (W.int (.waitTimed ns 1) m).2).1 = 0
      · rw [if_neg (fun h => h b)] at h
        cases h; exact .over e b
      · rw [if_pos b] at h
        by_cases c : (W.int .pendingCalls (left W d ns (W.int (.waitTimed ns 1) m).2).2).1 < 0
        · rw [if_pos c] at h; cases h; exact .raised e rfl b rfl c
        · rw [if_neg c] at h; exact .again e rfl b rfl (by omega) (ih _ _ h)
    · rw [if_pos a] at h; cases h; exact .set a
theorem of_waited (W : World S) (d ns : Int) (m : Mem S) (q : Int × Mem S) (h : Waited W d ns m q) : ∃ n, waitLoop W d n ns m = some q := by
  induction h with
  | set a => exact ⟨1, by rw [waitLoop_step]; dsimp only; rw [if_pos a]⟩
  | over e b => exact ⟨1, by rw [waitLoop_step]; dsimp only; rw [e, if_neg (by simp), if_neg (fun h => h b)]⟩
  | raised e f b g c => subst f g; exact ⟨1, by rw [waitLoop_step]; dsimp only; rw [e, if_neg (by simp), if_pos b, if_pos c]⟩
  | again e f b g c _ ih =>
    subst f g; obtain ⟨n, ih⟩ := ih
    exact ⟨n + 1, by rw [waitLoop_step]; dsimp only; rw [e, if_neg (by simp), if_pos b, if_neg (Int.not_lt.2 c)]; exact ih⟩
theorem waited_det (W : World S) (d ns : Int) (m : Mem S) (q q' : Int × Mem S) (h : Waited W d ns m q) (h' : Waited W d ns m q') : q = q' := by
  induction h with
  | set a => cases h' <;> simp_all
  | over e b => cases h' <;> simp_all
  | raised e f b g c => subst f g; cases h' <;> simp_all <;> omega
  | again e f b g c _ ih =>
    subst f g
    cases h' with
    | set a => simp_all
    | over e' b' => simp_all
    | raised e' f' b' g' c' => subst f' g'; rw [e] at e'; cases e'; omega
    | again e' f' b' g' c' h' => subst f' g'; rw [e] at e'; cases e'; exact ih h'
theorem join_law (W : World S) (ns : Int) (m : Mem S) (r : Int × Mem S) : (∃ n, join W n ns m = some r) ↔ JoinSays W ns m r := by
  unfold join JoinSays
  simp only [started_eq, waitable_eq, once_eq, show joinThread W = Joined W from funext (joined_eq W)]
  rcases started_cases W m with h | h
  · simp only [h, show ¬ (0 : Int) < 0 by decide, if_false, show ¬ (0 : Int) = -1 by decide]
    rcases waitable_cases W (Started W m).2 with h | h
    · simp only [h, show ¬ (0 : Int) < 0 by decide, if_false, show ¬ (0 : Int) = -1 by decide]
      rw [show (if ns ≠ -1 then W.int (.deadlineInit ns) (Waitable W (Started W m).2).2 else (0, (Waitable W (Started W m).2).2)) = (if ns = -1 then (0, (Waitable W (Started W m).2).2) else W.int (.deadlineInit ns) (Waitable W (Started W m).2).2) by split <;> simp_all]
      generalize (if ns = -1 then _ else _ : Int × Mem S) = d
      have e : ∀ q : Int × Mem S, (if q.1 ≠ 1 then some (q.1, q.2) else (if (Once W (Joined W) q.2).1 = -1 then some (-1, (Once W (Joined W) q.2).2) else some (0, (Once W (Joined W) q.2).2))) = some (if q.1 = 1 then Once W (Joined W) q.2 else q) := by
        intro q
        by_cases c : q.1 = 1
        · rw [if_neg (fun h => h c), if_pos c]
          rcases once_cases W (Joined W) q.2 with h | h
          · rw [h, if_neg (by decide)]; exact congrArg some (Prod.ext h.symm rfl)
          · rw [h, if_pos rfl]; exact congrArg some (Prod.ext h.symm rfl)
        · rw [if_pos c, if_neg c]
      constructor
      · rintro ⟨n, h⟩
        cases w : waitLoop W d.1 n ns d.2 with
        | none => rw [w] at h; cases h
        | some q => rw [w] at h; exact ⟨q, waited_of W _ _ _ _ _ w, (Option.some.inj ((e q).symm.trans h)).symm⟩
      · rintro ⟨q, h, rfl⟩
        obtain ⟨n, h⟩ := of_waited W _ _ _ _ h
        exact ⟨n, by rw [h]; exact e q⟩
    · simp only [h, show (-1 : Int) < 0 by decide, if_true, Option.some.injEq, exists_const]
      constructor
      · rintro rfl; exact Prod.ext h.symm rfl
      · rintro rfl; exact Prod.ext h.symm rfl
  · simp only [h, show (-1 : Int) < 0 by decide, if_true, Option.some.injEq, exists_const]
    constructor
    · rintro rfl; exact Prod.ext h.symm rfl
    · rintro rfl; exact Prod.ext h.symm rfl
theorem joins_det (W : World S) (ns : Int) (m : Mem S) (r r' : Int × Mem S) (h : JoinSays W ns m r) (h' : JoinSays W ns m r') : r = r' := by
  unfold JoinSays at h h'
  dsimp only at h h'
  split at h
  · rename_i c; rw [if_pos c] at h'; exact h.trans h'.symm
  · rename_i c; rw [if_neg c] at h'
    split at h
    · rename_i c; rw [if_pos c] at h'; exact h.trans h'.symm
    · rename_i c; rw [if_neg c] at h'
      obtain ⟨q, a, h⟩ := h; obtain ⟨q', a', h'⟩ := h'
      cases waited_det W _ _ _ _ _ a a'
      exact h.trans h'.symm
theorem objJoin_law (W : World S) (args : List (Option Nat)) (m : Mem S) (r : Res × Mem S) : (∃ n, objJoin W n args m = some r) ↔ JoinMethodSays W args m r := by
  have go : ∀ (ns : Int) (m : Mem S), (∃ n, (match join W n ns m with | none => none | some (r, m) => if r < 0 then some (Res.null, m) else some (Res.none, m)) = some r) ↔ ∃ q, JoinSays W ns m q ∧ r = (if q.1 < 0 then .null else .none, q.2) := by
    intro ns m
    constructor
    · rintro ⟨n, h⟩
      cases j : join W n ns m with
      | none => rw [j] at h; cases h
      | some q =>
        rw [j] at h; refine ⟨q, (join_law W ns m q).1 ⟨n, j⟩, ?_⟩
        dsimp only at h
        split at h <;> rename_i c <;> cases h <;> simp [c]
    · rintro ⟨q, h, rfl⟩
      obtain ⟨n, h⟩ := (join_law W ns m q).2 h
      refine ⟨n, ?_⟩
      rw [h]; dsimp only; split <;> rfl
  unfold objJoin JoinMethodSays timeout
  match args with
  | [] => exact go _ _
  | [none] => exact go _ _
  | [some o] =>
    by_cases c : (W.seconds o m).1.1 < 0
    · simp only [List.length_cons, List.length_nil, show ¬ (0 + 1 > 1) by decide, if_false, c, if_true]
      simp [eq_comm]
    · simp only [List.length_cons, List.length_nil, show ¬ (0 + 1 > 1) by decide, if_false, c]
      exact go _ _
  | a :: b :: l =>
    have c : (a :: b :: l).length > 1 := by simp
    simp only [c, if_true, Option.some.injEq, exists_const]
    exact eq_comm
theorem methods_det (W : World S) (args : List (Option Nat)) (m : Mem S) (r r' : Res × Mem S) (h : JoinMethodSays W args m r) (h' : JoinMethodSays W args m r') : r = r' := by
  unfold JoinMethodSays at h h'
  split at h
  · rename_i e; rw [e] at h'; exact h.trans h'.symm
  · rename_i e; rw [e] at h'
    obtain ⟨q, a, h⟩ := h; obtain ⟨q', a', h'⟩ := h'
    cases joins_det W _ _ _ _ a a'
    exact h.trans h'.symm
theorem law : Law (fns : Fns S) where
  getState _ _ := rfl
  setState _ _ _ := rfl
  getIdent _ _ := rfl
  getOs _ _ := rfl
  add _ _ _ := rfl
  clear := clear_eq
  remove := remove_eq
  new := new_eq
  incref _ := rfl
  detach := detach_eq
  decref := decref_eq
  fork := fork_eq
  joinThread := joined_eq
  started := started_eq
  join := join_law
  setDoneOnce := ended_eq
  setDone := setDone_eq
  objNew W me m := by
    show Thn.objNew W me m = _
    unfold Thn.objNew
    simp only [new_eq, decref_eq]
    cases (New W me m).1 <;> simp
  objDealloc W me m := by
    show Thn.objDealloc W me m = _
    unfold Thn.objDealloc; simp only [decref_eq]; rfl
  objRepr _ _ := rfl
  objIdent _ _ := rfl
  objJoin := objJoin_law
  objIsDone W m := by
    show Thn.objIsDone W m = _
    unfold Thn.objIsDone
    simp only [once_eq, show Thn.joinThread W = Joined W from funext (joined_eq W)]
    cases m.h.exiting with
    | false => rfl
    | true => rcases once_cases W (Joined W) m with h | h <;> rw [h] <;> rfl
  objSetDone W m := by
    show Thn.objSetDone W m = _
    unfold Thn.objSetDone; simp only [setDone_eq]
    generalize (if (Started W m).1 < 0 then Started W m else Once W (Ended W) (Started W m).2) = a
    split <;> rfl

end PyLean.CoreLibs.Thn
