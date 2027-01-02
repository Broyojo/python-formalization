import PyLean.CoreLibs.Lkc.Threads

/-! The places of Threads.lean, one after the other in a world, are the functions of the model: _PyMutex_LockTimed() and _PyMutex_TryUnlock(). -/

namespace PyLean.CoreLibs.Lkc
open PyLean.CoreLibs.Loop
variable {S : Type} (W : World S)

/-- The place p comes to where a turn of the loop ends: to the next turn, or to the result. -/
def Lands (l : L) (p : Pc) (m : M S) : (Bits × Int × M S) ⊕ Int × M S → Prop
  | .inl (v, t, k) => Goes W p m (enter v { l with t := t }) k
  | .inr (x, k) => Goes W p m (.done x) k
theorem lands_step {l : L} {p : Pc} {m : M S} {r : (Bits × Int × M S) ⊕ Int × M S} (h : p.ends = none)
    (g : Lands W l (p.resume (W.ask p.op m).1 (W.ask p.op m).2.bits).1 { (W.ask p.op m).2 with bits := (p.resume (W.ask p.op m).1 (W.ask p.op m).2.bits).2 } r) : Lands W l p m r := by
  rcases r with ⟨v, t, k⟩ | ⟨x, k⟩ <;> exact goes_step W h g
/-- The same for an operation that does not change the word -/
theorem lands_step' {l : L} {p : Pc} {m : M S} {r : (Bits × Int × M S) ⊕ Int × M S} (h : p.ends = none) (hb : ∀ a b, (p.resume a b).2 = b)
    (g : Lands W l (p.resume (W.ask p.op m).1 (W.ask p.op m).2.bits).1 (W.ask p.op m).2 r) : Lands W l p m r :=
  lands_step W h (by rw [hb]; exact g)
theorem goes_step' {p q : Pc} {m k : M S} (h : p.ends = none) (hb : ∀ a b, (p.resume a b).2 = b) (g : Goes W (p.resume (W.ask p.op m).1 (W.ask p.op m).2.bits).1 (W.ask p.op m).2 q k) : Goes W p m q k :=
  goes_step W h (by rw [hb]; exact g)
theorem lands_next (l : L) (m : M S) : Lands W l (after l) m (lockNext W l.e l.t m) := by
  unfold after lockNext
  by_cases h : 0 < l.t
  · simp only [h, if_true, gt_iff_lt]
    apply lands_step W rfl
    apply lands_step W rfl
    exact goes_refl W _ _
  · simp only [h, if_false, gt_iff_lt]
    apply lands_step W rfl
    exact goes_refl W _ _
theorem lands_park (l : L) (m : M S) : Lands W l (.park l) m (lockParked W l.fl l.e l.t (W.ask (.park 3 l.t (some l.f) l.fl.detach) m).1 (W.ask (.park 3 l.t (some l.f) l.fl.detach) m).2) := by
  apply lands_step' W rfl (fun _ _ => rfl)
  simp only [Pc.op, Pc.resume, lockParked, PARK_OK, PARK_INTR, PARK_TIMEOUT, ACQUIRED, INTR, FAILURE]
  by_cases a : (W.ask (.park 3 l.t (some l.f) l.fl.detach) m).1.r = 0
  · simp only [a, if_true]
    by_cases b : (W.ask (.park 3 l.t (some l.f) l.fl.detach) m).1.a = 0
    · simp only [b, ne_eq, not_true_eq_false, if_false]; exact lands_next W l _
    · simp only [b, ne_eq, not_false_eq_true, if_true]; exact goes_refl W _ _
  · simp only [a, if_false]
    by_cases b : (W.ask (.park 3 l.t (some l.f) l.fl.detach) m).1.r = -3 ∧ l.fl.signals = true
    · simp only [b, and_self, if_true]
      apply lands_step' W rfl (fun _ _ => rfl)
      simp only [Pc.op, Pc.resume]
      by_cases d : (W.ask .pendingCalls (W.ask (.park 3 l.t (some l.f) l.fl.detach) m).2).1.r < 0
      · simp only [d, if_true]; exact goes_refl W _ _
      · simp only [d, if_false]; exact lands_next W l _
    · simp only [b, if_false]
      by_cases c : (W.ask (.park 3 l.t (some l.f) l.fl.detach) m).1.r = -3 ∧ l.fl.failIntr = true
      · simp only [c, and_self, if_true]; exact goes_refl W _ _
      · simp only [c, if_false]
        by_cases d : (W.ask (.park 3 l.t (some l.f) l.fl.detach) m).1.r = -2
        · simp only [d, if_true]; exact goes_refl W _ _
        · simp only [d, if_false]; exact lands_next W l _
theorem lands_toPark (l : L) (w : Bool) (m : M S) : Lands W l (toPark ⟨true, w⟩ l) m
    (let (ok, v, newv, m) : Bool × Bits × Bits × M S := if !(⟨true, w⟩ : Bits).parked then (let newv : Bits := ⟨true, true⟩; let (got, v, m) := casBits W ⟨true, w⟩ newv m; (got, v, newv, m)) else (true, ⟨true, w⟩, ⟨true, w⟩, m)
     if !ok then .inl (v, l.t, m) else lockParked W l.fl l.e l.t (W.ask (.park newv.word l.t (some l.f) l.fl.detach) m).1 (W.ask (.park newv.word l.t (some l.f) l.fl.detach) m).2) := by
  cases w
  · show Lands W l (.mark ⟨true, false⟩ l) m _
    apply lands_step W rfl
    simp only [Pc.op, Pc.resume, casBits, World.act, Bits.word, Bool.not_false, if_true, Bool.false_eq_true, if_false, Nat.add_zero, Nat.reduceAdd]
    by_cases h : (W.ask (.cas 1 3) m).2.bits = ⟨true, false⟩
    · simp only [h, if_true, Bool.not_true, Bool.false_eq_true, if_false, Nat.reduceAdd]; exact lands_park W l _
    · simp only [h, if_false, Bool.not_false, if_true]; exact goes_refl W _ _
  · show Lands W l (.park l) m _
    exact lands_park W l _
theorem lands_turn (l : L) (v : Bits) (m : M S) : Lands W l (enter v l) m (lockTurn W l.fl l.e l.f (v, l.t, m)) := by
  obtain ⟨k, w⟩ := v
  cases k
  · unfold enter lockTurn
    simp only [Bool.not_false, if_true]
    apply lands_step W rfl
    simp only [Pc.op, Pc.resume, casBits, World.act]
    by_cases h : (W.ask (.cas (Bits.word ⟨false, w⟩) (Bits.word ⟨true, w⟩)) m).2.bits = ⟨false, w⟩
    · simp only [h, if_true]; exact goes_refl W _ _
    · simp only [h, if_false]; exact goes_refl W _ _
  · unfold enter lockTurn
    simp only [Bool.not_true, Bool.true_eq_false, Bool.false_eq_true, if_false]
    by_cases h : l.t = 0
    · simp only [h, if_true]; exact goes_refl W _ _
    · simp only [h, if_false]
      by_cases y : l.fl.python = true
      · simp only [y, if_true]
        apply lands_step' W rfl (fun _ _ => rfl)
        by_cases z : (W.ask .finalizing m).1.r = 0
        · simp only [Pc.op, Pc.resume, z, ne_eq, not_true_eq_false, decide_false, if_false, Bool.false_eq_true]
          exact lands_toPark W l w _
        · simp only [Pc.op, Pc.resume, z, ne_eq, not_false_eq_true, decide_true, if_true]
          apply lands_step' W rfl (fun _ _ => rfl)
          exact goes_refl W _ _
      · simp only [y, if_false, Bool.false_eq_true]
        exact lands_toPark W l w m
theorem goes_loop (l : L) (n : Nat) (v : Bits) (t : Int) (m : M S) (r : Int × M S) (h : turns (lockTurn W l.fl l.e l.f) n (v, t, m) = some r) : Goes W (enter v { l with t := t }) m (.done r.1) r.2 := by
  induction n generalizing v t m with
  | zero => simp [turns] at h
  | succ n ih =>
    have g := lands_turn W { l with t := t } v m
    unfold turns at h
    dsimp only at g
    cases e : lockTurn W l.fl l.e l.f (v, t, m) with
    | inl q => obtain ⟨v', t', m'⟩ := q; rw [e] at h g; exact goes_trans W g (ih v' t' m' h)
    | inr q => rw [e] at h g; injection h with h; subst h; exact g
/-- What _PyMutex_LockTimed() of the model gives is where its places lead. -/
theorem lock_places (n : Nat) (t : Int) (fl : Flags) (m : M S) (r : Int × M S) (h : lockTimed W n t fl m = some r) : Goes W (.load0 { t := t, fl := fl }) m (.done r.1) r.2 := by
  have tail (v : Bits) (m : M S) (h : (if t = 0 then some (FAILURE, m) else turns (lockTurn W fl (if t > 0 then addTime (W.ask .clock m).1.r t else 0) (wrap ((W.ask .clock m).1.r + 1000000))) n (v, t, (W.ask .clock m).2)) = some r) : Goes W (enter0 v { t := t, fl := fl }) m (.done r.1) r.2 := by
    unfold enter0
    split at h
    · simp only [*, if_true]; injection h with h; subst h; exact goes_refl W _ _
    · simp only [*, if_false]
      apply goes_step' W rfl (fun _ _ => rfl)
      exact goes_loop W { t := t, fl := fl, e := if t > 0 then addTime (W.ask .clock m).1.r t else 0, f := wrap ((W.ask .clock m).1.r + 1000000) } n v t _ r h
  apply goes_step' W rfl (fun _ _ => rfl)
  unfold lockTimed lockSeen at h
  simp only [loadBits, World.act] at h
  simp only [Pc.op, Pc.resume]
  by_cases k : (W.ask .load m).2.bits.locked = false
  · simp only [k, Bool.not_false, if_true] at h ⊢
    apply goes_step W rfl
    simp only [Pc.op, Pc.resume]
    simp only [casBits, World.act] at h
    by_cases z : (W.ask (.cas (W.ask .load m).2.bits.word (Bits.word ⟨true, (W.ask .load m).2.bits.parked⟩)) (W.ask .load m).2).2.bits = (W.ask .load m).2.bits
    · simp only [z, if_true] at h ⊢; injection h with h; subst h; exact goes_refl W _ _
    · simp only [z, if_false, Bool.false_eq_true] at h ⊢; exact tail _ _ h
  · have k' : (W.ask .load m).2.bits.locked = true := by simpa using k
    simp only [k', Bool.not_true, Bool.false_eq_true, if_false, Bool.true_eq_false] at h ⊢
    exact tail _ _ h

def LandsU (p : Pc) (m : M S) : (Bits × M S) ⊕ Int × M S → Prop
  | .inl (v, k) => Goes W p m (enterU v) k
  | .inr (x, k) => Goes W p m (.freed x) k
theorem landsU_turn (v : Bits) (m : M S) : LandsU W (enterU v) m (unlockTurn W (v, m)) := by
  obtain ⟨a, b⟩ := v
  cases a
  · exact goes_refl W _ _
  · cases b
    · by_cases h : (W.ask (.cas 1 0) m).2.bits = ⟨true, false⟩
      · have : unlockTurn W (⟨true, false⟩, m) = .inr (0, { (W.ask (.cas 1 0) m).2 with bits := ⟨false, false⟩ }) := by simp [unlockTurn, casBits, World.act, Bits.word, h]
        rw [this]
        apply goes_step W rfl
        have e : (Pc.ucas ⟨true, false⟩).op = .cas 1 0 := rfl
        show Goes W ((Pc.ucas ⟨true, false⟩).resume (W.ask (.cas 1 0) m).1 (W.ask (.cas 1 0) m).2.bits).1 { (W.ask (.cas 1 0) m).2 with bits := ((Pc.ucas ⟨true, false⟩).resume (W.ask (.cas 1 0) m).1 (W.ask (.cas 1 0) m).2.bits).2 } _ _
        simp only [Pc.resume, h, if_true]; exact goes_refl W _ _
      · have : unlockTurn W (⟨true, false⟩, m) = .inl ((W.ask (.cas 1 0) m).2.bits, (W.ask (.cas 1 0) m).2) := by simp [unlockTurn, casBits, World.act, Bits.word, h]
        rw [this]
        apply goes_step W rfl
        show Goes W ((Pc.ucas ⟨true, false⟩).resume (W.ask (.cas 1 0) m).1 (W.ask (.cas 1 0) m).2.bits).1 { (W.ask (.cas 1 0) m).2 with bits := ((Pc.ucas ⟨true, false⟩).resume (W.ask (.cas 1 0) m).1 (W.ask (.cas 1 0) m).2.bits).2 } _ _
        simp only [Pc.resume, h, if_false]; exact goes_refl W _ _
    · show Goes W .upark m (.freed 0) (unparkOne W m)
      apply goes_step W rfl
      unfold unparkOne mutexUnpark
      by_cases h : (W.ask .unpark m).1.r = 0
      · simp only [Pc.op, Pc.resume, h, if_true, ne_eq, not_true_eq_false, if_false]
        apply goes_step W rfl
        apply goes_step W rfl
        exact goes_refl W _ _
      · simp only [Pc.op, Pc.resume, h, if_false, ne_eq, not_false_eq_true, if_true]
        apply goes_step W rfl
        apply goes_step W rfl
        apply goes_step W rfl
        exact goes_refl W _ _
theorem goes_unlock (n : Nat) (v : Bits) (m : M S) (r : Int × M S) (h : turns (unlockTurn W) n (v, m) = some r) : Goes W (enterU v) m (.freed r.1) r.2 := by
  induction n generalizing v m with
  | zero => simp [turns] at h
  | succ n ih =>
    have g := landsU_turn W v m
    unfold turns at h
    cases e : unlockTurn W (v, m) with
    | inl q => obtain ⟨v', m'⟩ := q; rw [e] at h g; exact goes_trans W g (ih v' m' h)
    | inr q => rw [e] at h g; injection h with h; subst h; exact g
/-- The same for _PyMutex_TryUnlock() -/
theorem unlock_places (n : Nat) (m : M S) (r : Int × M S) (h : tryUnlock W n m = some r) : Goes W .uload m (.freed r.1) r.2 := by
  apply goes_step W rfl
  exact goes_unlock W n _ _ r h
/-- The places have one end at most. -/
theorem goes_one {p q r : Pc} {m k j : M S} (x : Goes W p m q k) (y : Goes W p m r j) (hq : q.ends.isSome) (hr : r.ends.isSome) : q = r ∧ k = j := by
  obtain ⟨a, x⟩ := x; obtain ⟨b, y⟩ := y
  have u : steps W (a + b) p m = (q, k) := by rw [steps_add, x]; exact steps_end W _ _ _ hq
  have v : steps W (b + a) p m = (r, j) := by rw [steps_add, y]; exact steps_end W _ _ _ hr
  rw [Nat.add_comm, v] at u
  injection u with u1 u2; exact ⟨u1.symm, u2.symm⟩

end PyLean.CoreLibs.Lkc
