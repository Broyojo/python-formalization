import PyLean.AsyncioLocks.LockInv

/-!
The lock instance of the generic step lemma: programs that only use `Lock` operations (on
existing locks), `sleep(0)` and `Task.cancel` keep `WF ∧ Shape ∧ LockInv` under every
scheduling choice.
-/

namespace PyLean.AsyncioLocks

/-- Operations of a lock-only program. `l < nL` is a type invariant: a program can only name
a lock object that exists. -/
def LockOp (nL : Nat) : Op → Prop
  | .lAcq l | .lRel l | .lLocked l | .lEnter l | .lExit l => l < nL
  | .sleep0 | .cancel _ => True
  | _ => False

def LockFrame (nL : Nat) : Frame → Prop
  | .start | .sleep0 | .finished => True
  | .lockAcq l _ .op => l < nL
  | .lockAcq l _ .enter => l < nL
  | _ => False

abbrev Good (I : World → Prop) (A : Op → Prop) (F : Frame → Prop) (T : Nat)
    (p : World × Except Exc Susp) : Prop :=
  Run T p.1 ∧ Shape A F p.1 ∧ I p.1 ∧ SuspOK F p.1 p.2

variable {I : World → Prop} {A : Op → Prop} {F : Frame → Prop}

theorem bind_ret_good {α} {T : Nat} (m : M α) (g : α → Val) (w : World)
    (h : Run T (m w).1 ∧ Shape A F (m w).1 ∧ I (m w).1) :
    Good I A F T ((m >>= fun a => pure (Susp.ret (g a))) w) := by
  simp only [M.bind_run]
  rcases e : m w with ⟨w', r⟩
  rw [e] at h
  cases r
  · exact ⟨h.1, h.2.1, h.2.2, trivial⟩
  · exact ⟨h.1, h.2.1, h.2.2, trivial⟩

theorem Run.locks {T : Nat} {w : World} (h : Run T w) (X : List LockSt) :
    Run T { w with locks := X } :=
  h.congr rfl (fun _ => ⟨rfl, rfl⟩) (fun _ => ⟨rfl, rfl, rfl⟩) rfl

theorem Run.wakeW {T : Nat} {w : World} (h : Run T w) (l : Nat)
    (hl : ∀ f ∈ (w.lock l).waiters, f < w.futs.length) : Run T (AsyncioLocks.wakeW w l) := by
  unfold AsyncioLocks.wakeW
  cases hw : (w.lock l).waiters with
  | nil => exact h
  | cons f r =>
    simp only []
    split
    · rename_i hp; exact h.resolve f hp (hl f (by rw [hw]; simp)) _ (by simp)
    · exact h

theorem relW_lock (w : World) (l : Nat) (hL : l < w.locks.length) :
    (relW w l).lock l = { (w.lock l) with locked := false, relOk := (w.lock l).relOk + 1 } := by
  unfold relW; rw [lock_upd w l l _ hL, if_pos rfl]

theorem release_good {nL T : Nat} {w : World} {l : Nat} (hl : l < nL) (h : Run T w)
    (hs : Shape A F w) (hi : LockInv nL w) :
    Run T (lockRelease l w).1 ∧ Shape A F (lockRelease l w).1 ∧ LockInv nL (lockRelease l w).1 := by
  have hL : l < w.locks.length := hi.1 ▸ hl
  have hok := hi.2 l hl
  refine ⟨?_, ?_, lockRelease_inv hi hl⟩
  · rw [lockRelease_run l w (fun f hf => (hok.own f hf).1) hL]
    split
    · refine (h.locks _).wakeW l (fun f hf => ?_)
      have hf' : f ∈ ((relW w l).lock l).waiters := hf
      rw [relW_lock w l hL] at hf'; exact (hok.own f hf').1
    · exact h
  · rw [lockRelease_run l w (fun f hf => (hok.own f hf).1) hL]
    split
    · exact hs.same (by rw [wakeW_tasks]; rfl)
    · exact hs

theorem lockAcqOp_run (l : Nat) (k : LKont) (v : Val) (w : World) :
    lockAcqOp l k v w = if (!(w.lock l).locked && allCanc w (w.lock l).waiters) = true
      then (acqFastW w l, .ok (.ret v))
      else (acqSlowW w l, .ok (.wait w.futs.length (.lockAcq l w.futs.length k))) := by
  unfold lockAcqOp
  simp only [M.bind_run, lockAcquire0_run]
  by_cases hc : (!(w.lock l).locked && allCanc w (w.lock l).waiters) = true
  · simp only [hc, ite_true]; rfl
  · simp only [hc, Bool.false_eq_true, ite_false]; rfl

theorem acqSlowW_fut (w : World) (l g : Nat) : (acqSlowW w l).fut g =
    if g < w.futs.length then w.fut g else if g = w.futs.length then { owner := .lock l } else default :=
  fut_append w _ g

theorem lockAcqOp_good {nL T : Nat} {w : World} {l : Nat} {k : LKont} (v : Val) (hl : l < nL)
    (hF : F (.lockAcq l w.futs.length k)) (h : Run T w) (hs : Shape A F w) (hi : LockInv nL w) :
    Good (LockInv nL) A F T (lockAcqOp l k v w) := by
  have hI := acquire0_inv hi hl
  rw [lockAcquire0_run] at hI
  rw [lockAcqOp_run]
  split
  · rename_i hc
    rw [if_pos hc] at hI
    exact ⟨h.locks _, hs.same rfl, hI, trivial⟩
  · rename_i hc
    rw [if_neg hc] at hI
    refine ⟨(h.ofNewFut (.lock l)).locks _, hs.same rfl, hI, hF, rfl, ?_, ?_⟩
    · rw [acqSlowW_fut, if_neg (Nat.lt_irrefl _), if_pos rfl]
    · rw [acqSlowW_fut, if_neg (Nat.lt_irrefl _), if_pos rfl]

theorem lockOpOK (nL : Nat) : OpOK (LockInv nL) (LockOp nL) (LockFrame nL) := by
  intro T op w hA h hs hi
  cases op with
  | lAcq l => exact lockAcqOp_good (.bool true) hA hA h hs hi
  | lEnter l => exact lockAcqOp_good .none hA hA h hs hi
  | lRel l => exact bind_ret_good (lockRelease l) (fun _ => .none) w (release_good hA h hs hi)
  | lExit l => exact bind_ret_good (lockRelease l) (fun _ => .none) w (release_good hA h hs hi)
  | lLocked l => exact bind_ret_good (getL l) (fun s => .bool s.locked) w ⟨h, hs, hi⟩
  | sleep0 => exact ⟨h, hs, hi, trivial⟩
  | cancel j =>
    exact bind_ret_good (taskCancel j) (fun b => .bool b) w
      (taskCancel_good (Robust.lockInv nL) j h hs hi)
  | _ => exact absurd hA id

/-- Where `Lock.acquire`'s resumption leaves the world. -/
theorem lockAcquireResume_out {nL : Nat} {w : World} (hi : LockInv nL w) {l f : Nat} (hl : l < nL)
    (exc : Option Exc) (hexc : exc = none ∨ exc = some .cancelled) (hd : (w.fut f).st ≠ .pending) :
    (lockAcquireResume l f exc w).1 = w ∨
    (lockAcquireResume l f exc w).1 = acqFastW (eraseW w l f) l ∨
    (lockAcquireResume l f exc w).1 = eraseW w l f ∨
    (lockAcquireResume l f exc w).1 = wakeW (eraseW w l f) l := by
  have hL : l < w.locks.length := hi.1 ▸ hl
  have hok := hi.2 l hl
  by_cases hm : f ∈ (w.lock l).waiters
  · rcases awaitResume_cases f exc w hexc hd with ⟨rfl, v, _, hr⟩ | ⟨_, hr⟩
    · exact .inr (.inl (lockAcquireResume_ok l f v w hr hm))
    · rw [lockAcquireResume_cancel l f exc w hr hm (fun g hg => by
        rw [eraseW_lock w l f hL] at hg; exact (hok.own g (List.mem_of_mem_erase hg)).1)]
      split
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inr (.inr rfl))
  · rcases awaitResume_cases f exc w hexc hd with ⟨_, _, _, hr⟩ | ⟨_, hr⟩
    · exact .inl (lockAcquireResume_notmem l f exc w _ hr hm)
    · exact .inl (lockAcquireResume_notmem l f exc w _ hr hm)

theorem resume_good {nL T : Nat} {w : World} {l f : Nat} (hl : l < nL) (exc : Option Exc)
    (hexc : exc = none ∨ exc = some .cancelled) (hd : (w.fut f).st ≠ .pending) (h : Run T w)
    (hs : Shape A F w) (hi : LockInv nL w) :
    Run T (lockAcquireResume l f exc w).1 ∧ Shape A F (lockAcquireResume l f exc w).1 ∧
      LockInv nL (lockAcquireResume l f exc w).1 := by
  have hL : l < w.locks.length := hi.1 ▸ hl
  have hok := hi.2 l hl
  refine ⟨?_, ?_, acquireResume_inv hi hl exc hexc hd⟩
  · rcases lockAcquireResume_out hi hl exc hexc hd with e | e | e | e <;> rw [e]
    · exact h
    · exact (h.locks _).locks _
    · exact h.locks _
    · refine (h.locks _).wakeW l (fun g hg => ?_)
      have hg' : g ∈ ((eraseW w l f).lock l).waiters := hg
      rw [eraseW_lock w l f hL] at hg'; exact (hok.own g (List.mem_of_mem_erase hg')).1
  · rcases lockAcquireResume_out hi hl exc hexc hd with e | e | e | e <;> rw [e]
    · exact hs
    · exact hs.same rfl
    · exact hs.same rfl
    · exact hs.same (by rw [wakeW_tasks]; rfl)

theorem lockFrameOK (nL : Nat) : FrameOK (LockInv nL) (LockOp nL) (LockFrame nL) := by
  intro T fr exc w hF hne hexc hd h hs hi
  match fr, hF with
  | .start, _ => exact absurd rfl hne
  | .sleep0, _ =>
    cases exc
    · exact ⟨h, hs, hi, trivial⟩
    · exact ⟨h, hs, hi, trivial⟩
  | .finished, _ => exact ⟨h, hs, hi, trivial⟩
  | .lockAcq l f .op, hl =>
    exact bind_ret_good (lockAcquireResume l f exc) (fun _ => .bool true) w
      (resume_good hl exc hexc (hd f rfl) h hs hi)
  | .lockAcq l f .enter, hl =>
    exact bind_ret_good (lockAcquireResume l f exc) (fun _ => .none) w
      (resume_good hl exc hexc (hd f rfl) h hs hi)

theorem lock_step (nL i : Nat) {w : World} (h : WF w) (hs : Shape (LockOp nL) (LockFrame nL) w)
    (hi : LockInv nL w) :
    WF (runAt i w) ∧ Shape (LockOp nL) (LockFrame nL) (runAt i w) ∧ LockInv nL (runAt i w) :=
  runAt_pres (Robust.lockInv nL) (lockOpOK nL) (lockFrameOK nL) trivial trivial i h hs hi

end PyLean.AsyncioLocks
