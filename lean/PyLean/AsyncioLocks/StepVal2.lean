import PyLean.AsyncioLocks.StepVal

/-!
# One step of `Queue.join`, `Lock.acquire`, `Event.wait` and the semaphores (`Lib/asyncio/locks.py`)

As in `StepVal.lean`: the whole world after a call, a start, or a resumption of the mirrored body.
A deque that does not hold the future of the coroutine (another task took it out by hand) makes
`remove` raise `ValueError`; that is stated too, for it takes the place of the outcome.
-/

namespace PyLean.AsyncioLocks

def setLW (w : World) (l : Nat) (x : LockSt) : World := { w with locks := w.locks.set l x }
def setEvW (w : World) (e : Nat) (x : EvSt) : World := { w with events := w.events.set e x }
def setSW (w : World) (s : Nat) (x : SemSt) : World := { w with sems := w.sems.set s x }

/-- The error of `deque.remove(x)` for an `x` that is not in the deque. -/
def notInDeque : Exc := .valueError "deque.remove(x): x not in deque"

/-- What a coroutine that returns `v` after its `await` gives. -/
def endsWith (r : Except Exc Val) (v : Val) : Except Exc Susp :=
  match r with
  | .ok _ => .ok (.ret v)
  | .error e => .error e

/-- `try: await fut finally: waiters.remove(fut)`, with the `remove` as `fin`. -/
theorem tryFin_run (f : Nat) (exc : Option Exc) (fin : M Unit) (w w' : World) (hf : fin w = (w', .ok ())) :
    finallyM (discard (awaitResume f exc)) fin w = (w', (awaited w f exc).map fun _ => ()) := by
  rw [finallyM_run, discard_run, awaitResume_awaited]
  cases awaited w f exc <;> (dsimp only; rw [hf]; rfl)

theorem tryFin_error (f : Nat) (exc : Option Exc) (fin : M Unit) (w w' : World) (e : Exc)
    (hf : fin w = (w', .error e)) :
    finallyM (discard (awaitResume f exc)) fin w = (w', .error e) := by
  rw [finallyM_run, discard_run, awaitResume_awaited]
  cases awaited w f exc <;> (dsimp only; rw [hf])

/-! ## `Event.wait` and `Queue.join` -/

/-- **`Event.wait`** (`locks.py:200-216`). Started: `True` at once, with nothing changed, exactly if
the event is set; else a fresh pending future at the end of `_waiters`, on which the coroutine
waits. Resumed: its future leaves `_waiters` for every outcome, nothing else changes, and the
result is `True`, or the exception goes on (also for an event that is set or was cleared again:
the flag is not looked at a second time). -/
def EventWaitSpec (start : Nat → M Susp) (resume : Nat → Nat → Option Exc → M Susp) : Prop :=
  ∀ (w : World) (e : Nat),
    ((w.event e).value = true → start e w = (w, .ok (.ret (.bool true)))) ∧
    ((w.event e).value = false → start e w =
      (setEvW (withFut w (.ev (.ev e))) e { w.event e with waiters := (w.event e).waiters ++ [w.futs.length] },
        .ok (.wait w.futs.length (.evWait (.ev e) w.futs.length)))) ∧
    ∀ (f : Nat) (exc : Option Exc),
      (f ∈ (w.event e).waiters → resume e f exc w =
        (setEvW w e { w.event e with waiters := (w.event e).waiters.erase f },
          endsWith (awaited w f exc) (.bool true))) ∧
      (f ∉ (w.event e).waiters → resume e f exc w = (w, .error notInDeque))

/-- **`Queue.join`** (`queues.py:240-250`). Started: `None` at once if no task is unfinished (or
`_finished` is set); else a fresh pending future at the end of the waiters of `_finished`, on which
the coroutine waits. Resumed: its future leaves those waiters for every outcome, nothing else
changes, and the result is `None`, or the exception goes on. The `task_done()` that brings the
count to 0 sets `_finished` and gives `True` to every one of those futures that is still pending,
in their order: so a `join()` waits for that event and for nothing else. -/
def JoinSpec (start : Nat → M Susp) (resume : Nat → Nat → Option Exc → M Susp) : Prop :=
  ∀ (w : World) (q : Nat), q < w.queues.length →
    ((w.queue q).unfinished ≤ 0 → start q w = (w, .ok (.ret .none))) ∧
    ((w.queue q).unfinished > 0 → (w.queue q).finished.value = true → start q w = (w, .ok (.ret .none))) ∧
    ((w.queue q).unfinished > 0 → (w.queue q).finished.value = false → start q w =
      (setQW (withFut w (.ev (.qfin q))) q { w.queue q with
          finished := { (w.queue q).finished with waiters := (w.queue q).finished.waiters ++ [w.futs.length] } },
        .ok (.wait w.futs.length (.evWait (.qfin q) w.futs.length)))) ∧
    (∀ (f : Nat) (exc : Option Exc),
      (f ∈ (w.queue q).finished.waiters → resume q f exc w =
        (setQW w q { w.queue q with
            finished := { (w.queue q).finished with waiters := (w.queue q).finished.waiters.erase f } },
          endsWith (awaited w f exc) .none)) ∧
      (f ∉ (w.queue q).finished.waiters → resume q f exc w = (w, .error notInDeque))) ∧
    ((w.queue q).unfinished = 1 → (w.queue q).finished.value = false → qTaskDone q w =
      (resolveL (.bool true) (setQW w q { w.queue q with
          unfinished := 0, finished := { (w.queue q).finished with value := true } })
        (w.queue q).finished.waiters, .ok ()))

theorem evWaitResume_run (r : EvRef) (f : Nat) (exc : Option Exc) (w : World) :
    (f ∈ (w.evr r).waiters → evWaitResume r f exc w =
      ((setEv r { w.evr r with waiters := (w.evr r).waiters.erase f } w).1, (awaited w f exc).map fun _ => ())) ∧
    (f ∉ (w.evr r).waiters → evWaitResume r f exc w = (w, .error notInDeque)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> unfold evWaitResume
  · refine tryFin_run f exc _ w _ ?_
    simp only [M.bind_run, getEv_run, dequeRemove, h, ite_true, rethrow_ok]
    cases r <;> rfl
  · refine tryFin_error f exc _ w _ _ ?_
    simp only [M.bind_run, getEv_run, dequeRemove, h, ite_false, rethrow_error]; rfl

theorem eventWait_spec : EventWaitSpec (fun e => opStart 0 (.eWait e))
    (fun e f exc => resumeFrame (.evWait (.ev e) f) exc) := by
  intro w e
  refine ⟨fun h => ?_, fun h => ?_, fun f exc => ⟨fun h => ?_, fun h => ?_⟩⟩
  · simp only [opStart, evWait0, M.bind_run, getEv_run, World.evr, h, ite_true, M.pure_run]
  · conv => lhs; simp only [opStart, evWait0, M.bind_run, getEv_run, World.evr, h, Bool.false_eq_true,
      ite_false, M.pure_run, newFut_run]
    rfl
  · have := (evWaitResume_run (.ev e) f exc w).1 h
    simp only [resumeFrame, M.bind_run, this]
    cases awaited w f exc <;> rfl
  · have := (evWaitResume_run (.ev e) f exc w).2 h
    simp only [resumeFrame, M.bind_run, this]

theorem join_spec : JoinSpec (fun q => opStart 0 (.qJoin q))
    (fun q f exc => resumeFrame (.evWait (.qfin q) f) exc) := by
  intro w q hl
  refine ⟨fun h => ?_, fun h h2 => ?_, fun h h2 => ?_, fun f exc => ⟨fun h => ?_, fun h => ?_⟩, fun h h2 => ?_⟩
  · have : ¬ (w.queue q).unfinished > 0 := by omega
    simp only [opStart, qJoinStart, M.bind_run, getQ_run, this, ite_false, M.pure_run]
  · simp only [opStart, qJoinStart, evWait0, M.bind_run, getQ_run, h, ite_true, getEv_run, World.evr, h2, M.pure_run]
  · conv => lhs; simp only [opStart, qJoinStart, evWait0, M.bind_run, getQ_run, h, ite_true, getEv_run,
      World.evr, h2, Bool.false_eq_true, ite_false, M.pure_run, newFut_run]
    rfl
  · have := (evWaitResume_run (.qfin q) f exc w).1 h
    simp only [resumeFrame, M.bind_run, this]
    cases awaited w f exc <;> rfl
  · have := (evWaitResume_run (.qfin q) f exc w).2 h
    simp only [resumeFrame, M.bind_run, this]
  · have h1 : ¬ (w.queue q).unfinished ≤ 0 := by omega
    have h3 : ((w.queue q).unfinished - 1 == 0) = true := by rw [h]; rfl
    simp only [qTaskDone, M.bind_run, getQ_run, h1, ite_false, M.pure_run, setQ_run', h3, ite_true]
    rw [evSetQ_eq, setQW_queue _ _ hl, setQW_setQW]
    dsimp only
    rw [h2, h]
    rfl

/-! ## `Lock.acquire` -/

/-- The first waiter of `L`, if it is still pending, gets `True`: `_wake_up_first()`. -/
def wakeHead (w : World) (L : List Nat) : World :=
  match L with
  | [] => w
  | g :: _ => if (w.fut g).st = .pending then resolveW w g (.result (.bool true)) else w

/-- **`Lock.acquire`** (`locks.py:90-125`). Started: the lock is taken at once, with `True`, exactly
if it is free and every waiter is cancelled; else a fresh pending future at the end of `_waiters`,
on which the coroutine waits. Resumed, its future leaves `_waiters` for every outcome, and then:
* woken: the lock is locked, and the result is `True`;
* with `CancelledError` (thrown in, or its future was cancelled): the exception goes on, and if the
  lock is free, the first of the waiters that stay gets `True` if it is still pending, so that the
  wake-up which this `acquire` had, or missed, is not lost; if the lock is held, nobody is woken;
* with any other exception: it goes on, and nobody is woken.
`acqOk` counts the acquisitions; it is not a field of the class. -/
def LockAcquireSpec (start : Nat → M Susp) (resume : Nat → Nat → Option Exc → M Susp) : Prop :=
  ∀ (w : World) (l : Nat), l < w.locks.length →
    (((w.lock l).locked = false ∧ ∀ g ∈ (w.lock l).waiters, (w.fut g).st = .cancelled) →
      start l w = (setLW w l { w.lock l with locked := true, acqOk := (w.lock l).acqOk + 1 },
        .ok (.ret (.bool true)))) ∧
    (¬ ((w.lock l).locked = false ∧ ∀ g ∈ (w.lock l).waiters, (w.fut g).st = .cancelled) →
      start l w =
        (setLW (withFut w (.lock l)) l { w.lock l with waiters := (w.lock l).waiters ++ [w.futs.length] },
          .ok (.wait w.futs.length (.lockAcq l w.futs.length .op)))) ∧
    ∀ (f : Nat) (exc : Option Exc),
      (f ∉ (w.lock l).waiters → resume l f exc w = (w, .error notInDeque)) ∧
      (f ∈ (w.lock l).waiters →
        let L := (w.lock l).waiters.erase f
        (∀ v, awaited w f exc = .ok v → resume l f exc w =
          (setLW w l { w.lock l with waiters := L, locked := true, acqOk := (w.lock l).acqOk + 1 },
            .ok (.ret (.bool true)))) ∧
        (awaited w f exc = .error .cancelled → resume l f exc w =
          (if (w.lock l).locked then setLW w l { w.lock l with waiters := L }
           else setLW (wakeHead w L) l { w.lock l with waiters := L }, .error .cancelled)) ∧
        (∀ e, e ≠ .cancelled → awaited w f exc = .error e → resume l f exc w =
          (setLW w l { w.lock l with waiters := L }, .error e)))

theorem lock_setLW (w : World) (l : Nat) (hl : l < w.locks.length) (x : LockSt) : (setLW w l x).lock l = x := by
  unfold setLW World.lock; rw [getD_set, if_pos ⟨rfl, hl⟩]

theorem lockWakeUpFirst_wakeHead (w : World) (l : Nat) (hl : l < w.locks.length) (x : LockSt) :
    lockWakeUpFirst l (setLW w l x) = (setLW (wakeHead w x.waiters) l x, .ok ()) := by
  unfold lockWakeUpFirst
  rw [M.bind_run, getL_run, lock_setLW w l hl]; dsimp only
  cases x.waiters with
  | nil => rfl
  | cons g r =>
    dsimp only [wakeHead]
    rw [M.bind_run, getFut_run]; dsimp only
    have e : (setLW w l x).fut g = w.fut g := rfl
    rw [e]
    by_cases hp : (w.fut g).st = .pending
    · rw [if_pos (by simp [hp]), if_pos hp, futSetResult_resolve g _ (setLW w l x) hp]; rfl
    · rw [if_neg (by simp [hp]), if_neg hp]; rfl

theorem lockAcquire_spec : LockAcquireSpec (fun l => opStart 0 (.lAcq l))
    (fun l f exc => resumeFrame (.lockAcq l f .op) exc) := by
  intro w l hl
  have hall : (!(w.lock l).locked && allCanc w (w.lock l).waiters) = true ↔
      ((w.lock l).locked = false ∧ ∀ g ∈ (w.lock l).waiters, (w.fut g).st = .cancelled) := by
    simp [allCanc, Fut.isCancelled]
  refine ⟨fun h => ?_, fun h => ?_, fun f exc => ⟨fun h => ?_, fun h => ?_⟩⟩
  · simp only [opStart, lockAcqOp, M.bind_run, lockAcquire0_run, if_pos (hall.2 h), M.pure_run]; rfl
  · simp only [opStart, lockAcqOp, M.bind_run, lockAcquire0_run, if_neg (fun c => h (hall.1 c)), M.pure_run]; rfl
  · have hf : (do let s ← getL l
                  let ws ← rethrow (dequeRemove s.waiters f)
                  setL l { s with waiters := ws } : M Unit) w = (w, .error notInDeque) := by
      simp only [M.bind_run, getL_run, dequeRemove, h, ite_false, rethrow_error]; rfl
    simp only [resumeFrame, lockAcquireResume, M.bind_run, capture_run, tryFin_error f exc _ w _ _ hf]
    rfl
  · have hf : (do let s ← getL l
                  let ws ← rethrow (dequeRemove s.waiters f)
                  setL l { s with waiters := ws } : M Unit) w =
        (setLW w l { w.lock l with waiters := (w.lock l).waiters.erase f }, .ok ()) := by
      simp only [M.bind_run, getL_run, dequeRemove, h, ite_true, rethrow_ok]; rfl
    refine ⟨fun v hv => ?_, fun hv => ?_, fun e hne hv => ?_⟩
    · simp only [resumeFrame, lockAcquireResume, M.bind_run, capture_run, tryFin_run f exc _ w _ hf, hv, Except.map]
      simp only [getL_run, lock_setLW w l hl, setL_run, M.pure_run]
      simp only [setLW, List.set_set]
    · simp only [resumeFrame, lockAcquireResume, M.bind_run, capture_run, tryFin_run f exc _ w _ hf, hv, Except.map]
      simp only [getL_run, lock_setLW w l hl]
      by_cases hk : (w.lock l).locked = true
      · simp only [hk, Bool.not_true, Bool.false_eq_true, ite_false, ite_true, M.throw_run, M.bind_run, M.pure_run]
      · have hk' : (w.lock l).locked = false := by simpa using hk
        simp only [hk', Bool.not_false, ite_true, M.bind_run]
        have := lockWakeUpFirst_wakeHead w l hl { w.lock l with waiters := (w.lock l).waiters.erase f }
        simp only [hk'] at this
        rw [this]; rfl
    · simp only [resumeFrame, lockAcquireResume, M.bind_run, capture_run, tryFin_run f exc _ w _ hf, hv, Except.map]
      cases e <;> first | exact absurd rfl hne | rfl

end PyLean.AsyncioLocks
