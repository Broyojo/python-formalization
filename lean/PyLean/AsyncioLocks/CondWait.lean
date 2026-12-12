import PyLean.AsyncioLocks.CondNotify

/-!
# `_ContextManagerMixin` and `Condition.wait` (`locks.py:12-20, 248-301`)

A coroutine runs in segments between its suspension points (`Model.lean`: `opStart` up to the
first `await` that suspends, `resumeFrame` from a resumed `await`). A statement about a coroutine
therefore states every segment, for every world the segment can start in (whatever the other
tasks did meanwhile) and every exception thrown into the `await` (`exc`; `CancelledError` from
`Task.cancel`, or any other).

`Lock.acquire()` itself is pinned by `asynciolocks-lock-mutex`; here its two segments appear as
the primitive world updates `acqFastW` (take the lock), `acqSlowW` (append a new pending future
to `_waiters`) and, for its resumption, as `lockAcquireResume`.
-/

namespace PyLean.AsyncioLocks

theorem setC_run (c : Nat) (x : CondSt) (w : World) :
    setC c x w = ({ w with conds := w.conds.set c x }, .ok ()) := rfl

/-! ## `_ContextManagerMixin` -/

/-- `Lock.acquire()` takes the lock at once (`locks.py:98-103`). -/
def fastAcq (W : World) (l : Nat) : Bool := !(W.lock l).locked && allCanc W (W.lock l).waiters

/-- The `Lock` part of `AEnterSpec` (`Mixin.lean`), `_ContextManagerMixin.__aenter__` (`locks.py:13-17`): `await self.acquire(); return None`.
For a `Lock` (and for a `Condition`, whose `acquire` is its lock's, `locks.py:236`), in every
world: when `acquire()` takes the lock at once, `__aenter__` returns `None` without suspending
with exactly `acquire()`'s effect; otherwise it appends the same fresh pending future and suspends
on it. Resumed with any world and any thrown-in exception, it has exactly the effect of
`acquire()`'s resumption, raises what it raises (`CancelledError` included) and otherwise returns
`None` where `acquire()` returns `True`. -/
def AEnterLockSpec : Prop :=
  (∀ (t l : Nat) (W : World),
    opStart t (.lEnter l) W =
      if fastAcq W l then (acqFastW W l, .ok (.ret .none))
      else (acqSlowW W l, .ok (.wait W.futs.length (.lockAcq l W.futs.length .enter)))) ∧
  (∀ (t l : Nat) (W : World),
    opStart t (.lAcq l) W =
      if fastAcq W l then (acqFastW W l, .ok (.ret (.bool true)))
      else (acqSlowW W l, .ok (.wait W.futs.length (.lockAcq l W.futs.length .op)))) ∧
  (∀ (l f : Nat) (exc : Option Exc) (W : World),
    resumeFrame (.lockAcq l f .enter) exc W =
      match lockAcquireResume l f exc W with
      | (W', .ok ()) => (W', .ok (.ret .none))
      | (W', .error e) => (W', .error e)) ∧
  (∀ (l f : Nat) (exc : Option Exc) (W : World),
    resumeFrame (.lockAcq l f .op) exc W =
      match lockAcquireResume l f exc W with
      | (W', .ok ()) => (W', .ok (.ret (.bool true)))
      | (W', .error e) => (W', .error e))

theorem aenterLock_proven : AEnterLockSpec := by
  have h0 : ∀ (t l : Nat) (k : LKont) (v : Val) (W : World), lockAcqOp l k v W =
      if fastAcq W l then (acqFastW W l, .ok (.ret v))
      else (acqSlowW W l, .ok (.wait W.futs.length (.lockAcq l W.futs.length k))) := by
    intro t l k v W
    unfold lockAcqOp
    rw [M.bind_run, lockAcquire0_run]
    unfold fastAcq
    by_cases h : (!(W.lock l).locked && allCanc W (W.lock l).waiters) = true
    · rw [if_pos h, if_pos h]; try rfl
    · rw [if_neg h, if_neg h]; try rfl
  refine ⟨fun t l W => h0 t l .enter .none W, fun t l W => h0 t l .op (.bool true) W,
    fun l f exc W => ?_, fun l f exc W => ?_⟩
  · show (lockAcquireResume l f exc >>= fun _ => pure (Susp.ret .none)) W = _
    rw [M.bind_run]; rcases lockAcquireResume l f exc W with ⟨W', _ | _⟩ <;> rfl
  · show (lockAcquireResume l f exc >>= fun _ => pure (Susp.ret (.bool true))) W = _
    rw [M.bind_run]; rcases lockAcquireResume l f exc W with ⟨W', _ | _⟩ <;> rfl

/-- The `Lock` part of `AExitSpec` (`Mixin.lean`), `_ContextManagerMixin.__aexit__` (`locks.py:19-20`): `self.release()`, returning `None`
(a false value, so an exception raised in the `async with` body is not suppressed). For a lock
(or a condition's lock) at index `l` whose waiters are futures (type invariant): when the lock is
locked it is unlocked, the release is counted and the first waiter, if still pending, completes
with `True`; the result is `None`. When it is not locked, `RuntimeError('Lock is not acquired.')`
and nothing changes. -/
def AExitLockSpec : Prop :=
  ∀ (t l : Nat) (W : World), l < W.locks.length → (∀ f ∈ (W.lock l).waiters, f < W.futs.length) →
    opStart t (.lExit l) W =
      if (W.lock l).locked then (wakeW (relW W l) l, .ok (.ret .none))
      else (W, .error (.runtimeError "Lock is not acquired."))

theorem aexitLock_proven : AExitLockSpec := by
  intro t l W hL hl
  show (do lockRelease l; return Susp.ret .none : M Susp) W = _
  rw [M.bind_run, lockRelease_run l W hl hL]
  by_cases hk : (W.lock l).locked = true
  · simp only [hk, ite_true]; rfl
  · simp only [hk, Bool.false_eq_true, ite_false]

/-! ## `Condition.wait` -/

/-- `self._notify(1)` in `except BaseException:` (`locks.py:300`), pinned by
`asynciolocks-condition-notify-in`; it never raises (`notifyIn_ok`). -/
def notify1 (c : Nat) (V : World) : World := (condNotifyIn c (intGe 1) V).1

theorem notifyLoop_ok (n : Int) : ∀ (ws : List Nat) (idx : Int) (V : World),
    (condNotifyLoop (intGe n) ws idx V).2 = .ok ()
  | [], _, _ => rfl
  | f :: fs, idx, V => by
    unfold condNotifyLoop
    simp only [M.bind_run, intGe, rethrow_ok]
    by_cases h : idx ≥ n
    · simp [h]
    · simp only [h, decide_false, Bool.false_eq_true, ite_false, M.bind_run, getFut_run]
      split
      · by_cases hp : (V.fut f).st = .pending
        · simp only [futSetResult, M.bind_run, getFut_run, hp, bne_self_eq_false, Bool.false_eq_true,
            ite_false, setFut, modify_run, scheduleCallbacks]
          exact notifyLoop_ok n fs _ _
        · rename_i hd; simp [hp] at hd
      · exact notifyLoop_ok n fs _ _

theorem notifyIn_ok (c : Nat) (V : World) :
    condNotifyIn c (intGe 1) V = (notify1 c V, .ok ()) := by
  unfold notify1
  rcases e : condNotifyIn c (intGe 1) V with ⟨V', r⟩
  have : r = .ok () := by
    have := notifyLoop_ok 1 (V.cond c).waiters 0 V
    simp only [condNotifyIn, M.bind_run, getC_run] at e
    rw [e] at this; exact this
  subst this; rfl

theorem condOuter_run (c : Nat) (m : M Susp) (V : World) :
    condOuter c m V = match m V with
      | (V', .ok s) => (V', .ok s)
      | (V', .error e) => (notify1 c V', .error e) := by
  unfold condOuter
  rw [tryCatch_run]
  rcases m V with ⟨V', _ | s⟩
  · simp only [M.bind_run, notifyIn_ok]; rfl
  · rfl

theorem condAfterReacq_run (pend : Except Exc Val) (err : Bool) (V : World) :
    condAfterReacq pend err V =
      if err then (V, .error .cancelled) else match pend with
        | .ok v => (V, .ok (.ret v))
        | .error e => (V, .error e) := by
  unfold condAfterReacq
  cases err
  · cases pend <;> rfl
  · rfl

theorem condReacq_run (c : Nat) (pend : Except Exc Val) (err : Bool)
    (rk : Except Exc Val → Bool → LKont) (V : World) :
    condReacqF c pend err rk V =
      if fastAcq V (V.cond c).lock then condAfterReacq pend err (acqFastW V (V.cond c).lock)
      else (acqSlowW V (V.cond c).lock,
        .ok (.wait V.futs.length (.lockAcq (V.cond c).lock V.futs.length (rk pend err)))) := by
  unfold condReacqF
  rw [M.bind_run, getC_run]; dsimp only
  rw [M.bind_run, lockAcquire0_run]
  unfold fastAcq
  by_cases h : (!(V.lock (V.cond c).lock).locked && allCanc V (V.lock (V.cond c).lock).waiters) = true
  · rw [if_pos h, if_pos h]; try rfl
  · rw [if_neg h, if_neg h]; try rfl

/-- The outcome of `try: await fut; return True; finally: self._waiters.remove(fut)`
(`locks.py:271-275`) resumed with `exc`: the `ValueError` of `remove` when `fut` is no longer in
`_waiters` (it replaces whatever the `await` did); else the thrown-in exception, or by `fut`'s
state `True`, `CancelledError`, or the `RuntimeError` of an `await` resumed before `fut` is done. -/
def waitPend (W : World) (c f : Nat) (exc : Option Exc) : Except Exc Val :=
  if f ∈ (W.cond c).waiters then
    match exc with
    | some e => .error e
    | none => match (W.fut f).st with
      | .result _ => .ok (.bool true)
      | .cancelled => .error .cancelled
      | .pending => .error (.runtimeError "await wasn't used with future")
  else .error (.valueError "deque.remove(x): x not in deque")

/-- The world after that `finally`: `fut` removed from `_waiters` when it is there. -/
def waitRemoved (W : World) (c f : Nat) : World :=
  if f ∈ (W.cond c).waiters then
    { W with conds := W.conds.set c { W.cond c with waiters := (W.cond c).waiters.erase f } }
  else W

theorem inner_run (c f : Nat) (exc : Option Exc) (W : World) :
    capture (finallyM (do discard (awaitResume f exc); pure (Val.bool true)) (do
      let x ← getC c
      let ws ← rethrow (dequeRemove x.waiters f)
      setC c { x with waiters := ws })) W = (waitRemoved W c f, .ok (waitPend W c f exc)) := by
  rw [capture_run, finallyM_run]
  have ha : ∀ V : World, (do discard (awaitResume f exc); pure (Val.bool true) : M Val) V =
      (V, match exc with
        | some e => .error e
        | none => match (V.fut f).st with
          | .result _ => .ok (.bool true)
          | .cancelled => .error .cancelled
          | .pending => .error (.runtimeError "await wasn't used with future")) := by
    intro V
    rw [M.bind_run, discard_run]
    cases exc with
    | some e => rfl
    | none =>
      simp only [awaitResume, M.bind_run, getFut_run]
      cases (V.fut f).st <;> rfl
  rw [ha]; dsimp only
  simp only [M.bind_run, getC_run, dequeRemove, waitRemoved, waitPend]
  by_cases hm : f ∈ (W.cond c).waiters
  · simp only [hm, ite_true, rethrow_ok, setC_run]
  · simp only [hm, ite_false, rethrow_error]

theorem waitRemoved_cond_lock (W : World) (c f : Nat) :
    ((waitRemoved W c f).cond c).lock = (W.cond c).lock := by
  unfold waitRemoved; split
  · simp only [World.cond]; rw [getD_set]; split
    · rfl
    · rfl
  · rfl

theorem waitRemoved_lock (W : World) (c f : Nat) (l : Nat) : (waitRemoved W c f).lock l = W.lock l := by
  unfold waitRemoved; split <;> rfl

theorem waitRemoved_futs (W : World) (c f : Nat) : (waitRemoved W c f).futs = W.futs := by
  unfold waitRemoved; split <;> rfl

/-- **`Condition.wait()`** (`locks.py:248-301`), every segment. Write `lk` for the condition's
lock and `ws` for its `_waiters`. Hypotheses (type invariants): the lock exists and its waiters
are futures.
* **Start.** With `lk` not locked: `RuntimeError('cannot wait on un-acquired lock')`, nothing
  changes (no future is created). Otherwise a new pending future `fut` (the next index) is
  created, the lock is released (unlocked, counted, its first waiter completed with `True` if
  still pending), `fut` is appended to `_waiters`, and the task suspends on `fut`.
* **After `await fut`**, resumed in any world `W` with any thrown-in `exc`: `fut` is removed from
  `_waiters` (`ValueError` if it is gone), giving the pending outcome `waitPend` (`True`, or an
  exception); then the lock is re-acquired: if `acquire()` takes it at once, the pending outcome
  is the result, and an exception first runs `self._notify(1)`; otherwise the task suspends on a
  new lock future, carrying the pending outcome and "no `CancelledError` caught yet".
* **After `await self.acquire()`** in the re-acquire loop: when `acquire()` returns, a caught
  `CancelledError` is raised (after `_notify(1)`), else the pending outcome is the result (an
  exception after `_notify(1)`); when it raises `CancelledError` the loop tries again (at once:
  lock taken and `CancelledError` raised after `_notify(1)`; else suspend again, now carrying
  "caught"); any other exception from `acquire()` is raised after `_notify(1)`. -/
def CondWaitSpec : Prop :=
  (∀ (c : Nat) (W : World), (W.cond c).lock < W.locks.length →
    (∀ g ∈ (W.lock (W.cond c).lock).waiters, g < W.futs.length) →
    condWaitStart c W =
      if (W.lock (W.cond c).lock).locked then
        let W1 := wakeW (relW { W with futs := W.futs ++ [{ owner := .cond c }] } (W.cond c).lock)
          (W.cond c).lock
        ({ W1 with conds := W.conds.set c { W.cond c with waiters := (W.cond c).waiters ++ [W.futs.length] } },
         .ok (.wait W.futs.length (.condWait c W.futs.length)))
      else (W, .error (.runtimeError "cannot wait on un-acquired lock"))) ∧
  (∀ (c f : Nat) (exc : Option Exc) (W : World),
    let W1 := waitRemoved W c f
    let lk := (W.cond c).lock
    let pend := waitPend W c f exc
    resumeFrame (.condWait c f) exc W =
      if fastAcq W1 lk then
        match pend with
        | .ok v => (acqFastW W1 lk, .ok (.ret v))
        | .error e => (notify1 c (acqFastW W1 lk), .error e)
      else (acqSlowW W1 lk, .ok (.wait W.futs.length (.lockAcq lk W.futs.length (.reacq c pend false))))) ∧
  (∀ (c g : Nat) (pend : Except Exc Val) (err : Bool) (exc : Option Exc) (W : World),
    resumeFrame (.lockAcq (W.cond c).lock g (.reacq c pend err)) exc W =
      match lockAcquireResume (W.cond c).lock g exc W with
      | (W1, .ok ()) =>
        if err then (notify1 c W1, .error .cancelled)
        else match pend with
          | .ok v => (W1, .ok (.ret v))
          | .error e => (notify1 c W1, .error e)
      | (W1, .error .cancelled) =>
        if fastAcq W1 (W1.cond c).lock then (notify1 c (acqFastW W1 (W1.cond c).lock), .error .cancelled)
        else (acqSlowW W1 (W1.cond c).lock,
          .ok (.wait W1.futs.length (.lockAcq (W1.cond c).lock W1.futs.length (.reacq c pend true))))
      | (W1, .error e) => (notify1 c W1, .error e))

theorem condWait_proven : CondWaitSpec := by
  refine ⟨fun c W hL hl => ?_, fun c f exc W => ?_, fun c g pend err exc W => ?_⟩
  · -- start
    unfold condWaitStart condWaitStartF
    simp only [M.bind_run, getC_run, getL_run]
    by_cases hk : (W.lock (W.cond c).lock).locked = true
    · simp only [hk, Bool.not_true, Bool.false_eq_true, ite_false, ite_true, newFut_run, M.bind_run]
      generalize hV : ({ W with futs := W.futs ++ [{ owner := .cond c }] } : World) = V
      have hVl : V.lock (W.cond c).lock = W.lock (W.cond c).lock := by rw [← hV]; rfl
      have hVL : (W.cond c).lock < V.locks.length := by rw [← hV]; exact hL
      have hVf : ∀ g ∈ (V.lock (W.cond c).lock).waiters, g < V.futs.length := by
        intro g hg; rw [hVl] at hg; rw [← hV]; simp only [List.length_append]
        have := hl g hg; omega
      rw [lockRelease_run _ V hVf hVL, hVl]
      simp only [hk, ite_true, getC_run, setC_run, M.pure_run]
      have hc : (wakeW (relW V (W.cond c).lock) (W.cond c).lock).conds = W.conds := by
        unfold wakeW; split
        · rw [← hV]; rfl
        · split <;> (rw [← hV]; rfl)
      have hc2 : (wakeW (relW V (W.cond c).lock) (W.cond c).lock).cond c = W.cond c :=
        congrArg (List.getD · c default) hc
      rw [hc2, hc]
    · have : (W.lock (W.cond c).lock).locked = false := by simpa using hk
      simp only [this, Bool.not_false, ite_true, M.bind_run, M.throw_run, Bool.false_eq_true, ite_false]
  · -- after `await fut`
    show condOuter c _ W = _
    rw [condOuter_run, M.bind_run, inner_run]
    dsimp only
    rw [condReacq_run, waitRemoved_cond_lock]
    by_cases hf : fastAcq (waitRemoved W c f) (W.cond c).lock = true
    · simp only [hf, ite_true, condAfterReacq_run, Bool.false_eq_true, ite_false]
      cases waitPend W c f exc <;> rfl
    · simp only [hf, Bool.false_eq_true, ite_false, waitRemoved_futs]
  · -- after `await self.acquire()` in the loop
    show condOuter c _ W = _
    rw [condOuter_run, M.bind_run, capture_run]
    rcases e : lockAcquireResume (W.cond c).lock g exc W with ⟨W1, _ | _⟩
    · rename_i ex
      cases ex with
      | cancelled =>
        dsimp only
        rw [condReacq_run]
        by_cases hf : fastAcq W1 (W1.cond c).lock = true
        · simp only [hf, ite_true, condAfterReacq_run, ite_true]
        · simp only [hf, Bool.false_eq_true, ite_false]
      | _ => rfl
    · dsimp only
      rw [condAfterReacq_run]
      cases err
      · cases pend <;> rfl
      · rfl

end PyLean.AsyncioLocks
