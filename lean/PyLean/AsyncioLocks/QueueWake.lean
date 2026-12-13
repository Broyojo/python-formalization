import PyLean.AsyncioLocks.QueueShutdown

/-!
# `Queue._wakeup_next` and `Queue.shutdown` in the event-loop world (`Lib/asyncio/queues.py`)

Both functions complete futures of a waiter deque with `set_result`. `resolveL v w L` is the world
after `for fut in L: if not fut.done(): fut.set_result(v)` run in order on the current world: each
future still pending gets the result `v`, its done callbacks are cleared and appended to the
ready queue (`Future.set_result`, `Lib/asyncio/futures.py:261-272`, and
`__schedule_callbacks`, `:171-183`), and a future already done (or listed twice) is skipped.
Nothing else changes. These are the primitive terms the statements below use.

Scope (the module's, `AsyncioLocks/Model.lean`): queue items are ints, so the `_get()` calls of
`shutdown(immediate=True)` cannot raise; a `PriorityQueue` whose items' `__lt__` raises is
covered at the level of `_get` itself (`QueuePrio.lean`).
-/

namespace PyLean.AsyncioLocks

/-- `for fut in L: if not fut.done(): fut.set_result(v)`, run on the current world. -/
def resolveL (v : Val) : World → List Nat → World
  | w, [] => w
  | w, f :: fs => resolveL v (if (w.fut f).st = .pending then resolveW w f (.result v) else w) fs

/-! ### Run lemmas -/

/-- `Future.set_result` on a pending future, in range or not (an index out of range reads as a
pending future without callbacks, and writing it changes nothing). -/
theorem futSetResult_resolve (f : Nat) (v : Val) (w : World) (hp : (w.fut f).st = .pending) :
    futSetResult f v w = (resolveW w f (.result v), .ok ()) := by
  by_cases hl : f < w.futs.length
  · rw [futSetResult_run f v w hp hl]; rfl
  · have hd : w.fut f = default := fut_oob w f (Nat.le_of_not_lt hl)
    have hs : ∀ x : Fut, w.futs.set f x = w.futs := fun x =>
      List.set_eq_of_length_le (Nat.le_of_not_lt hl)
    simp only [futSetResult, getFut_run, M.bind_run, hp, bne_self_eq_false, Bool.false_eq_true,
      ite_false, setFut, modify_run, scheduleCallbacks, fut_upd, hs, resolveW]
    have hc : (w.futs.getD f default).cbs = [] := by show (w.fut f).cbs = []; rw [hd]; rfl
    simp only [hc, hd, List.map_nil, List.append_nil, default_fut_cbs]

theorem resolveW_queues (w : World) (f : Nat) (s : FSt) : (resolveW w f s).queues = w.queues := rfl

theorem resolveL_queues (v : Val) : ∀ (L : List Nat) (w : World), (resolveL v w L).queues = w.queues
  | [], _ => rfl
  | f :: fs, w => by
    unfold resolveL
    rw [resolveL_queues v fs]
    split <;> rfl

theorem resolveW_setQW (w : World) (q : Nat) (x : QSt) (f : Nat) (s : FSt) :
    resolveW (setQW w q x) f s = setQW (resolveW w f s) q x := rfl

theorem fut_setQW (w : World) (q : Nat) (x : QSt) (f : Nat) : (setQW w q x).fut f = w.fut f := rfl

theorem resolveL_setQW (v : Val) : ∀ (L : List Nat) (w : World) (q : Nat) (x : QSt),
    resolveL v (setQW w q x) L = setQW (resolveL v w L) q x
  | [], _, _, _ => rfl
  | f :: fs, w, q, x => by
    unfold resolveL
    rw [fut_setQW]
    by_cases hp : (w.fut f).st = .pending
    · rw [if_pos hp, if_pos hp, resolveW_setQW, resolveL_setQW v fs]
    · rw [if_neg hp, if_neg hp, resolveL_setQW v fs]

/-- `while waiters: w = waiters.popleft(); if not w.done(): w.set_result(None)`
(`queues.py:273-280`). -/
theorem qReleaseAll_eq : ∀ (L : List Nat) (w : World), qReleaseAll L w = (resolveL .none w L, .ok ())
  | [], _ => rfl
  | f :: fs, w => by
    unfold qReleaseAll resolveL
    rw [M.bind_run, getFut_run]; dsimp only
    by_cases hp : (w.fut f).st = .pending
    · have hnd : (!(w.fut f).done) = true := by simp [hp]
      rw [if_pos hnd, M.bind_run, futSetResult_resolve f .none w hp, if_pos hp]
      exact qReleaseAll_eq fs _
    · have hnd : ¬ (!(w.fut f).done) = true := by simp [hp]
      rw [if_neg hnd, if_neg hp]
      exact qReleaseAll_eq fs _

/-- The `for fut in self._waiters` loop of `Event.set` (`locks.py:189-191`). -/
theorem forIn_evBody : ∀ (L : List Nat) (w : World),
    forIn L PUnit.unit evBody w = (resolveL (.bool true) w L, .ok PUnit.unit)
  | [], _ => rfl
  | f :: fs, w => by
    rw [List.forIn_cons, M.bind_run]
    unfold resolveL
    simp only [evBody, M.bind_run, getFut_run]
    by_cases hp : (w.fut f).st = .pending
    · have hnd : (!(w.fut f).done) = true := by simp [hp]
      rw [if_pos hnd, M.bind_run, futSetResult_resolve f _ w hp, if_pos hp]
      exact forIn_evBody fs _
    · have hnd : ¬ (!(w.fut f).done) = true := by simp [hp]
      rw [if_neg hnd, if_neg hp]
      exact forIn_evBody fs _

/-- `self._finished.set()` on queue `q` in range. -/
theorem setEvQ_run (q : Nat) (x : EvSt) (w : World) :
    setEv (.qfin q) x w = (setQW w q { w.queue q with finished := x }, .ok ()) := rfl

theorem evSetQ_eq (q : Nat) (w : World) :
    evSet (.qfin q) w =
      (if (w.queue q).finished.value = true then w
       else resolveL (.bool true)
         (setQW w q { w.queue q with finished := { (w.queue q).finished with value := true } })
         (w.queue q).finished.waiters, .ok ()) := by
  rw [evSet_unfold, M.bind_run, getEv_run]
  dsimp only
  by_cases hv : (w.queue q).finished.value = true
  · have : (!(w.evr (.qfin q)).value) = false := by simp [World.evr, hv]
    rw [if_neg (by rw [this]; decide), if_pos hv]; rfl
  · have hv' : (w.queue q).finished.value = false := by simpa using hv
    have : (!(w.evr (.qfin q)).value) = true := by simp [World.evr, hv']
    rw [if_pos this, if_neg hv, M.bind_run, setEvQ_run]
    dsimp only
    rw [M.bind_run, forIn_evBody]
    rfl

/-! ## `Queue._wakeup_next` -/

/-- The deque after `_wakeup_next` and the future it completes, in primitive terms. -/
theorem qWakeupLoop_all_done : ∀ (L : List Nat) (w : World), (∀ f ∈ L, (w.fut f).st ≠ .pending) →
    qWakeupLoop L w = (w, .ok [])
  | [], _, _ => rfl
  | f :: fs, w, h => by
    unfold qWakeupLoop
    rw [M.bind_run, getFut_run]; dsimp only
    have hnd : ¬ (!(w.fut f).done) = true := by simp [h f List.mem_cons_self]
    rw [if_neg hnd]
    exact qWakeupLoop_all_done fs w (fun g hg => h g (List.mem_cons_of_mem _ hg))

theorem qWakeupLoop_first : ∀ (D : List Nat) (f : Nat) (R : List Nat) (w : World),
    (∀ d ∈ D, (w.fut d).st ≠ .pending) → (w.fut f).st = .pending →
    qWakeupLoop (D ++ f :: R) w = (resolveW w f (.result .none), .ok R)
  | [], f, R, w, _, hp => by
    rw [List.nil_append, qWakeupLoop, M.bind_run, getFut_run]; dsimp only
    have hnd : (!(w.fut f).done) = true := by simp [hp]
    rw [if_pos hnd, M.bind_run, futSetResult_resolve f .none w hp]; rfl
  | d :: D, f, R, w, hD, hp => by
    rw [List.cons_append, qWakeupLoop, M.bind_run, getFut_run]; dsimp only
    have hnd : ¬ (!(w.fut d).done) = true := by simp [hD d List.mem_cons_self]
    rw [if_neg hnd]
    exact qWakeupLoop_first D f R w (fun g hg => hD g (List.mem_cons_of_mem _ hg)) hp

/-- **`Queue._wakeup_next(waiters)`** (`queues.py:71-77`), for the queue's `_getters` (called
by `put_nowait`, `:170`, and the `except` of `get`, `:199`) and `_putters` (called by
`get_nowait`, `:217`, and the `except` of `put`, `:152`). For every world and every queue `q`:

* when every future in the deque is done (cancelled or with a result), the call pops them all:
  the deque becomes empty and nothing else changes (no future is touched, nothing is
  scheduled);
* otherwise, writing the deque `D ++ [f] ++ R` with every future of `D` done and `f` pending,
  the done prefix `D` and `f` are popped, `f` gets the result `None` (its callbacks are
  cleared and appended to the ready queue in order), the deque becomes `R` (the futures after
  `f`, untouched even when pending), and nothing else changes.

The call returns `None` and never raises. The two cases cover every deque. -/
def QueueWakeupNext : Prop :=
  ∀ (w : World) (q : Nat), q < w.queues.length →
    ((∀ f ∈ (w.queue q).getters, (w.fut f).st ≠ .pending) →
      qWakeupGetters q w = (setQW w q { w.queue q with getters := [] }, .ok ())) ∧
    (∀ D f R, (w.queue q).getters = D ++ f :: R → (∀ d ∈ D, (w.fut d).st ≠ .pending) →
      (w.fut f).st = .pending →
      qWakeupGetters q w = (setQW (resolveW w f (.result .none)) q { w.queue q with getters := R }, .ok ())) ∧
    ((∀ f ∈ (w.queue q).putters, (w.fut f).st ≠ .pending) →
      qWakeupPutters q w = (setQW w q { w.queue q with putters := [] }, .ok ())) ∧
    (∀ D f R, (w.queue q).putters = D ++ f :: R → (∀ d ∈ D, (w.fut d).st ≠ .pending) →
      (w.fut f).st = .pending →
      qWakeupPutters q w = (setQW (resolveW w f (.result .none)) q { w.queue q with putters := R }, .ok ()))

theorem queueWakeupNext_proven : QueueWakeupNext := by
  intro w q _
  refine ⟨fun h => ?_, fun D f R hL hD hp => ?_, fun h => ?_, fun D f R hL hD hp => ?_⟩
  · simp only [qWakeupGetters, M.bind_run, getQ_run]
    rw [qWakeupLoop_all_done _ w h]; dsimp only
    rfl
  · simp only [qWakeupGetters, M.bind_run, getQ_run]
    rw [hL, qWakeupLoop_first D f R w hD hp]; dsimp only
    rfl
  · simp only [qWakeupPutters, M.bind_run, getQ_run]
    rw [qWakeupLoop_all_done _ w h]; dsimp only
    rfl
  · simp only [qWakeupPutters, M.bind_run, getQ_run]
    rw [hL, qWakeupLoop_first D f R w hD hp]; dsimp only
    rfl

/-! ## `Queue.shutdown` -/

/-- `_unfinished_tasks` after the drain loop of `shutdown(immediate=True)` (`queues.py:266-269`)
removed `n` items starting from `u`: each removal counts one task down while the count is
positive, so a positive count drops by `n` but not below `0`, and a count `<= 0` is kept. -/
def drainCount (u : Int) (n : Nat) : Int := if u > 0 then max (u - n) 0 else u

theorem qGetRaw_shape (x : QSt) (hn : x.items ≠ []) :
    ∃ ys, (qGetRaw x).1 = { x with items := ys } ∧ ys.length + 1 = x.items.length := by
  have hpos : 0 < x.items.length := List.length_pos_iff.2 hn
  unfold qGetRaw
  split
  · exact ⟨_, rfl, by simp; omega⟩
  · exact ⟨_, rfl, by simp; omega⟩
  · exact ⟨_, rfl, by rw [heappopP_length _ _ hn]; omega⟩

theorem setQW_setQW (w : World) (q : Nat) (x y : QSt) : setQW (setQW w q x) q y = setQW w q y := by
  simp [setQW, List.set_set]

theorem setQW_queue (w : World) (q : Nat) (hl : q < w.queues.length) (x : QSt) :
    (setQW w q x).queue q = x := queue_set_self w q hl x

theorem setQW_len (w : World) (q : Nat) (x : QSt) : (setQW w q x).queues.length = w.queues.length := by
  simp [setQW]

theorem drainCount_step (u : Int) (n : Nat) (hn : 1 ≤ n) :
    drainCount (if u > 0 then u - 1 else u) (n - 1) = drainCount u n := by
  unfold drainCount
  by_cases hu : u > 0
  · rw [if_pos hu]
    by_cases hu1 : u - 1 > 0
    · rw [if_pos hu1, if_pos hu]; congr 1; omega
    · rw [if_neg hu1, if_pos hu]; omega
  · simp [hu]

/-- One count-down step of the drain loop (`queues.py:268-269`). -/
def decU (x : QSt) : QSt := if x.unfinished > 0 then { x with unfinished := x.unfinished - 1 } else x

theorem decU_items (x : QSt) (ys : List Int) :
    decU { x with items := ys } =
      { x with items := ys, unfinished := if x.unfinished > 0 then x.unfinished - 1 else x.unfinished } := by
  unfold decU; split <;> simp_all

theorem setQW_self (w : World) (q : Nat) : setQW w q (w.queue q) = w := by
  unfold setQW World.queue; rw [set_getD_self]

/-- The drain loop `while not self.empty(): self._get(); ...` (`queues.py:266-269`) with enough
fuel: it empties `_queue` and counts `_unfinished_tasks` down as `drainCount`. -/
theorem qDrain_eq (q : Nat) : ∀ (fuel : Nat) (w : World), q < w.queues.length →
    (w.queue q).items.length < fuel →
    qDrain q fuel w = (setQW w q { w.queue q with
      items := [], unfinished := drainCount (w.queue q).unfinished (w.queue q).items.length }, .ok ())
  | 0, _, _, hn => absurd hn (Nat.not_lt_zero _)
  | fuel + 1, w, hl, hn => by
    unfold qDrain
    rw [M.bind_run, getQ_run]; dsimp only
    by_cases he : (w.queue q).items.isEmpty = true
    · have h0 : (w.queue q).items = [] := by simpa using he
      simp only [he, Bool.not_true, Bool.false_eq_true, ite_false, M.pure_run]
      have : { w.queue q with
          items := [], unfinished := drainCount (w.queue q).unfinished 0 } = w.queue q := by
        rcases hx : w.queue q with ⟨k, m, its, g, p, u, fn, sd⟩
        rw [hx] at h0; simp only at h0; subst h0
        simp only [drainCount]; split <;> simp; omega
      rw [h0, List.length_nil, this, setQW_self]
    · have hne : (w.queue q).items ≠ [] := by simpa using he
      simp only [he, Bool.not_false, ite_true]
      obtain ⟨ys, hy, hyl⟩ := qGetRaw_shape (w.queue q) hne
      rw [M.bind_run, setQ_run']; dsimp only
      rw [hy]
      change qDrain q fuel (setQW w q (decU { w.queue q with items := ys })) = _
      rw [decU_items]
      have hl1 : ∀ z, q < (setQW w q z).queues.length := fun z => by rw [setQW_len]; exact hl
      rw [qDrain_eq q fuel _ (hl1 _) (by rw [setQW_queue w q hl]; simp only; omega),
        setQW_queue w q hl, setQW_setQW]
      simp only
      rw [show ys.length = (w.queue q).items.length - 1 by omega,
        drainCount_step _ _ (by omega)]

theorem queue_resolveL (v : Val) (L : List Nat) (w : World) (q : Nat) :
    (resolveL v w L).queue q = w.queue q := by
  simp only [World.queue, resolveL_queues]

/-- The end of `shutdown` (`queues.py:273-280`). -/
theorem qShutTail_eq (q : Nat) (w : World) (hl : q < w.queues.length) :
    qShutTail q w = (resolveL .none (resolveL .none
      (setQW w q { w.queue q with getters := [], putters := [] }) (w.queue q).getters)
      (w.queue q).putters, .ok ()) := by
  unfold qShutTail
  simp only [M.bind_run, getQ_run, setQ_run', qReleaseAll_eq, queue_resolveL, setQW_queue w q hl]
  simp only [resolveL_setQW, setQW_setQW]

theorem qShutdown_unfold (q : Nat) (imm : Bool) : qShutdown q imm = (do
    let x ← getQ q
    setQ q { x with isShutdown := true }
    if imm then
      qDrain q (x.items.length + 1)
      if (← getQ q).unfinished == 0 then evSet (.qfin q)
    qShutTail q) := rfl

/-- **`Queue.shutdown(immediate)`** (`queues.py:252-280`), for both values of `immediate`, in
every world and for every existing queue `q` (index in range: the queue object exists). With
`X` the queue before the call, `n = len(X._queue)` and `u = X._unfinished_tasks`:

* `_is_shutdown` becomes `True` (`:264`);
* with `immediate=True` the drain loop (`:266-269`) empties `_queue` and counts the unfinished
  tasks down once per removed item while positive (`u' = drainCount u n`: `max(u - n, 0)` for
  `u > 0`, `u` itself for `u <= 0`); then, when `u' == 0`, `self._finished.set()` (`:270-271`):
  `_finished` becomes set and, if it was clear, every pending future of its `_waiters` (blocked
  `join()` callers) gets `True`, in order;
* with `immediate=False` `_queue`, `_unfinished_tasks` and `_finished` are kept;
* in both cases `_getters` and then `_putters` are emptied (`:273-280`): every pending future of
  the former `_getters`, then of the former `_putters`, gets the result `None`, in deque order
  (each future's callbacks are scheduled in that order), and done futures are skipped;
* nothing else changes: the other queues, the other futures, the tasks; the call returns
  `None` and never raises.

Source: the docstring (`:253-262`: gets and puts raise once shut down, "All blocked callers of
put() and get() will be unblocked", "If 'immediate', the queue is drained and unfinished tasks
is reduced by the number of drained tasks. If unfinished tasks is reduced to zero, callers of
Queue.join are unblocked"), stated exactly for every count including `u < n` and `u <= 0`. -/
def QueueShutdownSpec : Prop :=
  ∀ (w : World) (q : Nat) (imm : Bool), q < w.queues.length →
    let X := w.queue q
    let u' := if imm then drainCount X.unfinished X.items.length else X.unfinished
    let setFin := imm && decide (u' = 0)
    let Qf : QSt := { X with
      isShutdown := true, items := if imm then [] else X.items,
      unfinished := u', getters := [], putters := [],
      finished := if setFin then { X.finished with value := true } else X.finished }
    let W2 := if setFin && !X.finished.value then
        resolveL (.bool true) (setQW w q Qf) X.finished.waiters
      else setQW w q Qf
    qShutdown q imm w = (resolveL .none (resolveL .none W2 X.getters) X.putters, .ok ())

theorem queueShutdown_proven : QueueShutdownSpec := by
  intro w q imm hl
  generalize hX : w.queue q = X
  rw [qShutdown_unfold, M.bind_run, getQ_run, hX]; dsimp only
  rw [M.bind_run, setQ_run']; dsimp only
  have hl1 : q < (setQW w q { X with isShutdown := true }).queues.length := by rw [setQW_len]; exact hl
  have hq1 : (setQW w q { X with isShutdown := true }).queue q = { X with isShutdown := true } :=
    setQW_queue w q hl _
  cases imm with
  | false =>
    simp only [Bool.false_eq_true, ite_false, M.bind_run, M.pure_run, Bool.false_and]
    rw [qShutTail_eq q _ hl1, hq1, setQW_setQW]
  | true =>
    simp only [ite_true, M.bind_run]
    rw [qDrain_eq q _ _ hl1 (by rw [hq1]; simp), hq1, setQW_setQW]
    dsimp only
    have hl2 : q < (setQW w q { X with
        isShutdown := true, items := [],
        unfinished := drainCount X.unfinished X.items.length }).queues.length := by
      rw [setQW_len]; exact hl
    rw [getQ_run, setQW_queue w q hl]
    dsimp only
    by_cases hu : drainCount X.unfinished X.items.length = 0
    · have hb : (drainCount X.unfinished X.items.length == 0) = true := by simp [hu]
      rw [if_pos hb, M.bind_run, evSetQ_eq, setQW_queue w q hl]
      dsimp only
      by_cases hv : X.finished.value = true
      · rw [if_pos hv]
        simp only [Bool.true_and, hu, decide_true, hv, Bool.not_true, Bool.false_eq_true, ite_false,
          ite_true, M.bind_run, M.pure_run]
        rw [qShutTail_eq q _ (by rw [setQW_len]; exact hl), setQW_queue w q hl, setQW_setQW]
        rcases X with ⟨k, m, its, g, p, u, ⟨fv, fw⟩, sd⟩
        simp only at hv; subst hv; rfl
      · rw [if_neg hv]
        have hv' : X.finished.value = false := by simpa using hv
        simp only [Bool.true_and, hu, decide_true, hv', Bool.not_false, ite_true, M.bind_run,
          M.pure_run]
        have hl3 : ∀ Y Z, q < (resolveL (Val.bool true) (setQW (setQW w q Y) q Z)
            X.finished.waiters).queues.length := by
          intro Y Z
          rw [resolveL_queues, setQW_len, setQW_len]; exact hl
        rw [qShutTail_eq q _ (hl3 _ _), queue_resolveL, setQW_setQW, setQW_queue w q hl]
        simp only [resolveL_setQW, setQW_setQW, hu]
    · have hb : ¬ (drainCount X.unfinished X.items.length == 0) = true := by simp [hu]
      rw [if_neg hb]
      simp only [Bool.true_and, hu, decide_false, Bool.false_and, Bool.false_eq_true, ite_false,
        M.pure_run, M.bind_run]
      rw [qShutTail_eq q _ hl2, setQW_queue w q hl, setQW_setQW]

end PyLean.AsyncioLocks
