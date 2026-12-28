import PyLean.AsyncioLocks.QueueItems
import PyLean.AsyncioLocks.BoundedSem

/-!
# One step of `Queue.put`, `get`, `join`, `Lock.acquire`, `Event.wait` and the semaphores

Each statement is about the mirrored body (`Model.lean`) run by one step: a call, the start of a
coroutine up to its `await`, or its resumption with an outcome of that `await`. It gives the whole
new world: the queue, lock, event or semaphore, every future, and the ready list of the event loop.
The statements take the body as a parameter, so that `StepWrong.lean` can show that wrong bodies
do not meet them.

The words used: `resolveW w f s` is the world in which the future `f` has the outcome `s`, no
callback, and its former callbacks at the end of the ready list; `setQW w q x` is the world with
the queue `q` replaced; `wake v w L` below is what waking the first waiter of `L` that is not done
gives.
-/

namespace PyLean.AsyncioLocks

/-- The deque `L` and the world after the first future of `L` that is not done got the result `v`:
the futures up to it (all done, and it) have left the deque, those after it are untouched; if all
are done, the deque is empty and the world is as before. -/
def wake (v : Val) (w : World) (L : List Nat) : World × List Nat :=
  match L.dropWhile fun f => (w.fut f).done with
  | [] => (w, [])
  | f :: R => (resolveW w f (.result v), R)

/-- What `await f` gives in a step: the exception that is thrown in, else the outcome of `f`. -/
def awaited (w : World) (f : Nat) : Option Exc → Except Exc Val
  | some e => .error e
  | none =>
    match (w.fut f).st with
    | .result v => .ok v
    | .cancelled => .error .cancelled
    | .pending => .error (.runtimeError "await wasn't used with future")

theorem awaitResume_awaited (f : Nat) (exc : Option Exc) (w : World) :
    awaitResume f exc w = (w, awaited w f exc) := by
  unfold awaitResume awaited
  cases exc with
  | some e => rfl
  | none =>
    simp only [M.bind_run, getFut_run]
    cases (w.fut f).st <;> rfl

theorem qWakeupLoop_wake : ∀ (L : List Nat) (w : World),
    qWakeupLoop L w = ((wake .none w L).1, .ok (wake .none w L).2)
  | [], _ => rfl
  | f :: fs, w => by
    unfold qWakeupLoop wake
    rw [M.bind_run, getFut_run]; dsimp only
    by_cases hp : (w.fut f).st = .pending
    · have hnd : (!(w.fut f).done) = true := by simp [hp]
      rw [if_pos hnd, M.bind_run, futSetResult_resolve f .none w hp]
      simp [List.dropWhile, hp]
    · have hnd : ¬ (!(w.fut f).done) = true := by simp [hp]
      rw [if_neg hnd, qWakeupLoop_wake fs w]
      have hd : (w.fut f).done = true := by simp [hp]
      rw [List.dropWhile_cons_of_pos (by exact hd)]
      rfl

theorem wake_queues (v : Val) (w : World) (L : List Nat) : (wake v w L).1.queues = w.queues := by
  unfold wake; split <;> rfl

theorem wake_setQW (v : Val) (w : World) (L : List Nat) (q : Nat) (x : QSt) :
    wake v (setQW w q x) L = (setQW (wake v w L).1 q x, (wake v w L).2) := by
  unfold wake
  simp only [fut_setQW]
  split <;> rfl

theorem qWakeupGetters_wake (q : Nat) (w : World) (X : QSt) (hl : q < w.queues.length) :
    qWakeupGetters q (setQW w q X) =
      (setQW (wake .none w X.getters).1 q { X with getters := (wake .none w X.getters).2 }, .ok ()) := by
  simp only [qWakeupGetters, M.bind_run, getQ_run]
  rw [setQW_queue _ _ hl, qWakeupLoop_wake, wake_setQW]; dsimp only
  simp only [M.bind_run, getQ_run, setQ_run']
  rw [setQW_queue _ _ (by rw [wake_queues]; exact hl), setQW_setQW]

theorem qWakeupPutters_wake (q : Nat) (w : World) (X : QSt) (hl : q < w.queues.length) :
    qWakeupPutters q (setQW w q X) =
      (setQW (wake .none w X.putters).1 q { X with putters := (wake .none w X.putters).2 }, .ok ()) := by
  simp only [qWakeupPutters, M.bind_run, getQ_run]
  rw [setQW_queue _ _ hl, qWakeupLoop_wake, wake_setQW]; dsimp only
  simp only [M.bind_run, getQ_run, setQ_run']
  rw [setQW_queue _ _ (by rw [wake_queues]; exact hl), setQW_setQW]

/-! ## The items -/

/-- The order of the heap of a `PriorityQueue` (items are ints). -/
def ltB (a b : Int) : Bool := decide (a < b)

/-- `ys` is the content of the queue after `x` was put into `xs`: at the right end, or, for a
`PriorityQueue`, somewhere in the heap (which `_put` and `_get` keep one). -/
def Added : QKind → List Int → Int → List Int → Prop
  | .prio, xs, x, ys => Accel.IsHeap ltB xs → ys.Perm (x :: xs) ∧ Accel.IsHeap ltB ys
  | _, xs, x, ys => ys = xs ++ [x]

/-- `x` is the item that `get` takes from `xs`, and `ys` what stays: the oldest, the newest, or a
least one (of a heap, as `_put` and `_get` keep it). -/
def Taken : QKind → List Int → Int → List Int → Prop
  | .fifo, xs, x, ys => xs = x :: ys
  | .lifo, xs, x, ys => xs = ys ++ [x]
  | .prio, xs, x, ys => Accel.IsHeap ltB xs →
      xs.Perm (x :: ys) ∧ Accel.IsHeap ltB ys ∧ ∀ y ∈ ys, x ≤ y

theorem qPutRaw_added (X : QSt) (x : Int) :
    ∃ ys, Added X.kind X.items x ys ∧ qPutRaw X x = { X with items := ys } := by
  rcases X with ⟨k, m, its, g, p, u, fn, sd⟩
  cases k with
  | fifo => exact ⟨_, rfl, rfl⟩
  | lifo => exact ⟨_, rfl, rfl⟩
  | prio =>
    refine ⟨(CoreLibs.Misc.heappushP intLt its x).1, ?_, rfl⟩
    have e : intLt = fun a b => .ok (ltB a b) := rfl
    rw [e, CoreLibs.Misc.heappushP_pure]
    exact fun hh => (Accel.pyHeappush_correct Accel.strictWeak_int its x hh).symm

theorem qGetRaw_taken (X : QSt) (hn : X.items ≠ []) :
    ∃ ys, Taken X.kind X.items (qGetRaw X).2 ys ∧ (qGetRaw X).1 = { X with items := ys } := by
  rcases X with ⟨k, m, its, g, p, u, fn, sd⟩
  simp only at hn
  cases k with
  | fifo =>
    cases its with
    | nil => exact absurd rfl hn
    | cons a r => exact ⟨r, rfl, rfl⟩
  | lifo =>
    refine ⟨its.dropLast, ?_, rfl⟩
    show its = its.dropLast ++ [its.getLastD 0]
    obtain ⟨d, l, rfl⟩ : ∃ d l, its = d ++ [l] :=
      ⟨its.dropLast, its.getLast hn, (List.dropLast_concat_getLast hn).symm⟩
    simp
  | prio =>
    refine ⟨(CoreLibs.Misc.heappopP intLt its).1, fun hh => ?_, rfl⟩
    obtain ⟨v, h', h1, h2⟩ := CoreLibs.Misc.heappopP_pure ltB its hn
    obtain ⟨v2, h2', h3, h4, h5, h6⟩ := Accel.pyHeappop_correct Accel.strictWeak_int its hh hn
    have e : intLt = fun a b => .ok (ltB a b) := rfl
    have h3' : Accel.pyHeappop ltB its = .ok (v2, h2') := h3
    rw [h2] at h3'; cases h3'
    have hv : (qGetRaw ⟨.prio, m, its, g, p, u, fn, sd⟩).2 = v := by
      simp only [qGetRaw]; rw [e, h1]
    rw [hv, e, h1]
    refine ⟨h5.symm, h4, fun y hy => ?_⟩
    have := h6 y (h5.subset (List.mem_cons_of_mem _ hy))
    simpa using this

/-- `full()`: there is a bound and it is reached. -/
def IsFull (X : QSt) : Prop := 0 < X.maxsize ∧ X.maxsize ≤ X.items.length

theorem full_iff (X : QSt) : X.full = true ↔ IsFull X := by
  unfold QSt.full IsFull
  by_cases h : X.maxsize ≤ 0
  · rw [if_pos h]; simp; omega
  · rw [if_neg h]; simp; omega

/-! ## `Queue.put_nowait`, `Queue.get_nowait` -/

/-- The world after an item got the place: the item added, one more unfinished task, `join` blocked
again, and the first getter that is not done woken with `None` and out of the deque, with those
before it, which were done. -/
def Put (w : World) (q : Nat) (x : Int) (w' : World) : Prop :=
  ∃ ys, Added (w.queue q).kind (w.queue q).items x ys ∧
    w' = setQW (wake .none w (w.queue q).getters).1 q { w.queue q with
      items := ys, unfinished := (w.queue q).unfinished + 1,
      finished := { (w.queue q).finished with value := false },
      getters := (wake .none w (w.queue q).getters).2 }

/-- The world after `x` was taken: the first putter that is not done is woken with `None` and out of
the deque; the count of unfinished tasks is as before. -/
def Got (w : World) (q : Nat) (x : Int) (w' : World) : Prop :=
  ∃ ys, Taken (w.queue q).kind (w.queue q).items x ys ∧
    w' = setQW (wake .none w (w.queue q).putters).1 q { w.queue q with
      items := ys, putters := (wake .none w (w.queue q).putters).2 }

/-- **`Queue.put_nowait`** (`queues.py:156-170`): `QueueShutDown` for a queue that is shut down
(also a full one), else `QueueFull` for a full one, both with nothing changed, else `Put`. -/
def PutNowaitSpec (F : Nat → Int → M Unit) : Prop :=
  ∀ (w : World) (q : Nat) (x : Int), q < w.queues.length →
    ((w.queue q).isShutdown = true → F q x w = (w, .error .queueShutDown)) ∧
    ((w.queue q).isShutdown = false → IsFull (w.queue q) → F q x w = (w, .error .queueFull)) ∧
    ((w.queue q).isShutdown = false → ¬ IsFull (w.queue q) → ∃ w', Put w q x w' ∧ F q x w = (w', .ok ()))

/-- **`Queue.get_nowait`** (`queues.py:203-218`): for an empty queue `QueueShutDown` if it is shut
down, else `QueueEmpty`, with nothing changed; else `Got`, and the item is the result, also after
a shutdown. -/
def GetNowaitSpec (F : Nat → M Int) : Prop :=
  ∀ (w : World) (q : Nat), q < w.queues.length →
    ((w.queue q).items = [] → (w.queue q).isShutdown = true → F q w = (w, .error .queueShutDown)) ∧
    ((w.queue q).items = [] → (w.queue q).isShutdown = false → F q w = (w, .error .queueEmpty)) ∧
    ((w.queue q).items ≠ [] → ∃ x w', Got w q x w' ∧ F q w = (w', .ok x))

theorem putNowait_spec : PutNowaitSpec qPutNowait := by
  intro w q x hl
  refine ⟨fun hs => ?_, fun hs hf => ?_, fun hs hf => ?_⟩
  · simp only [qPutNowait, M.bind_run, getQ_run, hs, ite_true, M.throw_run]
  · have := (full_iff _).2 hf
    simp only [qPutNowait, M.bind_run, getQ_run, hs, this, ite_true, Bool.false_eq_true, ite_false,
      M.throw_run, M.pure_run]
  · have hf' : (w.queue q).full = false := by
      rw [← Bool.not_eq_true]; exact fun h => hf ((full_iff _).1 h)
    obtain ⟨ys, ha, he⟩ := qPutRaw_added (w.queue q) x
    refine ⟨_, ⟨ys, ha, rfl⟩, ?_⟩
    generalize hX : w.queue q = X at *
    rcases X with ⟨k, m, its, g, p, u, fn, sd⟩
    simp only at hs; subst hs
    simp only [qPutNowait, M.bind_run, getQ_run, hX, hf', Bool.false_eq_true, ite_false, M.pure_run,
      setQ_run', evClearQ_run]
    rw [he, setQW_queue _ _ hl, setQW_setQW]
    exact qWakeupGetters_wake q w ⟨k, m, ys, g, p, u + 1, { fn with value := false }, false⟩ hl

theorem getNowait_spec : GetNowaitSpec qGetNowait := by
  intro w q hl
  refine ⟨fun he hs => ?_, fun he hs => ?_, fun hn => ?_⟩
  · simp only [qGetNowait, M.bind_run, getQ_run, he, hs, List.isEmpty_nil, ite_true, M.throw_run]
  · simp only [qGetNowait, M.bind_run, getQ_run, he, hs, List.isEmpty_nil, ite_true,
      Bool.false_eq_true, ite_false, M.pure_run, M.throw_run]
  · have he : (w.queue q).items.isEmpty = false := by simpa using hn
    obtain ⟨ys, ht, e⟩ := qGetRaw_taken (w.queue q) hn
    refine ⟨_, _, ⟨ys, ht, rfl⟩, ?_⟩
    simp only [qGetNowait, M.bind_run, getQ_run, he, Bool.false_eq_true, ite_false, setQ_run', M.pure_run]
    rw [e, qWakeupPutters_wake q w _ hl]

/-! ## `Queue.put` and `Queue.get`, step by step -/

/-- A new future of `o` at the end of the futures; its number is `w.futs.length`. -/
def withFut (w : World) (o : Owner) : World := { w with futs := w.futs ++ [{ owner := o }] }

/-- `put(x)` from the test of its loop: a full queue that is shut down raises `QueueShutDown`; a
full one gets a fresh pending future at the end of `_putters`, on which the coroutine waits; any
other gives what `put_nowait` gives, and `None`. -/
def PutRun (w : World) (q : Nat) (x : Int) (r : World × Except Exc Susp) : Prop :=
  ((w.queue q).isShutdown = true → r = (w, .error .queueShutDown)) ∧
  ((w.queue q).isShutdown = false → IsFull (w.queue q) →
    r = (setQW (withFut w (.qput q)) q { w.queue q with putters := (w.queue q).putters ++ [w.futs.length] },
      .ok (.wait w.futs.length (.qPut q w.futs.length x)))) ∧
  ((w.queue q).isShutdown = false → ¬ IsFull (w.queue q) → ∃ w', Put w q x w' ∧ r = (w', .ok (.ret .none)))

/-- `get()` from the test of its loop, in the same way: only an empty queue raises or waits. -/
def GetRun (w : World) (q : Nat) (r : World × Except Exc Susp) : Prop :=
  ((w.queue q).items = [] → (w.queue q).isShutdown = true → r = (w, .error .queueShutDown)) ∧
  ((w.queue q).items = [] → (w.queue q).isShutdown = false →
    r = (setQW (withFut w (.qget q)) q { w.queue q with getters := (w.queue q).getters ++ [w.futs.length] },
      .ok (.wait w.futs.length (.qGet q w.futs.length)))) ∧
  ((w.queue q).items ≠ [] → ∃ x w', Got w q x w' ∧ r = (w', .ok (.ret (.int x))))

/-- **`Queue.put`** (`queues.py:125-154`). Started, it is `PutRun`. Resumed with the result of its
future it is `PutRun` again (the test is made again, for the room may be taken). Resumed with an
exception `e` (a cancellation, or any other that is thrown in), it raises `e`, its future has left
`_putters` if it was still there, and:
* a future that was still pending is cancelled now, and nobody is woken;
* one that was cancelled stays so, and nobody is woken;
* one that has a result (`get_nowait` had woken this `put`) passes the wake-up on, exactly if the
  queue is not full: the first putter that is not done gets `None`. -/
def PutSpec (start : Nat → Int → M Susp) (resume : Nat → Nat → Int → Option Exc → M Susp) : Prop :=
  ∀ (w : World) (q : Nat) (x : Int), q < w.queues.length →
    PutRun w q x (start q x w) ∧
    ∀ (f : Nat) (exc : Option Exc),
      (∀ v, awaited w f exc = .ok v → PutRun w q x (resume q f x exc w)) ∧
      (∀ e, awaited w f exc = .error e →
        let P := (w.queue q).putters.erase f
        ((w.fut f).st = .pending → f < w.futs.length → resume q f x exc w =
          (setQW (resolveW w f .cancelled) q { w.queue q with putters := P }, .error e)) ∧
        ((w.fut f).st = .cancelled → resume q f x exc w =
          (setQW w q { w.queue q with putters := P }, .error e)) ∧
        (∀ v, (w.fut f).st = .result v →
          (IsFull (w.queue q) → resume q f x exc w =
            (setQW w q { w.queue q with putters := P }, .error e)) ∧
          (¬ IsFull (w.queue q) → resume q f x exc w =
            (setQW (wake .none w P).1 q { w.queue q with putters := (wake .none w P).2 }, .error e))))

/-- **`Queue.get`** (`queues.py:172-201`), in the same way; the wake-up is passed on exactly if the
queue is not empty. -/
def GetSpec (start : Nat → M Susp) (resume : Nat → Nat → Option Exc → M Susp) : Prop :=
  ∀ (w : World) (q : Nat), q < w.queues.length →
    GetRun w q (start q w) ∧
    ∀ (f : Nat) (exc : Option Exc),
      (∀ v, awaited w f exc = .ok v → GetRun w q (resume q f exc w)) ∧
      (∀ e, awaited w f exc = .error e →
        let G := (w.queue q).getters.erase f
        ((w.fut f).st = .pending → f < w.futs.length → resume q f exc w =
          (setQW (resolveW w f .cancelled) q { w.queue q with getters := G }, .error e)) ∧
        ((w.fut f).st = .cancelled → resume q f exc w =
          (setQW w q { w.queue q with getters := G }, .error e)) ∧
        (∀ v, (w.fut f).st = .result v →
          ((w.queue q).items = [] → resume q f exc w =
            (setQW w q { w.queue q with getters := G }, .error e)) ∧
          ((w.queue q).items ≠ [] → resume q f exc w =
            (setQW (wake .none w G).1 q { w.queue q with getters := (wake .none w G).2 }, .error e))))

/-- `put_nowait` as the end of `put`. -/
theorem putRun_loop {q : Nat} {x : Int} {w : World} (hl : q < w.queues.length) {β}
    (k : Option Nat → M β) (r : β) (hk : ∀ w, k none w = (w, .ok r)) :
    ((w.queue q).isShutdown = true → (qPutLoop q x >>= k) w = (w, .error .queueShutDown)) ∧
    ((w.queue q).isShutdown = false → IsFull (w.queue q) → (qPutLoop q x >>= k) w =
      k (some w.futs.length) (setQW (withFut w (.qput q)) q
        { w.queue q with putters := (w.queue q).putters ++ [w.futs.length] })) ∧
    ((w.queue q).isShutdown = false → ¬ IsFull (w.queue q) →
      ∃ w', Put w q x w' ∧ (qPutLoop q x >>= k) w = (w', .ok r)) := by
  obtain ⟨p1, p2, p3⟩ := putNowait_spec w q x hl
  refine ⟨fun hs => ?_, fun hs hf => ?_, fun hs hf => ?_⟩
  · by_cases hf : (w.queue q).full = true
    · simp only [qPutLoop, M.bind_run, getQ_run, hf, hs, ite_true, M.throw_run]
    · simp only [qPutLoop, M.bind_run, getQ_run, hf, Bool.false_eq_true, ite_false, M.pure_run, p1 hs]
  · have hf' := (full_iff _).2 hf
    conv => lhs; simp only [qPutLoop, M.bind_run, getQ_run, hf', hs, ite_true, Bool.false_eq_true,
      ite_false, M.pure_run, newFut_run, setQ_run']
    rfl
  · have hf' : ¬ (w.queue q).full = true := fun h => hf ((full_iff _).1 h)
    obtain ⟨w', h1, h2⟩ := p3 hs hf
    refine ⟨w', h1, ?_⟩
    simp only [qPutLoop, M.bind_run, getQ_run, hf', Bool.false_eq_true, ite_false, M.pure_run, h2, hk]

theorem getRun_loop {q : Nat} {w : World} (hl : q < w.queues.length) {β}
    (k : Nat ⊕ Int → M β) (r : Int → β) (hk : ∀ i w, k (.inr i) w = (w, .ok (r i))) :
    ((w.queue q).items = [] → (w.queue q).isShutdown = true → (qGetLoop q >>= k) w = (w, .error .queueShutDown)) ∧
    ((w.queue q).items = [] → (w.queue q).isShutdown = false → (qGetLoop q >>= k) w =
      k (.inl w.futs.length) (setQW (withFut w (.qget q)) q
        { w.queue q with getters := (w.queue q).getters ++ [w.futs.length] })) ∧
    ((w.queue q).items ≠ [] → ∃ x w', Got w q x w' ∧ (qGetLoop q >>= k) w = (w', .ok (r x))) := by
  obtain ⟨-, -, p3⟩ := getNowait_spec w q hl
  refine ⟨fun he hs => ?_, fun he hs => ?_, fun hn => ?_⟩
  · simp only [qGetLoop, M.bind_run, getQ_run, he, hs, List.isEmpty_nil, Bool.and_self, ite_true, M.throw_run]
  · conv => lhs; simp only [qGetLoop, M.bind_run, getQ_run, he, hs, List.isEmpty_nil, Bool.false_and,
      ite_true, Bool.false_eq_true, ite_false, M.pure_run, newFut_run, setQ_run']
    rfl
  · have he : (w.queue q).items.isEmpty = false := by simpa using hn
    obtain ⟨x, w', h1, h2⟩ := p3 hn
    refine ⟨x, w', h1, ?_⟩
    simp only [qGetLoop, M.bind_run, getQ_run, he, Bool.false_eq_true, ite_false, M.pure_run, h2, hk]

theorem erase_dequeRemove (l : List Nat) (f : Nat) :
    dequeRemove l f = if f ∈ l then .ok (l.erase f) else .error (.valueError "deque.remove(x): x not in deque") := rfl

/-- `putter.cancel()` for a future of the world. -/
theorem futCancel_resolve (f : Nat) (w : World) :
    (futCancel f w).1 = if (w.fut f).st = .pending then resolveW w f .cancelled else w := by
  rw [futCancel_run]
  by_cases hp : (w.fut f).st = .pending
  · rw [if_pos hp, if_pos hp]
    by_cases hl : f < w.futs.length
    · rw [if_pos hl]; rfl
    · rw [if_neg hl]
      have hd : w.fut f = default := fut_oob w f (Nat.le_of_not_lt hl)
      have hs : ∀ x : Fut, w.futs.set f x = w.futs := fun x =>
        List.set_eq_of_length_le (Nat.le_of_not_lt hl)
      have hc : (w.fut f).cbs = [] := by rw [hd]; rfl
      simp only [resolveW, hs, hc, List.map_nil, List.append_nil]
  · rw [if_neg hp, if_neg hp]

theorem futCancel_ok (f : Nat) (w : World) : ∃ b, (futCancel f w).2 = .ok b := by
  rw [futCancel_run]; split <;> exact ⟨_, rfl⟩

theorem discard_cancel (f : Nat) (w : World) :
    (discard (futCancel f) : M Unit) w =
      (if (w.fut f).st = .pending then resolveW w f .cancelled else w, .ok ()) := by
  rw [discard_run, ← futCancel_resolve]
  obtain ⟨b, hb⟩ := futCancel_ok f w
  rcases h : futCancel f w with ⟨w1, r⟩
  rw [h] at hb; simp only at hb; subst hb; rfl

/-- `self._putters.remove(putter)` with its `except ValueError: pass`. -/
theorem removeP (w : World) (q f : Nat) :
    (match dequeRemove (w.queue q).putters f with
      | .ok ws => setQ q { w.queue q with putters := ws }
      | .error _ => pure ()) w = (setQW w q { w.queue q with putters := (w.queue q).putters.erase f }, .ok ()) := by
  rw [erase_dequeRemove]
  by_cases h : f ∈ (w.queue q).putters
  · rw [if_pos h]; rfl
  · rw [if_neg h, List.erase_of_not_mem h]
    show (w, _) = (setQW w q (w.queue q), _)
    rw [setQW_self]

theorem removeG (w : World) (q f : Nat) :
    (match dequeRemove (w.queue q).getters f with
      | .ok ws => setQ q { w.queue q with getters := ws }
      | .error _ => pure ()) w = (setQW w q { w.queue q with getters := (w.queue q).getters.erase f }, .ok ()) := by
  rw [erase_dequeRemove]
  by_cases h : f ∈ (w.queue q).getters
  · rw [if_pos h]; rfl
  · rw [if_neg h, List.erase_of_not_mem h]
    show (w, _) = (setQW w q (w.queue q), _)
    rw [setQW_self]

theorem resolveW_done (w : World) (f : Nat) (hl : f < w.futs.length) :
    ((resolveW w f .cancelled).fut f).isCancelled = true := by
  rw [resolveW_fut _ _ _ _ hl, if_pos rfl]; rfl

theorem asleep_oob (w : World) (g : Nat) (s : FSt) (hl : ¬ g < w.futs.length) :
    resolveW w g s = w := by
  have hd : w.fut g = default := fut_oob w g (Nat.le_of_not_lt hl)
  have hs : ∀ x : Fut, w.futs.set g x = w.futs := fun x => List.set_eq_of_length_le (Nat.le_of_not_lt hl)
  have hc : (w.fut g).cbs = [] := by rw [hd]; rfl
  simp only [resolveW, hs, hc, List.map_nil, List.append_nil]

/-- The `except:` clause of `put` (`queues.py:140-153`) in closed form. -/
theorem qPutExcept_run (w : World) (q f : Nat) (e : Exc) (hl : q < w.queues.length) :
    let P := (w.queue q).putters.erase f
    ((w.fut f).st = .pending → ¬ f < w.futs.length → ∃ W X, W.queues = w.queues ∧
      X.kind = (w.queue q).kind ∧ X.items = (w.queue q).items ∧ qPutExcept q f e w = (setQW W q X, .error e)) ∧
    ((w.fut f).st = .pending → f < w.futs.length → qPutExcept q f e w =
      (setQW (resolveW w f .cancelled) q { w.queue q with putters := P }, .error e)) ∧
    ((w.fut f).st = .cancelled → qPutExcept q f e w =
      (setQW w q { w.queue q with putters := P }, .error e)) ∧
    (∀ v, (w.fut f).st = .result v →
      (IsFull (w.queue q) → qPutExcept q f e w = (setQW w q { w.queue q with putters := P }, .error e)) ∧
      (¬ IsFull (w.queue q) → qPutExcept q f e w =
        (setQW (wake .none w P).1 q { w.queue q with putters := (wake .none w P).2 }, .error e))) := by
  intro P
  have tail : ∀ (w1 : World) (X : QSt), q < w1.queues.length →
      (do if !(← getQ q).full && !(← getFut f).isCancelled then qWakeupPutters q
          throw e : M Unit) (setQW w1 q X) =
        (if (!X.full && !(w1.fut f).isCancelled) = true then
          setQW (wake .none w1 X.putters).1 q { X with putters := (wake .none w1 X.putters).2 }
         else setQW w1 q X, .error e) := by
    intro w1 X hl1
    simp only [M.bind_run, getQ_run, getFut_run, fut_setQW]
    rw [setQW_queue _ _ hl1]
    by_cases hc : (!X.full && !(w1.fut f).isCancelled) = true
    · simp only [hc, ite_true, M.bind_run]
      rw [qWakeupPutters_wake q w1 _ hl1]; rfl
    · simp only [hc, ite_false, M.pure_run, Bool.false_eq_true]; rfl
  have key : ∀ w1 : World, q < w1.queues.length →
      (do let x ← getQ q
          match dequeRemove x.putters f with
          | .ok ws => setQ q { x with putters := ws }
          | .error _ => pure ()
          if !(← getQ q).full && !(← getFut f).isCancelled then qWakeupPutters q
          throw e : M Unit) w1 =
        (if (!(w1.queue q).full && !(w1.fut f).isCancelled) = true then
          setQW (wake .none w1 ((w1.queue q).putters.erase f)).1 q { w1.queue q with
            putters := (wake .none w1 ((w1.queue q).putters.erase f)).2 }
         else setQW w1 q { w1.queue q with putters := (w1.queue q).putters.erase f }, .error e) := by
    intro w1 hl1
    have T := tail w1 { w1.queue q with putters := (w1.queue q).putters.erase f } hl1
    by_cases h : f ∈ (w1.queue q).putters
    · refine Eq.trans ?_ T
      rw [M.bind_run, getQ_run]
      simp only [dequeRemove, h, ite_true]
      rfl
    · refine Eq.trans ?_ T
      rw [M.bind_run, getQ_run]
      simp only [dequeRemove, h, ite_false]
      have e1 : setQW w1 q { w1.queue q with putters := (w1.queue q).putters.erase f } = w1 := by
        rw [List.erase_of_not_mem h]; exact setQW_self w1 q
      rw [e1]
  have hun : qPutExcept q f e w =
      (do let x ← getQ q
          match dequeRemove x.putters f with
          | .ok ws => setQ q { x with putters := ws }
          | .error _ => pure ()
          if !(← getQ q).full && !(← getFut f).isCancelled then qWakeupPutters q
          throw e : M Unit) (if (w.fut f).st = .pending then resolveW w f .cancelled else w) := by
    unfold qPutExcept
    rw [M.bind_run, discard_cancel]; rfl
  refine ⟨fun hp hf => ?_, fun hp hf => ?_, fun hp => ?_, fun v hp => ⟨fun hF => ?_, fun hF => ?_⟩⟩
  · rw [if_pos hp, asleep_oob _ _ _ hf] at hun
    have h := hun.trans (key w hl)
    split at h
    · exact ⟨_, _, wake_queues _ _ _, by rfl, by rfl, h⟩
    · exact ⟨_, _, by rfl, by rfl, by rfl, h⟩
  · rw [if_pos hp] at hun
    refine (hun.trans (key (resolveW w f .cancelled) hl)).trans ?_
    rw [if_neg (by rw [resolveW_done w f hf]; simp)]; rfl
  · rw [if_neg (by rw [hp]; decide)] at hun
    refine (hun.trans (key w hl)).trans ?_
    rw [if_neg (by simp [Fut.isCancelled, hp])]
  · rw [if_neg (by rw [hp]; simp)] at hun
    refine (hun.trans (key w hl)).trans ?_
    rw [if_neg (by rw [(full_iff _).2 hF]; simp)]
  · have : (w.queue q).full = false := by
      rw [← Bool.not_eq_true]; exact fun h => hF ((full_iff _).1 h)
    rw [if_neg (by rw [hp]; simp)] at hun
    refine (hun.trans (key w hl)).trans ?_
    rw [if_pos (by simp [Fut.isCancelled, hp, this])]

/-- The `except:` clause of `get` (`queues.py:187-200`) in closed form. -/
theorem qGetExcept_run (w : World) (q f : Nat) (e : Exc) (hl : q < w.queues.length) :
    let G := (w.queue q).getters.erase f
    ((w.fut f).st = .pending → ¬ f < w.futs.length → ∃ W X, W.queues = w.queues ∧
      X.kind = (w.queue q).kind ∧ X.items = (w.queue q).items ∧ qGetExcept q f e w = (setQW W q X, .error e)) ∧
    ((w.fut f).st = .pending → f < w.futs.length → qGetExcept q f e w =
      (setQW (resolveW w f .cancelled) q { w.queue q with getters := G }, .error e)) ∧
    ((w.fut f).st = .cancelled → qGetExcept q f e w =
      (setQW w q { w.queue q with getters := G }, .error e)) ∧
    (∀ v, (w.fut f).st = .result v →
      ((w.queue q).items = [] → qGetExcept q f e w = (setQW w q { w.queue q with getters := G }, .error e)) ∧
      ((w.queue q).items ≠ [] → qGetExcept q f e w =
        (setQW (wake .none w G).1 q { w.queue q with getters := (wake .none w G).2 }, .error e))) := by
  intro G
  have tail : ∀ (w1 : World) (X : QSt), q < w1.queues.length →
      (do if !(← getQ q).items.isEmpty && !(← getFut f).isCancelled then qWakeupGetters q
          throw e : M Unit) (setQW w1 q X) =
        (if (!X.items.isEmpty && !(w1.fut f).isCancelled) = true then
          setQW (wake .none w1 X.getters).1 q { X with getters := (wake .none w1 X.getters).2 }
         else setQW w1 q X, .error e) := by
    intro w1 X hl1
    simp only [M.bind_run, getQ_run, getFut_run, fut_setQW]
    rw [setQW_queue _ _ hl1]
    by_cases hc : (!X.items.isEmpty && !(w1.fut f).isCancelled) = true
    · simp only [hc, ite_true, M.bind_run]
      rw [qWakeupGetters_wake q w1 _ hl1]; rfl
    · simp only [hc, ite_false, M.pure_run, Bool.false_eq_true]; rfl
  have key : ∀ w1 : World, q < w1.queues.length →
      (do let x ← getQ q
          match dequeRemove x.getters f with
          | .ok ws => setQ q { x with getters := ws }
          | .error _ => pure ()
          if !(← getQ q).items.isEmpty && !(← getFut f).isCancelled then qWakeupGetters q
          throw e : M Unit) w1 =
        (if (!(w1.queue q).items.isEmpty && !(w1.fut f).isCancelled) = true then
          setQW (wake .none w1 ((w1.queue q).getters.erase f)).1 q { w1.queue q with
            getters := (wake .none w1 ((w1.queue q).getters.erase f)).2 }
         else setQW w1 q { w1.queue q with getters := (w1.queue q).getters.erase f }, .error e) := by
    intro w1 hl1
    have T := tail w1 { w1.queue q with getters := (w1.queue q).getters.erase f } hl1
    by_cases h : f ∈ (w1.queue q).getters
    · refine Eq.trans ?_ T
      rw [M.bind_run, getQ_run]
      simp only [dequeRemove, h, ite_true]
      rfl
    · refine Eq.trans ?_ T
      rw [M.bind_run, getQ_run]
      simp only [dequeRemove, h, ite_false]
      have e1 : setQW w1 q { w1.queue q with getters := (w1.queue q).getters.erase f } = w1 := by
        rw [List.erase_of_not_mem h]; exact setQW_self w1 q
      rw [e1]
  have hun : qGetExcept q f e w =
      (do let x ← getQ q
          match dequeRemove x.getters f with
          | .ok ws => setQ q { x with getters := ws }
          | .error _ => pure ()
          if !(← getQ q).items.isEmpty && !(← getFut f).isCancelled then qWakeupGetters q
          throw e : M Unit) (if (w.fut f).st = .pending then resolveW w f .cancelled else w) := by
    unfold qGetExcept
    rw [M.bind_run, discard_cancel]; rfl
  refine ⟨fun hp hf => ?_, fun hp hf => ?_, fun hp => ?_, fun v hp => ⟨fun hF => ?_, fun hF => ?_⟩⟩
  · rw [if_pos hp, asleep_oob _ _ _ hf] at hun
    have h := hun.trans (key w hl)
    split at h
    · exact ⟨_, _, wake_queues _ _ _, by rfl, by rfl, h⟩
    · exact ⟨_, _, by rfl, by rfl, by rfl, h⟩
  · rw [if_pos hp] at hun
    refine (hun.trans (key (resolveW w f .cancelled) hl)).trans ?_
    rw [if_neg (by rw [resolveW_done w f hf]; simp)]; rfl
  · rw [if_neg (by rw [hp]; decide)] at hun
    refine (hun.trans (key w hl)).trans ?_
    rw [if_neg (by simp [Fut.isCancelled, hp])]
  · rw [if_neg (by rw [hp]; simp)] at hun
    refine (hun.trans (key w hl)).trans ?_
    rw [if_neg (by rw [hF]; simp)]
  · have : (w.queue q).items.isEmpty = false := by simpa using hF
    rw [if_neg (by rw [hp]; simp)] at hun
    refine (hun.trans (key w hl)).trans ?_
    rw [if_pos (by simp [Fut.isCancelled, hp, this])]

theorem put_spec : PutSpec (fun q x => opStart 0 (.qPut q x)) (fun q f x exc => resumeFrame (.qPut q f x) exc) := by
  intro w q x hl
  have run : ∀ (m : M Susp), m = (qPutLoop q x >>= fun
        | none => pure (Susp.ret .none)
        | some g => pure (Susp.wait g (.qPut q g x))) → PutRun w q x (m w) := by
    intro m hm; subst hm
    exact putRun_loop hl _ (Susp.ret .none) (fun _ => rfl)
  refine ⟨run _ rfl, fun f exc => ⟨fun v hv => ?_, fun e he => ?_⟩⟩
  · have : resumeFrame (.qPut q f x) exc w = (qPutLoop q x >>= fun
        | none => pure (Susp.ret .none)
        | some g => pure (Susp.wait g (.qPut q g x)) : M Susp) w := by
      simp only [resumeFrame]
      rw [M.bind_run, capture_run, awaitResume_awaited, hv]
      rfl
    show PutRun w q x (resumeFrame (.qPut q f x) exc w)
    rw [this]; exact run _ rfl
  · have hr : resumeFrame (.qPut q f x) exc w =
        match qPutExcept q f e w with
        | (w', .ok _) => (w', .ok .bare)
        | (w', .error e) => (w', .error e) := by
      simp only [resumeFrame]
      rw [M.bind_run, capture_run, awaitResume_awaited, he]
      dsimp only
      rw [M.bind_run]
      split <;> simp_all
    obtain ⟨-, h1, h2, h3⟩ := qPutExcept_run w q f e hl
    refine ⟨fun hp hf => hr.trans ?_, fun hp => hr.trans ?_, fun v hp => ⟨fun hF => hr.trans ?_, fun hF => hr.trans ?_⟩⟩
    · rw [h1 hp hf]
    · rw [h2 hp]
    · rw [(h3 v hp).1 hF]
    · rw [(h3 v hp).2 hF]

theorem get_spec : GetSpec (fun q => opStart 0 (.qGet q)) (fun q f exc => resumeFrame (.qGet q f) exc) := by
  intro w q hl
  have run : ∀ (m : M Susp), m = (qGetLoop q >>= fun
        | .inr v => pure (Susp.ret (.int v))
        | .inl g => pure (Susp.wait g (.qGet q g))) → GetRun w q (m w) := by
    intro m hm; subst hm
    exact getRun_loop hl _ (fun x => Susp.ret (.int x)) (fun _ _ => rfl)
  refine ⟨run _ rfl, fun f exc => ⟨fun v hv => ?_, fun e he => ?_⟩⟩
  · have : resumeFrame (.qGet q f) exc w = (qGetLoop q >>= fun
        | .inr v => pure (Susp.ret (.int v))
        | .inl g => pure (Susp.wait g (.qGet q g)) : M Susp) w := by
      simp only [resumeFrame]
      rw [M.bind_run, capture_run, awaitResume_awaited, hv]
      rfl
    show GetRun w q (resumeFrame (.qGet q f) exc w)
    rw [this]; exact run _ rfl
  · have hr : resumeFrame (.qGet q f) exc w =
        match qGetExcept q f e w with
        | (w', .ok _) => (w', .ok .bare)
        | (w', .error e) => (w', .error e) := by
      simp only [resumeFrame]
      rw [M.bind_run, capture_run, awaitResume_awaited, he]
      dsimp only
      rw [M.bind_run]
      split <;> simp_all
    obtain ⟨-, h1, h2, h3⟩ := qGetExcept_run w q f e hl
    refine ⟨fun hp hf => hr.trans ?_, fun hp => hr.trans ?_, fun v hp => ⟨fun hF => hr.trans ?_, fun hF => hr.trans ?_⟩⟩
    · rw [h1 hp hf]
    · rw [h2 hp]
    · rw [(h3 v hp).1 hF]
    · rw [(h3 v hp).2 hF]

/-- For a future that is not one of the world (which no coroutine has), only what the laws need. -/
theorem putOob_run (w : World) (q : Nat) (x : Int) (f : Nat) (exc : Option Exc) (e : Exc) (hl : q < w.queues.length)
    (he : awaited w f exc = .error e) (hp : (w.fut f).st = .pending) (hf : ¬ f < w.futs.length) :
    ∃ W X, W.queues = w.queues ∧ X.kind = (w.queue q).kind ∧ X.items = (w.queue q).items ∧
      resumeFrame (.qPut q f x) exc w = (setQW W q X, .error e) := by
  obtain ⟨W, X, h1, h2, h3, h⟩ := (qPutExcept_run w q f e hl).1 hp hf
  refine ⟨W, X, h1, h2, h3, ?_⟩
  simp only [resumeFrame]
  rw [M.bind_run, capture_run, awaitResume_awaited, he]
  dsimp only
  rw [M.bind_run, h]

theorem getOob_run (w : World) (q : Nat) (f : Nat) (exc : Option Exc) (e : Exc) (hl : q < w.queues.length)
    (he : awaited w f exc = .error e) (hp : (w.fut f).st = .pending) (hf : ¬ f < w.futs.length) :
    ∃ W X, W.queues = w.queues ∧ X.kind = (w.queue q).kind ∧ X.items = (w.queue q).items ∧
      resumeFrame (.qGet q f) exc w = (setQW W q X, .error e) := by
  obtain ⟨W, X, h1, h2, h3, h⟩ := (qGetExcept_run w q f e hl).1 hp hf
  refine ⟨W, X, h1, h2, h3, ?_⟩
  simp only [resumeFrame]
  rw [M.bind_run, capture_run, awaitResume_awaited, he]
  dsimp only
  rw [M.bind_run, h]

end PyLean.AsyncioLocks
