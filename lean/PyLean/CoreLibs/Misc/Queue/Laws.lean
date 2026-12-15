import PyLean.CoreLibs.Misc.Queue.Props

/-!
Whole-body laws of `Queue.put`, `Queue.get` and the five `_PySimpleQueue` methods that block or
change state (Lib/queue.py:137-215, :325-371), over every queue organization, every state, every
`bool(block)` outcome, every `int`/`float` timeout and every world (clock readings and what other
threads leave behind each wait). Each law fixes the result, the exception and the whole state after
the call, branch by branch in the source's order, loops included step by step; the concrete
instances were run on CPython 3.15.2 with the same clock and wakes (`corelibs_diff.py`, misc.queue).
-/

namespace PyLean.CoreLibs.Misc.Queue

open PyLean PyLean.Accel PyLean.CoreLibs.Misc PyLean.Binary64

variable {α ρ : Type}

/-- What `put` and `get` do once their wait ended: the tail on the state the wait left, or the
wait's exception with that state. -/
def afterWait {β : Type} (tail : Q ρ → Q ρ × Py β) : Q ρ × Py Unit → Q ρ × Py β
  | (q', .ok ()) => tail q'
  | (q', .error e) => (q', .error e)

/-- The step equations of the untimed loop `while blocked: wait(); if stop: raise ShutDown`. -/
def UntimedLoopLaw (blocked stop : Q ρ → Bool) : Prop :=
  ∀ (ws : List (Q ρ)) (q q' : Q ρ),
    (blocked q = false → waitLoop blocked stop ws q = (q, .ok ())) ∧
    (blocked q = true → waitLoop blocked stop [] q = (q, .error blocksForever)) ∧
    (blocked q = true → stop q' = true → waitLoop blocked stop (q' :: ws) q = (q', .error shutDown)) ∧
    (blocked q = true → stop q' = false →
      waitLoop blocked stop (q' :: ws) q = waitLoop blocked stop ws q')

/-- The step equations of the timed loop: `remaining = endtime - time()` with a fresh reading each
pass, `remaining <= 0.0` raises `exc`, else `wait(remaining)` (its exception, after the other
threads ran), then `stop`, then the next pass. -/
def TimedLoopLaw (blocked stop : Q ρ → Bool) (exc : PyExc) : Prop :=
  ∀ (endtime c : F64) (cs : List F64) (ws : List (Q ρ)) (q : Q ρ),
    (blocked q = false → timedLoop blocked stop exc endtime cs ws q = (q, .ok ())) ∧
    (blocked q = true → timedLoop blocked stop exc endtime [] ws q = (q, .error clockOut)) ∧
    (blocked q = true → F64.le (F64.sub endtime c) z64 = true →
      timedLoop blocked stop exc endtime (c :: cs) ws q = (q, .error exc)) ∧
    (blocked q = true → F64.le (F64.sub endtime c) z64 = false →
      timedLoop blocked stop exc endtime (c :: cs) ws q =
        match condWait (some (.flt (F64.sub endtime c))) with
        | .error e => ((wake ws q).1, .error e)
        | .ok () =>
          if stop (wake ws q).1 then ((wake ws q).1, .error shutDown)
          else timedLoop blocked stop exc endtime cs (wake ws q).2 (wake ws q).1)

/-- The blocking branch: `timeout is None` is the untimed loop on the world's wakes; a negative
timeout raises before `time()` is read; else `endtime = time() + timeout` (the first reading, an
`OverflowError` from an `int` too large for a float) and the timed loop on the remaining readings. -/
def WaitForLaw (blocked stop : Q ρ → Bool) (exc : PyExc) : Prop :=
  ∀ (w : World (Q ρ)) (q : Q ρ) (t : TO) (c : F64) (cs : List F64),
    waitFor blocked stop exc w q none = waitLoop blocked stop w.wakes q ∧
    (t.ltZero = true → waitFor blocked stop exc w q (some t) = (q, .error negTimeout)) ∧
    (t.ltZero = false → waitFor blocked stop exc ⟨[], w.wakes⟩ q (some t) = (q, .error clockOut)) ∧
    (t.ltZero = false → waitFor blocked stop exc ⟨c :: cs, w.wakes⟩ q (some t) =
      match addTO c t with
      | .error e => (q, .error e)
      | .ok endtime => timedLoop blocked stop exc endtime cs w.wakes q)

theorem untimedLoopLaw (blocked stop : Q ρ → Bool) : UntimedLoopLaw blocked stop := by
  intro ws q q'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; unfold waitLoop; simp [h]
  · intro h; unfold waitLoop; simp [h]
  · intro h h'; unfold waitLoop; simp [h, h']
  · intro h h'
    conv => lhs; unfold waitLoop
    simp [h, h']

theorem timedLoopLaw (blocked stop : Q ρ → Bool) (exc : PyExc) : TimedLoopLaw blocked stop exc := by
  intro endtime c cs ws q
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; unfold timedLoop; simp [h]
  · intro h; unfold timedLoop; simp [h]
  · intro h h'; unfold timedLoop; simp [h, h']
  · intro h h'
    conv => lhs; unfold timedLoop
    simp only [h, h', if_true, Bool.false_eq_true, if_false]
    rcases hw : wake ws q with ⟨q1, ws1⟩
    simp only
    cases condWait (some (.flt (F64.sub endtime c))) <;> rfl

theorem waitForLaw (blocked stop : Q ρ → Bool) (exc : PyExc) : WaitForLaw blocked stop exc := by
  intro w q t c cs
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro h; simp [waitFor, h]
  · intro h; simp [waitFor, h]
  · intro h; simp only [waitFor, h, Bool.false_eq_true, if_false]; rfl

/-! ### `Queue.put` -/

/-- `Queue.put(item, block, timeout)`, Lib/queue.py:137-175, for every organization `I`, world, state,
`bool(block)` outcome and timeout: `ShutDown` first; an unbounded queue (`maxsize <= 0`) stores at
once without evaluating `bool(block)` or the timeout or reading the clock; `bool(block)`'s exception
next; with `block` false `Full` exactly when `qsize() >= maxsize`; with `block` true the wait of
`WaitForLaw` with the test `qsize() >= maxsize` and `ShutDown` after each wait, then the store on the
state the wait left. The store (`putTail`) is `_put`, then `unfinished_tasks += 1`, or `_put`'s
exception with the count unchanged. The loops are fixed by `UntimedLoopLaw` and `TimedLoopLaw`.
Witnesses run on 3.15.2: on a full `Queue(1)` holding `0` with readings `[0.0, 0.0]` and no other
thread, `put(1, True, 10**10)` raises `OverflowError('timestamp out of range for C PyTime_t')` from
`wait(1e10)`, `float('inf')` the same, NaN `ValueError('Invalid value NaN (not a number)')`,
`10**400` `OverflowError('int too large to convert to float')`; `put(1, True, 0.5)` with readings
`[0.0, 0.5]` raises `Full` (remaining exactly `0.0`); with readings `[0.0, 0.25]` and a wake that
empties the queue it stores `1` and counts it on that state; with a wake that shuts the queue down,
`ShutDown`; untimed with a wake that still leaves the queue full and none after, it blocks forever;
a raising `bool(block)` raises on a bounded queue and is never evaluated on an unbounded one. -/
def QueuePutLaw : Prop :=
  (∀ (α ρ : Type) (I : Impl α ρ) (w : World (Q ρ)) (q : Q ρ) (x : α) (b : Py Bool) (t : Option TO),
    (q.isShutdown = true → put I w q x b t = (q, .error shutDown)) ∧
    (q.isShutdown = false → q.maxsize ≤ 0 → put I w q x b t = putTail I q x) ∧
    (∀ e, q.isShutdown = false → q.maxsize > 0 → put I w q x (.error e) t = (q, .error e)) ∧
    (q.isShutdown = false → q.maxsize > 0 → put I w q x (.ok false) t =
      if (I.qsize q.queue : Int) ≥ q.maxsize then (q, .error full) else putTail I q x) ∧
    (q.isShutdown = false → q.maxsize > 0 → put I w q x (.ok true) t =
      afterWait (fun q' => putTail I q' x) (waitFor (putBlocked I) putStop full w q t)) ∧
    (∀ r, I.put q.queue x = (r, .ok ()) →
      putTail I q x = ({ q with queue := r, unfinished := q.unfinished + 1 }, .ok ())) ∧
    (∀ r e, I.put q.queue x = (r, .error e) → putTail I q x = ({ q with queue := r }, .error e)) ∧
    WaitForLaw (putBlocked I) putStop full ∧ UntimedLoopLaw (putBlocked I) putStop ∧
    TimedLoopLaw (putBlocked I) putStop full) ∧
  -- witnesses (`Queue(1)` holding `[0]`, items `Nat`)
  let q0 : Q (List Nat) := { maxsize := 1, queue := [0], unfinished := 1, isShutdown := false }
  let z := F64.ofInt 0
  let w2 : World (Q (List Nat)) := ⟨[z, z], []⟩
  put fifo w2 q0 1 (.ok true) (some (.int (10 ^ 10))) = (q0, .error pytimeOverflow) ∧
  put fifo w2 q0 1 (.ok true) (some (.flt (F64.inf false))) = (q0, .error pytimeOverflow) ∧
  put fifo w2 q0 1 (.ok true) (some (.flt F64.qnan)) =
    (q0, .error (.valueError "Invalid value NaN (not a number)")) ∧
  put fifo w2 q0 1 (.ok true) (some (.int (10 ^ 400))) =
    (q0, .error (.overflowError "int too large to convert to float")) ∧
  put fifo ⟨[z, F64.ofRat (1 / 2)], []⟩ q0 1 (.ok true) (some (.flt (F64.ofRat (1 / 2)))) =
    (q0, .error full) ∧
  put fifo ⟨[z, F64.ofRat (1 / 4)], [{ q0 with queue := [] }]⟩ q0 1 (.ok true)
      (some (.flt (F64.ofRat (1 / 2)))) =
    ({ q0 with queue := [1], unfinished := 2 }, .ok ()) ∧
  put fifo ⟨[z, F64.ofRat (1 / 4)], [{ q0 with isShutdown := true }]⟩ q0 1 (.ok true)
      (some (.flt (F64.ofRat (1 / 2)))) =
    ({ q0 with isShutdown := true }, .error shutDown) ∧
  put fifo ⟨[], [{ q0 with queue := [7] }]⟩ q0 1 (.ok true) none =
    ({ q0 with queue := [7] }, .error blocksForever) ∧
  put fifo ⟨[], [{ q0 with queue := [] }]⟩ q0 1 (.ok true) none =
    ({ q0 with queue := [1], unfinished := 2 }, .ok ()) ∧
  put fifo noWorld q0 1 (.error (.named "ZeroDivisionError" "division by zero")) none =
    (q0, .error (.named "ZeroDivisionError" "division by zero")) ∧
  put fifo noWorld { q0 with maxsize := 0 } 1 (.error (.named "ZeroDivisionError" "division by zero"))
      none =
    ({ q0 with maxsize := 0, queue := [0, 1], unfinished := 2 }, .ok ())

theorem put_general (I : Impl α ρ) (w : World (Q ρ)) (q : Q ρ) (x : α) (b : Py Bool) (t : Option TO) :
    (q.isShutdown = true → put I w q x b t = (q, .error shutDown)) ∧
    (q.isShutdown = false → q.maxsize ≤ 0 → put I w q x b t = putTail I q x) ∧
    (∀ e, q.isShutdown = false → q.maxsize > 0 → put I w q x (.error e) t = (q, .error e)) ∧
    (q.isShutdown = false → q.maxsize > 0 → put I w q x (.ok false) t =
      if (I.qsize q.queue : Int) ≥ q.maxsize then (q, .error full) else putTail I q x) ∧
    (q.isShutdown = false → q.maxsize > 0 → put I w q x (.ok true) t =
      afterWait (fun q' => putTail I q' x) (waitFor (putBlocked I) putStop full w q t)) ∧
    (∀ r, I.put q.queue x = (r, .ok ()) →
      putTail I q x = ({ q with queue := r, unfinished := q.unfinished + 1 }, .ok ())) ∧
    (∀ r e, I.put q.queue x = (r, .error e) → putTail I q x = ({ q with queue := r }, .error e)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; simp [put, h]
  · intro h1 h2
    have : ¬ q.maxsize > 0 := by omega
    simp [put, h1, this]
  · intro e h1 h2; simp [put, h1, h2]
  · intro h1 h2; simp [put, h1, h2]
  · intro h1 h2
    simp only [put, h1, h2, Bool.false_eq_true, if_false, if_true]
    rcases waitFor (putBlocked I) putStop full w q t with ⟨q', _ | _⟩ <;> rfl
  · intro r h; simp [putTail, h]
  · intro r e h; simp [putTail, h]

set_option maxRecDepth 100000 in
theorem queuePutLaw_proven : QueuePutLaw := by
  refine ⟨fun α ρ I w q x b t =>
    ⟨(put_general I w q x b t).1, (put_general I w q x b t).2.1, (put_general I w q x b t).2.2.1,
     (put_general I w q x b t).2.2.2.1, (put_general I w q x b t).2.2.2.2.1,
     (put_general I w q x b t).2.2.2.2.2.1, (put_general I w q x b t).2.2.2.2.2.2,
     waitForLaw _ _ _, untimedLoopLaw _ _, timedLoopLaw _ _ _⟩, ?_⟩
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-! ### `Queue.get` -/

/-- `Queue.get(block, timeout)`, Lib/queue.py:177-215, for every organization, world, state, `bool(block)`
outcome and timeout: `ShutDown` first when shut down and empty; `bool(block)`'s exception next (so
a shut-down queue that still holds items is drained); with `block` false `Empty` exactly when
`qsize() == 0`, else `_get`; with `block` true the wait of `WaitForLaw` with the test
`not qsize()` and `ShutDown` after a wait that left the queue shut down and empty, then `_get` on
the state the wait left (its exception included; `unfinished_tasks` is not touched). Witnesses run on
3.15.2, on an empty `Queue()` with readings `[0.0, 0.0]` and no other thread: `get(True, 10**10)`
raises `OverflowError('timestamp out of range for C PyTime_t')`, `float('inf')` the same, NaN
`ValueError('Invalid value NaN (not a number)')`; `get(True, 0.5)` with readings `[0.0, 0.5]` raises
`Empty`; with `[0.0, 0.25]` and a wake that puts `5`, returns `5`; with a wake that shuts down and
leaves it empty, `ShutDown`; with a wake that shuts down but leaves `5`, returns `5`; `get(True, -1)`
on a queue holding `5` raises the `ValueError`. -/
def QueueGetLaw : Prop :=
  (∀ (α ρ : Type) (I : Impl α ρ) (w : World (Q ρ)) (q : Q ρ) (b : Py Bool) (t : Option TO),
    (q.isShutdown = true → I.qsize q.queue = 0 → get I w q b t = (q, .error shutDown)) ∧
    (∀ e, ¬(q.isShutdown = true ∧ I.qsize q.queue = 0) → get I w q (.error e) t = (q, .error e)) ∧
    (¬(q.isShutdown = true ∧ I.qsize q.queue = 0) → get I w q (.ok false) t =
      if I.qsize q.queue = 0 then (q, .error empty) else getTail I q) ∧
    (¬(q.isShutdown = true ∧ I.qsize q.queue = 0) → get I w q (.ok true) t =
      afterWait (getTail I) (waitFor (getBlocked I) (getStop I) empty w q t)) ∧
    (∀ r v, I.get q.queue = (r, v) → getTail I q = ({ q with queue := r }, v)) ∧
    WaitForLaw (getBlocked I) (getStop I) empty ∧ UntimedLoopLaw (getBlocked I) (getStop I) ∧
    TimedLoopLaw (getBlocked I) (getStop I) empty) ∧
  let e0 : Q (List Nat) := { maxsize := 0, queue := [], unfinished := 0, isShutdown := false }
  let z := F64.ofInt 0
  let w2 : World (Q (List Nat)) := ⟨[z, z], []⟩
  get fifo w2 e0 (.ok true) (some (.int (10 ^ 10))) = (e0, .error pytimeOverflow) ∧
  get fifo w2 e0 (.ok true) (some (.flt (F64.inf false))) = (e0, .error pytimeOverflow) ∧
  get fifo w2 e0 (.ok true) (some (.flt F64.qnan)) =
    (e0, .error (.valueError "Invalid value NaN (not a number)")) ∧
  get fifo ⟨[z, F64.ofRat (1 / 2)], []⟩ e0 (.ok true) (some (.flt (F64.ofRat (1 / 2)))) =
    (e0, .error empty) ∧
  get fifo ⟨[z, F64.ofRat (1 / 4)], [{ e0 with queue := [5], unfinished := 1 }]⟩ e0 (.ok true)
      (some (.flt (F64.ofRat (1 / 2)))) =
    ({ e0 with queue := [], unfinished := 1 }, .ok 5) ∧
  get fifo ⟨[z, F64.ofRat (1 / 4)], [{ e0 with isShutdown := true }]⟩ e0 (.ok true)
      (some (.flt (F64.ofRat (1 / 2)))) =
    ({ e0 with isShutdown := true }, .error shutDown) ∧
  get fifo ⟨[z, F64.ofRat (1 / 4)], [{ e0 with isShutdown := true, queue := [5] }]⟩ e0 (.ok true)
      (some (.flt (F64.ofRat (1 / 2)))) =
    ({ e0 with isShutdown := true }, .ok 5) ∧
  get fifo noWorld { e0 with queue := [5] } (.ok true) (some (.int (-1))) =
    ({ e0 with queue := [5] }, .error negTimeout)

theorem get_general (I : Impl α ρ) (w : World (Q ρ)) (q : Q ρ) (b : Py Bool) (t : Option TO) :
    (q.isShutdown = true → I.qsize q.queue = 0 → get I w q b t = (q, .error shutDown)) ∧
    (∀ e, ¬(q.isShutdown = true ∧ I.qsize q.queue = 0) → get I w q (.error e) t = (q, .error e)) ∧
    (¬(q.isShutdown = true ∧ I.qsize q.queue = 0) → get I w q (.ok false) t =
      if I.qsize q.queue = 0 then (q, .error empty) else getTail I q) ∧
    (¬(q.isShutdown = true ∧ I.qsize q.queue = 0) → get I w q (.ok true) t =
      afterWait (getTail I) (waitFor (getBlocked I) (getStop I) empty w q t)) ∧
    (∀ r v, I.get q.queue = (r, v) → getTail I q = ({ q with queue := r }, v)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h1 h2; simp [get, h1, h2]
  · intro e h; rw [get, if_neg h]
  · intro h; rw [get, if_neg h]
  · intro h
    rw [get, if_neg h]
    rcases waitFor (getBlocked I) (getStop I) empty w q t with ⟨q', _ | _⟩ <;> rfl
  · intro r v h; simp [getTail, h]

set_option maxRecDepth 100000 in
theorem queueGetLaw_proven : QueueGetLaw := by
  refine ⟨fun α ρ I w q b t =>
    ⟨(get_general I w q b t).1, (get_general I w q b t).2.1, (get_general I w q b t).2.2.1,
     (get_general I w q b t).2.2.2.1, (get_general I w q b t).2.2.2.2,
     waitForLaw _ _ _, untimedLoopLaw _ _, timedLoopLaw _ _ _⟩, ?_⟩
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-! ### A timed call with no other thread -/

/-- The exceptions a timed wait can end with when no other thread acts: `exc` once the deadline
passed, the clock running out, or `wait(remaining)`'s own exception. -/
def QuietErr (exc : PyExc) (e : PyExc) : Prop :=
  e = exc ∨ e = clockOut ∨ ∃ r, condWait (some (.flt r)) = .error e

theorem timedLoop_quiet (blocked stop : Q ρ → Bool) (exc : PyExc) (endtime : F64) (q : Q ρ)
    (hb : blocked q = true) (hs : stop q = false) :
    ∀ cs : List F64, (timedLoop blocked stop exc endtime cs [] q).1 = q ∧
      ∃ e, (timedLoop blocked stop exc endtime cs [] q).2 = .error e ∧ QuietErr exc e := by
  intro cs
  induction cs with
  | nil =>
    have h : timedLoop blocked stop exc endtime [] [] q = (q, .error clockOut) :=
      (timedLoopLaw blocked stop exc endtime default [] [] q).2.1 hb
    rw [h]
    exact ⟨rfl, clockOut, rfl, .inr (.inl rfl)⟩
  | cons c cs ih =>
    by_cases hr : F64.le (F64.sub endtime c) z64 = true
    · have h : timedLoop blocked stop exc endtime (c :: cs) [] q = (q, .error exc) :=
        (timedLoopLaw blocked stop exc endtime c cs [] q).2.2.1 hb hr
      rw [h]
      exact ⟨rfl, exc, rfl, .inl rfl⟩
    · have hr' : F64.le (F64.sub endtime c) z64 = false := by simpa using hr
      have h := (timedLoopLaw blocked stop exc endtime c cs [] q).2.2.2 hb hr'
      rw [h]
      simp only [wake]
      rcases hc : condWait (some (.flt (F64.sub endtime c))) with e | u
      · exact ⟨rfl, e, rfl, .inr (.inr ⟨_, hc⟩)⟩
      · simp only [hs, Bool.false_eq_true, if_false]
        exact ih

theorem waitFor_quiet (blocked stop : Q ρ → Bool) (exc : PyExc) (cs : List F64) (q : Q ρ) (t : TO)
    (hb : blocked q = true) (hs : stop q = false) :
    (waitFor blocked stop exc ⟨cs, []⟩ q (some t)).1 = q ∧
      ∃ e, (waitFor blocked stop exc ⟨cs, []⟩ q (some t)).2 = .error e ∧
        (QuietErr exc e ∨ e = negTimeout ∨ ∃ c, addTO c t = .error e) := by
  by_cases hn : t.ltZero = true
  · simp [waitFor, hn]
  · have hn' : t.ltZero = false := by simpa using hn
    cases cs with
    | nil => exact ⟨by simp [waitFor, hn'], clockOut, by simp [waitFor, hn'], .inl (.inr (.inl rfl))⟩
    | cons c cs =>
      rcases ha : addTO c t with e | endtime
      · exact ⟨by simp [waitFor, hn', ha], e, by simp [waitFor, hn', ha], .inr (.inr ⟨c, ha⟩)⟩
      · obtain ⟨h1, e, h2, h3⟩ := timedLoop_quiet blocked stop exc endtime q hb hs cs
        exact ⟨by simp [waitFor, hn', ha, h1], e, by simp [waitFor, hn', ha, h2], .inl h3⟩

/-- A timed `put` on a full queue, or `get` on an empty one, when no other thread acts: the state is
left exactly as it was (the item is not stored, `unfinished_tasks` not counted) and the call raises;
the exception is `Full`/`Empty` once a reading of the clock passes the deadline, the negative-timeout
`ValueError`, `time() + timeout`'s `OverflowError`, `wait(remaining)`'s `OverflowError` or `ValueError`
(a remaining time past `PyTime_t`, which a huge or infinite timeout gives, or NaN), or the clock
running out. In particular it is not `ShutDown` and not a success. -/
def TimedOutcome : Prop :=
  ∀ (α ρ : Type) (I : Impl α ρ) (q : Q ρ) (x : α) (t : TO) (cs : List F64),
    (q.isShutdown = false → 0 < q.maxsize → q.maxsize ≤ (I.qsize q.queue : Int) →
      (put I ⟨cs, []⟩ q x (.ok true) (some t)).1 = q ∧
      ∃ e, (put I ⟨cs, []⟩ q x (.ok true) (some t)).2 = .error e ∧
        (QuietErr full e ∨ e = negTimeout ∨ ∃ c, addTO c t = .error e)) ∧
    (q.isShutdown = false → I.qsize q.queue = 0 →
      (get I ⟨cs, []⟩ q (.ok true) (some t)).1 = q ∧
      ∃ e, (get I ⟨cs, []⟩ q (.ok true) (some t)).2 = .error e ∧
        (QuietErr empty e ∨ e = negTimeout ∨ ∃ c, addTO c t = .error e))

theorem timedOutcome_proven : TimedOutcome := by
  intro α ρ I q x t cs
  constructor
  · intro h1 h2 h3
    have hb : putBlocked I q = true := by simp [putBlocked]; omega
    have hs : putStop q = false := by simpa [putStop] using h1
    obtain ⟨g1, e, g2, g3⟩ := waitFor_quiet (putBlocked I) putStop full cs q t hb hs
    have hp := (put_general I ⟨cs, []⟩ q x (.ok true) (some t)).2.2.2.2.1 h1 h2
    rw [hp]
    rcases hw : waitFor (putBlocked I) putStop full ⟨cs, []⟩ q (some t) with ⟨q', r⟩
    rw [hw] at g1 g2
    simp only at g1 g2
    subst g1 g2
    exact ⟨rfl, e, rfl, g3⟩
  · intro h1 h2
    have hb : getBlocked I q = true := by simp [getBlocked, h2]
    have hs : getStop I q = false := by simp [getStop, h1]
    have hn : ¬(q.isShutdown = true ∧ I.qsize q.queue = 0) := by simp [h1]
    obtain ⟨g1, e, g2, g3⟩ := waitFor_quiet (getBlocked I) (getStop I) empty cs q t hb hs
    have hp := (get_general I ⟨cs, []⟩ q (.ok true) (some t)).2.2.2.1 hn
    rw [hp]
    rcases hw : waitFor (getBlocked I) (getStop I) empty ⟨cs, []⟩ q (some t) with ⟨q', r⟩
    rw [hw] at g1 g2
    simp only at g1 g2
    subst g1 g2
    exact ⟨rfl, e, rfl, g3⟩

end PyLean.CoreLibs.Misc.Queue
