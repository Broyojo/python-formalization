import PyLean.CoreLibs.Misc.Queue.Laws

/-!
Whole-body laws of `_PySimpleQueue.__init__`, `put`, `get`, `put_nowait` and `get_nowait`
(Lib/queue.py:325-371) with `threading.Semaphore` (Lib/threading.py:466-535) inlined, over every
state (deque contents and semaphore value, which other threads may have left inconsistent), every
`bool(block)` outcome, every `int`/`float` timeout and every world; and the twin statements against
the C `_queue.SimpleQueue` (Modules/_queuemodule.c) in a world with no other thread: the broad
agreement refuted, the narrowed one proven.
-/

namespace PyLean.CoreLibs.Misc.Queue

open PyLean PyLean.Accel PyLean.CoreLibs.Misc PyLean.Binary64

variable {α : Type}

/-! ### `__init__` -/

/-- `put` each item with the default arguments. -/
def pysqPuts (q : PySQ α) : List α → PySQ α
  | [] => q
  | x :: rest => pysqPuts (q.put x).1 rest

/-- `get_nowait` `n` times; `none` if one raises. -/
def pysqGets : Nat → PySQ α → Option (List α × PySQ α)
  | 0, q => some ([], q)
  | n + 1, q =>
    match q.getNowait with
    | (q', .ok v) => (pysqGets n q').map (fun r => (v :: r.1, r.2))
    | (_, .error _) => none

/-- `_PySimpleQueue.__init__`, Lib/queue.py:325-327: `Semaphore(0)` passes its `value < 0` test, so a
new queue is an empty deque with semaphore value 0; from it `get_nowait` raises `Empty` and changes
nothing, `qsize()` is 0 and `empty()` is true, and after `put` of any items `get_nowait` returns them
in order and comes back to the new state: first in, first out, one semaphore unit per item. -/
def PySimpleQueueInitLaw : Prop :=
  ∀ (α : Type) (xs : List α),
    (PySQ.init : Py (PySQ α)) = .ok { queue := [], count := 0 } ∧
    ∃ q0 : PySQ α, PySQ.init = .ok q0 ∧
      q0.getNowait = (q0, .error empty) ∧ q0.qsize = 0 ∧ q0.isEmpty = true ∧
      pysqPuts q0 xs = { queue := xs, count := xs.length } ∧
      pysqGets xs.length (pysqPuts q0 xs) = some (xs, q0)

theorem pysqPuts_eq (xs : List α) : ∀ (c : List α) (n : Int),
    pysqPuts { queue := c, count := n } xs = { queue := c ++ xs, count := n + xs.length } := by
  induction xs with
  | nil => intro c n; simp [pysqPuts]
  | cons x rest ih =>
    intro c n
    simp only [pysqPuts, PySQ.put, semRelease]
    simp only [show ¬ ((1 : Int) < 1) from by omega, if_false]
    rw [ih]
    simp only [List.append_assoc, List.singleton_append, List.length_cons, PySQ.mk.injEq, true_and]
    push_cast
    omega

theorem pysqGets_eq (xs : List α) : ∀ (n : Int), n = xs.length →
    pysqGets xs.length { queue := xs, count := n } = some (xs, { queue := [], count := 0 }) := by
  induction xs with
  | nil => intro n h; simp at h; subst h; rfl
  | cons x rest ih =>
    intro n h
    have hn : n ≠ 0 := by simp at h; omega
    have hn' : n - 1 = rest.length := by simp at h; omega
    simp only [List.length_cons, pysqGets, PySQ.getNowait, PySQ.get, noWorld, semAcquire]
    simp [TO.optLtZero, hn, PySQ.popleft]
    rw [hn', ih _ rfl]

theorem pySimpleQueueInitLaw_proven : PySimpleQueueInitLaw := by
  intro α xs
  have hi : (PySQ.init : Py (PySQ α)) = .ok { queue := [], count := 0 } := by
    simp [PySQ.init, semInit]
  refine ⟨hi, _, hi, ?_, rfl, rfl, ?_, ?_⟩
  · simp [PySQ.getNowait, PySQ.get, TO.optLtZero, semAcquire, noWorld]
  · simpa using pysqPuts_eq xs [] 0
  · rw [show pysqPuts { queue := [], count := 0 } xs = { queue := xs, count := xs.length } by
      simpa using pysqPuts_eq xs [] 0]
    exact pysqGets_eq xs _ rfl

/-! ### `put` and `put_nowait` -/

/-- `_PySimpleQueue.put(item, block, timeout)`, Lib/queue.py:329-336: on every state, for every
`block` (its truth is never evaluated, even one whose `__bool__` raises) and every timeout, the item
is appended at the right and the semaphore value goes up by one; nothing is raised. Witnesses run on
3.15.2: on a queue holding `[1]` with value 1, `put(2, B())` with a raising `__bool__` returns `None`
and leaves `[1, 2]` and value 2; on an inconsistent state (`[]`, value 3) `put(5)` leaves `[5]`, 4. -/
def PySimpleQueuePutLaw : Prop :=
  (∀ (α : Type) (q : PySQ α) (x : α) (b : Py Bool) (t : Option TO),
    q.put x b t = ({ queue := q.queue ++ [x], count := q.count + 1 }, .ok ())) ∧
  PySQ.put ⟨[1], 1⟩ (2 : Nat) (.error (.named "ZeroDivisionError" "division by zero")) none =
    (⟨[1, 2], 2⟩, .ok ()) ∧
  PySQ.put ⟨[], 3⟩ (5 : Nat) (.ok true) none = (⟨[5], 4⟩, .ok ())

theorem pySimpleQueuePutLaw_proven : PySimpleQueuePutLaw := by
  refine ⟨?_, by decide, by decide⟩
  intro α q x b t
  simp [PySQ.put, semRelease]

/-- `_PySimpleQueue.put_nowait(item)`, Lib/queue.py:357-363: `put(item, block=False)`, so on every
state the item is appended and the semaphore value goes up by one, as `put` with any arguments does;
the C twin's `put_nowait` appends the same item to the same contents. -/
def PySimpleQueuePutNowaitLaw : Prop :=
  ∀ (α : Type) (q : PySQ α) (x : α) (b : Py Bool) (t : Option TO),
    q.putNowait x = ({ queue := q.queue ++ [x], count := q.count + 1 }, .ok ()) ∧
    q.putNowait x = q.put x b t ∧
    (q.putNowait x).1.queue = (cPutNowait q.queue x).1 ∧ (q.putNowait x).2 = (cPutNowait q.queue x).2

theorem pySimpleQueuePutNowaitLaw_proven : PySimpleQueuePutNowaitLaw := by
  intro α q x b t
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [PySQ.putNowait, PySQ.put, semRelease, cPutNowait]

/-- The C `put` and `_PySimpleQueue.put` store the same item in the same place for every `block` and
timeout. False: the C clinic wrapper evaluates `bool(block)` before storing (a `block: bool`
converter, Modules/clinic/_queuemodule.c.h:104-109), so `SimpleQueue().put(1, B())` with a raising
`__bool__` raises and stores nothing, while `_PySimpleQueue` never evaluates it. -/
def SimpleQueuePutTwins : Prop :=
  ∀ (α : Type) (c : List α) (x : α) (b : Py Bool),
    (PySQ.put (pysq c) x b none).2 = (cPut c x b).2 ∧ (PySQ.put (pysq c) x b none).1.queue = (cPut c x b).1

theorem simpleQueuePutTwins_refuted : ¬ SimpleQueuePutTwins := by
  intro h
  have := (h Nat [] 1 (.error (.named "ZeroDivisionError" "division by zero"))).1
  revert this
  decide

/-- Narrowed: whenever `bool(block)` does not raise, both store the item at the right of the same
contents and return `None`, and the twin's semaphore value is the new length. -/
def SimpleQueuePutTwinsNarrow : Prop :=
  ∀ (α : Type) (c : List α) (x : α) (b : Bool) (t : Option TO),
    PySQ.put (pysq c) x (.ok b) t = (pysq (cPut c x (.ok b)).1, (cPut c x (.ok b)).2)

theorem simpleQueuePutTwinsNarrow_proven : SimpleQueuePutTwinsNarrow := by
  intro α c x b t
  simp [PySQ.put, semRelease, pysq, cPut]

/-! ### `get` and `get_nowait` -/

/-- What `get` does with the result of `acquire`: its exception, `Empty` for false, `popleft` for
true. -/
def afterAcquire (r : PySQ α × Py Bool) : PySQ α × Py α :=
  match r with
  | (q, .error e) => (q, .error e)
  | (q, .ok false) => (q, .error empty)
  | (q, .ok true) => q.popleft

/-- `_PySimpleQueue.get(block, timeout)`, Lib/queue.py:338-355, with `Semaphore.acquire`
(Lib/threading.py:477-520) inlined, for every world, state, `bool(block)` outcome and timeout.
`bool(block)`'s exception first. With `block` false the timeout is dropped (:349-350) and the
semaphore is tried once: `Empty` with nothing changed at value 0, else value - 1 and `popleft`.
With `block` true a negative timeout is the `ValueError` before anything else; at a positive value
the call takes an item at once whatever the timeout (no clock read, so even `float('inf')` or NaN
return the item); at value 0 with no timeout it waits until another thread raises the value
(`get` on the state the wait left) or forever; with a timeout it reads the clock once for
`endtime = time() + timeout`, waits the original timeout (its `OverflowError`/`ValueError` after the
other threads ran), then each pass reads the clock again and gives `Empty` once `endtime - time() <= 0`.
`popleft` of an empty deque (a value above the length, left by another thread) is the `IndexError`
after the value was taken. Witnesses run on 3.15.2 (`<clock>` and wakes as in the difftest). -/
def PySimpleQueueGetLaw : Prop :=
  (∀ (α : Type) (w : World (PySQ α)) (q q' : PySQ α) (t : TO) (to : Option TO) (c : F64)
      (cs : List F64) (ws : List (PySQ α)),
    (∀ e, PySQ.get w q (.error e) to = (q, .error e)) ∧
    PySQ.get w q (.ok false) to =
      (if q.count = 0 then (q, .error empty) else PySQ.popleft { q with count := q.count - 1 }) ∧
    (t.ltZero = true → PySQ.get w q (.ok true) (some t) = (q, .error negTimeout)) ∧
    (TO.optLtZero to = false → q.count ≠ 0 →
      PySQ.get w q (.ok true) to = PySQ.popleft { q with count := q.count - 1 }) ∧
    (q.count = 0 → PySQ.get ⟨cs, []⟩ q (.ok true) none = (q, .error blocksForever)) ∧
    (q.count = 0 → PySQ.get ⟨cs, q' :: ws⟩ q (.ok true) none = PySQ.get ⟨cs, ws⟩ q' (.ok true) none) ∧
    (q.count = 0 → t.ltZero = false → PySQ.get ⟨[], ws⟩ q (.ok true) (some t) = (q, .error clockOut)) ∧
    (q.count = 0 → t.ltZero = false → PySQ.get ⟨c :: cs, ws⟩ q (.ok true) (some t) =
      match addTO c t with
      | .error e => (q, .error e)
      | .ok endtime =>
        match condWait (some t) with
        | .error e => ((wake ws q).1, .error e)
        | .ok () => afterAcquire (semTimed endtime cs (wake ws q).2 (wake ws q).1)) ∧
    (∀ endtime, q.count ≠ 0 → semTimed endtime cs ws q = ({ q with count := q.count - 1 }, .ok true)) ∧
    (∀ endtime, q.count = 0 → semTimed endtime [] ws q = (q, .error clockOut)) ∧
    (∀ endtime, q.count = 0 → F64.le (F64.sub endtime c) z64 = true →
      semTimed endtime (c :: cs) ws q = (q, .ok false)) ∧
    (∀ endtime, q.count = 0 → F64.le (F64.sub endtime c) z64 = false →
      semTimed endtime (c :: cs) ws q =
        match condWait (some (.flt (F64.sub endtime c))) with
        | .error e => ((wake ws q).1, .error e)
        | .ok () => semTimed endtime cs (wake ws q).2 (wake ws q).1) ∧
    (q.queue = [] → q.popleft = (q, .error (.indexError "pop from an empty deque"))) ∧
    (∀ a rest, q.queue = a :: rest → q.popleft = ({ q with queue := rest }, .ok a))) ∧
  let z := F64.ofInt 0
  let h := F64.ofRat (1 / 2)
  let e0 : PySQ Nat := ⟨[], 0⟩
  PySQ.get noWorld (⟨[1], 1⟩ : PySQ Nat) (.ok true) (some (.flt (F64.inf false))) = (⟨[], 0⟩, .ok 1) ∧
  PySQ.get noWorld (⟨[1], 1⟩ : PySQ Nat) (.ok true) (some (.flt F64.qnan)) = (⟨[], 0⟩, .ok 1) ∧
  PySQ.get ⟨[z, z], []⟩ e0 (.ok true) (some (.int (10 ^ 10))) = (e0, .error pytimeOverflow) ∧
  PySQ.get ⟨[z, z], []⟩ e0 (.ok true) (some (.flt F64.qnan)) =
    (e0, .error (.valueError "Invalid value NaN (not a number)")) ∧
  PySQ.get ⟨[z, h], []⟩ e0 (.ok true) (some (.flt h)) = (e0, .error empty) ∧
  PySQ.get ⟨[z, z], []⟩ e0 (.ok true) (some (.int 0)) = (e0, .error empty) ∧
  PySQ.get ⟨[z, z], []⟩ e0 (.ok true) (some (.flt (F64.zero true))) = (e0, .error empty) ∧
  PySQ.get ⟨[z, F64.ofRat (1 / 4)], [⟨[5], 1⟩]⟩ e0 (.ok true) (some (.flt h)) = (⟨[], 0⟩, .ok 5) ∧
  PySQ.get noWorld (⟨[1], 1⟩ : PySQ Nat) (.ok true) (some (.int (-1))) = (⟨[1], 1⟩, .error negTimeout) ∧
  PySQ.get noWorld (⟨[1], 1⟩ : PySQ Nat) (.ok false) (some (.int (-1))) = (⟨[], 0⟩, .ok 1) ∧
  PySQ.get noWorld (⟨[1], 1⟩ : PySQ Nat) (.error (.named "ZeroDivisionError" "division by zero")) none =
    (⟨[1], 1⟩, .error (.named "ZeroDivisionError" "division by zero")) ∧
  PySQ.get noWorld (⟨[], 1⟩ : PySQ Nat) (.ok true) none =
    (⟨[], 0⟩, .error (.indexError "pop from an empty deque"))

theorem semTimed_law (endtime c : F64) (cs : List F64) (ws : List (PySQ α)) (q : PySQ α) :
    (q.count ≠ 0 → semTimed endtime cs ws q = ({ q with count := q.count - 1 }, .ok true)) ∧
    (q.count = 0 → semTimed endtime [] ws q = (q, .error clockOut)) ∧
    (q.count = 0 → F64.le (F64.sub endtime c) z64 = true →
      semTimed endtime (c :: cs) ws q = (q, .ok false)) ∧
    (q.count = 0 → F64.le (F64.sub endtime c) z64 = false →
      semTimed endtime (c :: cs) ws q =
        match condWait (some (.flt (F64.sub endtime c))) with
        | .error e => ((wake ws q).1, .error e)
        | .ok () => semTimed endtime cs (wake ws q).2 (wake ws q).1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; unfold semTimed; simp [h]
  · intro h; unfold semTimed; simp [h]
  · intro h h'; unfold semTimed; simp [h, h']
  · intro h h'
    conv => lhs; unfold semTimed
    simp only [h, h', if_true, Bool.false_eq_true, if_false]
    rcases hw : wake ws q with ⟨q1, ws1⟩
    simp only
    cases condWait (some (.flt (F64.sub endtime c))) <;> rfl

theorem pysq_get_general (w : World (PySQ α)) (q q' : PySQ α) (t : TO) (to : Option TO) (c : F64)
    (cs : List F64) (ws : List (PySQ α)) :
    (∀ e, PySQ.get w q (.error e) to = (q, .error e)) ∧
    PySQ.get w q (.ok false) to =
      (if q.count = 0 then (q, .error empty) else PySQ.popleft { q with count := q.count - 1 }) ∧
    (t.ltZero = true → PySQ.get w q (.ok true) (some t) = (q, .error negTimeout)) ∧
    (TO.optLtZero to = false → q.count ≠ 0 →
      PySQ.get w q (.ok true) to = PySQ.popleft { q with count := q.count - 1 }) ∧
    (q.count = 0 → PySQ.get ⟨cs, []⟩ q (.ok true) none = (q, .error blocksForever)) ∧
    (q.count = 0 → PySQ.get ⟨cs, q' :: ws⟩ q (.ok true) none = PySQ.get ⟨cs, ws⟩ q' (.ok true) none) ∧
    (q.count = 0 → t.ltZero = false → PySQ.get ⟨[], ws⟩ q (.ok true) (some t) = (q, .error clockOut)) ∧
    (q.count = 0 → t.ltZero = false → PySQ.get ⟨c :: cs, ws⟩ q (.ok true) (some t) =
      match addTO c t with
      | .error e => (q, .error e)
      | .ok endtime =>
        match condWait (some t) with
        | .error e => ((wake ws q).1, .error e)
        | .ok () => afterAcquire (semTimed endtime cs (wake ws q).2 (wake ws q).1)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e; rfl
  · by_cases h : q.count = 0
    · simp [PySQ.get, semAcquire, h]
    · simp [PySQ.get, semAcquire, h]
  · intro h; simp [PySQ.get, TO.optLtZero, h]
  · intro h1 h2
    simp [PySQ.get, h1, semAcquire, h2, afterAcquire]
  · intro h; simp [PySQ.get, TO.optLtZero, semAcquire, h, semUntimed]
  · intro h
    have hc : semUntimed (q' :: ws) q = semUntimed ws q' := by
      conv => lhs; unfold semUntimed
      simp [h]
    simp only [PySQ.get, TO.optLtZero, semAcquire, h, Bool.not_true, Bool.false_eq_true,
      false_and, if_false, if_true, decide_true, Bool.and_false, ite_true, hc]
    by_cases hq : q'.count = 0
    · simp [hq]
    · conv => lhs; unfold semUntimed
      simp [hq]
  · intro h1 h2; simp [PySQ.get, TO.optLtZero, h2, semAcquire, h1]
  · intro h1 h2
    simp only [PySQ.get, TO.optLtZero, h2, semAcquire, h1, Bool.not_true, Bool.false_eq_true,
      Option.isSome_some, and_true, if_false, if_true, Bool.and_false, ite_true, decide_true]
    rcases addTO c t with e | endtime
    · rfl
    · simp only
      rcases hw : wake ws q with ⟨q1, ws1⟩
      simp only
      rcases condWait (some t) with e | u
      · rfl
      · simp only [afterAcquire]
        rcases semTimed endtime cs ws1 q1 with ⟨q2, (e | (_ | _))⟩ <;> rfl

set_option maxRecDepth 100000 in
theorem pySimpleQueueGetLaw_proven : PySimpleQueueGetLaw := by
  refine ⟨fun α w q q' t to c cs ws => ?_, ?_⟩
  · obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := pysq_get_general w q q' t to c cs ws
    refine ⟨g1, g2, g3, g4, g5, g6, g7, g8, fun e => (semTimed_law e c cs ws q).1,
      fun e => (semTimed_law e c cs ws q).2.1, fun e => (semTimed_law e c cs ws q).2.2.1,
      fun e => (semTimed_law e c cs ws q).2.2.2, ?_, ?_⟩
    · intro h; simp [PySQ.popleft, h]
    · intro a rest h; simp [PySQ.popleft, h]
  · dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- `_PySimpleQueue.get_nowait()`, Lib/queue.py:365-371: `get(block=False)`. On every state and in
every world (it reads no clock and never waits): at semaphore value 0 `Empty` with nothing changed;
otherwise the value goes down by one and the head is removed and returned (the `IndexError` of
`popleft` with the value already taken, when another thread left the deque shorter than the value).
On a consistent state (value = length) the C twin's `get_nowait` gives the same result and contents. -/
def PySimpleQueueGetNowaitLaw : Prop :=
  ∀ (α : Type) (q : PySQ α) (w : World (PySQ α)) (c : List α),
    q.getNowait = PySQ.get w q (.ok false) none ∧
    (q.count = 0 → q.getNowait = (q, .error empty)) ∧
    (q.count ≠ 0 → q.queue = [] →
      q.getNowait = ({ q with count := q.count - 1 }, .error (.indexError "pop from an empty deque"))) ∧
    (∀ a rest, q.count ≠ 0 → q.queue = a :: rest →
      q.getNowait = ({ queue := rest, count := q.count - 1 }, .ok a)) ∧
    ((pysq c).getNowait.2 = (cGetNowait c).2 ∧ (pysq c).getNowait.1 = pysq (cGetNowait c).1)

theorem pySimpleQueueGetNowaitLaw_proven : PySimpleQueueGetNowaitLaw := by
  intro α q w c
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [PySQ.getNowait, PySQ.get, semAcquire, noWorld]
  · intro h; simp [PySQ.getNowait, PySQ.get, semAcquire, h, noWorld]
  · intro h1 h2; simp [PySQ.getNowait, PySQ.get, semAcquire, h1, h2, PySQ.popleft, noWorld]
  · intro a rest h1 h2; simp [PySQ.getNowait, PySQ.get, semAcquire, h1, h2, PySQ.popleft, noWorld]
  · cases c with
    | nil => simp [PySQ.getNowait, PySQ.get, semAcquire, pysq, cGetNowait, cGet, noWorld]
    | cons a rest =>
      have hne : (rest.length : Int) + 1 ≠ 0 := by omega
      simp [PySQ.getNowait, PySQ.get, semAcquire, pysq, cGetNowait, cGet, PySQ.popleft, noWorld, hne]

/-! ### `get`: the C twin -/

/-- `_PySimpleQueue.get` and `_queue.SimpleQueue.get` agree for all arguments on a consistent state
with no other thread. False: C converts a blocking timeout before it looks at the buffer, so with an
item queued `get(True, float('inf'))` raises `OverflowError` in C and returns the item in the twin
(bug textlibs-simplequeue-get-timeout). -/
def SimpleQueueGetTwins : Prop :=
  ∀ (α : Type) (c : List α) (b : Py Bool) (timeout : Option TO) (cs : List F64),
    (PySQ.get ⟨cs, []⟩ (pysq c) b timeout).2 = (cGet c b timeout).2

set_option maxRecDepth 100000 in
theorem simpleQueueGetTwins_refuted : ¬ SimpleQueueGetTwins := by
  intro h
  have := h Nat [1] (.ok true) (some (.flt (F64.inf false))) []
  revert this
  decide +kernel

/-- The narrowed agreement, with no other thread, on a consistent state, for every `bool(block)`:
the same result, the same contents after, and the twin's semaphore value the new length, whenever
`bool(block)` raises, or `block` is false (any timeout), or there is no timeout and an item is
queued, or the timeout is an `int` whose nanoseconds fit `PyTime_t` (C's conversion is then exact)
and an item is queued or the timeout is negative; with no timeout on an empty queue both wait
forever; and with an `int` timeout in that range on an empty queue C raises `Empty` and so does
the twin once its clock passes the deadline after one wait. Excluded, on record as refutations:
infinite, NaN, huge and tiny negative timeouts with an item (`simpleQueueGetTwins_refuted`,
`TextLibs.SQ.getTwins_refuted`, `getTwinsTinyNegative_refuted`, `getTwinsFinite_refuted`). -/
def SimpleQueueGetTwinsNarrow : Prop :=
  ∀ (α : Type) (c : List α) (b : Py Bool) (timeout : Option TO) (cs : List F64),
    ((∃ e, b = .error e) ∨ b = .ok false ∨ (timeout = none ∧ c ≠ []) ∨
      (∃ n : Int, timeout = some (.int n) ∧ -(2 ^ 63) ≤ n * 1000000000 ∧ n * 1000000000 < 2 ^ 63 ∧
        (c ≠ [] ∨ n < 0))) →
      (PySQ.get ⟨cs, []⟩ (pysq c) b timeout).2 = (cGet c b timeout).2 ∧
      (PySQ.get ⟨cs, []⟩ (pysq c) b timeout).1 = pysq (cGet c b timeout).1

theorem fromSeconds_int (rnd : F64 → F64) (n : Int) (h1 : -(2 ^ 63) ≤ n * 1000000000)
    (h2 : n * 1000000000 < 2 ^ 63) : fromSeconds rnd (.int n) = .ok (n * 1000000000) := by
  simp only [fromSeconds]
  rw [if_neg (by omega), if_neg (by omega)]

theorem usRoundUp_sec (n : Int) (h : 0 ≤ n) : usRoundUp (n * 1000000000) = n * 1000000 := by
  have h0 : 0 ≤ n * 1000000000 := by omega
  have hm : (n * 1000000000).tmod 1000 = 0 := by
    rw [Int.tmod_eq_emod]; simp [h0]; omega
  have hd : (n * 1000000000).tdiv 1000 = n * 1000000 := by
    rw [Int.tdiv_eq_ediv]; simp [h0]; omega
  unfold usRoundUp
  rw [if_pos (by omega), hm, hd]
  simp

theorem condWait_int (n : Int) (h0 : 0 ≤ n) (h1 : n < 9223372037) :
    condWait (some (.int n)) = .ok () := by
  by_cases hz : n ≤ 0
  · simp [condWait, TO.leZero, hz]
  · unfold condWait
    simp only [TO.leZero, hz, decide_false, Bool.false_eq_true, if_false]
    unfold lockTimeoutCheck
    rw [fromSeconds_int _ _ (by omega) (by omega)]
    simp only [usRoundUp_sec n h0]
    rw [if_neg (by omega), if_neg (by simp [pyTimeoutMax]; omega)]

theorem simpleQueueGetTwinsNarrow_proven : SimpleQueueGetTwinsNarrow := by
  intro α c b timeout cs h
  rcases b with e | bb
  · simp [PySQ.get, cGet]
  cases bb with
  | false =>
    cases c with
    | nil => simp [PySQ.get, semAcquire, pysq, cGet, TO.optLtZero]
    | cons a rest =>
      have hne : (rest.length : Int) + 1 ≠ 0 := by omega
      simp [PySQ.get, semAcquire, pysq, cGet, PySQ.popleft, TO.optLtZero, hne]
  | true =>
    rcases h with ⟨e, he⟩ | hb | ⟨rfl, hc⟩ | ⟨n, rfl, h1, h2, h3⟩
    · cases he
    · cases hb
    · cases c with
      | nil => exact absurd rfl hc
      | cons a rest =>
        have hne : (rest.length : Int) + 1 ≠ 0 := by omega
        simp [PySQ.get, semAcquire, pysq, cGet, PySQ.popleft, TO.optLtZero, hne]
    · have hr1 : -(2 ^ 63) ≤ n ∧ n < 2 ^ 63 := by omega
      by_cases hn : n < 0
      · have hns : n * 1000000000 < 0 := by omega
        simp [PySQ.get, TO.optLtZero, TO.ltZero, hn, cGet, fromSeconds_int _ _ h1 h2, hns]
      · have hns : ¬ n * 1000000000 < 0 := by omega
        rcases h3 with hc | hc
        · cases c with
          | nil => exact absurd rfl hc
          | cons a rest =>
            have hne : (rest.length : Int) + 1 ≠ 0 := by omega
            simp [PySQ.get, TO.optLtZero, TO.ltZero, hn, cGet, fromSeconds_int _ _ h1 h2, hns,
              semAcquire, pysq, PySQ.popleft, hne]
        · exact absurd hc hn

/-- With no other thread and an empty queue, an `int` timeout `0 <= n < 9223372037` (so that
`wait(n)` accepts it) and a first clock reading `c0` with `c0 + n` a float: when the next reading
`c1` has passed the deadline (`endtime - c1 <= 0`), the twin raises `Empty` with nothing changed, as C
does. -/
def SimpleQueueGetTwinsDeadline : Prop :=
  ∀ (α : Type) (n : Int) (c0 c1 : F64) (cs : List F64) (endtime : F64),
    0 ≤ n → n < 9223372037 → addTO c0 (.int n) = .ok endtime →
    F64.le (F64.sub endtime c1) z64 = true →
    PySQ.get ⟨c0 :: c1 :: cs, []⟩ (pysq ([] : List α)) (.ok true) (some (.int n)) = (pysq [], .error empty) ∧
    cGet ([] : List α) (.ok true) (some (.int n)) = ([], .error empty)

theorem simpleQueueGetTwinsDeadline_proven : SimpleQueueGetTwinsDeadline := by
  intro α n c0 c1 cs endtime h0 h1 ha hle
  have hlt : ¬ n < 0 := by omega
  have hr1 : -(2 ^ 63) ≤ n ∧ n < 2 ^ 63 := by omega
  have hr2 : -(2 ^ 63) ≤ n * 1000000000 ∧ n * 1000000000 < 2 ^ 63 := by omega
  have hw : condWait (some (.int n)) = .ok () := condWait_int n h0 h1
  constructor
  · simp only [PySQ.get, TO.optLtZero, TO.ltZero, hlt, decide_false, Bool.and_false, Bool.not_true,
      Bool.false_eq_true, if_false, semAcquire, pysq, List.length_nil, Int.natCast_zero, if_true,
      Option.isSome_some, and_true, ha, wake, hw]
    unfold semTimed
    simp [hle]
  · have hf := fromSeconds_int F64.ceil n (by omega) (by omega)
    have hns : ¬ n * 1000000000 < 0 := by omega
    simp [cGet, hf, hns]

end PyLean.CoreLibs.Misc.Queue
