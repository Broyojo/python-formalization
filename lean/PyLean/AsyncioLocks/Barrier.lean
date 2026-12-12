import PyLean.AsyncioLocks.CondWait

/-!
# `Condition.wait_for` and the `Barrier` coroutines (`locks.py:303-315, 503-600`)

Each statement gives every segment of the coroutine (see `CondWait.lean`) as an equation: the
function's own steps (reads, stores, comparisons, the exception it raises and which exception
wins) in primitive terms, and its calls through the models of the callees, each pinned by its own
entry: `condWaitStartF`/`condWaitResumeF` (`Condition.wait`, `asynciolocks-condition-wait`),
`condNotifyAll` (`asynciolocks-condition-notify-all`), `lockRelease`/`lockAcquireResume`
(`asynciolocks-lock-mutex`), `wfLoopG`/`wfStageG` (`wait_for`, below), `barRelease`, `barExit`
(below).
-/

namespace PyLean.AsyncioLocks

def World.bar (w : World) (b : Nat) : BarSt Int := w.bars.getD b default

theorem getB_run (b : Nat) (w : World) : getB b w = (w, .ok (w.bar b)) := rfl
theorem setB_run (b : Nat) (x : BarSt Int) (w : World) :
    setB b x w = ({ w with bars := w.bars.set b x }, .ok ()) := rfl

theorem bar_set_cond (W : World) (b : Nat) (x : BarSt Int) (h : x.cond = (W.bar b).cond) :
    (({ W with bars := W.bars.set b x } : World).bar b).cond = (W.bar b).cond := by
  show ((W.bars.set b x).getD b default).cond = _
  rw [getD_set]; split
  · exact h
  · rfl

/-! ## `Condition.wait_for` -/

/-- **`Condition.wait_for(predicate)`** (`locks.py:303-315`), for every predicate (any world
action returning an object and the outcome of its truth test) and every caller `k`:
* **Start / after each `wait()` returns**: the predicate is called; its exception, or one from
  the truth test, is the outcome; a true result ends the loop with the predicate's object itself
  (not `True`); a false one starts `self.wait()` (suspending in `condWaitK c fut k`, or raising
  what its start raises).
* **After a `wait()` segment** ended with `r`: still suspended, the task stays suspended; returned,
  the predicate is evaluated again as at the start; raised, the exception propagates (no further
  predicate call).
* For a program's `await cond.wait_for(p)`, the operation's value is the loop's object, and a
  resumed `wait()` inside it feeds the loop as above. -/
def WaitForSpec : Prop :=
  (∀ (c : Nat) (pred : M PRes) (k : WK) (W : World),
    wfLoopG c pred k W =
      match pred W with
      | (W1, .error e) => (W1, .error e)
      | (W1, .ok (_, .error e)) => (W1, .error e)
      | (W1, .ok (v, .ok true)) => (W1, .ok (.inl v))
      | (W1, .ok (_, .ok false)) =>
        match condWaitStartF c (fun f => .condWaitK c f k) W1 with
        | (W2, .ok s) => (W2, .ok (.inr s))
        | (W2, .error e) => (W2, .error e)) ∧
  (∀ (c : Nat) (pred : M PRes) (k : WK) (r : Except Exc Susp) (W : World),
    wfStageG c pred k r W =
      match r with
      | .ok (.wait f fr) => (W, .ok (.inr (.wait f fr)))
      | .ok _ => wfLoopG c pred k W
      | .error e => (W, .error e)) ∧
  (∀ (t c : Nat) (p : Pred) (W : World),
    opStart t (.cWaitFor c p) W =
      match wfLoopG c (predRun p) (.user p) W with
      | (W1, .ok (.inl v)) => (W1, .ok (.ret v))
      | (W1, .ok (.inr s)) => (W1, .ok s)
      | (W1, .error e) => (W1, .error e)) ∧
  (∀ (c f : Nat) (k : WK) (exc : Option Exc) (W : World),
    resumeFrame (.condWaitK c f k) exc W =
      match condWaitResumeF c f exc (fun q e => .reacqK c q e k) W with
      | (W1, r) => match wfStageG c (predOf k) k r W1 with
        | (W2, r2) => wkCont k r2 W2) ∧
  (∀ (c l f : Nat) (pend : Except Exc Val) (err : Bool) (k : WK) (exc : Option Exc) (W : World),
    resumeFrame (.lockAcq l f (.reacqK c pend err k)) exc W =
      match condReacqResumeF c l f pend err exc (fun q e => .reacqK c q e k) W with
      | (W1, r) => match wfStageG c (predOf k) k r W1 with
        | (W2, r2) => wkCont k r2 W2) ∧
  (∀ (p : Pred) (r : Except Exc (Sum Val Susp)) (W : World),
    wkCont (.user p) r W =
      match r with
      | .ok (.inl v) => (W, .ok (.ret v))
      | .ok (.inr s) => (W, .ok s)
      | .error e => (W, .error e))

theorem waitFor_proven : WaitForSpec := by
  refine ⟨fun c pred k W => ?_, fun c pred k r W => ?_, fun t c p W => ?_, fun c f k exc W => ?_,
    fun c l f pend err k exc W => ?_, fun p r W => ?_⟩
  · unfold wfLoopG
    rw [M.bind_run]
    rcases pred W with ⟨W1, _ | ⟨v, _ | tb⟩⟩
    · rfl
    · rfl
    · dsimp only
      rw [M.bind_run, rethrow_ok]
      cases tb
      · simp only [Bool.false_eq_true, ite_false, M.bind_run]
        rcases condWaitStartF c (fun f => .condWaitK c f k) W1 with ⟨W2, _ | s⟩ <;> rfl
      · rfl
  · unfold wfStageG
    rcases r with e | (_ | ⟨f, fr⟩ | _) <;> rfl
  · show (capture (wfLoopG c (predRun p) (.user p)) >>= wkCont (.user p)) W = _
    rw [M.bind_run, capture_run]
    rcases wfLoopG c (predRun p) (.user p) W with ⟨W1, _ | (_ | _)⟩ <;> rfl
  · show (capture (condWaitResumeF c f exc _) >>= fun r =>
      capture (wfStageG c (predOf k) k r) >>= wkCont k) W = _
    rw [M.bind_run, capture_run]
    dsimp only
    rw [M.bind_run, capture_run]
  · show (capture (condReacqResumeF c l f pend err exc _) >>= fun r =>
      capture (wfStageG c (predOf k) k r) >>= wkCont k) W = _
    rw [M.bind_run, capture_run]
    dsimp only
    rw [M.bind_run, capture_run]
  · unfold wkCont
    rcases r with e | (v | s) <;> rfl

/-! ## `Barrier._release` and `Barrier._exit` -/

/-- **`Barrier._release`** (`locks.py:550-556`). Hypothesis (type invariant): the condition's
waiters are futures. The state becomes `DRAINING` first; then `notify_all()`: with the lock
locked, every distinct pending waiter completes with `False` (callbacks scheduled in order); with
it not locked, `RuntimeError('cannot notify on un-acquired lock')` is raised, the state change
kept. -/
def BarReleaseSpec : Prop :=
  ∀ (W : World) (b : Nat),
    (∀ f ∈ (W.cond (W.bar b).cond).waiters, f < W.futs.length) →
    let W1 : World := { W with bars := W.bars.set b { W.bar b with state := .draining } }
    barRelease b W =
      if (W.lock (W.cond (W.bar b).cond).lock).locked then
        (wakeFalse W1 (((W.cond (W.bar b).cond).waiters.filter (pendIn W)).eraseDups), .ok ())
      else (W1, .error (.runtimeError "cannot notify on un-acquired lock"))

theorem barRelease_proven : BarReleaseSpec := by
  intro W b hl
  simp only [barRelease, M.bind_run, getB_run, setB_run]
  have h := condNotifyAll_proven ({ W with bars := W.bars.set b { W.bar b with state := .draining } } : World)
    (W.bar b).cond hl
  by_cases hk : (W.lock (W.cond (W.bar b).cond).lock).locked = true
  · rw [if_pos hk]; exact h.2 hk
  · have hk' : (W.lock (W.cond (W.bar b).cond).lock).locked = false := by simpa using hk
    rw [if_neg hk]; exact h.1 hk'

/-- **`Barrier._exit`** (`locks.py:569-575`). Hypothesis as `BarReleaseSpec`. With `_count` not
0 nothing happens. With `_count == 0`: a `RESETTING` or `DRAINING` barrier becomes `FILLING`
(other states are kept), then `notify_all()` as in `BarReleaseSpec`. -/
def BarExitSpec : Prop :=
  ∀ (W : World) (b : Nat),
    (∀ f ∈ (W.cond (W.bar b).cond).waiters, f < W.futs.length) →
    let x := W.bar b
    let W1 : World := if x.state = .resetting ∨ x.state = .draining
      then { W with bars := W.bars.set b { x with state := .filling } } else W
    barExit b W =
      if x.count = 0 then
        if (W.lock (W.cond x.cond).lock).locked then
          (wakeFalse W1 (((W.cond x.cond).waiters.filter (pendIn W)).eraseDups), .ok ())
        else (W1, .error (.runtimeError "cannot notify on un-acquired lock"))
      else (W, .ok ())

theorem barExit_proven : BarExitSpec := by
  intro W b hl
  unfold barExit
  rw [M.bind_run, getB_run]; dsimp only
  rw [M.ite_run]
  by_cases h0 : (W.bar b).count = 0
  · have h0' : ((W.bar b).count == 0) = true := by simpa using h0
    rw [if_pos h0', if_pos h0, M.ite_run]
    by_cases hs : (W.bar b).state = .resetting ∨ (W.bar b).state = .draining
    · have hs' : ((W.bar b).state == .resetting || (W.bar b).state == .draining) = true := by
        rcases hs with hs | hs <;> simp [hs]
      rw [if_pos hs', if_pos hs, M.bind_run, setB_run]; dsimp only
      rw [M.bind_run, getB_run]; dsimp only
      rw [bar_set_cond W b { W.bar b with state := .filling } rfl]
      have h := condNotifyAll_proven ({ W with bars := W.bars.set b { W.bar b with state := .filling } } : World)
        (W.bar b).cond hl
      by_cases hk : (W.lock (W.cond (W.bar b).cond).lock).locked = true
      · rw [if_pos hk]; exact h.2 hk
      · have hk' : (W.lock (W.cond (W.bar b).cond).lock).locked = false := by simpa using hk
        rw [if_neg hk]; exact h.1 hk'
    · have hs' : ((W.bar b).state == .resetting || (W.bar b).state == .draining) = false := by
        simp only [not_or] at hs; simp [hs.1, hs.2]
      rw [if_neg (by simp [hs']), if_neg hs]
      rw [M.bind_run, getB_run]; dsimp only
      have h := condNotifyAll_proven W (W.bar b).cond hl
      by_cases hk : (W.lock (W.cond (W.bar b).cond).lock).locked = true
      · rw [if_pos hk]; exact h.2 hk
      · have hk' : (W.lock (W.cond (W.bar b).cond).lock).locked = false := by simpa using hk
        rw [if_neg hk]; exact h.1 hk'
  · have h0' : ((W.bar b).count == 0) = false := by simpa using h0
    rw [if_neg (by simp [h0']), if_neg h0]; rfl

/-! ## `Barrier._block` and `Barrier._wait` -/

/-- **`Barrier._block`** (`locks.py:534-548`). Its `wait_for` predicate is
`state not in (DRAINING, RESETTING)` (read at every call): while draining or resetting the task
starts `Condition.wait()`, otherwise the loop ends at once. When `wait_for` has an outcome: an
exception propagates; still waiting, the task stays suspended; done, a `BROKEN` barrier raises
`BrokenBarrierError('Barrier aborted')` with nothing changed, any other state goes on into
`wait()`'s `try`/`finally` (`barTryBody`, `barFinally`). -/
def BarBlockSpec : Prop :=
  (∀ (b c : Nat) (k : WK) (W : World),
    wfLoopG c (predOf (.barBlock b)) k W =
      if (W.bar b).state = .draining ∨ (W.bar b).state = .resetting then
        match condWaitStartF c (fun f => .condWaitK c f k) W with
        | (W2, .ok s) => (W2, .ok (.inr s))
        | (W2, .error e) => (W2, .error e)
      else (W, .ok (.inl (.bool true)))) ∧
  (∀ (b : Nat) (r : Except Exc (Sum Val Susp)) (W : World),
    barBlockStage b r W =
      match r with
      | .error e => (W, .error e)
      | .ok (.inr s) => (W, .ok s)
      | .ok (.inl _) =>
        if (W.bar b).state = .broken then (W, .error (.brokenBarrier "Barrier aborted"))
        else barFinally b (barTryBody b W).2 (barTryBody b W).1)

theorem barBlock_proven : BarBlockSpec := by
  refine ⟨fun b c k W => ?_, fun b r W => ?_⟩
  · unfold wfLoopG
    simp only [predOf, M.bind_run, getB_run, M.pure_run, rethrow_ok]
    by_cases h : (W.bar b).state = .draining ∨ (W.bar b).state = .resetting
    · have : (!((W.bar b).state == .draining || (W.bar b).state == .resetting)) = false := by
        rcases h with h | h <;> simp [h]
      simp only [this, Bool.false_eq_true, ite_false, h, ite_true, M.bind_run]
      rcases condWaitStartF c (fun f => .condWaitK c f k) W with ⟨W2, _ | s⟩ <;> rfl
    · have : (!((W.bar b).state == .draining || (W.bar b).state == .resetting)) = true := by
        simp only [not_or] at h; simp [h.1, h.2]
      simp only [this, ite_true, h, ite_false]; rfl
  · unfold barBlockStage
    rcases r with e | (v | s)
    · rfl
    · unfold barBlockAfter
      simp only [M.bind_run, getB_run]
      by_cases h : (W.bar b).state = .broken
      · simp [h]
      · have : ((W.bar b).state == .broken) = false := by simpa using h
        simp only [this, Bool.false_eq_true, ite_false, h, M.bind_run, capture_run]
    · rfl

/-- **`Barrier._wait`** (`locks.py:558-567`). Its `wait_for` predicate is `state is not FILLING`:
while filling the task starts `Condition.wait()`, otherwise the loop ends at once. When
`wait_for` has an outcome: an exception propagates; still waiting, the task stays suspended;
done, a `BROKEN` or `RESETTING` barrier raises `BrokenBarrierError('Abort or reset of barrier')`
with nothing changed, otherwise `wait()` returns the task's `index`. -/
def BarWaitInSpec : Prop :=
  (∀ (b c : Nat) (index : Int) (k : WK) (W : World),
    wfLoopG c (predOf (.barWait b index)) k W =
      if (W.bar b).state = .filling then
        match condWaitStartF c (fun f => .condWaitK c f k) W with
        | (W2, .ok s) => (W2, .ok (.inr s))
        | (W2, .error e) => (W2, .error e)
      else (W, .ok (.inl (.bool true)))) ∧
  (∀ (b : Nat) (index : Int) (r : Except Exc (Sum Val Susp)) (W : World),
    barWaitStage b index r W =
      match r with
      | .error e => (W, .error e)
      | .ok (.inr s) => (W, .ok s)
      | .ok (.inl _) =>
        if (W.bar b).state = .broken ∨ (W.bar b).state = .resetting then
          (W, .error (.brokenBarrier "Abort or reset of barrier"))
        else (W, .ok (.ret (.int index))))

theorem barWaitIn_proven : BarWaitInSpec := by
  refine ⟨fun b c index k W => ?_, fun b index r W => ?_⟩
  · unfold wfLoopG
    simp only [predOf, M.bind_run, getB_run, M.pure_run, rethrow_ok]
    by_cases h : (W.bar b).state = .filling
    · simp only [h, bne_self_eq_false, Bool.false_eq_true, ite_false, ite_true, M.bind_run]
      rcases condWaitStartF c (fun f => .condWaitK c f k) W with ⟨W2, _ | s⟩ <;> rfl
    · have : ((W.bar b).state != .filling) = true := by simpa using h
      simp only [this, ite_true, h, ite_false]; rfl
  · unfold barWaitStage
    rcases r with e | (v | s)
    · rfl
    · unfold barWaitAfter
      simp only [M.bind_run, getB_run]
      by_cases h : (W.bar b).state = .broken ∨ (W.bar b).state = .resetting
      · have : ((W.bar b).state == .broken || (W.bar b).state == .resetting) = true := by
          rcases h with h | h <;> simp [h]
        simp only [this, ite_true, h]; rfl
      · have : ((W.bar b).state == .broken || (W.bar b).state == .resetting) = false := by
          simp only [not_or] at h; simp [h.1, h.2]
        simp only [this, Bool.false_eq_true, ite_false, h]; rfl
    · rfl

/-! ## `Barrier.wait`, `reset`, `abort` -/

/-- `async with self._cond:` exiting after the body's outcome `r`: still suspended, nothing; else
the condition's lock is released, and an exception from `release()` replaces `r`. -/
def ExitSpec (b : Nat) (r : Except Exc Susp) (W : World) : Prop :=
  barWithExit b r W =
    match r with
    | .ok (.wait f fr) => (W, .ok (.wait f fr))
    | _ => match lockRelease (W.cond (W.bar b).cond).lock W with
      | (W1, .ok ()) => (W1, r)
      | (W1, .error e) => (W1, .error e)

theorem exit_spec (b : Nat) (r : Except Exc Susp) (W : World) : ExitSpec b r W := by
  unfold ExitSpec barWithExit
  rcases r with e | (v | ⟨f, fr⟩ | _)
  all_goals first
    | rfl
    | (simp only [M.bind_run, getB_run, getC_run]
       rcases lockRelease (W.cond (W.bar b).cond).lock W with ⟨W1, _ | _⟩ <;> rfl)

/-- The start of a barrier method, `async with self._cond:` (`locks.py:518, 583, 598`): when the
condition's lock can be taken at once it is taken and the body runs; otherwise a fresh pending
future is appended to the lock's waiters and the task suspends in `barEnter b op`. Resumed, the
lock's `acquire()` resumption decides: returned, the body runs; raised (e.g. `CancelledError`),
the exception propagates without running the body or `__aexit__`. -/
def EnterSpec (b : Nat) (op : BOp) : Prop :=
  (∀ (W : World),
    barStart b op W =
      if fastAcq W (W.cond (W.bar b).cond).lock then barBody b op (acqFastW W (W.cond (W.bar b).cond).lock)
      else (acqSlowW W (W.cond (W.bar b).cond).lock,
        .ok (.wait W.futs.length (.lockAcq (W.cond (W.bar b).cond).lock W.futs.length (.barEnter b op))))) ∧
  (∀ (l g : Nat) (exc : Option Exc) (W : World),
    resumeFrame (.lockAcq l g (.barEnter b op)) exc W =
      match lockAcquireResume l g exc W with
      | (W1, .ok ()) => barBody b op W1
      | (W1, .error e) => (W1, .error e))

theorem enter_spec (b : Nat) (op : BOp) : EnterSpec b op := by
  refine ⟨fun W => ?_, fun l g exc W => ?_⟩
  · unfold barStart
    simp only [M.bind_run, getB_run, getC_run]
    rw [lockAcquire0_run]
    unfold fastAcq
    by_cases h : (!(W.lock (W.cond (W.bar b).cond).lock).locked &&
        allCanc W (W.lock (W.cond (W.bar b).cond).lock).waiters) = true
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]; rfl
  · show (lockAcquireResume l g exc >>= fun _ => barBody b op) W = _
    rw [M.bind_run]
    rcases lockAcquireResume l g exc W with ⟨W1, _ | _⟩ <;> rfl

/-- **`Barrier.wait()`** (`locks.py:511-532`), every segment, for every world and thrown-in
exception (`_block`, `_wait`, `_release`, `_exit` are pinned by their own entries):
* `async with self._cond:` as `EnterSpec`, and its exit as `ExitSpec` (the lock is released only
  when the body has finished, after the `finally`, and a `release()` error replaces the outcome);
* the body runs `_block()`'s `wait_for` (`barBlock` predicate); its outcome goes through
  `_block`'s end (`barBlockStage`) and then the exit;
* the `try` body: `index` is `_count` read once, `_count` becomes `index + 1`; when
  `index + 1 == parties` the barrier is released (`_release`) and `index` returned (an exception
  from `_release` propagates); otherwise `_wait()`'s `wait_for` (`barWait index` predicate) and its
  end (`barWaitStage`);
* the `finally`: when the `try` body has finished (returned or raised), `_count` is decremented
  and `_exit()` runs; an exception from `_exit()` replaces the outcome; a suspended body passes
  through untouched;
* a `Condition.wait()` resumed inside `_block`'s or `_wait`'s `wait_for` feeds that loop
  (`wfStageG`) and then the same ends, `finally` (for `_wait`) and exit, in that order. -/
def BarWaitSpec : Prop :=
  (∀ b, EnterSpec b .wait) ∧
  (∀ (b : Nat) (W : World),
    barBody b .wait W =
      match wfLoopG (W.bar b).cond (predOf (.barBlock b)) (.barBlock b) W with
      | (W1, r1) => match barBlockStage b r1 W1 with
        | (W2, r2) => barWithExit b r2 W2) ∧
  (∀ (b : Nat) (r : Except Exc Susp) (W : World), ExitSpec b r W) ∧
  (∀ (b : Nat) (W : World),
    let x := W.bar b
    let W1 : World := { W with bars := W.bars.set b { x with count := x.count + 1 } }
    barTryBody b W =
      if x.count + 1 = x.parties then
        match barRelease b W1 with
        | (W2, .ok ()) => (W2, .ok (.ret (.int x.count)))
        | (W2, .error e) => (W2, .error e)
      else match wfLoopG x.cond (predOf (.barWait b x.count)) (.barWait b x.count) W1 with
        | (W2, r) => barWaitStage b x.count r W2) ∧
  (∀ (b : Nat) (r : Except Exc Susp) (W : World),
    barFinally b r W =
      match r with
      | .ok (.wait f fr) => (W, .ok (.wait f fr))
      | _ => match barExit b { W with bars := W.bars.set b { W.bar b with count := (W.bar b).count - 1 } } with
        | (W1, .ok ()) => (W1, r)
        | (W1, .error e) => (W1, .error e)) ∧
  (∀ (b : Nat) (r : Except Exc (Sum Val Susp)) (W : World),
    wkCont (.barBlock b) r W =
      match barBlockStage b r W with
      | (W1, r1) => barWithExit b r1 W1) ∧
  (∀ (b : Nat) (index : Int) (r : Except Exc (Sum Val Susp)) (W : World),
    wkCont (.barWait b index) r W =
      match barWaitStage b index r W with
      | (W1, r1) => match barFinally b r1 W1 with
        | (W2, r2) => barWithExit b r2 W2)

theorem barWait_proven : BarWaitSpec := by
  refine ⟨fun b => enter_spec b .wait, fun b W => ?_, exit_spec, fun b W => ?_, fun b r W => ?_,
    fun b r W => ?_, fun b index r W => ?_⟩
  · simp only [barBody, M.bind_run, getB_run, capture_run]
  · unfold barTryBody
    rw [M.bind_run, getB_run]; dsimp only
    rw [M.bind_run, setB_run]; dsimp only
    rw [M.ite_run]
    by_cases h : (W.bar b).count + 1 = (W.bar b).parties
    · have h' : ((W.bar b).count + 1 == (W.bar b).parties) = true := by simpa using h
      rw [if_pos h', if_pos h, M.bind_run]
      rcases barRelease b _ with ⟨W2, _ | _⟩ <;> rfl
    · have h' : ((W.bar b).count + 1 == (W.bar b).parties) = false := by simpa using h
      rw [if_neg (by simp [h']), if_neg h, M.bind_run, capture_run]
  · unfold barFinally
    rcases r with e | (v | ⟨f, fr⟩ | _)
    all_goals first
      | rfl
      | (simp only [M.bind_run, getB_run, setB_run]
         rcases barExit b _ with ⟨W1, _ | _⟩ <;> rfl)
  · simp only [wkCont, M.bind_run, capture_run]
  · simp only [wkCont, M.bind_run, capture_run]

/-- The body of `reset()` (`locks.py:584-590`) or `abort()` (`:599-600`) after its state change
`W1`: `notify_all()`, then the exit of `async with` (the lock is released even when
`notify_all()` raised, and an exception from `release()` replaces the outcome). -/
def SyncBodyOut (b c : Nat) (W1 : World) : World × Except Exc Susp :=
  match condNotifyAll c W1 with
  | (W2, .ok ()) => barWithExit b (.ok (.ret .none)) W2
  | (W2, .error e) => barWithExit b (.error e) W2

/-- **`Barrier.reset()`** (`locks.py:577-590`). `async with self._cond:` as `EnterSpec`; the body:
with `_count > 0` a barrier not already `RESETTING` becomes `RESETTING` (else unchanged); with
`_count <= 0` it becomes `FILLING`; then `notify_all()` and the exit (`SyncBodyOut`, `ExitSpec`);
the result is `None`. -/
def BarResetSpec : Prop :=
  (∀ b, EnterSpec b .reset) ∧
  (∀ (b : Nat) (W : World),
    let x := W.bar b
    barBody b .reset W =
      if x.count > 0 then
        (if x.state ≠ .resetting then SyncBodyOut b x.cond { W with bars := W.bars.set b { x with state := .resetting } }
         else SyncBodyOut b x.cond W)
      else SyncBodyOut b x.cond { W with bars := W.bars.set b { x with state := .filling } }) ∧
  (∀ (b : Nat) (r : Except Exc Susp) (W : World), ExitSpec b r W)

theorem barReset_proven : BarResetSpec := by
  refine ⟨fun b => enter_spec b .reset, fun b W => ?_, exit_spec⟩
  dsimp only
  unfold barBody SyncBodyOut
  simp only [M.bind_run, capture_run, getB_run, setB_run, M.ite_run]
  by_cases h0 : (W.bar b).count > 0
  · by_cases h1 : (W.bar b).state ≠ .resetting
    · have h1' : ((W.bar b).state != .resetting) = true := by simpa using h1
      simp only [h0, h1, h1', ne_eq, not_false_eq_true, ite_true, M.bind_run, setB_run, getB_run]
      rw [bar_set_cond W b { W.bar b with state := .resetting } rfl]
      rcases condNotifyAll _ _ with ⟨W2, _ | _⟩ <;> rfl
    · have h1' : ((W.bar b).state != .resetting) = false := by simpa using h1
      simp only [h0, h1, h1', ite_true, ite_false, Bool.false_eq_true, M.bind_run, getB_run]
      rcases condNotifyAll _ _ with ⟨W2, _ | _⟩ <;> rfl
  · simp only [h0, ite_false, M.bind_run, setB_run, getB_run]
    rw [bar_set_cond W b { W.bar b with state := .filling } rfl]
    rcases condNotifyAll _ _ with ⟨W2, _ | _⟩ <;> rfl

/-- **`Barrier.abort()`** (`locks.py:592-600`). `async with self._cond:` as `EnterSpec`; the body
sets the state to `BROKEN` in every state, then `notify_all()` and the exit (`SyncBodyOut`,
`ExitSpec`); the result is `None`. -/
def BarAbortSpec : Prop :=
  (∀ b, EnterSpec b .abort) ∧
  (∀ (b : Nat) (W : World),
    barBody b .abort W =
      SyncBodyOut b (W.bar b).cond { W with bars := W.bars.set b { W.bar b with state := .broken } }) ∧
  (∀ (b : Nat) (r : Except Exc Susp) (W : World), ExitSpec b r W)

theorem barAbort_proven : BarAbortSpec := by
  refine ⟨fun b => enter_spec b .abort, fun b W => ?_, exit_spec⟩
  simp only [barBody, M.bind_run, capture_run, getB_run, setB_run]
  unfold SyncBodyOut
  rw [bar_set_cond W b { W.bar b with state := .broken } rfl]
  rcases condNotifyAll _ _ with ⟨W2, _ | _⟩ <;> rfl

end PyLean.AsyncioLocks
