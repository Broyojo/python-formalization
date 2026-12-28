import PyLean.AsyncioLocks.StepLaws

/-!
# Wrong bodies of the methods in `StepVal*.lean`, each refuted on a concrete world

Each is a mistake that a person could make. The world has three futures, which the tasks 7, 8 and 9
wait for; the first, future 0, is the one of the coroutine that is resumed.
-/

namespace PyLean.AsyncioLocks.StepWrong

open PyLean

/-- What a step gave, comparable: the futures, the handles made ready, the objects, the outcome. -/
def outS : Except Exc Susp → Option Nat × Option Exc × Option Val
  | .ok (.ret v) => (none, none, some v)
  | .ok (.wait f _) => (some f, none, none)
  | .ok .bare => (none, none, none)
  | .error e => (none, some e, none)

structure Obs where
  futs : List FSt
  ready : List Handle
  locks : List LockSt
  events : List EvSt
  sems : List SemSt
  queues : List QSt
  out : Option Nat × Option Exc × Option Val
  deriving DecidableEq

def obs (r : World × Except Exc Susp) : Obs :=
  ⟨r.1.futs.map Fut.st, r.1.ready, r.1.locks, r.1.events, r.1.sems, r.1.queues, outS r.2⟩

def errOf {α : Type} : Except Exc α → Option Exc
  | .ok _ => none
  | .error e => some e

/-- Future 0 in the state `s`, two that sleep behind it. -/
def base (s : FSt) : World :=
  { futs := [{ st := s, cbs := if s = .pending then [7] else [] }, { cbs := [8] }, { cbs := [9] }] }

/-! ## `Queue` -/

def wq (s : FSt) (x : QSt) : World := { base s with queues := [x] }

/-- `put_nowait` without `self._wakeup_next(self._getters)` (the note's). -/
def putNwNoWake (q : Nat) (item : Int) : M Unit := do
  let x ← getQ q
  if x.isShutdown then throw .queueShutDown
  if x.full then throw .queueFull
  let x := qPutRaw x item
  setQ q { x with unfinished := x.unfinished + 1 }
  evClear (.qfin q)

/-- `_wakeup_next` that wakes the first getter only if it is not done, and does not go on. -/
def putNwHeadOnly (q : Nat) (item : Int) : M Unit := do
  putNwNoWake q item
  let x ← getQ q
  match x.getters with
  | [] => pure ()
  | f :: fs =>
    setQ q { x with getters := fs }
    if !(← getFut f).done then futSetResult f .none

/-- The full test before the test for a shutdown. -/
def putNwFullFirst (q : Nat) (item : Int) : M Unit := do
  let x ← getQ q
  if x.full then throw .queueFull
  qPutNowait q item

/-- Every sleeping getter is woken for one item. -/
def putNwWakeAll (q : Nat) (item : Int) : M Unit := do
  putNwNoWake q item
  let x ← getQ q
  for f in x.getters do
    if !(← getFut f).done then futSetResult f .none
  setQ q { x with getters := [] }

theorem put_ex {F : Nat → Int → M Unit} (h : PutNowaitSpec F) (w : World) (q : Nat) (x : Int)
    (hl : q < w.queues.length) (hk : (w.queue q).kind = .fifo)
    (hs : (w.queue q).isShutdown = false) (hf : ¬ IsFull (w.queue q)) :
    (F q x w).1 = setQW (wake .none w (w.queue q).getters).1 q { w.queue q with
      items := (w.queue q).items ++ [x], unfinished := (w.queue q).unfinished + 1,
      finished := { (w.queue q).finished with value := false },
      getters := (wake .none w (w.queue q).getters).2 } := by
  obtain ⟨w', ⟨ys, hy, rfl⟩, h⟩ := (h w q x hl).2.2 hs hf
  rw [hk] at hy
  rw [h, show ys = _ from hy]

theorem not_putNwNoWake : ¬ PutNowaitSpec putNwNoWake := fun h => by
  have := put_ex h (wq .pending { getters := [0, 1] }) 0 5 (by decide) rfl rfl (by unfold IsFull; decide)
  exact absurd (congrArg (fun w => (w.queue 0).getters) this) (by decide)

theorem not_putNwHeadOnly : ¬ PutNowaitSpec putNwHeadOnly := fun h => by
  have := put_ex h (wq .cancelled { getters := [0, 1] }) 0 5 (by decide) rfl rfl (by unfold IsFull; decide)
  exact absurd (congrArg (fun w => (w.queue 0).getters) this) (by decide)

theorem not_putNwWakeAll : ¬ PutNowaitSpec putNwWakeAll := fun h => by
  have := put_ex h (wq .pending { getters := [0, 1] }) 0 5 (by decide) rfl rfl (by unfold IsFull; decide)
  exact absurd (congrArg (fun w => (w.queue 0).getters) this) (by decide)

theorem not_putNwFullFirst : ¬ PutNowaitSpec putNwFullFirst := fun h => by
  have := (h (wq .pending { maxsize := 1, items := [3], isShutdown := true }) 0 5 (by decide)).1 rfl
  exact absurd (congrArg (fun r => errOf r.2) this) (by decide)

/-- `get_nowait` without `self._wakeup_next(self._putters)` (the note's). -/
def getNwNoWake (q : Nat) : M Int := do
  let x ← getQ q
  if x.items.isEmpty then
    if x.isShutdown then throw .queueShutDown
    throw .queueEmpty
  let (x, item) := qGetRaw x
  setQ q x
  return item

/-- The getters are woken instead of the putters. -/
def getNwWrongDeque (q : Nat) : M Int := do
  let i ← getNwNoWake q
  qWakeupGetters q
  return i

/-- A `LifoQueue` that gives its oldest item. -/
def getNwOldest (q : Nat) : M Int := do
  let x ← getQ q
  setQ q { x with kind := .fifo }
  let r ← capture (qGetNowait q)
  let y ← getQ q
  setQ q { y with kind := x.kind }
  rethrow r

/-- A queue that is shut down gives nothing more, although it has items. -/
def getNwShutFirst (q : Nat) : M Int := do
  if (← getQ q).isShutdown then throw .queueShutDown
  qGetNowait q

theorem get_ex {F : Nat → M Int} (h : GetNowaitSpec F) (w : World) (q : Nat)
    (hl : q < w.queues.length) (hn : (w.queue q).items ≠ []) :
    ∃ x ys, Taken (w.queue q).kind (w.queue q).items x ys ∧
      F q w = (setQW (wake .none w (w.queue q).putters).1 q { w.queue q with
        items := ys, putters := (wake .none w (w.queue q).putters).2 }, .ok x) := by
  obtain ⟨x, w', ⟨ys, hy, rfl⟩, h⟩ := (h w q hl).2.2 hn
  exact ⟨x, ys, hy, h⟩

theorem get_putters {F : Nat → M Int} (h : GetNowaitSpec F) (w : World) (q : Nat)
    (hl : q < w.queues.length) (hn : (w.queue q).items ≠ []) :
    ((F q w).1.queue q).putters = (wake .none w (w.queue q).putters).2 := by
  obtain ⟨x, ys, -, h⟩ := get_ex h w q hl hn
  rw [h, setQW_queue _ _ (by rw [wake_queues]; exact hl)]

theorem not_getNwNoWake : ¬ GetNowaitSpec getNwNoWake := fun h => by
  exact absurd (get_putters h (wq .pending { items := [3], putters := [0, 1] }) 0 (by decide) (by decide)) (by decide)

theorem not_getNwWrongDeque : ¬ GetNowaitSpec getNwWrongDeque := fun h => by
  exact absurd (get_putters h (wq .pending { items := [3], putters := [0], getters := [1] }) 0
    (by decide) (by decide)) (by decide)

theorem not_getNwOldest : ¬ GetNowaitSpec getNwOldest := fun h => by
  obtain ⟨x, ys, hy, h⟩ := get_ex h (wq .pending { kind := .lifo, items := [3, 4] }) 0 (by decide) (by decide)
  have h1 : (Except.ok 3 : Except Exc Int) = .ok x := congrArg Prod.snd h
  cases h1
  have h2 : [3, 4] = ys ++ [3] := hy
  exact absurd (congrArg List.getLast? h2) (by simp)

theorem not_getNwShutFirst : ¬ GetNowaitSpec getNwShutFirst := fun h => by
  obtain ⟨x, ys, -, h⟩ := get_ex h (wq .pending { items := [3], isShutdown := true }) 0 (by decide) (by decide)
  have h1 : (Except.error .queueShutDown : Except Exc Int) = .ok x := congrArg Prod.snd h
  cases h1

/-- `put` after its `await`, with another `except:` clause and another loop. -/
def putResume (ex : Nat → Nat → Exc → M Unit) (loop : Nat → Int → M (Option Nat)) (q f : Nat) (x : Int)
    (exc : Option Exc) : M Susp := do
  match ← capture (awaitResume f exc) with
  | .error e => do ex q f e; return .bare
  | .ok _ =>
    match ← loop q x with
    | none => return .ret .none
    | some g => return .wait g (.qPut q g x)

/-- The putter stays in the deque (the note's). -/
def exStays (q f : Nat) (e : Exc) : M Unit := do
  discard (futCancel f)
  if !(← getQ q).full && !(← getFut f).isCancelled then qWakeupPutters q
  throw e

/-- The wake-up is not passed on (the note's). -/
def exNoPass (q f : Nat) (e : Exc) : M Unit := do
  discard (futCancel f)
  let x ← getQ q
  match dequeRemove x.putters f with
  | .ok ws => setQ q { x with putters := ws }
  | .error _ => pure ()
  throw e

/-- The next one is woken without a look at `cancelled()`. -/
def exAlways (q f : Nat) (e : Exc) : M Unit := do
  discard (futCancel f)
  let x ← getQ q
  match dequeRemove x.putters f with
  | .ok ws => setQ q { x with putters := ws }
  | .error _ => pure ()
  if !(← getQ q).full then qWakeupPutters q
  throw e

/-- `if self.full():` instead of `while self.full():`: no second test. -/
def loopOnce (q : Nat) (x : Int) : M (Option Nat) := do qPutNowait q x; return none

abbrev putStart (q : Nat) (x : Int) : M Susp := opStart 0 (.qPut q x)

theorem not_putStays : ¬ PutSpec putStart (putResume exStays qPutLoop) := fun h => by
  have := (((h (wq .cancelled { maxsize := 1, items := [3], putters := [0, 1] }) 0 5 (by decide)).2 0 none).2
    .cancelled rfl).2.1 rfl
  exact absurd (congrArg obs this) (by decide)

theorem not_putNoPass : ¬ PutSpec putStart (putResume exNoPass qPutLoop) := fun h => by
  have := ((((h (wq (.result .none) { maxsize := 1, putters := [1, 2] }) 0 5 (by decide)).2 0
    (some .cancelled)).2 .cancelled rfl).2.2 .none rfl).2 (by unfold IsFull; decide)
  exact absurd (congrArg obs this) (by decide)

theorem not_putAlways : ¬ PutSpec putStart (putResume exAlways qPutLoop) := fun h => by
  have := (((h (wq .cancelled { maxsize := 1, putters := [0, 1] }) 0 5 (by decide)).2 0 none).2
    .cancelled rfl).2.1 rfl
  exact absurd (congrArg obs this) (by decide)

theorem not_putOnce : ¬ PutSpec putStart (putResume qPutExcept loopOnce) := fun h => by
  have := (((h (wq (.result .none) { maxsize := 1, items := [3], putters := [1] }) 0 5 (by decide)).2 0
    none).1 .none rfl).2.1 rfl (by unfold IsFull; decide)
  exact absurd (congrArg obs this) (by decide)

/-- `get` after its `await`, with another `except:` clause and another loop. -/
def getResume (ex : Nat → Nat → Exc → M Unit) (loop : Nat → M (Sum Nat Int)) (q f : Nat)
    (exc : Option Exc) : M Susp := do
  match ← capture (awaitResume f exc) with
  | .error e => do ex q f e; return .bare
  | .ok _ =>
    match ← loop q with
    | .inr v => return .ret (.int v)
    | .inl g => return .wait g (.qGet q g)

def gxStays (q f : Nat) (e : Exc) : M Unit := do
  discard (futCancel f)
  if !(← getQ q).items.isEmpty && !(← getFut f).isCancelled then qWakeupGetters q
  throw e

def gxNoPass (q f : Nat) (e : Exc) : M Unit := do
  discard (futCancel f)
  let x ← getQ q
  match dequeRemove x.getters f with
  | .ok ws => setQ q { x with getters := ws }
  | .error _ => pure ()
  throw e

/-- The next getter is woken although the queue is empty. -/
def gxEmpty (q f : Nat) (e : Exc) : M Unit := do
  discard (futCancel f)
  let x ← getQ q
  match dequeRemove x.getters f with
  | .ok ws => setQ q { x with getters := ws }
  | .error _ => pure ()
  if !(← getFut f).isCancelled then qWakeupGetters q
  throw e

/-- No second test: another `get` may have taken the item. -/
def getOnce (q : Nat) : M (Sum Nat Int) := do return .inr (← qGetNowait q)

abbrev getStart (q : Nat) : M Susp := opStart 0 (.qGet q)

theorem not_getStays : ¬ GetSpec getStart (getResume gxStays qGetLoop) := fun h => by
  have := (((h (wq .cancelled { getters := [0, 1] }) 0 (by decide)).2 0 none).2 .cancelled rfl).2.1 rfl
  exact absurd (congrArg obs this) (by decide)

theorem not_getNoPass : ¬ GetSpec getStart (getResume gxNoPass qGetLoop) := fun h => by
  have := ((((h (wq (.result .none) { items := [3], getters := [1, 2] }) 0 (by decide)).2 0
    (some .cancelled)).2 .cancelled rfl).2.2 .none rfl).2 (by decide)
  exact absurd (congrArg obs this) (by decide)

theorem not_getEmpty : ¬ GetSpec getStart (getResume gxEmpty qGetLoop) := fun h => by
  have := ((((h (wq (.result .none) { getters := [1, 2] }) 0 (by decide)).2 0
    (some .cancelled)).2 .cancelled rfl).2.2 .none rfl).1 (by decide)
  exact absurd (congrArg obs this) (by decide)

theorem not_getOnce : ¬ GetSpec getStart (getResume qGetExcept getOnce) := fun h => by
  have := (((h (wq (.result .none) { getters := [1] }) 0 (by decide)).2 0 none).1 .none rfl).2.1 rfl rfl
  exact absurd (congrArg obs this) (by decide)

/-! ## `Event.wait`, `Queue.join` -/

/-- The future is removed only after a good `await` (no `finally`; the note's). -/
def evNoFinally (r : EvRef) (v : Val) (f : Nat) (exc : Option Exc) : M Susp := do
  discard (awaitResume f exc)
  evWaitResume r f none
  return .ret v

/-- `while not self._value:` around the `await`. -/
def evAgain (r : EvRef) (v : Val) (f : Nat) (exc : Option Exc) : M Susp := do
  evWaitResume r f exc
  match ← evWait0 r with
  | none => return .ret v
  | some g => return .wait g (.evWait r g)

/-- The result `v` in place of the right one. -/
def evResult (r : EvRef) (v : Val) (f : Nat) (exc : Option Exc) : M Susp := do
  evWaitResume r f exc; return .ret v

def we (s : FSt) (x : EvSt) : World := { base s with events := [x] }

abbrev evStart (e : Nat) : M Susp := opStart 0 (.eWait e)

theorem not_evNoFinally : ¬ EventWaitSpec evStart (fun e => evNoFinally (.ev e) (.bool true)) := fun h => by
  have := ((h (we .cancelled { waiters := [0, 1] }) 0).2.2 0 none).1 (by decide)
  exact absurd (congrArg obs this) (by decide)

theorem not_evAgain : ¬ EventWaitSpec evStart (fun e => evAgain (.ev e) (.bool true)) := fun h => by
  have := ((h (we (.result (.bool true)) { waiters := [0, 1] }) 0).2.2 0 none).1 (by decide)
  exact absurd (congrArg obs this) (by decide)

theorem not_evNone : ¬ EventWaitSpec evStart (fun e => evResult (.ev e) .none) := fun h => by
  have := ((h (we (.result (.bool true)) { waiters := [0, 1] }) 0).2.2 0 none).1 (by decide)
  exact absurd (congrArg obs this) (by decide)

abbrev joinStart (q : Nat) : M Susp := opStart 0 (.qJoin q)

/-- `join` that waits for a future which nobody completes (the note's). -/
def joinLost (q : Nat) : M Susp := do
  if (← getQ q).unfinished > 0 then
    let f ← newFut (.ev (.qfin q))
    return .wait f (.evWait (.qfin q) f)
  return .ret .none

/-- `join` that waits also if there is nothing to do. -/
def joinAlways (q : Nat) : M Susp := do
  match ← evWait0 (.qfin q) with
  | none => return .ret .none
  | some f => return .wait f (.evWait (.qfin q) f)

theorem not_joinLost : ¬ JoinSpec joinLost (fun q f exc => resumeFrame (.evWait (.qfin q) f) exc) := fun h => by
  have := (h (wq .pending { unfinished := 1, finished := {} }) 0 (by decide)).2.2.1 (by decide) rfl
  exact absurd (congrArg obs this) (by decide)

theorem not_joinAlways : ¬ JoinSpec joinAlways (fun q f exc => resumeFrame (.evWait (.qfin q) f) exc) := fun h => by
  have := (h (wq .pending { unfinished := 0, finished := {} }) 0 (by decide)).1 (by decide)
  exact absurd (congrArg obs this) (by decide)

theorem not_joinNoFinally : ¬ JoinSpec joinStart (fun q => evNoFinally (.qfin q) .none) := fun h => by
  have := ((h (wq .cancelled { finished := { waiters := [0, 1] } }) 0 (by decide)).2.2.2.1 0 none).1 (by decide)
  exact absurd (congrArg obs this) (by decide)

theorem not_joinTrue : ¬ JoinSpec joinStart (fun q => evResult (.qfin q) (.bool true)) := fun h => by
  have := ((h (wq (.result (.bool true)) { finished := { waiters := [0, 1] } }) 0 (by decide)).2.2.2.1 0 none).1
    (by decide)
  exact absurd (congrArg obs this) (by decide)

/-! ## `Lock.acquire` -/

def wl (s : FSt) (x : LockSt) : World := { base s with locks := [x] }

def lockRemove (l f : Nat) : M Unit := do
  let s ← getL l
  let ws ← rethrow (dequeRemove s.waiters f)
  setL l { s with waiters := ws }

def lockGot (l : Nat) : M Susp := do
  let s ← getL l
  setL l { s with locked := true, acqOk := s.acqOk + 1 }
  return .ret (.bool true)

/-- No `finally`: the future is removed only after a good `await` (the note's). -/
def lockNoFinally (l f : Nat) (exc : Option Exc) : M Susp := do
  match ← capture (discard (awaitResume f exc)) with
  | .error .cancelled =>
    if !(← getL l).locked then lockWakeUpFirst l
    throw .cancelled
  | .error e => throw e
  | .ok () => do lockRemove l f; lockGot l

/-- The wake-up of a cancelled `acquire` is lost. -/
def lockNoPass (l f : Nat) (exc : Option Exc) : M Susp := do
  finallyM (discard (awaitResume f exc)) (lockRemove l f)
  lockGot l

/-- The next waiter is woken although the lock is held. -/
def lockPassHeld (l f : Nat) (exc : Option Exc) : M Susp := do
  match ← capture (finallyM (discard (awaitResume f exc)) (lockRemove l f)) with
  | .error .cancelled => do lockWakeUpFirst l; throw .cancelled
  | .error e => throw e
  | .ok () => lockGot l

/-- `acquire` that takes a free lock past the tasks that wait for it. -/
def lockBarge (l : Nat) : M Susp := do
  if !(← getL l).locked then lockGot l
  else lockAcqOp l .op (.bool true)

abbrev lockResume (l f : Nat) (exc : Option Exc) : M Susp := resumeFrame (.lockAcq l f .op) exc

theorem not_lockNoFinally : ¬ LockAcquireSpec (fun l => opStart 0 (.lAcq l)) lockNoFinally := fun h => by
  have := (((h (wl .cancelled { waiters := [0, 1] }) 0 (by decide)).2.2 0 none).2 (by decide)).2.1 rfl
  exact absurd (congrArg obs this) (by decide)

theorem not_lockNoPass : ¬ LockAcquireSpec (fun l => opStart 0 (.lAcq l)) lockNoPass := fun h => by
  have := (((h (wl (.result (.bool true)) { waiters := [0, 1] }) 0 (by decide)).2.2 0 (some .cancelled)).2
    (by decide)).2.1 rfl
  exact absurd (congrArg obs this) (by decide)

theorem not_lockPassHeld : ¬ LockAcquireSpec (fun l => opStart 0 (.lAcq l)) lockPassHeld := fun h => by
  have := (((h (wl .cancelled { locked := true, waiters := [0, 1] }) 0 (by decide)).2.2 0 none).2 (by decide)).2.1 rfl
  exact absurd (congrArg obs this) (by decide)

theorem not_lockBarge : ¬ LockAcquireSpec lockBarge lockResume := fun h => by
  have := (h (wl .pending { waiters := [1] }) 0 (by decide)).2.1 (by decide)
  exact absurd (congrArg obs this) (by decide)

/-! ## The semaphores -/

def ws (s : FSt) (x : SemSt) : World := { base s with sems := [x] }

/-- `_wake_up_next` without `return True` (the note's). -/
def wunNoTrue (s : Nat) : M Bool := do discard (semWakeUpNext s); return false

/-- The value does not go down. -/
def wunKeeps (s : Nat) : M Bool := do
  let v := (← getS s).value
  let r ← semWakeUpNext s
  let x ← getS s
  setS s { x with value := v }
  return r

/-- Only the first waiter is looked at. -/
def wunHead (s : Nat) : M Bool := do semWakeScan s ((← getS s).waiters.take 1)

theorem not_wunNoTrue : ¬ WakeUpNextSpec wunNoTrue := fun h => by
  have := (h (ws .pending { waiters := [0, 1] }) 0 (by decide)).2 [] 0 [1] rfl (by decide) rfl
  exact absurd (congrArg (fun r => r.2.toOption) this) (by decide)

theorem not_wunKeeps : ¬ WakeUpNextSpec wunKeeps := fun h => by
  have := (h (ws .pending { waiters := [0, 1] }) 0 (by decide)).2 [] 0 [1] rfl (by decide) rfl
  exact absurd (congrArg (fun r => r.1.sems) this) (by decide)

theorem not_wunHead : ¬ WakeUpNextSpec wunHead := fun h => by
  have := (h (ws .cancelled { waiters := [0, 1] }) 0 (by decide)).2 [0] 1 [] rfl (by decide) rfl
  exact absurd (congrArg (fun r => r.2.toOption) this) (by decide)

/-- `acquire` after its `await`: `give` says when a permit is put back, `loop` is the end. -/
def semResume (give : Fut → Bool) (loop : Nat → Except Exc Unit → M Unit) (s f : Nat) (exc : Option Exc) : M Susp := do
  let r ← capture (finallyM (discard (awaitResume f exc)) (do
    let x ← getS s
    let ws ← rethrow (dequeRemove x.waiters f)
    setS s { x with waiters := ws }))
  if r matches .error .cancelled then
    if give (← getFut f) then
      let x ← getS s
      setS s { x with value := x.value + 1 }
  loop s r
  rethrow r
  let x ← getS s
  setS s { x with acqOk := x.acqOk + 1 }
  return .ret (.bool true)

def wakeAll (s : Nat) : M Unit := do semWakeLoop s ((← getS s).waiters.length + 1)
def granted (f : Fut) : Bool := f.done && !f.isCancelled

/-- Cancelled after the grant, it does not wake the next one (the note's). -/
abbrev semNoLoop := semResume granted fun _ _ => pure ()
/-- A permit is put back also if none was given. -/
abbrev semMint := semResume (fun _ => true) fun s _ => wakeAll s
/-- One waiter is woken at most, though more permits are there. -/
abbrev semWakeOne := semResume granted fun s _ => do
  if (← getS s).value > 0 then discard (semWakeUpNext s)
/-- The next ones are woken only after a cancellation. -/
abbrev semOnlyErr := semResume granted fun s r => match r with
  | .ok _ => pure ()
  | .error _ => wakeAll s

/-- `acquire` that takes a permit past the tasks that wait. -/
def semBarge (s : Nat) : M Susp := do
  let x ← getS s
  if x.value > 0 then
    setS s { x with value := x.value - 1, acqOk := x.acqOk + 1 }
    return .ret (.bool true)
  opStart 0 (.sAcq s)

abbrev semStart (s : Nat) : M Susp := opStart 0 (.sAcq s)

theorem not_semNoLoop : ¬ SemAcquireSpec semStart semNoLoop := fun h => by
  have := (h (ws (.result (.bool true)) { value := 0, waiters := [0, 1] }) 0 (by decide)).2.2 0 (some .cancelled)
    (by decide) (by decide) (by decide)
  exact absurd (congrArg obs this) (by decide)

theorem not_semMint : ¬ SemAcquireSpec semStart semMint := fun h => by
  have := (h (ws .cancelled { value := 0, waiters := [0, 1] }) 0 (by decide)).2.2 0 none
    (by decide) (by decide) (by decide)
  exact absurd (congrArg obs this) (by decide)

theorem not_semWakeOne : ¬ SemAcquireSpec semStart semWakeOne := fun h => by
  have := (h (ws (.result (.bool true)) { value := 2, waiters := [0, 1, 2] }) 0 (by decide)).2.2 0 none
    (by decide) (by decide) (by decide)
  exact absurd (congrArg obs this) (by decide)

theorem not_semOnlyErr : ¬ SemAcquireSpec semStart semOnlyErr := fun h => by
  have := (h (ws (.result (.bool true)) { value := 1, waiters := [0, 1] }) 0 (by decide)).2.2 0 none
    (by decide) (by decide) (by decide)
  exact absurd (congrArg obs this) (by decide)

theorem not_semBarge : ¬ SemAcquireSpec semBarge (fun s f exc => resumeFrame (.semAcq s f) exc) := fun h => by
  have := (h (ws .pending { value := 1, waiters := [1] }) 0 (by decide)).2.1 (by decide)
  exact absurd (congrArg obs this) (by decide)

/-- `release` with the test `bad value bound`. -/
def relWith (bad : Int → Int → Bool) (s : Nat) : M Unit := do
  let x ← getS s
  if let some b := x.bound then
    if bad x.value b then throw (.valueError "BoundedSemaphore released too many times")
  setS s { x with value := x.value + 1, relOk := x.relOk + 1 }
  discard (semWakeUpNext s)

/-- The value goes up before the test, and stays up. -/
def relLate (s : Nat) : M Unit := do
  let x ← getS s
  setS s { x with value := x.value + 1 }
  if let some b := x.bound then
    if x.value + 1 > b then throw (.valueError "BoundedSemaphore released too many times")
  setS s x
  semRelease s

/-- Without a check (the note's), and with `>` for `>=`. -/
theorem not_relNoCheck : ¬ BoundedReleaseSpec (relWith fun _ _ => false) := fun h => by
  have := ((h (ws .pending { value := 1, bound := some 1 }) 0 (by decide)).1 1 rfl).1 (by decide)
  exact absurd (congrArg (fun r => errOf r.2) this) (by decide)

theorem not_relGt : ¬ BoundedReleaseSpec (relWith fun v b => v > b) := fun h => by
  have := ((h (ws .pending { value := 1, bound := some 1 }) 0 (by decide)).1 1 rfl).1 (by decide)
  exact absurd (congrArg (fun r => errOf r.2) this) (by decide)

theorem not_relLate : ¬ BoundedReleaseSpec relLate := fun h => by
  have := ((h (ws .pending { value := 1, bound := some 1 }) 0 (by decide)).1 1 rfl).1 (by decide)
  exact absurd (congrArg (fun r => r.1.sems) this) (by decide)

/-- `_bound_value = value + 1` (the note's). -/
def bInitPlus (v : Int) (o : BSemObj) : BSemObj × Except Exc Unit :=
  let r := bsemInit v o; ({ r.1 with boundValue := some (v + 1) }, r.2)
/-- `value or 1`. -/
def bInitOr (v : Int) (o : BSemObj) : BSemObj × Except Exc Unit := bsemInit (if v = 0 then 1 else v) o
/-- `if value <= 0`. -/
def bInitLe (v : Int) (o : BSemObj) : BSemObj × Except Exc Unit :=
  if v ≤ 0 then (o, .error (.valueError "Semaphore initial value must be >= 0")) else bsemInit v o

theorem not_bInitPlus : ¬ BoundedInitSpec bInitPlus := fun h => by
  exact absurd (congrArg (·.1) ((h 1).2 (by decide)).1) (by decide)
theorem not_bInitOr : ¬ BoundedInitSpec bInitOr := fun h => by
  exact absurd (congrArg (·.1) ((h 0).2 (by decide)).1) (by decide)
theorem not_bInitLe : ¬ BoundedInitSpec bInitLe := fun h => by
  exact absurd (congrArg (·.1) ((h 0).2 (by decide)).1) (by decide)

end PyLean.AsyncioLocks.StepWrong
