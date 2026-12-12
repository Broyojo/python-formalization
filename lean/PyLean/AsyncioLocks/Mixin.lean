import PyLean.AsyncioLocks.Barrier
import PyLean.AsyncioLocks.SemConserve

/-!
# `_ContextManagerMixin` and `Barrier.__aenter__` over any receiver (`locks.py:12-20, 503-506`)

```
class _ContextManagerMixin:
    async def __aenter__(self):
        await self.acquire()
        return None

    async def __aexit__(self, exc_type, exc, tb):
        self.release()
...
class Barrier(mixins._LoopBoundMixin):
    async def __aenter__(self):
        return await self.wait()
```

The mixin serves `Lock`, `Condition`, `Semaphore` and `BoundedSemaphore` (`locks.py:23, 219, 352,
451`) and every subclass of them. `self.acquire` is an ordinary attribute lookup on `self`: for a
`Lock` or `Semaphore` it finds the method on `type(self)` (a subclass may override it), for a
`Condition` it finds the bound method of its lock stored in the instance by `__init__`
(`locks.py:235-237`). So the bodies are modelled over an arbitrary receiver:

* `Awaitable.call` evaluates `self.acquire()` (or `self.wait()`) and gets its awaitable: the
  attribute lookup, the call, and `__await__`; any of them may raise or change the state `σ`.
* `Awaitable.step` is one segment of the awaited iterator: resumed with `send(None)` (`none`) or
  `throw(e)` (`some e`), it returns a value, raises, or yields an object to the event loop and
  stops in a new iterator state. `await` forwards `send`/`throw` to it and passes every yielded
  object up (PEP 492, `yield from`).
* `self.release()` is a call whose result is discarded (`AExit`); a `release` that is itself
  `async def` only creates a coroutine, which is never awaited.

The event loop resumes the outer coroutine with `send(None)` or `throw(e)` (`Task.__step`); `drive`
feeds a list of such inputs and records the objects yielded, the final state and the outcome.

`AwFrame` is where the outer coroutine is stopped: not started, or inside the `await` with the
inner iterator's state. Scope: `close()` (`GeneratorExit`) and the warnings machinery are not
modelled; `__aexit__`'s three arguments are not read by its body.
-/

namespace PyLean.AsyncioLocks

/-- One segment of an awaited iterator (see the module docstring). -/
abbrev AwSeg (σ E Y V ι : Type) := ι → Option E → σ → σ × Except E (Sum V (Y × ι))

/-- `self.acquire()` / `self.wait()` for an arbitrary receiver: evaluating the call expression
(lookup, call, `__await__`), then the segments of the awaitable it gives. -/
structure Awaitable (σ E Y V ι : Type) where
  call : σ → σ × Except E ι
  step : AwSeg σ E Y V ι

/-- Where a coroutine whose body is `await <call>` followed by a `return` is stopped. -/
inductive AwFrame (ι : Type) where
  | start
  | inAwait (i : ι)

section
variable {σ E Y V V' ι : Type}

/-- One segment of the inner iterator seen through `await`: a yield is passed up (the outer
coroutine stops inside the `await`), an exception propagates, a return value `v` continues the
outer body, which returns `k v`. -/
def awaitSeg (step : AwSeg σ E Y V ι) (k : V → V') (i : ι) (x : Option E) (s : σ) :
    σ × Except E (Sum V' (Y × AwFrame ι)) :=
  match step i x s with
  | (s1, .error e) => (s1, .error e)
  | (s1, .ok (.inl v)) => (s1, .ok (.inl (k v)))
  | (s1, .ok (.inr (y, i1))) => (s1, .ok (.inr (y, .inAwait i1)))

/-- A coroutine `async def f(self): return k(await <call>)`, one segment: `throw(e)` into the
unstarted coroutine raises `e` without running the body; `send(None)` evaluates the call (its
exception propagates) and starts awaiting; resumed inside the `await`, the inner iterator gets the
input. -/
def awaitCoro (A : Awaitable σ E Y V ι) (k : V → V') :
    AwFrame ι → Option E → σ → σ × Except E (Sum V' (Y × AwFrame ι))
  | .start, some e, s => (s, .error e)
  | .start, none, s =>
    match A.call s with
    | (s1, .error e) => (s1, .error e)
    | (s1, .ok i) => awaitSeg A.step k i none s1
  | .inAwait i, x, s => awaitSeg A.step k i x s

/-- **`_ContextManagerMixin.__aenter__`** (`locks.py:13-17`): `await self.acquire()`, whose value
is dropped, then `return None` (`noneV`). -/
def mixinAEnter (acquire : Awaitable σ E Y V ι) (noneV : V') :
    AwFrame ι → Option E → σ → σ × Except E (Sum V' (Y × AwFrame ι)) :=
  awaitCoro acquire (fun _ => noneV)

/-- **`Barrier.__aenter__`** (`locks.py:503-506`): `return await self.wait()`. -/
def barAEnter (wait : Awaitable σ E Y V ι) :
    AwFrame ι → Option E → σ → σ × Except E (Sum V (Y × AwFrame ι)) :=
  awaitCoro wait id

/-- **`_ContextManagerMixin.__aexit__`** (`locks.py:19-20`), a coroutine without `await`: its
one segment calls `self.release()` (`release`, any receiver's; its value is dropped, its
exception propagates) and returns `None`; `throw(e)` before the start raises `e`. -/
def mixinAExit (release : σ → σ × Except E V) (noneV : V') (x : Option E) (s : σ) :
    σ × Except E V' :=
  match x with
  | some e => (s, .error e)
  | none =>
    match release s with
    | (s1, .ok _) => (s1, .ok noneV)
    | (s1, .error e) => (s1, .error e)

/-- Drive a coroutine with the event loop's inputs (`none` = `send(None)`, `some e` =
`throw(e)`): the objects it yields, the final state, and its outcome (`none` while it is still
suspended when the inputs run out). -/
def drive {F : Type} (seg : F → Option E → σ → σ × Except E (Sum V (Y × F))) :
    F → List (Option E) → σ → List Y × σ × Option (Except E V)
  | _, [], s => ([], s, none)
  | fr, x :: xs, s =>
    match seg fr x s with
    | (s1, .error e) => ([], s1, some (.error e))
    | (s1, .ok (.inl v)) => ([], s1, some (.ok v))
    | (s1, .ok (.inr (y, fr1))) =>
      match drive seg fr1 xs s1 with
      | (ys, s2, r) => (y :: ys, s2, r)

/-- The outcome's return value mapped by `k`. -/
def mapOut (k : V → V') : List Y × σ × Option (Except E V) → List Y × σ × Option (Except E V')
  | (ys, s, r) => (ys, s, r.map fun x => match x with
    | .ok v => .ok (k v)
    | .error e => .error e)

theorem drive_await (A : Awaitable σ E Y V ι) (k : V → V') :
    ∀ (xs : List (Option E)) (i : ι) (s : σ),
      drive (awaitCoro A k) (.inAwait i) xs s = mapOut k (drive A.step i xs s)
  | [], _, _ => rfl
  | x :: xs, i, s => by
    simp only [drive, awaitCoro, awaitSeg]
    rcases A.step i x s with ⟨s1, e | v | ⟨y, i1⟩⟩
    · rfl
    · rfl
    · simp only [drive_await A k xs i1 s1]
      rcases drive A.step i1 xs s1 with ⟨ys, s2, r⟩
      rfl

/-- Driving `async def f(self): return k(await <call>)` from the start. -/
theorem drive_awaitCoro (A : Awaitable σ E Y V ι) (k : V → V') (xs : List (Option E)) (s : σ) :
    drive (awaitCoro A k) .start (none :: xs) s =
      (match A.call s with
       | (s1, .error e) => ([], s1, some (.error e))
       | (s1, .ok i) => mapOut k (drive A.step i (none :: xs) s1)) := by
  rcases h : A.call s with ⟨s1, e | i⟩
  · simp only [drive, awaitCoro, h]
  · have := drive_await A k (none :: xs) i s1
    simp only [drive, awaitCoro, awaitSeg] at this ⊢
    simp only [h]
    exact this

end

/-! ## `_ContextManagerMixin.__aenter__` -/

/-- **`_ContextManagerMixin.__aenter__`** (`locks.py:13-17`).

*Any receiver.* For every receiver whose `self.acquire()` is any fallible call giving any
awaitable (a `Lock`'s or `Semaphore`'s method on `type(self)`, a subclass override, a
`Condition`'s stored bound method), every state and every sequence of `send(None)`/`throw(e)`
inputs from the event loop: driving `self.__aenter__()` evaluates `self.acquire()` exactly once at
its first `send(None)` (its exception is the outcome, with its state change), then yields exactly
the objects the awaited acquire yields, with the same state changes and the same exception, and
where acquire returns any value `v` it returns `None` instead. A `throw(e)` before the start
raises `e` and calls nothing.

*The scheduler model.* For a `Lock` (and a `Condition`, whose `acquire` is its lock's) and a
`Semaphore`/`BoundedSemaphore`: `__aenter__` has exactly the segments of `acquire()` with `None`
where acquire returns `True`: taken at once (`fastAcq`, a semaphore that is not `locked()`) it
takes the lock / a permit without suspending; otherwise it appends the same fresh pending future
and suspends on it; resumed in any world with any thrown-in exception it has exactly the effect
of acquire's resumption, raises what that raises (`CancelledError` included) and otherwise
returns `None`. -/
def AEnterSpec : Prop :=
  (∀ (σ E Y V V' ι : Type) (acquire : Awaitable σ E Y V ι) (noneV : V') (xs : List (Option E))
      (s : σ),
    drive (mixinAEnter acquire noneV) .start (none :: xs) s =
      (match acquire.call s with
       | (s1, .error e) => ([], s1, some (.error e))
       | (s1, .ok i) => mapOut (fun _ => noneV) (drive acquire.step i (none :: xs) s1)) ∧
    ∀ e, drive (mixinAEnter acquire noneV) .start (some e :: xs) s = ([], s, some (.error e))) ∧
  AEnterLockSpec ∧
  (∀ (t c : Nat) (W : World), opStart t (.cEnter c) W = opStart t (.lEnter (W.cond c).lock) W) ∧
  (∀ (t s : Nat) (W : World),
    opStart t (.sEnter s) W =
      if lockedB W s = false then (acqFastS W s, .ok (.ret .none))
      else (acqSlowS W s, .ok (.wait W.futs.length (.semEnter s W.futs.length)))) ∧
  (∀ (t s : Nat) (W : World),
    opStart t (.sAcq s) W =
      if lockedB W s = false then (acqFastS W s, .ok (.ret (.bool true)))
      else (acqSlowS W s, .ok (.wait W.futs.length (.semAcq s W.futs.length)))) ∧
  (∀ (s f : Nat) (exc : Option Exc) (W : World),
    resumeFrame (.semEnter s f) exc W =
      match semAcquireResume s f exc W with
      | (W', .ok ()) => (W', .ok (.ret .none))
      | (W', .error e) => (W', .error e)) ∧
  (∀ (s f : Nat) (exc : Option Exc) (W : World),
    resumeFrame (.semAcq s f) exc W =
      match semAcquireResume s f exc W with
      | (W', .ok ()) => (W', .ok (.ret (.bool true)))
      | (W', .error e) => (W', .error e))

theorem semOp_run (s : Nat) (v : Val) (mk : Nat → Frame) (W : World) :
    (do match ← semAcquire0 s with
        | none => return Susp.ret v
        | some f => return Susp.wait f (mk f) : M Susp) W =
      if lockedB W s = false then (acqFastS W s, .ok (.ret v))
      else (acqSlowS W s, .ok (.wait W.futs.length (mk W.futs.length))) := by
  rw [M.bind_run, semAcquire0_run]
  by_cases h : lockedB W s = false
  · rw [if_pos h, if_pos h]; rfl
  · rw [if_neg h, if_neg h]; rfl

theorem aenter_proven : AEnterSpec := by
  refine ⟨fun σ E Y V V' ι A noneV xs s => ⟨drive_awaitCoro A _ xs s, fun e => rfl⟩,
    aenterLock_proven, fun t c W => rfl, fun t s W => semOp_run s .none (.semEnter s) W,
    fun t s W => semOp_run s (.bool true) (.semAcq s) W, fun s f exc W => ?_, fun s f exc W => ?_⟩
  · show (semAcquireResume s f exc >>= fun _ => pure (Susp.ret .none)) W = _
    rw [M.bind_run]; rcases semAcquireResume s f exc W with ⟨W', _ | _⟩ <;> rfl
  · show (semAcquireResume s f exc >>= fun _ => pure (Susp.ret (.bool true))) W = _
    rw [M.bind_run]; rcases semAcquireResume s f exc W with ⟨W', _ | _⟩ <;> rfl

/-! ## `_ContextManagerMixin.__aexit__` -/

/-- **`_ContextManagerMixin.__aexit__`** (`locks.py:19-20`).

*Any receiver.* For every receiver whose `self.release()` is any fallible call (a subclass
override, an `async def` that only returns a coroutine, a stored bound method) and every state:
the first `send(None)` calls it exactly once; its exception propagates with its state change;
otherwise the coroutine returns `None` whatever `release()` returned, so `async with` never
suppresses the body's exception. A `throw(e)` before the start raises `e` and calls nothing.

*The scheduler model.* For a `Lock` (and a `Condition`'s lock) as `AExitLockSpec`: unlocks a
locked lock and wakes the first pending waiter, else `RuntimeError('Lock is not acquired.')`. For a
`Semaphore`/`BoundedSemaphore`: exactly `release()`'s effect, then `None`; a `BoundedSemaphore`
whose value has reached its initial value raises `ValueError('BoundedSemaphore released too many
times')` with nothing changed; a plain `Semaphore` (no bound) adds one to `_value` when no waiter
is pending (`release()`'s wake-up then finds none). -/
def AExitSpec : Prop :=
  (∀ (σ E V V' : Type) (release : σ → σ × Except E V) (noneV : V') (s : σ),
    mixinAExit release noneV none s =
      (match release s with
       | (s1, .ok _) => (s1, .ok noneV)
       | (s1, .error e) => (s1, .error e)) ∧
    ∀ e, mixinAExit release noneV (some e) s = (s, .error e)) ∧
  AExitLockSpec ∧
  (∀ (t c : Nat) (W : World), opStart t (.cExit c) W = opStart t (.lExit (W.cond c).lock) W) ∧
  (∀ (t s : Nat) (W : World),
    opStart t (.sExit s) W =
      match semRelease s W with
      | (W', .ok ()) => (W', .ok (.ret .none))
      | (W', .error e) => (W', .error e)) ∧
  (∀ (t s : Nat) (W : World) (b : Int), (W.sem s).bound = some b → b ≤ (W.sem s).value →
    opStart t (.sExit s) W = (W, .error (.valueError "BoundedSemaphore released too many times"))) ∧
  (∀ (t s : Nat) (W : World), s < W.sems.length → (W.sem s).bound = none →
    (W.sem s).waiters = [] →
    opStart t (.sExit s) W =
      ({ W with sems := W.sems.set s { W.sem s with value := (W.sem s).value + 1,
                                                    relOk := (W.sem s).relOk + 1 } },
       .ok (.ret .none)))

theorem aexit_proven : AExitSpec := by
  refine ⟨fun σ E V V' rel noneV s => ⟨rfl, fun e => rfl⟩, aexitLock_proven, fun t c W => rfl,
    fun t s W => ?_, fun t s W b hb hv => ?_, fun t s W hs hb hw => ?_⟩
  · show (semRelease s >>= fun _ => pure (Susp.ret .none)) W = _
    rw [M.bind_run]; rcases semRelease s W with ⟨W', _ | _⟩ <;> rfl
  · show (semRelease s >>= fun _ => pure (Susp.ret .none)) W = _
    have hv' : (W.sem s).value ≥ b := hv
    simp [semRelease, M.bind_run, getS_run, hb, hv']
  · show (semRelease s >>= fun _ => pure (Susp.ret .none)) W = _
    simp only [semRelease, M.bind_run, getS_run, hb, setS_run]
    simp only [semWakeUpNext, discard_run, M.bind_run, getS_run]
    rw [setS_sem W s _ hs]
    simp [hw]

/-! ## `Barrier.__aenter__` -/

/-- **`Barrier.__aenter__`** (`locks.py:503-506`), `return await self.wait()`.

*Any receiver.* For every barrier whose `self.wait()` is any fallible call giving any awaitable
(`Barrier.wait`, or a subclass override), every state and every sequence of `send(None)`/`throw(e)`
inputs: `self.wait()` is evaluated exactly once at the first `send(None)` (its exception is the
outcome), then `__aenter__` yields exactly what the awaited wait yields, with the same state
changes and exceptions, and returns the value it returns, unchanged (the index for
`Barrier.wait`). A `throw(e)` before the start raises `e` and calls nothing.

*The scheduler model.* `async with barrier as i` enters through `Barrier.wait()`: every segment of
`__aenter__` on a `Barrier` is `wait()`'s (`asynciolocks-barrier-wait`): the same start, and the
same frames afterwards. -/
def BarAEnterSpec : Prop :=
  (∀ (σ E Y V ι : Type) (wait : Awaitable σ E Y V ι) (xs : List (Option E)) (s : σ),
    drive (barAEnter wait) .start (none :: xs) s =
      (match wait.call s with
       | (s1, .error e) => ([], s1, some (.error e))
       | (s1, .ok i) => drive wait.step i (none :: xs) s1) ∧
    ∀ e, drive (barAEnter wait) .start (some e :: xs) s = ([], s, some (.error e))) ∧
  (∀ (t b : Nat) (W : World), opStart t (.bEnter b) W = opStart t (.bWait b) W)

theorem mapOut_id {σ E Y V : Type} (o : List Y × σ × Option (Except E V)) :
    mapOut (fun v : V => v) o = o := by
  rcases o with ⟨ys, s, _ | _ | _⟩ <;> rfl

theorem barAEnter_proven : BarAEnterSpec := by
  refine ⟨fun σ E Y V ι A xs s => ⟨?_, fun e => rfl⟩, fun t b W => rfl⟩
  have := drive_awaitCoro A id xs s
  unfold barAEnter
  rw [this]
  rcases A.call s with ⟨s1, e | i⟩
  · rfl
  · exact mapOut_id _

end PyLean.AsyncioLocks
