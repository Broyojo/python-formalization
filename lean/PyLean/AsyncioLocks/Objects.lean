import PyLean.AsyncioLocks.Open

/-!
# Constructors, `__repr__` and the `Barrier` properties (`Lib/asyncio/locks.py`)

Each constructor is modelled twice where it matters: the part that can fail on a duck-typed or
non-int argument is generic (`Semaphore(value)` compares `value < 0` for any object, `Barrier`
compares `parties < 1`, `Condition(lock)` reads three attributes of any object), and the part
that creates objects in the event-loop world appends to `World.locks`/`events`/`conds`.
`initWorld` (the difftest's starting world) is built from these records (`initWorld_objs`).

`__repr__` takes `super().__repr__()` as an argument `res` (a `str`; for these classes it is
`object.__repr__`, `<asyncio.locks.Lock object at 0x...>`); `res[1:-1]` is `pyMid res`. Strings are
lists of code points.
-/

namespace PyLean.AsyncioLocks

open PyLean

/-- `res[1:-1]` on a `str`: drop the first and the last code point (`''` when `len(res) <= 2`). -/
def pyMid (res : List Char) : List Char := (res.drop 1).dropLast

theorem pyMid_wrap (x : List Char) : pyMid ('<' :: (x ++ ['>'])) = x := by
  simp [pyMid]

/-- `f'{n}'` for an `int`. -/
def fmtInt (i : Int) : List Char := (toString i).toList

/-- `f'<{res[1:-1]} [{extra}]>'`, the last line of every `__repr__` here. -/
def wrapRepr (res extra : List Char) : List Char :=
  '<' :: (pyMid res ++ (" [".toList ++ extra ++ "]>".toList))

/-- `if self._waiters: extra = f'{extra}, waiters:{len(self._waiters)}'`. -/
def addWaiters (extra : List Char) (ws : List Nat) : List Char :=
  if !ws.isEmpty then extra ++ ", waiters:".toList ++ (toString ws.length).toList else extra

/-! ## Lock -/

/-- `Lock.__init__`, `locks.py:75-77`: `_waiters = None` (read as an empty deque), `_locked = False`.
`acqOk`/`relOk` are ghost counters. -/
def lockInit : LockSt := { locked := false, waiters := [], acqOk := 0, relOk := 0 }

/-- `Lock()`: a new lock object. -/
def lockNew : M Nat := fun w => ({ w with locks := w.locks ++ [lockInit] }, .ok w.locks.length)

/-- `Lock.__repr__`, `locks.py:79-84`. -/
def lockRepr (res : List Char) (s : LockSt) : List Char :=
  let extra := if s.locked then "locked".toList else "unlocked".toList
  wrapRepr res (addWaiters extra s.waiters)

/-! ## Event -/

/-- `Event.__init__`, `locks.py:167-169`: `_waiters = deque()`, `_value = False`. -/
def evInit : EvSt := { value := false, waiters := [] }

def evNew : M Nat := fun w => ({ w with events := w.events ++ [evInit] }, .ok w.events.length)

/-- `Event.__repr__`, `locks.py:171-176`. -/
def evRepr (res : List Char) (s : EvSt) : List Char :=
  let extra := if s.value then "set".toList else "unset".toList
  wrapRepr res (addWaiters extra s.waiters)

/-! ## Condition -/

/-- The attributes `Condition.__init__` stores. `L` is the lock object, `B` a bound method. -/
structure CondObj (L B : Type) where
  lock : L
  locked : B
  acquire : B
  release : B
  waiters : List Nat

/-- `Condition.__init__` after `lock` is chosen (`locks.py:233-239`): `self._lock = lock`, then
`lock.locked`, `lock.acquire`, `lock.release` are looked up in this order (`getattr` is the
lookup, which raises `AttributeError` on an object without the attribute), then `_waiters =
deque()`. An exception leaves `__init__` at once. -/
def condInitG {L B : Type} (getattr : L → String → Except Exc B) (lock : L) :
    Except Exc (CondObj L B) := do
  let locked ← getattr lock "locked"
  let acquire ← getattr lock "acquire"
  let release ← getattr lock "release"
  return { lock, locked, acquire, release, waiters := [] }

/-- `Condition(lock)` in the world, `locks.py:229-239`: `lock is None` makes a new `Lock()`
(`:230-231`); the three lookups on an `asyncio.Lock` succeed, so the condition records its lock
and an empty `_waiters`. -/
def condNew (lock : Option Nat) : M Nat := do
  let l ← match lock with
    | none => lockNew
    | some l => pure l
  fun w => ({ w with conds := w.conds ++ [{ lock := l, waiters := [] }] }, .ok w.conds.length)

/-- `Condition.__repr__`, `locks.py:241-246`. `locked` is the outcome of `self.locked()` (the
`locked` attribute stored by `__init__`, called; for a duck-typed lock it may raise) with the
truth value of its result. -/
def condRepr (res : List Char) (locked : Except Exc Bool) (ws : List Nat) : Except Exc (List Char) := do
  let extra := if ← locked then "locked".toList else "unlocked".toList
  return wrapRepr res (addWaiters extra ws)

/-! ## Semaphore -/

/-- `Semaphore.__init__`, `locks.py:367-371`, for a `value` of any type: `lt0 value` is the
outcome of `value < 0` with its truth value (a `TypeError` for a `str`, any exception a user
`__lt__` or `__bool__` raises). On success `_waiters = None` and `_value = value`. -/
def semInitG {α : Type} (lt0 : α → Except Exc Bool) (value : α) : Except Exc (α × Option (List Nat)) :=
  match lt0 value with
  | .error e => .error e
  | .ok true => .error (.valueError "Semaphore initial value must be >= 0")
  | .ok false => .ok (value, none)

/-- `Semaphore.__repr__`, `locks.py:373-378`: `self.locked()` first, then `_value`, then
`_waiters`. -/
def semRepr (res : List Char) (s : Nat) : M (List Char) := do
  let lk ← semLocked s
  let x ← getS s
  let extra := if lk then "locked".toList else "unlocked, value:".toList ++ fmtInt x.value
  return wrapRepr res (addWaiters extra x.waiters)

/-! ## Barrier -/

/-- `_BarrierState.X.value`. -/
def BState.value : BState → List Char
  | .filling => "filling".toList
  | .draining => "draining".toList
  | .resetting => "resetting".toList
  | .broken => "broken".toList

/-- `Barrier.__init__`, `locks.py:485-494`. `lt1 parties` is the outcome of `parties < 1` with
its truth value (any exception a non-int comparison raises). -/
def barNew {α : Type} (lt1 : α → Except Exc Bool) (parties : α) : M (BarSt α) := do
  match lt1 parties with
  | .error e => throw e
  | .ok true => throw (.valueError "parties must be >= 1")
  | .ok false => pure ()
  let c ← condNew none
  return { cond := c, parties, state := .filling, count := 0 }

/-- `parties < 1` for an `int` `parties` (`locks.py:487`), with its truth value. -/
def intLt1 (p : Int) : Except Exc Bool := .ok (decide (p < 1))

/-- `Barrier.n_waiting`, `locks.py:607-612`. -/
def barNWaiting {α : Type} (b : BarSt α) : Int :=
  if b.state = .filling then b.count else 0

/-- `Barrier.broken`, `locks.py:614-617`. -/
def barBroken {α : Type} (b : BarSt α) : Bool := b.state == .broken

/-- `Barrier.__repr__`, `locks.py:496-501`. `fmt` is `format(parties, '')` (fallible for a
user object). `self.n_waiting` is formatted before `self.parties`. -/
def barRepr {α : Type} (fmt : α → Except Exc (List Char)) (res : List Char) (b : BarSt α) :
    Except Exc (List Char) := do
  let extra := b.state.value
  let extra ← if !barBroken b then do
      let p ← fmt b.parties
      pure (extra ++ ", waiters:".toList ++ fmtInt (barNWaiting b) ++ "/".toList ++ p)
    else pure extra
  return wrapRepr res extra

/-! ## The difftest's starting world is built from these constructors -/

theorem initWorld_objs (progs : List (List Op)) (nL nE : Nat) (cl : List Nat) (ss : List SemSt)
    (qs : List (QKind × Int)) :
    (initWorld progs nL nE cl ss qs).locks = List.replicate nL lockInit ∧
    (initWorld progs nL nE cl ss qs).events = List.replicate nE evInit ∧
    (initWorld progs nL nE cl ss qs).conds = cl.map fun l => { lock := l, waiters := [] } :=
  ⟨rfl, rfl, rfl⟩

/-! ## Statements -/

/-- **`Lock.__init__`** (`locks.py:75-77`). `Lock()` appends exactly one lock, unlocked with no
waiter, and changes nothing else; on that new lock `locked()` is `False`, `release()` raises
`RuntimeError('Lock is not acquired.')` and changes nothing, `acquire()` takes the lock at once
(no future is created), and its repr ends `[unlocked]>`. -/
def LockInitSpec : Prop :=
  ∀ (W : World),
    lockNew W = ({ W with locks := W.locks ++ [{ locked := false, waiters := [], acqOk := 0, relOk := 0 }] },
      .ok W.locks.length) ∧
    let W1 := (lockNew W).1
    let l := W.locks.length
    (W1.lock l).locked = false ∧
    lockRelease l W1 = (W1, .error (.runtimeError "Lock is not acquired.")) ∧
    lockAcquire0 l W1 = ({ W1 with locks := W1.locks.set l { locked := true, waiters := [], acqOk := 1, relOk := 0 } }, .ok none) ∧
    ∀ x, lockRepr ('<' :: (x ++ ['>'])) (W1.lock l) = '<' :: (x ++ " [unlocked]>".toList)

theorem lockNew_lock (W : World) : ((lockNew W).1).lock W.locks.length = lockInit := by
  simp [lockNew, World.lock, List.getD_eq_getElem?_getD]

theorem lockInit_proven : LockInitSpec := by
  intro W
  refine ⟨rfl, ?_⟩
  have hl := lockNew_lock W
  refine ⟨by rw [hl]; rfl, ?_, ?_, ?_⟩
  · simp only [lockRelease, M.bind_run, getL_run, hl]; rfl
  · simp only [lockAcquire0, M.bind_run, getL_run, hl, allCancelled, read_run]
    rfl
  · intro x; rw [hl]; simp [lockRepr, wrapRepr, addWaiters, lockInit, pyMid]

/-- **`Lock.__repr__`** (`locks.py:79-84`). For every `res = super().__repr__()` and every lock
state: the text is `<` + `res[1:-1]` + ` [` + `locked`/`unlocked` + (when `_waiters` is non-empty)
`, waiters:` + its length in decimal + `]>`. Cancelled waiters still in the deque are counted. -/
def LockReprSpec : Prop :=
  ∀ (res : List Char) (s : LockSt),
    lockRepr res s =
      '<' :: ((res.drop 1).dropLast ++ " [".toList ++
        (if s.locked then "locked".toList else "unlocked".toList) ++
        (if s.waiters = [] then [] else ", waiters:".toList ++ (toString s.waiters.length).toList) ++
        "]>".toList)

theorem lockRepr_proven : LockReprSpec := by
  intro res s
  rcases s with ⟨lk, ws, a, b⟩
  by_cases h : ws = [] <;> cases lk <;>
    simp [lockRepr, wrapRepr, addWaiters, pyMid, h, List.isEmpty_iff]

/-- **`Event.__init__`** (`locks.py:167-169`). `Event()` appends exactly one event, clear with no
waiter; on it `is_set()` is `False`, `wait()` does not return at once but appends one fresh
pending future (the next future index) to `_waiters`, and its repr ends `[unset]>`. -/
def EventInitSpec : Prop :=
  ∀ (W : World),
    evNew W = ({ W with events := W.events ++ [{ value := false, waiters := [] }] }, .ok W.events.length) ∧
    let W1 := (evNew W).1
    let e := W.events.length
    (W1.event e).value = false ∧
    evWait0 (.ev e) W1 =
      ({ W1 with futs := W1.futs ++ [{ owner := .ev (.ev e) }],
                 events := W1.events.set e { value := false, waiters := [W1.futs.length] } },
       .ok (some W1.futs.length)) ∧
    ∀ x, evRepr ('<' :: (x ++ ['>'])) (W1.event e) = '<' :: (x ++ " [unset]>".toList)

theorem evNew_event (W : World) : ((evNew W).1).event W.events.length = evInit := by
  simp [evNew, World.event, List.getD_eq_getElem?_getD]

theorem evInit_proven : EventInitSpec := by
  intro W
  refine ⟨rfl, ?_⟩
  have hl := evNew_event W
  refine ⟨by rw [hl]; rfl, ?_, ?_⟩
  · have hl' : ((evNew W).1.events.getD W.events.length default) = evInit := hl
    simp only [evWait0, M.bind_run, getEv, read_run, hl', evInit, Bool.false_eq_true, ite_false,
      newFut_run, setEv, modify_run, M.pure_run, List.nil_append]
  · intro x; rw [hl]; simp [evRepr, wrapRepr, addWaiters, evInit, pyMid]

/-- **`Event.__repr__`** (`locks.py:171-176`): `<` + `res[1:-1]` + ` [` + `set`/`unset` + (when
`_waiters` is non-empty) `, waiters:N` + `]>`. -/
def EventReprSpec : Prop :=
  ∀ (res : List Char) (s : EvSt),
    evRepr res s =
      '<' :: ((res.drop 1).dropLast ++ " [".toList ++
        (if s.value then "set".toList else "unset".toList) ++
        (if s.waiters = [] then [] else ", waiters:".toList ++ (toString s.waiters.length).toList) ++
        "]>".toList)

theorem evRepr_proven : EventReprSpec := by
  intro res s
  rcases s with ⟨v, ws⟩
  by_cases h : ws = [] <;> cases v <;>
    simp [evRepr, wrapRepr, addWaiters, pyMid, h, List.isEmpty_iff]

/-- **`Condition.__init__`** (`locks.py:229-239`).
* For a lock object of any type, the attributes are looked up in the order `locked`, `acquire`,
  `release`; the first lookup that raises is the outcome (later ones are not made); when all
  three succeed the condition stores the lock, the three bound methods and an empty `_waiters`.
* In the world: `Condition()` (`lock=None`) appends one new unlocked `Lock` and then one
  condition on it; `Condition(lock)` appends one condition on that lock and creates no lock.
  Nothing else changes. -/
def CondInitSpec : Prop :=
  (∀ (L B : Type) (getattr : L → String → Except Exc B) (lock : L),
    condInitG getattr lock =
      match getattr lock "locked", getattr lock "acquire", getattr lock "release" with
      | .error e, _, _ => .error e
      | .ok _, .error e, _ => .error e
      | .ok _, .ok _, .error e => .error e
      | .ok a, .ok b, .ok c => .ok { lock, locked := a, acquire := b, release := c, waiters := [] }) ∧
  (∀ (W : World),
    condNew none W =
      ({ W with locks := W.locks ++ [{ locked := false, waiters := [], acqOk := 0, relOk := 0 }],
                conds := W.conds ++ [{ lock := W.locks.length, waiters := [] }] }, .ok W.conds.length)) ∧
  (∀ (W : World) (l : Nat),
    condNew (some l) W = ({ W with conds := W.conds ++ [{ lock := l, waiters := [] }] }, .ok W.conds.length))

theorem condInit_proven : CondInitSpec := by
  refine ⟨fun L B ga lock => ?_, fun W => rfl, fun W l => rfl⟩
  unfold condInitG
  rcases ga lock "locked" with e | a <;> rcases ga lock "acquire" with e2 | b <;>
    rcases ga lock "release" with e3 | c <;> rfl

/-- **`Condition.__repr__`** (`locks.py:241-246`). For every `res`, every outcome of
`self.locked()` and every `_waiters`: an exception from `self.locked()` is the outcome; otherwise
the text is `<` + `res[1:-1]` + ` [` + `locked`/`unlocked` (by the truth of the result) + (when
`_waiters` is non-empty) `, waiters:N` + `]>`. In the world `self.locked()` is the condition's
lock's `_locked` (`condRepr_world`). -/
def CondReprSpec : Prop :=
  (∀ (res : List Char) (locked : Except Exc Bool) (ws : List Nat),
    condRepr res locked ws =
      match locked with
      | .error e => .error e
      | .ok b => .ok ('<' :: ((res.drop 1).dropLast ++ " [".toList ++
          (if b then "locked".toList else "unlocked".toList) ++
          (if ws = [] then [] else ", waiters:".toList ++ (toString ws.length).toList) ++
          "]>".toList))) ∧
  (∀ (res : List Char) (W : World) (c : Nat),
    condRepr res (.ok (W.lock (W.conds.getD c default).lock).locked) (W.conds.getD c default).waiters =
      .ok ('<' :: ((res.drop 1).dropLast ++ " [".toList ++
        (if (W.lock (W.conds.getD c default).lock).locked then "locked".toList else "unlocked".toList) ++
        (if (W.conds.getD c default).waiters = [] then []
         else ", waiters:".toList ++ (toString (W.conds.getD c default).waiters.length).toList) ++
        "]>".toList)))

theorem condRepr_proven : CondReprSpec := by
  have key : ∀ (res : List Char) (b : Bool) (ws : List Nat),
      condRepr res (.ok b) ws = .ok ('<' :: ((res.drop 1).dropLast ++ " [".toList ++
          (if b then "locked".toList else "unlocked".toList) ++
          (if ws = [] then [] else ", waiters:".toList ++ (toString ws.length).toList) ++
          "]>".toList)) := by
    intro res b ws
    by_cases h : ws = [] <;> cases b <;>
      simp [condRepr, wrapRepr, addWaiters, pyMid, h, List.isEmpty_iff, Functor.map, Except.map,
        bind, Except.bind, pure, Except.pure]
  refine ⟨fun res locked ws => ?_, fun res W c => key _ _ _⟩
  cases locked with
  | error e => rfl
  | ok b => exact key res b ws

/-- **`Semaphore.__init__`** (`locks.py:367-371`).
* For a `value` of any type: an exception from `value < 0` (or its truth value) is the outcome;
  a true comparison raises `ValueError('Semaphore initial value must be >= 0')`; otherwise the
  semaphore stores `value` itself and `_waiters = None`.
* For an `int` (the model's `semNew`, also used by `BoundedSemaphore`): `v < 0` raises that
  `ValueError`, otherwise the semaphore has `_value = v` and no waiter, and in any world where
  it sits at index `s`, `locked()` is `True` exactly when `v == 0`. -/
def SemInitSpec : Prop :=
  (∀ (α : Type) (lt0 : α → Except Exc Bool) (v : α),
    semInitG lt0 v =
      match lt0 v with
      | .error e => .error e
      | .ok true => .error (.valueError "Semaphore initial value must be >= 0")
      | .ok false => .ok (v, none)) ∧
  (∀ (v : Int),
    semNew v false =
      if v < 0 then .error (.valueError "Semaphore initial value must be >= 0")
      else .ok { value := v, waiters := [], bound := none, acqOk := 0, relOk := 0 }) ∧
  (∀ (v : Int) (x : SemSt) (W : World) (s : Nat), semNew v false = .ok x → W.sem s = x →
    semLocked s W = (W, .ok (v == 0)))

theorem semInit_proven : SemInitSpec := by
  refine ⟨fun α lt0 v => rfl, fun v => rfl, fun v x W s hx hs => ?_⟩
  unfold semNew at hx
  by_cases hv : v < 0
  · simp [hv] at hx
  · simp only [hv, ite_false, Except.ok.injEq] at hx
    subst hx
    simp only [semLocked, M.bind_run, getS_run, read_run, hs]
    simp

/-- **`Semaphore.__repr__`** (`locks.py:373-378`). For every `res` and every world: the text is
`<` + `res[1:-1]` + ` [` + (`locked` when `self.locked()`, i.e. `_value == 0` or some waiter is
not cancelled; else `unlocked, value:` + `_value` in decimal) + (when `_waiters` is non-empty)
`, waiters:N` + `]>`; the world is unchanged. -/
def SemReprSpec : Prop :=
  ∀ (res : List Char) (W : World) (s : Nat),
    semRepr res s W =
      (W, .ok ('<' :: ((res.drop 1).dropLast ++ " [".toList ++
        (if (W.sem s).value = 0 ∨ (W.sem s).waiters.any (fun f => (W.fut f).st ≠ .cancelled)
         then "locked".toList
         else "unlocked, value:".toList ++ (toString (W.sem s).value).toList) ++
        (if (W.sem s).waiters = [] then []
         else ", waiters:".toList ++ (toString (W.sem s).waiters.length).toList) ++
        "]>".toList)))

theorem semLocked_dec (s : Nat) (W : World) :
    semLocked s W = (W, .ok (decide ((W.sem s).value = 0 ∨
      (W.sem s).waiters.any (fun f => (W.fut f).st ≠ .cancelled)))) := by
  have hc : ∀ f, (!(W.futs.getD f default).isCancelled) = decide ((W.fut f).st ≠ .cancelled) := by
    intro f; unfold Fut.isCancelled World.fut; cases (W.futs.getD f default).st <;> rfl
  simp only [semLocked, M.bind_run, getS_run, read_run, hc, M.pure_run]
  by_cases h0 : (W.sem s).value = 0
  · simp [h0]
  · have : ((W.sem s).value == 0) = false := by simpa using h0
    simp only [this, Bool.false_or, h0, false_or]
    simp only [Bool.decide_eq_true]

theorem semRepr_proven : SemReprSpec := by
  intro res W s
  simp only [semRepr, M.bind_run, semLocked_dec, getS_run, M.pure_run]
  generalize (W.sem s) = x
  rcases x with ⟨v, ws, bd, a, b⟩
  dsimp only
  by_cases h : ws = [] <;> by_cases h2 : (v = 0 ∨ ws.any (fun f => (W.fut f).st ≠ .cancelled) = true) <;>
    simp only [h2, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true] <;>
    simp [wrapRepr, addWaiters, pyMid, fmtInt, List.isEmpty_iff, h]

/-- **`Barrier.__init__`** (`locks.py:485-494`).

*`parties` of any type.* An exception from `parties < 1` (or its truth value) is the outcome and
the world is unchanged; a true comparison raises `ValueError('parties must be >= 1')` with the
world unchanged; otherwise one new `Lock` and one `Condition` on it are appended and the barrier
holds that condition, `parties` itself, state `FILLING` and count 0.

*`int` parties* (`intLt1`, the comparison an `int` makes): for every `p`, `ValueError('parties
must be >= 1')` with the world unchanged exactly when `p < 1` (so `Barrier(0)` and every negative
`p` are refused and `Barrier(1)` is accepted), and otherwise exactly the new lock, condition and
fields above, with `parties = p`. -/
def BarInitSpec : Prop :=
  (∀ (α : Type) (lt1 : α → Except Exc Bool) (p : α) (W : World),
    barNew lt1 p W =
      match lt1 p with
      | .error e => (W, .error e)
      | .ok true => (W, .error (.valueError "parties must be >= 1"))
      | .ok false =>
        ({ W with locks := W.locks ++ [{ locked := false, waiters := [], acqOk := 0, relOk := 0 }],
                  conds := W.conds ++ [{ lock := W.locks.length, waiters := [] }] },
         .ok { cond := W.conds.length, parties := p, state := .filling, count := 0 })) ∧
  (∀ (p : Int) (W : World),
    barNew intLt1 p W =
      if p < 1 then (W, .error (.valueError "parties must be >= 1"))
      else
        ({ W with locks := W.locks ++ [{ locked := false, waiters := [], acqOk := 0, relOk := 0 }],
                  conds := W.conds ++ [{ lock := W.locks.length, waiters := [] }] },
         .ok { cond := W.conds.length, parties := p, state := .filling, count := 0 }))

theorem barInit_proven : BarInitSpec := by
  have h1 : ∀ (α : Type) (lt1 : α → Except Exc Bool) (p : α) (W : World),
      barNew lt1 p W =
        match lt1 p with
        | .error e => (W, .error e)
        | .ok true => (W, .error (.valueError "parties must be >= 1"))
        | .ok false =>
          ({ W with locks := W.locks ++ [{ locked := false, waiters := [], acqOk := 0, relOk := 0 }],
                    conds := W.conds ++ [{ lock := W.locks.length, waiters := [] }] },
           .ok { cond := W.conds.length, parties := p, state := .filling, count := 0 }) := by
    intro α lt1 p W
    unfold barNew
    rcases h : lt1 p with e | b
    · rfl
    · cases b <;> rfl
  refine ⟨h1, fun p W => ?_⟩
  rw [h1 Int intLt1 p W]
  by_cases hp : p < 1
  · simp [intLt1, hp]
  · simp [intLt1, hp]

/-- **`Barrier.n_waiting`** (`locks.py:607-612`): `_count` while the state is `FILLING`, `0` in
every other state, for every count. -/
def BarNWaitingSpec : Prop :=
  ∀ (α : Type) (b : BarSt α),
    (b.state = .filling → barNWaiting b = b.count) ∧
    (b.state = .draining ∨ b.state = .resetting ∨ b.state = .broken → barNWaiting b = 0)

theorem barNWaiting_proven : BarNWaitingSpec := by
  intro α b
  refine ⟨fun h => by simp [barNWaiting, h], fun h => ?_⟩
  rcases h with h | h | h <;> simp [barNWaiting, h]

/-- **`Barrier.__repr__`** (`locks.py:496-501`). For every `res`, every state and count, and
every `format(parties)` outcome: in state `BROKEN` the text is `<res[1:-1] [broken]>` and
`parties` is not formatted; otherwise an exception from formatting `parties` is the outcome, and
else the text is `<` + `res[1:-1]` + ` [` + the state's value + `, waiters:` + (`_count` while
`FILLING`, else `0`) + `/` + the formatted `parties` + `]>`. -/
def BarReprSpec : Prop :=
  ∀ (α : Type) (fmt : α → Except Exc (List Char)) (res : List Char) (b : BarSt α),
    barRepr fmt res b =
      if b.state = .broken then .ok ('<' :: ((res.drop 1).dropLast ++ " [broken]>".toList))
      else match fmt b.parties with
        | .error e => .error e
        | .ok p => .ok ('<' :: ((res.drop 1).dropLast ++ " [".toList ++ b.state.value ++
            ", waiters:".toList ++ (toString (if b.state = .filling then b.count else 0)).toList ++
            "/".toList ++ p ++ "]>".toList))

theorem barRepr_proven : BarReprSpec := by
  intro α fmt res b
  unfold barRepr barBroken barNWaiting
  by_cases hb : b.state = .broken
  · simp [hb, BState.value, wrapRepr, pyMid]; rfl
  · have hb' : (b.state == .broken) = false := by simpa using hb
    simp only [hb', Bool.not_false, ite_true, hb, ite_false]
    rcases fmt b.parties with e | p
    · rfl
    · simp [wrapRepr, pyMid, fmtInt, bind, Except.bind, pure, Except.pure]

end PyLean.AsyncioLocks
