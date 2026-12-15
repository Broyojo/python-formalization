import PyLean.CoreLibs.Misc.HeapP
import PyLean.Binary64.Float

/-!
`Lib/queue.py`, CPython 3.15.2.

`Queue` is generic in the representation `ρ` through `Impl`, which is the four override points
`_init`, `_qsize`, `_put`, `_get` of Lib/queue.py:258-275. `Queue`, `PriorityQueue` and `LifoQueue`
are the instances `fifo`, `prio` and `lifo`, over any item type; `PriorityQueue` takes the item
comparison `lt`, which can raise.

**Threads and time.** A blocking `put` or `get` runs in a `World`: `clock` is the sequence of values
`time()` (`time.monotonic`, Lib/queue.py:7) returns, any binary64 values (monotonic or not), and
`wakes` is what the other threads leave behind each time a `wait` releases the mutex: the whole
queue state (`queue`, `maxsize`, `unfinished_tasks`, `is_shutdown`) when that `wait` returns.
Whether the wait was notified, timed out or woke spuriously is not visible to `queue.py`, which
ignores the result of `wait`; what it sees is that state and the clock. When `wakes` is used up no
other thread acts any more: an untimed `wait()` then never returns (the marker `blocksForever`),
and a timed `wait(t)` returns with the state unchanged. When `clock` is used up the world is
under-specified: the marker `clockOut`. Neither marker is a Python outcome.

`wait(t)` itself (`Condition.wait`, Lib/threading.py:331-378) calls `waiter.acquire(True, t)` for
`t > 0` (or NaN), and that call converts `t` first (`lock_acquire_parse_timeout`,
Modules/_threadmodule.c:780-814): NaN is a `ValueError`, a timeout past `PyTime_t` or past
`PY_TIMEOUT_MAX` microseconds an `OverflowError`, raised after the mutex was released, so after the
other threads ran. Scope: the mutex (`with self.not_full:` and friends) and `notify` have no effect
here other than letting the other threads run, which the world already says; a signal handler
raising inside a wait is out of scope.

`block` is the outcome of `bool(block)`: a `__bool__` that raises is `.error`; one whose answer
changes between calls is out of scope. `timeout` is `None`, an `int` (a `bool` is 0 or 1) or a
`float`; other number types are out of scope.
-/

namespace PyLean.CoreLibs.Misc.Queue

open PyLean PyLean.Accel PyLean.Binary64

/-- Not a Python outcome: the call waits on a condition that only another thread could notify. -/
def blocksForever : PyExc := .named "<blocks forever>" ""

/-- Not a Python outcome: the world gave fewer `time()` values than the call reads. -/
def clockOut : PyExc := .named "<clock exhausted>" ""

def full : PyExc := .named "Full" ""
def empty : PyExc := .named "Empty" ""
def shutDown : PyExc := .named "ShutDown" ""
def negTimeout : PyExc := .valueError "'timeout' must be a non-negative number"

/-! ### Timeouts, `time()` and `Condition.wait` -/

/-- A `timeout` other than `None`: an `int` or a `float`. -/
inductive TO where
  | int (n : Int)
  | flt (x : F64)

/-- `0.0`. -/
def z64 : F64 := F64.zero false

/-- `timeout < 0`, exact for an `int`; for a `float` the IEEE comparison (NaN and `-0.0` are not
below 0). -/
def TO.ltZero : TO → Bool
  | .int n => decide (n < 0)
  | .flt x => F64.lt x z64

/-- `timeout is not None and timeout < 0`. -/
def TO.optLtZero : Option TO → Bool
  | some t => t.ltZero
  | none => false

/-- `timeout <= 0` of `Condition.wait`, Lib/threading.py:366. -/
def TO.leZero : TO → Bool
  | .int n => decide (n ≤ 0)
  | .flt x => F64.le x z64

/-- `time() + timeout`: `float.__add__` with an `int` converts it with `PyLong_AsDouble`, which raises
`OverflowError` past the doubles. -/
def addTO (c : F64) : TO → Py F64
  | .int n => match PyLong_AsDouble n with
    | .error e => .error e
    | .ok d => .ok (F64.add c d)
  | .flt x => .ok (F64.add c x)

/-- `pytime_overflow`, Python/pytime.c:106-111. -/
def pytimeOverflow : PyExc := .overflowError "timestamp out of range for C PyTime_t"

/-- `pytime_round` with `_PyTime_ROUND_UP`, Python/pytime.c:396-399: away from zero. -/
def roundUpF (d : F64) : F64 := if F64.ge d z64 then F64.ceil d else F64.floor d

/-- `pytime_from_double`, Python/pytime.c:625-647, seconds to nanoseconds: `d *= 1e9` in double
arithmetic, the rounding, the range test, then the cast of an integral double. -/
def fromDouble (rnd : F64 → F64) (x : F64) : Py Int :=
  let d := rnd (F64.mul x (F64.ofInt 1000000000))
  if F64.le (F64.ofInt (-(2 ^ 63))) d && F64.lt d (F64.ofInt (2 ^ 63)) then .ok d.truncInt
  else .error pytimeOverflow

/-- `_PyTime_FromSecondsObject`, `pytime_from_object`, Python/pytime.c:650-693: an `int` through
`PyLong_AsLongLong` and `pytime_mul` (both overflows reported as `pytime_overflow`), a `float` NaN
check then `pytime_from_double`. -/
def fromSeconds (rnd : F64 → F64) : TO → Py Int
  | .int n =>
    if ¬(-(2 ^ 63) ≤ n ∧ n < 2 ^ 63) then .error pytimeOverflow
    else if ¬(-(2 ^ 63) ≤ n * 1000000000 ∧ n * 1000000000 < 2 ^ 63) then .error pytimeOverflow
    else .ok (n * 1000000000)
  | .flt x =>
    if x.isNaN then .error (.valueError "Invalid value NaN (not a number)")
    else fromDouble rnd x

/-- `PY_TIMEOUT_MAX` on POSIX, `LLONG_MAX / 1000`, Python/thread.c:26. -/
def pyTimeoutMax : Int := 9223372036854775

/-- `_PyTime_FromSeconds(-1)`, the unset timeout of Modules/_threadmodule.c:784. -/
def unsetTimeout : Int := -1000000000

/-- `pytime_divide_round_up(t, 1000)`, Python/pytime.c:731-751, C division truncating toward 0. -/
def usRoundUp (t : Int) : Int :=
  if t ≥ 0 then (if t.tmod 1000 ≠ 0 then t.tdiv 1000 + 1 else t.tdiv 1000)
  else (if t.tmod 1000 ≠ 0 then t.tdiv 1000 - 1 else t.tdiv 1000)

/-- `lock_acquire_parse_timeout` with `blocking` true and a timeout object,
Modules/_threadmodule.c:780-814: the conversion with `_PyTime_ROUND_TIMEOUT` (= `ROUND_UP`), the
sign test, then the microsecond limit. -/
def lockTimeoutCheck (t : TO) : Py Unit :=
  match fromSeconds roundUpF t with
  | .error e => .error e
  | .ok ns =>
    if ns < 0 ∧ ns ≠ unsetTimeout then .error (.valueError "timeout value must be a non-negative number")
    else if ns ≠ unsetTimeout ∧ usRoundUp ns > pyTimeoutMax then
      .error (.overflowError "timeout value is too large")
    else .ok ()

/-- The exception `Condition.wait(timeout)` raises, Lib/threading.py:362-370: none for `None` and for
`timeout <= 0` (`waiter.acquire(False)`); else `waiter.acquire(True, timeout)` checks it. -/
def condWait : Option TO → Py Unit
  | none => .ok ()
  | some t => if t.leZero then .ok () else lockTimeoutCheck t

/-- The environment of a blocking call. -/
structure World (σ : Type) where
  clock : List F64
  wakes : List σ

/-- What a `wait` returns to: the next state the other threads left, or the same state once they
stopped. -/
def wake {σ : Type} (ws : List σ) (s : σ) : σ × List σ :=
  match ws with
  | [] => (s, [])
  | s' :: rest => (s', rest)

/-! ### `Queue` -/

/-- The override points of Lib/queue.py:258-275. -/
structure Impl (α ρ : Type) where
  init : Int → ρ
  qsize : ρ → Nat
  put : ρ → α → ρ × Py Unit
  get : ρ → ρ × Py α

/-- `Queue._init`, `_qsize`, `_put`, `_get`, Lib/queue.py:263-275: a deque. -/
def fifo {α : Type} : Impl α (List α) where
  init := fun _ => []
  qsize := fun q => q.length
  put := fun q item => (q ++ [item], .ok ())
  get := fun q => match q with
    | [] => ([], .error (.indexError "pop from an empty deque"))
    | a :: rest => (rest, .ok a)

/-- `LifoQueue._init`, `_qsize`, `_put`, `_get`, Lib/queue.py:302-312: a list used as a stack. -/
def lifo {α : Type} : Impl α (List α) where
  init := fun _ => []
  qsize := fun q => q.length
  put := fun q item => (q ++ [item], .ok ())
  get := fun q => match q.getLast? with
    | none => ([], .error (.indexError "pop from empty list"))
    | some a => (q.dropLast, .ok a)

/-- `PriorityQueue._init`, `_qsize`, `_put`, `_get`, Lib/queue.py:286-296: a heap. -/
def prio {α : Type} [Inhabited α] (lt : LtP α) : Impl α (List α) where
  init := fun _ => []
  qsize := fun q => q.length
  put := fun q item =>
    match heappushP lt q item with
    | (q, some e) => (q, .error e)
    | (q, none) => (q, .ok ())
  get := fun q => heappopP lt q

/-- The attributes of `Queue`, Lib/queue.py:46-70. -/
structure Q (ρ : Type) where
  maxsize : Int
  queue : ρ
  unfinished : Int
  isShutdown : Bool
  deriving Repr, DecidableEq

variable {α ρ : Type}

/-- `Queue.__init__`, Lib/queue.py:46-70. -/
def init (I : Impl α ρ) (maxsize : Int) : Q ρ :=
  { maxsize, queue := I.init maxsize, unfinished := 0, isShutdown := false }

/-- `Queue.task_done`, Lib/queue.py:72-92. -/
def taskDone (q : Q ρ) : Q ρ × Py Unit :=
  let unfinished := q.unfinished - 1
  if unfinished ≤ 0 ∧ unfinished < 0 then
    (q, .error (.valueError "task_done() called too many times"))
  else ({ q with unfinished }, .ok ())

/-- `Queue.join`, Lib/queue.py:94-105. -/
def join (q : Q ρ) : Py Unit :=
  if q.unfinished ≠ 0 then .error blocksForever else .ok ()

/-- `Queue.qsize`, Lib/queue.py:107-110. -/
def qsize (I : Impl α ρ) (q : Q ρ) : Nat := I.qsize q.queue

/-- `Queue.empty`, Lib/queue.py:112-124. -/
def isEmpty (I : Impl α ρ) (q : Q ρ) : Bool := I.qsize q.queue == 0

/-- `Queue.full`, Lib/queue.py:126-135. -/
def isFull (I : Impl α ρ) (q : Q ρ) : Bool :=
  decide (0 < q.maxsize) && decide (q.maxsize ≤ (I.qsize q.queue : Int))

/-- The untimed loops of `put`, Lib/queue.py:157-161, and `get`, :197-201:
`while blocked: self.<cond>.wait(); if stop: raise ShutDown`. -/
def waitLoop (blocked stop : Q ρ → Bool) : List (Q ρ) → Q ρ → Q ρ × Py Unit
  | ws, q =>
    if blocked q then
      match ws with
      | [] => (q, .error blocksForever)
      | q' :: rest => if stop q' then (q', .error shutDown) else waitLoop blocked stop rest q'
    else (q, .ok ())

/-- The timed loops of `put`, Lib/queue.py:166-172, and `get`, :206-212, after `endtime` is set:
`while blocked: remaining = endtime - time(); if remaining <= 0.0: raise exc;
self.<cond>.wait(remaining); if stop: raise ShutDown`. -/
def timedLoop (blocked stop : Q ρ → Bool) (exc : PyExc) (endtime : F64) :
    List F64 → List (Q ρ) → Q ρ → Q ρ × Py Unit
  | cs, ws, q =>
    if blocked q then
      match cs with
      | [] => (q, .error clockOut)
      | c :: cs =>
        let remaining := F64.sub endtime c
        if F64.le remaining z64 then (q, .error exc)
        else
          match wake ws q with
          | (q', ws') =>
            match condWait (some (.flt remaining)) with
            | .error e => (q', .error e)
            | .ok () => if stop q' then (q', .error shutDown) else timedLoop blocked stop exc endtime cs ws' q'
    else (q, .ok ())

/-- The blocking part of `put` (Lib/queue.py:157-172) and `get` (:197-212), after `block` was found
true: `timeout is None`, `timeout < 0`, `endtime = time() + timeout`, then the loop. `.ok` means the
loop ended with the queue no longer blocked. -/
def waitFor (blocked stop : Q ρ → Bool) (exc : PyExc) (w : World (Q ρ)) (q : Q ρ) :
    Option TO → Q ρ × Py Unit
  | none => waitLoop blocked stop w.wakes q
  | some t =>
    if t.ltZero then (q, .error negTimeout)
    else
      match w.clock with
      | [] => (q, .error clockOut)
      | c :: cs =>
        match addTO c t with
        | .error e => (q, .error e)
        | .ok endtime => timedLoop blocked stop exc endtime cs w.wakes q

/-- `self._qsize() >= self.maxsize`, the loop test of `put`. -/
def putBlocked (I : Impl α ρ) (q : Q ρ) : Bool := decide ((I.qsize q.queue : Int) ≥ q.maxsize)

/-- `self.is_shutdown`, the test after a wait in `put`. -/
def putStop (q : Q ρ) : Bool := q.isShutdown

/-- `not self._qsize()`, the loop test of `get`. -/
def getBlocked (I : Impl α ρ) (q : Q ρ) : Bool := decide (I.qsize q.queue = 0)

/-- `self.is_shutdown and not self._qsize()`, the test after a wait in `get`. -/
def getStop (I : Impl α ρ) (q : Q ρ) : Bool := q.isShutdown && decide (I.qsize q.queue = 0)

/-- The tail of `put`, Lib/queue.py:173-175: `_put`, then `unfinished_tasks += 1`; `notify` has no
effect on this thread. An exception from `_put` leaves the count. -/
def putTail (I : Impl α ρ) (q : Q ρ) (item : α) : Q ρ × Py Unit :=
  match I.put q.queue item with
  | (r, .error e) => ({ q with queue := r }, .error e)
  | (r, .ok ()) => ({ q with queue := r, unfinished := q.unfinished + 1 }, .ok ())

/-- `Queue.put`, Lib/queue.py:137-175. -/
def put (I : Impl α ρ) (w : World (Q ρ)) (q : Q ρ) (item : α) (block : Py Bool := .ok true)
    (timeout : Option TO := none) : Q ρ × Py Unit :=
  if q.isShutdown then (q, .error shutDown)
  else if q.maxsize > 0 then
    match block with
    | .error e => (q, .error e)
    | .ok false =>
      if (I.qsize q.queue : Int) ≥ q.maxsize then (q, .error full)
      else putTail I q item
    | .ok true =>
      match waitFor (putBlocked I) putStop full w q timeout with
      | (q', .error e) => (q', .error e)
      | (q', .ok ()) => putTail I q' item
  else putTail I q item

/-- The tail of `get`, Lib/queue.py:213-215. -/
def getTail (I : Impl α ρ) (q : Q ρ) : Q ρ × Py α :=
  match I.get q.queue with
  | (r, x) => ({ q with queue := r }, x)

/-- `Queue.get`, Lib/queue.py:177-215. -/
def get (I : Impl α ρ) (w : World (Q ρ)) (q : Q ρ) (block : Py Bool := .ok true)
    (timeout : Option TO := none) : Q ρ × Py α :=
  if q.isShutdown ∧ I.qsize q.queue = 0 then (q, .error shutDown)
  else
    match block with
    | .error e => (q, .error e)
    | .ok false =>
      if I.qsize q.queue = 0 then (q, .error empty)
      else getTail I q
    | .ok true =>
      match waitFor (getBlocked I) (getStop I) empty w q timeout with
      | (q', .error e) => (q', .error e)
      | (q', .ok ()) => getTail I q'

/-- A world with no clock and no other thread; `block=False` reads neither. -/
def noWorld {σ : Type} : World σ := ⟨[], []⟩

/-- `Queue.put_nowait`, Lib/queue.py:217-223: `put(item, block=False)`. -/
def putNowait (I : Impl α ρ) (q : Q ρ) (item : α) : Q ρ × Py Unit := put I noWorld q item (.ok false)

/-- `Queue.get_nowait`, Lib/queue.py:225-231: `get(block=False)`. -/
def getNowait (I : Impl α ρ) (q : Q ρ) : Q ρ × Py α := get I noWorld q (.ok false)

/-- The `while self._qsize():` loop of `shutdown`, Lib/queue.py:248-251. An exception from `_get`
(a `PriorityQueue` comparison) escapes with `is_shutdown` already set. -/
def drain (I : Impl α ρ) : Nat → Q ρ → Q ρ × Py Unit
  | 0, q => (q, .error .modelFuel)
  | fuel + 1, q =>
    if I.qsize q.queue ≠ 0 then
      match I.get q.queue with
      | (r, .error e) => ({ q with queue := r }, .error e)
      | (r, .ok _) =>
        let q := { q with queue := r }
        let q := if q.unfinished > 0 then { q with unfinished := q.unfinished - 1 } else q
        drain I fuel q
    else (q, .ok ())

/-- `Queue.shutdown`, Lib/queue.py:233-256. `_get` shrinks the queue by one each pass, so
`qsize + 1` iterations are enough. -/
def shutdown (I : Impl α ρ) (q : Q ρ) (immediate : Bool := false) : Q ρ × Py Unit :=
  let q := { q with isShutdown := true }
  if immediate then drain I (I.qsize q.queue + 1) q else (q, .ok ())


/-! ### `threading.Semaphore` and `_PySimpleQueue` -/

/-- The attributes of `_PySimpleQueue`, Lib/queue.py:325-327: the deque and the semaphore's
`_value`. Other threads change both, so a world's wakes are whole `PySQ` states. -/
structure PySQ (α : Type) where
  queue : List α
  count : Int
  deriving Repr, DecidableEq

/-- `Semaphore.__init__(value)`, Lib/threading.py:466-470: the `_value`. -/
def semInit (value : Int) : Py Int :=
  if value < 0 then .error (.valueError "semaphore initial value must be >= 0") else .ok value

/-- `Semaphore.release(n)`, Lib/threading.py:524-535: the new `_value`; `notify` has no effect on
this thread. -/
def semRelease (value : Int) (n : Int := 1) : Py Int :=
  if n < 1 then .error (.valueError "n must be one or more") else .ok (value + n)

/-- The `while self._value == 0:` loop of `Semaphore.acquire`, Lib/threading.py:506-519, with
`blocking` true and `timeout` None: wait, then test again. -/
def semUntimed : List (PySQ α) → PySQ α → PySQ α × Py Bool
  | ws, q =>
    if q.count = 0 then
      match ws with
      | [] => (q, .error blocksForever)
      | q' :: rest => semUntimed rest q'
    else ({ q with count := q.count - 1 }, .ok true)

/-- The same loop with a timeout, from its second pass, when `endtime` is set (:512-516):
`timeout = endtime - _time(); if timeout <= 0: break; self._cond.wait(timeout)`. -/
def semTimed (endtime : F64) : List F64 → List (PySQ α) → PySQ α → PySQ α × Py Bool
  | cs, ws, q =>
    if q.count = 0 then
      match cs with
      | [] => (q, .error clockOut)
      | c :: cs =>
        let t := F64.sub endtime c
        if F64.le t z64 then (q, .ok false)
        else
          match wake ws q with
          | (q', ws') =>
            match condWait (some (.flt t)) with
            | .error e => (q', .error e)
            | .ok () => semTimed endtime cs ws' q'
    else ({ q with count := q.count - 1 }, .ok true)

/-- `Semaphore.acquire(blocking, timeout)`, Lib/threading.py:477-520, on the semaphore of a
`_PySimpleQueue`: the state after it and `rc`. The first pass of the loop with a timeout sets
`endtime = _time() + timeout` and waits the original `timeout`. -/
def semAcquire (w : World (PySQ α)) (q : PySQ α) (blocking : Bool) (timeout : Option TO) :
    PySQ α × Py Bool :=
  if !blocking ∧ timeout.isSome then
    (q, .error (.valueError "can't specify timeout for non-blocking acquire"))
  else if q.count = 0 then
    if !blocking then (q, .ok false)
    else
      match timeout with
      | none => semUntimed w.wakes q
      | some t =>
        match w.clock with
        | [] => (q, .error clockOut)
        | c :: cs =>
          match addTO c t with
          | .error e => (q, .error e)
          | .ok endtime =>
            match wake w.wakes q with
            | (q', ws') =>
              match condWait (some t) with
              | .error e => (q', .error e)
              | .ok () => semTimed endtime cs ws' q'
  else ({ q with count := q.count - 1 }, .ok true)

/-- `_PySimpleQueue.__init__`, Lib/queue.py:325-327: an empty deque and `Semaphore(0)`. -/
def PySQ.init : Py (PySQ α) :=
  match semInit 0 with
  | .error e => .error e
  | .ok c => .ok { queue := [], count := c }

/-- `_PySimpleQueue.put`, Lib/queue.py:329-336: `block` and `timeout` are never read; append, then
`release()`. -/
def PySQ.put (q : PySQ α) (item : α) (_block : Py Bool := .ok true) (_timeout : Option TO := none) :
    PySQ α × Py Unit :=
  let q := { q with queue := q.queue ++ [item] }
  match semRelease q.count with
  | .error e => (q, .error e)
  | .ok c => ({ q with count := c }, .ok ())

/-- `self._queue.popleft()`, Lib/queue.py:355. -/
def PySQ.popleft (q : PySQ α) : PySQ α × Py α :=
  match q.queue with
  | [] => (q, .error (.indexError "pop from an empty deque"))
  | a :: rest => ({ q with queue := rest }, .ok a)

/-- `_PySimpleQueue.get`, Lib/queue.py:338-355: `if not block: timeout = None`, else a negative
timeout is the `ValueError`; then `if not self._count.acquire(block, timeout): raise Empty`, then
`popleft`. -/
def PySQ.get (w : World (PySQ α)) (q : PySQ α) (block : Py Bool := .ok true)
    (timeout : Option TO := none) : PySQ α × Py α :=
  match block with
  | .error e => (q, .error e)
  | .ok b =>
    let timeout := if !b then none else timeout
    if b && TO.optLtZero timeout then (q, .error negTimeout)
    else
      match semAcquire w q b timeout with
      | (q, .error e) => (q, .error e)
      | (q, .ok false) => (q, .error empty)
      | (q, .ok true) => q.popleft

/-- `_PySimpleQueue.put_nowait`, Lib/queue.py:357-363: `put(item, block=False)`. -/
def PySQ.putNowait (q : PySQ α) (item : α) : PySQ α × Py Unit := q.put item (.ok false)

/-- `_PySimpleQueue.get_nowait`, Lib/queue.py:365-371: `get(block=False)`; it reads no clock and
never waits, so any world gives the same. -/
def PySQ.getNowait (q : PySQ α) : PySQ α × Py α := PySQ.get noWorld q (.ok false)

/-- `_PySimpleQueue.empty`, Lib/queue.py:373-375. -/
def PySQ.isEmpty (q : PySQ α) : Bool := q.queue.length == 0

/-- `_PySimpleQueue.qsize`, Lib/queue.py:377-379. -/
def PySQ.qsize (q : PySQ α) : Nat := q.queue.length

/-! ### `_queue.SimpleQueue`, the C twin, with no other thread -/

/-- `_queue.SimpleQueue.put`, Modules/_queuemodule.c:301-318 with its clinic wrapper
(Modules/clinic/_queuemodule.c.h:104-109): `block: bool` is `PyObject_IsTrue`, whose exception is
returned before anything is stored; the values are then ignored. -/
def cPut (q : List α) (item : α) (block : Py Bool := .ok true) : List α × Py Unit :=
  match block with
  | .error e => (q, .error e)
  | .ok _ => (q ++ [item], .ok ())

/-- `_queue.SimpleQueue.put_nowait`, Modules/_queuemodule.c:337-342: `put_impl(self, item, 0, None)`,
no conversion. -/
def cPutNowait (q : List α) (item : α) : List α × Py Unit := (q ++ [item], .ok ())

/-- `_queue.SimpleQueue.get`, Modules/_queuemodule.c:377-451, with no other thread: `bool(block)`
in the clinic wrapper, then with `block` and a timeout `_PyTime_FromSecondsObject` with
`_PyTime_ROUND_CEILING` and the sign test, all before the buffer is looked at; then the head, or
`Empty` without `block`, or after the timeout (a deadline that passed or `Py_PARK_TIMEOUT`); with
no timeout the park never returns. -/
def cGet (q : List α) (block : Py Bool := .ok true) (timeout : Option TO := none) : List α × Py α :=
  match block with
  | .error e => (q, .error e)
  | .ok b =>
    let check : Py Unit :=
      match b, timeout with
      | true, some t =>
        match fromSeconds F64.ceil t with
        | .error e => .error e
        | .ok ns => if ns < 0 then .error negTimeout else .ok ()
      | _, _ => .ok ()
    match check with
    | .error e => (q, .error e)
    | .ok () =>
      match q with
      | a :: rest => (rest, .ok a)
      | [] =>
        if !b then ([], .error empty)
        else match timeout with
          | some _ => ([], .error empty)
          | none => ([], .error blocksForever)

/-- `_queue.SimpleQueue.get_nowait`, Modules/_queuemodule.c:466-472: `get_impl(self, cls, 0, None)`. -/
def cGetNowait (q : List α) : List α × Py α := cGet q (.ok false) none

end PyLean.CoreLibs.Misc.Queue
