import PyLean.CoreLibs.Functools.Eff
import PyLean.Accel.HeapifyLocalOrder

/-!
`Lib/sched.py`, CPython 3.15.2, with arbitrary objects as times, priorities, actions, clocks and delay functions.

Objects are identities (`Ref`). `EM (St σ)` (CoreLibs/Functools/Eff.lean) is code that takes the scheduler and everything
else user code can see, and gives a value or an exception, and the state it leaves in both cases. So a comparison, the
`timefunc`, the `delayfunc` and an action can enter and cancel events, run the scheduler again, replace
`timefunc` and `delayfunc`, and raise, and what was done before an exception stays.

The heap functions are those of Modules/_heapqmodule.c, which `heapq` exports. They read the list again after every
comparison, as C does.

Out of scope: subclasses of `scheduler` and assignments to its private attributes `_queue`, `_lock` and
`_sequence_generator`. `_lock` is an `RLock`, which a thread that holds it takes again, so in one thread it changes nothing;
other threads are out of scope.
-/

namespace PyLean.CoreLibs.Misc.Sched.Eff

open PyLean
open PyLean.CoreLibs.Functools.Eff (Ref EM raise)

/-- An `Event`, Lib/sched.py:35: the tuple object `self` and its six items. `sequence` comes from `count()`. -/
structure Event where
  self : Ref
  time : Ref
  priority : Ref
  sequence : Nat
  action : Ref
  argument : Ref
  kwargs : Ref
  deriving DecidableEq, Repr, Inhabited

/-- The attributes that `__init__` sets, Lib/sched.py:56-60; `seq` is what `next(self._sequence_generator)` gives. -/
structure Attrs where
  queue : List Event
  seq : Nat
  timefunc : Ref
  delayfunc : Ref
  deriving DecidableEq, Repr

abbrev St (σ : Type) := Attrs × σ

inductive Cmp where
  | eq | lt | gt
  deriving DecidableEq, Repr

structure World (σ : Type) where
  none : Ref
  /-- The `0` of `delayfunc(0)`. -/
  zero : Ref
  /-- `time.monotonic` and `time.sleep`. -/
  monotonic : Ref
  sleep : Ref
  emptyTuple : Ref
  /-- `{}`, a new object. -/
  newDict : σ → Ref × σ
  /-- The new tuple object of `Event(...)`. -/
  newEvent : σ → Ref × σ
  /-- `x == y`, `x < y` and `x > y`, which give any object. -/
  cmp : Cmp → Ref → Ref → EM (St σ) Ref
  /-- The truth value of an object. -/
  truth : Ref → EM (St σ) Bool
  /-- `x - y`. -/
  sub : Ref → Ref → EM (St σ) Ref
  /-- `f(*args)`. -/
  call : Ref → List Ref → EM (St σ) Ref
  /-- `action(*argument, **kwargs)`. -/
  callEx : Ref → Ref → Ref → EM (St σ) Ref
  /-- The truth of `event == x` for an `x` that is not an `Event`. -/
  eqOther : Event → Ref → EM (St σ) Bool
  /-- `isinstance(e, StopIteration)`. -/
  isStop : PyExc → Bool
  isStop_stop : isStop .stopIteration = true

/-! ### Comparison of events: `tuple_richcompare`, Objects/tupleobject.c:737-788 -/

inductive Item where
  | obj (o : Ref)
  | seq (n : Nat)
  deriving DecidableEq, Repr

def Event.items (e : Event) : List Item :=
  [.obj e.time, .obj e.priority, .seq e.sequence, .obj e.action, .obj e.argument, .obj e.kwargs]

section
variable {σ τ : Type}

/-- `PyObject_RichCompareBool(x, y, Py_EQ)`, Objects/object.c:1121-1148: identity first. -/
def itemEq (W : World σ) : Item → Item → EM (St σ) Bool
  | .obj a, .obj b => if a = b then pure true else do let r ← W.cmp .eq a b; W.truth r
  | .seq m, .seq n => pure (decide (m = n))
  | _, _ => pure false

/-- The truth of `x < y`. -/
def itemLt (W : World σ) : Item → Item → EM (St σ) Bool
  | .obj a, .obj b => do let r ← W.cmp .lt a b; W.truth r
  | .seq m, .seq n => pure (decide (m < n))
  | _, _ => pure false

def itemsLt (W : World σ) : List Item → List Item → EM (St σ) Bool
  | x :: xs, y :: ys => do if ← itemEq W x y then itemsLt W xs ys else itemLt W x y
  | _, _ => pure false

def itemsEq (W : World σ) : List Item → List Item → EM (St σ) Bool
  | x :: xs, y :: ys => do if ← itemEq W x y then itemsEq W xs ys else pure false
  | _, _ => pure true

/-- `PyObject_RichCompareBool(a, b, Py_LT)` on two events. -/
def eventLt (W : World σ) (a b : Event) : EM (St σ) Bool := itemsLt W a.items b.items

/-! ### `heapq`: Modules/_heapqmodule.c -/

/-- Where the list that a heap function works on is in the state. -/
structure Loc (τ : Type) where
  get : τ → List Event
  set : List Event → τ → τ

def at' (l : List Event) (i : Nat) : Event := l.getD i default

/-- `arr[i], arr[j] = arr[j], arr[i]`, as two stores. -/
def swap (l : List Event) (i j : Nat) : List Event := (l.set i (at' l j)).set j (at' l i)

def indexErr : PyExc := .indexError "index out of range"
def sizeErr : PyExc := .named "RuntimeError" "list changed size during iteration"

/-- The loop of `siftdown`, :43-66. The first argument is at least `pos`, so it does not run out. -/
def downLoop (L : Loc τ) (lt : Event → Event → EM τ Bool) (size startpos : Nat) : Nat → Event → Nat → EM τ Unit
  | 0, _, _ => pure ()
  | fuel + 1, newitem, pos => fun s =>
    if pos > startpos then
      let parentpos := (pos - 1) / 2
      match lt newitem (at' (L.get s) parentpos) s with
      | (.error e, s) => (.error e, s)
      | (.ok c, s) =>
        if size ≠ (L.get s).length then (.error sizeErr, s)
        else if c then
          let arr := L.get s
          downLoop L lt size startpos fuel (at' arr pos) parentpos (L.set (swap arr parentpos pos) s)
        else (.ok (), s)
    else (.ok (), s)

/-- `siftdown(heap, startpos, pos)`, :25-68. -/
def siftdownE (L : Loc τ) (lt : Event → Event → EM τ Bool) (startpos pos : Nat) : EM τ Unit := fun s =>
  if pos ≥ (L.get s).length then (.error indexErr, s)
  else downLoop L lt (L.get s).length startpos pos (at' (L.get s) pos) pos s

/-- The loop of `siftup`, :88-115; the result is the last `pos`. The first argument is at least `endpos - pos`. -/
def upLoop (L : Loc τ) (lt : Event → Event → EM τ Bool) (endpos : Nat) : Nat → Nat → EM τ Nat
  | 0, pos => pure pos
  | fuel + 1, pos => fun s =>
    if pos < endpos / 2 then
      let childpos := 2 * pos + 1
      if childpos + 1 < endpos then
        match lt (at' (L.get s) childpos) (at' (L.get s) (childpos + 1)) s with
        | (.error e, s) => (.error e, s)
        | (.ok c, s) =>
          let childpos := if c then childpos else childpos + 1
          if endpos ≠ (L.get s).length then (.error sizeErr, s)
          else upLoop L lt endpos fuel childpos (L.set (swap (L.get s) childpos pos) s)
      else upLoop L lt endpos fuel childpos (L.set (swap (L.get s) childpos pos) s)
    else (.ok pos, s)

/-- `siftup(heap, pos)`, :70-118. -/
def siftupE (L : Loc τ) (lt : Event → Event → EM τ Bool) (pos : Nat) : EM τ Unit := fun s =>
  if pos ≥ (L.get s).length then (.error indexErr, s)
  else
    match upLoop L lt (L.get s).length (L.get s).length pos s with
    | (.error e, s) => (.error e, s)
    | (.ok q, s) => siftdownE L lt pos q s

/-- `heappush`, :131-150. -/
def heappushE (L : Loc τ) (lt : Event → Event → EM τ Bool) (item : Event) : EM τ Unit := fun s =>
  let s := L.set (L.get s ++ [item]) s
  siftdownE L lt 0 ((L.get s).length - 1) s

/-- `heappop`, :152-183. -/
def heappopE (L : Loc τ) (lt : Event → Event → EM τ Bool) : EM τ Event := fun s =>
  let heap := L.get s
  let n := heap.length
  if n = 0 then (.error indexErr, s)
  else
    let lastelt := at' heap (n - 1)
    let heap := heap.take (n - 1)
    if n - 1 = 0 then (.ok lastelt, L.set heap s)
    else
      let returnitem := at' heap 0
      match siftupE L lt 0 (L.set (heap.set 0 lastelt) s) with
      | (.error e, s) => (.error e, s)
      | (.ok _, s) => (.ok returnitem, s)

/-- The positions that `heapify` calls `siftup` with for a list of `n` items: `heapify_internal`, :365-389, and above 2500
items `cache_friendly_heapify`, :332-363. `downFrom lo hi` is `hi - 1, ..., lo` and `climbSeq` the positions of
`while (1) { siftup(j); if (!(j & 1)) break; j >>= 1; }`, :343-349 and :354-360 (Accel/HeapifyLocalOrder.lean);
`keepTopBit` is `keep_top_bit`, :300-310. -/
def heapifyOrder (n : Nat) : List Nat :=
  let m := n / 2
  if n ≤ 2500 then Accel.downFrom 0 m
  else
    let leftmost := Accel.keepTopBit (m + 1) - 1
    let mhalf := m / 2
    (Accel.downFrom mhalf leftmost ++ Accel.downFrom leftmost m).flatMap fun i => Accel.climbSeq (i + 1) i

def siftupsE (L : Loc τ) (lt : Event → Event → EM τ Bool) : List Nat → EM τ Unit
  | [] => pure ()
  | i :: l => do siftupE L lt i; siftupsE L lt l

/-- `heapify`, :365-406. -/
def heapifyE (L : Loc τ) (lt : Event → Event → EM τ Bool) : EM τ Unit := fun s =>
  siftupsE L lt (heapifyOrder (L.get s).length) s

/-! ### `scheduler` -/

/-- `self._queue`. -/
def qLoc : Loc (St σ) := ⟨fun s => s.1.queue, fun q s => ({ s.1 with queue := q }, s.2)⟩

/-- `scheduler.__init__(self, timefunc=_time, delayfunc=time.sleep)`, Lib/sched.py:53-60, on an object in any state. `none`
is an argument left out. -/
def initE (W : World σ) (timefunc delayfunc : Option Ref) : EM (St σ) Unit := fun s =>
  let timefunc := timefunc.getD W.monotonic
  let delayfunc := delayfunc.getD W.sleep
  (.ok (), ({ queue := [], seq := 0, timefunc := timefunc, delayfunc := delayfunc }, s.2))

/-- `scheduler.enterabs`, Lib/sched.py:62-76. `none` is an argument left out: `()` and `_sentinel`. -/
def enterabsE (W : World σ) (time priority action : Ref) (argument kwargs : Option Ref) : EM (St σ) Event := fun s =>
  let argument := argument.getD W.emptyTuple
  let (kwargs, s) : Ref × St σ := match kwargs with
    | some k => (k, s)
    | none => ((W.newDict s.2).1, (s.1, (W.newDict s.2).2))
  let sequence := s.1.seq
  let s : St σ := ({ s.1 with seq := sequence + 1 }, s.2)
  let event : Event := ⟨(W.newEvent s.2).1, time, priority, sequence, action, argument, kwargs⟩
  match heappushE qLoc (eventLt W) event (s.1, (W.newEvent s.2).2) with
  | (.error e, s) => (.error e, s)
  | (.ok _, s) => (.ok event, s)

/-- What `cancel` is given: an `Event`, or any other object. -/
inductive Arg where
  | event (e : Event)
  | other (o : Ref)
  deriving DecidableEq, Repr

/-- `PyObject_RichCompareBool(item, x, Py_EQ)` for an item of the queue. -/
def argEq (W : World σ) (a : Event) : Arg → EM (St σ) Bool
  | .event x => if a.self = x.self then pure true else itemsEq W a.items x.items
  | .other o => if a.self = o then pure true else W.eqOther a o

def notInList : PyExc := .valueError "list.remove(x): x not in list"

/-- `self._queue.remove(event)`: `list_remove_impl`, Objects/listobject.c:3425-3445. The loop has fuel, since an `__eq__` can
append an event each time. -/
def removeE (W : World σ) (x : Arg) : Nat → Nat → EM (St σ) Unit
  | 0, _ => raise .modelFuel
  | fuel + 1, i => fun s =>
    if i < s.1.queue.length then
      match argEq W (at' s.1.queue i) x s with
      | (.error e, s) => (.error e, s)
      | (.ok true, s) => (.ok (), ({ s.1 with queue := s.1.queue.eraseIdx i }, s.2))
      | (.ok false, s) => removeE W x fuel (i + 1) s
    else (.error notInList, s)

/-- `scheduler.cancel`, Lib/sched.py:87-96. -/
def cancelE (W : World σ) (fuel : Nat) (x : Arg) : EM (St σ) Unit := do
  removeE W x fuel 0
  heapifyE qLoc (eventLt W)

/-- `scheduler.empty`, Lib/sched.py:98-101. -/
def emptyE : EM (St σ) Bool := fun s => (.ok (!decide (s.1.queue.length ≠ 0)), s)

/-- The `while True:` loop of `run`, Lib/sched.py:134-152, with the local variables `timefunc` and `delayfunc`. -/
def runLoop (W : World σ) (timefunc delayfunc blocking : Ref) : Nat → EM (St σ) Ref
  | 0 => raise .modelFuel
  | fuel + 1 => fun s =>
    match s.1.queue with
    | [] => (.ok W.none, s)
    | ev :: _ =>
      (do
        let now ← W.call timefunc []
        let late ← W.cmp .gt ev.time now
        if ← W.truth late then
          if !(← W.truth blocking) then W.sub ev.time now
          else do
            let d ← W.sub ev.time now
            let _ ← W.call delayfunc [d]
            runLoop W timefunc delayfunc blocking fuel
        else do
          let _ ← heappopE qLoc (eventLt W)
          let _ ← W.callEx ev.action ev.argument ev.kwargs
          let _ ← W.call delayfunc [W.zero]
          runLoop W timefunc delayfunc blocking fuel : EM (St σ) Ref) s

/-- `scheduler.run`, Lib/sched.py:103-152. -/
def runE (W : World σ) (fuel : Nat) (blocking : Ref) : EM (St σ) Ref := fun s =>
  runLoop W s.1.timefunc s.1.delayfunc blocking fuel s

/-- The local list `events`, which no other code can reach, next to the rest. -/
def evLoc : Loc (List Event × St σ) := ⟨fun s => s.1, fun q s => (q, s.2)⟩

/-- A comparison while `events` is there. -/
def onSt {α β : Type} (f : EM τ α) : EM (β × τ) α := fun s => ((f s.2).1, (s.1, (f s.2).2))

/-- `list(map(heapq.heappop, [events]*n))`: `map` passes a `StopIteration` on, which `list` takes for the end. -/
def popsE (W : World σ) : Nat → List Event → EM (List Event × St σ) (List Event)
  | 0, acc => pure acc
  | n + 1, acc => fun s =>
    match heappopE evLoc (fun a b => onSt (eventLt W a b)) s with
    | (.error e, s) => if W.isStop e then (.ok acc, s) else (.error e, s)
    | (.ok v, s) => popsE W n (acc ++ [v]) s

/-- `scheduler.queue`, Lib/sched.py:154-167. -/
def queueE (W : World σ) : EM (St σ) (List Event) := fun s =>
  let events := s.1.queue
  let r := popsE W events.length [] (events, s)
  (r.1, r.2.2)

end

end PyLean.CoreLibs.Misc.Sched.Eff
