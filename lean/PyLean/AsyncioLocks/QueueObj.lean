import PyLean.AsyncioLocks.QueueWake
import PyLean.AsyncioLocks.Objects

/-!
# The queue object: `__init__`, `_init`, `_put`/`_get` of `Queue` and `LifoQueue`, `qsize`,
`empty`, `_format`, `__repr__`, `__str__` (`Lib/asyncio/queues.py`)

The event-loop world (`Model.lean`) fixes the item and `maxsize` types to `int`. These methods
do not need the loop, so here they are modelled on the object's attributes for any `maxsize`
type `μ` and any item type `α`:

* `maxsize` is stored by `__init__` unchecked (`Queue('abc')` is accepted; `full()` then raises,
  see `Queue.full`); `_format` takes its `repr`, which is Python code (`reprM`, it may raise);
* the items are reached only through `repr` (`reprA`, Python code that may raise) and by
  moving them, never compared with `=`;
* `_queue` is a `collections.deque` for `Queue` and a `list` for `LifoQueue` and
  `PriorityQueue` (`Cont`, with its contents); it is absent (`none`) only on an object whose
  `_init` did not run or did not set it (e.g. a subclass), which `_format`'s
  `getattr(self, '_queue', None)` (`:89`) allows for;
* `_getters`/`_putters` are deques of futures (indices into `World.futs`), counted by `len`;
* strings are lists of code points, as in `Objects.lean`.

Exceptions raised by builtins here are `Exc.raised cls msg` with CPython's class and message:
`IndexError` from `deque.popleft` (`Modules/_collectionsmodule.c:296-299`) and `list.pop`
(`Objects/listobject.c:1612-1616`), `AttributeError` for a missing `_queue`, `ValueError` from
`str()` of an int above the 4300-digit limit (`Objects/longobject.c:33`, `:2207-2216`).
-/

namespace PyLean.AsyncioLocks

/-! ## The object -/

/-- The container `_init` stores in `_queue`. -/
inductive Cont where
  | deque
  | list
  deriving Repr, DecidableEq, Inhabited

/-- A `Queue`/`LifoQueue`/`PriorityQueue` object's attributes (`queues.py:45-56`). -/
structure QObj (μ α : Type) where
  maxsize : μ
  getters : List Nat
  putters : List Nat
  unfinished : Int
  finished : EvSt
  queue : Option (Cont × List α)
  isShutdown : Bool

/-- The items of `_queue` (none when the attribute is absent). -/
def QObj.items {μ α : Type} (o : QObj μ α) : List α := (o.queue.map Prod.snd).getD []

/-- `_init(maxsize)`: `Queue._init` (`queues.py:60-61`) stores `collections.deque()`,
`PriorityQueue._init` (`:289-290`) and `LifoQueue._init` (`:302-303`) store `[]`. The argument is
ignored. -/
def qInitCont : QKind → Cont
  | .fifo => .deque
  | .prio => .list
  | .lifo => .list

/-- `Queue.__init__(maxsize)` (`queues.py:45-56`) on a new object of class `k`, in source order:
`_maxsize` (`:46`), `_getters` and `_putters` new deques (`:49`, `:51`), `_unfinished_tasks = 0`
(`:52`), `_finished = locks.Event()` (`locks.py:167-169`: clear, no waiter) then
`_finished.set()` (`locks.py:182-192`: sets `_value`; there is no waiter to complete) (`:53-54`),
`self._init(maxsize)` dispatched on the class (`:55`), `_is_shutdown = False` (`:56`). No step
can raise. -/
def queueInit {μ α : Type} (k : QKind) (maxsize : μ) : QObj μ α :=
  let finished : EvSt := { evInit with value := true }
  { maxsize, getters := [], putters := [], unfinished := 0, finished,
    queue := some (qInitCont k, []), isShutdown := false }

/-- `AttributeError` for a missing `_queue` (`'Queue' object has no attribute '_queue'`). -/
def noQueueAttr (tp : List Char) : Exc :=
  .raised "AttributeError" ("~'" ++ String.ofList tp ++ "' object has no attribute '_queue'")

/-- `Queue.qsize` (`queues.py:101-103`): `len(self._queue)`. `tp` is `type(self).__name__`. -/
def qQsize {μ α : Type} (tp : List Char) (o : QObj μ α) : Except Exc Nat :=
  match o.queue with
  | none => .error (noQueueAttr tp)
  | some (_, xs) => .ok xs.length

/-- `Queue.empty` (`queues.py:110-112`): `not self._queue` (a deque or list is true when
non-empty). -/
def qEmpty {μ α : Type} (tp : List Char) (o : QObj μ α) : Except Exc Bool :=
  match o.queue with
  | none => .error (noQueueAttr tp)
  | some (_, xs) => .ok (!(xs.length != 0))

/-! ## `_put` and `_get` of `Queue` and `LifoQueue` -/

def indexErr (msg : String) : Exc := .raised "IndexError" msg

/-- `Queue._put` (`queues.py:66-67`): `self._queue.append(item)` on a deque
(`deque_append_impl`, `Modules/_collectionsmodule.c:379-386`). Returns `None`. -/
def fifoPut {α : Type} (xs : List α) (item : α) : List α := xs ++ [item]

/-- `Queue._get` (`queues.py:63-64`): `self._queue.popleft()` (`deque_popleft_impl`,
`Modules/_collectionsmodule.c:289-299`: `IndexError('pop from an empty deque')` when empty). -/
def fifoGet {α : Type} : List α → Except Exc (α × List α)
  | [] => .error (indexErr "pop from an empty deque")
  | x :: xs => .ok (x, xs)

/-- `LifoQueue._put` (`queues.py:305-306`): `self._queue.append(item)` on a list
(`list_append_impl`, `Objects/listobject.c:1252-1259`). Returns `None`. -/
def lifoPut {α : Type} (xs : List α) (item : α) : List α := xs ++ [item]

/-- `LifoQueue._get` (`queues.py:308-309`): `self._queue.pop()` (`list_pop_impl` with index
`-1`, `Objects/listobject.c:1606-1637`: `IndexError('pop from empty list')` when empty, else the
last item, removed). -/
def lifoGet {α : Type} (xs : List α) : Except Exc (α × List α) :=
  match h : xs.length with
  | 0 => .error (indexErr "pop from empty list")
  | n + 1 => .ok (xs[n]'(by omega), xs.take n)

/-! ## `_format`, `__repr__`, `__str__` -/

/-- The 4300-digit limit of `str(int)`: `_MAX_STR_DIGITS_ERROR_FMT_TO_STR`,
`Objects/longobject.c:33`, at the default `sys.get_int_max_str_digits()`. -/
def intStrLimitMsg : String :=
  "Exceeds the limit (4300 digits) for integer string conversion; use sys.set_int_max_str_digits() to increase the limit"

/-- More than 4300 decimal digits without the sign (`long_to_decimal_string_internal`,
`Objects/longobject.c:2207-2216`; the pre-check at `:2120-2134` only fires for values that also
fail this one). -/
def intTooLong (i : Int) : Bool := decide (4300 < (Nat.toDigits 10 i.natAbs).length)

/-- `f'{n}'` for an int `n`: its decimal text, or `ValueError` above the digit limit. -/
def fmtIntP (i : Int) : Except Exc (List Char) :=
  if intTooLong i then .error (.valueError intStrLimitMsg) else .ok (toString i).toList

/-- The loop of `list_repr_impl` (`Objects/listobject.c:620-638`): for item `i`, `", "` first
when `i > 0`, then `repr(item)`; the first exception ends the call. (The list is the new
`list(self._queue)`, which no Python code can reach, so it does not change during the loop.) -/
def listReprLoop {α : Type} (reprA : α → Except Exc (List Char)) :
    Nat → List α → List Char → Except Exc (List Char)
  | _, [], acc => .ok acc
  | i, x :: xs, acc => do
    let acc := if i > 0 then acc ++ ", ".toList else acc
    let r ← reprA x
    listReprLoop reprA (i + 1) xs (acc ++ r)

/-- `repr(list)`: `list_repr` (`Objects/listobject.c:656-668`) returns `'[]'` for an empty list,
else `list_repr_impl` (`:601-654`) writes `[`, the items, `]`. (`Py_ReprEnter` cannot find the
new list already being printed.) -/
def listReprP {α : Type} (reprA : α → Except Exc (List Char)) (xs : List α) : Except Exc (List Char) :=
  if xs.length = 0 then .ok "[]".toList
  else do
    let s ← listReprLoop reprA 0 xs "[".toList
    return s ++ "]".toList

/-- `queues.py:89-90` of `_format`: `if getattr(self, '_queue', None): result += f' _queue={list(self._queue)!r}'`
(an absent `_queue` reads as `None`, which is false; a deque or list is true when non-empty). -/
def qFormatQueue {μ α : Type} (reprA : α → Except Exc (List Char)) (o : QObj μ α) (result : List Char) :
    Except Exc (List Char) :=
  match o.queue with
  | some (_, xs) =>
    if xs.length != 0 then do
      let s ← listReprP reprA xs
      pure (result ++ " _queue=".toList ++ s)
    else pure result
  | none => pure result

/-- `queues.py:91-99` of `_format`. -/
def qFormatRest {μ α : Type} (o : QObj μ α) (result : List Char) : Except Exc (List Char) := do
  let result := if o.getters.length != 0 then                              -- :91-92
      result ++ " _getters[".toList ++ (toString o.getters.length).toList ++ "]".toList
    else result
  let result := if o.putters.length != 0 then                              -- :93-94
      result ++ " _putters[".toList ++ (toString o.putters.length).toList ++ "]".toList
    else result
  let result ← if o.unfinished != 0 then do                                -- :95-96
      let t ← fmtIntP o.unfinished
      pure (result ++ " tasks=".toList ++ t)
    else pure result
  let result := if o.isShutdown then result ++ " shutdown".toList else result  -- :97-98
  return result                                                            -- :99

/-- `Queue._format` (`queues.py:87-99`). -/
def qFormat {μ α : Type} (reprM : μ → Except Exc (List Char)) (reprA : α → Except Exc (List Char))
    (o : QObj μ α) : Except Exc (List Char) := do
  let m ← reprM o.maxsize                                                  -- :88
  let result ← qFormatQueue reprA o ("maxsize=".toList ++ m)               -- :89-90
  qFormatRest o result                                                     -- :91-99

/-- `format(n, '#x')` for `n = id(self) >= 0`. -/
def hexAddr (addr : Nat) : List Char := "0x".toList ++ Nat.toDigits 16 addr

/-- `Queue.__repr__` (`queues.py:79-80`): `tp` is `type(self).__name__`, `addr` is `id(self)`;
the f-string evaluates them, then `self._format()`. -/
def qRepr {μ α : Type} (reprM : μ → Except Exc (List Char)) (reprA : α → Except Exc (List Char))
    (tp : List Char) (addr : Nat) (o : QObj μ α) : Except Exc (List Char) := do
  let f ← qFormat reprM reprA o
  return "<".toList ++ tp ++ " at ".toList ++ hexAddr addr ++ " ".toList ++ f ++ ">".toList

/-- `Queue.__str__` (`queues.py:82-83`). -/
def qStr {μ α : Type} (reprM : μ → Except Exc (List Char)) (reprA : α → Except Exc (List Char))
    (tp : List Char) (o : QObj μ α) : Except Exc (List Char) := do
  let f ← qFormat reprM reprA o
  return "<".toList ++ tp ++ " ".toList ++ f ++ ">".toList

/-! ## The object in the event-loop world -/

/-- The world's record of a queue object of class `k` with `int` maxsize and items. -/
def QObj.toQSt (k : QKind) (o : QObj Int Int) : QSt :=
  { kind := k, maxsize := o.maxsize, items := o.items, getters := o.getters, putters := o.putters,
    unfinished := o.unfinished, finished := o.finished, isShutdown := o.isShutdown }

/-- `Queue(maxsize)` / `LifoQueue(maxsize)` / `PriorityQueue(maxsize)` in the world: a new queue
object, appended. -/
def qNew (k : QKind) (m : Int) : M Nat := fun w =>
  ({ w with queues := w.queues ++ [(queueInit k m : QObj Int Int).toQSt k] }, .ok w.queues.length)

/-- The difftest's starting world builds its queues with `queueInit`. -/
theorem initWorld_queues (progs : List (List Op)) (nL nE : Nat) (cl : List Nat) (ss : List SemSt)
    (qs : List (QKind × Int)) :
    (initWorld progs nL nE cl ss qs).queues = qs.map fun (k, m) => (queueInit k m : QObj Int Int).toQSt k :=
  rfl

/-! ## Statements -/

/-- **`Queue.__init__`** with each class's **`_init`** (`queues.py:45-56`, `:60-61`, `:289-290`,
`:302-303`). For every `maxsize` of any type and each of the three classes, the new object has
`_maxsize` the argument itself (unchecked), empty `_getters` and `_putters`,
`_unfinished_tasks == 0`, `_finished` an `Event` that is set and has no waiter, an empty `_queue`
that is a `deque` for `Queue` and a `list` for `LifoQueue` and `PriorityQueue`, and
`_is_shutdown == False`; on it `qsize()` is `0`, `empty()` is `True` and `_format()` is
`'maxsize=' + repr(maxsize)` (the `repr`'s exception, if any, propagating).

In the event-loop world, a new queue with an int `maxsize` (any sign) is appended and nothing
else changes; on it `full()` is `False`, `get_nowait()` raises `QueueEmpty` and changes
nothing, `task_done()` raises `ValueError('task_done() called too many times')` and changes
nothing, `join()` returns at once without creating a future, and `put_nowait(x)` stores `[x]`,
counts one unfinished task and clears `_finished`, changing nothing else. The difftest's
starting world is built this way (`initWorld_queues`). -/
def QueueInitSpec : Prop :=
  (∀ (μ α : Type) (k : QKind) (m : μ) (tp : List Char),
    (queueInit k m : QObj μ α) =
      { maxsize := m, getters := [], putters := [], unfinished := 0,
        finished := { value := true, waiters := [] },
        queue := some (if k = .fifo then .deque else .list, []), isShutdown := false } ∧
    qQsize tp (queueInit k m : QObj μ α) = .ok 0 ∧
    qEmpty tp (queueInit k m : QObj μ α) = .ok true ∧
    ∀ (reprM : μ → Except Exc (List Char)) (reprA : α → Except Exc (List Char)),
      qFormat reprM reprA (queueInit k m : QObj μ α) = (reprM m).map ("maxsize=".toList ++ ·)) ∧
  ∀ (k : QKind) (m : Int) (W : World),
    qNew k m W = ({ W with queues := W.queues ++ [{
        kind := k, maxsize := m, items := [], getters := [], putters := [], unfinished := 0,
        finished := { value := true, waiters := [] }, isShutdown := false }] },
      .ok W.queues.length) ∧
    let W1 := (qNew k m W).1
    let q := W.queues.length
    (W1.queue q).full = false ∧
    qGetNowait q W1 = (W1, .error .queueEmpty) ∧
    qTaskDone q W1 = (W1, .error (.valueError "task_done() called too many times")) ∧
    qJoinStart q W1 = (W1, .ok (.ret .none)) ∧
    ∀ x, qPutNowait q x W1 = (setQW W1 q { W1.queue q with
      items := [x], unfinished := 1, finished := { value := false, waiters := [] } }, .ok ())

theorem qNew_queue (k : QKind) (m : Int) (W : World) :
    ((qNew k m W).1).queue W.queues.length = (queueInit k m : QObj Int Int).toQSt k := by
  simp [qNew, World.queue, List.getD_eq_getElem?_getD]

theorem evClearQ_run (q : Nat) (w : World) :
    evClear (.qfin q) w =
      (setQW w q { w.queue q with finished := { (w.queue q).finished with value := false } }, .ok ()) :=
  rfl

theorem queueInit_proven : QueueInitSpec := by
  refine ⟨fun μ α k m tp => ?_, fun k m W => ?_⟩
  · refine ⟨?_, rfl, rfl, fun reprM reprA => ?_⟩
    · cases k <;> rfl
    · simp only [qFormat, queueInit, evInit]
      cases reprM m <;> rfl
  · refine ⟨rfl, ?_⟩
    have hq := qNew_queue k m W
    have hl : W.queues.length < ((qNew k m W).1).queues.length := by simp [qNew]
    generalize (qNew k m W).1 = W1 at hq hl
    have hq' : W1.queue W.queues.length = {
        kind := k, maxsize := m, items := [], getters := [], putters := [], unfinished := 0,
        finished := { value := true, waiters := [] }, isShutdown := false } := by
      rw [hq]; rfl
    have hfull : (W1.queue W.queues.length).full = false := by
      rw [hq']; unfold QSt.full; dsimp only
      by_cases h : m ≤ 0
      · simp [h]
      · simp [h]
    refine ⟨hfull, ?_, ?_, ?_, fun x => ?_⟩
    · simp only [qGetNowait, M.bind_run, getQ_run, hq']; rfl
    · simp only [qTaskDone, M.bind_run, getQ_run, hq']; rfl
    · simp only [qJoinStart, M.bind_run, getQ_run, hq']; rfl
    · simp only [qPutNowait, M.bind_run, getQ_run, hfull]
      rw [hq']
      simp only [Bool.false_eq_true, ite_false]
      rw [M.bind_run, setQ_run']; dsimp only
      rw [M.bind_run]
      rw [evClearQ_run, setQW_queue _ _ (by first | exact hl | (rw [setQW_len]; exact hl)), setQW_setQW]
      dsimp only
      rw [(queueWakeupNext_proven _ _ (by first | exact hl | (rw [setQW_len]; exact hl))).1 (by
          rw [setQW_queue _ _ hl]; intro f hf; cases k <;> simp [qPutRaw] at hf),
        setQW_queue _ _ hl, setQW_setQW]
      cases k <;> rfl

/-! ## `qsize` and `empty` -/

/-- The world's queue record as the object it stands for (`int` maxsize and items). -/
def QSt.toObj (x : QSt) : QObj Int Int :=
  { maxsize := x.maxsize, getters := x.getters, putters := x.putters, unfinished := x.unfinished,
    finished := x.finished, queue := some (qInitCont x.kind, x.items), isShutdown := x.isShutdown }

/-- **`Queue.qsize`** and **`Queue.empty`** (`queues.py:101-103`, `:110-112`). For every object:
`qsize()` is `len(self._queue)`, the number of items of the deque or list, and `empty()` is
`True` exactly when that deque or list has no item; when `_queue` is absent both raise
`AttributeError` (`'<type>' object has no attribute '_queue'`). In the event-loop world the
`qsize()` and `empty()` operations of a task return these methods' results on the queue's
object, and change nothing. -/
def QueueSizeSpec : Prop :=
  (∀ (μ α : Type) (tp : List Char) (o : QObj μ α),
    (o.queue = none → qQsize tp o = .error (noQueueAttr tp) ∧ qEmpty tp o = .error (noQueueAttr tp)) ∧
    (∀ c xs, o.queue = some (c, xs) →
      qQsize tp o = .ok xs.length ∧ qEmpty tp o = .ok (decide (xs = [])))) ∧
  ∀ (t q : Nat) (tp : List Char) (w : World),
    (qQsize tp (w.queue q).toObj = .ok (w.queue q).items.length ∧
      opStart t (.qSize q) w = (w, .ok (.ret (.int (w.queue q).items.length)))) ∧
    (qEmpty tp (w.queue q).toObj = .ok (decide ((w.queue q).items = [])) ∧
      opStart t (.qEmpty q) w = (w, .ok (.ret (.bool (decide ((w.queue q).items = []))))))

theorem queueSize_proven : QueueSizeSpec := by
  constructor
  · intro μ α tp o
    constructor
    · intro h; simp [qQsize, qEmpty, h]
    · intro c xs h
      simp only [qQsize, qEmpty, h]
      cases xs <;> simp
  · intro t q tp w
    constructor
    · constructor
      · rfl
      · rfl
    · constructor
      · simp only [qEmpty, QSt.toObj]; cases (w.queue q).items <;> simp
      · simp only [opStart, M.bind_run, getQ_run]
        cases (w.queue q).items <;> rfl

/-! ## `_format`, `__repr__`, `__str__` -/

theorem intTooLong_iff (i : Int) : intTooLong i = true ↔ 10 ^ 4300 ≤ i.natAbs := by
  have h := Nat.length_toDigits_le_iff (b := 10) (k := 4300) (n := i.natAbs) (by decide) (by decide)
  unfold intTooLong
  rw [decide_eq_true_iff, ← Nat.not_le, h, Nat.not_lt]

theorem flatten_intersperse_cons (sep r : List Char) :
    ∀ rs : List (List Char),
      (List.intersperse sep (r :: rs)).flatten = r ++ (rs.map (sep ++ ·)).flatten
  | [] => by simp
  | s :: rs => by
    rw [List.intersperse_cons_cons, List.flatten_cons, List.flatten_cons,
      flatten_intersperse_cons sep s rs]
    simp

theorem listReprLoop_pos {α : Type} (reprA : α → Except Exc (List Char)) :
    ∀ (xs : List α) (i : Nat) (acc : List Char), 0 < i →
      listReprLoop reprA i xs acc =
        (xs.mapM reprA).map (fun rs => acc ++ (rs.map (", ".toList ++ ·)).flatten)
  | [], _, acc, _ => by simp [listReprLoop, Except.map, pure, Except.pure]
  | x :: xs, i, acc, hi => by
    simp only [listReprLoop, hi, if_true, List.mapM_cons]
    cases hx : reprA x with
    | error e => rfl
    | ok r =>
      show listReprLoop reprA (i + 1) xs (acc ++ ", ".toList ++ r) = _
      rw [listReprLoop_pos reprA xs (i + 1) _ (by omega)]
      cases hm : xs.mapM reprA with
      | error e => rfl
      | ok rs => simp [Except.map, List.append_assoc]; rfl

theorem listReprP_ne {α : Type} (reprA : α → Except Exc (List Char)) (xs : List α) (h : xs ≠ []) :
    listReprP reprA xs =
      (xs.mapM reprA).map (fun rs => "[".toList ++ (List.intersperse ", ".toList rs).flatten ++ "]".toList) := by
  cases xs with
  | nil => exact absurd rfl h
  | cons x xs =>
    simp only [listReprP, List.length_cons, Nat.add_one_ne_zero, ite_false, listReprLoop, List.mapM_cons]
    cases hx : reprA x with
    | error e => rfl
    | ok r =>
      show (do let s ← listReprLoop reprA 1 xs ("[".toList ++ r); pure (s ++ "]".toList)) = _
      rw [listReprLoop_pos reprA xs 1 _ (by omega)]
      cases hm : xs.mapM reprA with
      | error e => rfl
      | ok rs =>
        show Except.ok _ = Except.ok _
        dsimp only
        rw [flatten_intersperse_cons]
        simp [List.append_assoc]

/-- **`Queue._format`, `Queue.__repr__`, `Queue.__str__`** (`queues.py:79-99`). For every
`maxsize` and item type, every `repr` of them (Python code that may raise) and every object
state, in evaluation order:

* `repr(self._maxsize)` first: its exception propagates;
* then, when `_queue` is present and non-empty, the `repr` of each item, left to right: the
  first exception propagates;
* then, when `_unfinished_tasks` is non-zero (negative included), its decimal text, which
  raises `ValueError` (the int/str digit limit) when it has more than 4300 digits;
* otherwise the text is `maxsize=` + the maxsize repr, then ` _queue=[r1, r2, ...]` when there
  are items, ` _getters[n]` / ` _putters[n]` with the deque lengths (cancelled or done futures
  included) when non-empty, ` tasks=n` when the count is non-zero, and ` shutdown` when
  `_is_shutdown` is true.

`__repr__` is `<` + `type(self).__name__` + ` at 0x` + `id(self)` in lowercase hex + ` ` + that
text + `>`, `__str__` is `<` + the name + ` ` + that text + `>`; both propagate `_format`'s
exception. -/
def QueueFormatSpec : Prop :=
  ∀ (μ α : Type) (reprM : μ → Except Exc (List Char)) (reprA : α → Except Exc (List Char))
    (o : QObj μ α) (tp : List Char) (addr : Nat),
    let tail (rs : List (List Char)) : List Char :=
      (if o.items = [] then [] else
        " _queue=[".toList ++ (List.intersperse ", ".toList rs).flatten ++ "]".toList) ++
      (if o.getters = [] then [] else
        " _getters[".toList ++ (toString o.getters.length).toList ++ "]".toList) ++
      (if o.putters = [] then [] else
        " _putters[".toList ++ (toString o.putters.length).toList ++ "]".toList)
    let sd : List Char := if o.isShutdown then " shutdown".toList else []
    qFormat reprM reprA o =
      (match reprM o.maxsize with
       | .error e => .error e
       | .ok m =>
         match o.items.mapM reprA with
         | .error e => .error e
         | .ok rs =>
           if o.unfinished = 0 then .ok ("maxsize=".toList ++ m ++ tail rs ++ sd)
           else if 10 ^ 4300 ≤ o.unfinished.natAbs then .error (.valueError intStrLimitMsg)
           else .ok ("maxsize=".toList ++ m ++ tail rs ++ " tasks=".toList ++
             (toString o.unfinished).toList ++ sd)) ∧
    qRepr reprM reprA tp addr o = (qFormat reprM reprA o).map (fun F =>
      "<".toList ++ tp ++ " at 0x".toList ++ Nat.toDigits 16 addr ++ " ".toList ++ F ++ ">".toList) ∧
    qStr reprM reprA tp o = (qFormat reprM reprA o).map (fun F =>
      "<".toList ++ tp ++ " ".toList ++ F ++ ">".toList)

theorem queueFormat_proven : QueueFormatSpec := by
  intro μ α reprM reprA o tp addr
  refine ⟨?_, ?_, ?_⟩
  · have hrest : ∀ r : List Char,
        qFormatRest o r =
        (if o.unfinished = 0 then .ok (r ++
            ((if o.getters = [] then [] else
              " _getters[".toList ++ (toString o.getters.length).toList ++ "]".toList) ++
            (if o.putters = [] then [] else
              " _putters[".toList ++ (toString o.putters.length).toList ++ "]".toList)) ++
            (if o.isShutdown then " shutdown".toList else []))
         else if 10 ^ 4300 ≤ o.unfinished.natAbs then .error (.valueError intStrLimitMsg)
         else .ok (r ++
            ((if o.getters = [] then [] else
              " _getters[".toList ++ (toString o.getters.length).toList ++ "]".toList) ++
            (if o.putters = [] then [] else
              " _putters[".toList ++ (toString o.putters.length).toList ++ "]".toList)) ++
            " tasks=".toList ++ (toString o.unfinished).toList ++
            (if o.isShutdown then " shutdown".toList else []))) := by
      intro r
      have hg : (o.getters.length != 0) = !decide (o.getters = []) := by
        cases o.getters <;> simp
      have hp : (o.putters.length != 0) = !decide (o.putters = []) := by
        cases o.putters <;> simp
      simp only [qFormatRest, hg, hp]
      by_cases hu : o.unfinished = 0
      · simp only [hu, bne_self_eq_false, Bool.false_eq_true, ite_false, if_true]
        by_cases h1 : o.getters = [] <;> by_cases h2 : o.putters = [] <;> cases o.isShutdown <;>
          simp [h1, h2, pure, Except.pure, bind, Except.bind, List.append_assoc]
      · have hu' : (o.unfinished != 0) = true := by simp [hu]
        simp only [hu', ite_true, hu, ite_false, fmtIntP]
        by_cases hb : intTooLong o.unfinished = true
        · rw [if_pos ((intTooLong_iff _).1 hb)]
          simp [hb, bind, Except.bind]
        · rw [if_neg (fun h => hb ((intTooLong_iff _).2 h))]
          have hb' : intTooLong o.unfinished = false := by simpa using hb
          by_cases h1 : o.getters = [] <;> by_cases h2 : o.putters = [] <;> cases o.isShutdown <;>
            simp [hb', h1, h2, pure, Except.pure, bind, Except.bind, List.append_assoc]
    have hqueue : ∀ r : List Char, qFormatQueue reprA o r =
        (o.items.mapM reprA).map (fun rs => r ++ (if o.items = [] then [] else
          " _queue=[".toList ++ (List.intersperse ", ".toList rs).flatten ++ "]".toList)) := by
      intro r
      unfold qFormatQueue QObj.items
      rcases hq : o.queue with _ | ⟨c, xs⟩
      · simp [Except.map, pure, Except.pure]
      · simp only [Option.map_some, Option.getD_some]
        cases xs with
        | nil => simp [Except.map, pure, Except.pure]
        | cons x xs =>
          simp only [List.length_cons, ne_eq, Nat.add_one_ne_zero, not_false_eq_true, bne_iff_ne,
            ite_true, reduceCtorEq, ite_false]
          rw [listReprP_ne reprA _ (by simp)]
          cases (x :: xs).mapM reprA <;> simp [Except.map, bind, Except.bind, pure, Except.pure,
            List.append_assoc]
    simp only [qFormat]
    cases hm : reprM o.maxsize with
    | error e => rfl
    | ok m =>
      show (qFormatQueue reprA o ("maxsize=".toList ++ m) >>= qFormatRest o) = _
      rw [hqueue]
      dsimp only
      cases hr : o.items.mapM reprA with
      | error e => rfl
      | ok rs =>
        show qFormatRest o _ = _
        rw [hrest]
        simp only [List.append_assoc]
  · simp only [qRepr, hexAddr]
    cases qFormat reprM reprA o <;> simp [Except.map, List.append_assoc] <;> rfl
  · simp only [qStr]
    cases qFormat reprM reprA o <;> simp [Except.map, List.append_assoc] <;> rfl

end PyLean.AsyncioLocks
