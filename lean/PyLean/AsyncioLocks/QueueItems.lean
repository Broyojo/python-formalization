import PyLean.AsyncioLocks.QueueObj
import PyLean.Accel.HeapqCRobust
import PyLean.Accel.HeapqProps
import PyLean.Accel.HeapqTwinsPub

/-!
# `_put` and `_get` of `Queue`, `LifoQueue` and `PriorityQueue` (`Lib/asyncio/queues.py`)

`Queue` and `LifoQueue` store items in a deque or list (`QueueObj.lean`: `fifoPut`, `fifoGet`,
`lifoPut`, `lifoGet`), for any item type.

`PriorityQueue._put(item, heappush=heapq.heappush)` and `_get(heappop=heapq.heappop)`
(`queues.py:292-296`) call the functions bound when the class body ran. `Lib/heapq.py:595-599`
replaces the pure-Python definitions with `from _heapq import *`, so in CPython 3.15.2 these are
the C functions of `Modules/_heapqmodule.c` (checked: `PriorityQueue._put.__defaults__` is
`(<built-in function heappush>,)`). They are modelled by `PyLean.Accel.Heapq.cHeappush` and
`cHeappop` (`Accel/HeapqModel.lean`): every comparison `a < b` is Python code (`Cmp σ α`) that can
raise, keep state `σ`, read the heap list and change it, and the model mirrors the C sift loops
including the `RuntimeError('list changed size during iteration')` checks
(`_heapqmodule.c:53-57`, `:103-107`). `self._queue` is the list `PriorityQueue._init` stored
(`:289-290`), so the clinic `PyList_Check` passes (`CArg` `isList := true`); the world `HW σ α`
is that list's contents plus everything else Python code can see.
-/

namespace PyLean.AsyncioLocks

open PyLean.Accel.Heapq

/-! ## `PriorityQueue` -/

section prio
variable {σ α : Type} [Inhabited α]

/-- `PriorityQueue._put` (`queues.py:292-293`): `heappush(self._queue, item)`, the C
`_heapq.heappush` (`Modules/_heapqmodule.c:131-150`). -/
def prioPut (lt : Cmp σ α) (item : α) : CM σ α Unit := cHeappush false lt ⟨true, "list"⟩ item

/-- `PriorityQueue._get` (`queues.py:295-296`): `heappop(self._queue)`, the C `_heapq.heappop`
(`Modules/_heapqmodule.c:185-200`, `heappop_internal` `:152-183`). -/
def prioGet (lt : Cmp σ α) : CM σ α α := cHeappop false lt ⟨true, "list"⟩

end prio

/-- **`PriorityQueue._put` and `PriorityQueue._get`** (`queues.py:283-296`; the class docstring:
"retrieves entries in priority order (lowest first)"). For every item type `α`, every
comparison `lt` (Python code over the world: it may raise, keep state, read or change the heap
list) and every world:

* **Lowest first.** When `lt` is an honest strict weak order `r` (a pure `__lt__` that never
  raises) and `_queue` is a heap for it: `_put(item)` succeeds and leaves a heap holding
  `item` and the old items; `_get()` on a non-empty heap succeeds, returns an item no other
  item is less than, and leaves a heap of the other items.
* **Empty.** `_get()` on an empty `_queue` raises `IndexError('index out of range')` (the C
  message) and changes nothing; `_put(item)` on it stores `[item]` without a comparison.
* **`_put`'s first comparison** is `item < parent` with `parent` the old item at index
  `(n - 1) // 2` (`n = len(_queue) > 0`), run on the list with `item` already appended: when it
  raises, `_put` raises the same exception and the list stays as the comparison left it
  (`item` is not removed); when it returns but changed the list's length, `_put` raises
  `RuntimeError('list changed size during iteration')`; when it returns false without changing
  the length, `_put` returns with the world as the comparison left it.
* **`_get`'s first comparison**, on a list of at least four items `x0, x1, x2, ..., last`, is
  `x1 < x2` after the last item was moved to the root (`[last, x1, x2, ...]`): when it raises,
  `_get` raises the same exception, and `x0` is gone from the list.
* **No crash.** Every outcome is a success with one more item (`_put`) or one fewer (`_get`),
  an exception the comparison raised, the size-change `RuntimeError` (only for a comparison
  that can change the length), or for `_get` the `IndexError` of an empty list; never a
  memory-unsafe access.

Source: the class docstring (`queues.py:284-287`); invariant (no crash, the C size checks at
`_heapqmodule.c:53-57`, `:103-107`). -/
def PrioQueueSpec : Prop :=
  ∀ (σ α : Type) [Inhabited α] (lt : Cmp σ α) (w : HW σ α) (item : α),
    (∀ r : α → α → Bool, lt = pureCmp r → PyLean.Accel.StrictWeak r → PyLean.Accel.IsHeap r w.heap →
      (∃ h', (prioPut lt item).run w = (.ok (), { w with heap := h' }) ∧
        PyLean.Accel.IsHeap r h' ∧ h'.Perm (item :: w.heap)) ∧
      (w.heap ≠ [] → ∃ v h', (prioGet lt).run w = (.ok v, { w with heap := h' }) ∧
        PyLean.Accel.IsHeap r h' ∧ (v :: h').Perm w.heap ∧ ∀ e ∈ w.heap, r e v = false)) ∧
    (w.heap = [] →
      (prioGet lt).run w = (.error (.py (.indexError "index out of range")), w) ∧
      (prioPut lt item).run w = (.ok (), { w with heap := [item] })) ∧
    (w.heap ≠ [] →
      let h1 := w.heap ++ [item]
      let parent := PyLean.Accel.at! w.heap ((w.heap.length - 1) / 2)
      (∀ e w', (lt item parent).run { w with heap := h1 } = (.error e, w') →
        (prioPut lt item).run w = (.error (.py e), w')) ∧
      (∀ b w', (lt item parent).run { w with heap := h1 } = (.ok b, w') →
        w'.heap.length ≠ h1.length →
        (prioPut lt item).run w = (.error (.py (.named "RuntimeError" "list changed size during iteration")), w')) ∧
      (∀ w', (lt item parent).run { w with heap := h1 } = (.ok false, w') →
        w'.heap.length = h1.length → (prioPut lt item).run w = (.ok (), w'))) ∧
    (∀ x0 x1 x2 rest last e w', w.heap = x0 :: x1 :: x2 :: (rest ++ [last]) →
      (lt x1 x2).run { w with heap := last :: x1 :: x2 :: rest } = (.error e, w') →
      (prioGet lt).run w = (.error (.py e), w')) ∧
    Out lt (fun _ w' => w'.heap.length = w.heap.length + 1) ((prioPut lt item).run w) ∧
    COut lt (fun _ w' => w'.heap.length = w.heap.length - 1) (w.heap = []) ((prioGet lt).run w)

theorem heapOrd_false (r : α → α → Bool) : heapOrd false r = r := rfl

theorem prioQueue_proven : PrioQueueSpec := by
  intro σ α _ lt w item
  refine ⟨fun r hr hsw hh => ?_, fun h0 => ?_, fun hne => ?_, fun x0 x1 x2 rest last e w' hw he => ?_,
    (cHeapRobust_proven σ α lt false w item "list").1.1,
    (cHeapRobust_proven σ α lt false w item "list").1.2.1⟩
  · -- honest comparison: the C functions compute what the Python twins compute
    subst hr
    have hinv := heapOpsKeepInvariant_proven σ α r false w item hsw (by rw [heapOrd_false]; exact hh)
    have htw := heapTwinsAgree_proven σ α (fun a b s => (.ok (r a b), s)) false w item "list"
    refine ⟨?_, fun hne => ?_⟩
    · obtain ⟨h', e, h1, h2⟩ := hinv.1
      have hrel := htw.1
      change Rel ((prioPut (pureCmp r) item).run w) ((pyHeappush listSeq (pureCmp r) false item).run w) at hrel
      rw [e] at hrel
      rcases hc : (prioPut (pureCmp r) item).run w with ⟨rc, wc⟩
      rw [hc] at hrel
      cases rc with
      | ok u => obtain ⟨-, rfl⟩ := hrel; exact ⟨h', rfl, h1, h2⟩
      | error x => cases x <;> exact hrel.elim
    · obtain ⟨v, h', e, h1, h2, h3⟩ := hinv.2.1 hne
      have hag := htw.2.1
      change Agree w.heap ((prioGet (pureCmp r)).run w) ((pyHeappop listSeq (pureCmp r) false).run w) at hag
      rw [e] at hag
      rcases hc : (prioGet (pureCmp r)).run w with ⟨rc, wc⟩
      rw [hc] at hag
      cases rc with
      | ok u => obtain ⟨rfl, rfl⟩ := hag; exact ⟨u, h', rfl, h1, h2, h3⟩
      | error x => cases x <;> exact hag.elim
  · rcases w with ⟨st, h⟩
    simp only at h0; subst h0
    exact ⟨rfl, rfl⟩
  · have hn : 0 < w.heap.length := List.length_pos_iff.2 hne
    have hpl : (w.heap.length - 1) / 2 < w.heap.length := by omega
    have hat : PyLean.Accel.at! (w.heap ++ [item]) ((w.heap.length - 1) / 2) =
        PyLean.Accel.at! w.heap ((w.heap.length - 1) / 2) := PyLean.Accel.at!_append_lt _ _ _ hpl
    have hit : PyLean.Accel.at! (w.heap ++ [item]) w.heap.length = item := by
      simp [PyLean.Accel.at!, List.getD_eq_getElem?_getD]
    -- `_put` up to its first comparison
    have hput : (prioPut lt item).run w =
        (do
          let cmp ← cLt lt item (PyLean.Accel.at! w.heap ((w.heap.length - 1) / 2))
          let size' ← cSize
          if w.heap.length + 1 ≠ size' then cRaise sizeChanged
          else if !cmp then pure ()
          else do
            let parent ← cItem ((w.heap.length - 1) >>> 1)
            let newitem ← cItem w.heap.length
            cStore ((w.heap.length - 1) >>> 1) newitem
            cStore w.heap.length parent
            cSiftdownLoop false lt 0 (w.heap.length + 1) w.heap.length newitem ((w.heap.length - 1) >>> 1)
          : CM σ α Unit).run { w with heap := w.heap ++ [item] } := by
      simp only [prioPut, cHeappush, cChecked, ite_true]
      rw [Eff.run_bind_ok (cAppend_run _ _), Eff.run_bind_ok (cSize_run _)]
      simp only [cSiftdown]
      rw [Eff.run_bind_ok (cSize_run _)]
      simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel]
      rw [if_neg (by omega), Eff.run_bind_ok (cItem_run (by simp))]
      simp only [List.length_append, List.length_singleton]
      rw [hit]
      show (cSiftdownLoop false lt 0 (w.heap.length + 1) (w.heap.length + 1) item w.heap.length).run _ = _
      rw [cSiftdownLoop, if_pos hn, Eff.run_bind_ok (cItem_run (by simp; rw [shr1']; omega))]
      simp only [cLtOrd, Bool.false_eq_true, ite_false, shr1']
      rw [hat]
    refine ⟨fun e w' he => ?_, fun b w' hb hlen => ?_, fun w' hb hlen => ?_⟩
    · rw [hput, Eff.run_bind, cLt_run, he]
    · rw [hput, Eff.run_bind, cLt_run, hb]
      dsimp only
      rw [Eff.run_bind_ok (cSize_run _), if_pos (by simp at hlen ⊢ <;> omega)]
      rfl
    · rw [hput, Eff.run_bind, cLt_run, hb]
      dsimp only
      rw [Eff.run_bind_ok (cSize_run _), if_neg (by simp at hlen ⊢ <;> omega)]
      rfl
  · have hlen : w.heap.length = rest.length + 4 := by rw [hw]; simp <;> omega
    simp only [prioGet, cHeappop, cChecked, ite_true, cHeappopInternal]
    rw [Eff.run_bind_ok (cSize_run _), if_neg (by omega),
      Eff.run_bind_ok (cItem_run (show w.heap.length - 1 < w.heap.length by omega)),
      Eff.run_bind_ok (cDelTail_run _ _)]
    have htake : w.heap.take (w.heap.length - 1) = x0 :: x1 :: x2 :: rest := by
      rw [hw]; simp
    have hlast : PyLean.Accel.at! w.heap (w.heap.length - 1) = last := by
      rw [hw]; simp [PyLean.Accel.at!, List.getD_eq_getElem?_getD]
    rw [htake, hlast, if_neg (by omega),
      Eff.run_bind_ok (cItem_run (show 0 < (x0 :: x1 :: x2 :: rest).length by simp)),
      Eff.run_bind_ok (cStore_run (show 0 < (x0 :: x1 :: x2 :: rest).length by simp))]
    simp only [List.set_cons_zero]
    rw [Eff.run_bind, cSiftup]
    rw [Eff.run_bind_ok (cSize_run _), if_neg (by simp)]
    simp only [List.length_cons]
    rw [show rest.length + 1 + 1 + 1 + 1 = (rest.length + 1 + 1 + 1) + 1 by omega, cSiftupLoop,
      if_pos (by rw [shr1']; omega), Eff.run_bind, cChild, if_pos (by omega)]
    have h1 : (cItem 1 : CM σ α α).run ⟨w.st, last :: x1 :: x2 :: rest⟩ =
        (.ok x1, ⟨w.st, last :: x1 :: x2 :: rest⟩) := by
      rw [cItem_run (by simp)]; rfl
    have h2 : (cItem 2 : CM σ α α).run ⟨w.st, last :: x1 :: x2 :: rest⟩ =
        (.ok x2, ⟨w.st, last :: x1 :: x2 :: rest⟩) := by
      rw [cItem_run (by simp)]; rfl
    simp only [Bool.false_eq_true, ite_false, Nat.mul_zero, Nat.zero_add, Eff.run_bind, h1, h2,
      cLt_run, he]

/-! ## `Queue` and `LifoQueue` -/

theorem qWakeupLoop_gen : ∀ (L : List Nat) (w : World),
    (qWakeupLoop L w).1.queues = w.queues ∧ ∃ R, (qWakeupLoop L w).2 = .ok R
  | [], _ => ⟨rfl, _, rfl⟩
  | f :: fs, w => by
    unfold qWakeupLoop
    rw [M.bind_run, getFut_run]; dsimp only
    by_cases hp : (w.fut f).st = .pending
    · have hnd : (!(w.fut f).done) = true := by simp [hp]
      rw [if_pos hnd, M.bind_run, futSetResult_resolve f .none w hp]
      exact ⟨rfl, fs, rfl⟩
    · have hnd : ¬ (!(w.fut f).done) = true := by simp [hp]
      rw [if_neg hnd]
      exact qWakeupLoop_gen fs w

theorem qWakeupGetters_items (q : Nat) (w : World) (hl : q < w.queues.length) :
    (qWakeupGetters q w).2 = .ok () ∧ ((qWakeupGetters q w).1.queue q).items = (w.queue q).items ∧
    ((qWakeupGetters q w).1.queue q).kind = (w.queue q).kind := by
  obtain ⟨h1, R, h2⟩ := qWakeupLoop_gen (w.queue q).getters w
  simp only [qWakeupGetters, M.bind_run, getQ_run]
  rcases e : qWakeupLoop (w.queue q).getters w with ⟨w1, r⟩
  rw [e] at h1 h2; simp only at h1 h2; subst h2
  have hq : w1.queue q = w.queue q := by simp [World.queue, h1]
  simp only [getQ_run, setQ_run']
  refine ⟨by first | rfl | trivial, ?_, ?_⟩ <;> rw [setQW_queue _ _ (by rw [h1]; exact hl), hq]

theorem qWakeupPutters_items (q : Nat) (w : World) (hl : q < w.queues.length) :
    (qWakeupPutters q w).2 = .ok () ∧ ((qWakeupPutters q w).1.queue q).items = (w.queue q).items ∧
    ((qWakeupPutters q w).1.queue q).kind = (w.queue q).kind := by
  obtain ⟨h1, R, h2⟩ := qWakeupLoop_gen (w.queue q).putters w
  simp only [qWakeupPutters, M.bind_run, getQ_run]
  rcases e : qWakeupLoop (w.queue q).putters w with ⟨w1, r⟩
  rw [e] at h1 h2; simp only at h1 h2; subst h2
  have hq : w1.queue q = w.queue q := by simp [World.queue, h1]
  simp only [getQ_run, setQ_run']
  refine ⟨by first | rfl | trivial, ?_, ?_⟩ <;> rw [setQW_queue _ _ (by rw [h1]; exact hl), hq]

theorem qWakeupGetters_len (q : Nat) (w : World) : (qWakeupGetters q w).1.queues.length = w.queues.length := by
  obtain ⟨h1, R, h2⟩ := qWakeupLoop_gen (w.queue q).getters w
  simp only [qWakeupGetters, M.bind_run, getQ_run]
  rcases e : qWakeupLoop (w.queue q).getters w with ⟨w1, r⟩
  rw [e] at h1 h2; simp only at h1 h2; subst h2
  simp only [getQ_run, setQ_run', setQW_len, h1]

theorem wakeG_setQW (q : Nat) (w : World) (hl : q < w.queues.length) (Y : QSt) :
    (qWakeupGetters q (setQW w q Y)).2 = .ok () ∧
    ((qWakeupGetters q (setQW w q Y)).1.queue q).items = Y.items ∧
    ((qWakeupGetters q (setQW w q Y)).1.queue q).kind = Y.kind ∧
    (qWakeupGetters q (setQW w q Y)).1.queues.length = w.queues.length := by
  have hl1 : q < (setQW w q Y).queues.length := by rw [setQW_len]; exact hl
  obtain ⟨a, b, c⟩ := qWakeupGetters_items q _ hl1
  refine ⟨a, ?_, ?_, ?_⟩
  · rw [b, setQW_queue _ _ hl]
  · rw [c, setQW_queue _ _ hl]
  · rw [qWakeupGetters_len, setQW_len]

/-- `put_nowait` on a queue that is open and not full: it succeeds and `_queue` becomes what
`_put` leaves. -/
theorem qPutNowait_items (q : Nat) (i : Int) (w : World) (hl : q < w.queues.length)
    (hs : (w.queue q).isShutdown = false) (hf : (w.queue q).full = false) :
    (qPutNowait q i w).2 = .ok () ∧ ((qPutNowait q i w).1.queue q).items = (qPutRaw (w.queue q) i).items ∧
    (qPutNowait q i w).1.queues.length = w.queues.length ∧
    ((qPutNowait q i w).1.queue q).kind = (w.queue q).kind := by
  simp only [qPutNowait, M.bind_run, getQ_run, hs, hf, Bool.false_eq_true, ite_false, setQ_run']
  rw [evClearQ_run]; dsimp only
  rw [setQW_queue _ _ hl, setQW_setQW]
  refine ⟨(wakeG_setQW q w hl _).1, (wakeG_setQW q w hl _).2.1.trans ?_,
    (wakeG_setQW q w hl _).2.2.2, (wakeG_setQW q w hl _).2.2.1.trans ?_⟩
  · rfl
  · unfold qPutRaw; split <;> rfl

/-- `get_nowait` on a non-empty queue: it returns what `_get` returns and `_queue` becomes what
`_get` leaves. -/
theorem qGetNowait_items (q : Nat) (w : World) (hl : q < w.queues.length) (hn : (w.queue q).items ≠ []) :
    (qGetNowait q w).2 = .ok (qGetRaw (w.queue q)).2 ∧
    ((qGetNowait q w).1.queue q).items = (qGetRaw (w.queue q)).1.items := by
  have he : (w.queue q).items.isEmpty = false := by simpa using hn
  simp only [qGetNowait, M.bind_run, getQ_run, he, Bool.false_eq_true, ite_false, setQ_run']
  obtain ⟨a, b, -⟩ := qWakeupPutters_items q (setQW w q (qGetRaw (w.queue q)).1) (by rw [setQW_len]; exact hl)
  rcases e : qWakeupPutters q (setQW w q (qGetRaw (w.queue q)).1) with ⟨w2, r⟩
  rw [e] at a b; simp only at a b; subst a
  refine ⟨rfl, ?_⟩
  show (w2.queue q).items = _
  rw [b, setQW_queue _ _ hl]

/-- **`Queue._put`, `Queue._get`, `LifoQueue._put`, `LifoQueue._get`** (`queues.py:63-67`,
`:305-309`; `LifoQueue` "retrieves most recently added entries first", `:300`). For every item
type: both `_put`s append the item at the right end; `Queue._get` pops the leftmost item and
raises `IndexError('pop from an empty deque')` on an empty deque; `LifoQueue._get` pops the
rightmost item and raises `IndexError('pop from empty list')` on an empty list. The event-loop
world's `_put` and `_get` (`qPutRaw`, `qGetRaw`) are these for the two classes. Through the
public methods, on an open queue that is not full: `put_nowait(i)` appends `i`; then
`get_nowait()` on a `LifoQueue` returns `i` and restores the items, and on a `Queue` holding
`y, *ys` returns `y` and leaves `ys + [i]`. -/
def QueueFifoLifoSpec : Prop :=
  (∀ (α : Type) (xs : List α) (x : α),
    fifoPut xs x = xs ++ [x] ∧ lifoPut xs x = xs ++ [x] ∧
    fifoGet ([] : List α) = .error (indexErr "pop from an empty deque") ∧
    fifoGet (x :: xs) = .ok (x, xs) ∧
    lifoGet ([] : List α) = .error (indexErr "pop from empty list") ∧
    lifoGet (xs ++ [x]) = .ok (x, xs)) ∧
  (∀ (x : QSt) (i : Int), x.kind = .fifo → qPutRaw x i = { x with items := fifoPut x.items i }) ∧
  (∀ (x : QSt) (i : Int), x.kind = .lifo → qPutRaw x i = { x with items := lifoPut x.items i }) ∧
  (∀ (x : QSt) (y : Int) ys, x.kind = .fifo → x.items = y :: ys →
    fifoGet x.items = .ok (y, ys) ∧ qGetRaw x = ({ x with items := ys }, y)) ∧
  (∀ (x : QSt) ys (y : Int), x.kind = .lifo → x.items = ys ++ [y] →
    lifoGet x.items = .ok (y, ys) ∧ qGetRaw x = ({ x with items := ys }, y)) ∧
  ∀ (W : World) (q : Nat) (i : Int), q < W.queues.length → (W.queue q).isShutdown = false →
    (W.queue q).full = false → (W.queue q).kind ≠ .prio →
    (qPutNowait q i W).2 = .ok () ∧ ((qPutNowait q i W).1.queue q).items = (W.queue q).items ++ [i] ∧
    ((W.queue q).kind = .lifo →
      (qGetNowait q (qPutNowait q i W).1).2 = .ok i ∧
      ((qGetNowait q (qPutNowait q i W).1).1.queue q).items = (W.queue q).items) ∧
    (∀ y ys, (W.queue q).kind = .fifo → (W.queue q).items = y :: ys →
      (qGetNowait q (qPutNowait q i W).1).2 = .ok y ∧
      ((qGetNowait q (qPutNowait q i W).1).1.queue q).items = ys ++ [i])

theorem lifoGet_snoc {α : Type} (xs : List α) (x : α) : lifoGet (xs ++ [x]) = .ok (x, xs) := by
  unfold lifoGet
  split
  · rename_i h; simp at h
  · rename_i n h
    have hn : n = xs.length := by simp at h; omega
    subst hn
    simp

theorem queueFifoLifo_proven : QueueFifoLifoSpec := by
  refine ⟨fun α xs x => ⟨rfl, rfl, rfl, rfl, rfl, lifoGet_snoc xs x⟩,
    fun x i hk => ?_, fun x i hk => ?_, fun x y ys hk hi => ?_, fun x ys y hk hi => ?_,
    fun W q i hl hs hf hk => ?_⟩
  · simp [qPutRaw, hk, fifoPut]
  · simp [qPutRaw, hk, lifoPut]
  · refine ⟨by rw [hi]; rfl, ?_⟩
    simp [qGetRaw, hk, hi]
  · refine ⟨by rw [hi]; exact lifoGet_snoc ys y, ?_⟩
    simp [qGetRaw, hk, hi]
  · have hraw : (qPutRaw (W.queue q) i).items = (W.queue q).items ++ [i] := by
      unfold qPutRaw; split
      · rename_i h; exact absurd h hk
      · rfl
    obtain ⟨p1, p2, p3, hkind⟩ := qPutNowait_items q i W hl hs hf
    rw [hraw] at p2
    have hl1 : q < (qPutNowait q i W).1.queues.length := by rw [p3]; exact hl
    have hne : ((qPutNowait q i W).1.queue q).items ≠ [] := by rw [p2]; simp
    obtain ⟨g1, g2⟩ := qGetNowait_items q _ hl1 hne
    refine ⟨p1, p2, fun hl' => ?_, fun y ys hf' hy => ?_⟩
    · rw [g1, g2]
      unfold qGetRaw
      rw [hkind, hl', p2]
      simp
    · rw [g1, g2]
      unfold qGetRaw
      rw [hkind, hf', p2, hy]
      simp

end PyLean.AsyncioLocks
