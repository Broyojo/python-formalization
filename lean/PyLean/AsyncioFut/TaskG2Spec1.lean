import PyLean.AsyncioFut.TaskSpec2
import PyLean.AsyncioFut.TaskG2Diff

/-!
# `tasks.py` group 2, synchronous functions: whole bodies

`_release_waiter`, `_GatheringFuture.__init__`, `_GatheringFuture.cancel`, `_discard_awaited_by`
and `ensure_future` (`TaskG2Model.lean`), in the style of `TaskSpec1.lean`: for every `Ops`
(every receiver class, override, raising or re-entrant user code) the exact sequence of calls and
how each outcome is used; then, for the difftest's classes (`opsG`), results and new worlds in
primitive terms for the cases that tell the body from plausible wrong ones.
-/

set_option linter.unusedSimpArgs false

namespace PyLean.AsyncioFut.H

@[simp] theorem opsG_meth (n : Nat) : (opsG (n + 1)).meth = methG (opsG n) := rfl
@[simp] theorem opsG_callF (n : Nat) : (opsG (n + 1)).callF = callF0 (opsG n) := rfl
@[simp] theorem opsG_truth (n : Nat) : (opsG n).truth = truth0 := by cases n <;> rfl
@[simp] theorem opsG_getA (n : Nat) : (opsG n).getA = getA0 := by cases n <;> rfl
@[simp] theorem opsG_setA (n : Nat) : (opsG n).setA = setAT := by cases n <;> rfl
@[simp] theorem opsG_iterL (n : Nat) : (opsG (n + 1)).iterL = iterG := rfl
@[simp] theorem opsG_gel (n : Nat) : (opsG n).getEventLoop = gel0 := by cases n <;> rfl

@[simp] theorem getGF_run (i : Nat) (w : CW) : getGF i w = (w, .ok (w.gf i)) := rfl

/-- The world with `_GatheringFuture` attributes `g` for object `i`. -/
def CW.setGF (w : CW) (i : Nat) (g : GF) : CW := { w with gf := upd w.gf i g }

@[simp] theorem modGF_run (i : Nat) (g : GF → GF) (w : CW) :
    modGF i g w = (w.setGF i (g (w.gf i)), .ok ()) := rfl
@[simp] theorem setGF_gf_same (w : CW) (i : Nat) (g : GF) : (w.setGF i g).gf i = g := by
  simp [CW.setGF]
@[simp] theorem setGF_setGF (w : CW) (i : Nat) (g h : GF) : (w.setGF i g).setGF i h = w.setGF i h := by
  simp only [CW.setGF, upd_upd]
@[simp] theorem setGF_af (w : CW) (i : Nat) (g : GF) : (w.setGF i g).af = w.af := rfl
@[simp] theorem setGF_tk (w : CW) (i : Nat) (g : GF) : (w.setGF i g).tk = w.tk := rfl
@[simp] theorem setGF_cbl (w : CW) (i : Nat) (g : GF) : (w.setGF i g).cbl = w.cbl := rfl
@[simp] theorem setGF_lists (w : CW) (i : Nat) (g : GF) : (w.setGF i g).lists = w.lists := rfl
@[simp] theorem setAF_gf (w : CW) (i : Nat) (x : AF) : (w.setAF i x).gf = w.gf := rfl
@[simp] theorem setAF_lists (w : CW) (i : Nat) (x : AF) : (w.setAF i x).lists = w.lists := rfl

/-- `methG` sends everything but a `_GatheringFuture`'s `cancel` and a coroutine's `close` to
`methT`. -/
theorem methG_plain (P : Ops) (w : CW) (i : Nat) (m : Meth) (args : List V) (hg : (w.gf i).isGF = false) :
    methG P (.afut i) m args w = methT P (.afut i) m args w := by
  unfold methG
  simp only [H.M.bind_run, getW_run]
  rcases m <;> (try rfl) <;> rcases args with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> simp [hg]

@[simp] theorem methG_done (P : Ops) (w : CW) (i : Nat) :
    methG P (.afut i) .done [] w = (w, .ok (.bool ((w.af i).st ≠ .pending))) := by
  by_cases ht : (w.tk i).isTask = true <;>
    simp [methG, methT, ht, meth0, afDone, run_bind, bindR, getW_run, getAF_run, H.M.pure_run]

/-- `x.done()` on any object of the future table, through `opsG`. -/
theorem gD_done (k : Nat) (w : CW) (i : Nat) :
    (opsG (k + 1)).meth (.afut i) .done [] w = (w, .ok (.bool ((w.af i).st ≠ .pending))) := by
  simp

theorem gD_cancel (k : Nat) (w : CW) (i : Nat) (m : V) (hg : (w.gf i).isGF = false)
    (ht : (w.tk i).isTask = false) :
    (opsG (k + 1)).meth (.afut i) .cancel [m] w = afCancel (opsG k) i m w := by
  rw [opsG_meth, methG_plain _ _ _ _ _ hg]
  simp [methT, ht, meth0, H.M.bind_run, getW_run]

theorem gD_setResult (k : Nat) (w : CW) (i : Nat) (v : V) (hg : (w.gf i).isGF = false)
    (ht : (w.tk i).isTask = false) :
    (opsG (k + 1)).meth (.afut i) .setResult [v] w = afSetResult (opsG k) i v w := by
  rw [opsG_meth, methG_plain _ _ _ _ _ hg]
  simp [methT, ht, meth0, H.M.bind_run, getW_run]

theorem gD_setResult_task (k : Nat) (w : CW) (i : Nat) (v : V) (hg : (w.gf i).isGF = false)
    (ht : (w.tk i).isTask = true) :
    (opsG (k + 1)).meth (.afut i) .setResult [v] w =
      raisedNew w .runtime [.str "Task does not support set_result operation"] := by
  rw [opsG_meth, methG_plain _ _ _ _ _ hg]
  simp [methT, ht, H.M.bind_run, getW_run, taskSetResult]

theorem truth0_bool (b : Bool) (w : CW) : truth0 (.bool b) w = (w, .ok b) := rfl

/-- `Future.__schedule_callbacks` with no callbacks, through `opsG`. -/
theorem schedG_empty (n : Nat) (w : CW) (i r : Nat) (hg : (w.gf i).isGF = false)
    (hc : (w.af i).cbs = some r) (hr : w.cbl r = []) :
    (opsG (n + 1)).meth (.afut i) .scheduleCallbacks [] w = (w, .ok .none) := by
  rw [opsG_meth, methG_plain _ _ _ _ _ hg]
  simp only [methT, H.M.bind_run, getW_run]
  split <;> simp [meth0, afSchedule, hc, hr, H.M.pure_run, H.M.bind_run]

theorem afSetResultG_quiet (n : Nat) (w : CW) (i r : Nat) (v : V) (hg : (w.gf i).isGF = false)
    (hs : (w.af i).st = .pending) (hc : (w.af i).cbs = some r) (hr : w.cbl r = []) :
    afSetResult (opsG (n + 1)) i v w = (w.setAF i { w.af i with result := v, st := .finished }, .ok .none) := by
  simp only [afSetResult, H.M.bind_run, getAF_run, hs, ne_eq, not_true_eq_false, ↓reduceIte,
    modAF_run, setAF_af_same, setAF_setAF]
  rw [schedG_empty n _ i r (by simpa using hg) (by simpa using hc) (by simpa using hr)]
  rfl

theorem afCancelG_quiet (n : Nat) (w : CW) (i r : Nat) (m : V) (hg : (w.gf i).isGF = false)
    (hs : (w.af i).st = .pending) (hc : (w.af i).cbs = some r) (hr : w.cbl r = []) :
    afCancel (opsG (n + 1)) i m w =
      (w.setAF i { w.af i with logTb := false, st := .cancelled, cancelMsg := m }, .ok (.bool true)) := by
  simp only [afCancel, H.M.bind_run, modAF_run, getAF_run, setAF_af_same, hs, ne_eq,
    not_true_eq_false, ↓reduceIte, setAF_setAF]
  rw [schedG_empty n _ i r (by simpa using hg) (by simpa using hc) (by simpa using hr)]
  rfl

/-! ## `_release_waiter` -/

/-- **`_release_waiter(waiter, *args)`** (`tasks.py:444-446`). For every `Ops`, world, waiter and
extra arguments: `waiter.done()`, then the truth of its result; if true, `None` is returned
with nothing more done; otherwise `waiter.set_result(None)` (whatever it returns is dropped,
whatever it raises propagates) and `None` is returned. The extra arguments are never used.

For the difftest's classes (`opsG`): a pending plain future with no callbacks becomes `FINISHED`
with result `None` (whatever the extra arguments); a done plain future is left as it is (no
`InvalidStateError`); a pending task (`Task.set_result` refuses) propagates the fresh
`RuntimeError('Task does not support set_result operation')`. -/
def ReleaseWaiterG2 : Prop :=
  (∀ (P : Ops) (w : CW) (waiter : V) (args : List V),
    releaseWaiter P waiter args w =
      bindR (P.meth waiter .done [] w) fun d w1 =>
      bindR (P.truth d w1) fun b w2 =>
      if b then (w2, .ok .none)
      else bindR (P.meth waiter .setResult [.none] w2) fun _ w3 => (w3, .ok .none)) ∧
  (∀ (n : Nat) (w : CW) (i r : Nat) (args : List V), (w.gf i).isGF = false →
    (w.tk i).isTask = false → (w.af i).st = .pending → (w.af i).cbs = some r → w.cbl r = [] →
    releaseWaiter (opsG (n + 2)) (.afut i) args w =
      (w.setAF i { w.af i with result := .none, st := .finished }, .ok .none)) ∧
  (∀ (n : Nat) (w : CW) (i : Nat) (args : List V), (w.gf i).isGF = false →
    (w.af i).st ≠ .pending →
    releaseWaiter (opsG (n + 2)) (.afut i) args w = (w, .ok .none)) ∧
  (∀ (n : Nat) (w : CW) (i : Nat) (args : List V), (w.gf i).isGF = false →
    (w.tk i).isTask = true → (w.af i).st = .pending →
    releaseWaiter (opsG (n + 2)) (.afut i) args w =
      raisedNew w .runtime [.str "Task does not support set_result operation"])

theorem releaseWaiterG2_proven : ReleaseWaiterG2 := by
  refine ⟨fun P w waiter args => ?_, fun n w i r args hg ht hs hc hr => ?_,
    fun n w i args hg hs => ?_, fun n w i args hg ht hs => ?_⟩
  · simp only [releaseWaiter, run_bind, run_ite]
    rcases P.meth waiter .done [] w with ⟨w1, e | d⟩
    · rfl
    · simp only [bindR]
      rcases P.truth d w1 with ⟨w2, e | b⟩
      · rfl
      · cases b
        · simp only [bindR, Bool.not_false, ↓reduceIte, run_bind]
          rcases P.meth waiter .setResult [.none] w2 with ⟨w3, e | v⟩ <;> rfl
        · rfl
  · simp only [releaseWaiter, run_bind, run_ite, gD_done, bindR, opsG_truth, truth0_bool, hs,
      ne_eq, not_true_eq_false, decide_false, Bool.not_false, ↓reduceIte]
    rw [gD_setResult _ _ _ _ hg ht, afSetResultG_quiet n w i r .none hg hs hc hr]
    rfl
  · have hd : decide ((w.af i).st ≠ .pending) = true := by simpa using hs
    simp only [releaseWaiter, run_bind, run_ite, gD_done, bindR, opsG_truth, truth0_bool, hd,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rfl
  · simp only [releaseWaiter, run_bind, run_ite, gD_done, bindR, opsG_truth, truth0_bool, hs,
      ne_eq, not_true_eq_false, decide_false, Bool.not_false, ↓reduceIte]
    rw [gD_setResult_task _ _ _ _ hg ht]
    rfl

/-! ## `_GatheringFuture.__init__` -/

/-- **`_GatheringFuture.__init__(children, *, loop)`** (`tasks.py:770-774`). For every `Ops`,
world, object, children and loop: `loop = None` raises a fresh `AssertionError()` and changes
nothing else (`Future.__init__` is not reached, so `events.get_event_loop()` is not called);
otherwise `Future.__init__(loop=loop)` runs (`afInit`, which may raise or run user code through
`loop.get_debug()`; an exception propagates before either attribute is set), and then
`_children` is set to `children` and `_cancel_requested` becomes `False`.

For the difftest's classes (`opsG`): on a fresh object (`_loop` is `None`) with a loop `l`, the
future is bound to `l` with a new empty `_callbacks` list (the next list object) and the two
attributes are set; on an object already initialised (`_loop` not `None`), whatever `children`
and `loop` (not `None`), a fresh `RuntimeError('<class name> object is already initialized')`
is raised and neither attribute changes. -/
def GFInitG2 : Prop :=
  (∀ (P : Ops) (w : CW) (i : Nat) (ch loop : V),
    gfInit P i ch loop w =
      if loop = .none then raisedNew w .assertion []
      else bindR (afInit P i loop w) fun _ w1 =>
        (w1.setGF i { w1.gf i with children := some ch, cancelReq := false }, .ok ())) ∧
  (∀ (n : Nat) (w : CW) (i l : Nat) (ch : V), (w.af i).loop = .none →
    gfInit (opsG (n + 2)) i ch (.loop l) w =
      ((({ w with cbl := upd w.cbl w.ncbl [], ncbl := w.ncbl + 1 } : CW).setAF i
          { w.af i with loop := .loop l, cbs := some w.ncbl }).setGF i
        { w.gf i with children := some ch, cancelReq := false }, .ok ())) ∧
  (∀ (n : Nat) (w : CW) (i : Nat) (ch loop : V), (w.af i).loop ≠ .none → loop ≠ .none →
    gfInit (opsG (n + 2)) i ch loop w =
      raisedNew w .runtime [.str s!"{(w.af i).name} object is already initialized"])

theorem gfInitG2_proven : GFInitG2 := by
  refine ⟨fun P w i ch loop => ?_, fun n w i l ch hl => ?_, fun n w i ch loop hl hn => ?_⟩
  · by_cases h : loop = .none
    · simp [gfInit, h, assertT, run_bind, bindR, raisedNew, raiseNew0_run, H.M.pure_run, H.M.bind_run]
    · rcases ha : afInit P i loop w with ⟨w1, e | u⟩ <;>
        simp [gfInit, h, assertT, run_bind, bindR, ha, H.M.pure_run, CW.setGF, upd_upd]
  · simp [gfInit, assertT, afInit, hl, run_bind, bindR, H.M.pure_run, H.M.bind_run, newCbl, methG, methT, truth0,
      getAF_run, modAF_run, getW_run, CW.setAF, CW.setGF, upd_upd, H.M.bind_run]
  · simp [gfInit, assertT, afInit, hl, hn, run_bind, bindR, H.M.pure_run, H.M.bind_run, getAF_run, raiseNew_run, raisedNew]

/-! ## List loops -/

/-- One step of `for x in <list c>` (`listiter_next`): the element at the iterator's index is read
from the list as it is when the step starts (after every earlier body ran), and the loop ends
at the first index past the list's current end. -/
theorem listLoop_succ {α} (c : Nat) (body : V → α → M α) (i n : Nat) (a : α) (w : CW) :
    listLoop c body i (n + 1) a w =
      match (w.lists c)[i]? with
      | some x => bindR (body x a w) fun a' w' => listLoop c body (i + 1) n a' w'
      | none => (w, .ok a) := by
  rw [listLoop]
  simp only [H.M.bind_run, getW_run]
  cases h : (w.lists c)[i]? <;> rfl

/-! ## `_GatheringFuture.cancel` -/

/-- The body of `_GatheringFuture.cancel`'s loop: `child.cancel(msg=msg)`, its truth; `ret`
becomes true at a true answer and otherwise keeps its value. -/
def gfStep (P : Ops) (msg : V) (child : V) (ret : Bool) : M Bool := fun w =>
  bindR (P.meth child .cancel [msg] w) fun c w1 =>
  bindR (P.truth c w1) fun t w2 => (w2, .ok (t || ret))

/-- **`_GatheringFuture.cancel(msg=None)`** (`tasks.py:776-788`). For every `Ops`, world, object
and message: `self.done()` (through `type(self)`) and its truth; if true, `False` is returned and
nothing more is done; otherwise `_children` is read once (a fresh `AttributeError` when
`__init__` never set it) and walked (a list by the list
iterator, `listLoop_succ`), calling `child.cancel(msg=msg)` and taking its truth for each child
in turn (an exception from either propagates at once, the remaining children untouched and
`_cancel_requested` unchanged); `ret` starts false and becomes true at the first true answer,
never false again; at the end, if `ret`, `_cancel_requested` is set; `ret` is returned.

For the difftest's classes (`opsG`), with a pending `_GatheringFuture` `i` whose `_children` is a
list `c`: children `[j, k]` with `j` a pending plain future (no callbacks) and `k` done return
`True`, cancel `j` with the message, clear `k`'s `_log_traceback` only, and set
`_cancel_requested`; the same children in the other order give the same result (a later `False`
does not undo `ret`, an earlier one does not stop the walk); a done `_GatheringFuture` returns
`False` and touches nothing (not even its children); children that are all done return `False`
and leave `_cancel_requested` as it was. -/
def GFCancelG2 : Prop :=
  (∀ (P : Ops) (w : CW) (i : Nat) (msg : V),
    gfCancel P i msg w =
      bindR (P.meth (.afut i) .done [] w) fun d w1 =>
      bindR (P.truth d w1) fun b w2 =>
      if b then (w2, .ok (.bool false))
      else match (w2.gf i).children with
        | none => raisedNew w2 .attribute [.str s!"'{(w2.af i).name}' object has no attribute '_children'"]
        | some ch => bindR (forEach P ch false (gfStep P msg) w2) fun ret w3 =>
          if ret then (w3.setGF i { w3.gf i with cancelReq := true }, .ok (.bool true))
          else (w3, .ok (.bool false))) ∧
  (∀ (n : Nat) (w : CW) (i c j k r : Nat) (msg : V), (w.gf i).isGF = true → (w.tk i).isTask = false →
    (w.af i).st = .pending → (w.gf i).children = some (.lst c) →
    j ≠ i → k ≠ i → j ≠ k → (w.gf j).isGF = false → (w.gf k).isGF = false →
    (w.tk j).isTask = false → (w.tk k).isTask = false →
    (w.af j).st = .pending → (w.af j).cbs = some r → w.cbl r = [] → (w.af k).st ≠ .pending →
    (w.lists c = [.afut j, .afut k] ∨ w.lists c = [.afut k, .afut j]) →
    gfCancel (opsG (n + 3)) i msg w =
      ((((w.setAF j { w.af j with logTb := false, st := .cancelled, cancelMsg := msg }).setAF k
          { w.af k with logTb := false }).setGF i { w.gf i with cancelReq := true }), .ok (.bool true))) ∧
  (∀ (n : Nat) (w : CW) (i : Nat) (msg : V), (w.gf i).isGF = true → (w.tk i).isTask = false →
    (w.af i).st ≠ .pending →
    gfCancel (opsG (n + 3)) i msg w = (w, .ok (.bool false))) ∧
  (∀ (n : Nat) (w : CW) (i c k : Nat) (msg : V), (w.gf i).isGF = true → (w.tk i).isTask = false →
    (w.af i).st = .pending → (w.gf i).children = some (.lst c) → k ≠ i → (w.gf k).isGF = false →
    (w.tk k).isTask = false → (w.af k).st ≠ .pending → w.lists c = [.afut k] →
    gfCancel (opsG (n + 3)) i msg w = (w.setAF k { w.af k with logTb := false }, .ok (.bool false)))

/-! ## `_discard_awaited_by` -/

/-- **`_discard_awaited_by(children, waiter)`** (`tasks.py:791-793`). For every `Ops`, every
function `disc` that `futures.future_discard_from_awaited_by` may be bound to (the C one with
`_asyncio`, the Python one without), world, children and waiter: `disc(fut, waiter)` for each
child in turn (a list by the list iterator, `listLoop_succ`), its result dropped, an exception
propagating at once; `None` is returned.

With the Python helper and the difftest's classes (`opsG`), children `[j, 5, k]` (two plain
futures whose `_asyncio_awaited_by` sets are distinct, and a non-future) lose `waiter` from both
sets and nothing else changes (the non-future is skipped, not an error); with the C helper
(`discC`) nothing changes for any list shorter than the model's loop bound. -/
def DiscardAwaitedByG2 : Prop :=
  (∀ (P : Ops) (disc : V → V → M V) (w : CW) (ch waiter : V),
    discardAwaitedBy P disc ch waiter w =
      forEach P ch () (fun fut _ w => bindR (disc fut waiter w) fun _ w' => (w', .ok ())) w) ∧
  (∀ (n : Nat) (w : CW) (c j k t s1 s2 : Nat), j ≠ k → s1 ≠ s2 →
    w.lists c = [.afut j, .int 5, .afut k] →
    (w.af j).awaitedBy = .set s1 → (w.af k).awaitedBy = .set s2 →
    discardAwaitedBy (opsG (n + 2)) (discardFromAwaitedBy (opsG (n + 2))) (.lst c) (.afut t) w =
      ({ w with sets := upd (upd w.sets s1 ((w.sets s1).erase (.afut t))) s2
                          ((w.sets s2).erase (.afut t)) }, .ok ())) ∧
  (∀ (P : Ops) (w : CW) (c : Nat) (waiter : V), (w.lists c).length < listFuel →
    discardAwaitedBy P discC (.lst c) waiter w = (w, .ok ()))

/-! ## `ensure_future` -/

/-- The coroutine `ensure_future` hands to `loop.create_task`, whether it closes it on a
`RuntimeError`, and the world after making it: the argument itself, or a new
`_wrap_awaitable(x)` coroutine object. -/
def efCoro (x : V) (w : CW) : V × Bool × CW :=
  if isCoroutine x then (x, true, w) else (.wrapAw x w.nwrap, false, { w with nwrap := w.nwrap + 1 })

/-- **`ensure_future(coro_or_future, *, loop=None)`** (`tasks.py:730-759`). For every `Ops`, world,
argument and loop: `futures.isfuture(x)` (reading `x._asyncio_future_blocking` when its class
declares it); for a future, with `loop` given, `futures._get_loop(x)`, and an object that is not
`loop` (identity, `pyIs`, so an equal but distinct `int` or `str` counts as different) raises a fresh `ValueError` with the source's message; else `x` itself is returned. For a
non-future: a coroutine is used as is (and closed on failure); an awaitable gets a new
`_wrap_awaitable(x)` coroutine (never closed); anything else raises a fresh `TypeError` with the
source's message before any loop is looked up. Then `events.get_event_loop()` if `loop` is
`None`, then `loop.create_task(coro)`, whose result is returned; a `RuntimeError` from it closes
the coroutine (when it is the argument) and is re-raised (an exception from `close()` replaces
it); any other exception propagates untouched.

For the difftest's classes (`opsG`): a plain future with no loop given, or with its own loop,
is returned unchanged with the world untouched; with another loop, `ValueError`; with a loop
argument equal to the future's `int` `_loop` but not the same object, `ValueError`; an `int` gives
`TypeError`; a coroutine `Co(k)` on a closed loop fails with the fresh
`RuntimeError('Event loop is closed')` of `call_soon` and is closed (the only call of `close`);
an awaitable `Aw(k)` on a closed loop fails with that error and nothing is closed. -/
def EnsureFutureG2 : Prop :=
  (∀ (P : Ops) (w : CW) (x loop : V),
    ensureFuture P x loop w =
      bindR (isfuture P x w) fun f w1 =>
      if f then
        (if loop ≠ .none then
          bindR (getLoopH P x w1) fun l w2 =>
          if !pyIs w2 loop l then raisedNew w2 .valueE
            [.str "The future belongs to a different loop than the one specified as the loop argument"]
          else (w2, .ok x)
        else (w1, .ok x))
      else if !isCoroutine x && !isAwaitable x then
        raisedNew w1 .typeE [.str "An asyncio.Future, a coroutine or an awaitable is required"]
      else
        let (coro, sc, w3) := efCoro x w1
        bindR (if loop = .none then P.getEventLoop w3 else (w3, .ok loop)) fun l w4 =>
        match P.meth l (.createTask []) [coro] w4 with
        | (w5, .ok t) => (w5, .ok t)
        | (w5, .error e) =>
          if isRuntimeErr w5 e && sc then bindR (P.meth coro .close [] w5) fun _ w6 => (w6, .error e)
          else (w5, .error e)) ∧
  (∀ (n : Nat) (w : CW) (i : Nat), (w.af i).blocking ≠ .none →
    ensureFuture (opsG (n + 2)) (.afut i) .none w = (w, .ok (.afut i))) ∧
  (∀ (n : Nat) (w : CW) (i l : Nat), (w.gf i).isGF = false → (w.af i).blocking ≠ .none →
    (w.af i).loop = .loop l →
    ensureFuture (opsG (n + 2)) (.afut i) (.loop l) w = (w, .ok (.afut i))) ∧
  (∀ (n : Nat) (w : CW) (i l l' : Nat), (w.gf i).isGF = false → (w.af i).blocking ≠ .none →
    (w.af i).loop = .loop l' → l ≠ l' →
    ensureFuture (opsG (n + 2)) (.afut i) (.loop l) w =
      raisedNew w .valueE
        [.str "The future belongs to a different loop than the one specified as the loop argument"]) ∧
  (∀ (n : Nat) (w : CW) (i : Nat) (z : Int), (w.gf i).isGF = false → (w.af i).blocking ≠ .none →
    (w.af i).loop = .int z → w.isId (.int z) (.int z) = false →
    ensureFuture (opsG (n + 2)) (.afut i) (.int z) w =
      raisedNew w .valueE
        [.str "The future belongs to a different loop than the one specified as the loop argument"]) ∧
  (∀ (n : Nat) (w : CW) (z : Int) (loop : V),
    ensureFuture (opsG (n + 2)) (.int z) loop w =
      raisedNew w .typeE [.str "An asyncio.Future, a coroutine or an awaitable is required"]) ∧
  (∀ (n : Nat) (w : CW) (k l : Nat), (w.lp l).closed = true →
    let r := ensureFuture (opsG (n + 4)) (.coro k) (.loop l) w
    r.2 = .error (.exc w.nex) ∧ r.1.ex w.nex = { cls := .runtime, args := [.str "Event loop is closed"] } ∧
      r.1.closed = w.closed ++ [.coro k]) ∧
  (∀ (n : Nat) (w : CW) (k l : Nat), (w.lp l).closed = true →
    let r := ensureFuture (opsG (n + 4)) (.awt k) (.loop l) w
    r.2 = .error (.exc w.nex) ∧ r.1.ex w.nex = { cls := .runtime, args := [.str "Event loop is closed"] } ∧
      r.1.closed = w.closed)

/-! ## Proofs -/

theorem listFuel_eq : listFuel = 99997 + 1 + 1 + 1 := rfl

theorem gfChild_eq (P : Ops) (msg : V) : gfChild P msg = gfStep P msg := by
  funext child ret w
  simp only [gfChild, gfStep, run_bind]
  rcases P.meth child .cancel [msg] w with ⟨w1, e | c⟩
  · rfl
  · simp only [bindR]
    rcases P.truth c w1 with ⟨w2, e | t⟩
    · rfl
    · cases t <;> rfl

theorem discBody_eq (disc : V → V → M V) (waiter : V) :
    discBody disc waiter = fun fut _ w => bindR (disc fut waiter w) fun _ w' => (w', .ok ()) := by
  funext fut u w
  simp only [discBody, run_bind]
  rfl

theorem gfStep_pending (n : Nat) (w : CW) (j r : Nat) (msg : V) (ret : Bool) (hg : (w.gf j).isGF = false)
    (ht : (w.tk j).isTask = false) (hs : (w.af j).st = .pending) (hc : (w.af j).cbs = some r)
    (hr : w.cbl r = []) :
    gfStep (opsG (n + 3)) msg (.afut j) ret w =
      (w.setAF j { w.af j with logTb := false, st := .cancelled, cancelMsg := msg }, .ok true) := by
  simp only [gfStep]
  rw [gD_cancel _ _ _ _ hg ht, afCancelG_quiet (n + 1) w j r msg hg hs hc hr]
  simp [bindR, truth0_bool]

theorem gfStep_done (n : Nat) (w : CW) (j : Nat) (msg : V) (ret : Bool) (hg : (w.gf j).isGF = false)
    (ht : (w.tk j).isTask = false) (hs : (w.af j).st ≠ .pending) :
    gfStep (opsG (n + 3)) msg (.afut j) ret w = (w.setAF j { w.af j with logTb := false }, .ok ret) := by
  simp only [gfStep]
  rw [gD_cancel _ _ _ _ hg ht]
  simp [afCancel, hs, bindR, truth0_bool, H.M.bind_run, getAF_run, modAF_run, H.M.pure_run]

theorem setAF_comm (w : CW) (k j : Nat) (x y : AF) (h : k ≠ j) :
    (w.setAF k x).setAF j y = (w.setAF j y).setAF k x := by
  simp only [CW.setAF, CW.mk.injEq, and_true, true_and]
  funext m
  by_cases h1 : m = j <;> by_cases h2 : m = k <;> simp_all [upd]

theorem gfCancelG2_proven : GFCancelG2 := by
  refine ⟨fun P w i msg => ?_, fun n w i c j k r msg hgi hti hsi hch hji hki hjk hgj hgk htj htk hsj hcj hrj hsk hl => ?_,
    fun n w i msg hgi hti hsi => ?_, fun n w i c k msg hgi hti hsi hch hki hgk htk hsk hl => ?_⟩
  · rcases h1 : P.meth (.afut i) .done [] w with ⟨w1, e | d⟩
    · simp [gfCancel, run_bind, bindR, h1]
    rcases h2 : P.truth d w1 with ⟨w2, e | b⟩
    · simp [gfCancel, run_bind, bindR, h1, h2]
    cases b
    · rcases hch : (w2.gf i).children with _ | ch
      · simp [gfCancel, run_bind, bindR, h1, h2, hch, attrErr, raiseNew_run, raisedNew, attrMsg, typeName,
          getW_run, H.M.bind_run, String.append_assoc]
      rcases h3 : forEach P ch false (gfStep P msg) w2 with ⟨w3, e | ret⟩
      · simp [gfCancel, run_bind, bindR, h1, h2, gfChild_eq, h3, hch]
      · cases ret <;> simp [gfCancel, run_bind, run_ite, bindR, h1, h2, gfChild_eq, h3, hch, H.M.pure_run, CW.setGF, H.M.bind_run, modGF_run]
    · simp [gfCancel, run_bind, bindR, h1, h2, H.M.pure_run]
  · have hdi : decide ((w.af i).st ≠ .pending) = false := by simp [hsi]
    have hjk' : k ≠ j := Ne.symm hjk
    simp only [gfCancel, run_bind, run_ite, gD_done, bindR, opsG_truth, truth0_bool, hdi,
      Bool.false_eq_true, ↓reduceIte, getGF_run, hch, gfChild_eq, forEach, listFuel_eq]
    rcases hl with hl | hl
    · rw [listLoop_succ]
      simp only [hl, List.getElem?_cons_zero]
      rw [gfStep_pending n w j r msg false hgj htj hsj hcj hrj, bindR, listLoop_succ]
      simp only [setAF_lists, hl, Nat.zero_add, List.getElem?_cons_succ, List.getElem?_cons_zero]
      rw [gfStep_done n _ k msg true (by simpa using hgk) (by simpa using htk)
        (by simpa [setAF_af_other _ _ _ _ hjk] using hsk), bindR, listLoop_succ]
      simp [hl, bindR, setAF_af_other _ _ _ _ hjk, H.M.pure_run, H.M.bind_run, modGF_run, run_bind, CW.setGF, hch]
    · rw [listLoop_succ]
      simp only [hl, List.getElem?_cons_zero]
      rw [gfStep_done n w k msg false hgk htk hsk, bindR, listLoop_succ]
      simp only [setAF_lists, hl, Nat.zero_add, List.getElem?_cons_succ, List.getElem?_cons_zero]
      rw [gfStep_pending n _ j r msg false (by simpa using hgj) (by simpa using htj)
        (by simpa [setAF_af_other _ _ _ _ hjk'] using hsj) (by simpa [setAF_af_other _ _ _ _ hjk'] using hcj)
        (by simpa using hrj), bindR, listLoop_succ]
      rw [setAF_comm w k j _ _ hjk']
      simp [hl, bindR, setAF_af_other _ _ _ _ hjk', H.M.pure_run, H.M.bind_run, modGF_run, run_bind, CW.setGF, hch]
  · have hdi : decide ((w.af i).st ≠ .pending) = true := by simpa using hsi
    simp [gfCancel, run_bind, gD_done, hdi, truth0_bool, bindR, H.M.pure_run]
  · have hdi : decide ((w.af i).st ≠ .pending) = false := by simp [hsi]
    simp only [gfCancel, run_bind, run_ite, gD_done, bindR, opsG_truth, truth0_bool, hdi,
      Bool.false_eq_true, ↓reduceIte, getGF_run, hch, gfChild_eq, forEach, listFuel_eq]
    rw [listLoop_succ]
    simp only [hl, List.getElem?_cons_zero]
    rw [gfStep_done n w k msg false hgk htk hsk, bindR, listLoop_succ]
    simp [hl, bindR, H.M.pure_run, H.M.bind_run]

/-- `listLoop` with a body that changes nothing ends with the world unchanged, given enough steps. -/
theorem listLoop_noop (c : Nat) (body : V → Unit → M Unit) (hb : ∀ x w, body x () w = (w, .ok ())) :
    ∀ (n i : Nat) (w : CW), (w.lists c).length ≤ i + n → listLoop c body i n () w = (w, .ok ()) := by
  intro n
  induction n with
  | zero =>
    intro i w h
    have : (w.lists c)[i]? = none := List.getElem?_eq_none (by omega)
    simp [listLoop, H.M.bind_run, getW_run, this, H.M.pure_run]
  | succ n ih =>
    intro i w h
    rw [listLoop_succ]
    split
    · rename_i x hx
      rw [hb x w]
      simp only [bindR]
      exact ih (i + 1) w (by omega)
    · rfl

theorem discStep_py (n : Nat) (w : CW) (j t s : Nat) (h : (w.af j).awaitedBy = .set s) :
    discBody (discardFromAwaitedBy (opsG (n + 2))) (.afut t) (.afut j) () w =
      ({ w with sets := upd w.sets s ((w.sets s).erase (.afut t)) }, .ok ()) := by
  simp [discBody, discardFromAwaitedBy, isPyFut, getA0, h, H.M.bind_run, run_bind, bindR, getW_run,
    getAF_run, methG, methT, meth0, H.M.pure_run, modW_run]

theorem discStep_nonfut (P : Ops) (w : CW) (t : Nat) (z : Int) :
    discBody (discardFromAwaitedBy P) (.afut t) (.int z) () w = (w, .ok ()) := by
  simp [discBody, discardFromAwaitedBy, isPyFut, run_bind, bindR, H.M.pure_run, H.M.bind_run]

theorem discardAwaitedByG2_proven : DiscardAwaitedByG2 := by
  refine ⟨fun P disc w ch waiter => ?_, fun n w c j k t s1 s2 hjk hs hl h1 h2 => ?_,
    fun P w c waiter hlen => ?_⟩
  · simp only [discardAwaitedBy, discBody_eq]
  · simp only [discardAwaitedBy, forEach, listFuel_eq]
    rw [listLoop_succ]
    simp only [hl, List.getElem?_cons_zero]
    rw [discStep_py n w j t s1 h1, bindR, listLoop_succ]
    simp only [hl, Nat.zero_add, List.getElem?_cons_succ, List.getElem?_cons_zero]
    rw [discStep_nonfut, bindR, listLoop_succ]
    simp only [hl, List.getElem?_cons_succ, List.getElem?_cons_zero]
    rw [discStep_py n _ k t s2 (by simpa using h2), bindR, listLoop_succ]
    have h3 : (w.lists c)[3]? = none := by simp [hl]
    simp only [h3]
    have hs' : s2 ≠ s1 := Ne.symm hs
    simp [upd, hs', H.M.pure_run]
  · simp only [discardAwaitedBy, forEach]
    exact listLoop_noop c _ (fun x w => rfl) listFuel 0 w (by omega)

theorem getLoopH_g (n : Nat) (w : CW) (j l : Nat) (hg : (w.gf j).isGF = false)
    (h : (w.af j).loop = .loop l) :
    getLoopH (opsG (n + 2)) (.afut j) w = (w, .ok (.loop l)) := by
  simp only [getLoopH, H.M.bind_run, capture, opsG_getA, opsG_callF]
  by_cases ht : (w.tk j).isTask = true <;>
    simp [getA0, callF0, methG_plain _ _ _ _ _ hg, methT, meth0, afGetLoop, h, ht, H.M.bind_run,
      getW_run, getAF_run, H.M.pure_run]

theorem getLoopH_gv (n : Nat) (w : CW) (j : Nat) (v : V) (hg : (w.gf j).isGF = false)
    (h : (w.af j).loop = v) (hv : v ≠ .none) :
    getLoopH (opsG (n + 2)) (.afut j) w = (w, .ok v) := by
  simp only [getLoopH, H.M.bind_run, capture, opsG_getA, opsG_callF]
  by_cases ht : (w.tk j).isTask = true <;>
    simp [getA0, callF0, methG_plain _ _ _ _ _ hg, methT, meth0, afGetLoop, h, hv, ht, H.M.bind_run,
      getW_run, getAF_run, H.M.pure_run]

/-- The simp set for `ensure_future`'s generic clause. -/
macro "efs" : tactic => `(tactic| simp_all [ensureFuture, run_bind, run_ite, bindR, efCoro, newWrapAw,
  capture, H.M.bind_run, H.M.pure_run, getW_run, raise_run, raiseNew_run, raisedNew])

theorem ensureFutureG2_proven : EnsureFutureG2 := by
  refine ⟨fun P w x loop => ?_, fun n w i hb => ?_, fun n w i l hg hb hl => ?_,
    fun n w i l l' hg hb hl hne => ?_, fun n w i z hg hb hl hid => ?_, fun n w z loop => ?_, fun n w k l hc => ?_, fun n w k l hc => ?_⟩
  · rcases h1 : isfuture P x w with ⟨w1, e | f⟩
    · efs
    cases f
    · by_cases hc : isCoroutine x = true
      · have hco : efCoro x w1 = (x, true, w1) := by simp [efCoro, hc]
        by_cases hn : loop = .none
        · rcases h4 : P.getEventLoop w1 with ⟨w4, e | l⟩
          · efs
          rcases h5 : P.meth l (.createTask []) [x] w4 with ⟨w5, e | t⟩
          · by_cases hr : isRuntimeErr w5 e = true
            · rcases h6 : P.meth x .close [] w5 with ⟨w6, e' | v⟩ <;> efs
            · efs
          · efs
        · rcases h5 : P.meth loop (.createTask []) [x] w1 with ⟨w5, e | t⟩
          · by_cases hr : isRuntimeErr w5 e = true
            · rcases h6 : P.meth x .close [] w5 with ⟨w6, e' | v⟩ <;> efs
            · efs
          · efs
      · by_cases ha : isAwaitable x = true
        · by_cases hn : loop = .none
          · rcases h4 : P.getEventLoop { w1 with nwrap := w1.nwrap + 1 } with ⟨w4, e | l⟩
            · efs
            rcases h5 : P.meth l (.createTask []) [.wrapAw x w1.nwrap] w4 with ⟨w5, e | t⟩ <;> efs
          · rcases h5 : P.meth loop (.createTask []) [.wrapAw x w1.nwrap] { w1 with nwrap := w1.nwrap + 1 }
              with ⟨w5, e | t⟩ <;> efs
        · efs
    · by_cases hn : loop = .none
      · efs
      · rcases h2 : getLoopH P x w1 with ⟨w2, e | l⟩
        · efs
        · by_cases hl : pyIs w2 loop l = true <;> efs
  · simp [ensureFuture, isfuture, clsHasBlocking, getA0, hb, run_bind, bindR, H.M.pure_run, getAF_run, H.M.bind_run]
  · have hgl := getLoopH_g n w i l hg hl
    simp [ensureFuture, isfuture, clsHasBlocking, getA0, hb, run_bind, bindR, H.M.pure_run, getAF_run,
      H.M.bind_run, hgl, pyIs, hasIdentity]
  · have hgl := getLoopH_g n w i l' hg hl
    have hne' : pyIs w (V.loop l) (V.loop l') = false := by simp [pyIs, hne]
    simp [ensureFuture, isfuture, clsHasBlocking, getA0, hb, run_bind, bindR, H.M.pure_run, getAF_run,
      H.M.bind_run, hgl, hne', raiseNew_run, raisedNew]
  · have hgl := getLoopH_gv n w i (.int z) hg hl (by simp)
    have hne' : pyIs w (V.int z) (V.int z) = false := by simp [pyIs, hasIdentity, hid]
    simp [ensureFuture, isfuture, clsHasBlocking, getA0, hb, run_bind, bindR, H.M.pure_run, getAF_run,
      H.M.bind_run, hgl, hne', raiseNew_run, raisedNew]
  · simp [ensureFuture, isfuture, clsHasBlocking, isCoroutine, isAwaitable, run_bind, bindR, H.M.pure_run,
      H.M.bind_run, raiseNew_run, raisedNew]
  · simp [ensureFuture, isfuture, clsHasBlocking, isCoroutine, isAwaitable, run_bind, bindR, H.M.pure_run,
      H.M.bind_run, capture, methG, methT, newTask, newTaskObj, taskInit, afInit, newCbl, getAF_run,
      modAF_run, modTK_run, getTK_run, getW_run, modW_run, truth0, newCtx, callSoonStep, loopCallSoon,
      getLp, hc, raiseNew_run, raisedNew, isRuntimeErr, raise_run, CW.setAF, CW.setTK, CW.withExc, kwGet]
  · simp [ensureFuture, isfuture, clsHasBlocking, isCoroutine, isAwaitable, newWrapAw, run_bind, bindR,
      H.M.pure_run, H.M.bind_run, capture, methG, methT, newTask, newTaskObj, taskInit, afInit, newCbl,
      getAF_run, modAF_run, modTK_run, getTK_run, getW_run, modW_run, truth0, newCtx, callSoonStep,
      loopCallSoon, getLp, hc, raiseNew_run, raisedNew, isRuntimeErr, raise_run, CW.setAF, CW.setTK,
      CW.withExc, kwGet]

end PyLean.AsyncioFut.H
