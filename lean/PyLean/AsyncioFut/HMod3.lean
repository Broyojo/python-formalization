import PyLean.AsyncioFut.HMod2

/-!
# `_chain_future` (with its nested functions), `wrap_future`, `future_add_to_awaited_by`,
# `future_discard_from_awaited_by` (`futures.py:372-466`)
-/

namespace PyLean.AsyncioFut.H

theorem bindR_assoc {α β γ : Type} (r : CW × Except V α) (k1 : α → CW → CW × Except V β)
    (k2 : β → CW → CW × Except V γ) :
    bindR (bindR r k1) k2 = bindR r (fun a w => bindR (k1 a w) k2) := by
  rcases r with ⟨w, e | a⟩ <;> rfl

theorem bindR_getW {β : Type} (w : CW) (k : CW → CW → CW × Except V β) :
    bindR (getW w) k = k w w := rfl

/-- `base_futures.isfuture` on an object whose class has no `_asyncio_future_blocking`: `False`
without running anything. -/
theorem isfuture_no (P : Ops) (o : V) (w : CW) (h : clsHasBlocking o = false) :
    isfuture P o w = (w, .ok false) := by
  simp [isfuture, h, pure]

/-! ## `_chain_future` -/

/-- **`_chain_future`** (`futures.py:372-413`). For every `Ops` and objects `source`,
`destination`, the steps in order, each exception propagating:
`isfuture(source)` (`base_futures.isfuture`, reading `source._asyncio_future_blocking` when the
class declares it), and if false and `source` is not a `concurrent.futures.Future`, a fresh
`TypeError('A future is required for source argument')`; the same for `destination`; then
`isfuture(source)` again and, if true, `_get_loop(source)` (else `None`); the same for
`destination`; then `destination.add_done_callback(_call_check_cancel)` with the closure over
`(source, source_loop)`, then `source.add_done_callback(_call_set_state)` with the closure over
`(destination, dest_loop)`; `None` is returned.

For a pending `_PyFuture` source bound to loop `l` and a pending `concurrent.futures.Future`
destination (`ops0`): the destination's callbacks gain `_call_check_cancel(source, loop l)`, the
source's gain `(_call_set_state(destination, None), fresh context)`, in that order of calls, and
nothing else changes. -/
def ChainSpec : Prop :=
  (∀ (P : Ops) (w : CW) (src dst : V),
    chainFuture P src dst w =
      bindR (isfuture P src w) fun a w1 =>
      if !a ∧ !isCF src then raisedNew w1 .typeE [.str "A future is required for source argument"]
      else
      bindR (isfuture P dst w1) fun b w2 =>
      if !b ∧ !isCF dst then
        raisedNew w2 .typeE [.str "A future is required for destination argument"]
      else
      bindR (isfuture P src w2) fun a2 w3 =>
      bindR (if a2 then getLoopH P src w3 else (w3, .ok .none)) fun sl w4 =>
      bindR (isfuture P dst w4) fun b2 w5 =>
      bindR (if b2 then getLoopH P dst w5 else (w5, .ok .none)) fun dl w6 =>
      bindR (P.meth dst .addDoneCallback [.checkCancel src sl] w6) fun _ w7 =>
      bindR (P.meth src .addDoneCallback [.callSetState dst dl] w7) fun _ w8 => (w8, .ok .none)) ∧
  (∀ (P : Ops) (w : CW) (src dst : V), clsHasBlocking src = false → isCF src = false →
    chainFuture P src dst w = raisedNew w .typeE [.str "A future is required for source argument"]) ∧
  (∀ (n : Nat) (w : CW) (i j l r : Nat) (cbs : List (V × V)),
    (w.af i).loop = .loop l → (w.af i).blocking = .bool false → (w.af i).st = .pending →
    (w.af i).cbs = some r → w.cbl r = cbs → (w.cf j).st = .pending →
    chainFuture (ops0 (n + 3)) (.afut i) (.cfut j) w =
      ({ w.setCbl r (cbs ++ [(.callSetState (.cfut j) .none, .ctx w.nctx)]) with
          nctx := w.nctx + 1
          cf := upd w.cf j { w.cf j with cbs := (w.cf j).cbs ++ [.checkCancel (.afut i) (.loop l)] } },
       .ok .none))

theorem chainSpec_proven : ChainSpec := by
  refine ⟨fun P w src dst => ?_, fun P w src dst h1 h2 => ?_,
    fun n w i j l r cbs hl hb hp hc hr hcf => ?_⟩
  · simp only [chainFuture, run_bind, run_ite, bindR_ok, bindR_ite, M.pure_run, raiseNew_run,
      bindR_raisedNew]
  · simp [chainFuture, isfuture_no P src w h1, h2, bind, raisedNew]
  · simp [chainFuture, isfuture, clsHasBlocking, getA0, hb, isCF, getLoopH, capture, callF0, meth0,
      afGetLoop, hl, cfAddDoneCallback, getCF, modCF, hcf, afAddDoneCallback, hp, newCtx, hc, hr,
      bind, pure, CW.setAF, CW.setCbl, upd_upd]

/-! ## The nested functions of `_chain_future` -/

/-- **`_set_state`, `_call_check_cancel`, `_call_set_state`** (`futures.py:388-410`), the
closures `_chain_future` registers. For every `Ops`:
* `_set_state(future, other)`: `isfuture(future)` decides between
  `_copy_future_state(other, future)` and `_set_concurrent_future_state(future, other)`;
* `_call_check_cancel(destination)`: `destination.cancelled()` and its truth; if true, with
  `source_loop` `None` or the running loop, `source.cancel()`; otherwise, in the evaluation
  order of `source_loop.call_soon_threadsafe(source.cancel)` (`futures.py:399`): the callee
  `source_loop.call_soon_threadsafe` is looked up, then the argument `source.cancel`, then the
  callee is called with it; `None`;
* `_call_set_state(source)`: if `destination.cancelled()` and `dest_loop` is not `None` and
  `dest_loop.is_closed()` (each truth taken once, short-circuit), return; with `dest_loop`
  `None` or the running loop, `_set_state(destination, source)`; otherwise
  `dest_loop.is_closed()` is asked again and, if false,
  `dest_loop.call_soon_threadsafe(_set_state, destination, source)`; `None`.

For CPython's classes (`ops0`): a cancelled `concurrent.futures.Future` destination with a
`_PyFuture` source on a loop that is not running and is open gets the handle
`source.cancel` appended thread-safely; when both lookups fail (a source whose class has no
`cancel`, on a loop whose class has no `call_soon_threadsafe`), the `AttributeError` for
`call_soon_threadsafe` is the one raised; when only `source.cancel` fails, its `AttributeError`
is raised even on a closed loop (the argument is evaluated before the call that would report
the closed loop); a destination that is not cancelled does nothing;
`_call_set_state` on a pending `_PyFuture` destination whose loop is not running, is open and
has `call_soon_threadsafe` appends the handle `(_set_state, destination, source)` thread-safely, and does nothing for a
cancelled destination on a closed loop. -/
def ClosuresSpec : Prop :=
  (∀ (P : Ops) (w : CW) (f o : V),
    setState P f o w =
      bindR (isfuture P f w) fun a w1 =>
      if a then copyFutureState P o f w1 else setConcurrentFutureState P f o w1) ∧
  (∀ (P : Ops) (w : CW) (src sl dst : V),
    callCheckCancel P src sl dst w =
      bindR (P.meth dst .cancelled [] w) fun c w1 =>
      bindR (P.truth c w1) fun b w2 =>
      if b then
        if sl = .none ∨ sl = w2.running then
          bindR (P.meth src .cancel [] w2) fun _ w3 => (w3, .ok .none)
        else
          bindR (P.getA sl .callSoonThreadsafe w2) fun cst w3 =>
          bindR (P.getA src .cancel w3) fun m w4 =>
          bindR (P.callF cst [m] w4) fun _ w5 => (w5, .ok .none)
      else (w2, .ok .none)) ∧
  (∀ (P : Ops) (w : CW) (dst dl src : V),
    callSetState P dst dl src w =
      bindR (P.meth dst .cancelled [] w) fun c w1 =>
      bindR (P.truth c w1) fun bc w2 =>
      bindR (if bc then
          (if dl ≠ .none then bindR (P.meth dl .isClosed [] w2) fun x w3 => P.truth x w3
           else (w2, .ok false))
        else (w2, .ok false)) fun stop w4 =>
      if stop then (w4, .ok .none)
      else if dl = .none ∨ dl = w4.running then
        bindR (setState P dst src w4) fun _ w5 => (w5, .ok .none)
      else
        bindR (P.meth dl .isClosed [] w4) fun x w5 =>
        bindR (P.truth x w5) fun bx w6 =>
        if bx then (w6, .ok .none)
        else bindR (P.meth dl .callSoonThreadsafe [.setStateFn, dst, src] w6) fun _ w7 =>
          (w7, .ok .none)) ∧
  (∀ (n : Nat) (w : CW) (i j l : Nat),
    ((w.cf j).st = .cancelled ∨ (w.cf j).st = .notified) → w.running ≠ .loop l →
    (w.lp l).closed = false → (w.lp l).noCst = false →
    callCheckCancel (ops0 (n + 2)) (.afut i) (.loop l) (.cfut j) w =
      ({ w with lp := upd w.lp l { w.lp l with ready := (w.lp l).ready ++
          [{ fn := .bound (.afut i) .cancel, args := [], ctx := .none, ts := true }] } }, .ok .none)) ∧
  (∀ (n : Nat) (w : CW) (k j l : Nat),
    ((w.cf j).st = .cancelled ∨ (w.cf j).st = .notified) → w.running ≠ .loop l →
    (w.lp l).noCst = true →
    callCheckCancel (ops0 (n + 2)) (.duck k) (.loop l) (.cfut j) w =
      raisedNew w .attribute [.str (attrMsg "HLoop" "call_soon_threadsafe")]) ∧
  (∀ (n : Nat) (w : CW) (k j l : Nat),
    ((w.cf j).st = .cancelled ∨ (w.cf j).st = .notified) → w.running ≠ .loop l →
    (w.lp l).noCst = false →
    callCheckCancel (ops0 (n + 2)) (.duck k) (.loop l) (.cfut j) w =
      raisedNew w .attribute [.str (attrMsg "Duck" "cancel")]) ∧
  (∀ (n : Nat) (w : CW) (src sl : V) (j : Nat),
    ((w.cf j).st = .pending ∨ (w.cf j).st = .running ∨ (w.cf j).st = .finished) →
    callCheckCancel (ops0 (n + 1)) src sl (.cfut j) w = (w, .ok .none)) ∧
  (∀ (n : Nat) (w : CW) (i l : Nat) (src : V),
    (w.af i).st = .pending → w.running ≠ .loop l → (w.lp l).closed = false → (w.lp l).noCst = false →
    callSetState (ops0 (n + 1)) (.afut i) (.loop l) src w =
      ({ w with lp := upd w.lp l { w.lp l with ready := (w.lp l).ready ++
          [{ fn := .setStateFn, args := [.afut i, src], ctx := .none, ts := true }] } }, .ok .none)) ∧
  (∀ (n : Nat) (w : CW) (i l : Nat) (src : V),
    (w.af i).st = .cancelled → (w.lp l).closed = true →
    callSetState (ops0 (n + 1)) (.afut i) (.loop l) src w = (w, .ok .none))

theorem closuresSpec_proven : ClosuresSpec := by
  refine ⟨fun P w f o => ?_, fun P w src sl dst => ?_, fun P w dst dl src => ?_,
    fun n w i j l hc hr ho hn => ?_, fun n w k j l hc hr hn => ?_, fun n w k j l hc hr hn => ?_,
    fun n w src sl j hc => ?_, fun n w i l src hp hr ho hn => ?_,
    fun n w i l src hc hcl => ?_⟩
  · simp only [setState, run_bind, run_ite, bindR_ok, bindR_ite]
  · simp only [callCheckCancel, run_bind, run_ite, bindR_ok, bindR_ite, M.pure_run, bindR_getW,
      getW_run]
  · simp only [callSetState, run_bind, run_ite, bindR_ok, bindR_ite, M.pure_run, bindR_getW,
      getW_run, bindR_assoc, Bool.false_eq_true, ↓reduceIte]
  · have hne : ¬ (V.loop l = w.running) := fun h => hr h.symm
    rcases hc with hc | hc <;>
      simp [callCheckCancel, meth0, getCF, hc, truth0, hne, getA0, loopCallSoon, getLp, ho, hn,
        modLp, callF0, bind, pure, run_ite]
  · have hne : ¬ (V.loop l = w.running) := fun h => hr h.symm
    rcases hc with hc | hc <;>
      simp [callCheckCancel, meth0, getCF, hc, truth0, hne, getA0, getLp, hn, attrErr, typeName,
        raisedNew, bind, pure, run_ite]
  · have hne : ¬ (V.loop l = w.running) := fun h => hr h.symm
    rcases hc with hc | hc <;>
      simp [callCheckCancel, meth0, getCF, hc, truth0, hne, getA0, getLp, hn, attrErr, typeName,
        Attr.pyName, raisedNew, bind, pure, run_ite]
  · rcases hc with hc | hc | hc <;> simp [callCheckCancel, meth0, getCF, hc, truth0, bind, pure]
  · have hne : ¬ (V.loop l = w.running) := fun h => hr h.symm
    simp [callSetState, meth0, afCancelled, hp, truth0, hne, getLp, ho, hn, loopCallSoon, modLp,
      bind, pure, run_ite]
  · simp [callSetState, meth0, afCancelled, hc, truth0, getLp, hcl, bind, pure, run_ite]

/-! ## `wrap_future` -/

/-- **`wrap_future`** (`futures.py:416-426`). For every `Ops`, object `future` and `loop`:
`isfuture(future)` first (true: `future` itself is returned, nothing else runs); otherwise an
object that is not a `concurrent.futures.Future` fails the `assert`, whose message embeds
`repr(future)` (computed only then; its exception propagates); otherwise the loop is
`events.get_event_loop()` when `loop` is `None`, `loop.create_future()` makes the new future,
`_chain_future(future, new_future)` runs (its exception propagates), and the new future is
returned. For CPython's classes (`ops0`): an asyncio future is returned as is; a pending
`concurrent.futures.Future` with loop `l` gives a fresh `_PyFuture` on `l` whose callbacks hold
`_call_check_cancel(future, None)` and whose source's callbacks gain
`_call_set_state(new_future, loop l)`; an `int` fails the assertion with its `repr`, or,
beyond the int/str digit limit, raises the `ValueError` of that `repr`. -/
def WrapSpec : Prop :=
  (∀ (P : Ops) (w : CW) (fut lp : V),
    wrapFuture P fut lp w =
      bindR (isfuture P fut w) fun a w1 =>
      if a then (w1, .ok fut)
      else if !isCF fut then
        bindR (P.repr fut w1) fun r w2 =>
        raisedNew w2 .assertion [.str s!"concurrent.futures.Future is expected, got {r}"]
      else
        bindR (if lp = .none then P.getEventLoop w1 else (w1, .ok lp)) fun loop w2 =>
        bindR (P.meth loop .createFuture [] w2) fun nf w3 =>
        bindR (chainFuture P fut nf w3) fun _ w4 => (w4, .ok nf)) ∧
  (∀ (n : Nat) (w : CW) (i : Nat) (lp : V), (w.af i).blocking = .bool false →
    wrapFuture (ops0 n) (.afut i) lp w = (w, .ok (.afut i))) ∧
  (∀ (n : Nat) (w : CW) (k : Int) (lp : V),
    wrapFuture (ops0 (n + 1)) (.int k) lp w =
      if intReprRaises w.maxStrDigits k then raisedNew w .valueE [.str (intLimitMsg w.maxStrDigits)]
      else raisedNew w .assertion [.str s!"concurrent.futures.Future is expected, got {toString k}"]) ∧
  (∀ (n : Nat) (w : CW) (j l : Nat), (w.cf j).st = .pending →
    wrapFuture (ops0 (n + 3)) (.cfut j) (.loop l) w =
      ({ w with
          af := upd w.af w.naf { loop := .loop l, cbs := some w.ncbl }
          naf := w.naf + 1
          cbl := upd w.cbl w.ncbl [(.checkCancel (.cfut j) .none, .ctx w.nctx)]
          ncbl := w.ncbl + 1
          nctx := w.nctx + 1
          cf := upd w.cf j { w.cf j with cbs := (w.cf j).cbs ++ [.callSetState (.afut w.naf) (.loop l)] } },
       .ok (.afut w.naf)))

theorem wrapSpec_proven : WrapSpec := by
  refine ⟨fun P w fut lp => ?_, fun n w i lp hb => ?_, fun n w k lp => ?_, fun n w j l hp => ?_⟩
  · simp only [wrapFuture, run_bind, run_ite, bindR_ok, bindR_ite, M.pure_run, raiseNew_run,
      bindR_raisedNew]
  · simp [wrapFuture, isfuture, clsHasBlocking, getA0, hb, bind, pure]
  · by_cases h : intReprRaises w.maxStrDigits k = true <;>
      simp [wrapFuture, isfuture, clsHasBlocking, isCF, repr0, h, bind, pure, raisedNew]
  · simp [wrapFuture, isfuture, clsHasBlocking, isCF, meth0, createFuture0, chainFuture, getA0,
      getLoopH, capture, callF0, afGetLoop, afAddDoneCallback, newCtx, cfAddDoneCallback, getCF,
      modCF, hp, bind, pure, CW.setAF, CW.setCbl, upd_upd]

/-! ## `future_add_to_awaited_by`, `future_discard_from_awaited_by` -/

/-- **`future_add_to_awaited_by`** (`futures.py:429-454`, the pure-Python function kept as
`_py_future_add_to_awaited_by`, `:469`). For every `Ops` and objects `fut`, `waiter`: unless both
are `_PyFuture` instances nothing happens and `None` is returned; otherwise
`fut._Future__asyncio_awaited_by` is read; if it is `None`, a new `set()` is stored there; the
attribute is read again and `.add(waiter)` is called on it; exceptions propagate. For CPython's
classes (`ops0`): the waiter is added to the future's set (created on first use), once. -/
def AddAwaitedSpec : Prop :=
  (∀ (P : Ops) (w : CW) (fut waiter : V),
    addToAwaitedBy P fut waiter w =
      if isPyFut fut ∧ isPyFut waiter then
        bindR (P.getA fut .awaitedBy w) fun a w1 =>
        let rest := fun w2 =>
          bindR (P.getA fut .awaitedBy w2) fun s w3 =>
          bindR (P.meth s .add [waiter] w3) fun _ w4 => (w4, .ok .none)
        if a = .none then
          bindR (newSet w1) fun s w2 =>
          bindR (P.setA fut .awaitedBy s w2) fun _ w3 => rest w3
        else rest w1
      else (w, .ok .none)) ∧
  (∀ (n : Nat) (w : CW) (i k : Nat), (w.af i).awaitedBy = .none →
    addToAwaitedBy (ops0 (n + 1)) (.afut i) (.afut k) w =
      ({ w.setAF i { w.af i with awaitedBy := .set w.nset } with
          sets := upd w.sets w.nset [.afut k], nset := w.nset + 1 }, .ok .none)) ∧
  (∀ (n : Nat) (w : CW) (i k s : Nat), (w.af i).awaitedBy = .set s →
    addToAwaitedBy (ops0 (n + 1)) (.afut i) (.afut k) w =
      ({ w with
          sets := upd w.sets s (if V.afut k ∈ w.sets s then w.sets s else w.sets s ++ [.afut k]) },
       .ok .none)) ∧
  (∀ (n : Nat) (w : CW) (fut waiter : V), (isPyFut fut = false ∨ isPyFut waiter = false) →
    addToAwaitedBy (ops0 n) fut waiter w = (w, .ok .none))

/-- **`future_discard_from_awaited_by`** (`futures.py:457-466`, `_py_future_discard_from_awaited_by`,
`:470`). For every `Ops`: unless both arguments are `_PyFuture` instances nothing happens;
otherwise if `fut._Future__asyncio_awaited_by` is not `None` it is read again and
`.discard(waiter)` is called on it. For CPython's classes (`ops0`): the waiter leaves the set; a
future that never had a waiter is untouched. -/
def DiscardAwaitedSpec : Prop :=
  (∀ (P : Ops) (w : CW) (fut waiter : V),
    discardFromAwaitedBy P fut waiter w =
      if isPyFut fut ∧ isPyFut waiter then
        bindR (P.getA fut .awaitedBy w) fun a w1 =>
        if a ≠ .none then
          bindR (P.getA fut .awaitedBy w1) fun s w2 =>
          bindR (P.meth s .discard [waiter] w2) fun _ w3 => (w3, .ok .none)
        else (w1, .ok .none)
      else (w, .ok .none)) ∧
  (∀ (n : Nat) (w : CW) (i k s : Nat), (w.af i).awaitedBy = .set s →
    discardFromAwaitedBy (ops0 (n + 1)) (.afut i) (.afut k) w =
      ({ w with sets := upd w.sets s ((w.sets s).erase (.afut k)) }, .ok .none)) ∧
  (∀ (n : Nat) (w : CW) (i k : Nat), (w.af i).awaitedBy = .none →
    discardFromAwaitedBy (ops0 n) (.afut i) (.afut k) w = (w, .ok .none)) ∧
  (∀ (n : Nat) (w : CW) (fut waiter : V), (isPyFut fut = false ∨ isPyFut waiter = false) →
    discardFromAwaitedBy (ops0 n) fut waiter w = (w, .ok .none))

theorem addAwaitedSpec_proven : AddAwaitedSpec := by
  refine ⟨fun P w fut waiter => ?_, fun n w i k h => ?_, fun n w i k s h => ?_,
    fun n w fut waiter h => ?_⟩
  · by_cases hp : isPyFut fut = true ∧ isPyFut waiter = true
    · simp only [addToAwaitedBy, hp, and_self, ↓reduceIte, run_bind, run_ite, bindR_ok, bindR_ite,
        M.pure_run]
    · simp only [addToAwaitedBy, hp, ↓reduceIte, M.pure_run]
  · simp [addToAwaitedBy, isPyFut, getA0, h, newSet, setA0, meth0, bind, pure, CW.setAF, upd_upd]
  · by_cases hm : V.afut k ∈ w.sets s
    · simp [addToAwaitedBy, isPyFut, getA0, h, meth0, hm, bind, pure, upd_self]
    · simp [addToAwaitedBy, isPyFut, getA0, h, meth0, hm, bind, pure]
  · rcases h with h | h <;> simp [addToAwaitedBy, h, pure]

theorem discardAwaitedSpec_proven : DiscardAwaitedSpec := by
  refine ⟨fun P w fut waiter => ?_, fun n w i k s h => ?_, fun n w i k h => ?_,
    fun n w fut waiter h => ?_⟩
  · by_cases hp : isPyFut fut = true ∧ isPyFut waiter = true
    · simp only [discardFromAwaitedBy, hp, and_self, ↓reduceIte, run_bind, run_ite, bindR_ok,
        bindR_ite, M.pure_run]
    · simp only [discardFromAwaitedBy, hp, ↓reduceIte, M.pure_run]
  · simp [discardFromAwaitedBy, isPyFut, getA0, h, meth0, bind, pure]
  · cases n <;> simp [discardFromAwaitedBy, isPyFut, getA0, h, ops0, opsFuel, bind, pure]
  · rcases h with h | h <;> simp [discardFromAwaitedBy, h, pure]

end PyLean.AsyncioFut.H
