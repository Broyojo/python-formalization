import PyLean.AsyncioFut.HMod

/-!
# `_set_concurrent_future_state` and `_copy_future_state` (`futures.py:340-370`)
-/

namespace PyLean.AsyncioFut.H

/-- `if c: X` inside a sequence: run `X` (value dropped) only when `c`. -/
def whenR (c : Bool) (r : CW → CW × Except V V) (w : CW) : CW × Except V Unit :=
  if c then bindR (r w) fun _ w' => (w', .ok ()) else (w, .ok ())

theorem run_bind {α β : Type} (m : M α) (k : α → M β) (w : CW) :
    (m >>= k) w = bindR (m w) (fun a w' => k a w') := rfl
theorem run_ite {α : Type} {c : Prop} [Decidable c] (a b : M α) (w : CW) :
    (if c then a else b) w = if c then a w else b w := by split <;> rfl
theorem bindR_ok {α β : Type} (w : CW) (a : α) (k : α → CW → CW × Except V β) :
    bindR (w, .ok a) k = k a w := rfl
theorem bindR_ite {α β : Type} {c : Prop} [Decidable c] (x y : CW × Except V α)
    (k : α → CW → CW × Except V β) :
    bindR (if c then x else y) k = if c then bindR x k else bindR y k := by split <;> rfl
theorem bindR_raisedNew {α β : Type} (w : CW) (c : ECls) (args : List V) (k : α → CW → CW × Except V β) :
    bindR (raisedNew w c args) k = raisedNew w c args := rfl
theorem bindR_whenR {β : Type} (c : Bool) (m : CW → CW × Except V V) (w : CW)
    (k : Unit → CW → CW × Except V β) :
    bindR (whenR c m w) k = if c then bindR (m w) (fun _ w' => k () w') else k () w := by
  unfold whenR; cases c
  · rfl
  · simp only [↓reduceIte]; unfold bindR; rcases m w with ⟨w', e | a⟩ <;> rfl

/-- **`_set_concurrent_future_state`** (`futures.py:340-352`). For every `Ops` and objects
`concurrent`, `source`, the calls in order, each one's exception propagating:
`source.done()` (false: a fresh `AssertionError()`), `source.cancelled()` (true:
`concurrent.cancel()`, result dropped), `concurrent.set_running_or_notify_cancel()` (false:
return `None`), `source.exception()`; a non-`None` exception is passed through
`_convert_future_exc` to `concurrent.set_exception`, otherwise `source.result()` goes to
`concurrent.set_result`; `None` is returned.

For a `_PyFuture` source and a pending `concurrent.futures.Future` with no done callbacks
(`ops0`): a finished source with no exception gives `FINISHED` with the same result object; one
with an exception that is not a `concurrent.futures` class gives `FINISHED` with that same
exception object; both clear the source's `__log_traceback`; a cancelled source gives
`CANCELLED_AND_NOTIFIED` and leaves the source alone; a pending source raises `AssertionError`
and changes nothing; a concurrent future already `RUNNING` makes
`set_running_or_notify_cancel` log and raise `RuntimeError('Future in unexpected state')`. -/
def SetConcSpec : Prop :=
  (∀ (P : Ops) (w : CW) (conc source : V),
    setConcurrentFutureState P conc source w =
      bindR (P.meth source .done [] w) fun d w1 =>
      bindR (P.truth d w1) fun bd w2 =>
      if bd then
      bindR (P.meth source .cancelled [] w2) fun c w3 =>
      bindR (P.truth c w3) fun bc w4 =>
      -- after `if source.cancelled(): concurrent.cancel()`
      let rest := fun w5 =>
        bindR (P.meth conc .setRunningOrNotifyCancel [] w5) fun r w6 =>
        bindR (P.truth r w6) fun br w7 =>
        if !br then (w7, .ok .none) else
        bindR (P.meth source .exception [] w7) fun e w8 =>
        if e ≠ .none then
          bindR (convertFutureExc e w8) fun ce w9 =>
          bindR (P.meth conc .setException [ce] w9) fun _ w10 => (w10, .ok .none)
        else
          bindR (P.meth source .result [] w8) fun res w9 =>
          bindR (P.meth conc .setResult [res] w9) fun _ w10 => (w10, .ok .none)
      if bc then bindR (P.meth conc .cancel [] w4) fun _ w5 => rest w5 else rest w4
      else raisedNew w2 .assertion []) ∧
  (∀ (n : Nat) (w : CW) (i j : Nat), (w.cf j).st = .pending → (w.cf j).cbs = [] →
    ((w.af i).st = .finished → (w.af i).exc = .none →
      setConcurrentFutureState (ops0 (n + 3)) (.cfut j) (.afut i) w =
        ({ w.setAF i { w.af i with logTb := false } with
            cf := upd w.cf j { w.cf j with result := (w.af i).result, st := .finished } },
         .ok .none)) ∧
    (∀ k, (w.af i).st = .finished → (w.af i).exc = .exc k →
      (w.ex k).cls ≠ .cfCancelled → (w.ex k).cls ≠ .cfInvalidState →
      setConcurrentFutureState (ops0 (n + 3)) (.cfut j) (.afut i) w =
        ({ w.setAF i { w.af i with logTb := false } with
            cf := upd w.cf j { w.cf j with exc := .exc k, st := .finished } },
         .ok .none)) ∧
    ((w.af i).st = .cancelled →
      setConcurrentFutureState (ops0 (n + 3)) (.cfut j) (.afut i) w =
        ({ w with cf := upd w.cf j { w.cf j with st := .notified } }, .ok .none)) ∧
    ((w.af i).st = .pending →
      setConcurrentFutureState (ops0 (n + 3)) (.cfut j) (.afut i) w = raisedNew w .assertion [])) ∧
  (∀ (n : Nat) (w : CW) (i j : Nat), (w.cf j).st = .running → (w.af i).st = .finished →
    setConcurrentFutureState (ops0 (n + 3)) (.cfut j) (.afut i) w =
      raisedNew { w with logged := w.logged + 1 } .runtime [.str "Future in unexpected state"])

theorem cfInvoke_nil (P : Ops) (w : CW) (j : Nat) (h : (w.cf j).cbs = []) :
    cfInvoke P j w = (w, .ok ()) := by
  simp [cfInvoke, getCF, h, cfInvokeLoop, bind, pure]

theorem setConcSpec_proven : SetConcSpec := by
  refine ⟨fun P w conc source => ?_, fun n w i j hp hcb => ⟨fun hf he => ?_, fun k hf he h1 h2 => ?_,
    fun hc => ?_, fun hpe => ?_⟩, fun n w i j hr hf => ?_⟩
  · simp only [setConcurrentFutureState, run_bind, run_ite, bindR_ok, bindR_ite, bindR_whenR,
      M.pure_run, raiseNew0_run, bindR_raisedNew, assertT]
  · simp [setConcurrentFutureState, meth0, afDone, afCancelled, truth0, cfSetRunning, getCF, modCF,
      afException, afResult, cfSet, cfInvoke, cfInvokeLoop, hf, he, hp, hcb, assertT, bind, pure,
      CW.setAF, upd_upd]
  · simp [setConcurrentFutureState, meth0, afDone, afCancelled, truth0, cfSetRunning, getCF, modCF,
      afException, cfSet, cfInvoke, cfInvokeLoop, hf, he, hp, hcb, assertT, bind, pure,
      convertFutureExc, h1, h2, CW.setAF, upd_upd]
  · simp [setConcurrentFutureState, meth0, afDone, afCancelled, truth0, cfSetRunning, getCF, modCF,
      cfCancel, cfInvoke, cfInvokeLoop, hc, hp, hcb, assertT, bind, pure, upd_upd]
  · simp [setConcurrentFutureState, meth0, afDone, truth0, hpe, assertT, bind, pure, raisedNew]
  · simp [setConcurrentFutureState, meth0, afDone, afCancelled, truth0, cfSetRunning, getCF, hr,
      hf, assertT, bind, pure, raisedNew, CW.withExc]

/-! ## `_copy_future_state` -/

/-- **`_copy_future_state`** (`futures.py:355-370`, rewritten for 3.15 around
`_get_snapshot()`). For every `Ops` and objects `source`, `dest`, the calls in order, each
one's exception propagating: `dest.cancelled()` (true: return `None`), `dest.done()` (true:
`AssertionError()`), `source._get_snapshot()` unpacked into four values (an unpacking failure
propagates), `done` must be true (else `AssertionError()`), then `dest.cancel()` if `cancelled`,
else `dest.set_exception(_convert_future_exc(exception))` if `exception` is not `None`, else
`dest.set_result(result)`; results dropped, `None` returned.

For a `concurrent.futures.Future` source and a `_PyFuture` destination bound to an open loop
(`ops0`): a cancelled destination is untouched; a finished one raises `AssertionError`; a
pending one becomes `FINISHED` with the source's result object (finished source with no
exception), or `CANCELLED` with no message (cancelled source), with its callbacks scheduled in
order on its loop; a source that is not done raises `AssertionError`. -/
def CopySpec : Prop :=
  (∀ (P : Ops) (w : CW) (source dest : V),
    copyFutureState P source dest w =
      bindR (P.meth dest .cancelled [] w) fun c w1 =>
      bindR (P.truth c w1) fun bc w2 =>
      if bc then (w2, .ok .none) else
      bindR (P.meth dest .done [] w2) fun d w3 =>
      bindR (P.truth d w3) fun bd w4 =>
      if !bd then
      bindR (P.meth source .getSnapshot [] w4) fun snap w5 =>
      bindR (P.unpack4 snap w5) fun q w6 =>
      bindR (P.truth q.1 w6) fun bdone w7 =>
      if bdone then
      bindR (P.truth q.2.1 w7) fun bcan w8 =>
      if bcan then bindR (P.meth dest .cancel [] w8) fun _ w9 => (w9, .ok .none)
      else if q.2.2.2 ≠ .none then
        bindR (convertFutureExc q.2.2.2 w8) fun ce w9 =>
        bindR (P.meth dest .setException [ce] w9) fun _ w10 => (w10, .ok .none)
      else bindR (P.meth dest .setResult [q.2.2.1] w8) fun _ w9 => (w9, .ok .none)
      else raisedNew w7 .assertion []
      else raisedNew w4 .assertion []) ∧
  (∀ (n : Nat) (w : CW) (i j l r : Nat) (cbs : List (V × V)),
    (w.af i).loop = .loop l → (w.af i).cbs = some r → w.cbl r = cbs → (w.lp l).closed = false →
    ((w.af i).st = .cancelled →
      copyFutureState (ops0 (n + 3)) (.cfut j) (.afut i) w = (w, .ok .none)) ∧
    ((w.af i).st = .finished →
      copyFutureState (ops0 (n + 3)) (.cfut j) (.afut i) w = raisedNew w .assertion []) ∧
    ((w.af i).st = .pending → (w.cf j).st = .finished → (w.cf j).exc = .none →
      copyFutureState (ops0 (n + 3)) (.cfut j) (.afut i) w =
        (((w.setAF i { w.af i with result := (w.cf j).result, st := .finished }).setCbl r []
          ).addReady l (cbs.map (hdOf i)), .ok .none)) ∧
    ((w.af i).st = .pending → ((w.cf j).st = .cancelled ∨ (w.cf j).st = .notified) →
      copyFutureState (ops0 (n + 3)) (.cfut j) (.afut i) w =
        (((w.setAF i
            { w.af i with logTb := false, st := .cancelled, cancelMsg := .none }).setCbl r []
          ).addReady l (cbs.map (hdOf i)), .ok .none)) ∧
    ((w.af i).st = .pending → ((w.cf j).st = .pending ∨ (w.cf j).st = .running) →
      copyFutureState (ops0 (n + 3)) (.cfut j) (.afut i) w = raisedNew w .assertion []))

theorem copySpec_proven : CopySpec := by
  refine ⟨fun P w source dest => ?_, fun n w i j l r cbs hl hc hr ho => ⟨fun h => ?_, fun h => ?_,
    fun hp hf he => ?_, fun hp hcan => ?_, fun hp hpe => ?_⟩⟩
  · simp only [copyFutureState, run_bind, run_ite, bindR_ok, bindR_ite, M.pure_run, raiseNew0_run,
      bindR_raisedNew, assertT]
  · simp [copyFutureState, meth0, afCancelled, truth0, h, bind, pure]
  · simp [copyFutureState, meth0, afCancelled, afDone, truth0, h, assertT, bind, pure, raisedNew]
  · simp only [copyFutureState, M.bind_run, ops0_meth, meth0, afCancelled, getAF_run, hp,
      M.pure_run, ops0_truth, truth0, getW_run, reduceCtorEq, decide_false, Bool.false_eq_true,
      ↓reduceIte, afDone, ne_eq, not_true_eq_false, decide_true, Bool.not_false, assertT,
      cfSnapshot, getCF, hf, ops0_unpack4, unpack0, Bool.not_true, he, afSetResult, modAF_run,
      setAF_af_same, setAF_setAF]
    rw [afSchedule_open n _ i l r cbs (by simpa using hl) (by simpa using hc) (by simpa using hr)
      (by simpa [CW.setAF] using ho)]
    try simp [setAF_setAF]
  · rcases hcan with hcan | hcan <;>
    · simp only [copyFutureState, M.bind_run, ops0_meth, meth0, afCancelled, getAF_run, hp,
        M.pure_run, ops0_truth, truth0, getW_run, reduceCtorEq, decide_false, Bool.false_eq_true,
        ↓reduceIte, afDone, ne_eq, not_true_eq_false, decide_true, Bool.not_false, assertT,
        cfSnapshot, getCF, hcan, ops0_unpack4, unpack0, Bool.not_true, afCancel, modAF_run,
        setAF_af_same, setAF_setAF, or_true, true_or]
      rw [afSchedule_open n _ i l r cbs (by simpa using hl) (by simpa using hc) (by simpa using hr)
        (by simpa [CW.setAF] using ho)]
      try simp [setAF_setAF]
  · rcases hpe with hpe | hpe <;>
      simp [copyFutureState, meth0, afCancelled, afDone, truth0, hp, assertT, cfSnapshot, getCF,
        hpe, unpack0, bind, pure, raisedNew]

end PyLean.AsyncioFut.H
