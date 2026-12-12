import PyLean.AsyncioFut.TaskSpec1

/-!
# The task step machine (`Lib/asyncio/tasks.py`, `_PyTask`), whole bodies

`__step_run_and_handle_result`, `__step`, `__wakeup`, `__eager_start` and `__init__`, in the
style of `TaskSpec1.lean`.
-/

set_option linter.unusedSimpArgs false

namespace PyLean.AsyncioFut.H

/-! ## `Task.__step_run_and_handle_result` -/

/-- `getattr(o, a, None)`: the attribute, `None` for an `AttributeError`, any other exception
propagates. -/
theorem getattrD_run (P : Ops) (o : V) (a : Attr) (w : CW) :
    getattrD P o a w = match P.getA o a w with
      | (w1, .ok v) => (w1, .ok v)
      | (w1, .error e) => if isAttrErrIn w1 e then (w1, .ok .none) else (w1, .error e) := by
  simp only [getattrD, M.bind_run, capture]
  rcases h : P.getA o a w with ⟨w1, e | v⟩
  · simp only [h]
    cases e <;> simp [isAttrErr, isAttrErrIn, pure, raise, bind] <;>
      (rename_i j; by_cases hc : (w1.ex j).cls = ECls.attribute <;> simp [hc, raise])
  · simp [h, pure]

/-- `self._loop.call_soon(self.__step, *args, context=self._context)`. -/
theorem callSoonStep_run (P : Ops) (i : Nat) (args : List V) (w : CW) :
    callSoonStep P i args w =
      bindR (P.meth (w.af i).loop .callSoon ((.bound (.afut i) .step) :: args ++ [(w.tk i).ctx]) w)
        fun _ w1 => (w1, .ok ()) := rfl

/-- **`Task.__step_run_and_handle_result(exc)`** (`tasks.py:292-366`), the `else:` part
(`:317-364`, `handleResult`). For every `Ops`, world, task and object `result`:
`getattr(result, '_asyncio_future_blocking', None)` first; when it is not `None`:
`futures._get_loop(result)`, then (reading `self._loop` after it) a different loop schedules
`self.__step` with a fresh `RuntimeError('Task <self> got Future <result> attached to a different
loop')` (the two `repr`s in that order); on the same loop, the truth of `blocking`: true and
`result is self` schedules `RuntimeError('Task cannot await on itself: <self>')`; true otherwise
sets `result._asyncio_future_blocking = False`, calls `result.add_done_callback(self.__wakeup,
context=self._context)`, stores `result` as `_fut_waiter`, and, if `_must_cancel` is then set,
calls `_fut_waiter.cancel(msg=self._cancel_message)` and clears `_must_cancel` exactly when its
result is true; false schedules `RuntimeError('yield was used instead of yield from in task
<self> with <result>')`. When `blocking` is `None`: a `None` result schedules `self.__step()` with
no argument; a generator schedules `RuntimeError('yield was used instead of yield from for
generator in task <self> with <result>')`; anything else `RuntimeError('Task got bad yield:
<result>')`. Every step's exception propagates; `futures.future_add_to_awaited_by` is the C
function, which does nothing for a `_PyTask` waiter (see `TaskModel.lean`). -/
def HandleResultSpec : Prop :=
  ∀ (P : Ops) (w : CW) (i : Nat) (result : V),
    handleResult P i result w =
      bindR (getattrD P result .blocking w) fun blocking w1 =>
      if blocking ≠ .none then
        bindR (getLoopH P result w1) fun rl w2 =>
        if rl ≠ (w2.af i).loop then
          bindR (P.repr (.afut i) w2) fun rs w3 => bindR (P.repr result w3) fun rr w4 =>
          stepSoonErr P i s!"Task {rs} got Future {rr} attached to a different loop" w4
        else bindR (P.truth blocking w2) fun b w3 =>
          if b = true then
            if result = .afut i then
              bindR (P.repr (.afut i) w3) fun rs w4 =>
              stepSoonErr P i s!"Task cannot await on itself: {rs}" w4
            else bindR (P.setA result .blocking (.bool false) w3) fun _ w4 =>
              bindR (P.meth result .addDoneCallback [.bound (.afut i) .wakeup, (w4.tk i).ctx] w4)
                fun _ w5 =>
              if (w5.tk i).mustCancel = true then
                bindR (P.meth result .cancel [(w5.af i).cancelMsg]
                    (w5.setTK i { w5.tk i with waiter := result })) fun c w7 =>
                bindR (P.truth c w7) fun b2 w8 =>
                if b2 = true then (w8.setTK i { w8.tk i with mustCancel := false }, .ok ())
                else (w8, .ok ())
              else (w5.setTK i { w5.tk i with waiter := result }, .ok ())
          else bindR (P.repr (.afut i) w3) fun rs w4 => bindR (P.repr result w4) fun rr w5 =>
            stepSoonErr P i s!"yield was used instead of yield from in task {rs} with {rr}" w5
      else if result = .none then callSoonStep P i [] w1
      else if isGen result then
        bindR (P.repr (.afut i) w1) fun rs w2 => bindR (P.repr result w2) fun rr w3 =>
        stepSoonErr P i s!"yield was used instead of yield from for generator in task {rs} with {rr}" w3
      else bindR (P.repr result w1) fun rr w2 => stepSoonErr P i s!"Task got bad yield: {rr}" w2

theorem handleResultSpec_proven : HandleResultSpec := by
  intro P w i result
  simp only [handleResult, run_bind, run_ite, bindR_ok, bindR_ite, M.pure_run, bindR_assoc,
    getTK_run, getAF_run, modTK_run, setTK_tk_same, setTK_af]

/-- **`Task.__step_run_and_handle_result(exc)`** (`tasks.py:292-366`). For every `Ops`, world,
task and `exc`: `coro = self._coro` is read once; `coro.send(None)` when `exc is None`, else
`coro.throw(exc)`. A yielded object goes to `handleResult` (`HandleResultSpec`). A raised
`StopIteration`: if `_must_cancel` is set it is cleared and `Future.cancel(self,
msg=self._cancel_message)` runs, else `Future.set_result(self, exc.value)`; a raised
`CancelledError` is saved as `_cancelled_exc` and `Future.cancel(self)` runs (no message);
`KeyboardInterrupt`/`SystemExit` go to `Future.set_exception(self, exc)` and are then re-raised
(the same object); any other exception goes to `Future.set_exception` and is not raised. The
`Future` methods are called directly (`super()`), and their exceptions propagate.

For the difftest's classes (`opsT`), for a pending task `i` with no callbacks on an open loop `l`,
context `c`, `_must_cancel` clear unless stated, whose coroutine `Co(k)` answers `send(None)`
with its next script step:
1. `return v`: the task is `FINISHED` with result `v`;
2. `raise CancelledError()`: `CANCELLED`, with `_cancelled_exc` that very exception and no message;
3. `raise KeyboardInterrupt()`: `FINISHED` with that exception, `_log_traceback` set, and the
   same exception raised;
4. `raise U0()`: the same but not raised;
5. `return v` with `_must_cancel` set and message `m`: `CANCELLED` with message `m`, `_must_cancel`
   cleared, no result;
6. `yield None`: `self.__step` is scheduled on `l` with no argument in context `c`;
7. `yield 5`: `self.__step` is scheduled with `RuntimeError('Task got bad yield: 5')`;
8. `yield` a generator: scheduled with `RuntimeError('yield was used instead of yield from for
   generator in task <Ti> with <generator object g at 0x?>')`;
9. a future `j` on `l`, pending, not a task, yielded by `await` (blocking set), with `_must_cancel`
   clear and `c` a context (a task's `_context` is never `None`): `j`'s blocking flag
   is cleared, `(self.__wakeup, c)` is appended to `j`'s callbacks and `_fut_waiter` is `j`;
   nothing is scheduled;
10. the task itself yielded by `await`: scheduled with `RuntimeError('Task cannot await on
    itself: <Ti>')`. -/
def StepRunT : Prop :=
  (∀ (P : Ops) (w : CW) (i : Nat) (exc : V),
    stepRun P i exc w =
      match (if exc = .none then P.meth (w.tk i).coro .send [.none] w
             else P.meth (w.tk i).coro .throw [exc] w) with
      | (w1, .ok result) => handleResult P i result w1
      | (w1, .error e) =>
        match excCls w1 e with
        | some .stopIteration =>
          if (w1.tk i).mustCancel = true then
            bindR (afCancel P i (w1.af i).cancelMsg (w1.setTK i { w1.tk i with mustCancel := false }))
              fun _ w2 => (w2, .ok ())
          else bindR (afSetResult P i (stopValue w1 e) w1) fun _ w2 => (w2, .ok ())
        | some .cancelled =>
          bindR (afCancel P i .none (w1.setAF i { w1.af i with cancelledExc := e })) fun _ w2 => (w2, .ok ())
        | some .keyboard | some .systemExit =>
          bindR (afSetException P i e w1) fun _ w2 => (w2, .error e)
        | _ => bindR (afSetException P i e w1) fun _ w2 => (w2, .ok ())) ∧
  (∀ (n : Nat) (w : CW) (i k l r : Nat) (c : V) (rest : List CoStep),
    let base := (w.tk i).isTask = true ∧ (w.af i).st = .pending ∧ (w.af i).loop = .loop l ∧
      (w.lp l).closed = false ∧ (w.af i).cbs = some r ∧ w.cbl r = [] ∧ (w.tk i).coro = .coro k ∧
      (w.tk i).ctx = c
    let pop (s : CoStep) := w.cos k = s :: rest
    let w0 := { w with cos := upd w.cos k rest }
    let sched (args : List V) (x : CW) : CW :=
      { x with lp := upd x.lp l { x.lp l with ready := (x.lp l).ready ++
          [{ fn := .bound (.afut i) .step, args := args, ctx := c, ts := false }] } }
    base →
    (∀ v, (w.tk i).mustCancel = false → pop (.ret v) →
      stepRun (opsT (n + 3)) i .none w =
        ((w0.withExc { cls := .stopIteration, args := [v] }).setAF i
          { w.af i with result := v, st := .finished }, .ok ())) ∧
    (pop (.raiseC .cancelled) →
      stepRun (opsT (n + 3)) i .none w =
        ((w0.withExc { cls := .cancelled }).setAF i
          { w.af i with cancelledExc := .exc w.nex, logTb := false, st := .cancelled, cancelMsg := .none }, .ok ())) ∧
    (pop (.raiseC .keyboard) →
      stepRun (opsT (n + 3)) i .none w =
        ((w0.withExc { cls := .keyboard }).setAF i
          { w.af i with exc := .exc w.nex, excTb := .none, st := .finished, logTb := true },
         .error (.exc w.nex))) ∧
    (pop (.raiseC (.user 0)) →
      stepRun (opsT (n + 3)) i .none w =
        ((w0.withExc { cls := .user 0 }).setAF i
          { w.af i with exc := .exc w.nex, excTb := .none, st := .finished, logTb := true }, .ok ())) ∧
    (∀ v, (w.tk i).mustCancel = true → pop (.ret v) →
      stepRun (opsT (n + 3)) i .none w =
        (((w0.withExc { cls := .stopIteration, args := [v] }).setTK i
          { w.tk i with mustCancel := false }).setAF i
          { w.af i with logTb := false, st := .cancelled }, .ok ())) ∧
    (pop (.yld .none) →
      stepRun (opsT (n + 3)) i .none w =
        (sched [] (w0.withExc { cls := .attribute, args := [.str (attrMsg "NoneType" "_asyncio_future_blocking")] }), .ok ())) ∧
    (pop (.yld (.int 5)) →
      stepRun (opsT (n + 3)) i .none w =
        let w1 := (w0.withExc { cls := .attribute, args := [.str (attrMsg "int" "_asyncio_future_blocking")] });
        (sched [.exc w1.nex] (w1.withExc { cls := .runtime, args := [.str "Task got bad yield: 5"] }),
         .ok ())) ∧
    (∀ g, pop (.yld (.gen g)) →
      stepRun (opsT (n + 3)) i .none w =
        let w1 := (w0.withExc { cls := .attribute, args := [.str (attrMsg "generator" "_asyncio_future_blocking")] });
        (sched [.exc w1.nex] (w1.withExc { cls := .runtime, args := [.str
          s!"yield was used instead of yield from for generator in task {s!"<T{i}>"} with <generator object g at 0x?>"] }),
         .ok ())) ∧
    (∀ j rj, j ≠ i → (w.tk j).isTask = false → (w.af j).loop = .loop l → (w.af j).st = .pending →
      (w.af j).cbs = some rj → (w.tk i).mustCancel = false → c ≠ .none → pop (.yldBlk (.afut j)) →
      stepRun (opsT (n + 3)) i .none w =
        (((w0.setAF j { w.af j with blocking := .bool false }).setCbl rj
            (w.cbl rj ++ [(.bound (.afut i) .wakeup, c)])).setTK i
          { w.tk i with waiter := .afut j }, .ok ())) ∧
    (pop (.yldBlk (.afut i)) →
      stepRun (opsT (n + 3)) i .none w =
        let w1 := w0.setAF i { w.af i with blocking := .bool true };
        (sched [.exc w1.nex] (w1.withExc { cls := .runtime, args := [.str s!"Task cannot await on itself: {s!"<T{i}>"}"] }), .ok ())))

theorem stepRunT_general (P : Ops) (w : CW) (i : Nat) (exc : V) :
    stepRun P i exc w =
      match (if exc = .none then P.meth (w.tk i).coro .send [.none] w
             else P.meth (w.tk i).coro .throw [exc] w) with
      | (w1, .ok result) => handleResult P i result w1
      | (w1, .error e) =>
        match excCls w1 e with
        | some .stopIteration =>
          if (w1.tk i).mustCancel = true then
            bindR (afCancel P i (w1.af i).cancelMsg (w1.setTK i { w1.tk i with mustCancel := false }))
              fun _ w2 => (w2, .ok ())
          else bindR (afSetResult P i (stopValue w1 e) w1) fun _ w2 => (w2, .ok ())
        | some .cancelled =>
          bindR (afCancel P i .none (w1.setAF i { w1.af i with cancelledExc := e })) fun _ w2 => (w2, .ok ())
        | some .keyboard | some .systemExit =>
          bindR (afSetException P i e w1) fun _ w2 => (w2, .error e)
        | _ => bindR (afSetException P i e w1) fun _ w2 => (w2, .ok ()) := by
  simp only [stepRun, M.bind_run, getTK_run, capture, run_ite]
  rcases h : (if exc = .none then P.meth (w.tk i).coro .send [.none] w
      else P.meth (w.tk i).coro .throw [exc] w) with ⟨w1, e | v⟩
  · simp only [M.bind_run, getW_run]
    rcases hc : excCls w1 e with _ | c
    · simp only [bindR, M.bind_run]; rfl
    · cases c <;> simp only [bindR, M.bind_run, getTK_run, getAF_run, modTK_run, modAF_run,
        M.pure_run, raise_run] <;> (try split) <;> (try simp_all) <;> (try rfl)
  · rfl

/-! ### Lemmas for the difftest's classes -/

/-- The world after `Co(k)` consumed one script step. -/
def CW.popCo (w : CW) (k : Nat) (rest : List CoStep) : CW := { w with cos := upd w.cos k rest }

@[simp] theorem popCo_af (w : CW) (k : Nat) (rest : List CoStep) : (w.popCo k rest).af = w.af := rfl
@[simp] theorem popCo_tk (w : CW) (k : Nat) (rest : List CoStep) : (w.popCo k rest).tk = w.tk := rfl
@[simp] theorem popCo_cbl (w : CW) (k : Nat) (rest : List CoStep) : (w.popCo k rest).cbl = w.cbl := rfl
@[simp] theorem popCo_lp (w : CW) (k : Nat) (rest : List CoStep) : (w.popCo k rest).lp = w.lp := rfl
@[simp] theorem popCo_ex (w : CW) (k : Nat) (rest : List CoStep) : (w.popCo k rest).ex = w.ex := rfl
@[simp] theorem popCo_nex (w : CW) (k : Nat) (rest : List CoStep) : (w.popCo k rest).nex = w.nex := rfl
@[simp] theorem withExc_af (w : CW) (r : ExcR) : (w.withExc r).af = w.af := rfl
@[simp] theorem withExc_tk (w : CW) (r : ExcR) : (w.withExc r).tk = w.tk := rfl
@[simp] theorem withExc_cbl (w : CW) (r : ExcR) : (w.withExc r).cbl = w.cbl := rfl
@[simp] theorem withExc_lp (w : CW) (r : ExcR) : (w.withExc r).lp = w.lp := rfl
@[simp] theorem withExc_nex (w : CW) (r : ExcR) : (w.withExc r).nex = w.nex + 1 := rfl
@[simp] theorem withExc_ex_new (w : CW) (r : ExcR) : (w.withExc r).ex w.nex = r := by
  simp [CW.withExc]

@[simp] theorem setTK_cbl (w : CW) (i : Nat) (t : TK) : (w.setTK i t).cbl = w.cbl := rfl
@[simp] theorem setTK_lp (w : CW) (i : Nat) (t : TK) : (w.setTK i t).lp = w.lp := rfl
@[simp] theorem setTK_ex (w : CW) (i : Nat) (t : TK) : (w.setTK i t).ex = w.ex := rfl
@[simp] theorem setTK_nex (w : CW) (i : Nat) (t : TK) : (w.setTK i t).nex = w.nex := rfl
@[simp] theorem popCo_withExc_ex (w : CW) (k : Nat) (rest : List CoStep) (r : ExcR) :
    ((w.popCo k rest).withExc r).ex w.nex = r := by simp [CW.withExc, CW.popCo, upd]
@[simp] theorem setAF_ex (w : CW) (i : Nat) (x : AF) : (w.setAF i x).ex = w.ex := rfl
@[simp] theorem setAF_nex (w : CW) (i : Nat) (x : AF) : (w.setAF i x).nex = w.nex := rfl
@[simp] theorem setAF_lp (w : CW) (i : Nat) (x : AF) : (w.setAF i x).lp = w.lp := rfl
@[simp] theorem setAF_tk' (w : CW) (i : Nat) (x : AF) : (w.setAF i x).tk = w.tk := rfl

theorem send_step (n : Nat) (w : CW) (k : Nat) (s : CoStep) (rest : List CoStep)
    (h : w.cos k = s :: rest) :
    (opsT (n + 1)).meth (.coro k) .send [.none] w = coRun (opsT n) none s (w.popCo k rest) := by
  simp [methT, coResume, h, bind, CW.popCo, modW, getW]

theorem coRun_ret (P : Ops) (v : V) (w : CW) :
    coRun P none (.ret v) w = (w.withExc { cls := .stopIteration, args := [v] }, .error (.exc w.nex)) := rfl
theorem coRun_raise (P : Ops) (c : ECls) (w : CW) :
    coRun P none (.raiseC c) w = (w.withExc { cls := c }, .error (.exc w.nex)) := rfl
theorem coRun_yldBlk (P : Ops) (v : V) (w : CW) :
    coRun P none (.yldBlk v) w = bindR (P.setA v .blocking (.bool true) w) fun _ w1 => (w1, .ok v) := by
  simp only [coRun, M.bind_run]; rfl
theorem coRun_yld (P : Ops) (v : V) (w : CW) : coRun P none (.yld v) w = (w, .ok v) := rfl

/-- `Future.__schedule_callbacks` with no callbacks (through `opsT`). -/
theorem sched_empty (n : Nat) (w : CW) (i r : Nat) (hc : (w.af i).cbs = some r) (hr : w.cbl r = []) :
    (opsT (n + 1)).meth (.afut i) .scheduleCallbacks [] w = (w, .ok .none) := by
  simp only [opsT_meth, methT, M.bind_run, getW_run]
  split <;> simp [meth0, afSchedule, hc, hr, bind, pure]

theorem afSetResult_quiet (n : Nat) (w : CW) (i r : Nat) (v : V) (hs : (w.af i).st = .pending)
    (hc : (w.af i).cbs = some r) (hr : w.cbl r = []) :
    afSetResult (opsT (n + 1)) i v w = (w.setAF i { w.af i with result := v, st := .finished }, .ok .none) := by
  simp only [afSetResult, M.bind_run, getAF_run, hs, ne_eq, not_true_eq_false, ↓reduceIte,
    modAF_run, setAF_af_same, setAF_setAF]
  rw [sched_empty n _ i r (by simpa using hc) (by simpa using hr)]
  rfl

theorem afCancel_quiet (n : Nat) (w : CW) (i r : Nat) (m : V) (hs : (w.af i).st = .pending)
    (hc : (w.af i).cbs = some r) (hr : w.cbl r = []) :
    afCancel (opsT (n + 1)) i m w =
      (w.setAF i { w.af i with logTb := false, st := .cancelled, cancelMsg := m }, .ok (.bool true)) := by
  simp only [afCancel, M.bind_run, modAF_run, getAF_run, setAF_af_same, hs, ne_eq,
    not_true_eq_false, ↓reduceIte, setAF_setAF]
  rw [sched_empty n _ i r (by simpa using hc) (by simpa using hr)]
  rfl

theorem afSetException_quiet (n : Nat) (w : CW) (i r j : Nat) (hs : (w.af i).st = .pending)
    (hc : (w.af i).cbs = some r) (hr : w.cbl r = []) (hj : (w.ex j).cls ≠ .stopIteration) :
    afSetException (opsT (n + 1)) i (.exc j) w =
      (w.setAF i { w.af i with exc := .exc j, excTb := (w.ex j).tb, st := .finished, logTb := true },
       .ok .none) := by
  simp only [afSetException, M.bind_run, getAF_run, hs, ne_eq, not_true_eq_false, ↓reduceIte,
    getW_run, hj, M.pure_run, modAF_run, setAF_af_same, setAF_setAF]
  rw [sched_empty n _ i r (by simpa using hc) (by simpa using hr)]
  simp only [modAF_run, setAF_af_same, setAF_setAF]
  rfl

theorem attrErr_run {α} (o : V) (name : String) (w : CW) :
    (attrErr o name : M α) w = raisedNew w .attribute [.str (attrMsg (typeName w o) name)] := rfl

/-- `loop.call_soon(cb, ctx)` on an open loop, through `opsT`. -/
theorem callSoon0_open (n : Nat) (w : CW) (l : Nat) (cb ctx : V)
    (ho : (w.lp l).closed = false) :
    methT (opsT n) (.loop l) .callSoon [cb, ctx] w =
      ({ w with lp := upd w.lp l { w.lp l with ready := (w.lp l).ready ++
          [{ fn := cb, args := [], ctx := ctx, ts := false }] } }, .ok .none) := by
  simp [methT, loopCallSoon, ho, bind, getW, getLp, modLp, pure]

/-- `loop.call_soon(cb, arg, ctx)` on an open loop, through `opsT`. -/
theorem callSoon1_open (n : Nat) (w : CW) (l : Nat) (cb arg ctx : V)
    (ho : (w.lp l).closed = false) :
    methT (opsT n) (.loop l) .callSoon [cb, arg, ctx] w =
      ({ w with lp := upd w.lp l { w.lp l with ready := (w.lp l).ready ++
          [{ fn := cb, args := [arg], ctx := ctx, ts := false }] } }, .ok .none) := by
  simp [methT, meth0, loopCallSoon, ho, bind, getW, getLp, modLp, pure]

theorem setAT_blocking_run (j : Nat) (v : V) (w : CW) :
    setAT (.afut j) .blocking v w = (w.setAF j { w.af j with blocking := v }, .ok ()) := rfl

theorem getLoopH_afut (n : Nat) (w : CW) (j l : Nat) (h : (w.af j).loop = .loop l) :
    getLoopH (opsT (n + 2)) (.afut j) w = (w, .ok (.loop l)) := by
  simp only [getLoopH, M.bind_run, capture, opsT_getA, opsT_callF]
  by_cases ht : (w.tk j).isTask = true <;>
    simp [getA0, callF0, methT, meth0, afGetLoop, h, ht, bind, pure, getAF, getW]

theorem setAF_af_other (w : CW) (i j : Nat) (x : AF) (h : j ≠ i) : (w.setAF j x).af i = w.af i := by
  simp [CW.setAF, upd, Ne.symm h]

theorem intReprRaises_five (m : Nat) : intReprRaises m 5 = false := by
  have h : Nat.log2 5 = 2 := by decide
  have h2 : (Nat.repr 5).length = 1 := rfl
  simp [intReprRaises, h, h2]

theorem stepRunT_proven : StepRunT := by
  refine ⟨stepRunT_general, ?_⟩
  intro n w i k l r c rest base pop w0 sched hb
  obtain ⟨ht, hs, hl, ho, hc, hr, hco, hcx⟩ := hb
  have hw0 : w0 = w.popCo k rest := rfl
  refine ⟨fun v hm hp => ?_, fun hp => ?_, fun hp => ?_, fun hp => ?_, fun v hm hp => ?_,
    fun hp => ?_, fun hp => ?_, fun g hp => ?_, fun j rj hji hj hlj hsj hcj hm hcn hp => ?_, fun hp => ?_⟩
  all_goals simp only [pop] at hp
  · rw [stepRunT_general]
    simp only [↓reduceIte, hco, send_step _ _ _ _ _ hp, coRun_ret, excCls, withExc_ex_new, withExc_tk,
      popCo_tk, hm, Bool.false_eq_true, stopValue]
    rw [afSetResult_quiet _ _ i r v (by simpa using hs) (by simpa using hc) (by simpa using hr)]
    rfl
  · rw [stepRunT_general]
    simp only [↓reduceIte, hco, send_step _ _ _ _ _ hp, coRun_raise, excCls, withExc_ex_new]
    rw [afCancel_quiet _ _ i r _ (by simp [hs]) (by simp [hc]) (by simp [hr])]
    simp only [bindR, setAF_af_same, setAF_setAF, withExc_af, popCo_af]
    rfl
  · rw [stepRunT_general]
    simp only [↓reduceIte, hco, send_step _ _ _ _ _ hp, coRun_raise, excCls, withExc_ex_new]
    rw [afSetException_quiet _ _ i r _ (by simp [hs]) (by simp [hc]) (by simp [hr]) (by simp [CW.withExc, CW.popCo])]
    simp only [bindR, setAF_af_same, setAF_setAF, withExc_af, popCo_af, withExc_ex_new]
    rfl
  · rw [stepRunT_general]
    simp only [↓reduceIte, hco, send_step _ _ _ _ _ hp, coRun_raise, excCls, withExc_ex_new]
    rw [afSetException_quiet _ _ i r _ (by simp [hs]) (by simp [hc]) (by simp [hr]) (by simp [CW.withExc, CW.popCo])]
    simp only [bindR, setAF_af_same, setAF_setAF, withExc_af, popCo_af, withExc_ex_new]
    rfl
  · rw [stepRunT_general]
    simp only [↓reduceIte, hco, send_step _ _ _ _ _ hp, coRun_ret, excCls, withExc_ex_new,
      withExc_tk, popCo_tk, hm]
    rw [afCancel_quiet _ _ i r _ (by simp [hs]) (by simp [hc]) (by simpa using hr)]
    rfl
  · rw [stepRunT_general]
    simp only [↓reduceIte, hco, send_step _ _ _ _ _ hp, coRun_yld]
    rw [handleResultSpec_proven]
    simp [getattrD_run, getA0, attrErr_run, raisedNew, isAttrErrIn, callSoonStep_run,
      callSoon0_open, ho, hcx, hl, bindR, typeName, sched, hw0, Attr.pyName]
  · rw [stepRunT_general]
    simp only [↓reduceIte, hco, send_step _ _ _ _ _ hp, coRun_yld]
    rw [handleResultSpec_proven]
    simp [getattrD_run, getA0, attrErr_run, raisedNew, isAttrErrIn, callSoonStep_run, isGen,
      reprT, repr0, stepSoonErr, newExc, hcx, hl, bindR, typeName, sched, hw0, callSoon1_open, ho, Attr.pyName, intReprRaises_five,
      show Int.repr 5 = "5" from rfl]
    simp [CW.withExc, CW.popCo]
  · rw [stepRunT_general]
    simp only [↓reduceIte, hco, send_step _ _ _ _ _ hp, coRun_yld]
    rw [handleResultSpec_proven]
    simp [getattrD_run, getA0, attrErr_run, raisedNew, isAttrErrIn, callSoonStep_run, isGen,
      reprT, stepSoonErr, newExc, hcx, hl, bindR, typeName, sched, hw0, callSoon1_open, ho,
      Attr.pyName, ht]
    simp [CW.withExc, CW.popCo, String.append_assoc]
  · rw [stepRunT_general]
    simp only [↓reduceIte, hco, send_step _ _ _ _ _ hp, coRun_yldBlk, opsT_setA, setAT_blocking_run, bindR_ok]
    rw [handleResultSpec_proven]
    simp [getattrD_run, getA0, bindR, getAF, getW, bind, pure, getLoopH_afut, hlj, hl, hji,
      truth0, setAT_blocking_run, methT, afAddDoneCallbackCtx, hsj, hcn, hcx, hcj, modCbl, hm, hw0,
      setAF_af_other _ _ _ _ hji, hj]
    simp [CW.setAF, CW.popCo, CW.setCbl, CW.setTK, hco]
  · rw [stepRunT_general]
    simp only [↓reduceIte, hco, send_step _ _ _ _ _ hp, coRun_yldBlk, opsT_setA, setAT_blocking_run, bindR_ok]
    rw [handleResultSpec_proven]
    simp [getattrD_run, getA0, bindR, getLoopH_afut, hl, truth0, reprT, stepSoonErr, newExc, hcx,
      sched, hw0, callSoonStep_run, callSoon1_open, ho, ht, getAF, getW, bind, pure]
    simp [CW.withExc, CW.popCo, CW.setAF]

/-! ## `_enter_task`, `_leave_task`, `_swap_current_task` -/

theorem curGet_run (w : CW) (k : V) :
    curGet k w = match unhashOf k with
      | some (q, s) => raisedNew w .typeE [.str s!"cannot use '{q}' as a dict key (unhashable type: '{s}')"]
      | none => (w, .ok (match w.cur.find? (fun p => keyEq w p.1 k) with
          | some p => p.2
          | none => .none)) := curGetSpec_proven w k

/-- `_current_tasks[k] = v` (`dict.__setitem__`): a hash failure raises the dict-key `TypeError`;
an equal key keeps its place and takes the new value; a new key is appended. -/
theorem curSet_run (w : CW) (k v : V) :
    curSet k v w = match unhashOf k with
      | some (q, s) => raisedNew w .typeE [.str s!"cannot use '{q}' as a dict key (unhashable type: '{s}')"]
      | none => (if w.cur.any (fun p => keyEq w p.1 k) then
          { w with cur := w.cur.map fun p => if keyEq w p.1 k then (p.1, v) else p }
        else { w with cur := w.cur ++ [(k, v)] }, .ok ()) := by
  simp only [curSet, dictKeyChk, run_bind]
  cases unhashOf k <;> rfl

/-- `del _current_tasks[k]`: the dict-key `TypeError`, `KeyError(k)` when absent, else the entry
is removed. -/
theorem curDel_run (w : CW) (k : V) :
    curDel k w = match unhashOf k with
      | some (q, s) => raisedNew w .typeE [.str s!"cannot use '{q}' as a dict key (unhashable type: '{s}')"]
      | none => if w.cur.any (fun p => keyEq w p.1 k) then
          ({ w with cur := w.cur.filter fun p => !keyEq w p.1 k }, .ok ())
        else raisedNew w .keyE [k] := by
  simp only [curDel, dictKeyChk, run_bind]
  cases unhashOf k
  · simp only [M.pure_run, bindR_ok, getW_run]
    split <;> rfl
  · rfl

/-- **`_enter_task(loop, task)`**, **`_leave_task(loop, task)`** and **`_swap_current_task(loop,
task)`** (`tasks.py:1093-1115`, the pure-Python `_py_*` versions used by `_PyTask`). For every
`Ops`, world and arguments: `_enter_task` reads `_current_tasks.get(loop)` (`CurGetSpec`) and
raises `RuntimeError('Cannot enter into task <task> while another task <current> is being
executed.')` (the two `repr`s in that order) when it is not `None`, else stores
`_current_tasks[loop] = task` (`curSet_run`); `_leave_task` raises `RuntimeError('Leaving task
<task> does not match the current task <current>.')` unless the current task is `task` itself,
else deletes the key (`curDel_run`); `_swap_current_task` reads the previous task, deletes the key
when `task` is `None` (`KeyError` if absent) or stores `task`, and returns the previous one.

For the difftest's classes, with loop `l` and tasks `i ≠ j`: entering any `t` with no current
task appends `(l, t)`, leaving the current task `t` removes the entry and swapping in `u` over
it replaces the value in place and returns `t`; entering `i` while `j` is current raises `Cannot enter into task <Ti> while
another task <Tj> is being executed.`; leaving `i` while `j` is current raises `Leaving task <Ti>
does not match the current task <Tj>.` and while nothing is current `... the current task
None.`; swapping in `None` with no entry raises `KeyError(loop)`. -/
def EnterLeaveSwapT : Prop :=
  (∀ (P : Ops) (w : CW) (loop task : V),
    enterTask P loop task w =
      bindR (curGet loop w) fun c w1 =>
      if c ≠ .none then
        bindR (P.repr task w1) fun rt w2 => bindR (P.repr c w2) fun rc w3 =>
        raisedNew w3 .runtime [.str s!"Cannot enter into task {rt} while another task {rc} is being executed."]
      else curSet loop task w1) ∧
  (∀ (P : Ops) (w : CW) (loop task : V),
    leaveTask P loop task w =
      bindR (curGet loop w) fun c w1 =>
      if c ≠ task then
        bindR (P.repr task w1) fun rt w2 => bindR (P.repr c w2) fun rc w3 =>
        raisedNew w3 .runtime [.str s!"Leaving task {rt} does not match the current task {rc}."]
      else curDel loop w1) ∧
  (∀ (w : CW) (loop task : V),
    swapTask loop task w =
      bindR (curGet loop w) fun prev w1 =>
      bindR (if task = .none then curDel loop w1 else curSet loop task w1) fun _ w2 => (w2, .ok prev)) ∧
  (∀ (n : Nat) (w : CW) (l : Nat) (t : V), w.cur = [] →
    enterTask (opsT (n + 1)) (.loop l) t w = ({ w with cur := [(.loop l, t)] }, .ok ()) ∧
    swapTask (.loop l) .none w = raisedNew w .keyE [.loop l]) ∧
  (∀ (n : Nat) (w : CW) (l : Nat) (t u : V), w.cur = [(.loop l, t)] → u ≠ .none →
    leaveTask (opsT (n + 1)) (.loop l) t w = ({ w with cur := [] }, .ok ()) ∧
    swapTask (.loop l) u w = ({ w with cur := [(.loop l, u)] }, .ok t)) ∧
  (∀ (n : Nat) (w : CW) (i l : Nat), (w.tk i).isTask = true → w.cur = [] →
    leaveTask (opsT (n + 1)) (.loop l) (.afut i) w =
      raisedNew w .runtime [.str s!"Leaving task {s!"<T{i}>"} does not match the current task {"None"}."]) ∧
  (∀ (n : Nat) (w : CW) (i j l : Nat), i ≠ j → (w.tk i).isTask = true → (w.tk j).isTask = true →
    w.cur = [(.loop l, .afut j)] →
    enterTask (opsT (n + 1)) (.loop l) (.afut i) w = raisedNew w .runtime
      [.str s!"Cannot enter into task {s!"<T{i}>"} while another task {s!"<T{j}>"} is being executed."] ∧
    leaveTask (opsT (n + 1)) (.loop l) (.afut i) w = raisedNew w .runtime
      [.str s!"Leaving task {s!"<T{i}>"} does not match the current task {s!"<T{j}>"}."])

theorem enterLeaveSwapT_proven : EnterLeaveSwapT := by
  refine ⟨fun P w loop task => ?_, fun P w loop task => ?_, fun w loop task => ?_,
    fun n w l t h => ⟨?_, ?_⟩, fun n w l t u h hu => ⟨?_, ?_⟩, fun n w i l hi h => ?_,
    fun n w i j l hij hi hj h => (fun hji => ⟨?_, ?_⟩) (Ne.symm hij)⟩
  · simp only [enterTask, run_bind, run_ite, bindR_ite, bindR_assoc]
    try rfl
  · simp only [leaveTask, run_bind, run_ite, bindR_ite, bindR_assoc]
    try rfl
  · simp only [swapTask, run_bind, run_ite, bindR_ite, bindR_assoc, M.pure_run]
    try rfl
  all_goals simp_all [enterTask, leaveTask, swapTask, curGet_run, curSet_run, curDel_run,
    unhashOf, unhash1, keyEq, numV, bindR, reprT, getW, bind, pure,
    repr0, brepr, brepr1, raisedNew]

/-! ## `Task.uncancel` -/

/-- **`Task.uncancel()`** (`tasks.py:242-254`). For every world and task: with `n =
_num_cancels_requested > 0` the count becomes `n - 1` and, when that is `0`, `_must_cancel` is
cleared; the (new) count is returned as an `int`; with `n = 0` nothing changes and `0` is
returned (the count never goes negative). -/
def UncancelT : Prop :=
  ∀ (w : CW) (i : Nat),
    taskUncancel i w =
      let n := (w.tk i).ncancel
      if n > 0 then
        let t : TK := { w.tk i with ncancel := n - 1, mustCancel := if n - 1 = 0 then false else (w.tk i).mustCancel }
        (w.setTK i t, .ok (.int ↑(n - 1)))
      else (w, .ok (.int ↑n))

theorem uncancelT_proven : UncancelT := by
  intro w i
  simp only [taskUncancel, run_bind, run_ite, getTK_run, modTK_run, setTK_tk_same, M.pure_run,
    bindR_ok, bindR_ite, setTK_setTK]
  by_cases h : (w.tk i).ncancel > 0
  · by_cases h1 : (w.tk i).ncancel - 1 = 0
    · simp [h, h1, CW.setTK, upd]
    · simp [h, h1, CW.setTK, upd]
  · simp [h]

/-! ## `Task.__step` -/

/-- **`Task.__step(exc=None)`** (`tasks.py:275-290`). For every `Ops`, world, task and `exc`:
`self.done()` and its truth first; when done, `InvalidStateError('__step(): already done:
<self>, <exc>')` (the `repr`s in that order) and nothing else; otherwise, if `_must_cancel` is
set, `exc` is kept when it is a `CancelledError` instance, else replaced by
`self._make_cancelled_error()`, and `_must_cancel` is cleared; `_fut_waiter = None`;
`_enter_task(self._loop, self)` (`EnterLeaveSwapT`; its exception propagates before the
coroutine runs); `__step_run_and_handle_result(exc)` (`StepRunT`), whose outcome is kept; then
`_leave_task(self._loop, self)` runs in the `finally` (reading `self._loop` again), and its
exception replaces the step's; otherwise the step's outcome is the result.

For the difftest's classes, for a task `i` on loop `l`: when it is done, `__step()` raises
`InvalidStateError('__step(): already done: <Ti>, None')` and changes nothing else; when another
task `j` is current on `l`, it clears `_fut_waiter` and raises `Cannot enter into task <Ti>
while another task <Tj> is being executed.` without running the coroutine; when nothing is
current and the coroutine returns `v` (state as in `StepRunT` clause 1), the task finishes with
`v`, `_fut_waiter` is `None` and `_current_tasks` is empty again. -/
def StepT : Prop :=
  (∀ (P : Ops) (w : CW) (i : Nat) (exc : V),
    taskStep P i exc w =
      bindR (P.meth (.afut i) .done [] w) fun d w1 => bindR (P.truth d w1) fun b w2 =>
      if b = true then
        bindR (P.repr (.afut i) w2) fun rs w3 => bindR (P.repr exc w3) fun re w4 =>
        raisedNew w4 .invalidState [.str s!"__step(): already done: {rs}, {re}"]
      else
        bindR (if (w2.tk i).mustCancel = true then
            bindR (if isCancelledV w2 exc = true then (w2, .ok exc)
                   else P.meth (.afut i) .makeCancelledError [] w2) fun e w3 =>
            (w3.setTK i { w3.tk i with mustCancel := false }, .ok e)
          else (w2, .ok exc)) fun exc' w3 =>
        let w4 := w3.setTK i { w3.tk i with waiter := .none }
        bindR (enterTask P (w4.af i).loop (.afut i) w4) fun _ w5 =>
        match stepRun P i exc' w5 with
        | (w6, r) => bindR (leaveTask P (w6.af i).loop (.afut i) w6) fun _ w7 => (w7, r)) ∧
  (∀ (n : Nat) (w : CW) (i : Nat), (w.tk i).isTask = true → (w.af i).st ≠ .pending →
    taskStep (opsT (n + 3)) i .none w =
      raisedNew w .invalidState [.str s!"__step(): already done: {s!"<T{i}>"}, {"None"}"]) ∧
  (∀ (n : Nat) (w : CW) (i j l : Nat), i ≠ j → (w.tk i).isTask = true → (w.tk j).isTask = true →
    (w.af i).st = .pending → (w.af i).loop = .loop l → (w.tk i).mustCancel = false →
    w.cur = [(.loop l, .afut j)] →
    taskStep (opsT (n + 3)) i .none w =
      raisedNew (w.setTK i { w.tk i with waiter := .none }) .runtime
        [.str s!"Cannot enter into task {s!"<T{i}>"} while another task {s!"<T{j}>"} is being executed."]) ∧
  (∀ (n : Nat) (w : CW) (i k l r : Nat) (rest : List CoStep) (v : V),
    (w.tk i).isTask = true → (w.af i).st = .pending → (w.af i).loop = .loop l →
    (w.lp l).closed = false → (w.af i).cbs = some r → w.cbl r = [] → (w.tk i).coro = .coro k → (w.tk i).mustCancel = false →
    w.cur = [] → w.cos k = .ret v :: rest →
    taskStep (opsT (n + 4)) i .none w =
      (((w.popCo k rest).withExc { cls := .stopIteration, args := [v] }).setTK i
          { w.tk i with waiter := .none } |>.setAF i
          { w.af i with result := v, st := .finished }, .ok ()))

theorem stepT_general (P : Ops) (w : CW) (i : Nat) (exc : V) :
    taskStep P i exc w =
      bindR (P.meth (.afut i) .done [] w) fun d w1 => bindR (P.truth d w1) fun b w2 =>
      if b = true then
        bindR (P.repr (.afut i) w2) fun rs w3 => bindR (P.repr exc w3) fun re w4 =>
        raisedNew w4 .invalidState [.str s!"__step(): already done: {rs}, {re}"]
      else
        bindR (if (w2.tk i).mustCancel = true then
            bindR (if isCancelledV w2 exc = true then (w2, .ok exc)
                   else P.meth (.afut i) .makeCancelledError [] w2) fun e w3 =>
            (w3.setTK i { w3.tk i with mustCancel := false }, .ok e)
          else (w2, .ok exc)) fun exc' w3 =>
        let w4 := w3.setTK i { w3.tk i with waiter := .none }
        bindR (enterTask P (w4.af i).loop (.afut i) w4) fun _ w5 =>
        match stepRun P i exc' w5 with
        | (w6, r) => bindR (leaveTask P (w6.af i).loop (.afut i) w6) fun _ w7 => (w7, r) := by
  simp only [taskStep, run_bind, run_ite, bindR_ok, bindR_ite, M.pure_run, bindR_assoc, getTK_run,
    getAF_run, modTK_run, getW_run, setTK_af, capture, setTK_tk_same, setTK_setTK]
  rcases P.meth (.afut i) .done [] w with ⟨w1, e | d⟩
  · rfl
  · simp only [bindR]
    rcases P.truth d w1 with ⟨w2, e | b⟩
    · rfl
    · cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hre : ∀ (r : Except V Unit) (x : CW), rethrow r x = (x, r) := by
          intro r x; cases r <;> rfl
        by_cases hm : (w2.tk i).mustCancel = true
        · by_cases hc : isCancelledV w2 exc = true
          · simp only [hm, hc, ↓reduceIte, hre]
          · simp only [hm, hc, ↓reduceIte, Bool.false_eq_true]
            rcases P.meth (.afut i) .makeCancelledError [] w2 with ⟨w3, e | x⟩
            · rfl
            · simp only [hre, setTK_tk_same, setTK_setTK, setTK_af]
        · simp only [hm, ↓reduceIte, hre, Bool.false_eq_true]
      · rfl

@[simp] theorem setTK_cur (w : CW) (i : Nat) (t : TK) : (w.setTK i t).cur = w.cur := rfl
theorem setTK_tk_other (w : CW) (i j : Nat) (t : TK) (h : j ≠ i) : (w.setTK i t).tk j = w.tk j := by
  simp [CW.setTK, upd, h]

theorem stepT_proven : StepT := by
  refine ⟨stepT_general, fun n w i ht hs => ?_, fun n w i j l hij hi hj hs hl hm hc => ?_,
    fun n w i k l r rest v ht hs hl hlc hcb hr hco hm hc hp => ?_⟩
  · rw [stepT_general]
    simp [methT, ht, meth0, afDone, hs, truth0, bindR, reprT, repr0, brepr, brepr1, getW, bind, pure,
      raisedNew, getAF]
  · rw [stepT_general]
    simp [methT, hi, meth0, afDone, hs, truth0, bindR, hm, enterTask, curGet_run, hl, hc, unhashOf,
      unhash1, keyEq, numV, reprT, hj, getW, bind, pure, raisedNew, getAF, Ne.symm hij,
      setTK_tk_other _ _ _ _ (Ne.symm hij)]
  · rw [stepT_general]
    simp only [opsT_meth, opsT_truth]
    have hd : methT (opsT (n + 3)) (.afut i) .done [] w = (w, .ok (.bool false)) := by
      simp [methT, ht, meth0, afDone, hs, getW, bind, pure, getAF]
    have htr : truth0 (.bool false) w = (w, .ok false) := rfl
    simp only [hd, bindR_ok, htr, opsT_truth, Bool.false_eq_true, ↓reduceIte]
    rw [if_neg (by simp [hm])]
    simp only [bindR_ok]
    simp only [setTK_af, hl]
    rw [(enterLeaveSwapT_proven.2.2.2.1 (n + 3) _ l (.afut i) (by simp [hc])).1, bindR_ok]
    rw [(stepRunT_proven.2 (n + 1) _ i k l r _ rest
      ⟨by simp [ht], by simpa using hs, by simpa using hl, by simpa using hlc, by simpa using hcb,
       by simpa using hr, by simp [hco], rfl⟩).1 v (by simpa using hm) (by simpa [CW.setTK] using hp)]
    simp only [setAF_af_same, setTK_af, hl]
    rw [(enterLeaveSwapT_proven.2.2.2.2.1 (n + 3) _ l (.afut i) (.afut i) ?hcur (by simp)).1]
    · simp only [bindR_ok]
      simp [CW.setAF, CW.setTK, CW.popCo, CW.withExc, hc]
    · rfl
/-! ## `Task.__wakeup` -/

/-- **`Task.__wakeup(future)`** (`tasks.py:368-383`). For every `Ops`, world, task and `future`:
`futures.future_discard_from_awaited_by(future, self)` is the C function, which does nothing for
a `_PyTask` (see `TaskModel.lean`); then `future.result()`: any exception it raises (a
`BaseException`, so `KeyboardInterrupt` too) is passed to `self.__step(exc)`; a value is dropped
and `self.__step()` runs with no argument (`StepT`).

For the difftest's classes, with task `i` already done: a finished future `j` with a result
makes `__step()` raise `InvalidStateError('__step(): already done: <Ti>, None')`; a pending
future `j` makes `result()` raise `InvalidStateError('Result is not ready.')`, which is passed on,
so the error is `__step(): already done: <Ti>, InvalidStateError('Result is not ready.')`. -/
def WakeupT : Prop :=
  (∀ (P : Ops) (w : CW) (i : Nat) (fut : V),
    taskWakeup P i fut w = match P.meth fut .result [] w with
      | (w1, .error e) => taskStep P i e w1
      | (w1, .ok _) => taskStep P i .none w1) ∧
  (∀ (n : Nat) (w : CW) (i j : Nat), (w.tk i).isTask = true → (w.af i).st ≠ .pending →
    (w.tk j).isTask = false → (w.af j).st = .finished → (w.af j).exc = .none →
    taskWakeup (opsT (n + 4)) i (.afut j) w =
      raisedNew (w.setAF j { w.af j with logTb := false }) .invalidState
        [.str s!"__step(): already done: {s!"<T{i}>"}, {"None"}"]) ∧
  (∀ (n : Nat) (w : CW) (i j : Nat), (w.tk i).isTask = true → (w.af i).st ≠ .pending →
    (w.tk j).isTask = false → (w.af j).st = .pending →
    taskWakeup (opsT (n + 4)) i (.afut j) w =
      raisedNew (w.withExc { cls := .invalidState, args := [.str "Result is not ready."] }) .invalidState
        [.str s!"__step(): already done: {s!"<T{i}>"}, {"InvalidStateError('Result is not ready.')"}"])

theorem wakeupT_proven : WakeupT := by
  refine ⟨fun P w i fut => ?_, fun n w i j hi hs hj hsj hej => ?_, fun n w i j hi hs hj hsj => ?_⟩
  · simp only [taskWakeup, run_bind, capture]
    rcases h : P.meth fut .result [] w with ⟨w1, e | x⟩ <;> simp [h, bindR] <;> rfl
  · simp only [taskWakeup, run_bind, capture, opsT_meth]
    simp [methT, hj, meth0, afResult, hsj, hej, getAF, modAF, getW, bind, pure, bindR]
    rw [stepT_proven.2.1 (n + 1) _ i (by simpa [CW.setAF, upd] using hi) (by
      by_cases h : j = i
      · subst h; simp_all
      · simpa [upd, Ne.symm h] using hs)]
    rfl
  · simp only [taskWakeup, run_bind, capture, opsT_meth]
    simp [methT, hj, meth0, afResult, hsj, getAF, getW, bind, pure, raisedNew, bindR]
    rw [stepT_general]
    simp [methT, hi, meth0, afDone, hs, truth0, bindR, reprT, repr0, getW, bind, pure, raisedNew,
      getAF, CW.withExc, brepr, brepr1]
    have hstr : ECls.invalidState.name ++ "(" ++ reprStr "Result is not ready." ++ ")" =
        "InvalidStateError('Result is not ready.')" := by decide
    rw [hstr]

/-! ## `Task.__eager_start` -/

/-- **`Task.__eager_start()`** (`tasks.py:256-273`). For every `Ops`, world and task:
`prev = _swap_current_task(self._loop, self)` (`EnterLeaveSwapT`; its exception propagates and
nothing else runs); then, in the outer `try`: `_register_eager_task(self)`, and if that succeeded,
`self._context.run(self.__step_run_and_handle_result, None)` (`StepRunT`, inside `Context.run`,
which refuses an already entered context) whose outcome is kept while
`_unregister_eager_task(self)` runs in its `finally` (an exception there replaces it); in the
outer `finally`, `_swap_current_task(self._loop, prev)` (re-reading `self._loop`) and `assert
curtask is self` (a bare `AssertionError`), and in its `finally` `self.done()` and its truth:
done sets `_coro = None`, not done calls `_register_task(self)`. An exception from the
inner `finally` (swap or assert) or from `done()`/`_register_task` replaces the body's;
otherwise the body's outcome is the result.

For the difftest's classes, with no current task on loop `l`, empty `_eager_tasks` and
`_scheduled_tasks`, context `Context k` not entered, a pending task `i` with no callbacks whose
coroutine returns `v` at once: the task finishes with `v`, `_coro` is `None`, and
`_current_tasks`, `_eager_tasks`, `_scheduled_tasks` and the entered contexts are as before. When
it yields `None` instead, `self.__step` is scheduled on `l` in context `k` and the task is
registered in `_scheduled_tasks` (its `_coro` kept). -/
def EagerStartT : Prop :=
  (∀ (P : Ops) (w : CW) (i : Nat),
    eagerStart P i w =
      bindR (swapTask (w.af i).loop (.afut i) w) fun prev w1 =>
      let body : CW × Except V Unit :=
        bindR (registerEager (.afut i) w1) fun _ w2 =>
        let r := ctxRun (w2.tk i).ctx (stepRun P i .none) w2
        bindR (unregisterEager (.afut i) r.1) fun _ w4 => (w4, r.2)
      let fin : CW × Except V Unit :=
        bindR (swapTask (body.1.af i).loop prev body.1) fun cur w6 =>
        if cur = .afut i then (w6, .ok ()) else raisedNew w6 .assertion []
      bindR (P.meth (.afut i) .done [] fin.1) fun d w8 => bindR (P.truth d w8) fun b w9 =>
      bindR (if b = true then (w9.setTK i { w9.tk i with coro := .none }, .ok ())
             else registerTask (.afut i) w9) fun _ w10 =>
      bindR (w10, fin.2) fun _ w11 => (w11, body.2)) ∧
  (∀ (n : Nat) (w : CW) (i k c l r : Nat) (rest : List CoStep) (v : V),
    (w.tk i).isTask = true → (w.af i).st = .pending → (w.af i).loop = .loop l →
    (w.lp l).closed = false → (w.af i).cbs = some r → w.cbl r = [] → (w.tk i).coro = .coro k →
    (w.tk i).ctx = .ctx c → c ∉ w.ctxOn → (w.tk i).mustCancel = false →
    w.cur = [] → w.eager = [] → w.sched = [] →
    (w.cos k = .ret v :: rest →
      eagerStart (opsT (n + 4)) i w =
        ((((w.popCo k rest).withExc { cls := .stopIteration, args := [v] }).setAF i
          { w.af i with result := v, st := .finished }).setTK i { w.tk i with coro := .none }, .ok ())) ∧
    (w.cos k = .yld .none :: rest →
      eagerStart (opsT (n + 4)) i w =
        let w0 := (w.popCo k rest).withExc { cls := .attribute, args := [.str (attrMsg "NoneType" "_asyncio_future_blocking")] }
        let h : Hd := { fn := .bound (.afut i) .step, args := [], ctx := .ctx c, ts := false }
        let lp1 : Loop := { w.lp l with ready := (w.lp l).ready ++ [h] }
        ({ w0 with lp := upd w.lp l lp1, sched := [.afut i] }, .ok ())))

theorem eagerStartT_general (P : Ops) (w : CW) (i : Nat) :
    eagerStart P i w =
      bindR (swapTask (w.af i).loop (.afut i) w) fun prev w1 =>
      let body : CW × Except V Unit :=
        bindR (registerEager (.afut i) w1) fun _ w2 =>
        let r := ctxRun (w2.tk i).ctx (stepRun P i .none) w2
        bindR (unregisterEager (.afut i) r.1) fun _ w4 => (w4, r.2)
      let fin : CW × Except V Unit :=
        bindR (swapTask (body.1.af i).loop prev body.1) fun cur w6 =>
        if cur = .afut i then (w6, .ok ()) else raisedNew w6 .assertion []
      bindR (P.meth (.afut i) .done [] fin.1) fun d w8 => bindR (P.truth d w8) fun b w9 =>
      bindR (if b = true then (w9.setTK i { w9.tk i with coro := .none }, .ok ())
             else registerTask (.afut i) w9) fun _ w10 =>
      bindR (w10, fin.2) fun _ w11 => (w11, body.2) := by
  have hre : ∀ {α} (r : Except V α) (x : CW), rethrow r x = (x, r) := by
    intro α r x; cases r <;> rfl
  have hcap : ∀ {α} (m : M α) (x : CW), capture m x = ((m x).1, .ok (m x).2) := by
    intro α m x; rfl
  simp only [eagerStart, run_bind, hcap, getAF_run, getTK_run, run_ite, modTK_run, hre, bindR_ok,
    assertT, bindR_assoc, decide_eq_true_eq, M.pure_run, raiseNew0_run, bindR_ite]

theorem capture_run {α} (m : M α) (x : CW) : capture m x = ((m x).1, .ok (m x).2) := rfl
theorem rethrow_run {α} (r : Except V α) (x : CW) : rethrow r x = (x, r) := by cases r <;> rfl

theorem eagerStartT_proven : EagerStartT := by
  refine ⟨eagerStartT_general, fun n w i k c l r rest v ht hs hl hlc hcb hr hco hcx hcn hm hc he hsc =>
    ⟨fun hp => ?_, fun hp => ?_⟩⟩
  · rw [eagerStartT_general]
    simp [swapTask, curGet_run, curSet_run, hl, hc, unhashOf, unhash1, keyEq, numV, bindR,
      registerEager, setElemChk, he, getW, bind, pure, modW, ctxRun, hcx, hcn]
    simp only [capture_run]
    have key := fun W hb hm hp => (stepRunT_proven.2 (n + 1) W i k l r (W.tk i).ctx rest hb).1 v hm hp
    simp only [show n + 1 + 3 = n + 4 from rfl] at key
    have hk := key { w with cur := [(.loop l, .afut i)], eager := [.afut i], ctxOn := c :: w.ctxOn }
      ⟨by simpa using ht, by simpa using hs, by simpa using hl, by simpa using hlc,
       by simpa using hcb, by simpa using hr, by simpa using hco, trivial⟩ (by simpa using hm)
      (by simpa using hp)
    simp only [hk]
    simp [capture_run, rethrow_run, unregisterEager, setElemChk, unhashOf, unhash1, weakrefable,
      keyEq, numV, curGet_run, curDel_run, hl, getW, bind, pure, modW, bindR, CW.setAF, CW.withExc,
      CW.popCo, methT, ht, meth0, afDone, truth0, getAF, CW.setTK, modTK, getTK, hcx, hc, he]
  · rw [eagerStartT_general]
    simp [swapTask, curGet_run, curSet_run, hl, hc, unhashOf, unhash1, keyEq, numV, bindR,
      registerEager, setElemChk, he, getW, bind, pure, modW, ctxRun, hcx, hcn]
    simp only [capture_run]
    have key := fun W hb hp => (stepRunT_proven.2 (n + 1) W i k l r (W.tk i).ctx rest hb).2.2.2.2.2.1 hp
    simp only [show n + 1 + 3 = n + 4 from rfl] at key
    have hk := key { w with cur := [(.loop l, .afut i)], eager := [.afut i], ctxOn := c :: w.ctxOn }
      ⟨by simpa using ht, by simpa using hs, by simpa using hl, by simpa using hlc,
       by simpa using hcb, by simpa using hr, by simpa using hco, trivial⟩ (by simpa using hp)
    simp only [hk]
    simp [capture_run, rethrow_run, unregisterEager, setElemChk, unhashOf, unhash1, weakrefable,
      keyEq, numV, curGet_run, curDel_run, hl, getW, bind, pure, modW, bindR, CW.setAF, CW.withExc,
      CW.popCo, methT, ht, meth0, afDone, truth0, getAF, CW.setTK, modTK, getTK, hcx, hc, he, hs,
      registerTask, wsChk, hsc]

/-! ## `Task.__init__` -/

/-- **`Task.__init__(coro, *, loop=None, name=None, context=None, eager_start=False)`**
(`tasks.py:84-122`). For every `Ops`, world, task and arguments: `Future.__init__(self,
loop=loop)` (`afInit`, its exception propagates); the last `_source_traceback` entry is dropped
when there is one; a non-coroutine `coro` sets `_log_destroy_pending = False` and raises
`TypeError('a coroutine was expected, got <repr(coro)>')`; else `_name` is `Task-<n>` from
`_task_name_counter()` when `name` is `None`, else `str(name)` (`pyStr`, whose exception
propagates after the counter is left alone); `_num_cancels_requested = 0`, `_must_cancel =
False`, `_fut_waiter = None`, `_coro = coro`; `context` `None` takes a new
`contextvars.copy_context()`, a non-`Context` sets `_log_destroy_pending = False` and raises
`TypeError('a contextvars.Context was expected, got <type name>')`, a `Context` is stored; then
`eager_start` is tested for truth and, only if true, `self._loop.is_running()` and its truth;
when both hold `__eager_start()` (`EagerStartT`) runs and an exception from it sets
`_log_destroy_pending = False` and is re-raised; otherwise `self._loop.call_soon(self.__step,
context=self._context)` and `_register_task(self)`.

For the difftest's classes, for a fresh task object `i` (no loop yet, no source traceback) on an
open loop `l` that is not in debug mode: `Task(5, loop=l)` raises `TypeError('a coroutine was
expected, got 5')` with `_log_destroy_pending` false; `Task(Co(k), loop=l)` is named
`Task-<counter>`, gets the next new `Context`, schedules `self.__step` on `l` in it and is
appended to `_scheduled_tasks`; `Task(Co(k), loop=l, context=7)` raises `TypeError('a
contextvars.Context was expected, got int')`. -/
def InitT : Prop :=
  (∀ (P : Ops) (w : CW) (i : Nat) (coro loop name context eager : V),
    taskInit P i coro loop name context eager w =
      bindR (afInit P i loop w) fun _ w1 =>
      let w2 := if (w1.af i).srcTb.isEmpty then w1
        else w1.setAF i { w1.af i with srcTb := (w1.af i).srcTb.dropLast }
      if isCoroutine coro = false then
        bindR (P.repr coro (w2.setTK i { w2.tk i with logDestroy := false })) fun r w3 =>
        raisedNew w3 .typeE [.str s!"a coroutine was expected, got {r}"]
      else
        bindR (if name = .none then
            ({ w2 with nameCtr := w2.nameCtr + 1 }, .ok (V.str s!"Task-{w2.nameCtr}"))
          else bindR (pyStr P name w2) fun s w3 => (w3, .ok (V.str s))) fun nm w3 =>
        let t4 : TK := { w3.tk i with name := nm, ncancel := 0, mustCancel := false, waiter := .none, coro := coro }
        let w4 := w3.setTK i t4
        bindR (if context = .none then
            (({ w4 with nctx := w4.nctx + 1 } : CW).setTK i { w4.tk i with ctx := .ctx w4.nctx }, .ok ())
          else if isCtx context = false then
            raisedNew (w4.setTK i { w4.tk i with logDestroy := false }) .typeE
              [.str s!"a contextvars.Context was expected, got {typeName w4 context}"]
          else (w4.setTK i { w4.tk i with ctx := context }, .ok ())) fun _ w5 =>
        bindR (bindR (P.truth eager w5) fun b w6 =>
            if b = true then bindR (P.meth (w6.af i).loop .isRunning [] w6) fun x w7 => P.truth x w7
            else (w6, .ok false)) fun go w8 =>
        if go = true then
          (match (eagerStart P i w8).2 with
            | .ok _ => fun (x : CW) => ((x, .ok ()) : CW × Except V Unit)
            | .error e => fun (x : CW) => ((x.setTK i { x.tk i with logDestroy := false }, .error e) : CW × Except V Unit))
            (eagerStart P i w8).1
        else bindR (callSoonStep P i [] w8) fun _ w9 => registerTask (.afut i) w9)

theorem modW_run' (f : CW → CW) (w : CW) : modW f w = (f w, .ok ()) := rfl
theorem newCtx_run' (w : CW) : newCtx w = ({ w with nctx := w.nctx + 1 }, .ok (.ctx w.nctx)) := rfl

theorem eagerCatch_run (i : Nat) (x : CW × Except V Unit) :
    (match x.2 with
      | .ok _ => (pure () : M Unit)
      | .error e => do
        modTK i fun t => { t with logDestroy := false }
        raise e) x.1 =
    match x.2 with
      | .ok _ => (x.1, .ok ())
      | .error e => (x.1.setTK i { x.1.tk i with logDestroy := false }, .error e) := by
  rcases x with ⟨_, _ | _⟩ <;> rfl

theorem initT_general : InitT := by
  intro P w i coro loop name context eager
  have hcap : ∀ {α} (m : M α) (x : CW), capture m x = ((m x).1, .ok (m x).2) := fun _ _ => rfl
  simp only [taskInit, run_bind, run_ite, hcap, getAF_run, getTK_run, modTK_run, modAF_run, bindR_ok,
    bindR_assoc, bindR_ite, M.pure_run, getW_run, setTK_tk_same, setTK_setTK, setTK_af]
  rcases h : afInit P i loop w with ⟨w1, e | u⟩
  · rfl
  · simp only [h, bindR_ok]
    by_cases hs : (w1.af i).srcTb.isEmpty = true <;> by_cases hc : isCoroutine coro = true <;>
      simp only [hs, hc, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Bool.true_eq_false,
        bindR_ite, bindR_assoc, bindR_ok, setTK_tk_same, setTK_setTK, setTK_af, setAF_tk', setAF_af_same]
    all_goals by_cases hn : name = .none <;> by_cases hx : context = .none <;>
      by_cases hy : isCtx context = true <;>
      simp only [hn, hx, hy, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, modW_run', newCtx_run',
        bindR_ok, bindR_ite, bindR_assoc, setTK_tk_same, setTK_setTK, setTK_af, raiseNew_run, raisedNew,
        bindR_raisedNew, getW_run, M.pure_run, modTK_run, Bool.not_true, Bool.not_false]
    all_goals (try rfl)

/-- The world after `Future.__init__(self, loop=l)` on a fresh object `i` whose loop is not in
debug mode: `_loop = l`, a new empty `_callbacks` list. -/
def CW.futInit (w : CW) (i l : Nat) : CW :=
  let a : AF := { w.af i with loop := .loop l, cbs := some w.ncbl }
  { w with af := upd w.af i a, cbl := upd w.cbl w.ncbl [], ncbl := w.ncbl + 1 }

/-- `Task.__init__` for the difftest's classes (see `InitT`): a non-coroutine, a plain
coroutine with default name and context, and a non-`Context` context. -/
def InitConcreteT : Prop :=
  ∀ (n : Nat) (w : CW) (i l k : Nat), (w.af i).loop = .none → (w.af i).srcTb = [] →
    (w.lp l).closed = false →
    taskInit (opsT (n + 3)) i (.int 5) (.loop l) .none .none (.bool false) w =
      raisedNew ((w.futInit i l).setTK i { w.tk i with logDestroy := false }) .typeE
        [.str "a coroutine was expected, got 5"] ∧
    taskInit (opsT (n + 3)) i (.coro k) (.loop l) .none (.int 7) (.bool false) w =
      (let t : TK := { w.tk i with name := .str s!"Task-{w.nameCtr}", ncancel := 0, mustCancel := false, waiter := .none, coro := .coro k, logDestroy := false }
       raisedNew ({ w.futInit i l with nameCtr := w.nameCtr + 1 }.setTK i t) .typeE
        [.str "a contextvars.Context was expected, got int"]) ∧
    ((w.tk i).isTask = true → w.sched = [] →
    taskInit (opsT (n + 3)) i (.coro k) (.loop l) .none .none (.bool false) w =
      (let t : TK := { w.tk i with name := .str s!"Task-{w.nameCtr}", ncancel := 0, mustCancel := false, waiter := .none, coro := .coro k, ctx := .ctx w.nctx }
       let h : Hd := { fn := .bound (.afut i) .step, args := [], ctx := .ctx w.nctx, ts := false }
       let w1 := w.futInit i l
       (({ w1 with nameCtr := w.nameCtr + 1, nctx := w.nctx + 1, sched := [.afut i], lp := upd w1.lp l { w1.lp l with ready := (w1.lp l).ready ++ [h] } } : CW).setTK i t, .ok ())))

theorem initConcreteT_proven : InitConcreteT := by
  intro n w i l k hl hsrc hc
  refine ⟨?_, ?_, fun ht hs => ?_⟩
  all_goals rw [initT_general]
  all_goals simp [afInit, getAF, getW, bind, pure, hl, modAF, newCbl, methT, truth0, isCoroutine,
    isCtx, raisedNew, bindR, CW.futInit, CW.setAF, CW.setTK, hsrc, typeName, repr0, reprT,
    intReprRaises_five, callSoonStep_run, callSoon0_open, hc, registerTask, wsChk, upd_upd,
    show Int.repr 5 = "5" from rfl, loopCallSoon, getLp, modLp]
  all_goals try simp [hs, ht, CW.withExc, upd_upd, weakrefable, unhashOf, unhash1, keyEq, numV, getW,
    bind, pure, modW]

end PyLean.AsyncioFut.H

namespace PyLean.AsyncioFut.H

/-- `__step_run_and_handle_result`: the whole body (`StepRunT`) with its `else:` part
(`HandleResultSpec`). -/
def StepRunFullT : Prop := StepRunT ∧ HandleResultSpec
theorem stepRunFullT_proven : StepRunFullT := ⟨stepRunT_proven, handleResultSpec_proven⟩

/-- `Task.__init__`: the whole body for every `Ops` (`InitT`) and the difftest instances
(`InitConcreteT`). -/
def InitFullT : Prop := InitT ∧ InitConcreteT
theorem initFullT_proven : InitFullT := ⟨initT_general, initConcreteT_proven⟩

end PyLean.AsyncioFut.H
