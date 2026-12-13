import PyLean.AsyncioFut.HRepr
import PyLean.AsyncioFut.TaskOps

/-!
# `Task` methods and the task registry functions (`Lib/asyncio/tasks.py`), whole bodies

As in `HMod.lean`: for every `Ops` (every receiver class, override, raising or re-entrant user
code), the exact sequence of calls and how each outcome is used, with every world change spelled
out; then, for the difftest's classes (`opsT`), results and new worlds in primitive terms for the
cases that distinguish the body from plausible wrong ones.
-/

set_option linter.unusedSimpArgs false

namespace PyLean.AsyncioFut.H

@[simp] theorem opsT_meth (n : Nat) : (opsT (n + 1)).meth = methT (opsT n) := rfl
@[simp] theorem opsT_callF (n : Nat) : (opsT (n + 1)).callF = callF0 (opsT n) := rfl
@[simp] theorem opsT_repr (n : Nat) : (opsT (n + 1)).repr = reprT (opsT n) := rfl
@[simp] theorem opsT_truth (n : Nat) : (opsT n).truth = truth0 := by cases n <;> rfl
@[simp] theorem opsT_getA (n : Nat) : (opsT n).getA = getA0 := by cases n <;> rfl
@[simp] theorem opsT_setA (n : Nat) : (opsT n).setA = setAT := by cases n <;> rfl

/-- Close the pointwise goals `simp [upd, funext_iff]` leaves: split every `if` and simplify. -/
macro "tfin" : tactic => `(tactic| (all_goals first
  | rfl
  | (intro x; repeat' split) <;> simp_all
  | (refine ⟨fun x => ?_, fun x => ?_⟩ <;> repeat' split) <;> simp_all
  | (refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩ <;> repeat' split) <;> simp_all))

/-- The world with task attributes `t` for object `i`. -/
def CW.setTK (w : CW) (i : Nat) (t : TK) : CW := { w with tk := upd w.tk i t }

@[simp] theorem getTK_run (i : Nat) (w : CW) : getTK i w = (w, .ok (w.tk i)) := rfl
@[simp] theorem modTK_run (i : Nat) (g : TK → TK) (w : CW) :
    modTK i g w = (w.setTK i (g (w.tk i)), .ok ()) := rfl
@[simp] theorem setTK_tk_same (w : CW) (i : Nat) (t : TK) : (w.setTK i t).tk i = t := by
  simp [CW.setTK]
@[simp] theorem setTK_af (w : CW) (i : Nat) (t : TK) : (w.setTK i t).af = w.af := rfl
@[simp] theorem setAF_tk (w : CW) (i : Nat) (x : AF) : (w.setAF i x).tk = w.tk := rfl
@[simp] theorem setTK_setTK (w : CW) (i : Nat) (t u : TK) : (w.setTK i t).setTK i u = w.setTK i u := by
  simp only [CW.setTK, upd_upd]

/-! ## `Task.set_result`, `Task.set_exception` -/

/-- **`Task.set_result`** (`tasks.py:152-153`) and **`Task.set_exception`** (`:155-156`). For
every world and argument: a fresh `RuntimeError` with exactly the source's message is raised and
nothing else changes (in particular the task's state, result and exception are untouched, which
`Future.set_result`, the method these override, would change). Checked on 3.15.2 for every
dispatch through `opsT`: the argument is ignored. -/
def SetResultT : Prop :=
  (∀ w : CW, taskSetResult w = raisedNew w .runtime [.str "Task does not support set_result operation"]) ∧
  (∀ (n : Nat) (w : CW) (i : Nat) (v : V), (w.tk i).isTask = true →
    (opsT (n + 1)).meth (.afut i) .setResult [v] w =
      raisedNew w .runtime [.str "Task does not support set_result operation"])

def SetExceptionT : Prop :=
  (∀ w : CW, taskSetException w =
    raisedNew w .runtime [.str "Task does not support set_exception operation"]) ∧
  (∀ (n : Nat) (w : CW) (i : Nat) (v : V), (w.tk i).isTask = true →
    (opsT (n + 1)).meth (.afut i) .setException [v] w =
      raisedNew w .runtime [.str "Task does not support set_exception operation"])

theorem setResultT_proven : SetResultT := by
  refine ⟨fun w => rfl, fun n w i v h => ?_⟩
  simp [methT, h, taskSetResult, bind]

theorem setExceptionT_proven : SetExceptionT := by
  refine ⟨fun w => rfl, fun n w i v h => ?_⟩
  simp [methT, h, taskSetException, bind]

/-! ## `Task.cancel` -/

/-- **`Task.cancel(msg)`** (`tasks.py:192-232`). For every `Ops`, world, task and message: the
future flag `_log_traceback` is cleared first (the property setter of `futures.py:120-124`, given
`False`); then `self.done()` (through `type(self)`) and its truth; if true, `False` is returned;
otherwise `_num_cancels_requested` grows by 1 before anything else runs; if `_fut_waiter` is not
`None`, `_fut_waiter.cancel(msg=msg)` and the truth of its result are computed (either may
raise, leaving the count raised; either may change any part of the world); a true result returns
`True` and touches nothing more; otherwise (no waiter, or a false result) `_must_cancel` is set,
`_cancel_message` becomes `msg` and `True` is returned.

For the difftest's classes (`opsT`): a done task (`FINISHED` or `CANCELLED`) only clears the flag
and returns `False`; a pending task with no waiter returns `True` with the count raised,
`_must_cancel` set and the message stored; a pending task waiting on a pending plain future `j`
with no callbacks cancels it (`CANCELLED`, message `msg`) and returns `True` without setting
`_must_cancel` or its own message; waiting on a done plain future `j`, whose `cancel()` returns
`False` (and clears `j`'s flag), it sets `_must_cancel` and the message. -/
def CancelT : Prop :=
  (∀ (P : Ops) (w : CW) (i : Nat) (msg : V),
    taskCancel P i msg w =
      bindR (P.meth (.afut i) .done [] (w.setAF i { w.af i with logTb := false })) fun d w2 =>
      bindR (P.truth d w2) fun b w3 =>
      if b then (w3, .ok (.bool false)) else
      let w4 := w3.setTK i { w3.tk i with ncancel := (w3.tk i).ncancel + 1 }
      bindR (if (w4.tk i).waiter ≠ .none then
          bindR (P.meth (w4.tk i).waiter .cancel [msg] w4) fun r w5 => P.truth r w5
        else (w4, .ok false)) fun c w6 =>
      if c then (w6, .ok (.bool true))
      else ((w6.setTK i { w6.tk i with mustCancel := true }).setAF i
              { w6.af i with cancelMsg := msg }, .ok (.bool true))) ∧
  (∀ (n : Nat) (w : CW) (i : Nat) (msg : V), (w.tk i).isTask = true → (w.af i).st ≠ .pending →
    (opsT (n + 2)).meth (.afut i) .cancel [msg] w =
      (w.setAF i { w.af i with logTb := false }, .ok (.bool false))) ∧
  (∀ (n : Nat) (w : CW) (i : Nat) (msg : V), (w.tk i).isTask = true → (w.af i).st = .pending →
    (w.tk i).waiter = .none →
    (opsT (n + 2)).meth (.afut i) .cancel [msg] w =
      ((w.setTK i { w.tk i with ncancel := (w.tk i).ncancel + 1, mustCancel := true }).setAF i
        { w.af i with logTb := false, cancelMsg := msg }, .ok (.bool true))) ∧
  (∀ (n : Nat) (w : CW) (i j r : Nat) (msg : V), (w.tk i).isTask = true → (w.af i).st = .pending →
    (w.tk i).waiter = .afut j → j ≠ i → (w.tk j).isTask = false → (w.af j).st = .pending →
    (w.af j).cbs = some r → w.cbl r = [] →
    (opsT (n + 3)).meth (.afut i) .cancel [msg] w =
      (((w.setAF i { w.af i with logTb := false }).setTK i
          { w.tk i with ncancel := (w.tk i).ncancel + 1 }).setAF j
        { w.af j with logTb := false, st := .cancelled, cancelMsg := msg }, .ok (.bool true))) ∧
  (∀ (n : Nat) (w : CW) (i j : Nat) (msg : V), (w.tk i).isTask = true → (w.af i).st = .pending →
    (w.tk i).waiter = .afut j → j ≠ i → (w.tk j).isTask = false → (w.af j).st ≠ .pending →
    (opsT (n + 3)).meth (.afut i) .cancel [msg] w =
      ((((w.setAF i { w.af i with logTb := false }).setTK i
          { w.tk i with ncancel := (w.tk i).ncancel + 1, mustCancel := true }).setAF j
        { w.af j with logTb := false }).setAF i
        { w.af i with logTb := false, cancelMsg := msg }, .ok (.bool true)))

theorem cancelT_proven : CancelT := by
  refine ⟨fun P w i msg => ?_, fun n w i msg ht hs => ?_, fun n w i msg ht hs hw => ?_,
    fun n w i j r msg ht hs hw hji hj hjs hc hr => ?_, fun n w i j msg ht hs hw hji hj hjs => ?_⟩
  · simp only [taskCancel, run_bind, run_ite, bindR_ok, bindR_ite, M.pure_run, modAF_run,
      modTK_run, getTK_run, setTK_tk_same, Bool.false_eq_true, ↓reduceIte, bindR_assoc, setTK_af]
  · simp [taskCancel, methT, ht, meth0, afDone, hs, truth0, bind, pure, CW.setAF, CW.setTK]
  · simp [taskCancel, methT, ht, meth0, afDone, hs, hw, truth0, bind, pure, CW.setAF, CW.setTK,
      upd, funext_iff]
    tfin
  · simp [taskCancel, methT, ht, hj, hji, hji.symm, meth0, afDone, hs, hjs, hw, truth0, bind, pure,
      afCancel, afSchedule, hc, hr, CW.setAF, CW.setTK, upd, funext_iff]
    tfin
  · simp [taskCancel, methT, ht, hj, hji, hji.symm, meth0, afDone, hs, hjs, hw, truth0, bind, pure,
      afCancel, CW.setAF, CW.setTK, upd, funext_iff]
    tfin

/-! ## `Task.set_name` -/

/-- **`Task.set_name(value)`** (`tasks.py:149-150`): `self._name = str(value)`, with `str()` as
`PyObject_Str` (`Objects/object.c:801-838`). For every `Ops`, world and value: an exact `str` is
stored as is, running nothing; otherwise `type(value).__str__(value)` runs (it may raise, which
leaves the name unchanged, or change the world); a `str` result is stored, any other result
raises `TypeError('<type>.__str__() must return a str, not <type>')` without storing; `None` is
returned.

For the difftest's classes (`opsT`): an `int` is stored as its decimal text; `CB(k)` whose
`__str__` raises leaves the name; `Co(k)`, whose `__str__` returns the `int` `k`, raises
`TypeError('Co.__str__() must return a str, not int')`. -/
def SetNameT : Prop :=
  (∀ (P : Ops) (w : CW) (i : Nat) (v : V),
    taskSetName P i v w =
      match v with
      | .str s => (w.setTK i { w.tk i with name := .str s }, .ok .none)
      | _ => bindR (P.meth v .toStr [] w) fun r w1 =>
        match r with
        | .str s => (w1.setTK i { w1.tk i with name := .str s }, .ok .none)
        | r => raisedNew w1 .typeE
            [.str s!"{qualTypeName w1 v}.__str__() must return a str, not {qualTypeName w1 r}"]) ∧
  (∀ (n : Nat) (w : CW) (i : Nat) (k : Int), intReprRaises w.maxStrDigits k = false →
    taskSetName (opsT (n + 1)) i (.int k) w =
      (w.setTK i { w.tk i with name := .str (toString k) }, .ok .none)) ∧
  (∀ (n : Nat) (w : CW) (i k : Nat) (c : ECls), w.raisers.lookup k = some c →
    taskSetName (opsT (n + 1)) i (.ucb k) w = raisedNew w c []) ∧
  (∀ (n : Nat) (w : CW) (i k : Nat),
    taskSetName (opsT (n + 1)) i (.coro k) w =
      raisedNew w .typeE [.str "Co.__str__() must return a str, not int"])

theorem setNameT_proven : SetNameT := by
  refine ⟨fun P w i v => ?_, fun n w i k hk => ?_, fun n w i k c hc => ?_, fun n w i k => ?_⟩
  · cases v <;> simp only [taskSetName, pyStr, run_bind, M.pure_run, bindR_ok, modTK_run] <;>
      (try rfl) <;>
      (rcases P.meth _ .toStr [] w with ⟨w1, e | r⟩ <;> (try rfl) <;> cases r <;> rfl)
  · simp [taskSetName, pyStr, methT, str0, hk, bind, pure]
  · simp [taskSetName, pyStr, methT, str0, hc, bind, pure, raisedNew]
  · simp [taskSetName, pyStr, methT, str0, bind, pure, raisedNew, qualTypeName, typeModule,
      typeName]

/-! ## `Task.__del__` -/

/-- **`Task.__del__`** (`tasks.py:124-133`). For every `Ops`, world and task: when the state is
`PENDING` and `_log_destroy_pending` is true, `self._loop.call_exception_handler(context)` runs
with the dict `{'task': self, 'message': 'Task was destroyed but it is pending!'}` plus
`'source_traceback'` when `_source_traceback` is non-empty (its exception propagates and skips the
rest); then `Future.__del__` (`super().__del__()`, `futures.py:98-112`) runs on the world left.

For the difftest's classes (`opsT`): a pending task whose `_log_destroy_pending` is true and whose
`_log_traceback` is false, on loop `l`, hands exactly that dict (without `'source_traceback'` when
there is none) to its loop and returns `None`; a pending task with `_log_destroy_pending` false
and a done one with `_log_traceback` false do nothing; a done task with `_log_traceback` true
hands the loop only `Future.__del__`'s dict (`'T exception was never retrieved'`). -/
def DelT : Prop :=
  (∀ (P : Ops) (w : CW) (i : Nat),
    taskDel P i w =
      bindR (if (w.af i).st = .pending ∧ (w.tk i).logDestroy = true then
          bindR (P.meth (w.af i).loop .callExceptionHandler
            [.tdctx (.afut i) (if (w.af i).srcTb.isEmpty then none else some (w.af i).srcTb)] w)
            fun _ w1 => (w1, .ok ())
        else (w, .ok ())) fun _ w2 => afDel P i w2) ∧
  (∀ (n : Nat) (w : CW) (i l : Nat), (w.af i).loop = .loop l → (w.af i).st = .pending →
    (w.tk i).logDestroy = true → (w.af i).logTb = false →
    taskDel (opsT (n + 1)) i w =
      ({ w with lp := upd w.lp l { w.lp l with handled := (w.lp l).handled ++
          [.tdctx (.afut i) (if (w.af i).srcTb.isEmpty then none else some (w.af i).srcTb)] } },
       .ok .none)) ∧
  (∀ (n : Nat) (w : CW) (i : Nat), (w.af i).logTb = false →
    ((w.af i).st ≠ .pending ∨ (w.tk i).logDestroy = false) →
    taskDel (opsT (n + 1)) i w = (w, .ok .none)) ∧
  (∀ (n : Nat) (w : CW) (i l : Nat), (w.af i).loop = .loop l → (w.af i).st ≠ .pending →
    (w.af i).logTb = true →
    taskDel (opsT (n + 1)) i w =
      ({ w with lp := upd w.lp l { w.lp l with handled := (w.lp l).handled ++
          [.ehctx s!"{(w.af i).name} exception was never retrieved" (w.af i).exc (.afut i)
            (if (w.af i).srcTb.isEmpty then none else some (w.af i).srcTb)] } },
       .ok .none))

theorem delT_proven : DelT := by
  refine ⟨fun P w i => ?_, fun n w i l hl hs hd hlt => ?_, fun n w i hlt h => ?_,
    fun n w i l hl hs hlt => ?_⟩
  · simp only [taskDel, run_bind, run_ite, bindR_ok, bindR_ite, M.pure_run, getAF_run, getTK_run,
      bindR_assoc]
  · simp [taskDel, hl, hs, hd, hlt, methT, meth0, afDel, bind, pure, getLp, modLp]
  · rcases h with h | h
    · simp [taskDel, h, hlt, afDel, bind, pure]
    · simp [taskDel, h, hlt, afDel, bind, pure]
  · simp [taskDel, hl, hs, hlt, methT, meth0, afDel, bind, pure, getLp, modLp]

/-! ## `create_task` -/

/-- **`create_task(coro, **kwargs)`** (`tasks.py:398-404`). For every `Ops`, world, coroutine and
keyword arguments: `events.get_running_loop()` raises `RuntimeError('no running event loop')`
when no loop is running (the coroutine is not touched); otherwise `loop.create_task(coro,
**kwargs)` is called on the running loop with the same keywords, in order, and its result or
exception is the outcome. -/
def CreateTaskT : Prop :=
  ∀ (P : Ops) (w : CW) (coro : V) (kws : List (String × V)),
    createTask P coro kws w =
      if w.running = .none then raisedNew w .runtime [.str "no running event loop"]
      else P.meth w.running (.createTask (kws.map (·.1))) (coro :: kws.map (·.2)) w

theorem createTaskT_proven : CreateTaskT := by
  intro P w coro kws
  simp only [createTask, getRunningLoop, run_bind, getW_run, bindR_ok]
  split <;> rfl

end PyLean.AsyncioFut.H
