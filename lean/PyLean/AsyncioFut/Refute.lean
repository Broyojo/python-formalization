import PyLean.AsyncioFut.Model

/-!
# Properties of both twins, and the refutations

Every property quantifies over every program, hook script, coroutine script and `__eq__`
relation (`Reach`), so it covers every run of user code whose side effects are operations of
`Model.lean`.
-/

namespace PyLean.AsyncioFut

/-- The world a program starts from: empty loops, the given scripts, the given `__eq__`. -/
def start (script : List Act) (coros : List (List CoAct)) (eqv : Nat → Nat → Bool) : World :=
  { script, coros, eqv }

/-- The worlds programs reach. -/
def Reach (w : World) : Prop :=
  ∃ fuel ops script coros eqv, w = runProg fuel ops (start script coros eqv)

def idEq (a b : Nat) : Bool := a == b

def grpEq (g : List Nat) (a b : Nat) : Bool := g.getD a a == g.getD b b

/-! ### A done future's outcome is final -/

/-- **A future's outcome never changes once it is done.** `set_result`, `set_exception` and
`cancel` document "If the future is already done when this method is called, raises
InvalidStateError" / "If the future is already done or cancelled, return False"
(`futures.py:157-161, 262-265, 274-277`; the C methods carry the same docstrings). The ghost records `(state, _result, _exception)` when the state first
leaves `PENDING` (`Fut.withSt`); the property says every done future of flavour `fl`, in every
reachable world, still has that outcome. -/
def OutcomeFinal (fl : Flav) : Prop :=
  ∀ w, Reach w → ∀ f, (w.fut f).flav = fl → (w.fut f).st ≠ .pending →
    (w.fut f).ghost = some ((w.fut f).st, (w.fut f).result, (w.fut f).exc)

def OutcomeFinalC : Prop := OutcomeFinal .c
def OutcomeFinalPy : Prop := OutcomeFinal .py

/-- `set_exception(U0)` where `U0.__init__` calls `fut.set_result(7)`: the pure-Python
`set_exception` checked the state before calling the class (`futures.py:279-282`) and does not
check again, so it overwrites the finished future's outcome with the exception. -/
def ceOutOps : List Op := [.new .py 0, .setException 0 (.cls (.user 0))]
def ceOutScript : List Act := [{ ops := [.setResult 0 (.int 7)] }]

theorem ceOut_eval :
    ((runProg 5 ceOutOps (start ceOutScript [] idEq)).fut 0).flav = .py ∧
    ((runProg 5 ceOutOps (start ceOutScript [] idEq)).fut 0).st ≠ .pending ∧
    ((runProg 5 ceOutOps (start ceOutScript [] idEq)).fut 0).ghost ≠
      some (((runProg 5 ceOutOps (start ceOutScript [] idEq)).fut 0).st,
        ((runProg 5 ceOutOps (start ceOutScript [] idEq)).fut 0).result,
        ((runProg 5 ceOutOps (start ceOutScript [] idEq)).fut 0).exc) := by
  decide +kernel

theorem outcomeFinalPy_refuted : ¬ OutcomeFinalPy := fun h => by
  have ⟨h1, h2, h3⟩ := ceOut_eval
  exact h3 (h _ ⟨5, ceOutOps, ceOutScript, [], idEq, rfl⟩ 0 h1 h2)

/-! ### No registered callback is lost -/

/-- **A done callback registered on a pending future is scheduled when the future completes,
unless `remove_done_callback` removed it.** `add_done_callback`: "Add a callback to be run when
the future becomes done" (`futures.py:230-235`);
`remove_done_callback`: "Remove all instances of a callback from the 'call when done' list"
(`futures.py:246-249`; the C methods carry the same docstrings). Ghosts: `regs` lists every
`(future, registration)` stored on a pending future, `sched` every registration `call_soon`
accepted, `cmpd` every registration a `remove_done_callback` compared equal to its argument.
Runs where some `loop.call_soon` raised are excluded (both twins then drop the remaining
callbacks by design, `_asynciomodule.c:459-463, 488-491`, `futures.py:181-183`). -/
def NoLostCallback (fl : Flav) : Prop :=
  ∀ w, Reach w → w.csFail = false → ∀ f rid, (f, rid) ∈ w.regs → (w.fut f).flav = fl →
    (w.fut f).st ≠ .pending → rid ∈ w.sched ∨ rid ∈ w.cmpd

def NoLostCallbackC : Prop := NoLostCallback .c
def NoLostCallbackPy : Prop := NoLostCallback .py

/-- `CB(1) == CB(2)` (groups `[0, 1, 1, 3]`). C future with `fut_callback0 = CB(0)`,
`fut_callbacks = [CB(1)]`; `remove_done_callback(CB(2))` takes the one-element path
(`_asynciomodule.c:1171-1190`): during `CB(1).__eq__`, `add_done_callback(CB(3))` appends to
`fut_callbacks`; the comparison answers true and `Py_CLEAR(self->fut_callbacks)` (`:1185`) drops the
whole list, `CB(3)` included, though `CB(3)` was never compared. `set_result` then schedules
only `CB(0)`. -/
def ceLostCOps : List Op :=
  [.new .c 0, .addCb 0 0, .addCb 0 1, .removeCb 0 2, .setResult 0 .none]
def ceLostCScript : List Act := [{}, { ops := [.addCb 0 3] }]

theorem ceLostC_eval :
    (runProg 5 ceLostCOps (start ceLostCScript [] (grpEq [0, 1, 1, 3]))).csFail = false ∧
    (0, 2) ∈ (runProg 5 ceLostCOps (start ceLostCScript [] (grpEq [0, 1, 1, 3]))).regs ∧
    ((runProg 5 ceLostCOps (start ceLostCScript [] (grpEq [0, 1, 1, 3]))).fut 0).flav = .c ∧
    ((runProg 5 ceLostCOps (start ceLostCScript [] (grpEq [0, 1, 1, 3]))).fut 0).st ≠ .pending ∧
    2 ∉ (runProg 5 ceLostCOps (start ceLostCScript [] (grpEq [0, 1, 1, 3]))).sched ∧
    2 ∉ (runProg 5 ceLostCOps (start ceLostCScript [] (grpEq [0, 1, 1, 3]))).cmpd := by
  decide +kernel

theorem noLostCallbackC_refuted : ¬ NoLostCallbackC := fun h => by
  have ⟨h1, h2, h3, h4, h5, h6⟩ := ceLostC_eval
  rcases h _ ⟨5, ceLostCOps, ceLostCScript, [], _, rfl⟩ h1 0 2 h2 h3 h4 with h | h
  · exact h5 h
  · exact h6 h

/-- Python future with callbacks `[CB(0), CB(1), CB(2)]`; `remove_done_callback(CB(3))` walks the
live list (`futures.py:251-253`). While comparing `CB(1)`, its `__eq__` calls
`remove_done_callback(CB(0))`, which rewrites the list to `[CB(1), CB(2)]` in place, and answers
true. The outer walk stops at index 2 (the list is now shorter), never sees `CB(2)`, and writes
back `[CB(0)]` (`:254-256`): `CB(2)` is dropped (and `CB(0)`, which the inner call removed, is
back). -/
def ceLostPyOps : List Op :=
  [.new .py 0, .addCb 0 0, .addCb 0 1, .addCb 0 2, .removeCb 0 3, .setResult 0 .none]
def ceLostPyScript : List Act := [{}, { ops := [.removeCb 0 0], out := .ret true }]

theorem ceLostPy_eval :
    (runProg 5 ceLostPyOps (start ceLostPyScript [] idEq)).csFail = false ∧
    (0, 2) ∈ (runProg 5 ceLostPyOps (start ceLostPyScript [] idEq)).regs ∧
    ((runProg 5 ceLostPyOps (start ceLostPyScript [] idEq)).fut 0).flav = .py ∧
    ((runProg 5 ceLostPyOps (start ceLostPyScript [] idEq)).fut 0).st ≠ .pending ∧
    2 ∉ (runProg 5 ceLostPyOps (start ceLostPyScript [] idEq)).sched ∧
    2 ∉ (runProg 5 ceLostPyOps (start ceLostPyScript [] idEq)).cmpd := by
  decide +kernel

theorem noLostCallbackPy_refuted : ¬ NoLostCallbackPy := fun h => by
  have ⟨h1, h2, h3, h4, h5, h6⟩ := ceLostPy_eval
  rcases h _ ⟨5, ceLostPyOps, ceLostPyScript, [], _, rfl⟩ h1 0 2 h2 h3 h4 with h | h
  · exact h5 h
  · exact h6 h

/-! ### `set_result(v)` then `result()` returns `v` -/

/-- **After `set_result(v)` succeeds, `result()` returns `v`** (`futures.py:199-213, 259-271`:
"Mark the future done and set its result", "Return the result this future represents"), for
every future of flavour `fl` that is not a task, in every reachable world. -/
def ResultAfterSet (fl : Flav) : Prop :=
  ∀ w, Reach w → ∀ f v n, f < w.futs.length → (w.fut f).flav = fl → (w.fut f).task = none →
    (runOp n (.setResult f v) w).2 = .ok .none →
    (runOp n (.result f) (runOp n (.setResult f v) w).1).2 = .ok v

def ResultAfterSetC : Prop := ResultAfterSet .c
def ResultAfterSetPy : Prop := ResultAfterSet .py

/-- `set_exception(42)` on a pure-Python future stores `42` in `_exception` and only then fails
on `42.__traceback__` (`futures.py:290-291`); the future stays pending, `set_result(1)`
succeeds, and `result()` raises `AttributeError` from `42.with_traceback` (`:211-212`). -/
def ceResOps : List Op := [.new .py 0, .setException 0 (.int 42)]

theorem ceRes_eval :
    0 < (runProg 5 ceResOps (start [] [] idEq)).futs.length ∧
    ((runProg 5 ceResOps (start [] [] idEq)).fut 0).flav = .py ∧
    ((runProg 5 ceResOps (start [] [] idEq)).fut 0).task = none ∧
    (runOp 5 (.setResult 0 (.int 1)) (runProg 5 ceResOps (start [] [] idEq))).2 = .ok .none ∧
    (runOp 5 (.result 0)
      (runOp 5 (.setResult 0 (.int 1)) (runProg 5 ceResOps (start [] [] idEq))).1).2 ≠
      .ok (.int 1) := by
  decide +kernel

theorem resultAfterSetPy_refuted : ¬ ResultAfterSetPy := fun h => by
  have ⟨h1, h2, h3, h4, h5⟩ := ceRes_eval
  exact h5 (h _ ⟨5, ceResOps, [], [], idEq, rfl⟩ 0 (.int 1) 5 h1 h2 h3 h4)

/-! ### The twins agree -/

/-- Give every flavour argument of an operation the flavour `to`. -/
def Op.withFl (to : Flav) : Op → Op
  | .new _ l => .new to l
  | .newUninit _ => .newUninit to
  | .newTask _ c l => .newTask to c l
  | .enterTask _ l o => .enterTask to l o
  | .leaveTask _ l o => .leaveTask to l o
  | .swapTask _ l o => .swapTask to l o
  | .currentTask _ l => .currentTask to l
  | o => o

/-- **The C and Python twins behave the same on `ops`**: the program run on
`_CFuture`/`_CTask` (and the `_c_*` current-task functions) and on `_PyFuture`/`_PyTask` (and
`_py_*`) gives the same log: every operation's result or exception, every coroutine input, every
loop-handler error. `asyncio.futures` keeps the pure-Python class as `_PyFuture` "for testing
purposes" (`futures.py:305-306`) and `tasks.py:1135-1153` swaps the C functions in for the Python
ones; the C module is an accelerator of the same API. -/
def TwinAgree (ops : List Op) : Prop :=
  ∀ fuel script coros eqv,
    (runProg fuel (ops.map (Op.withFl .c)) (start script coros eqv)).log =
      (runProg fuel (ops.map (Op.withFl .py)) (start script coros eqv)).log

/-- Operations on plain futures only (no task, no current-task function). -/
def Op.futureOnly : Op → Bool
  | .newTask .. | .cancelling _ | .uncancel _ | .getMustCancel _ | .getFutWaiter _
  | .enterTask .. | .leaveTask .. | .swapTask .. | .currentTask .. => false
  | _ => true

/-- The current-task functions only. -/
def Op.currentOnly : Op → Bool
  | .enterTask .. | .leaveTask .. | .swapTask .. | .currentTask .. => true
  | _ => false

/-- Every operation of the program and of the user code it runs satisfies `p`. -/
def AllOps (p : Op → Bool) (ops : List Op) (script : List Act) : Prop :=
  (∀ o ∈ ops, p o = true) ∧ ∀ a ∈ script, ∀ o ∈ a.ops, p o = true

/-- The twins agree on every program of plain `Future` operations (`__await__` included) whose
user code also only touches futures. -/
def TwinAgreeFuture : Prop :=
  ∀ ops fuel script coros eqv, AllOps Op.futureOnly ops script →
    (runProg fuel (ops.map (Op.withFl .c)) (start script coros eqv)).log =
      (runProg fuel (ops.map (Op.withFl .py)) (start script coros eqv)).log

/-- Iterate `await`'s iterator after the future finished: `FutureIter` still holds the future and
returns its result again (`_asynciomodule.c:1825-1850`); the generator `Future.__await__` is
exhausted and stops with `None` (`futures.py:296-302`). -/
def ceTwinAwait : List Op :=
  [.new .c 0, .iter 0, .iterNext 0, .setResult 0 (.int 5), .iterNext 0, .iterNext 0]

theorem ceTwinAwait_eval :
    (runProg 5 (ceTwinAwait.map (Op.withFl .c)) (start [] [] idEq)).log ≠
      (runProg 5 (ceTwinAwait.map (Op.withFl .py)) (start [] [] idEq)).log := by
  decide +kernel

theorem twinAgreeFuture_refuted : ¬ TwinAgreeFuture := fun h =>
  ceTwinAwait_eval (h ceTwinAwait 5 [] [] idEq ⟨by decide, by simp⟩)

/-- The twins agree on every program (tasks included). -/
def TwinAgreeTask : Prop := ∀ ops, TwinAgree ops

/-- A task whose coroutine yields the task itself (a bare `yield`, not `await`): C checks
`result == task` first (`_asynciomodule.c:3206-3209, 3416-3419`) and throws "Task cannot await on itself";
Python checks `_asyncio_future_blocking` first (`tasks.py:318-347`) and throws "yield was used
instead of yield from". The coroutine receives different exceptions. -/
def ceTwinStep : List Op := [.newTask .c 0 0, .runOne 0, .runOne 0]
def ceTwinStepCoro : List (List CoAct) := [[{ resp := .yld (.fut 0) }]]

theorem ceTwinStep_eval :
    (runProg 5 (ceTwinStep.map (Op.withFl .c)) (start [] ceTwinStepCoro idEq)).log ≠
      (runProg 5 (ceTwinStep.map (Op.withFl .py)) (start [] ceTwinStepCoro idEq)).log := by
  decide +kernel

theorem twinAgreeTask_refuted : ¬ TwinAgreeTask := fun h =>
  ceTwinStep_eval (h ceTwinStep 5 [] ceTwinStepCoro idEq)

/-- The twins agree on every program of the current-task functions (`_enter_task`,
`_leave_task`, `_swap_current_task`, `current_task`). -/
def TwinAgreeCurrent : Prop :=
  ∀ ops fuel script coros eqv, AllOps Op.currentOnly ops script →
    (runProg fuel (ops.map (Op.withFl .c)) (start script coros eqv)).log =
      (runProg fuel (ops.map (Op.withFl .py)) (start script coros eqv)).log

/-- `_swap_current_task(loop, None)` with no current task: C returns `None`
(`_asynciomodule.c:2277-2295`); Python runs `del _current_tasks[loop]` and raises `KeyError`
(`tasks.py:1109-1115`). -/
def ceTwinSwap : List Op := [.swapTask .c 0 .none]

theorem ceTwinSwap_eval :
    (runProg 5 (ceTwinSwap.map (Op.withFl .c)) (start [] [] idEq)).log ≠
      (runProg 5 (ceTwinSwap.map (Op.withFl .py)) (start [] [] idEq)).log := by
  decide +kernel

theorem twinAgreeCurrent_refuted : ¬ TwinAgreeCurrent := fun h =>
  ceTwinSwap_eval (h ceTwinSwap 5 [] [] idEq ⟨by decide, by simp⟩)

end PyLean.AsyncioFut
