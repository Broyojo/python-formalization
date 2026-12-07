import PyLean.AsyncioFut.Model

/-!
# `Task.cancel` / `Task.uncancel` count cancellation requests
-/

namespace PyLean.AsyncioFut

/-- **`cancel()` on a pending task with no `_fut_waiter` returns `True` and adds one to
`cancelling()`, sets `_must_cancel` and stores the message; `uncancel()` right after it gives
the old count back and clears `_must_cancel` exactly when that count is 0.** `Task.cancelling`:
"Return the count of the task's cancellation requests. This count is incremented when .cancel()
is called and may be decremented using .uncancel()" (`tasks.py:234-239`); `uncancel`:
"Decrement the task's count of cancellation requests. ... Returns the remaining number of
cancellation requests" (`:242-249`).

Quantified over every world, every task state and every `cancel` hook (`co`, unused here because
there is no waiter). Hypotheses: the task is a live future of flavour `fl` (type invariant), it is
pending and has no waiter (the case the clause is about), and the counter is in
`[0, INT_MAX]`: the C field is an `int` (`_asynciomodule.c:64`) and the
count of `cancel()` calls less `uncancel()`s is never negative (type invariant). -/
def CancelCounts (fl : Flav) : Prop :=
  ∀ (R : Rn) (co : Obj → Obj → M Obj) (w : World) (t : Nat) (msg : Obj) (s : TaskSt),
    t < w.futs.length → (w.fut t).flav = fl → (w.fut t).st = .pending →
    (w.fut t).task = some s → s.waiter = .none → 0 ≤ s.numCancels → s.numCancels ≤ 2 ^ 31 - 1 →
    (taskCancel R co t msg w).2 = .ok (.bool true) ∧
    (taskUncancel t (taskCancel R co t msg w).1).2 = .ok (.int s.numCancels) ∧
    ((taskCancel R co t msg w).1.fut t).task.map (·.numCancels) = some (s.numCancels + 1) ∧
    ((taskCancel R co t msg w).1.fut t).cancelMsg = msg ∧
    ((taskUncancel t (taskCancel R co t msg w).1).1.fut t).task.map (·.mustCancel) =
      some (s.numCancels != 0)

def CancelCountsPy : Prop := CancelCounts .py
def CancelCountsC : Prop := CancelCounts .c

theorem cancelCountsPy_proven : CancelCountsPy := by
  intro R co w t msg s ht hfl hst htk hwt h0 h1
  simp only [World.fut] at hfl hst htk
  have hg : w.futs.getD t default = w.futs[t] := by simp [ht]
  rw [hg] at hfl hst htk
  have hp : 0 < s.numCancels + 1 := by omega
  simp [taskCancel, taskUncancel, getFut, getTask, modTask, modFut, read, modify', World.fut,
    List.getD_eq_getElem?_getD, ht, hfl, hst, htk, hwt, hp]
  split <;> simp_all [modify', read, List.getD_eq_getElem?_getD]

/-- A C task that has had `cancel()` called `2**31 - 1` times: the next `cancel()` runs
`self->task_num_cancels_requested += 1` on an `int` (`_asynciomodule.c:2601`), signed overflow that wraps to
`-2**31` under the build's `-fno-strict-overflow`; `uncancel()` then sees a count that is not `> 0` and returns
`-2**31`. Reached in CPython by `2**31` calls of `cancel()` (about 30 s). -/
def ceCntWorld : World :=
  { futs := [{ flav := .c, alive := true, task := some { coro := 0, numCancels := 2 ^ 31 - 1 } }] }

theorem ceCnt_eval :
    ¬ ((taskUncancel 0 (taskCancel ⟨fun _ => pure (), 1⟩ (fun _ _ => pure .none) 0 .none
        ceCntWorld).1).2 = .ok (.int (2 ^ 31 - 1))) := by
  decide +kernel

theorem cancelCountsC_refuted : ¬ CancelCountsC := fun h =>
  ceCnt_eval (h ⟨fun _ => pure (), 1⟩ (fun _ _ => pure .none) ceCntWorld 0 .none
    { coro := 0, numCancels := 2 ^ 31 - 1 } (by decide) rfl rfl rfl rfl (by decide) (by decide)).2.1

end PyLean.AsyncioFut
