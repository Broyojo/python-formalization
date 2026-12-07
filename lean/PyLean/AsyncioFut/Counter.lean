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


/-- **`cancel()` on a pending task with a `_fut_waiter` cancels the waiter first** (`tasks.py:213-232`).
For every world, task state, message and every `cancel` hook (the waiter's `cancel(msg=msg)`, user
code that may raise, re-enter or change the world): `_log_traceback` is cleared and the count is
raised by one before the waiter's `cancel` runs (`:213, :216`), in the world `W1` below; an exception
from the waiter's `cancel` is the result of `cancel()` (the count stays raised); a true result
returns `True` and leaves `_must_cancel` and the message alone (`:223-228`); a false one sets
`_must_cancel` and stores the message on the world the hook left (`:230-232`) and returns `True`.
Hypotheses: the task is a live `_PyTask` (type invariant), pending (the `done()` early return is
`CancelCountsPy`'s companion), with a waiter (the case the clause is about). -/
def CancelWaiterPy : Prop :=
  ∀ (R : Rn) (co : Obj → Obj → M Obj) (w : World) (t : Nat) (msg : Obj) (s : TaskSt),
    t < w.futs.length → (w.fut t).flav = .py → (w.fut t).st = .pending →
    (w.fut t).task = some s → s.waiter ≠ .none →
    let W1 : World := { w with futs := (w.futs.set t
      { w.fut t with logTb := false, task := some { s with numCancels := s.numCancels + 1 } }) }
    taskCancel R co t msg w =
      match co s.waiter msg W1 with
      | (w2, .error e) => (w2, .error e)
      | (w2, .ok r) =>
        if r.truthy then (w2, .ok (.bool true))
        else ({ w2 with futs := (w2.futs.modify t fun y =>
                { y with task := y.task.map ({ · with mustCancel := true }), cancelMsg := msg }) },
              .ok (.bool true))

theorem modify_modify_eq_set {α} [Inhabited α] (l : List α) (i : Nat) (f g : α → α) (h : i < l.length) :
    (l.modify i f).modify i g = l.set i (g (f (l.getD i default))) := by
  apply List.ext_getElem (by simp)
  intro n h1 h2
  simp only [List.getElem_modify, List.getElem_set, List.getD_eq_getElem?_getD]
  by_cases e : i = n
  · subst e; simp [List.getElem?_eq_getElem h]
  · simp [e]

theorem modify_modify_same {α} (l : List α) (i : Nat) (f g : α → α) :
    (l.modify i f).modify i g = l.modify i (fun x => g (f x)) := by
  apply List.ext_getElem (by simp)
  intro n h1 h2
  simp only [List.getElem_modify]
  by_cases e : i = n <;> simp [e]

theorem cancelWaiterPy_proven : CancelWaiterPy := by
  intro R co w t msg s ht hfl hst htk hwt
  simp only [World.fut] at hfl hst htk
  have hg : w.futs.getD t default = w.futs[t] := by simp [ht]
  rw [hg] at hfl hst htk
  have hW : ({ w with futs := ((w.futs.modify t fun y => { y with logTb := false }).modify t
      fun y => { y with task := y.task.map fun s => { s with numCancels := s.numCancels + 1 } }) } : World) =
      { w with futs := (w.futs.set t
        { w.fut t with logTb := false, task := some { s with numCancels := s.numCancels + 1 } }) } := by
    rw [modify_modify_eq_set _ _ _ _ ht]
    simp [World.fut, List.getElem?_eq_getElem ht, htk]
  have hget : ((w.futs.modify t fun y => { y with logTb := false }).modify t
      fun y => { y with task := y.task.map fun s => { s with numCancels := s.numCancels + 1 } })[t]?.getD default
      = { w.futs[t] with logTb := false, task := some { s with numCancels := s.numCancels + 1 } } := by
    simp [List.getElem?_modify, ht, htk]
  have hpend : ¬ (w.futs[t]?.getD default).st ≠ FSt.pending := by
    simp [List.getElem?_eq_getElem ht, hst]
  unfold taskCancel
  simp only [M.bind_run, getFut, read, World.fut, List.getD_eq_getElem?_getD]
  rw [if_neg hpend]
  simp only [M.bind_run, modTask, modFut, modify', getTask, getFut, read, World.fut, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem ht, Option.getD_some, hfl, reduceCtorEq, ite_false, hget, Option.getD_some]
  rw [modify_modify_eq_set _ _ _ _ ht]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some, htk, Option.map_some,
    List.getElem?_set_self, List.length_set, ht, hfl]
  cases hw : s.waiter with
  | none => exact absurd hw hwt
  | _ =>
    simp only [M.pure_run, M.bind_run]
    split
    · rename_i w2 r h
      rw [h]
      by_cases hr : r.truthy = true
      · simp [hr]
      · simp [hr, modify', modify_modify_same]
    · rename_i w2 e h
      rw [h]

end PyLean.AsyncioFut
