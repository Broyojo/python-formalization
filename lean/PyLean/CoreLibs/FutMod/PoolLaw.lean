import PyLean.CoreLibs.FutMod.FutLaw
import PyLean.CoreLibs.FutMod.Pool

/-! What becomes of the futures that wait in the queue of a `ThreadPoolExecutor` when its initializer fails, and when it is shut down with `cancel_futures=True` -/

namespace PyLean.CoreLibs.FutMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.ThreadMod
open PyLean.CoreLibs.Cli (cs)

/-- The numbers of the futures whose work items are in the queue, and the state of each future -/
structure PS where
  q : List Nat
  st : List V
  deriving DecidableEq
inductive PCall where
  | failed | shutdown
  deriving DecidableEq
def stOf (s : PS) (i : Nat) : V := s.st.getD i sP
def numOf : Option V → Nat | some (.int i) => i.toNat | _ => 0
/-- A work item is the number of its future. `set_exception` and `cancel` do in one step what their own bodies do to the state (`futureLaw_proven`). -/
def pexec (_ : Nat) (r : Req) (s : PS) : List (Option Ans × PS) := match r with
  | .attr "future" o => [(some (.ok o), s)]
  | .attr n _ => [(some (.ok (.at 4 (cs n))), s)]
  | .set _ _ _ => [(some (.ok noneV), s)]
  | .call n a =>
    if n = "_.get_nowait()" then (match s.q with
      | [] => [(some (.error (excV "queue.Empty" [])), s)]
      | i :: l => [(some (.ok (.int i)), { s with q := l })])
    else if n = "_.set_exception(_)" then
      (if doneV (stOf s (numOf a[0]?)) = true then [(some (.error (stateErr (stOf s (numOf a[0]?)))), s)] else [(some (.ok noneV), { s with st := s.st.set (numOf a[0]?) sF })])
    else if n = "_.cancel()" then
      (if stOf s (numOf a[0]?) = sP then [(some (.ok (boolV true)), { s with st := s.st.set (numOf a[0]?) sC })] else [(some (.ok (boolV (decide (stOf s (numOf a[0]?) = sC)))), s)])
    else [(some (.ok noneV), s)]
def psys : Sys PS PCall := ⟨fun n t c => match c with
  | .failed => poolInitializerFailed (RW [] t) n selfV
  | .shutdown => poolShutdown (RW [] t) n (selfV, some (boolV false), some (boolV true)), pexec⟩

/-- When `_initializer_failed` has ended, each future that was in the queue is done. -/
def InitFailsAll : Prop := ∀ s0 : PS, ∀ g, Reach psys s0 g → ∀ x ∈ g.log, x.2.1 = .failed → ∀ i ∈ s0.q, doneV (stOf g.s i) = true
/-- When `shutdown(wait=False, cancel_futures=True)` has ended, each future that was in the queue is in a state that `wait` and `as_completed` count as done. -/
def ShutdownNotifies : Prop := ∀ s0 : PS, ∀ g, Reach psys s0 g → ∀ x ∈ g.log, x.2.1 = .shutdown → ∀ i ∈ s0.q, stOf g.s i = sN ∨ stOf g.s i = sF

/-- Future 0 is cancelled and future 1 waits: `set_exception` of 0 raises, and 1 stays PENDING. -/
theorem initFailsAll_refuted : ¬ InitFailsAll := fun law => by
  obtain ⟨g, h, v⟩ := law_at (Y := psys) (law ⟨[0, 1], [sC, sP]⟩) ([(0, .start .failed)] ++ goes 0 11)
    (fun g => decide ((0, .failed, .error (stateErr sC)) ∈ g.log ∧ stOf g.s 1 = sP)) (a := true) (by decide +kernel)
  replace v := of_decide_eq_true v
  have := h _ v.1 rfl 1 (by simp); rw [v.2] at this; exact absurd this (by decide)
/-- The future is CANCELLED, which only a worker would make CANCELLED_AND_NOTIFIED, but its work item is gone. -/
theorem shutdownNotifies_refuted : ¬ ShutdownNotifies := fun law => by
  obtain ⟨g, h, v⟩ := law_at (Y := psys) (law ⟨[0], [sP]⟩) ([(0, .start .shutdown)] ++ goes 0 13)
    (fun g => decide ((0, .shutdown, .ok noneV) ∈ g.log ∧ stOf g.s 0 = sC)) (a := true) (by decide +kernel)
  replace v := of_decide_eq_true v
  have := h _ v.1 rfl 0 (by simp); rw [v.2] at this; exact absurd this (by decide)
end PyLean.CoreLibs.FutMod
