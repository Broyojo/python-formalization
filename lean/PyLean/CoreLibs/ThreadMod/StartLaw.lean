import PyLean.CoreLibs.ThreadMod.RlockLaw
import PyLean.CoreLibs.ThreadMod.Threads

/-! Two `start()` calls of one thread object at the same time -/

namespace PyLean.CoreLibs.ThreadMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (cs)

/-- What the thread object and the module know of the thread: is it in `_limbo` and in `_active`, is `_started` set, has the handle been started, how often has `run` been called; and who has `_active_limbo_lock` -/
structure TS where
  limbo : Bool := false
  active : Bool := false
  started : Bool := false
  handle : Bool := false
  ran : Nat := 0
  lock : Option Nat := none
  deriving DecidableEq
/-- `start()`, or `_bootstrap_inner()` in the new thread, which waits until the handle has been started -/
inductive TCall where
  | start | inner
  deriving DecidableEq
def globV (n : String) : V := .at 4 (cs n)
def oneOk (v : V) (s : TS) : List (Option Ans × TS) := [(some (.ok v), s)]
def texec (t : Nat) (q : Req) (s : TS) : List (Option Ans × TS) := match q with
  | .attr n _ => oneOk (if n = "_initialized" then boolV true else globV n) s
  | .set _ _ _ => oneOk (.at 0 []) s
  | .call n a => if n = "_.is_set()" then oneOk (boolV s.started) s
    else if n = "_.set()" then oneOk (.at 0 []) { s with started := true }
    else if n = "_.wait()" then (if s.started = true then oneOk (.at 0 []) s else [])
    else if n = "_.__enter__()" then (if s.lock = none then oneOk (.at 0 []) { s with lock := some t } else [])
    else if n = "_.__exit__(_)" then oneOk (.at 0 []) { s with lock := none }
    else if n = "_[_] = _" then oneOk (.at 0 []) (if a[0]? = some (globV "_limbo") then { s with limbo := true } else { s with active := true })
    else if n = "del _[_]" then (if s.limbo = true then oneOk (.at 0 []) { s with limbo := false } else [(some (.error (excV "KeyError" [globV "self"])), s)])
    else if n = "_start_joinable_thread(_, handle=_, daemon=_)" then
      (if s.handle = false then oneOk (.at 0 []) { s with handle := true } else [(some (.error (excV "RuntimeError" [.at 2 (cs "thread already started")])), s)])
    else if n = "_._set_ident()" then (if s.handle = true then oneOk (.at 0 []) s else [])
    else if n = "_.run(_)" then oneOk (.at 0 []) { s with ran := s.ran + 1 }
    else if n = "_._delete()" then oneOk (.at 0 []) { s with active := false }
    else oneOk (.at 0 []) s
def tbody (t : Nat) : TCall → M Rec V V
  | .start => threadStart (RW [] t) selfV
  | .inner => threadBootstrapInner (RW [] t) selfV
def tsys : Sys TS TCall := ⟨fun _ => tbody, texec⟩
/-- Each `start()` that ends gives None or raises a RuntimeError, and when the new thread has ended `run` has been called once. -/
def StartOnce : Prop := ∀ g, Reach tsys {} g →
  (∀ x ∈ g.log, x.2.1 = .start → x.2.2 = .ok (.at 0 []) ∨ ∃ l, x.2.2 = .error (excV "RuntimeError" l)) ∧
  ∀ x ∈ g.log, x.2.1 = .inner → g.s.ran = 1
/-- Threads 0 and 1 are both past `is_set()`; 0 starts the thread, 1 fails and takes the object out of `_limbo`, and then the new thread, 2, cannot do that: it ends without `run`, though `start()` of thread 0 gives None. -/
theorem startOnce_refuted : ¬ StartOnce := fun law => by
  obtain ⟨g, ⟨_, h⟩, v⟩ := law_at law ([(0, .start .start)] ++ goes 0 3 ++ [(1, .start .start)] ++ goes 1 3 ++ goes 0 9 ++ goes 1 14 ++ [(2, .start .inner)] ++ goes 2 13 ++ goes 0 3)
    (fun g => decide (g.s.ran = 0 ∧ (0, .start, .ok (.at 0 [])) ∈ g.log ∧ (2, .inner, .error (excV "KeyError" [globV "self"])) ∈ g.log)) (a := true) (by decide +kernel)
  replace v := of_decide_eq_true v
  have := h _ v.2.2 rfl; omega
end PyLean.CoreLibs.ThreadMod
