import PyLean.CoreLibs.ThreadMod.EventLaw
import PyLean.CoreLibs.ThreadMod.Locks

/-!
The same schedules with the bodies of `Condition` in place of a model of it.

A thread has a call, the answers of its body so far, and, while what the body asks for is a method of the condition, the answers that the mirrored body of this method has got so far. `_is_owned`, `_release_save` and `_acquire_restore` are the mirrored bodies too, and `notify_all` runs `notify`. What is left are the steps on the inner locks: `_lock`, a lock for each `wait` (`_allocate_lock()` gives one that nobody else has), and the deque `_waiters`. When the body of a method has its outcome, that is the answer to the caller; to return is no step that others can see.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.ThreadMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.SubprocMod (isExcP)
open PyLean.CoreLibs.Cli (raise bind_run pure_run raise_run tryX finallyX Tries tries_congr cs)

def lockV : V := .at 4 (cs "lock")
def dequeV : V := .at 4 (cs "deque")
def wV (i : Nat) : V := .pr (.at 4 (cs "waiter")) (.int i)
def wId : V → Option Nat | .pr (.at 4 _) (.int i) => some i.toNat | _ => none
@[simp] theorem wId_wV (i : Nat) : wId (wV i) = some i := rfl
/-- `_lock` and who has it; `_waiters`; which of the locks of `wait` are held; how many of them were made -/
structure CS where
  lock : Option Nat := none
  dq : List Nat := []
  held : Nat → Bool := fun _ => false
  next : Nat := 0
def unlocked : V := excV "RuntimeError" [tx "release unlocked lock"]
def notThere : V := excV "ValueError" [tx "deque.remove(x): x not in deque"]
/-- `acquire` of a lock by thread `t`; with `may` it can give False while the lock is held: at once or at the end of the timeout -/
def takes (t : Nat) (o : Option Nat) (may : Bool) (s : CS) : List (Option Ans × CS) := match o with
  | none => if s.lock = none then [(some (.ok (boolV true)), { s with lock := some t })] else if may = true then [(some (.ok (boolV false)), s)] else []
  | some i => if s.held i = false then [(some (.ok (boolV true)), { s with held := upd s.held i true })] else if may = true then [(some (.ok (boolV false)), s)] else []
def frees (o : Option Nat) (s : CS) : List (Option Ans × CS) := match o with
  | none => if s.lock = none then [(some (.error unlocked), s)] else [(some (.ok noneV), { s with lock := none })]
  | some i => if s.held i = true then [(some (.ok noneV), { s with held := upd s.held i false })] else [(some (.error unlocked), s)]
def arg (a : List V) (i : Nat) : V := a[i]?.getD noneV
def cexec (t : Nat) (r : Req) (s : CS) : List (Option Ans × CS) := match r with
  | .attr n _ => [(some (.ok (if n = "_lock" then lockV else dequeV)), s)]
  | .set _ _ _ => []
  | .call n a =>
    if n = "_allocate_lock()" then [(some (.ok (wV s.next)), { s with next := s.next + 1, held := upd s.held s.next false })]
    else if n = "_.__enter__()" ∨ n = "_.acquire()" then takes t (wId (arg a 0)) false s
    else if n = "_.acquire(_)" ∨ n = "_.acquire(_, _)" then takes t (wId (arg a 0)) true s
    else if n = "_.__exit__(*_)" ∨ n = "_.release()" then frees (wId (arg a 0)) s
    else if n = "bool(_)" then [(some (.ok (boolV (!s.dq.isEmpty))), s)]
    else if n = "len(_)" then [(some (.ok (.int s.dq.length)), s)]
    else if n = "_[_]" then (match s.dq with | i :: _ => [(some (.ok (wV i)), s)] | [] => [(some (.error (excV "IndexError" [])), s)])
    else if n = "_.append(_)" then (match wId (arg a 1) with | some i => [(some (.ok noneV), { s with dq := s.dq ++ [i] })] | none => [])
    else if n = "_.remove(_)" then (match wId (arg a 1) with | some i => if i ∈ s.dq then [(some (.ok noneV), { s with dq := s.dq.erase i })] else [(some (.error notThere), s)] | none => [])
    else []
/-- The bodies, with a bound on the passes of the loop of `notify` -/
structure CBodies where
  wait : World Rec V → V × Option V → M Rec V V := fun W => conditionWait W
  notify : Nat → World Rec V → V × Option V → M Rec V V := fun n W => conditionNotify W n
  notifyAll : World Rec V → V → M Rec V V := fun W => conditionNotifyAll W
  releaseSave : World Rec V → V → M Rec V V := fun W => conditionReleaseSave W
/-- The world of a method of the condition: its own methods are their bodies, and the truth of the deque is a step. -/
def CW0 (B : CBodies) (t : Nat) : World Rec V := { RW [] t with
  truth := fun v => if v = dequeV then (do return truthV (← asksFor (.call "bool(_)" [v]))) else pure (truthV v)
  call := fun n a => if n = "_._is_owned()" then conditionIsOwned (RW [] t) (arg a 0) else if n = "_._release_save()" then B.releaseSave (RW [] t) (arg a 0)
    else if n = "_._acquire_restore(_)" then conditionAcquireRestore (RW [] t) (arg a 0, arg a 1) else (RW [] t).call n a }
def CW (B : CBodies) (k t : Nat) : World Rec V := { CW0 B t with
  call := fun n a => if n = "_.notify(_)" then B.notify k (CW0 B t) (arg a 0, some (arg a 1)) else (CW0 B t).call n a }
/-- The body of the method of the condition that is asked for -/
def meth (B : CBodies) (k t : Nat) : Req → Option (M Rec V V)
  | .call n a => if n = "_.__enter__()" then some (conditionEnter (RW [] t) (arg a 0)) else if n = "_.__exit__(_)" then some (conditionExit (RW [] t) (arg a 0, arg a 1))
    else if n = "_.wait(_)" then some (B.wait (CW0 B t) (arg a 0, some (arg a 1))) else if n = "_.notify()" then some (B.notify k (CW0 B t) (arg a 0, none))
    else if n = "_.notify(_)" then some (B.notify k (CW0 B t) (arg a 0, some (arg a 1))) else if n = "_.notify_all()" then some (B.notifyAll (CW B k t) (arg a 0)) else none
  | _ => none
/-- `d` is what the threads share besides the condition. -/
structure GC (D C : Type) where
  d : D
  c : CS := {}
  run : Nat → Option (C × List Ans × List Ans) := fun _ => none
  log : List (Nat × C × Ans) := []
/-- The bodies, and what is asked of anything but the condition -/
structure Client (D C : Type) where
  body : Nat → Nat → C → M Rec V V
  exec : Nat → Req → D → List (Option Ans × D)
variable {D C S : Type}
/-- The method has got the answer `a`: it goes on, or its outcome is the answer to the caller. -/
def told (B : CBodies) (t : Nat) (q : Req) (h hi : List Ans) (a : Ans) : List Ans × List Ans := match (meth B ((hi ++ [a]).length + 1) t q).map fun m => replay m (hi ++ [a]) with
  | some (.inr o) => (h ++ [o], [])
  | _ => (h, hi ++ [a])
def stepC (X : Client D C) (B : CBodies) (t : Nat) (a : Act C) (g : GC D C) : Option (GC D C) := match a, g.run t with
  | .start c, none => some { g with run := upd g.run t (some (c, [], [])) }
  | .go i, some (c, h, hi) => match replay (X.body (h.length + 1) t c) h with
    | .inr o => some { g with run := upd g.run t none, log := (t, c, o) :: g.log }
    | .inl q => match meth B (hi.length + 1) t q with
      | none => (match (X.exec t q g.d)[i]? with
        | some (some a, d) => some { g with d, run := upd g.run t (some (c, h ++ [a], [])) }
        | some (none, d) => some { g with d }
        | none => none)
      | some m => match replay m hi with
        | .inr _ => none
        | .inl q' => match (cexec t q' g.c)[i]? with
          | some (some a, s) => some { g with c := s, run := upd g.run t (some (c, told B t q h hi a)) }
          | _ => none
  | _, _ => none
def runC (X : Client D C) (B : CBodies) : List (Nat × Act C) → GC D C → Option (GC D C)
  | [], g => some g
  | (t, a) :: l, g => (stepC X B t a g).bind (runC X B l)
def ReachC (X : Client D C) (B : CBodies) (d : D) (g : GC D C) : Prop := ∃ l, runC X B l { d } = some g

/-! ### What the bodies ask for -/
section
variable {B : CBodies} {t : Nat} {n : String} {o v : V} {a : List V} {u : Rec} {e : V → Rec → Prop}
theorem cw_attr {k : V → Rec → Prop} : Tries ((CW0 B t).attr n o u) k e ↔ Tries (asksFor (.attr n o) u) k e := Iff.rfl
theorem cw_num {k : Int → Rec → Prop} : Tries ((CW0 B t).num n a u) k e ↔ Tries (asksFor (.call n a) u) (fun v u => k (intV v) u) e := tr_num (out := []) (t := t)
theorem cw_test {k : Bool → Rec → Prop} : Tries ((CW0 B t).test n a u) k e ↔ Tries ((RW [] t).test n a u) k e := Iff.rfl
theorem cw_deque {k : Bool → Rec → Prop} : Tries ((CW0 B t).truth dequeV u) k e ↔ Tries (asksFor (.call "bool(_)" [dequeV]) u) (fun v u => k (truthV v) u) e := by
  show Tries (((asksFor (.call "bool(_)" [dequeV])) >>= fun v => pure (truthV v)) u) k e ↔ _; simp only [tries_bind, tries_pure]
theorem cw_truth {b : Bool} {k : Bool → Rec → Prop} : Tries ((CW0 B t).truth (boolV b) u) k e ↔ k b u := by
  have : (CW0 B t).truth (boolV b) = pure b := by cases b <;> rfl
  rw [this]; exact tries_pure
theorem cw_owned {k : V → Rec → Prop} : Tries ((CW0 B t).call "_._is_owned()" [o] u) k e ↔ Tries (conditionIsOwned (RW [] t) o u) k e := Iff.rfl
theorem cw_save {k : V → Rec → Prop} : Tries ((CW0 B t).call "_._release_save()" [o] u) k e ↔ Tries (B.releaseSave (RW [] t) o u) k e := Iff.rfl
theorem cw_save' {k : V → Rec → Prop} : Tries ((CW0 {} t).call "_._release_save()" [o] u) k e ↔ Tries (conditionReleaseSave (RW [] t) o u) k e := Iff.rfl
theorem cw_none : (CW0 B t).none = .at 0 [] := rfl
theorem cw_bool {b : Bool} : (CW0 B t).bool b = boolV b := rfl
theorem cw_int {i : Int} : (CW0 B t).int i = .int i := rfl
theorem cw_s {l : String} : (CW0 B t).s l = .at 2 (cs l) := rfl
theorem cw_exc {l : List V} : (CW0 B t).exc n l = excV n l := rfl
theorem cw_isNone : (CW0 B t).isNone v = (v == .at 0 []) := rfl
theorem cw_isExc : (CW0 B t).isExc n v = isExcP n v := rfl
theorem cw_restore {k : V → Rec → Prop} : Tries ((CW0 B t).call "_._acquire_restore(_)" [o, v] u) k e ↔ Tries (conditionAcquireRestore (RW [] t) (o, v) u) k e := Iff.rfl
theorem cw_call {k : V → Rec → Prop} (h : n ≠ "_._is_owned()") (h1 : n ≠ "_._release_save()") (h2 : n ≠ "_._acquire_restore(_)") : Tries ((CW0 B t).call n a u) k e ↔ Tries ((RW [] t).call n a u) k e := by
  show Tries ((if n = _ then _ else if n = _ then _ else if n = _ then _ else _ : M Rec V V) u) k e ↔ _; rw [if_neg h, if_neg h1, if_neg h2]
end
/-- What `wait` asks of its own lock -/
def blockQ (l : V) (i : Nat) : Req := if (l == noneV) = true then .call "_.acquire()" [wV i] else if (leV l (.int 0)) = .ok (boolV true) then .call "_.acquire(_)" [wV i, boolV false] else .call "_.acquire(_, _)" [wV i, boolV true, l]
/-- The answers of `wait` for a thread that has the lock and whose own lock is number `i`: the first `k` of them -/
def waitH (i : Nat) (r : V) : Nat → List Ans
  | 0 => [] | 1 => [.ok lockV] | 2 => [.ok lockV, .ok (boolV false)] | 3 => [.ok lockV, .ok (boolV false), .ok (wV i)]
  | 4 => [.ok lockV, .ok (boolV false), .ok (wV i), .ok (boolV true)] | 5 => [.ok lockV, .ok (boolV false), .ok (wV i), .ok (boolV true), .ok dequeV]
  | 6 => [.ok lockV, .ok (boolV false), .ok (wV i), .ok (boolV true), .ok dequeV, .ok noneV] | 7 => [.ok lockV, .ok (boolV false), .ok (wV i), .ok (boolV true), .ok dequeV, .ok noneV, .ok lockV]
  | 8 => [.ok lockV, .ok (boolV false), .ok (wV i), .ok (boolV true), .ok dequeV, .ok noneV, .ok lockV, .ok noneV]
  | 9 => [.ok lockV, .ok (boolV false), .ok (wV i), .ok (boolV true), .ok dequeV, .ok noneV, .ok lockV, .ok noneV, .ok r]
  | 10 => [.ok lockV, .ok (boolV false), .ok (wV i), .ok (boolV true), .ok dequeV, .ok noneV, .ok lockV, .ok noneV, .ok r, .ok lockV]
  | 11 => [.ok lockV, .ok (boolV false), .ok (wV i), .ok (boolV true), .ok dequeV, .ok noneV, .ok lockV, .ok noneV, .ok r, .ok lockV, .ok (boolV true)]
  | _ => [.ok lockV, .ok (boolV false), .ok (wV i), .ok (boolV true), .ok dequeV, .ok noneV, .ok lockV, .ok noneV, .ok r, .ok lockV, .ok (boolV true), .ok dequeV]
def waitQ (o l : V) (i : Nat) : Nat → Req
  | 0 => .attr "_lock" o | 1 => .call "_.acquire(_)" [lockV, boolV false] | 2 => .call "_allocate_lock()" [] | 3 => .call "_.acquire()" [wV i] | 4 => .attr "_waiters" o | 5 => .call "_.append(_)" [dequeV, wV i]
  | 6 => .attr "_lock" o | 7 => .call "_.release()" [lockV] | 8 => blockQ l i | 9 => .attr "_lock" o | 10 => .call "_.acquire()" [lockV] | 11 => .attr "_waiters" o | _ => .call "_.remove(_)" [dequeV, wV i]
abbrev waitM (t : Nat) (o l : V) : M Rec V V := conditionWait (CW0 {} t) (o, some l)
macro "shape" "[" l:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (simp only [replay_iff, conditionWait, conditionIsOwned, conditionReleaseSave, conditionAcquireRestore, conditionEnter, conditionExit, conditionNotify, conditionNotifyAll]
             far [cw_attr, cw_num, cw_test, cw_deque, cw_truth, cw_owned, cw_save', cw_restore, cw_call, cw_none, cw_bool, cw_int, cw_s, cw_exc, cw_isNone, cw_isExc, conditionIsOwned, conditionReleaseSave, conditionAcquireRestore, ne_eq, noneV, $l,*]))
theorem wait_early {t i : Nat} {r o l : V} : ∀ {k : Nat}, k < 8 → replay (waitM t o l) (waitH i r k) = .inl (waitQ o l i k)
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => by simp only [waitH, waitQ, waitM]; shape []
end PyLean.CoreLibs.ThreadMod
