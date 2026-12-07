import PyLean.ThreadingPrims.Model

/-!
# `Condition.notify` can spend its wakeup on a `wait()` that then reports a timeout

`Condition.wait(timeout)` stays in `_waiters` after its `waiter.acquire(False, ...)` failed,
until it has re-acquired the lock (`threading.py:367`, `:373-378`). A `notify()` that runs in
that window picks it (`:416-431`): the waiter lock is released and removed, `n` is decremented,
and the timed-out `wait()` then returns `False`. The wakeup is lost: a second waiter registered
before the `notify()` stays asleep. This is gh-160414 (open, PR gh-160503).
-/

namespace PyLean.ThreadingPrims

/-- Run the threads in `sched` in order (each step must be enabled). -/
def runList : List Nat → World → Option World
  | [], w => some w
  | t :: ts, w => match step w t with
    | some w' => runList ts w'
    | none => none

theorem runList_reach : ∀ (ts : List Nat) (w0 w w' : World), Reach w0 w → runList ts w = some w' →
    Reach w0 w'
  | [], _, _, _, hr, h => by simp [runList] at h; subst h; exact hr
  | t :: ts, w0, w, w', hr, h => by
    unfold runList at h
    split at h
    · rename_i w1 e
      exact runList_reach ts w0 w1 w' (.step t hr e) h
    · cases h

/-- **No lost wakeup** (`threading.py:331-431`). `notify(n)` "wakes up at most n of the threads
waiting" (docstring, `:409-410`; the library reference: "wake up one thread waiting on this
condition, if any"), and `wait()` returns `True` "unless a given timeout expired, in which case
it is False" (library reference). So a waiter that `notify()` took out of `_waiters` (counting
it against `n`) must be one whose `wait()` returns `True`: in every reachable world, a thread
that is finishing a `wait()` with `gotit == False` (parked at `_acquire_restore`, `:373`) still
has its waiter lock in `_waiters`. -/
def CondNoLostWakeup : Prop :=
  ∀ (nL : Nat) (cl : List Nat) (ss : List (Int × Bool)) (nE : Nat) (bs : List (Int × Act))
    (progs : List (List Op)) (w0 w : World),
    initWorld nL cl ss nE bs progs = .ok w0 → Reach w0 w →
    ∀ t l c wl pend k, (w.th t).ctl = .park (.acq l) (.wRestored c wl false pend :: k) →
      wl ∈ (w.cond c).waiters

/-- Thread 0 waits with `timeout=0` and finds no notification; thread 1 waits without a timeout;
thread 2 takes the lock and calls `notify(1)` before thread 0 has re-acquired it. -/
def lwProgs : List (List Op) :=
  [[.cAcq 0, .cWait 0 true, .cRel 0], [.cAcq 0, .cWait 0 false, .cRel 0],
   [.cAcq 0, .cNotify 0 1, .cRel 0]]

def lwW0 : World := { locks := [{}], conds := [{ lock := 0 }], ths := lwProgs.map fun p => { rest := p } }

theorem lw_init : initWorld 1 [0] [] 0 [] lwProgs = .ok lwW0 := rfl

def lwSched : List Nat := [0, 0, 0, 0, 1, 1, 1, 2, 2, 2]

/-- After the schedule: thread 0 is about to re-acquire the lock with `gotit == False`, its
waiter lock (id 1) is no longer in `_waiters` (notify took it), and thread 1's waiter (id 2) is
still there, locked. -/
theorem lw_world : (runList lwSched lwW0).map (fun w =>
    ((w.th 0).ctl, (w.cond 0).waiters, (w.lock 2).locked)) =
    some (.park (.acq 0) [.wRestored 0 1 false (.ok (.bool false))], [2], true) := by
  decide +kernel

theorem condNoLostWakeup_refuted : ¬ CondNoLostWakeup := by
  intro h
  have hw := lw_world
  cases e : runList lwSched lwW0 with
  | none => rw [e] at hw; cases hw
  | some w =>
    rw [e] at hw
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hw
    have hr := runList_reach lwSched lwW0 lwW0 w .refl e
    have := h 1 [0] [] 0 [] lwProgs lwW0 w lw_init hr 0 0 0 1 _ [] hw.1
    rw [hw.2.1] at this
    simp at this

end PyLean.ThreadingPrims
