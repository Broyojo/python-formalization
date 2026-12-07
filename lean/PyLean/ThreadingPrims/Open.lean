import PyLean.ThreadingPrims.Model

/-!
Statements not yet proved (registry entries `.open`). Each was smoke-tested on CPython 3.15.2
with free-running threads (`sys.setswitchinterval(1e-6)`, `scratch`-only script, 300 trials of
each kind, no failure), and the model they are stated over agrees with CPython on the
difftest's forced schedules. The proofs need an invariant over every thread's frames: each
waiter lock in a `_waiters` deque is locked and owned by exactly one thread suspended in
`Condition.wait`, cond locks are below every waiter-lock id, and each segment changes another
thread's waiter lock only by `notify` (release and remove together).
-/

namespace PyLean.ThreadingPrims

/-- The program uses only objects the case created: user-condition ops name a user condition
(not the private condition inside a `Semaphore`, `Event` or `Barrier`), and so on. -/
def ValidOp (nC nS nE nB : Nat) : Op → Prop
  | .cAcq c | .cRel c | .cWait c _ | .cNotify c _ | .cNotifyAll c => c < nC
  | .sAcq s _ _ | .sRel s _ => s < nS
  | .eSet e | .eClear e | .eWait e _ | .eIsSet e => e < nE
  | .bWait b | .bReset b | .bAbort b | .bNWaiting b | .bBroken b => b < nB

def ValidCase (nL : Nat) (cl : List Nat) (ss : List (Int × Bool)) (nE : Nat)
    (bs : List (Int × Act)) (progs : List (List Op)) : Prop :=
  (∀ l ∈ cl, l < nL) ∧ ∀ p ∈ progs, ∀ op ∈ p, ValidOp cl.length ss.length nE bs.length op

/-- **`Condition.notify(n)` wakes exactly `min(n, len(_waiters))` waiters**
(`threading.py:403-431`; docstring: "wakes up at most n of the threads waiting"). In every
reachable world every lock in a condition's `_waiters` is locked and the deque has no
duplicates (so `waiter.release()` never raises and the `except RuntimeError` at `:420-425` is
dead without asynchronous exceptions), and a thread holding the condition's lock whose next
operation is `notify(n)` releases and removes exactly the first `min(n, len(_waiters))` waiter
locks, leaves the rest locked, and returns `None`. -/
def CondNotifyExact : Prop :=
  ∀ (nL : Nat) (cl : List Nat) (ss : List (Int × Bool)) (nE : Nat) (bs : List (Int × Act))
    (progs : List (List Op)) (w0 w : World),
    ValidCase nL cl ss nE bs progs → initWorld nL cl ss nE bs progs = .ok w0 → Reach w0 w →
    (∀ c, (w.cond c).waiters.Nodup ∧ ∀ x ∈ (w.cond c).waiters, (w.lock x).locked = true) ∧
    (∀ t c n rest w', (w.th t).ctl = .next → (w.th t).rest = .cNotify c n :: rest →
      (w.lock (w.cond c).lock).locked = true → (w.lock (w.cond c).lock).holder = some t →
      step w t = some w' →
      (w'.cond c).waiters = (w.cond c).waiters.drop (min n.toNat (w.cond c).waiters.length) ∧
      (∀ x ∈ (w.cond c).waiters.take (min n.toNat (w.cond c).waiters.length),
        (w'.lock x).locked = false) ∧
      (∀ x ∈ (w.cond c).waiters.drop (min n.toNat (w.cond c).waiters.length),
        (w'.lock x).locked = true) ∧
      w'.log = w.log ++ [(t, (w.th t).pc, .cNotify c n, .ok .none)])

/-- **No lost wakeup for a `wait()` without a timeout** (`threading.py:331-431`). In every
reachable world, a thread blocked in `Condition.wait()` at `waiter.acquire()` (`:363`) can run
exactly when its waiter lock is no longer in `_waiters`: a `notify` that removed it also
released it, and while it is registered it stays locked. -/
def CondWakeup : Prop :=
  ∀ (nL : Nat) (cl : List Nat) (ss : List (Int × Bool)) (nE : Nat) (bs : List (Int × Act))
    (progs : List (List Op)) (w0 w : World),
    ValidCase nL cl ss nE bs progs → initWorld nL cl ss nE bs progs = .ok w0 → Reach w0 w →
    ∀ t c wl k, c < w.conds.length → (w.th t).ctl = .park (.acq wl) (.wBlocked c wl :: k) →
      ((w.lock wl).locked = true ↔ wl ∈ (w.cond c).waiters)

/-- **A set `Event` has no sleeping waiter** (`threading.py:625-666`; docstring of `set`: "All
threads waiting for it to become true are awakened"). In every reachable world, while an
event's flag is set its condition's `_waiters` is empty, so every thread blocked in its
`wait()` can run (and that `wait()` returns `True`, `:665-666`). -/
def EventWakeup : Prop :=
  ∀ (nL : Nat) (cl : List Nat) (ss : List (Int × Bool)) (nE : Nat) (bs : List (Int × Act))
    (progs : List (List Op)) (w0 w : World),
    ValidCase nL cl ss nE bs progs → initWorld nL cl ss nE bs progs = .ok w0 → Reach w0 w →
    ∀ e, e < w.evs.length → (w.ev e).flag = true →
      (w.cond (w.ev e).cond).waiters = [] ∧
      ∀ t wl k, (w.th t).ctl = .park (.acq wl) (.wBlocked (w.ev e).cond wl :: k) →
        (w.lock wl).locked = false

/-- **`Barrier` state machine** (`threading.py:680-840`). In every reachable world every barrier
has `0 <= _count <= parties`, `_state` in `{0, 1, -1, -2}`, and fewer than `parties` threads
counted while filling (the last arrival trips or breaks it in the same critical section). -/
def BarrierState : Prop :=
  ∀ (nL : Nat) (cl : List Nat) (ss : List (Int × Bool)) (nE : Nat) (bs : List (Int × Act))
    (progs : List (List Op)) (w0 w : World),
    ValidCase nL cl ss nE bs progs → initWorld nL cl ss nE bs progs = .ok w0 → Reach w0 w →
    ∀ b, b < w.bars.length →
      0 ≤ (w.bar b).count ∧ (w.bar b).count ≤ (w.bar b).parties ∧
      ((w.bar b).state = 0 ∨ (w.bar b).state = 1 ∨ (w.bar b).state = -1 ∨ (w.bar b).state = -2) ∧
      ((w.bar b).state = 0 → (w.bar b).count < (w.bar b).parties)

end PyLean.ThreadingPrims
