import PyLean.AsyncioLocks.Objects
import PyLean.AsyncioLocks.LockInv

/-!
# `Condition._notify`, `notify` and `notify_all` (`locks.py:317-349`)

The effect is stated in primitive terms: which futures complete (the first `k` distinct waiters
that are still pending, in deque order), with which result (`False`), and that each one's done
callbacks are scheduled in that order (`resolveW`, `Future.__schedule_callbacks`,
`futures.py:171-183`); nothing else changes.
-/

namespace PyLean.AsyncioLocks

def World.cond (w : World) (c : Nat) : CondSt := w.conds.getD c default

theorem getC_run (c : Nat) (w : World) : getC c w = (w, .ok (w.cond c)) := rfl

/-- The world after the futures `gs`, in this order, complete with `False`, each one's callbacks
appended to the ready queue. -/
def wakeFalse (W : World) : List Nat → World
  | [] => W
  | g :: gs => wakeFalse (resolveW W g (.result (.bool false))) gs

/-- The future is still pending in `W`. -/
def pendIn (W : World) (f : Nat) : Bool := (W.fut f).st == .pending

/-- The first `k` distinct waiters of `ws` that are pending in `W`, in deque order. -/
def notifySel (W : World) (ws : List Nat) (k : Nat) : List Nat :=
  ((ws.filter (pendIn W)).eraseDups).take k

theorem pendIn_resolve (W : World) (f : Nat) (hl : f < W.futs.length) :
    pendIn (resolveW W f (.result (.bool false))) = fun g => pendIn W g && !(g == f) := by
  funext g
  unfold pendIn
  rw [resolveW_fut W f _ g hl]
  by_cases e : f = g
  · subst e; simp
  · have : (g == f) = false := by simpa using Ne.symm e
    simp [e, this]

/-- The loop of `_notify` for an `n` that compares like the integer threshold `m` (an `int` `n`
is its own threshold; a float `n` behaves as `ceil(n)`). -/
theorem notifyLoop_thr (ge : Int → Except Exc Bool) (m : Int)
    (hge : ∀ i, 0 ≤ i → ge i = .ok (decide (i ≥ m))) :
    ∀ (ws : List Nat) (idx : Int) (W : World), 0 ≤ idx → (∀ f ∈ ws, f < W.futs.length) →
      condNotifyLoop ge ws idx W = (wakeFalse W (notifySel W ws (m - idx).toNat), .ok ())
  | [], idx, W, _, _ => by simp [condNotifyLoop, notifySel, wakeFalse]
  | f :: fs, idx, W, hi, hl => by
    unfold condNotifyLoop
    simp only [M.bind_run, hge idx hi, rethrow_ok]
    by_cases hm : idx ≥ m
    · have : (m - idx).toNat = 0 := by omega
      simp [hm, this, notifySel, wakeFalse]
    · simp only [hm, decide_false, Bool.false_eq_true, ite_false, M.bind_run, getFut_run]
      have hfl : f < W.futs.length := hl f List.mem_cons_self
      by_cases hp : (W.fut f).st = .pending
      · have hnd : (!(W.fut f).done) = true := by simp [hp]
        have e1 : futSetResult f (.bool false) W = (resolveW W f (.result (.bool false)), .ok ()) :=
          futSetResult_run f _ W hp hfl
        simp only [hnd, ite_true, M.bind_run, e1]
        rw [notifyLoop_thr ge m hge fs (idx + 1) _ (by omega)
          (fun g hg => by rw [resolveW_len]; exact hl g (List.mem_cons_of_mem _ hg))]
        have hk : (m - idx).toNat = (m - (idx + 1)).toNat + 1 := by omega
        have hpf : pendIn W f = true := by simp [pendIn, hp]
        rw [hk]
        simp only [notifySel, List.filter_cons, hpf, ite_true, List.eraseDups_cons, List.take_succ_cons,
          wakeFalse, pendIn_resolve W f hfl, List.filter_filter]
        rw [List.filter_congr (fun g _ => Bool.and_comm (pendIn W g) (!g == f))]
      · have hnd : (!(W.fut f).done) = false := by simp [hp]
        simp only [hnd, Bool.false_eq_true, ite_false]
        rw [notifyLoop_thr ge m hge fs idx W hi (fun g hg => hl g (List.mem_cons_of_mem _ hg))]
        have hpf : pendIn W f = false := by simp [pendIn, hp]
        simp only [notifySel, List.filter_cons, hpf, Bool.false_eq_true, ite_false]

/-- **`Condition._notify(n)`** (`locks.py:333-341`). Write `ws` for the condition's `_waiters`;
hypothesis (type invariant): every waiter is a future made by `loop.create_future()`.
* For an `n` whose comparisons `idx >= n` (idx = 0, 1, ...) behave like an integer threshold `m`
  (every `int`; a float `n` with `m = ceil(n)`): exactly the first `max(m, 0)` distinct waiters
  still pending, in deque order, complete with `False` and have their callbacks scheduled in that
  order; done (e.g. cancelled) waiters are skipped and not counted; nothing else changes.
* With no waiter, `n` is never compared: nothing happens and nothing is raised, for every `n`.
* With a waiter, an exception from the first comparison `0 >= n` is raised before any change. -/
def CondNotifyInSpec : Prop :=
  ∀ (W : World) (c : Nat), (∀ f ∈ (W.cond c).waiters, f < W.futs.length) →
    (∀ (ge : Int → Except Exc Bool) (m : Int), (∀ i, 0 ≤ i → ge i = .ok (decide (i ≥ m))) →
      condNotifyIn c ge W = (wakeFalse W (notifySel W (W.cond c).waiters m.toNat), .ok ())) ∧
    ((W.cond c).waiters = [] → ∀ ge, condNotifyIn c ge W = (W, .ok ())) ∧
    ((W.cond c).waiters ≠ [] → ∀ ge (e : Exc), ge 0 = .error e → condNotifyIn c ge W = (W, .error e))

theorem condNotifyIn_proven : CondNotifyInSpec := by
  intro W c hl
  refine ⟨fun ge m hge => ?_, fun he ge => ?_, fun hne ge e he => ?_⟩
  · simp only [condNotifyIn, M.bind_run, getC_run]
    rw [notifyLoop_thr ge m hge _ 0 W (Int.le_refl _) hl]; simp
  · simp only [condNotifyIn, M.bind_run, getC_run, he]; rfl
  · simp only [condNotifyIn, M.bind_run, getC_run]
    rcases hw : (W.cond c).waiters with _ | ⟨f, fs⟩
    · exact absurd hw hne
    · simp only [condNotifyLoop, M.bind_run, he]; rfl

/-- **`Condition.notify(n)`** (`locks.py:317-331`). Hypothesis as `CondNotifyInSpec`.
* When the condition's lock is not locked, `RuntimeError('cannot notify on un-acquired lock')`
  is raised before `n` is looked at (for every `n`, even one whose comparison would raise) and
  nothing changes.
* When it is locked, for an `int` `n`: the first `max(n, 0)` distinct pending waiters complete
  with `False`, callbacks scheduled in deque order, nothing else changes. -/
def CondNotifySpec : Prop :=
  ∀ (W : World) (c : Nat), (∀ f ∈ (W.cond c).waiters, f < W.futs.length) →
    ((W.lock (W.cond c).lock).locked = false → ∀ ge,
      condNotifyG c ge W = (W, .error (.runtimeError "cannot notify on un-acquired lock"))) ∧
    ((W.lock (W.cond c).lock).locked = true → ∀ n : Int,
      condNotify c n W = (wakeFalse W (notifySel W (W.cond c).waiters n.toNat), .ok ()))

theorem condNotify_proven : CondNotifySpec := by
  intro W c hl
  refine ⟨fun hu ge => ?_, fun hk n => ?_⟩
  · simp only [condNotifyG, M.bind_run, getC_run, getL_run, hu]; rfl
  · simp only [condNotify, condNotifyG, M.bind_run, getC_run, getL_run, hk, Bool.not_true,
      Bool.false_eq_true, ite_false]
    exact (condNotifyIn_proven W c hl).1 _ n (fun i _ => rfl)

theorem length_eraseDups_le : ∀ (l : List Nat), l.eraseDups.length ≤ l.length
  | [] => Nat.le_refl _
  | a :: as => by
    rw [List.eraseDups_cons, List.length_cons, List.length_cons]
    have : (as.filter fun b => !b == a).length < as.length + 1 :=
      Nat.lt_add_one_of_le (List.length_filter_le _ as)
    have := length_eraseDups_le (as.filter fun b => !b == a)
    have := List.length_filter_le (fun b => !b == a) as
    omega
termination_by l => l.length

/-- **`Condition.notify_all()`** (`locks.py:343-349`). Hypothesis as `CondNotifyInSpec`. When
the lock is not locked, `RuntimeError('cannot notify on un-acquired lock')` and nothing changes;
when it is locked, every distinct waiter still pending completes with `False`, callbacks scheduled
in deque order, and nothing else changes. -/
def CondNotifyAllSpec : Prop :=
  ∀ (W : World) (c : Nat), (∀ f ∈ (W.cond c).waiters, f < W.futs.length) →
    ((W.lock (W.cond c).lock).locked = false →
      condNotifyAll c W = (W, .error (.runtimeError "cannot notify on un-acquired lock"))) ∧
    ((W.lock (W.cond c).lock).locked = true →
      condNotifyAll c W = (wakeFalse W (((W.cond c).waiters.filter (pendIn W)).eraseDups), .ok ()))

theorem condNotifyAll_proven : CondNotifyAllSpec := by
  intro W c hl
  have h := condNotify_proven W c hl
  refine ⟨fun hu => ?_, fun hk => ?_⟩
  · simp only [condNotifyAll, M.bind_run, getC_run]
    exact h.1 hu _
  · simp only [condNotifyAll, M.bind_run, getC_run]
    rw [h.2 hk]
    simp only [notifySel, Int.toNat_natCast]
    rw [List.take_of_length_le]
    exact Nat.le_trans (length_eraseDups_le _) (List.length_filter_le _ _)

end PyLean.AsyncioLocks
