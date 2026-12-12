import PyLean.AsyncioLocks.Mixin

/-!
# `Barrier.broken` against every write to `_state` (`locks.py:485-617`)

`broken` is `self._state is _BarrierState.BROKEN` (`locks.py:617`). Its meaning comes from the
places that write `_state`: `__init__` (`:493`, `FILLING`), `_release` (`:555`, `DRAINING`),
`_exit` (`:574`, `FILLING` from `RESETTING`/`DRAINING`), `reset` (`:587`/`:589`, `RESETTING` or
`FILLING`) and `abort` (`:599`, `BROKEN`), and from the one place that reads it to refuse service,
`_block` (`:547-548`). `BarBrokenSpec` states `broken` against each of them.

`BK` (the barriers are unchanged) is the guarantee `notify_all()` and `Lock.release()` give.
-/

namespace PyLean.AsyncioLocks

def BK (w w' : World) : Prop := w'.bars = w.bars

theorem BK.pre : Pre BK := ⟨fun _ => rfl, fun h1 h2 => h2.trans h1⟩

theorem bk_getFut (f : Nat) : Guar BK (getFut f) := Guar.read BK.pre _
theorem bk_getL (l : Nat) : Guar BK (getL l) := Guar.read BK.pre _
theorem bk_getC (c : Nat) : Guar BK (getC c) := Guar.read BK.pre _
theorem bk_getB (b : Nat) : Guar BK (getB b) := Guar.read BK.pre _
theorem bk_setFut (f : Nat) (x : Fut) : Guar BK (setFut f x) := ⟨fun _ => rfl⟩
theorem bk_setL (l : Nat) (x : LockSt) : Guar BK (setL l x) := ⟨fun _ => rfl⟩
theorem bk_scheduleCallbacks (f : Nat) : Guar BK (scheduleCallbacks f) := ⟨fun _ => rfl⟩

macro "bk_tac" : tactic => `(tactic| repeat' (first
  | with_reducible apply_assumption
  | guar_step BK.pre
  | with_reducible exact bk_getFut _ | with_reducible exact bk_getL _
  | with_reducible exact bk_getC _ | with_reducible exact bk_getB _
  | with_reducible exact bk_setFut _ _ | with_reducible exact bk_setL _ _
  | with_reducible exact bk_scheduleCallbacks _))

theorem bk_futSetResult (f : Nat) (v : Val) : Guar BK (futSetResult f v) := by
  unfold futSetResult; bk_tac

theorem bk_lockWakeUpFirst (l : Nat) : Guar BK (lockWakeUpFirst l) := by
  have := bk_futSetResult; unfold lockWakeUpFirst; bk_tac

theorem bk_lockRelease (l : Nat) : Guar BK (lockRelease l) := by
  have := bk_lockWakeUpFirst; unfold lockRelease; bk_tac

theorem bk_notifyLoop (ge : Int → Except Exc Bool) : ∀ (ws : List Nat) (idx : Int),
    Guar BK (condNotifyLoop ge ws idx)
  | [], _ => by unfold condNotifyLoop; bk_tac
  | f :: fs, idx => by
    have := bk_notifyLoop ge fs; have := bk_futSetResult; unfold condNotifyLoop; bk_tac

theorem bk_condNotifyAll (c : Nat) : Guar BK (condNotifyAll c) := by
  have := bk_notifyLoop; unfold condNotifyAll condNotify condNotifyG condNotifyIn; bk_tac

theorem bk_barWithExit (b : Nat) (r : Except Exc Susp) : Guar BK (barWithExit b r) := by
  have hrel : Guar BK (do lockRelease (← getC (← getB b).cond).lock; rethrow r : M Susp) :=
    Guar.bind BK.pre (bk_getB b) fun _ => Guar.bind BK.pre (bk_getC _) fun _ =>
      Guar.bind BK.pre (bk_lockRelease _) fun _ => Guar.rethrow BK.pre _
  unfold barWithExit
  rcases r with e | (v | ⟨f, fr⟩ | _)
  · exact hrel
  · exact hrel
  · exact Guar.pure BK.pre _
  · exact hrel

theorem bars_set_self (W : World) (b : Nat) (x : BarSt Int) (hb : b < W.bars.length) :
    ({ W with bars := W.bars.set b x } : World).bar b = x := by
  show (W.bars.set b x).getD b default = x
  rw [getD_set]; simp [hb]

theorem syncBodyOut_bars (b c : Nat) (W1 : World) : (SyncBodyOut b c W1).1.bars = W1.bars := by
  unfold SyncBodyOut
  have h := (bk_condNotifyAll c).run W1
  rcases e : condNotifyAll c W1 with ⟨W2, _ | _⟩ <;> rw [e] at h <;> dsimp only <;>
    exact ((bk_barWithExit b _).run W2).trans h

/-- **`Barrier.broken`** (`locks.py:614-617`), against every write to `_state`. For a barrier
`b` that exists (type invariant `b < len(bars)`), in every world:
* the `broken` property returns `True` exactly in state `BROKEN` and changes nothing;
* `Barrier(parties)` that succeeds, for any `parties` of any type, is not broken;
* the body of `abort()` leaves it broken, whatever its state and count and whatever
  `notify_all()` and the lock's `release()` do;
* the body of `reset()` leaves it not broken, in every state with every count;
* `_release()` leaves it not broken; `_exit()` keeps `broken` as it was;
* with the barrier broken and its condition's lock held (as it is inside `async with
  self._cond`, the lock's waiters being futures), the body of a new `wait()` raises
  `BrokenBarrierError('Barrier aborted')`, and its only effect is releasing the lock (waking the
  lock's first pending waiter): the barrier stays broken. -/
def BarBrokenSpec : Prop :=
  (∀ (t b : Nat) (W : World),
    opStart t (.bBroken b) W = (W, .ok (.ret (.bool (barBroken (W.bar b))))) ∧
    (barBroken (W.bar b) = true ↔ (W.bar b).state = .broken)) ∧
  (∀ (α : Type) (lt1 : α → Except Exc Bool) (p : α) (W W' : World) (x : BarSt α),
    barNew lt1 p W = (W', .ok x) → barBroken x = false) ∧
  (∀ (b : Nat) (W : World), b < W.bars.length →
    barBroken ((barBody b .abort W).1.bar b) = true) ∧
  (∀ (b : Nat) (W : World), b < W.bars.length →
    barBroken ((barBody b .reset W).1.bar b) = false) ∧
  (∀ (b : Nat) (W : World), b < W.bars.length →
    barBroken ((barRelease b W).1.bar b) = false) ∧
  (∀ (b : Nat) (W : World), b < W.bars.length →
    barBroken ((barExit b W).1.bar b) = barBroken (W.bar b)) ∧
  (∀ (b : Nat) (W : World),
    let l := (W.cond (W.bar b).cond).lock
    barBroken (W.bar b) = true → l < W.locks.length → (W.lock l).locked = true →
    (∀ f ∈ (W.lock l).waiters, f < W.futs.length) →
    barBody b .wait W = (wakeW (relW W l) l, .error (.brokenBarrier "Barrier aborted")))

theorem barBroken_proven : BarBrokenSpec := by
  refine ⟨fun t b W => ⟨rfl, by simp [barBroken]⟩, fun α lt1 p W W' x h => ?_,
    fun b W hb => ?_, fun b W hb => ?_, fun b W hb => ?_, fun b W hb => ?_, fun b W => ?_⟩
  · -- `__init__`
    rw [barInit_proven.1] at h
    rcases e : lt1 p with _ | _ | _ <;> rw [e] at h <;> simp at h
    rw [← h.2]; rfl
  · -- `abort()`
    rw [barAbort_proven.2.1]
    have h := syncBodyOut_bars b (W.bar b).cond
      { W with bars := W.bars.set b { W.bar b with state := .broken } }
    show barBroken ((SyncBodyOut b _ _).1.bars.getD b default) = true
    rw [h]
    show barBroken (({ W with bars := W.bars.set b { W.bar b with state := .broken } } : World).bar b) = true
    rw [bars_set_self W b _ hb]; rfl
  · -- `reset()`
    rw [barReset_proven.2.1]
    by_cases h0 : (W.bar b).count > 0
    · by_cases h1 : (W.bar b).state ≠ .resetting
      · rw [if_pos h0, if_pos h1]
        show barBroken ((SyncBodyOut b _ _).1.bars.getD b default) = false
        rw [syncBodyOut_bars]
        show barBroken (({ W with bars := W.bars.set b { W.bar b with state := .resetting } } : World).bar b) = false
        rw [bars_set_self W b _ hb]; rfl
      · rw [if_pos h0, if_neg h1]
        show barBroken ((SyncBodyOut b _ _).1.bars.getD b default) = false
        rw [syncBodyOut_bars]
        have : (W.bar b).state = .resetting := by simpa using h1
        show barBroken (W.bar b) = false
        simp [barBroken, this]
    · rw [if_neg h0]
      show barBroken ((SyncBodyOut b _ _).1.bars.getD b default) = false
      rw [syncBodyOut_bars]
      show barBroken (({ W with bars := W.bars.set b { W.bar b with state := .filling } } : World).bar b) = false
      rw [bars_set_self W b _ hb]; rfl
  · -- `_release()`
    unfold barRelease
    simp only [M.bind_run, getB_run, setB_run]
    have h := (bk_condNotifyAll (W.bar b).cond).run
      { W with bars := W.bars.set b { W.bar b with state := .draining } }
    show barBroken ((condNotifyAll _ _).1.bars.getD b default) = false
    rw [h]
    show barBroken (({ W with bars := W.bars.set b { W.bar b with state := .draining } } : World).bar b) = false
    rw [bars_set_self W b _ hb]; rfl
  · -- `_exit()`
    unfold barExit
    simp only [M.bind_run, getB_run]
    by_cases h0 : (W.bar b).count = 0
    · have h0' : ((W.bar b).count == 0) = true := by simpa using h0
      rw [if_pos h0']
      by_cases h1 : ((W.bar b).state == .resetting || (W.bar b).state == .draining) = true
      · rw [M.ite_run, if_pos h1, M.bind_run, setB_run]
        dsimp only
        rw [M.bind_run, getB_run]
        dsimp only
        show barBroken ((condNotifyAll _ _).1.bars.getD b default) = _
        rw [(bk_condNotifyAll _).run]
        show barBroken (({ W with bars := W.bars.set b { W.bar b with state := .filling } } : World).bar b) = _
        rw [bars_set_self W b _ hb]
        have : (W.bar b).state ≠ .broken := by
          intro hs; simp [hs] at h1
        have h2 : ((W.bar b).state == .broken) = false := by simpa using this
        simp only [barBroken, h2]; rfl
      · rw [M.ite_run, if_neg h1]
        simp only [M.bind_run, M.pure_run, getB_run]
        show barBroken ((condNotifyAll _ _).1.bars.getD b default) = _
        rw [(bk_condNotifyAll _).run]; rfl
    · have h0' : ((W.bar b).count == 0) = false := by simpa using h0
      rw [if_neg (by simp [h0'])]
      rfl
  · -- a new `wait()` on a broken barrier
    intro l hbr hL hk hw
    have hs : (W.bar b).state = .broken := by simpa [barBroken] using hbr
    rw [barWait_proven.2.1, barBlock_proven.1, if_neg (by rw [hs]; simp)]
    dsimp only
    rw [barBlock_proven.2, if_pos hs]
    dsimp only
    rw [exit_spec]
    dsimp only
    rw [lockRelease_run l W hw hL, if_pos hk]

end PyLean.AsyncioLocks
