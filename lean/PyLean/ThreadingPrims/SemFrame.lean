import PyLean.ThreadingPrims.Basic

/-!
Every function except the three semaphore bodies leaves `World.sems` unchanged.
-/

namespace PyLean.ThreadingPrims

macro "sameS_tac" : tactic => `(tactic| repeat' (first
  | with_reducible apply_assumption
  | guar_step SameS.pre
  | with_reducible exact sameS_setL _ _ | with_reducible exact sameS_setC _ _
  | with_reducible exact sameS_setE _ _ | with_reducible exact sameS_setB _ _
  | with_reducible exact sameS_alloc
  | with_reducible exact sameS_getL _ | with_reducible exact sameS_getC _
  | with_reducible exact sameS_getS _ | with_reducible exact sameS_getE _
  | with_reducible exact sameS_getB _))

theorem sameS_lockTry (l : Nat) : Guar SameS (lockTry l) := by unfold lockTry; sameS_tac
theorem sameS_lockRelease (l : Nat) : Guar SameS (lockRelease l) := by unfold lockRelease; sameS_tac
theorem sameS_isOwned (c : Nat) : Guar SameS (isOwned c) := by
  have := sameS_lockTry; have := sameS_lockRelease; unfold isOwned; sameS_tac
theorem sameS_removeWaiter (c wl : Nat) : Guar SameS (removeWaiter c wl) := by
  unfold removeWaiter; sameS_tac
theorem sameS_waitBegin (c : Nat) (tmo : Bool) : Guar SameS (waitBegin c tmo) := by
  have := sameS_lockTry; have := sameS_lockRelease; have := sameS_isOwned
  unfold waitBegin; sameS_tac

theorem sameS_notifyLoop (c : Nat) : ∀ fuel n, Guar SameS (notifyLoop c fuel n)
  | 0, n => by rw [notifyLoop]; exact Guar.pure SameS.pre _
  | fuel + 1, n => by
    rw [notifyLoop]
    refine Guar.bind SameS.pre (sameS_getC c) fun cd => ?_
    split
    · exact Guar.pure SameS.pre _
    · refine Guar.ite ?_ (Guar.pure SameS.pre _)
      refine Guar.bind SameS.pre (Guar.tryCatch SameS.pre (Guar.bind SameS.pre
        (sameS_lockRelease _) fun _ => Guar.pure SameS.pre _) fun e => ?_) fun n' =>
        Guar.bind SameS.pre (sameS_removeWaiter _ _) fun _ => sameS_notifyLoop c fuel n'
      split
      · exact Guar.pure SameS.pre _
      · exact Guar.throw SameS.pre _

theorem sameS_notify (c : Nat) (n : Int) : Guar SameS (notify c n) := by
  have := sameS_isOwned; have := sameS_notifyLoop; unfold notify; sameS_tac
theorem sameS_notifyAll (c : Nat) : Guar SameS (notifyAll c) := by
  have := sameS_notify; unfold notifyAll; sameS_tac

theorem sameS_evSetBody (e : Nat) : Guar SameS (evSetBody e) := by
  have := sameS_notifyAll; unfold evSetBody; sameS_tac
theorem sameS_evClearBody (e : Nat) : Guar SameS (evClearBody e) := by
  unfold evClearBody; sameS_tac
theorem sameS_evWaitBody (e : Nat) (tmo : Bool) : Guar SameS (evWaitBody e tmo) := by
  have := sameS_waitBegin; unfold evWaitBody; sameS_tac
theorem sameS_barBreak (b : Nat) : Guar SameS (barBreak b) := by
  have := sameS_notifyAll; unfold barBreak; sameS_tac
theorem sameS_callAction (a : Act) : Guar SameS (callAction a) := by
  cases a <;> unfold callAction <;> sameS_tac
theorem sameS_barRelease (b : Nat) : Guar SameS (barRelease b) := by
  unfold barRelease
  refine Guar.tryCatch SameS.pre ?_ fun e =>
    Guar.bind SameS.pre (sameS_barBreak b) fun _ => Guar.throw SameS.pre _
  exact Guar.bind SameS.pre (sameS_getB b) fun x => Guar.bind SameS.pre (sameS_callAction _)
    fun _ => Guar.bind SameS.pre (sameS_getB b) fun y => Guar.bind SameS.pre (sameS_setB _ _)
    fun _ => sameS_notifyAll _
theorem sameS_barExit (b : Nat) : Guar SameS (barExit b) := by
  have := sameS_notifyAll; unfold barExit; sameS_tac
theorem sameS_barFin (b : Nat) : Guar SameS (do
      let x ← getB b
      setB b { x with count := x.count - 1 }
      barExit b : M Unit) := by
  have := sameS_barExit; sameS_tac
theorem sameS_barWaitFor (b : Nat) (i : Int) : Guar SameS (barWaitFor b i) := by
  have := sameS_waitBegin; unfold barWaitFor; sameS_tac
theorem sameS_barAfterEnter (b : Nat) : Guar SameS (barAfterEnter b) := by
  unfold barAfterEnter
  refine Guar.bind SameS.pre (sameS_getB b) fun x => Guar.bind SameS.pre (sameS_setB _ _) fun _ =>
    Guar.barFinally SameS.pre ?_ (sameS_barFin b)
  refine Guar.bind SameS.pre (sameS_getB b) fun y => Guar.ite ?_ (sameS_barWaitFor b _)
  exact Guar.bind SameS.pre (sameS_barRelease b) fun _ => Guar.pure SameS.pre _
theorem sameS_barEnter (b : Nat) : Guar SameS (barEnter b) := by
  have := sameS_waitBegin; have := sameS_barAfterEnter; unfold barEnter; sameS_tac
theorem sameS_barResetBody (b : Nat) : Guar SameS (barResetBody b) := by
  have := sameS_notifyAll; unfold barResetBody; sameS_tac
theorem sameS_condRace (c : Nat) : Guar SameS (condRace c) := ⟨fun _ => rfl⟩
theorem sameS_withLock (l : Nat) (p : Pt) : Guar SameS (withLock l p) := by
  unfold withLock; sameS_tac

end PyLean.ThreadingPrims
