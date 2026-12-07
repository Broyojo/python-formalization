import PyLean.ThreadingPrims.SemThm

/-! The critical sections of `Semaphore.release` and `BoundedSemaphore.release`. -/

namespace PyLean.ThreadingPrims

theorem sameS_ret_withExit (l : Nat) (r : Except Exc Val) : Guar SameS (ret [.withExit l] r) := by
  constructor; intro w
  rw [ret_cons]
  have h1 := (Guar.seg (m := resume (.withExit l) r)
    (Guar.bind SameS.pre (sameS_lockRelease l) fun _ => Guar.pure SameS.pre (Res.ret r))).run w
  unfold seg at h1 ⊢
  rcases e : resume (.withExit l) r w with ⟨w', x⟩
  rw [e] at h1
  rcases x with _ | (_ | _ | _) <;> exact h1

/-- After the critical section of `release` the world's `sems` are those `resume` left. -/
theorem ret_semRel_sems (s n l : Nat) (W : World) :
    (ret [.semRelEntered s n, .withExit l] (.ok (.bool true)) W).1.sems =
      (resume (.semRelEntered s n) (.ok (.bool true)) W).1.sems := by
  rw [ret_cons]
  unfold seg
  rcases e : resume (.semRelEntered s n) (.ok (.bool true)) W with ⟨V, x⟩
  rcases x with _ | (_ | r' | _)
  · exact (sameS_ret_withExit l _).run V
  · rfl
  · exact (sameS_ret_withExit l r').run V
  · rfl

theorem finish_seg_sems (t : Nat) (m : M Res) (W : World) :
    (finish t (seg m W)).sems = (m W).1.sems := by
  rw [finish_sems]; unfold seg; rcases m W with ⟨V, x⟩; rcases x <;> rfl

def addSem (st : SemSt) (n : Nat) : SemSt :=
  { st with value := st.value + n, relSum := st.relSum + n }

theorem setS_bind_sems {α} (s : Nat) (x : SemSt) (k : Unit → M α) (hk : ∀ a, Guar SameS (k a))
    (W : World) : ((setS s x >>= k) W).1.sems = W.sems.set s x :=
  (hk ()).run _

/-- `Semaphore.release(n)`'s critical section (`threading.py:533-535`) adds `n` to `_value`. -/
theorem semRel_step {w w' : World} {t L s n : Nat}
    (hc : (w.th t).ctl = .park (.acq L) [.semRelEntered s n, .withExit L])
    (hs : s < w.sems.length) (hb : (w.sem s).bounded = false) (hst : step w t = some w') :
    w'.sem s = addSem (w.sem s) n := by
  obtain ⟨_, rfl⟩ := step_acq hc hst
  generalize hW : ({ w with cur := t, locks := w.locks.set L { locked := true, holder := some t } } : World) = W
  have hWs : W.sems = w.sems := by rw [← hW]
  have hWsem : W.sem s = w.sem s := by unfold World.sem; rw [hWs]
  show (finish t _).sems.getD s default = _
  rw [finish_seg_sems, ret_semRel_sems]
  have e1 : resume (.semRelEntered s n) (.ok (.bool true)) W = semRelBody s n W := by
    show (getS s >>= fun st => if st.bounded then bsemRelBody s n else semRelBody s n) W = _
    rw [getS_bind, hWsem]
    simp only [hb]; rfl
  rw [e1]
  unfold semRelBody
  rw [getS_bind, setS_bind_sems _ _ _ (fun _ => Guar.bind SameS.pre (sameS_notify _ _) fun _ =>
    Guar.pure SameS.pre _), getD_set', hWs]
  simp [hs, addSem, hWsem]

/-- `BoundedSemaphore.release(n)`'s critical section (`threading.py:579-583`): it raises
`ValueError('Semaphore released too many times')` and changes nothing exactly when
`_value + n > _initial_value`; otherwise it adds `n`. -/
theorem bsemRel_step {w w' : World} {t L s n : Nat}
    (hc : (w.th t).ctl = .park (.acq L) [.semRelEntered s n, .withExit L])
    (hs : s < w.sems.length) (hl : L < w.locks.length) (hb : (w.sem s).bounded = true)
    (hst : step w t = some w') :
    ((w.sem s).value + n > (w.sem s).init → w'.sem s = w.sem s ∧
      w'.log = w.log ++ [(t, (w.th t).pc, (w.th t).op,
        .error (.valueError "Semaphore released too many times"))]) ∧
    (¬ (w.sem s).value + n > (w.sem s).init → w'.sem s = addSem (w.sem s) n) := by
  obtain ⟨_, rfl⟩ := step_acq hc hst
  generalize hW : ({ w with cur := t, locks := w.locks.set L { locked := true, holder := some t } } : World) = W
  have hWs : W.sems = w.sems := by rw [← hW]
  have hWt : W.ths = w.ths := by rw [← hW]
  have hWg : W.log = w.log := by rw [← hW]
  have hWl : (W.lock L).locked = true := by
    rw [← hW]; exact congrArg LockSt.locked (lock_set_self { w with cur := t } L _ hl)
  have hWsem : W.sem s = w.sem s := by unfold World.sem; rw [hWs]
  have e1 : resume (.semRelEntered s n) (.ok (.bool true)) W = bsemRelBody s n W := by
    show (getS s >>= fun st => if st.bounded then bsemRelBody s n else semRelBody s n) W = _
    rw [getS_bind, hWsem]
    simp only [hb]; rfl
  constructor
  · intro hgt
    have e2 : bsemRelBody s n W = (W, .error (.valueError "Semaphore released too many times")) := by
      unfold bsemRelBody; rw [getS_bind, hWsem]; simp only [hgt]; rfl
    have h3 : ret [.semRelEntered s n, .withExit L] (.ok (.bool true)) W =
        ({ W with locks := W.locks.set L {} }, .ok (.ret (.error
          (.valueError "Semaphore released too many times")))) := by
      rw [ret_cons, seg_err (e1.trans e2)]
      exact ret_withExit L _ _ hWl
    rw [seg_ok h3, finish_ret]
    refine ⟨?_, ?_⟩
    · show W.sems.getD s default = _
      rw [hWs]; rfl
    · show W.log ++ _ = _
      simp [hWg, World.th, hWt]
  · intro hle
    show (finish t _).sems.getD s default = _
    rw [finish_seg_sems, ret_semRel_sems, e1]
    unfold bsemRelBody
    rw [getS_bind, hWsem]
    simp only [hle]
    show ((setS s _ >>= _) W).1.sems.getD s default = _
    rw [setS_bind_sems _ _ _ (fun _ => Guar.bind SameS.pre (sameS_notify _ _) fun _ =>
      Guar.pure SameS.pre _), getD_set', hWs]
    simp [hs, addSem]

end PyLean.ThreadingPrims
