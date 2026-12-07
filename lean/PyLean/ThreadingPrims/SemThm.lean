import PyLean.ThreadingPrims.Sem

/-!
# The semaphore entries

The invariant (`Sem.lean`) and what one critical section does: the step in which a thread takes
the semaphore's lock in `acquire` or `release`, computed from the model.
-/

namespace PyLean.ThreadingPrims

theorem setS_sem (w : World) (s s' : Nat) (x : SemSt) (h : s < w.sems.length) :
    ({ w with sems := w.sems.set s x } : World).sem s' = if s = s' then x else w.sem s' := by
  show (w.sems.set s x).getD s' default = if s = s' then x else w.sems.getD s' default
  rw [getD_set']
  by_cases e : s = s'
  · subst e; simp [h]
  · simp [e]

theorem lockTry_run (l : Nat) (w : World) : lockTry l w =
    if (w.lock l).locked then (w, .ok false)
    else ({ w with locks := w.locks.set l { locked := true, holder := some w.cur } }, .ok true) := by
  unfold lockTry
  by_cases h : (w.lock l).locked = true
  · simp only [M.bind_run, getL, read, h, ite_true]; rfl
  · simp only [M.bind_run, getL, read, h]; rfl

theorem lockRelease_run (l : Nat) (w : World) : lockRelease l w =
    if (w.lock l).locked then ({ w with locks := w.locks.set l {} }, .ok ())
    else (w, .error (.runtimeError "release unlocked lock")) := by
  unfold lockRelease
  by_cases h : (w.lock l).locked = true
  · simp only [M.bind_run, getL, read, h]; rfl
  · simp only [M.bind_run, getL, read, h]; rfl

def decSem (st : SemSt) : SemSt := { st with value := st.value - 1, acqOk := st.acqOk + 1 }

theorem semLoop_pos (s : Nat) (b t e : Bool) (w : World) (h : (w.sem s).value ≠ 0) :
    semLoop s b t e w =
      ({ w with sems := w.sems.set s (decSem (w.sem s)) }, .ok (.ret (.ok (.bool true)))) := by
  unfold semLoop
  rw [getS_bind]
  have : ((w.sem s).value == 0) = false := by simpa using h
  simp only [this]
  rfl

theorem semLoop_zero_nb (s : Nat) (t e : Bool) (w : World) (h : (w.sem s).value = 0) :
    semLoop s false t e w = (w, .ok (.ret (.ok (.bool false)))) := by
  unfold semLoop
  rw [getS_bind]
  have : ((w.sem s).value == 0) = true := by simpa using h
  simp only [this]
  rfl

theorem resume_withExit (l : Nat) (r : Except Exc Val) (w : World) (h : (w.lock l).locked = true) :
    resume (.withExit l) r w = ({ w with locks := w.locks.set l {} }, .ok (.ret r)) := by
  simp only [resume, M.bind_run, lockRelease_run, h, ite_true]; rfl

theorem ret_cons (p : Pt) (k : List Pt) (r : Except Exc Val) (w : World) : ret (p :: k) r w =
    match seg (resume p r) w with
    | (w', .ok (.park q k')) => (w', .ok (.park q (k' ++ k)))
    | (w', .ok (.ret r')) => ret k r' w'
    | (w', .ok .oos) => (w', .ok .oos)
    | (w', .error e) => (w', .error e) := rfl

theorem seg_ok {m : M Res} {w w' : World} {r : Res} (h : m w = (w', .ok r)) : seg m w = (w', .ok r) := by
  unfold seg; rw [h]

theorem seg_err {m : M Res} {w w' : World} {e : Exc} (h : m w = (w', .error e)) :
    seg m w = (w', .ok (.ret (.error e))) := by
  unfold seg; rw [h]

/-- A delivered value passes through `with` exit when the lock is held. -/
theorem ret_withExit (l : Nat) (r : Except Exc Val) (w : World) (h : (w.lock l).locked = true) :
    ret [.withExit l] r w = ({ w with locks := w.locks.set l {} }, .ok (.ret r)) := by
  rw [ret_cons, seg_ok (resume_withExit l r w h)]; rfl

/-- The step of a thread parked at a blocking acquire of an unlocked lock. -/
theorem step_acq {w w' : World} {t l : Nat} {k : List Pt} (hc : (w.th t).ctl = .park (.acq l) k)
    (hst : step w t = some w') :
    (w.lock l).locked = false ∧
    w' = finish t (seg (ret k (.ok (.bool true)))
      { w with cur := t, locks := w.locks.set l { locked := true, holder := some t } }) := by
  dsimp only [step] at hst
  simp only [hc] at hst
  split at hst
  · cases hst
  · rename_i hL
    cases hst
    refine ⟨by simpa [World.lock] using hL, ?_⟩
    have : ¬ (w.lock l).locked = true := by simpa [World.lock] using hL
    congr 1
    unfold seg
    rw [M.bind_run, lockTry_run]
    simp only [World.lock] at this ⊢
    simp only [this]
    rfl

theorem lock_set_self (w : World) (l : Nat) (x : LockSt) (h : l < w.locks.length) :
    ({ w with locks := w.locks.set l x } : World).lock l = x := by
  show (w.locks.set l x).getD l default = x
  rw [getD_set']; simp [h]

theorem finish_ret (t : Nat) (w : World) (r : Except Exc Val) :
    finish t (w, .ok (.ret r)) =
      setTh t { w.th t with ctl := .next, pc := (w.th t).pc + 1 }
        { w with log := w.log ++ [(t, (w.th t).pc, (w.th t).op, r)] } := rfl

/-- `Semaphore.acquire`'s critical section (`threading.py:505-520`): entered with `_value > 0`,
`acquire` returns `True` and `_value` drops by one; entered with `_value == 0` and
`blocking=False`, it returns `False` and the semaphore is unchanged. -/
theorem semAcq_step {w w' : World} {t L s : Nat} {b tmo : Bool}
    (hc : (w.th t).ctl = .park (.acq L) [.semEntered s b tmo, .withExit L])
    (hs : s < w.sems.length) (hl : L < w.locks.length) (hst : step w t = some w') :
    (0 < (w.sem s).value → (w'.sem s).value = (w.sem s).value - 1 ∧
        w'.log = w.log ++ [(t, (w.th t).pc, (w.th t).op, .ok (.bool true))]) ∧
    ((w.sem s).value = 0 → b = false →
        w'.sem s = w.sem s ∧ w'.log = w.log ++ [(t, (w.th t).pc, (w.th t).op, .ok (.bool false))]) := by
  obtain ⟨_, rfl⟩ := step_acq hc hst
  generalize hW : ({ w with cur := t, locks := w.locks.set L { locked := true, holder := some t } } : World) = W
  have hWs : W.sems = w.sems := by rw [← hW]
  have hWt : W.ths = w.ths := by rw [← hW]
  have hWg : W.log = w.log := by rw [← hW]
  have hWl : (W.lock L).locked = true := by
    rw [← hW]; exact congrArg LockSt.locked (lock_set_self { w with cur := t } L _ hl)
  have hWsem : W.sem s = w.sem s := by unfold World.sem; rw [hWs]
  constructor
  · intro hv
    have h1 : semLoop s b tmo false W =
        ({ W with sems := W.sems.set s (decSem (W.sem s)) }, .ok (.ret (.ok (.bool true)))) :=
      semLoop_pos s b tmo false W (by rw [hWsem]; omega)
    have h2 : resume (.semEntered s b tmo) (.ok (.bool true)) W =
        ({ W with sems := W.sems.set s (decSem (W.sem s)) }, .ok (.ret (.ok (.bool true)))) := h1
    have h3 : ret [.semEntered s b tmo, .withExit L] (.ok (.bool true)) W =
        ({ W with sems := W.sems.set s (decSem (W.sem s)), locks := W.locks.set L {} },
          .ok (.ret (.ok (.bool true)))) := by
      rw [ret_cons, seg_ok h2]
      exact ret_withExit L _ _ hWl
    rw [seg_ok h3, finish_ret]
    refine ⟨?_, ?_⟩
    · show ((W.sems.set s _).getD s default).value = _
      rw [getD_set', hWs]; simp [hs, decSem, hWsem]
    · show W.log ++ _ = _
      simp [hWg, World.th, hWt]
  · intro hv hb
    subst hb
    have h2 : resume (.semEntered s false tmo) (.ok (.bool true)) W =
        (W, .ok (.ret (.ok (.bool false)))) :=
      semLoop_zero_nb s tmo false W (by rw [hWsem]; exact hv)
    have h3 : ret [.semEntered s false tmo, .withExit L] (.ok (.bool true)) W =
        ({ W with locks := W.locks.set L {} }, .ok (.ret (.ok (.bool false)))) := by
      rw [ret_cons, seg_ok h2]
      exact ret_withExit L _ _ hWl
    rw [seg_ok h3, finish_ret]
    refine ⟨?_, ?_⟩
    · show (W.sems.getD s default) = _
      rw [hWs]; rfl
    · show W.log ++ _ = _
      simp [hWg, World.th, hWt]

end PyLean.ThreadingPrims
