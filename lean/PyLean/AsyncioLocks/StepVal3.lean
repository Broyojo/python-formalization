import PyLean.AsyncioLocks.StepVal2

/-!
# One step of `Semaphore` and `BoundedSemaphore` (`Lib/asyncio/locks.py:352-465`)
-/

namespace PyLean.AsyncioLocks

/-- `fut` is pending: the waiter sleeps. -/
def asleep (w : World) (f : Nat) : Bool := (w.fut f).st == .pending

/-- **`Semaphore._wake_up_next`** (`locks.py:437-448`): `True` exactly if a waiter sleeps; then the
first of those that sleep gets `True` and the value goes down by one; else `False`, with nothing
changed. The deque is as before in both cases. -/
def WakeUpNextSpec (F : Nat → M Bool) : Prop :=
  ∀ (w : World) (s : Nat), s < w.sems.length →
    ((∀ g ∈ (w.sem s).waiters, (w.fut g).st ≠ .pending) → F s w = (w, .ok false)) ∧
    (∀ D g R, (w.sem s).waiters = D ++ g :: R → (∀ d ∈ D, (w.fut d).st ≠ .pending) → (w.fut g).st = .pending →
      F s w = (setSW (resolveW w g (.result (.bool true))) s { w.sem s with value := (w.sem s).value - 1 },
        .ok true))

/-- 1 for a `CancelledError` with a future that has a result, else 0. -/
def back : Except Exc Val → FSt → Int
  | .error .cancelled, .result _ => 1
  | _, _ => 0

/-- What an `acquire` that is cancelled after it was handed a permit puts back. -/
def putBack (w : World) (f : Nat) (exc : Option Exc) : Int :=
  back (awaited w f exc) (w.fut f).st

/-- **`Semaphore.acquire`** (`locks.py:386-426`). Started: a permit is taken at once, with `True`,
exactly if the value is not 0 and every waiter is cancelled; else a fresh pending future at the end
of `_waiters`, on which the coroutine waits. Resumed, its future leaves `_waiters` for every
outcome; a permit that it was handed is put back exactly if `CancelledError` comes (thrown in after
the grant); and then, again for every outcome, as many permits as there are go to the waiters that
sleep, the first ones first, each of which gets `True`: with `v` permits and `n` sleepers the first
`k = min v n` of them, and `v - k` permits stay. The result is `True`, or the exception goes on.
`acqOk` counts the acquisitions; it is not a field of the class. Assumed: the deque holds
futures that exist, each once, as `acquire` makes a fresh one each time. -/
def SemAcquireSpec (start : Nat → M Susp) (resume : Nat → Nat → Option Exc → M Susp) : Prop :=
  ∀ (w : World) (s : Nat), s < w.sems.length →
    (((w.sem s).value ≠ 0 ∧ ∀ g ∈ (w.sem s).waiters, (w.fut g).st = .cancelled) →
      start s w = (setSW w s { w.sem s with value := (w.sem s).value - 1, acqOk := (w.sem s).acqOk + 1 },
        .ok (.ret (.bool true)))) ∧
    (¬ ((w.sem s).value ≠ 0 ∧ ∀ g ∈ (w.sem s).waiters, (w.fut g).st = .cancelled) →
      start s w =
        (setSW (withFut w (.sem s)) s { w.sem s with waiters := (w.sem s).waiters ++ [w.futs.length] },
          .ok (.wait w.futs.length (.semAcq s w.futs.length)))) ∧
    ∀ (f : Nat) (exc : Option Exc), f ∈ (w.sem s).waiters → (w.sem s).waiters.Nodup →
      (∀ g ∈ (w.sem s).waiters, g < w.futs.length) →
      let v := (w.sem s).value + putBack w f exc
      let L := (w.sem s).waiters.erase f
      let P := L.filter (asleep w)
      let k := min v.toNat P.length
      resume s f exc w =
        (setSW (resolveL (.bool true) w (P.take k)) s { w.sem s with
            value := v - k, waiters := L,
            acqOk := (w.sem s).acqOk + (match awaited w f exc with | .ok _ => 1 | .error _ => 0) },
          endsWith (awaited w f exc) (.bool true))

/-- `BoundedSemaphore.release` and, without a bound, `Semaphore.release`: a permit goes to the first
waiter that sleeps, and the value stays; if none sleeps, the value goes up by one. -/
def Released (w : World) (s : Nat) (w' : World) : Prop :=
  ((∀ g ∈ (w.sem s).waiters, (w.fut g).st ≠ .pending) →
    w' = setSW w s { w.sem s with value := (w.sem s).value + 1, relOk := (w.sem s).relOk + 1 }) ∧
  (∀ D g R, (w.sem s).waiters = D ++ g :: R → (∀ d ∈ D, (w.fut d).st ≠ .pending) → (w.fut g).st = .pending →
    w' = setSW (resolveW w g (.result (.bool true))) s { w.sem s with relOk := (w.sem s).relOk + 1 })

/-- **`BoundedSemaphore.release`** (`locks.py:462-465`): `ValueError` with its text, and nothing
changed, exactly if the value has reached the bound; else what `Semaphore.release` does (and that is
the same for a semaphore without a bound). -/
def BoundedReleaseSpec (F : Nat → M Unit) : Prop :=
  ∀ (w : World) (s : Nat), s < w.sems.length →
    (∀ b, (w.sem s).bound = some b →
      ((w.sem s).value ≥ b →
        F s w = (w, .error (.valueError "BoundedSemaphore released too many times"))) ∧
      ((w.sem s).value < b → ∃ w', Released w s w' ∧ F s w = (w', .ok ()))) ∧
    ((w.sem s).bound = none → ∃ w', Released w s w' ∧ F s w = (w', .ok ()))

/-- The attributes that the constructor of a `BoundedSemaphore` sets, `none` for one that is not set. -/
structure BSemObj where
  boundValue : Option Int := none
  value : Option Int := none
  /-- `some none` is `_waiters = None`. -/
  waiters : Option (Option (List Nat)) := none
  deriving DecidableEq, Repr

/-- **`BoundedSemaphore.__init__`** (`locks.py:458-460`), with `Semaphore.__init__` (`:367-371`). -/
def bsemInit (v : Int) (o : BSemObj) : BSemObj × Except Exc Unit :=
  let o := { o with boundValue := some v }
  if v < 0 then (o, .error (.valueError "Semaphore initial value must be >= 0"))
  else
    let o := { o with waiters := some none }
    let o := { o with value := some v }
    (o, .ok ())

/-- `BoundedSemaphore(v)`: for `v ≥ 0` the bound and the value are `v` and there is no waiter, so
that `v` calls of `acquire` in a row take a permit at once and the next one waits (stated by the
model's object `semNew v true`, which is the one that the other statements use); below 0
`ValueError` with its text. -/
def BoundedInitSpec (F : Int → BSemObj → BSemObj × Except Exc Unit) : Prop :=
  ∀ (v : Int),
    (v < 0 → (F v {}).2 = .error (.valueError "Semaphore initial value must be >= 0") ∧
      semNew v true = .error (.valueError "Semaphore initial value must be >= 0")) ∧
    (0 ≤ v → F v {} = ({ boundValue := some v, value := some v, waiters := some none }, .ok ()) ∧
      ∃ x, semNew v true = .ok x ∧ x.bound = (F v {}).1.boundValue ∧ some x.value = (F v {}).1.value ∧
        x.waiters = [] ∧
        ∀ (w : World) (s : Nat), s < w.sems.length → w.sem s = x →
          (0 < v → ∃ w', semAcquire0 s w = (w', .ok none) ∧ (w'.sem s).value = v - 1 ∧ (w'.sem s).waiters = []) ∧
          (v = 0 → (semAcquire0 s w).2 = .ok (some w.futs.length)) ∧
          semRelease s w = (w, .error (.valueError "BoundedSemaphore released too many times")))

/-! ## Proofs -/

theorem sem_setSW (w : World) (s : Nat) (hl : s < w.sems.length) (x : SemSt) : (setSW w s x).sem s = x := by
  unfold setSW World.sem; rw [getD_set, if_pos ⟨rfl, hl⟩]

theorem setSW_setSW (w : World) (s : Nat) (x y : SemSt) : setSW (setSW w s x) s y = setSW w s y := by
  simp only [setSW, List.set_set]

theorem setSW_self (w : World) (s : Nat) : setSW w s (w.sem s) = w := by
  unfold setSW World.sem; rw [set_getD_self]

theorem resolveL_setSW (v : Val) : ∀ (L : List Nat) (w : World) (s : Nat) (x : SemSt),
    resolveL v (setSW w s x) L = setSW (resolveL v w L) s x
  | [], _, _, _ => rfl
  | f :: fs, w, s, x => by
    unfold resolveL
    have e : (setSW w s x).fut f = w.fut f := rfl
    rw [e]
    by_cases hp : (w.fut f).st = .pending
    · rw [if_pos hp, if_pos hp]
      exact resolveL_setSW v fs (resolveW w f (.result v)) s x
    · rw [if_neg hp, if_neg hp]; exact resolveL_setSW v fs w s x

theorem resolveL_sems (v : Val) : ∀ (L : List Nat) (w : World), (resolveL v w L).sems = w.sems
  | [], _ => rfl
  | f :: fs, w => by
    unfold resolveL
    rw [resolveL_sems v fs]
    split <;> rfl

theorem semScan_none (s : Nat) : ∀ (L : List Nat) (w : World), (∀ g ∈ L, (w.fut g).st ≠ .pending) →
    semWakeScan s L w = (w, .ok false)
  | [], _, _ => rfl
  | f :: fs, w, h => by
    unfold semWakeScan
    rw [M.bind_run, getFut_run]; dsimp only
    rw [if_neg (by simp [h f List.mem_cons_self])]
    exact semScan_none s fs w fun g hg => h g (List.mem_cons_of_mem _ hg)

theorem semScan_first (s : Nat) (w : World) : ∀ (D : List Nat) (g : Nat) (R : List Nat),
    (∀ d ∈ D, (w.fut d).st ≠ .pending) → (w.fut g).st = .pending →
    semWakeScan s (D ++ g :: R) w =
      (setSW (resolveW w g (.result (.bool true))) s { w.sem s with value := (w.sem s).value - 1 }, .ok true)
  | [], g, R, _, hp => by
    rw [List.nil_append]; unfold semWakeScan
    rw [M.bind_run, getFut_run]; dsimp only
    rw [if_pos (by simp [hp])]
    simp only [M.bind_run, getS_run, setS_run]
    have := futSetResult_resolve g (.bool true)
      (setSW w s { w.sem s with value := (w.sem s).value - 1 }) hp
    unfold setSW at this
    rw [this]; rfl
  | d :: D, g, R, hD, hp => by
    rw [List.cons_append]; unfold semWakeScan
    rw [M.bind_run, getFut_run]; dsimp only
    rw [if_neg (by simp [hD d List.mem_cons_self])]
    exact semScan_first s w D g R (fun x hx => hD x (List.mem_cons_of_mem _ hx)) hp

theorem wakeUpNext_spec : WakeUpNextSpec semWakeUpNext := by
  intro w s _
  refine ⟨fun h => ?_, fun D g R hL hD hp => ?_⟩
  · unfold semWakeUpNext
    rw [M.bind_run, getS_run]; dsimp only
    split
    · rfl
    · exact semScan_none s _ w h
  · unfold semWakeUpNext
    rw [M.bind_run, getS_run]; dsimp only
    rw [if_neg (by rw [hL]; simp)]
    have := semScan_first s w D g R hD hp
    rw [← hL] at this; exact this

/-- A list with a sleeper splits at the first one. -/
theorem split_asleep (w : World) : ∀ (L : List Nat) (g : Nat) (P : List Nat), L.filter (asleep w) = g :: P →
    ∃ D R, L = D ++ g :: R ∧ (∀ d ∈ D, (w.fut d).st ≠ .pending) ∧ (w.fut g).st = .pending ∧
      R.filter (asleep w) = P
  | [], _, _, h => by cases h
  | a :: L, g, P, h => by
    by_cases ha : asleep w a = true
    · rw [List.filter_cons_of_pos ha] at h; cases h
      exact ⟨[], L, rfl, by simp, by simpa [asleep] using ha, rfl⟩
    · rw [List.filter_cons_of_neg ha] at h
      obtain ⟨D, R, h1, h2, h3, h4⟩ := split_asleep w L g P h
      refine ⟨a :: D, R, by rw [h1]; rfl, fun d hd => ?_, h3, h4⟩
      rcases List.mem_cons.1 hd with rfl | hd
      · simpa [asleep] using ha
      · exact h2 d hd

/-- The loop at the end of `acquire` in closed form. -/
theorem semWakeLoop_run (s : Nat) : ∀ (n : Nat) (w : World), s < w.sems.length →
    (w.sem s).waiters.Nodup → (∀ g ∈ (w.sem s).waiters, g < w.futs.length) →
    ((w.sem s).waiters.filter (asleep w)).length < n →
    semWakeLoop s n w =
      (let P := (w.sem s).waiters.filter (asleep w)
       let k := min (w.sem s).value.toNat P.length
       setSW (resolveL (.bool true) w (P.take k)) s { w.sem s with value := (w.sem s).value - k }, .ok ())
  | 0, _, _, _, _, hn => absurd hn (Nat.not_lt_zero _)
  | n + 1, w, hl, hnd, hr, hn => by
    rw [semWakeLoop, M.bind_run, getS_run]; dsimp only
    have h0 : ∀ k : Nat, k = 0 → setSW (resolveL (.bool true) w
        (((w.sem s).waiters.filter (asleep w)).take k)) s { w.sem s with value := (w.sem s).value - k } = w := by
      intro k hk; subst hk
      rw [List.take_zero, show (w.sem s).value - ((0 : Nat) : Int) = (w.sem s).value by simp]
      exact setSW_self w s
    by_cases hv : (w.sem s).value > 0
    · rw [if_pos hv, M.bind_run]
      cases hP : (w.sem s).waiters.filter (asleep w) with
      | nil =>
        have hnone : ∀ g ∈ (w.sem s).waiters, (w.fut g).st ≠ .pending := by
          intro g hg hp
          have : g ∈ (w.sem s).waiters.filter (asleep w) := List.mem_filter.2 ⟨hg, by simp [asleep, hp]⟩
          rw [hP] at this; cases this
        rw [(wakeUpNext_spec w s hl).1 hnone]
        have := h0 0 rfl
        rw [hP] at this
        simp only [List.length_nil, Nat.min_zero, Bool.false_eq_true, ite_false, M.pure_run]
        rw [this]
      | cons g P =>
        obtain ⟨D, R, h1, h2, h3, h4⟩ := split_asleep w _ g P hP
        rw [(wakeUpNext_spec w s hl).2 D g R h1 h2 h3]
        dsimp only
        simp only [ite_true]
        have hgl : g < w.futs.length := hr g (by rw [h1]; simp)
        generalize hW : setSW (resolveW w g (.result (.bool true))) s
          { w.sem s with value := (w.sem s).value - 1 } = W
        have hWs : W.sem s = { w.sem s with value := (w.sem s).value - 1 } := by
          rw [← hW]; exact sem_setSW _ s hl _
        have hWf : ∀ x, W.fut x = if g = x then { w.fut g with st := .result (.bool true), cbs := [] } else w.fut x := by
          intro x; rw [← hW]; exact resolveW_fut w g _ x hgl
        have hWP : (W.sem s).waiters.filter (asleep W) = P := by
          rw [hWs]; simp only
          rw [h1, List.filter_append]
          have hg : asleep W g = false := by simp [asleep, hWf]
          rw [List.filter_cons_of_neg (by simp [hg]), ← h4]
          rw [h1] at hnd
          have hnd2 := List.nodup_append.1 hnd
          have hgR : g ∉ R := (List.nodup_cons.1 hnd2.2.1).1
          have hD : D.filter (asleep W) = [] := by
            rw [List.filter_eq_nil_iff]
            intro d hd
            have hne : g ≠ d := fun e => hnd2.2.2 d hd g (by simp) e.symm
            simp [asleep, hWf, hne, h2 d hd]
          rw [hD, List.nil_append]
          apply List.filter_congr
          intro x hx
          have hne : g ≠ x := fun e => hgR (e ▸ hx)
          simp [asleep, hWf, hne]
        have ih := semWakeLoop_run s n W (by rw [← hW]; simpa [setSW, resolveW] using hl)
          (by rw [hWs]; exact hnd) (by rw [hWs]; intro x hx; rw [← hW]; simpa [setSW, resolveW] using hr x hx)
          (by rw [hWP]; rw [hP] at hn; simp at hn; omega)
        rw [ih]
        dsimp only
        rw [hWP, hWs]
        dsimp only
        obtain ⟨m, hm⟩ : ∃ m : Nat, (w.sem s).value = m + 1 := ⟨((w.sem s).value - 1).toNat, by omega⟩
        rw [hm]
        have e1 : ((m : Int) + 1 - 1).toNat = m := by omega
        have e2 : ((m : Int) + 1).toNat = m + 1 := by omega
        rw [e1, e2, List.length_cons, Nat.succ_min_succ, List.take_succ_cons]
        conv => rhs; rw [resolveL, if_pos h3]
        rw [← hW, resolveL_setSW, setSW_setSW]
        congr 3
        push_cast; omega
    · rw [if_neg hv]
      have hk : min (w.sem s).value.toNat ((w.sem s).waiters.filter (asleep w)).length = 0 := by
        have : (w.sem s).value.toNat = 0 := by omega
        rw [this, Nat.zero_min]
      exact congrArg (·, _) (h0 _ hk).symm

theorem semR2_run (s f : Nat) (exc : Option Exc) (w : World) (r : Except Exc Val) (hr : awaited w f exc = r)
    (W : World) (hW : W = eraseS w s f) (hl : s < w.sems.length) :
    semR2 s f (r.map fun _ => ()) W =
      (setSW w s { w.sem s with value := (w.sem s).value + putBack w f exc, waiters := (w.sem s).waiters.erase f },
        r.map fun _ => ()) := by
  have hWf : W.fut f = w.fut f := by rw [hW]; rfl
  have h0 : setSW w s { w.sem s with value := (w.sem s).value + 0, waiters := (w.sem s).waiters.erase f } = W := by
    rw [hW, Int.add_zero]; rfl
  have hp : putBack w f exc = back r (w.fut f).st := by unfold putBack; rw [hr]
  cases r with
  | ok v => rw [hp]; show (W, _) = _; exact congrArg (·, _) h0.symm
  | error e =>
    by_cases he : e = .cancelled
    · subst he
      show semR2 s f (.error .cancelled) W = _
      rw [semR2_cancel, hWf, hp]
      cases hs : (w.fut f).st with
      | pending => simp only [isR, hs]; exact congrArg (·, _) h0.symm
      | cancelled => simp only [isR, hs]; exact congrArg (·, _) h0.symm
      | result v =>
        have : isR (w.fut f) = true := by simp [isR, hs]
        rw [if_pos this]
        refine congrArg (·, _) ?_
        rw [hW]
        unfold incS
        rw [eraseS_sem w s f hl]
        show setSW (setSW w s _) s _ = _
        rw [setSW_setSW]; rfl
    · have hp0 : putBack w f exc = 0 := by
        rw [hp]; cases e <;> first | exact absurd rfl he | rfl
      rw [hp0]
      have : semR2 s f (.error e) W = (W, .error e) := by
        cases e <;> first | exact absurd rfl he | rfl
      show semR2 s f (.error e) W = _
      rw [this]; exact congrArg (·, _) h0.symm

theorem locked_iff (w : World) (s : Nat) : (!lockedB w s) = true ↔
    ((w.sem s).value ≠ 0 ∧ ∀ g ∈ (w.sem s).waiters, (w.fut g).st = .cancelled) := by
  simp [lockedB, Fut.isCancelled]

theorem semAcquire_spec : SemAcquireSpec (fun s => opStart 0 (.sAcq s))
    (fun s f exc => resumeFrame (.semAcq s f) exc) := by
  intro w s hl
  refine ⟨fun h => ?_, fun h => ?_, fun f exc hm hnd hr => ?_⟩
  · have : lockedB w s = false := by simpa using (locked_iff w s).2 h
    simp only [opStart, M.bind_run, semAcquire0_run, if_pos this, M.pure_run]; rfl
  · have : ¬ lockedB w s = false := fun c => h ((locked_iff w s).1 (by rw [c]; rfl))
    simp only [opStart, M.bind_run, semAcquire0_run, if_neg this, M.pure_run]; rfl
  · dsimp only
    have hfin : semFin s f w = (eraseS w s f, .ok ()) := by rw [semFin_run, if_pos hm]
    have h1 : capture (finallyM (discard (awaitResume f exc)) (semFin s f)) w =
        (eraseS w s f, .ok ((awaited w f exc).map fun _ => ())) := by
      rw [capture_run, tryFin_run f exc _ w _ hfin]
    generalize hv : (w.sem s).value + putBack w f exc = v
    generalize hL : (w.sem s).waiters.erase f = L
    have h2 := semR2_run s f exc w _ rfl _ rfl hl
    rw [hv, hL] at h2
    generalize hX : ({ w.sem s with value := v, waiters := L } : SemSt) = X at h2
    have hXs : (setSW w s X).sem s = X := sem_setSW w s hl X
    have hXw : X.waiters = L := by rw [← hX]
    have hXv : X.value = v := by rw [← hX]
    have hloop := semWakeLoop_run s (L.length + 1) (setSW w s X) (by simpa [setSW] using hl)
      (by rw [hXs, hXw, ← hL]; exact hnd.erase f)
      (by rw [hXs, hXw, ← hL]; intro g hg; exact hr g (List.mem_of_mem_erase hg))
      (by rw [hXs, hXw]; exact Nat.lt_succ_of_le (List.length_filter_le _ _))
    dsimp only at hloop
    have hpe : asleep (setSW w s X) = asleep w := rfl
    rw [hXs, hXw, hXv, hpe, resolveL_setSW, setSW_setSW] at hloop
    simp only [resumeFrame]
    rw [M.bind_run, semAcquireResume_unfold, M.bind_run, h1]
    dsimp only
    rw [M.bind_run, capture_run, h2]
    dsimp only
    unfold semTail
    rw [M.bind_run, getS_run]; dsimp only
    rw [hXs, hXw, M.bind_run, hloop]; dsimp only
    cases awaited w f exc with
    | error e =>
      simp only [Except.map, rethrow_error, M.bind_run, endsWith]
      rw [← hX]
      simp only [Nat.add_zero]
    | ok u =>
      simp only [Except.map, rethrow_ok, M.bind_run, endsWith, getS_run, setS_run, M.pure_run]
      rw [sem_setSW _ _ (by rw [resolveL_sems]; exact hl)]
      show (setSW (setSW _ s _) s _, _) = _
      rw [setSW_setSW, ← hX]

/-- `_value += 1`, then `_wake_up_next()`. -/
theorem released_run (w : World) (s : Nat) (hl : s < w.sems.length) (x : SemSt)
    (hx : x = { w.sem s with value := (w.sem s).value + 1, relOk := (w.sem s).relOk + 1 }) :
    ∃ w', Released w s w' ∧ (discard (semWakeUpNext s) : M Unit) (setSW w s x) = (w', .ok ()) := by
  have hl' : s < (setSW w s x).sems.length := by simpa [setSW] using hl
  obtain ⟨a, b⟩ := wakeUpNext_spec (setSW w s x) s hl'
  rw [sem_setSW w s hl] at a b
  have hxw : x.waiters = (w.sem s).waiters := by rw [hx]
  rw [hxw] at a b
  cases hP : (w.sem s).waiters.filter (asleep w) with
  | nil =>
    have hnone : ∀ g ∈ (w.sem s).waiters, (w.fut g).st ≠ .pending := by
      intro g hg hp
      have : g ∈ (w.sem s).waiters.filter (asleep w) := List.mem_filter.2 ⟨hg, by simp [asleep, hp]⟩
      rw [hP] at this; cases this
    refine ⟨setSW w s x, ⟨fun _ => by rw [hx], fun D g R h1 _ h3 => absurd h3 (hnone g (by rw [h1]; simp))⟩, ?_⟩
    rw [discard_run, a hnone]
  | cons g P =>
    obtain ⟨D, R, h1, h2, h3, -⟩ := split_asleep w _ g P hP
    refine ⟨setSW (resolveW w g (.result (.bool true))) s { w.sem s with relOk := (w.sem s).relOk + 1 },
      ⟨fun h => absurd h3 (h g (by rw [h1]; simp)), fun D' g' R' h1' h2' h3' => ?_⟩, ?_⟩
    · have e : ∀ (D : List Nat) (R : List Nat) (g : Nat), (∀ d ∈ D, (w.fut d).st ≠ .pending) →
          (w.fut g).st = .pending → ((D ++ g :: R).filter (asleep w)).head? = some g := by
        intro D R g hD hg
        have : D.filter (asleep w) = [] := by
          rw [List.filter_eq_nil_iff]; intro d hd; simp [asleep, hD d hd]
        rw [List.filter_append, this, List.nil_append, List.filter_cons_of_pos (by simp [asleep, hg])]; rfl
      have e1 := e D R g h2 h3
      have e2 := e D' R' g' h2' h3'
      rw [← h1] at e1; rw [← h1', e1] at e2; cases e2; rfl
    · rw [discard_run, b D g R h1 h2 h3]
      dsimp only
      refine congrArg (·, _) ?_
      show setSW (setSW (resolveW w g _) s x) s _ = _
      rw [setSW_setSW, hx]
      dsimp only
      rw [Int.add_sub_cancel]

theorem boundedRelease_spec : BoundedReleaseSpec semRelease := by
  intro w s hl
  refine ⟨fun b hb => ⟨fun h => ?_, fun h => ?_⟩, fun hb => ?_⟩
  · simp only [semRelease, M.bind_run, getS_run, hb, h, ite_true, M.throw_run]
  · obtain ⟨w', h1, h2⟩ := released_run w s hl _ rfl
    refine ⟨w', h1, ?_⟩
    have hn : ¬ (w.sem s).value ≥ b := by omega
    rw [← h2]
    unfold semRelease
    rw [M.bind_run, getS_run]; dsimp only
    generalize w.sem s = X at *
    rcases X with ⟨v, ws, bd, a, r⟩
    simp only at hb; subst hb
    dsimp only at hn ⊢
    rw [if_neg hn]; rfl
  · obtain ⟨w', h1, h2⟩ := released_run w s hl _ rfl
    refine ⟨w', h1, ?_⟩
    rw [← h2]
    unfold semRelease
    rw [M.bind_run, getS_run]; dsimp only
    generalize w.sem s = X at *
    rcases X with ⟨v, ws, bd, a, r⟩
    simp only at hb; subst hb
    rfl

theorem boundedInit_spec : BoundedInitSpec bsemInit := by
  intro v
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp [bsemInit, semNew, h]
  · have hn : ¬ v < 0 := by omega
    refine ⟨by simp [bsemInit, hn], { value := v, bound := some v }, by simp [semNew, hn], by simp [bsemInit, hn],
      by simp [bsemInit, hn], rfl, fun w s hl hx => ⟨fun hv => ?_, fun hv => ?_, ?_⟩⟩
    · refine ⟨setSW w s { value := v - 1, bound := some v, acqOk := 1 }, ?_, ?_, ?_⟩
      · have hf : lockedB w s = false := by
          simpa using (locked_iff w s).2 ⟨by rw [hx]; simp; omega, by rw [hx]; simp⟩
        rw [semAcquire0_run, if_pos hf]; unfold acqFastS; rw [hx]; rfl
      · rw [sem_setSW w s hl]
      · rw [sem_setSW w s hl]
    · rw [semAcquire0_run, if_neg (fun c => by
        have := ((locked_iff w s).1 (by rw [c]; rfl)).1; rw [hx] at this; exact this hv)]
    · exact ((boundedRelease_spec w s hl).1 v (by rw [hx])).1 (by rw [hx]; exact Int.le_refl _)

end PyLean.AsyncioLocks
