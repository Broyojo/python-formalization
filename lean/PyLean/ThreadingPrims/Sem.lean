import PyLean.ThreadingPrims.SemFrame

/-!
# `Semaphore` and `BoundedSemaphore` under every schedule

`Semaphore.acquire` tests `self._value == 0` and decrements in the same critical section
(`threading.py:505-519`), and `BoundedSemaphore.release` tests `self._value + n >
self._initial_value` and adds in one (`:579-583`). A waiter woken by `notify` holds no permit: it
re-tests `_value` after re-acquiring the lock. So, unlike asyncio's version (entry
`asynciolocks-boundedsemaphore-bound`, refuted), no permit is ever in flight outside `_value`.
-/

namespace PyLean.ThreadingPrims

def SemOK (st : SemSt) : Prop :=
  0 ≤ st.value ∧ 0 ≤ st.init ∧ (st.bounded = true → st.value ≤ st.init) ∧
    st.value + st.acqOk = st.init + st.relSum

def SemInv (w : World) : Prop := ∀ s, SemOK (w.sem s)

def RS (w w' : World) : Prop := SemInv w → SemInv w'

theorem RS.pre : Pre RS := ⟨fun _ h => h, fun h1 h2 hi => h2 (h1 hi)⟩

theorem semInv_of_sems {w w' : World} (h : w'.sems = w.sems) (hi : SemInv w) : SemInv w' := by
  intro s; unfold World.sem; rw [h]; exact hi s

theorem rs_of_sameS {α} {m : M α} (h : Guar SameS m) : Guar RS m :=
  ⟨fun w hi => semInv_of_sems (h.run w) hi⟩

theorem getD_set' {α} [Inhabited α] (l : List α) (i j : Nat) (a : α) :
    (l.set i a).getD j default = if i = j ∧ i < l.length then a else l.getD j default := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : i = j
  · subst h
    by_cases h2 : i < l.length
    · simp [h2]
    · simp [h2]
  · simp [h]

theorem getD_append_one {α} [Inhabited α] (l : List α) (x : α) (j : Nat) :
    (l ++ [x]).getD j default =
      if j < l.length then l.getD j default else if j = l.length then x else default := by
  simp only [List.getD_eq_getElem?_getD]
  by_cases h : j < l.length
  · simp [h, List.getElem?_append_left h]
  · rw [ite_eq_right_of_eq_false _ _ (by simpa using h), List.getElem?_append_right (Nat.le_of_not_lt h)]
    by_cases h2 : j = l.length
    · subst h2; simp
    · rw [ite_eq_right_of_eq_false _ _ (by simpa using h2)]
      have : j - l.length ≠ 0 := by omega
      simp [this]

theorem rs_setS (w : World) (s : Nat) (x : SemSt) (h : SemOK (w.sem s) → SemOK x) :
    RS w (setS s x w).1 := by
  intro hi s'
  show SemOK ((w.sems.set s x).getD s' default)
  rw [getD_set']
  split
  · rename_i hh; obtain ⟨rfl, _⟩ := hh; exact h (hi s)
  · exact hi s'

theorem bind_at {R : World → World → Prop} (hR : Pre R) {α β} {m : M α} {k : α → M β} (w : World)
    (h1 : R w (m w).1) (h2 : ∀ a, Guar R (k a)) : R w ((m >>= k) w).1 := by
  rw [M.bind_run]
  rcases e : m w with ⟨w', r⟩
  rw [e] at h1
  cases r with
  | ok a => exact hR.trans h1 ((h2 a).run w')
  | error x => exact h1

theorem getS_bind {α} (s : Nat) (k : SemSt → M α) (w : World) :
    (getS s >>= k) w = k (w.sem s) w := rfl

theorem rs_semLoop (s : Nat) (b t e : Bool) : Guar RS (semLoop s b t e) := by
  constructor; intro w
  unfold semLoop
  rw [getS_bind]
  split
  · exact (rs_of_sameS (by have := sameS_waitBegin; sameS_tac)).run w
  · refine bind_at RS.pre w ?_ fun _ => Guar.pure RS.pre _
    apply rs_setS
    rintro ⟨h0, hi, hb, hc⟩
    rename_i hne
    have : (w.sem s).value ≠ 0 := by simpa using hne
    refine ⟨by simp only; omega, hi, fun hbd => by have := hb hbd; simp only; omega, ?_⟩
    simp only; push_cast; omega

theorem rs_semRelBody (s n : Nat) (w : World) (hb : (w.sem s).bounded = false) :
    RS w (semRelBody s n w).1 := by
  unfold semRelBody
  rw [getS_bind]
  refine bind_at RS.pre w ?_ fun _ => Guar.bind RS.pre (rs_of_sameS (sameS_notify _ _))
    fun _ => Guar.pure RS.pre _
  apply rs_setS
  rintro ⟨h0, hi, _, hc⟩
  refine ⟨by simp only; omega, hi, fun hbd => by simp [hb] at hbd, ?_⟩
  simp only; push_cast; omega

theorem rs_bsemRelBody (s n : Nat) : Guar RS (bsemRelBody s n) := by
  constructor; intro w
  unfold bsemRelBody
  rw [getS_bind]
  split
  · exact RS.pre.refl w
  · rename_i hgt
    refine bind_at RS.pre w ?_ fun _ => Guar.bind RS.pre (rs_of_sameS (sameS_notify _ _))
      fun _ => Guar.pure RS.pre _
    apply rs_setS
    rintro ⟨h0, hi, _, hc⟩
    refine ⟨by simp only; omega, hi, fun _ => by simp only; omega, ?_⟩
    simp only; push_cast; omega

theorem rs_resume (p : Pt) (r : Except Exc Val) : Guar RS (resume p r) := by
  cases p
  case semEntered s b t =>
    unfold resume; exact Guar.bind RS.pre (Guar.rethrow RS.pre r) fun _ => rs_semLoop _ _ _ _
  case semWaited s b t e =>
    unfold resume; exact Guar.bind RS.pre (Guar.rethrow RS.pre r) fun _ => rs_semLoop _ _ _ _
  case semRelEntered s n =>
    unfold resume
    refine Guar.bind RS.pre (Guar.rethrow RS.pre r) fun _ => ?_
    constructor; intro w
    rw [getS_bind]
    split
    · exact (rs_bsemRelBody s n).run w
    · exact rs_semRelBody s n w (by simpa using ‹¬(w.sem s).bounded = true›)
  all_goals refine rs_of_sameS ?_
  case withExit l =>
    unfold resume
    exact Guar.bind SameS.pre (sameS_lockRelease l) fun _ => Guar.pure SameS.pre _
  case wBlocked c wl =>
    unfold resume
    cases r <;> exact Guar.bind SameS.pre (sameS_getC c) fun _ => Guar.pure SameS.pre _
  case wTried c wl =>
    unfold resume
    rcases r with _ | (_ | _ | _) <;>
      exact Guar.bind SameS.pre (sameS_getC c) fun _ => Guar.pure SameS.pre _
  case wRestored c wl g pend =>
    have := sameS_removeWaiter
    unfold resume; sameS_tac
  case evSetEntered e =>
    unfold resume; exact Guar.bind SameS.pre (Guar.rethrow SameS.pre r) fun _ => sameS_evSetBody e
  case evClearEntered e =>
    unfold resume; exact Guar.bind SameS.pre (Guar.rethrow SameS.pre r) fun _ => sameS_evClearBody e
  case evWaitEntered e t =>
    unfold resume
    exact Guar.bind SameS.pre (Guar.rethrow SameS.pre r) fun _ => sameS_evWaitBody e t
  case evWaited e => unfold resume; exact Guar.pure SameS.pre _
  case barWaitEntered b =>
    unfold resume; exact Guar.bind SameS.pre (Guar.rethrow SameS.pre r) fun _ => sameS_barEnter b
  case barEnterWaited b =>
    unfold resume; exact Guar.bind SameS.pre (Guar.rethrow SameS.pre r) fun _ => sameS_barEnter b
  case barWaitForWaited b i =>
    unfold resume
    exact Guar.barFinally SameS.pre
      (Guar.bind SameS.pre (Guar.rethrow SameS.pre r) fun _ => sameS_barWaitFor b i) (sameS_barFin b)
  case barResetEntered b =>
    unfold resume
    exact Guar.bind SameS.pre (Guar.rethrow SameS.pre r) fun _ => sameS_barResetBody b
  case barAbortEntered b =>
    unfold resume
    exact Guar.bind SameS.pre (Guar.rethrow SameS.pre r) fun _ =>
      Guar.bind SameS.pre (sameS_barBreak b) fun _ => Guar.pure SameS.pre _

theorem rs_ret : ∀ (k : List Pt) (r : Except Exc Val), Guar RS (ret k r)
  | [], r => by rw [ret]; exact Guar.pure RS.pre _
  | p :: k, r => by
    constructor; intro w
    rw [ret]
    dsimp only
    have h1 := (Guar.seg (rs_resume p r)).run w
    rcases e : seg (resume p r) w with ⟨w', x⟩
    rw [e] at h1
    cases x with
    | error e => exact h1
    | ok res =>
      cases res with
      | park q k' => exact h1
      | ret r' => exact RS.pre.trans h1 ((rs_ret k r').run w')
      | oos => exact h1

theorem sameS_startOp (op : Op) : Guar SameS (startOp op) := by
  have := sameS_lockRelease; have := sameS_condRace; have := sameS_waitBegin
  have := sameS_notify; have := sameS_notifyAll; have := sameS_withLock
  cases op <;> unfold startOp <;> sameS_tac

theorem finish_sems (t : Nat) (wr : World × Except Exc Res) : (finish t wr).sems = wr.1.sems := by
  rcases wr with ⟨w, r⟩
  unfold finish
  rcases r with _ | ⟨_, _⟩ | _ | _ <;> rfl

theorem semInv_step {w w' : World} {t : Nat} (h : step w t = some w') (hi : SemInv w) :
    SemInv w' := by
  dsimp only [step] at h
  split at h
  · split at h
    · cases h
    · cases h
      refine semInv_of_sems (finish_sems _ _) ?_
      exact (Guar.seg (rs_of_sameS (sameS_startOp _))).run _ (semInv_of_sems rfl hi)
  · split at h
    · cases h
    · cases h
      refine semInv_of_sems (finish_sems _ _) ?_
      refine (Guar.seg (Guar.bind RS.pre (rs_of_sameS (sameS_lockTry _)) fun _ => rs_ret _ _)).run _
        (semInv_of_sems rfl hi)
  · cases h
    refine semInv_of_sems (finish_sems _ _) ?_
    refine (Guar.seg (Guar.bind RS.pre (rs_of_sameS (sameS_lockTry _)) fun _ => rs_ret _ _)).run _
      (semInv_of_sems rfl hi)
  · cases h

/-! ### Construction -/

theorem rs_newSem (v : Int) (b : Bool) : Guar RS (newSem v b) := by
  constructor; intro w hi
  unfold newSem
  by_cases hv : v < 0
  · simp only [hv]
    exact hi
  · simp only [hv, newPrivCond]
    intro s
    show SemOK ((w.sems ++ [_]).getD s default)
    rw [getD_append_one]
    split
    · exact hi s
    · split
      · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega
      · exact ⟨by decide, by decide, by decide, by decide⟩

theorem rs_newSems : ∀ l, Guar RS (newSems l)
  | [] => by rw [newSems]; exact Guar.pure RS.pre _
  | (v, b) :: l => by rw [newSems]; exact Guar.bind RS.pre (rs_newSem v b) fun _ => rs_newSems l

theorem rs_newEvs : ∀ n, Guar RS (newEvs n)
  | 0 => by rw [newEvs]; exact Guar.pure RS.pre _
  | n + 1 => by
    rw [newEvs]
    refine Guar.bind RS.pre (rs_of_sameS ⟨fun _ => rfl⟩) fun _ => rs_newEvs n

theorem rs_newBar (p : Int) (a : Act) : Guar RS (newBar p a) := by
  constructor; intro w hi
  unfold newBar
  by_cases hv : p < 1
  · simp only [hv]; exact hi
  · simp only [hv, newPrivCond]; exact hi

theorem rs_newBars : ∀ l, Guar RS (newBars l)
  | [] => by rw [newBars]; exact Guar.pure RS.pre _
  | (p, a) :: l => by rw [newBars]; exact Guar.bind RS.pre (rs_newBar p a) fun _ => rs_newBars l

theorem semInv_init {nL : Nat} {cl : List Nat} {ss : List (Int × Bool)} {nE : Nat}
    {bs : List (Int × Act)} {progs : List (List Op)} {w0 : World}
    (h : initWorld nL cl ss nE bs progs = .ok w0) : SemInv w0 := by
  dsimp only [initWorld] at h
  split at h
  · rename_i w e
    cases h
    have := (Guar.bind RS.pre (rs_newSems ss) fun _ => Guar.bind RS.pre (rs_newEvs nE) fun _ =>
      rs_newBars bs).run
      { locks := List.replicate nL {}, conds := cl.map fun l => { lock := l },
        ths := progs.map fun p => { rest := p } }
    rw [e] at this
    apply this
    intro s
    show SemOK (([] : List SemSt).getD s default)
    simp only [List.getD_nil]
    exact ⟨by decide, by decide, by decide, by decide⟩
  · cases h

theorem semInv_reach {w0 w : World} (h0 : SemInv w0) (h : Reach w0 w) : SemInv w := by
  induction h with
  | refl => exact h0
  | step t _ hs ih => exact semInv_step hs ih

end PyLean.ThreadingPrims
