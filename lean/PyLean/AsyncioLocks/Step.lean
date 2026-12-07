import PyLean.AsyncioLocks.Sched

/-!
The generic step lemma `runAt_pres`: the task machinery (`Task.__step`, `__wakeup`, `cancel`,
suspension, logging) keeps `WF`, and keeps a primitive's invariant `I` provided `I` is `Robust`
and every allowed operation and frame keeps it.
-/

namespace PyLean.AsyncioLocks

variable {I : World → Prop} {A : Op → Prop} {F : Frame → Prop}

/-- What an operation or a resumed frame hands back: if it suspends, on a fresh pending future
with no callbacks, in an allowed frame that awaits exactly that future. -/
def SuspOK (F : Frame → Prop) (w : World) : Except Exc Susp → Prop
  | .ok (.wait f fr) => F fr ∧ fr.fut? = some f ∧ (w.fut f).st = .pending ∧ (w.fut f).cbs = []
  | _ => True

/-- Every allowed operation keeps the invariants while task `T` runs it. -/
def OpOK (I : World → Prop) (A : Op → Prop) (F : Frame → Prop) : Prop :=
  ∀ T op w, A op → Run T w → Shape A F w → I w →
    Run T (opStart T op w).1 ∧ Shape A F (opStart T op w).1 ∧ I (opStart T op w).1 ∧
      SuspOK F (opStart T op w).1 (opStart T op w).2

/-- Every allowed frame, resumed by `__step` with what `__wakeup` or `_must_cancel` can pass
(nothing or `CancelledError`) after its future is done, keeps the invariants. -/
def FrameOK (I : World → Prop) (A : Op → Prop) (F : Frame → Prop) : Prop :=
  ∀ T fr exc w, F fr → fr ≠ .start → (exc = none ∨ exc = some .cancelled) →
    (∀ f, fr.fut? = some f → (w.fut f).st ≠ .pending) → Run T w → Shape A F w → I w →
    Run T (resumeFrame fr exc w).1 ∧ Shape A F (resumeFrame fr exc w).1 ∧
      I (resumeFrame fr exc w).1 ∧ SuspOK F (resumeFrame fr exc w).1 (resumeFrame fr exc w).2

theorem Robust.same (hI : Robust I) {w w' : World} (h : I w) (hf : w'.futs = w.futs)
    (hp : SamePrims w w') : I w' :=
  hI w w' h ⟨by rw [hf], fun g => by simp [World.fut, hf]⟩ hp

/-! ### Updating a task -/

theorem task_of_set {w w' : World} {t : Nat} {x : Task} (h : w'.tasks = w.tasks.set t x) (t' : Nat) :
    w'.task t' = if t = t' ∧ t < w.tasks.length then x else w.task t' := by
  show w'.tasks.getD t' default = _; rw [h]; exact getD_set _ _ _ _

theorem WF.setTask {w w' : World} (h : WF w) {t : Nat} {x : Task} (hr : w'.ready = w.ready)
    (hf : w'.futs = w.futs) (ht : w'.tasks = w.tasks.set t x)
    (hx : x.frame = (w.task t).frame ∧ x.futWaiter = (w.task t).futWaiter ∧ x.done = (w.task t).done) :
    WF w' := by
  refine h.congr hr (fun g => by simp [World.fut, hf]) (fun t' => ?_) (by rw [ht, List.length_set])
  rw [task_of_set ht]; split
  · rename_i e; obtain ⟨rfl, _⟩ := e; exact hx
  · exact ⟨rfl, rfl, rfl⟩

theorem Run.setTask {T : Nat} {w w' : World} (h : Run T w) {t : Nat} {x : Task}
    (hr : w'.ready = w.ready) (hf : w'.futs = w.futs) (ht : w'.tasks = w.tasks.set t x)
    (hx : x.frame = (w.task t).frame ∧ x.futWaiter = (w.task t).futWaiter ∧ x.done = (w.task t).done) :
    Run T w' := by
  refine h.congr hr (fun g => by simp [World.fut, hf]) (fun t' => ?_) (by rw [ht, List.length_set])
  rw [task_of_set ht]; split
  · rename_i e; obtain ⟨rfl, _⟩ := e; exact hx
  · exact ⟨rfl, rfl, rfl⟩

/-- The running task may change its own frame: it has no handle and no callback. -/
theorem Run.setSelf {T : Nat} {w w' : World} (h : Run T w) {x : Task} (hr : w'.ready = w.ready)
    (hf : w'.futs = w.futs) (ht : w'.tasks = w.tasks.set T x) (hw : x.futWaiter = none)
    (hd : x.done = .pending) : Run T w' := by
  have hT : ∀ t', w'.task t' = if T = t' ∧ T < w.tasks.length then x else w.task t' := task_of_set ht
  have hfut : ∀ g, w'.fut g = w.fut g := fun g => by simp [World.fut, hf]
  have hlen : w'.tasks.length = w.tasks.length := by rw [ht, List.length_set]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hr ▸ h.noReady, fun g => hfut g ▸ h.noCb g, ?_, ?_,
    hlen ▸ h.inRange⟩
  · intro hd' hm
    rw [hr] at hm
    have := h.wf.ready hd' hm
    have hne : hd'.task ≠ T := fun e => h.noReady (e ▸ List.mem_map_of_mem hm)
    cases hd' with
    | step t e =>
      have : T ≠ t := fun e' => hne e'.symm
      simpa [HandleOK, hT, this] using ‹HandleOK w (.step t e)›
    | wakeup t g =>
      have : T ≠ t := fun e' => hne e'.symm
      simpa [HandleOK, hT, this, hfut] using ‹HandleOK w (.wakeup t g)›
  · rw [hr]; exact h.wf.nodup
  · intro g t hm
    rw [hfut] at hm
    have hc := h.wf.cbs g t hm
    have hne : ¬(T = t ∧ T < w.tasks.length) := fun e => h.noCb g (e.1 ▸ hm)
    rw [hfut, hT, if_neg hne, hr]; exact hc
  · intro t g hw'
    by_cases e : T = t ∧ T < w.tasks.length
    · rw [hT, if_pos e, hw] at hw'; cases hw'
    · rw [hT, if_neg e] at hw' ⊢; exact h.wf.waiter t g hw'
  · intro hd' hm; rw [hr] at hm; rw [hlen]; exact h.wf.range hd' hm
  · intro g t hm; rw [hfut] at hm; rw [hlen]; exact h.wf.cbsRange g t hm
  · rw [hT]; split
    · exact hw
    · exact h.noWaiter
  · rw [hT]; split
    · exact hd
    · exact h.pending

theorem Shape.setTask {w w' : World} (h : Shape A F w) {t : Nat} {x : Task}
    (ht : w'.tasks = w.tasks.set t x) (hx : F x.frame ∧ ∀ op ∈ x.rest, A op) : Shape A F w' := by
  intro t'; rw [task_of_set ht]; split
  · exact hx
  · exact h t'

theorem Shape.same {w w' : World} (h : Shape A F w) (ht : w'.tasks = w.tasks) : Shape A F w' := by
  intro t'
  have : w'.task t' = w.task t' := by simp [World.task, ht]
  rw [this]; exact h t'

/-! ### `Task.cancel` -/

theorem taskCancel_good (hI : Robust I) {T : Nat} {w : World} (j : Nat) (h : Run T w)
    (hs : Shape A F w) (hi : I w) :
    Run T (taskCancel j w).1 ∧ Shape A F (taskCancel j w).1 ∧ I (taskCancel j w).1 := by
  have setMC : ∀ w : World, Run T w → Shape A F w → I w →
      Run T { w with tasks := w.tasks.set j { w.task j with mustCancel := true } } ∧
      Shape A F { w with tasks := w.tasks.set j { w.task j with mustCancel := true } } ∧
      I { w with tasks := w.tasks.set j { w.task j with mustCancel := true } } :=
    fun w h hs hi => ⟨h.setTask rfl rfl rfl ⟨rfl, rfl, rfl⟩, hs.setTask rfl (hs j),
      hI.same hi rfl (SamePrims.refl w)⟩
  simp only [taskCancel, M.bind_run, getT_run]
  by_cases hd : (w.task j).done != .pending
  · simp only [hd, ite_true, M.pure_run]; exact ⟨h, hs, hi⟩
  · simp only [hd, Bool.false_eq_true, ite_false]
    cases hw : (w.task j).futWaiter with
    | none =>
      simp only [M.pure_run, Bool.false_eq_true, ite_false, getT_run, M.bind_run, setT_run]
      exact setMC w h hs hi
    | some f =>
      have hm := futCancel_mono w f
      have h1 : Run T (futCancel f w).1 := h.ofCancel f
      have hs1 : Shape A F (futCancel f w).1 := hs.same (by rw [futCancel_run]; split <;> (try split) <;> rfl)
      have hi1 : I (futCancel f w).1 := hI w _ hi hm.1 hm.2
      rcases hc : futCancel f w with ⟨w1, r⟩
      rw [hc] at h1 hs1 hi1
      simp only [M.bind_run, hc]
      cases r with
      | error e =>
        exfalso; rw [futCancel_run] at hc; split at hc <;> (try split at hc) <;> cases hc
      | ok b =>
        cases b with
        | true => simp only [ite_true, M.pure_run]; exact ⟨h1, hs1, hi1⟩
        | false =>
          simp only [Bool.false_eq_true, ite_false, getT_run, M.bind_run, setT_run, M.pure_run]
          exact setMC w1 h1 hs1 hi1


/-! ### Logging, suspending, finishing -/

/-- Changing only the log keeps everything. -/
theorem good_log {T : Nat} {w : World} (hI : Robust I) (h : Run T w) (hs : Shape A F w) (hi : I w)
    (L : List (Nat × Nat × Except Exc Val)) :
    Run T { w with log := L } ∧ Shape A F { w with log := L } ∧ I { w with log := L } :=
  ⟨h.congr rfl (fun _ => ⟨rfl, rfl⟩) (fun _ => ⟨rfl, rfl, rfl⟩) rfl, hs.same rfl,
    hI.same hi rfl (SamePrims.refl w)⟩

theorem logOp_good (hI : Robust I) {T : Nat} {w : World} (t : Nat) (r : Except Exc Val)
    (h : Run T w) (hs : Shape A F w) (hi : I w) :
    Run T (logOp t r w).1 ∧ Shape A F (logOp t r w).1 ∧ I (logOp t r w).1 := by
  simp only [logOp, M.bind_run, getT_run, modify_run, setT_run]
  obtain ⟨h1, hs1, hi1⟩ := good_log hI h hs hi (w.log ++ [(t, (w.task t).pc, r)])
  exact ⟨h1.setTask rfl rfl rfl ⟨rfl, rfl, rfl⟩, hs1.setTask rfl (hs1 t),
    hI.same hi1 rfl (SamePrims.refl _)⟩

/-- The running task may rewrite its own record as long as `futWaiter` stays `none`. -/
theorem WF.setSelf' {T : Nat} {w w' : World} (h0 : WF w) (hnr : T ∉ w.ready.map Handle.task)
    (hnc : ∀ f, T ∉ (w.fut f).cbs) {x : Task} (hr : w'.ready = w.ready)
    (hf : w'.futs = w.futs) (ht : w'.tasks = w.tasks.set T x) (hw : x.futWaiter = none) : WF w' := by
  have hT : ∀ t', w'.task t' = if T = t' ∧ T < w.tasks.length then x else w.task t' :=
    task_of_set ht
  have hfut : ∀ g, w'.fut g = w.fut g := fun g => by simp [World.fut, hf]
  have hlen : w'.tasks.length = w.tasks.length := by rw [ht, List.length_set]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hd' hm
    rw [hr] at hm
    have := h0.ready hd' hm
    have hne : hd'.task ≠ T := fun e => hnr (e ▸ List.mem_map_of_mem hm)
    cases hd' with
    | step t e =>
      have : T ≠ t := fun e' => hne e'.symm
      simpa [HandleOK, hT, this] using ‹HandleOK w (.step t e)›
    | wakeup t g =>
      have : T ≠ t := fun e' => hne e'.symm
      simpa [HandleOK, hT, this, hfut] using ‹HandleOK w (.wakeup t g)›
  · rw [hr]; exact h0.nodup
  · intro g t hm
    rw [hfut] at hm
    have hc := h0.cbs g t hm
    have hne : ¬(T = t ∧ T < w.tasks.length) := fun e => hnc g (e.1 ▸ hm)
    rw [hfut, hT, if_neg hne, hr]; exact hc
  · intro t g hw'
    by_cases e : T = t ∧ T < w.tasks.length
    · rw [hT, if_pos e, hw] at hw'; cases hw'
    · rw [hT, if_neg e] at hw' ⊢; exact h0.waiter t g hw'
  · intro hd' hm; rw [hr] at hm; rw [hlen]; exact h0.range hd' hm
  · intro g t hm; rw [hfut] at hm; rw [hlen]; exact h0.cbsRange g t hm

theorem WF.setSelf {T : Nat} {w w' : World} (h : Run T w) {x : Task} (hr : w'.ready = w.ready)
    (hf : w'.futs = w.futs) (ht : w'.tasks = w.tasks.set T x) (hw : x.futWaiter = none) : WF w' :=
  WF.setSelf' h.wf h.noReady h.noCb hr hf ht hw

theorem futAddDoneCb_pending (f t : Nat) (w : World) (hp : (w.fut f).st = .pending) :
    futAddDoneCb f t w = ({ w with futs := w.futs.set f { (w.fut f) with cbs := (w.fut f).cbs ++ [t] } }, .ok ()) := by
  simp only [futAddDoneCb, getFut_run, M.bind_run, hp, bne_self_eq_false, Bool.false_eq_true,
    ite_false, setFut, modify_run]

theorem seq_run {β} {m : M Unit} {k : Unit → M β} {w w' : World} (h : m w = (w', .ok ())) :
    (m >>= k) w = k () w' := by
  rw [M.bind_run, h]

theorem setFrame_run (t : Nat) (fr : Frame) (rest : List Op) (w : World) :
    setFrame t fr rest w = ({ w with tasks := w.tasks.set t { w.task t with frame := fr, rest } }, .ok ()) :=
  rfl
theorem setWaiter_run (t f : Nat) (w : World) :
    setWaiter t f w = ({ w with tasks := w.tasks.set t { w.task t with futWaiter := some f } }, .ok ()) :=
  rfl

/-- The world after the running task `T` registers `__wakeup` on `f` and sets `_fut_waiter`. -/
def regW (w : World) (T f : Nat) : World :=
  { w with futs := w.futs.set f { (w.fut f) with cbs := (w.fut f).cbs ++ [T] },
           tasks := w.tasks.set T { w.task T with futWaiter := some f } }

/-- Registering the running task's `__wakeup` on its pending future and setting `_fut_waiter`
ends the run in a `WF` state. -/
theorem WF.register {T : Nat} {w : World} (h : Run T w) (f : Nat)
    (hff : (w.task T).frame.fut? = some f) (hp : (w.fut f).st = .pending) (hc : (w.fut f).cbs = []) :
    WF (regW w T f) := by
  have hF : ∀ g, (regW w T f).fut g =
      if f = g ∧ f < w.futs.length then { (w.fut f) with cbs := [T] } else w.fut g := by
    intro g; show (w.futs.set f _).getD g default = _; rw [fut_set, hc]; rfl
  have hT : ∀ t, (regW w T f).task t = if T = t then { w.task T with futWaiter := some f } else w.task t := by
    intro t; show (w.tasks.set T _).getD t default = _; rw [task_set]
    by_cases e : T = t
    · subst e; simp [h.inRange]
    · simp [e]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hd hm
    have := h.wf.ready hd hm
    have hne : hd.task ≠ T := fun e => h.noReady (e ▸ List.mem_map_of_mem hm)
    cases hd with
    | step t e =>
      have : T ≠ t := fun e' => hne e'.symm
      simpa [HandleOK, hT, this] using ‹HandleOK w (.step t e)›
    | wakeup t g =>
      have : T ≠ t := fun e' => hne e'.symm
      simp only [HandleOK, hT, this, ite_false, hF] at *
      refine ⟨‹_ ∧ _ ∧ _›.1, ?_, ‹_ ∧ _ ∧ _›.2.2⟩
      split
      · rename_i e; obtain ⟨rfl, _⟩ := e; exact ‹_ ∧ _ ∧ _›.2.1
      · exact ‹_ ∧ _ ∧ _›.2.1
  · exact h.wf.nodup
  · intro g t hm
    rw [hF] at hm ⊢
    split at hm
    · rename_i e; obtain ⟨rfl, hl⟩ := e
      simp at hm; subst hm
      simp only [hT, if_true, hl, and_self, ite_true]
      exact ⟨hp, trivial, hff, h.noReady, h.pending⟩
    · rename_i e
      have hc' := h.wf.cbs g t hm
      have : T ≠ t := fun e' => h.noCb g (e' ▸ hm)
      simp only [e, ite_false, hT, this]
      exact hc'
  · intro t g hw
    rw [hT] at hw ⊢
    by_cases e : T = t
    · subst e; simp at hw; subst hw; simpa using hff
    · rw [if_neg e] at hw ⊢; exact h.wf.waiter t g hw
  · intro hd hm; show _ < (w.tasks.set T _).length; rw [List.length_set]; exact h.wf.range hd hm
  · intro g t hm
    rw [hF] at hm
    show _ < (w.tasks.set T _).length; rw [List.length_set]
    split at hm
    · simp at hm; subst hm; exact h.inRange
    · exact h.wf.cbsRange g t hm

theorem cancelIfMust_good (hI : Robust I) {w : World} (T f : Nat) (h : WF w) (hs : Shape A F w)
    (hi : I w) : WF (cancelIfMust T f w).1 ∧ Shape A F (cancelIfMust T f w).1 ∧ I (cancelIfMust T f w).1 := by
  simp only [cancelIfMust, M.bind_run, getT_run]
  by_cases hm : (w.task T).mustCancel = true
  · simp only [hm, ite_true]
    have hmo := futCancel_mono w f
    have h1 : WF (futCancel f w).1 := h.ofCancel f
    have hs1 : Shape A F (futCancel f w).1 := hs.same (by rw [futCancel_run]; split <;> (try split) <;> rfl)
    have hi1 : I (futCancel f w).1 := hI w _ hi hmo.1 hmo.2
    rcases hc : futCancel f w with ⟨w1, r⟩
    rw [hc] at h1 hs1 hi1
    simp only [M.bind_run, hc]
    cases r with
    | error e => exact ⟨h1, hs1, hi1⟩
    | ok b =>
      cases b with
      | true =>
        simp only [ite_true, getT_run, M.bind_run, setT_run]
        exact ⟨h1.setTask rfl rfl rfl ⟨rfl, rfl, rfl⟩, hs1.setTask rfl (hs1 T),
          hI.same hi1 rfl (SamePrims.refl _)⟩
      | false => exact ⟨h1, hs1, hi1⟩
  · simp only [hm, Bool.false_eq_true, ite_false, M.pure_run]; exact ⟨h, hs, hi⟩

/-- `suspendOn`: register `__wakeup` on a fresh pending future and wait (or cancel it at once). -/
theorem suspendOn_good (hI : Robust I) {T : Nat} {w : World} (f : Nat) (fr : Frame) (rest : List Op)
    (h : Run T w) (hs : Shape A F w) (hi : I w) (hF : F fr) (hff : fr.fut? = some f)
    (hp : (w.fut f).st = .pending) (hc : (w.fut f).cbs = []) (hr : ∀ op ∈ rest, A op) :
    WF (suspendOn T f fr rest w).1 ∧ Shape A F (suspendOn T f fr rest w).1 ∧
      I (suspendOn T f fr rest w).1 := by
  let w1 : World := { w with tasks := w.tasks.set T { w.task T with frame := fr, rest } }
  have h1 : Run T w1 := h.setSelf rfl rfl rfl h.noWaiter h.pending
  have hs1 : Shape A F w1 := hs.setTask rfl ⟨hF, hr⟩
  have hi1 : I w1 := hI.same hi rfl (SamePrims.refl w)
  have hp1 : (w1.fut f).st = .pending := hp
  have hc1 : (w1.fut f).cbs = [] := hc
  have hT1 : (w1.task T).frame.fut? = some f := by
    show ((w.tasks.set T _).getD T default).frame.fut? = some f
    rw [getD_set, if_pos ⟨rfl, h.inRange⟩]; exact hff
  let w2 : World := { w1 with futs := w1.futs.set f { (w1.fut f) with cbs := (w1.fut f).cbs ++ [T] } }
  let w3 : World := regW w1 T f
  have hw3 : WF w3 := WF.register h1 f hT1 hp1 hc1
  have hs3 : Shape A F w3 := (hs1.same rfl).setTask rfl (hs1 T)
  have hi3 : I w3 := by
    refine hI w1 w3 hi1 ⟨by simp [w3, regW], fun g => ?_⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩
    have : (w3.fut g).st = (w1.fut g).st ∧ (w3.fut g).owner = (w1.fut g).owner := by
      show ((w1.futs.set f _).getD g default).st = _ ∧ ((w1.futs.set f _).getD g default).owner = _
      rw [fut_set]; split
      · rename_i e; obtain ⟨rfl, _⟩ := e; exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
    exact ⟨this.2, .inl this.1⟩
  have e : suspendOn T f fr rest w = cancelIfMust T f w3 := by
    simp only [suspendOn]
    rw [seq_run (setFrame_run T fr rest w), seq_run (futAddDoneCb_pending f T w1 hp1),
      seq_run (setWaiter_run T f w2)]
    rfl
  rw [e]
  exact cancelIfMust_good hI T f hw3 hs3 hi3

/-- After `sleep(0)`'s bare `yield`: frame `sleep0` and `__step` scheduled. -/
theorem WF.schedStep {T : Nat} {w : World} (h : Run T w)
    (hf : (w.task T).frame = .start ∨ (w.task T).frame = .sleep0) :
    WF { w with ready := w.ready ++ [.step T none] } := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hd hm
    simp only [List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | rfl
    · have := h.wf.ready hd hm
      cases hd <;> exact this
    · exact ⟨rfl, hf, h.pending⟩
  · simp only [List.map_append, List.map_cons, List.map_nil]
    exact List.nodup_append.2 ⟨h.wf.nodup, by simp, fun a ha b hb => by
      simp [Handle.task] at hb; subst hb; intro e; subst e; exact h.noReady ha⟩
  · intro g t hm
    have := h.wf.cbs g t hm
    refine ⟨this.1, this.2.1, this.2.2.1, ?_, this.2.2.2.2⟩
    simp only [List.map_append, List.mem_append, not_or, List.map_cons, List.map_nil,
      List.mem_singleton, Handle.task]
    exact ⟨this.2.2.2.1, fun e => h.noCb g (e ▸ hm)⟩
  · exact h.wf.waiter
  · intro hd hm
    simp only [List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | rfl
    · exact h.wf.range hd hm
    · exact h.inRange
  · exact h.wf.cbsRange

theorem bare_good (hI : Robust I) {T : Nat} {w : World} (rest : List Op) (hFs : F .sleep0)
    (h : Run T w) (hs : Shape A F w) (hi : I w) (hr : ∀ op ∈ rest, A op) :
    WF ((do setFrame T .sleep0 rest; schedule (.step T none)) w).1 ∧
    Shape A F ((do setFrame T .sleep0 rest; schedule (.step T none)) w).1 ∧
    I ((do setFrame T .sleep0 rest; schedule (.step T none)) w).1 := by
  rw [seq_run (setFrame_run T .sleep0 rest w), schedule_run]
  have h1 : Run T { w with tasks := w.tasks.set T { w.task T with frame := .sleep0, rest } } :=
    h.setSelf rfl rfl rfl h.noWaiter h.pending
  have hf : (({ w with tasks := w.tasks.set T { w.task T with frame := .sleep0, rest } } : World).task T).frame
      = .sleep0 := by
    show ((w.tasks.set T _).getD T default).frame = _
    rw [getD_set, if_pos ⟨rfl, h.inRange⟩]
  have hs1 : Shape A F { w with tasks := w.tasks.set T { w.task T with frame := .sleep0, rest } } :=
    hs.setTask rfl ⟨hFs, hr⟩
  exact ⟨WF.schedStep h1 (.inr hf), hs1.same rfl, hI.same hi rfl (SamePrims.refl w)⟩

theorem finishTask_good (hI : Robust I) {T : Nat} {w : World} (hFf : F .finished)
    (h : Run T w) (hs : Shape A F w) (hi : I w) :
    WF (finishTask T w).1 ∧ Shape A F (finishTask T w).1 ∧ I (finishTask T w).1 := by
  simp only [finishTask, M.bind_run, getT_run]
  split
  · simp only [setT_run]
    exact ⟨WF.setSelf h rfl rfl rfl h.noWaiter, hs.setTask rfl ⟨hFf, (hs T).2⟩,
      hI.same hi rfl (SamePrims.refl w)⟩
  · simp only [setT_run]
    exact ⟨WF.setSelf h rfl rfl rfl h.noWaiter, hs.setTask rfl ⟨hFf, (hs T).2⟩,
      hI.same hi rfl (SamePrims.refl w)⟩

/-! ### Operations, `__step`, `__wakeup`, the loop -/

theorem logOp_seq {β} (t : Nat) (r : Except Exc Val) (k : Unit → M β) (w : World) :
    (logOp t r >>= k) w = k () (logOp t r w).1 := rfl

theorem afterOp_good (hI : Robust I) (hFs : F .sleep0) {T : Nat} {w : World} (r : Except Exc Susp)
    (rest : List Op) (next : M Unit) (h : Run T w) (hs : Shape A F w) (hi : I w)
    (hsusp : SuspOK F w r) (hr : ∀ op ∈ rest, A op)
    (hnext : ∀ w, Run T w → Shape A F w → I w → WF (next w).1 ∧ Shape A F (next w).1 ∧ I (next w).1) :
    WF (afterOp T r rest next w).1 ∧ Shape A F (afterOp T r rest next w).1 ∧
      I (afterOp T r rest next w).1 := by
  cases r with
  | error e =>
    simp only [afterOp]; rw [logOp_seq]
    obtain ⟨h1, hs1, hi1⟩ := logOp_good hI T (.error e) h hs hi
    exact hnext _ h1 hs1 hi1
  | ok su =>
    cases su with
    | ret v =>
      simp only [afterOp]; rw [logOp_seq]
      obtain ⟨h1, hs1, hi1⟩ := logOp_good hI T (.ok v) h hs hi
      exact hnext _ h1 hs1 hi1
    | wait f fr =>
      obtain ⟨hF, hff, hp, hc⟩ := hsusp
      exact suspendOn_good hI f fr rest h hs hi hF hff hp hc hr
    | bare => exact bare_good hI rest hFs h hs hi hr

theorem runOps_good (hI : Robust I) (hO : OpOK I A F) (hFs : F .sleep0) (hFf : F .finished)
    (T : Nat) : ∀ ops : List Op, (∀ op ∈ ops, A op) → ∀ w, Run T w → Shape A F w → I w →
      WF (runOps T ops w).1 ∧ Shape A F (runOps T ops w).1 ∧ I (runOps T ops w).1
  | [], _, w, h, hs, hi => finishTask_good hI hFf h hs hi
  | op :: rest, hA, w, h, hs, hi => by
    obtain ⟨h1, hs1, hi1, hsusp⟩ := hO T op w (hA op (by simp)) h hs hi
    show WF (afterOp T (opStart T op w).2 rest (runOps T rest) (opStart T op w).1).1 ∧ _ ∧ _
    exact afterOp_good hI hFs _ rest _ h1 hs1 hi1 hsusp (fun o ho => hA o (by simp [ho]))
      (runOps_good hI hO hFs hFf T rest (fun o ho => hA o (by simp [ho])))

theorem taskStep_good (hI : Robust I) (hO : OpOK I A F) (hR : FrameOK I A F) (hFs : F .sleep0)
    (hFf : F .finished) {w : World} (t : Nat) (exc : Option Exc) (h : WF w) (hs : Shape A F w)
    (hi : I w) (hnr : t ∉ w.ready.map Handle.task) (hnc : ∀ f, t ∉ (w.fut f).cbs)
    (hl : t < w.tasks.length) (hexc : exc = none ∨ exc = some .cancelled)
    (hfut : ∀ f, (w.task t).frame.fut? = some f → (w.fut f).st ≠ .pending) :
    WF (taskStep t exc w).1 ∧ Shape A F (taskStep t exc w).1 ∧ I (taskStep t exc w).1 := by
  simp only [taskStep, M.bind_run, getT_run]
  by_cases hd : (w.task t).done != .pending
  · simp only [hd, ite_true, M.throw_run]; exact ⟨h, hs, hi⟩
  · simp only [hd, Bool.false_eq_true, ite_false, setT_run]
    have hdp : (w.task t).done = .pending := by simpa using hd
    let x : Task := { w.task t with mustCancel := false, futWaiter := none }
    let w1 : World := { w with tasks := w.tasks.set t x }
    have hx : w1.task t = x := by
      show (w.tasks.set t x).getD t default = x; rw [getD_set, if_pos ⟨rfl, hl⟩]
    have h1 : Run t w1 := ⟨WF.setSelf' h hnr hnc rfl rfl rfl rfl, hnr, hnc, by rw [hx],
      by rw [hx]; exact hdp, by simpa [w1] using hl⟩
    have hs1 : Shape A F w1 := hs.setTask rfl (hs t)
    have hi1 : I w1 := hI.same hi rfl (SamePrims.refl w)
    have hexc' : adjExc (w.task t).mustCancel exc = none ∨ adjExc (w.task t).mustCancel exc = some .cancelled := by
      unfold adjExc; cases (w.task t).mustCancel
      · simpa using hexc
      · simp only [ite_true]; split
        · exact hexc
        · exact .inr rfl
    by_cases hst : ((w.task t).frame == .start) = true
    · simp only [hst, ite_true, M.ite_run]
      by_cases hc : (adjExc (w.task t).mustCancel exc == some Exc.cancelled) = true
      · simp only [hc, ite_true]
        simp only [getT_run, M.bind_run, setT_run]
        exact ⟨WF.setSelf h1 rfl rfl rfl h1.noWaiter, hs1.setTask rfl ⟨hFf, (hs1 t).2⟩,
          hI.same hi1 rfl (SamePrims.refl w1)⟩
      · simp only [hc, Bool.false_eq_true, ite_false]
        exact runOps_good hI hO hFs hFf t _ (hs t).2 w1 h1 hs1 hi1
    · simp only [hst, Bool.false_eq_true, ite_false, M.bind_run, capture_run]
      have hne : (w.task t).frame ≠ .start := fun e => hst (by simp [e])
      obtain ⟨h2, hs2, hi2, hsusp⟩ := hR t (w.task t).frame _ w1 (hs t).1 hne hexc' hfut h1 hs1 hi1
      exact afterOp_good hI hFs _ _ _ h2 hs2 hi2 hsusp (hs t).2
        (runOps_good hI hO hFs hFf t _ (hs t).2)

theorem map_eraseIdx {α β} (g : α → β) : ∀ (l : List α) (i : Nat),
    (l.eraseIdx i).map g = (l.map g).eraseIdx i
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | a :: l, i + 1 => by simp [List.eraseIdx_cons_succ, map_eraseIdx g l i]

theorem not_mem_eraseIdx {β} : ∀ {l : List β} (_ : l.Nodup) {i : Nat} {a : β} (_ : l[i]? = some a),
    a ∉ l.eraseIdx i
  | [], _, _, _, h => by simp at h
  | b :: l, hn, 0, a, h => by
    simp at h; subst h; simpa using (List.nodup_cons.1 hn).1
  | b :: l, hn, i + 1, a, h => by
    simp only [List.getElem?_cons_succ] at h
    simp only [List.eraseIdx_cons_succ, List.mem_cons, not_or]
    refine ⟨fun e => ?_, not_mem_eraseIdx (List.nodup_cons.1 hn).2 h⟩
    subst e; exact (List.nodup_cons.1 hn).1 (List.mem_of_getElem? h)

/-- The generic step lemma: any ready handle may run next. -/
theorem runAt_pres (hI : Robust I) (hO : OpOK I A F) (hR : FrameOK I A F) (hFs : F .sleep0)
    (hFf : F .finished) (i : Nat) {w : World} (h : WF w) (hs : Shape A F w) (hi : I w) :
    WF (runAt i w) ∧ Shape A F (runAt i w) ∧ I (runAt i w) := by
  unfold runAt
  cases hh : w.ready[i]? with
  | none => exact ⟨h, hs, hi⟩
  | some hd =>
    simp only []
    have hm : hd ∈ w.ready := List.mem_of_getElem? hh
    let w0 : World := { w with ready := w.ready.eraseIdx i }
    have hsub : ∀ x ∈ w0.ready, x ∈ w.ready := fun x hx => List.mem_of_mem_eraseIdx hx
    have hnr : hd.task ∉ w0.ready.map Handle.task := by
      show hd.task ∉ (w.ready.eraseIdx i).map Handle.task
      rw [map_eraseIdx]
      exact not_mem_eraseIdx h.nodup (by simp [hh])
    have hnc : ∀ f, hd.task ∉ (w0.fut f).cbs := fun f hc =>
      (h.cbs f _ hc).2.2.2.1 (List.mem_map_of_mem hm)
    have h0 : WF w0 := by
      refine ⟨fun x hx => h.ready x (hsub x hx), ?_, fun f t hc => ?_, h.waiter,
        fun x hx => h.range x (hsub x hx), h.cbsRange⟩
      · show ((w.ready.eraseIdx i).map Handle.task).Nodup
        rw [map_eraseIdx]; exact h.nodup.sublist (List.eraseIdx_sublist _ _)
      · have := h.cbs f t hc
        exact ⟨this.1, this.2.1, this.2.2.1, fun hm' => this.2.2.2.1 (by
          obtain ⟨y, hy, e⟩ := List.mem_map.1 hm'; exact e ▸ List.mem_map_of_mem (hsub y hy)),
          this.2.2.2.2⟩
    have hs0 : Shape A F w0 := hs.same rfl
    have hi0 : I w0 := hI.same hi rfl (SamePrims.refl w)
    have hok : HandleOK w hd := h.ready hd hm
    have hl : hd.task < w.tasks.length := h.range hd hm
    cases hd with
    | step t e =>
      obtain ⟨rfl, hfr, _⟩ := hok
      refine taskStep_good hI hO hR hFs hFf t none h0 hs0 hi0 hnr hnc hl (.inl rfl) ?_
      intro f hf
      rcases hfr with hfr | hfr <;> (simp [w0, hfr, Frame.fut?] at hf)
    | wakeup t f =>
      obtain ⟨hff, hdone, _⟩ := hok
      have hfut : ∀ g, (w0.task t).frame.fut? = some g → (w0.fut g).st ≠ .pending := by
        intro g hg; have : g = f := by simp [w0] at hg; rw [hff] at hg; exact (Option.some.inj hg).symm
        subst this; exact hdone
      simp only [runHandle, M.bind_run, getFut_run]
      cases hst : (w0.fut f).st with
      | pending => exact absurd hst hdone
      | cancelled => exact taskStep_good hI hO hR hFs hFf t _ h0 hs0 hi0 hnr hnc hl (.inr rfl) hfut
      | result v => exact taskStep_good hI hO hR hFs hFf t _ h0 hs0 hi0 hnr hnc hl (.inl rfl) hfut

end PyLean.AsyncioLocks
