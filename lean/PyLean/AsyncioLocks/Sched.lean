import PyLean.AsyncioLocks.Basic

/-!
The event loop's own invariant, and the generic step lemma.

`WF` is the task-state invariant `Lib/asyncio/tasks.py:62-78` states in a comment: a task is
either waiting on its `_fut_waiter` with `__wakeup` registered as that future's callback, or has
exactly one handle in the ready queue, and a `__wakeup` handle only exists for a done future.
`Run T` is `WF` while task `T` runs: `T` has no handle and no callback registered.

`step_pres` is the generic lemma every property uses: if a primitive's invariant `I` survives
the loop's own bookkeeping (`Robust`), every operation in `A` (`H1`) and every frame in `F`
(`H2`), then `WF ∧ Shape ∧ I` survives `runAt i` for every `i`, i.e. for any ready handle the
loop could run next.
-/

namespace PyLean.AsyncioLocks

def Handle.task : Handle → Nat
  | .step t _ => t
  | .wakeup t _ => t

/-- The future a suspended frame awaits. -/
def Frame.fut? : Frame → Option Nat
  | .lockAcq _ f _ | .evWait _ f | .condWait _ f | .semAcq _ f | .semEnter _ f | .qPut _ f _ | .qGet _ f => some f
  | _ => none

def HandleOK (w : World) : Handle → Prop
  | .step t e => e = none ∧ ((w.task t).frame = .start ∨ (w.task t).frame = .sleep0) ∧
      (w.task t).done = .pending
  | .wakeup t f => (w.task t).frame.fut? = some f ∧ (w.fut f).st ≠ .pending ∧
      (w.task t).done = .pending

structure WF (w : World) : Prop where
  ready : ∀ h ∈ w.ready, HandleOK w h
  nodup : (w.ready.map Handle.task).Nodup
  cbs : ∀ f t, t ∈ (w.fut f).cbs → (w.fut f).st = .pending ∧ (w.fut f).cbs = [t] ∧
    (w.task t).frame.fut? = some f ∧ t ∉ w.ready.map Handle.task ∧ (w.task t).done = .pending
  waiter : ∀ t f, (w.task t).futWaiter = some f → (w.task t).frame.fut? = some f
  range : ∀ h ∈ w.ready, h.task < w.tasks.length
  cbsRange : ∀ f t, t ∈ (w.fut f).cbs → t < w.tasks.length

/-- `WF` while task `T` runs. -/
structure Run (T : Nat) (w : World) : Prop where
  wf : WF w
  noReady : T ∉ w.ready.map Handle.task
  noCb : ∀ f, T ∉ (w.fut f).cbs
  noWaiter : (w.task T).futWaiter = none
  pending : (w.task T).done = .pending
  inRange : T < w.tasks.length

def Shape (A : Op → Prop) (F : Frame → Prop) (w : World) : Prop :=
  ∀ t, F (w.task t).frame ∧ ∀ op ∈ (w.task t).rest, A op

/-- A change the loop's bookkeeping may make to futures: same owners and length, and a state
either kept or moved from pending to cancelled (callback lists may change). -/
def FutsMono (w w' : World) : Prop :=
  w'.futs.length = w.futs.length ∧ ∀ f, (w'.fut f).owner = (w.fut f).owner ∧
    ((w'.fut f).st = (w.fut f).st ∨ ((w.fut f).st = .pending ∧ (w'.fut f).st = .cancelled))

def SamePrims (w w' : World) : Prop :=
  w'.locks = w.locks ∧ w'.events = w.events ∧ w'.conds = w.conds ∧ w'.sems = w.sems ∧
    w'.queues = w.queues

/-- `I` depends on primitives and futures only, and tolerates cancellation. -/
def Robust (I : World → Prop) : Prop := ∀ w w', I w → FutsMono w w' → SamePrims w w' → I w'

theorem FutsMono.refl (w : World) : FutsMono w w := ⟨rfl, fun _ => ⟨rfl, .inl rfl⟩⟩

theorem FutsMono.trans {a b c : World} (h1 : FutsMono a b) (h2 : FutsMono b c) : FutsMono a c := by
  refine ⟨h2.1.trans h1.1, fun f => ⟨(h2.2 f).1.trans (h1.2 f).1, ?_⟩⟩
  rcases (h1.2 f).2 with e1 | ⟨p1, c1⟩ <;> rcases (h2.2 f).2 with e2 | ⟨p2, c2⟩
  · exact .inl (e2.trans e1)
  · exact .inr ⟨e1 ▸ p2, c2⟩
  · exact .inr ⟨p1, e2.trans c1⟩
  · rw [c1] at p2; cases p2

theorem SamePrims.refl (w : World) : SamePrims w w := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem SamePrims.trans {a b c : World} (h1 : SamePrims a b) (h2 : SamePrims b c) : SamePrims a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1,
    h2.2.2.2.2.trans h1.2.2.2.2⟩

/-! ### Lookup lemmas -/

@[simp] theorem task_upd (w : World) (X : List Task) (t : Nat) :
    ({ w with tasks := X } : World).task t = X.getD t default := rfl
@[simp] theorem task_futs (w : World) (X : List Fut) (t : Nat) :
    ({ w with futs := X } : World).task t = w.task t := rfl
@[simp] theorem task_ready (w : World) (X : List Handle) (t : Nat) :
    ({ w with ready := X } : World).task t = w.task t := rfl
@[simp] theorem task_futs_ready (w : World) (X : List Fut) (r : List Handle) (t : Nat) :
    ({ w with futs := X, ready := r } : World).task t = w.task t := rfl
@[simp] theorem task_log (w : World) (X) (t : Nat) :
    ({ w with log := X } : World).task t = w.task t := rfl
@[simp] theorem fut_tasks (w : World) (X : List Task) (f : Nat) :
    ({ w with tasks := X } : World).fut f = w.fut f := rfl
@[simp] theorem fut_ready (w : World) (X : List Handle) (f : Nat) :
    ({ w with ready := X } : World).fut f = w.fut f := rfl
@[simp] theorem fut_log (w : World) (X) (f : Nat) :
    ({ w with log := X } : World).fut f = w.fut f := rfl

theorem task_set (w : World) (t t' : Nat) (x : Task) :
    (w.tasks.set t x).getD t' default = if t = t' ∧ t < w.tasks.length then x else w.task t' :=
  getD_set _ _ _ _

theorem fut_set (w : World) (f g : Nat) (x : Fut) :
    (w.futs.set f x).getD g default = if f = g ∧ f < w.futs.length then x else w.fut g :=
  getD_set _ _ _ _

theorem fut_append (w : World) (x : Fut) (g : Nat) :
    (w.futs ++ [x]).getD g default =
      if g < w.futs.length then w.fut g else if g = w.futs.length then x else default := by
  simp only [List.getD_eq_getElem?_getD, World.fut]
  by_cases h : g < w.futs.length
  · simp [h, List.getElem?_append_left h]
  · simp only [h, ite_false]
    rw [List.getElem?_append_right (Nat.le_of_not_lt h)]
    by_cases h2 : g = w.futs.length
    · subst h2; simp
    · have : g - w.futs.length ≠ 0 := by omega
      simp [h2]
      rcases Nat.exists_eq_succ_of_ne_zero this with ⟨k, hk⟩
      simp [hk]

/-! ### `WF` under changes that do not touch tasks' frames -/

/-- `WF` only reads tasks' `frame`, `futWaiter` and `done`, futures' `st` and `cbs`, and the ready
queue. -/
theorem WF.congr {w w' : World} (h : WF w) (hr : w'.ready = w.ready)
    (hf : ∀ f, (w'.fut f).st = (w.fut f).st ∧ (w'.fut f).cbs = (w.fut f).cbs)
    (ht : ∀ t, (w'.task t).frame = (w.task t).frame ∧ (w'.task t).futWaiter = (w.task t).futWaiter ∧
      (w'.task t).done = (w.task t).done) (hlen : w'.tasks.length = w.tasks.length) : WF w' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hd hm
    rw [hr] at hm
    have := h.ready hd hm
    cases hd with
    | step t e => simp only [HandleOK, (ht t).1, (ht t).2.2] at this ⊢; exact this
    | wakeup t f => simp only [HandleOK, (ht t).1, (ht t).2.2, (hf f).1] at this ⊢; exact this
  · rw [hr]; exact h.nodup
  · intro f t hm
    rw [(hf f).2] at hm
    have := h.cbs f t hm
    rw [(hf f).1, (hf f).2, (ht t).1, (ht t).2.2, hr]; exact this
  · intro t f hw
    rw [(ht t).2.1] at hw
    rw [(ht t).1]; exact h.waiter t f hw
  · intro hd hm; rw [hr] at hm; rw [hlen]; exact h.range hd hm
  · intro f t hm; rw [(hf f).2] at hm; rw [hlen]; exact h.cbsRange f t hm

theorem Run.congr {T : Nat} {w w' : World} (h : Run T w) (hr : w'.ready = w.ready)
    (hf : ∀ f, (w'.fut f).st = (w.fut f).st ∧ (w'.fut f).cbs = (w.fut f).cbs)
    (ht : ∀ t, (w'.task t).frame = (w.task t).frame ∧ (w'.task t).futWaiter = (w.task t).futWaiter ∧
      (w'.task t).done = (w.task t).done) (hlen : w'.tasks.length = w.tasks.length) : Run T w' :=
  ⟨h.wf.congr hr hf ht hlen, hr ▸ h.noReady, fun f => (hf f).2 ▸ h.noCb f, (ht T).2.1 ▸ h.noWaiter,
    (ht T).2.2 ▸ h.pending, hlen ▸ h.inRange⟩

theorem Shape.congr {A F} {w w' : World} (h : Shape A F w)
    (ht : ∀ t, (w'.task t).frame = (w.task t).frame ∧ (w'.task t).rest = (w.task t).rest) :
    Shape A F w' := fun t => (ht t).1 ▸ (ht t).2 ▸ h t

/-- Setting task `t` to a record with the same `frame`, `futWaiter`, `done` and `rest`. -/
theorem setT_same (w : World) (t : Nat) (x : Task) (h1 : x.frame = (w.task t).frame)
    (h2 : x.futWaiter = (w.task t).futWaiter) (h3 : x.done = (w.task t).done) (t' : Nat) :
    (({ w with tasks := w.tasks.set t x } : World).task t').frame = (w.task t').frame ∧
    (({ w with tasks := w.tasks.set t x } : World).task t').futWaiter = (w.task t').futWaiter ∧
    (({ w with tasks := w.tasks.set t x } : World).task t').done = (w.task t').done := by
  simp only [task_upd, task_set]
  split
  · rename_i h; obtain ⟨rfl, _⟩ := h; exact ⟨h1, h2, h3⟩
  · exact ⟨rfl, rfl, rfl⟩

theorem setT_same_rest (w : World) (t : Nat) (x : Task) (h1 : x.frame = (w.task t).frame)
    (h4 : x.rest = (w.task t).rest) (t' : Nat) :
    (({ w with tasks := w.tasks.set t x } : World).task t').frame = (w.task t').frame ∧
    (({ w with tasks := w.tasks.set t x } : World).task t').rest = (w.task t').rest := by
  simp only [task_upd, task_set]
  split
  · rename_i h; obtain ⟨rfl, _⟩ := h; exact ⟨h1, h4⟩
  · exact ⟨rfl, rfl⟩

/-! ### Futures -/

/-- `loop.create_future()` keeps `WF`. -/
theorem newFut_fut (w : World) (o : Owner) (g : Nat) :
    ((newFut o w).1.fut g) = if g < w.futs.length then w.fut g
      else if g = w.futs.length then { owner := o } else default := by
  simp only [newFut_run, fut_upd]; exact fut_append w _ g

theorem Run.ofNewFut {T : Nat} {w : World} (h : Run T w) (o : Owner) : Run T (newFut o w).1 := by
  have hf : ∀ f, ((newFut o w).1.fut f).st = (w.fut f).st ∧ ((newFut o w).1.fut f).cbs = (w.fut f).cbs := by
    intro f
    rw [newFut_fut]
    split
    · exact ⟨rfl, rfl⟩
    · have : w.fut f = default := fut_oob w f (by omega)
      rw [this]; split <;> exact ⟨rfl, rfl⟩
  exact h.congr rfl hf (fun _ => ⟨rfl, rfl, rfl⟩) rfl

/-- The world after a pending future `f` completes with state `s` (`__schedule_callbacks`). -/
def resolveW (w : World) (f : Nat) (s : FSt) : World :=
  { w with futs := w.futs.set f { (w.fut f) with st := s, cbs := [] },
           ready := w.ready ++ (w.fut f).cbs.map (Handle.wakeup · f) }

theorem resolveW_fut (w : World) (f : Nat) (s : FSt) (g : Nat) (hl : f < w.futs.length) :
    (resolveW w f s).fut g = if f = g then { (w.fut f) with st := s, cbs := [] } else w.fut g := by
  show (w.futs.set f _).getD g default = _
  rw [fut_set]
  by_cases e : f = g
  · subst e; simp [hl]
  · simp [e]
@[simp] theorem resolveW_task (w : World) (f : Nat) (s : FSt) (t : Nat) :
    (resolveW w f s).task t = w.task t := rfl
theorem resolveW_ready (w : World) (f : Nat) (s : FSt) :
    (resolveW w f s).ready = w.ready ++ (w.fut f).cbs.map (Handle.wakeup · f) := rfl

theorem map_task_wakeup (l : List Nat) (f : Nat) :
    (l.map (Handle.wakeup · f)).map Handle.task = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, Handle.task, ih]

theorem WF.resolve {w : World} (h : WF w) (f : Nat) (hp : (w.fut f).st = .pending)
    (hl : f < w.futs.length) (s : FSt) (hs : s ≠ .pending) : WF (resolveW w f s) := by
  have hF : ∀ g, _ := fun g => resolveW_fut w f s g hl
  have hcb : (w.fut f).cbs = [] ∨ ∃ t, (w.fut f).cbs = [t] ∧ (w.task t).frame.fut? = some f ∧
      t ∉ w.ready.map Handle.task := by
    cases hc : (w.fut f).cbs with
    | nil => exact .inl rfl
    | cons t r =>
      have := h.cbs f t (by simp [hc])
      exact .inr ⟨t, hc ▸ this.2.1, this.2.2.1, this.2.2.2.1⟩
  have hready : (resolveW w f s).ready.map Handle.task = w.ready.map Handle.task ++ (w.fut f).cbs := by
    rw [resolveW_ready, List.map_append, map_task_wakeup]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hd hm
    rw [resolveW_ready, List.mem_append] at hm
    rcases hm with hm | hm
    · have := h.ready hd hm
      cases hd with
      | step t e => simpa only [HandleOK, resolveW_task] using this
      | wakeup t g =>
        simp only [HandleOK, resolveW_task, hF] at this ⊢
        refine ⟨this.1, ?_, this.2.2⟩
        split
        · exact hs
        · exact this.2.1
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hm
      have := h.cbs f t ht
      simp only [HandleOK, resolveW_task, hF, ite_true]
      exact ⟨this.2.2.1, hs, this.2.2.2.2⟩
  · rw [hready]
    rcases hcb with hc | ⟨t, hc, _, hn⟩
    · rw [hc, List.append_nil]; exact h.nodup
    · rw [hc]
      exact List.nodup_append.2 ⟨h.nodup, by simp,
        fun a ha b hb => by simp at hb; subst hb; intro e; subst e; exact hn ha⟩
  · intro g t hm
    rw [hF] at hm ⊢
    split at hm
    · simp at hm
    · rename_i hne
      simp only [hne, ite_false, resolveW_task]
      have := h.cbs g t hm
      refine ⟨this.1, this.2.1, this.2.2.1, ?_, this.2.2.2.2⟩
      rw [hready, List.mem_append, not_or]
      refine ⟨this.2.2.2.1, fun ht => ?_⟩
      have h2 := h.cbs f t ht
      rw [this.2.2.1] at h2
      exact hne (Option.some.inj h2.2.2.1).symm
  · intro t g hw; exact h.waiter t g hw
  · intro hd hm
    rw [resolveW_ready, List.mem_append] at hm
    rcases hm with hm | hm
    · exact h.range hd hm
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hm; exact h.cbsRange f t ht
  · intro g t hm
    rw [hF] at hm
    split at hm
    · simp at hm
    · exact h.cbsRange g t hm

theorem Run.resolve {T : Nat} {w : World} (h : Run T w) (f : Nat) (hp : (w.fut f).st = .pending)
    (hl : f < w.futs.length) (s : FSt) (hs : s ≠ .pending) : Run T (resolveW w f s) := by
  have hF : ∀ g, _ := fun g => resolveW_fut w f s g hl
  refine ⟨WF.resolve h.wf f hp hl s hs, ?_, ?_, h.noWaiter, h.pending, h.inRange⟩
  · rw [resolveW_ready, List.map_append, map_task_wakeup, List.mem_append, not_or]
    exact ⟨h.noReady, h.noCb f⟩
  · intro g; rw [hF]; split
    · simp
    · exact h.noCb g

/-- `Future.set_result` keeps `Run T`. -/
theorem Run.ofSetResult {T : Nat} {w : World} (h : Run T w) (f : Nat) (v : Val) :
    Run T (AsyncioLocks.futSetResult f v w).1 := by
  by_cases hp : (w.fut f).st = .pending
  · by_cases hl : f < w.futs.length
    · rw [futSetResult_run f v w hp hl]
      exact Run.resolve h f hp hl (.result v) (by simp)
    · have hd : w.fut f = default := fut_oob w f (Nat.le_of_not_lt hl)
      have hs : ∀ x : Fut, w.futs.set f x = w.futs := fun x => List.set_eq_of_length_le (Nat.le_of_not_lt hl)
      have hc : (w.fut f).cbs = [] := by rw [hd]; rfl
      simp only [futSetResult, getFut_run, M.bind_run, hp, bne_self_eq_false, Bool.false_eq_true,
        ite_false, setFut, modify_run, scheduleCallbacks, fut_upd, hs]
      have hc' : (w.futs.getD f default).cbs = [] := hc
      simp only [hc', List.map_nil, List.append_nil]
      exact h
  · rw [futSetResult_done f v w hp]; exact h
theorem WF.ofCancel {w : World} (h : WF w) (f : Nat) : WF (AsyncioLocks.futCancel f w).1 := by
  rw [futCancel_run]
  split
  · split
    · rename_i hp hl; exact WF.resolve h f hp hl .cancelled (by simp)
    · exact h
  · exact h

theorem Run.ofCancel {T : Nat} {w : World} (h : Run T w) (f : Nat) : Run T (AsyncioLocks.futCancel f w).1 := by
  rw [futCancel_run]
  split
  · split
    · rename_i hp hl; exact Run.resolve h f hp hl .cancelled (by simp)
    · exact h
  · exact h

/-! ### Futures under the loop's bookkeeping: `FutsMono` -/

theorem futCancel_mono (w : World) (f : Nat) :
    FutsMono w (futCancel f w).1 ∧ SamePrims w (futCancel f w).1 := by
  rw [futCancel_run]
  split
  · split
    · rename_i hp hl
      refine ⟨⟨by simp, fun g => ?_⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
      simp only [fut_upd2, fut_set]
      by_cases e : f = g
      · subst e; simp [hl, hp]
      · simp [e]
    · exact ⟨FutsMono.refl _, SamePrims.refl _⟩
  · exact ⟨FutsMono.refl _, SamePrims.refl _⟩

end PyLean.AsyncioLocks
