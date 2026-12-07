import PyLean.AsyncioLocks.Lock

/-!
Proof tools for the semaphore, queue and event invariants.

`Guar R m` says every run of `m` relates its start and end worlds by `R`; for a preorder `R` it is
closed under the monad's combinators (`guar_step`). `RunR T` is the guarantee every primitive of
`locks.py`/`queues.py` gives the event loop: `Run T` is kept and no task record changes (only
`Task.cancel` touches tasks, and it has its own lemma, `taskCancel_good`). `FutMono` says futures
are only appended or completed: a done future stays done, so a property "every waiter is done"
survives everything except the primitive that adds the waiter.

`reach_pres` instantiates `runAt_pres` over `Reach`.
-/

namespace PyLean.AsyncioLocks

structure Guar (R : World → World → Prop) {α} (m : M α) : Prop where
  run : ∀ w, R w (m w).1

structure Pre (R : World → World → Prop) : Prop where
  refl : ∀ w, R w w
  trans : ∀ {a b c}, R a b → R b c → R a c

section
variable {R : World → World → Prop}

theorem Guar.pure (hR : Pre R) {α} (a : α) : Guar R (pure a : M α) := ⟨fun w => hR.refl w⟩

theorem Guar.throw (hR : Pre R) {α} (e : Exc) : Guar R (throw e : M α) := ⟨fun w => hR.refl w⟩

theorem Guar.bind (hR : Pre R) {α β} {m : M α} {k : α → M β} (h1 : Guar R m)
    (h2 : ∀ a, Guar R (k a)) : Guar R (m >>= k) := by
  constructor; intro w
  have h := h1.run w
  rw [M.bind_run]
  rcases e : m w with ⟨w', r⟩
  rw [e] at h
  cases r with
  | ok a => exact hR.trans h ((h2 a).run w')
  | error e => exact h

theorem Guar.tryCatch (hR : Pre R) {α} {m : M α} {h : Exc → M α} (h1 : Guar R m)
    (h2 : ∀ e, Guar R (h e)) : Guar R (tryCatch m h) := by
  constructor; intro w
  have hm := h1.run w
  rw [tryCatch_run]
  rcases e : m w with ⟨w', r⟩
  rw [e] at hm
  cases r with
  | ok a => exact hm
  | error x => exact hR.trans hm ((h2 x).run w')

theorem Guar.ite {α} {c : Prop} [Decidable c] {a b : M α} (ha : Guar R a) (hb : Guar R b) :
    Guar R (if c then a else b) := by
  by_cases h : c <;> simp [h, ha, hb]

theorem Guar.read (hR : Pre R) {α} (f : World → α) : Guar R (read f) := ⟨fun w => hR.refl w⟩

theorem Guar.rethrow (hR : Pre R) {α} (r : Except Exc α) : Guar R (rethrow r) := by
  cases r
  · exact Guar.throw hR _
  · exact Guar.pure hR _

theorem Guar.capture {α} {m : M α} (h : Guar R m) : Guar R (capture m) :=
  ⟨fun w => by rw [capture_run]; exact h.run w⟩

theorem Guar.finallyM (hR : Pre R) {α} {m : M α} {fin : M Unit} (h1 : Guar R m) (h2 : Guar R fin) :
    Guar R (finallyM m fin) := by
  constructor; intro w
  rw [finallyM_run]
  have := hR.trans (h1.run w) (h2.run (m w).1)
  rcases e : fin (m w).1 with ⟨w2, r⟩
  rw [e] at this
  cases r <;> exact this

theorem Guar.discard {α} {m : M α} (h : Guar R m) : Guar R (discard m : M Unit) := by
  constructor; intro w
  rw [discard_run]
  have := h.run w
  rcases e : m w with ⟨w', r⟩
  rw [e] at this
  cases r <;> exact this

theorem Guar.forIn (hR : Pre R) {α β} (l : List α) (f : α → β → M (ForInStep β))
    (h : ∀ a b, Guar R (f a b)) : ∀ b, Guar R (forIn l b f) := by
  induction l with
  | nil => intro b; rw [List.forIn_nil]; exact Guar.pure hR _
  | cons a l ih =>
    intro b
    rw [List.forIn_cons]
    refine Guar.bind hR (h a b) fun s => ?_
    cases s with
    | done b => exact Guar.pure hR _
    | yield b => exact ih b

theorem bind_at (hR : Pre R) {α β} {m : M α} {k : α → M β} (w : World)
    (h1 : R w (m w).1) (h2 : ∀ a, Guar R (k a)) : R w ((m >>= k) w).1 := by
  rw [M.bind_run]
  rcases e : m w with ⟨w', r⟩
  rw [e] at h1
  cases r with
  | ok a => exact hR.trans h1 ((h2 a).run w')
  | error x => exact h1

end

/-- Decompose a `Guar` goal along the program's structure. -/
macro "guar_step" hR:term : tactic => `(tactic| first
  | (intro)
  | with_reducible exact Guar.pure $hR _
  | with_reducible exact Guar.throw $hR _
  | with_reducible exact Guar.read $hR _
  | with_reducible exact Guar.rethrow $hR _
  | with_reducible apply Guar.bind $hR
  | with_reducible apply Guar.tryCatch $hR
  | with_reducible apply Guar.finallyM $hR
  | with_reducible apply Guar.forIn $hR
  | with_reducible apply Guar.capture
  | with_reducible apply Guar.discard
  | with_reducible apply Guar.ite
  | split
  | dsimp only)

theorem getS_bind {α} (s : Nat) (k : SemSt → M α) (w : World) : (getS s >>= k) w = k (w.sem s) w := rfl
theorem getL_bind {α} (l : Nat) (k : LockSt → M α) (w : World) : (getL l >>= k) w = k (w.lock l) w := rfl
theorem getFut_bind {α} (f : Nat) (k : Fut → M α) (w : World) : (getFut f >>= k) w = k (w.fut f) w := rfl

/-! ### `RunR`: the loop's bookkeeping is kept -/

def RunR (T : Nat) (w w' : World) : Prop := (Run T w → Run T w') ∧ w'.tasks = w.tasks

theorem RunR.pre (T : Nat) : Pre (RunR T) :=
  ⟨fun _ => ⟨id, rfl⟩, fun h1 h2 => ⟨fun h => h2.1 (h1.1 h), h2.2.trans h1.2⟩⟩

theorem runR_prims (T : Nat) (w w' : World) (hr : w'.ready = w.ready) (hf : w'.futs = w.futs)
    (ht : w'.tasks = w.tasks) : RunR T w w' :=
  ⟨fun h => h.congr hr (fun g => by simp [World.fut, hf]) (fun t => by simp [World.task, ht])
    (by rw [ht]), ht⟩

theorem runR_setS (T s : Nat) (x : SemSt) : Guar (RunR T) (setS s x) :=
  ⟨fun w => runR_prims T w _ rfl rfl rfl⟩
theorem runR_setQ (T q : Nat) (x : QSt) : Guar (RunR T) (setQ q x) :=
  ⟨fun w => runR_prims T w _ rfl rfl rfl⟩
theorem runR_setL (T l : Nat) (x : LockSt) : Guar (RunR T) (setL l x) :=
  ⟨fun w => runR_prims T w _ rfl rfl rfl⟩
theorem runR_setEv (T : Nat) (r : EvRef) (x : EvSt) : Guar (RunR T) (setEv r x) := by
  cases r <;> exact ⟨fun w => runR_prims T w _ rfl rfl rfl⟩
theorem runR_getS (T s : Nat) : Guar (RunR T) (getS s) := Guar.read (RunR.pre T) _
theorem runR_getQ (T q : Nat) : Guar (RunR T) (getQ q) := Guar.read (RunR.pre T) _
theorem runR_getL (T l : Nat) : Guar (RunR T) (getL l) := Guar.read (RunR.pre T) _
theorem runR_getFut (T f : Nat) : Guar (RunR T) (getFut f) := Guar.read (RunR.pre T) _
theorem runR_getEv (T : Nat) (r : EvRef) : Guar (RunR T) (getEv r) := by
  cases r <;> exact Guar.read (RunR.pre T) _
theorem runR_newFut (T : Nat) (o : Owner) : Guar (RunR T) (newFut o) :=
  ⟨fun w => ⟨fun h => h.ofNewFut o, rfl⟩⟩

theorem futSetResult_tasks (f : Nat) (v : Val) (w : World) :
    (futSetResult f v w).1.tasks = w.tasks := by
  simp only [futSetResult, getFut_run, M.bind_run]
  split
  · rfl
  · rfl

theorem futCancel_tasks (f : Nat) (w : World) : (futCancel f w).1.tasks = w.tasks := by
  rw [futCancel_run]; split
  · split <;> rfl
  · rfl

theorem runR_futSetResult (T f : Nat) (v : Val) : Guar (RunR T) (futSetResult f v) :=
  ⟨fun w => ⟨fun h => h.ofSetResult f v, futSetResult_tasks f v w⟩⟩
theorem runR_futCancel (T f : Nat) : Guar (RunR T) (futCancel f) :=
  ⟨fun w => ⟨fun h => h.ofCancel f, futCancel_tasks f w⟩⟩
theorem runR_awaitResume (T f : Nat) (exc : Option Exc) : Guar (RunR T) (awaitResume f exc) :=
  ⟨fun w => by rw [awaitResume_state]; exact (RunR.pre T).refl w⟩

macro "runR_tac" T:term : tactic => `(tactic| repeat' (first
  | with_reducible apply_assumption
  | guar_step (RunR.pre $T)
  | with_reducible exact runR_setS _ _ _ | with_reducible exact runR_setQ _ _ _
  | with_reducible exact runR_setL _ _ _ | with_reducible exact runR_setEv _ _ _
  | with_reducible exact runR_getS _ _ | with_reducible exact runR_getQ _ _
  | with_reducible exact runR_getL _ _ | with_reducible exact runR_getFut _ _
  | with_reducible exact runR_getEv _ _ | with_reducible exact runR_newFut _ _
  | with_reducible exact runR_futSetResult _ _ _ | with_reducible exact runR_futCancel _ _
  | with_reducible exact runR_awaitResume _ _ _))

/-! ### `FutMono`: futures are only appended or completed -/

/-- Futures only grow, a done future keeps its state, and owners never change. -/
def FutMono (w w' : World) : Prop :=
  w.futs.length ≤ w'.futs.length ∧
    ∀ f, f < w.futs.length → (w'.fut f).owner = (w.fut f).owner ∧
      ((w.fut f).st ≠ .pending → (w'.fut f).st = (w.fut f).st)

theorem FutMono.pre : Pre FutMono := by
  refine ⟨fun w => ⟨Nat.le_refl _, fun f _ => ⟨rfl, fun _ => rfl⟩⟩, ?_⟩
  intro a b c h1 h2
  refine ⟨Nat.le_trans h1.1 h2.1, fun f hf => ?_⟩
  have e1 := h1.2 f hf
  have e2 := h2.2 f (Nat.lt_of_lt_of_le hf h1.1)
  refine ⟨e2.1.trans e1.1, fun hp => ?_⟩
  rw [e2.2 (by rw [e1.2 hp]; exact hp), e1.2 hp]

theorem futMono_same (w w' : World) (hf : w'.futs = w.futs) : FutMono w w' :=
  ⟨by rw [hf]; exact Nat.le_refl _, fun f _ => by simp [World.fut, hf]⟩

theorem futMono_setS (s : Nat) (x : SemSt) : Guar FutMono (setS s x) :=
  ⟨fun w => futMono_same w _ rfl⟩
theorem futMono_setQ (q : Nat) (x : QSt) : Guar FutMono (setQ q x) :=
  ⟨fun w => futMono_same w _ rfl⟩
theorem futMono_setL (l : Nat) (x : LockSt) : Guar FutMono (setL l x) :=
  ⟨fun w => futMono_same w _ rfl⟩
theorem futMono_setEv (r : EvRef) (x : EvSt) : Guar FutMono (setEv r x) := by
  cases r <;> exact ⟨fun w => futMono_same w _ rfl⟩
theorem futMono_newFut (o : Owner) : Guar FutMono (newFut o) := by
  constructor; intro w
  rw [newFut_run]
  refine ⟨by simp, fun f hf => ?_⟩
  have : ({ w with futs := w.futs ++ [{ owner := o }] } : World).fut f = w.fut f := by
    show (w.futs ++ _).getD f default = _; rw [fut_append, if_pos hf]
  rw [this]; exact ⟨rfl, fun _ => rfl⟩

theorem futMono_resolve (w : World) (f : Nat) (s : FSt) (hp : (w.fut f).st = .pending)
    (hl : f < w.futs.length) : FutMono w (resolveW w f s) := by
  refine ⟨by simp, fun g _ => ?_⟩
  rw [resolveW_fut w f s g hl]
  split
  · rename_i e; subst e; exact ⟨rfl, fun h => absurd hp h⟩
  · exact ⟨rfl, fun _ => rfl⟩

theorem futMono_futSetResult (f : Nat) (v : Val) : Guar FutMono (futSetResult f v) := by
  constructor; intro w
  by_cases hp : (w.fut f).st = .pending
  · by_cases hl : f < w.futs.length
    · rw [futSetResult_run f v w hp hl]; exact futMono_resolve w f _ hp hl
    · have hs : ∀ x : Fut, w.futs.set f x = w.futs :=
        fun x => List.set_eq_of_length_le (Nat.le_of_not_lt hl)
      simp only [futSetResult, getFut_run, M.bind_run, hp, bne_self_eq_false, Bool.false_eq_true,
        ite_false, setFut, modify_run, scheduleCallbacks, fut_upd, hs]
      exact futMono_same _ _ rfl
  · rw [futSetResult_done f v w hp]; exact FutMono.pre.refl w

theorem futMono_futCancel (f : Nat) : Guar FutMono (futCancel f) := by
  constructor; intro w
  rw [futCancel_run]
  split
  · split
    · rename_i hp hl; exact futMono_resolve w f _ hp hl
    · exact FutMono.pre.refl w
  · exact FutMono.pre.refl w

theorem futMono_awaitResume (f : Nat) (exc : Option Exc) : Guar FutMono (awaitResume f exc) :=
  ⟨fun w => by rw [awaitResume_state]; exact FutMono.pre.refl w⟩

macro "futMono_tac" : tactic => `(tactic| repeat' (first
  | with_reducible apply_assumption
  | guar_step FutMono.pre
  | with_reducible exact futMono_setS _ _ | with_reducible exact futMono_setQ _ _
  | with_reducible exact futMono_setL _ _ | with_reducible exact futMono_setEv _ _
  | with_reducible exact Guar.read FutMono.pre _
  | with_reducible exact futMono_newFut _
  | with_reducible exact futMono_futSetResult _ _ | with_reducible exact futMono_futCancel _
  | with_reducible exact futMono_awaitResume _ _))

/-! ### `Reach` with a generic invariant -/

theorem init_shape_gen (progs : List (List Op)) (nL nE : Nat) (cl : List Nat) (ss : List SemSt)
    (qs : List (QKind × Int)) {A : Op → Prop} {F : Frame → Prop} (hFs : F .start)
    (hp : ∀ p ∈ progs, ∀ op ∈ p, A op) : Shape A F (initWorld progs nL nE cl ss qs) := by
  intro t
  rw [init_task]
  refine ⟨hFs, fun op hop => ?_⟩
  simp only [List.getD_eq_getElem?_getD] at hop
  cases e : progs[t]? with
  | none => rw [e] at hop; cases hop
  | some p => rw [e] at hop; exact hp p (List.mem_of_getElem? e) op hop

theorem reach_pres {I : World → Prop} {A : Op → Prop} {F : Frame → Prop} (hI : Robust I)
    (hO : OpOK I A F) (hR : FrameOK I A F) (hFs : F .sleep0) (hFf : F .finished) (hF0 : F .start)
    {progs : List (List Op)} {nL nE : Nat} {cl : List Nat} {ss : List SemSt}
    {qs : List (QKind × Int)} (hp : ∀ p ∈ progs, ∀ op ∈ p, A op)
    (h0 : I (initWorld progs nL nE cl ss qs)) {w : World}
    (hr : Reach (initWorld progs nL nE cl ss qs) w) : WF w ∧ Shape A F w ∧ I w := by
  induction hr with
  | refl => exact ⟨init_wf .., init_shape_gen _ _ _ _ _ _ hF0 hp, h0⟩
  | step _ hs ih =>
    obtain ⟨i, _, rfl⟩ := hs
    exact runAt_pres hI hO hR hFs hFf i ih.1 ih.2.1 ih.2.2

/-- An operation that keeps `I` and returns a value keeps everything. -/
theorem op_ret_good {I : World → Prop} {A : Op → Prop} {F : Frame → Prop} {T : Nat} {α}
    (m : M α) (g : α → Val) (w : World) (hm : RunR T w (m w).1) (h : Run T w) (hs : Shape A F w)
    (hi : I (m w).1) : Good I A F T ((m >>= fun a => pure (Susp.ret (g a))) w) :=
  bind_ret_good m g w ⟨hm.1 h, hs.same hm.2, hi⟩

end PyLean.AsyncioLocks
