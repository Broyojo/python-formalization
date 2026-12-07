import PyLean.AsyncioLocks.Keep
import PyLean.AsyncioLocks.Open

/-!
# `asyncio.Event`: no lost wakeup (`locks.py:158-216`)

`Event.set` (`locks.py:182-192`) sets `_value` and then completes every waiter future that is
not done yet, in the same callback; `Event.wait` (`locks.py:207-216`) adds a waiter only when
`_value` is false. A done future stays done, so while an event is set every future in its
`_waiters` is done.
-/

namespace PyLean.AsyncioLocks

/-! ### `Event.set`'s loop, for any event (also a queue's `_finished`) -/

/-- The `for fut in self._waiters` loop of `Event.set` (`locks.py:189-191`) leaves primitives
alone, only completes futures, and leaves every listed future in range done. -/
theorem forIn_done (L : List Nat) (body : Nat → PUnit → M (ForInStep PUnit))
    (hb : ∀ a w, (body a PUnit.unit w).2 = .ok (.yield PUnit.unit) ∧
      FutMono w (body a PUnit.unit w).1 ∧ SamePrims w (body a PUnit.unit w).1 ∧
      (a < w.futs.length → ((body a PUnit.unit w).1.fut a).st ≠ .pending)) :
    ∀ w, (forIn L PUnit.unit body w).2 = .ok PUnit.unit ∧
      FutMono w (forIn L PUnit.unit body w).1 ∧ SamePrims w (forIn L PUnit.unit body w).1 ∧
      ∀ f ∈ L, f < w.futs.length → ((forIn L PUnit.unit body w).1.fut f).st ≠ .pending := by
  induction L with
  | nil => intro w; rw [List.forIn_nil]; exact ⟨rfl, FutMono.pre.refl w, SamePrims.refl w, by simp⟩
  | cons a L ih =>
    intro w
    rw [List.forIn_cons, M.bind_run]
    obtain ⟨r1, m1, s1, d1⟩ := hb a w
    rcases e : body a PUnit.unit w with ⟨w1, r⟩
    rw [e] at m1 s1 d1 r1
    simp only at r1 m1 s1 d1
    subst r1
    obtain ⟨r2, m2, s2, d2⟩ := ih w1
    refine ⟨r2, FutMono.pre.trans m1 m2, s1.trans s2, fun f hf hl => ?_⟩
    simp only [List.mem_cons] at hf
    rcases hf with rfl | hf
    · have hp := d1 hl
      rw [(m2.2 f (Nat.lt_of_lt_of_le hl m1.1)).2 hp]; exact hp
    · exact d2 f hf (Nat.lt_of_lt_of_le hl m1.1)

def World.evr (w : World) : EvRef → EvSt
  | .ev e => w.event e
  | .qfin q => (w.queue q).finished

theorem getEv_run (r : EvRef) (w : World) : getEv r w = (w, .ok (w.evr r)) := by
  cases r <;> rfl

theorem setEv_prims (r : EvRef) (x : EvSt) (w : World) :
    (setEv r x w).1.futs = w.futs ∧ (setEv r x w).1.ready = w.ready ∧
    (setEv r x w).1.tasks = w.tasks := by
  cases r <;> exact ⟨rfl, rfl, rfl⟩

theorem futSetResult_prims (f : Nat) (v : Val) (w : World) : SamePrims w (futSetResult f v w).1 := by
  simp only [futSetResult, getFut_run, M.bind_run]
  split
  · exact SamePrims.refl w
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The body of `Event.set`'s loop (`locks.py:189-191`). -/
def evBody (f : Nat) (_ : PUnit) : M (ForInStep PUnit) := do
  let x ← getFut f
  if (!x.done) = true then do
    futSetResult f (Val.bool true)
    pure (ForInStep.yield PUnit.unit)
  else pure (ForInStep.yield PUnit.unit)

theorem evSet_unfold (r : EvRef) : evSet r = (do
    let s ← getEv r
    if !s.value then
      setEv r { s with value := true }
      forIn s.waiters PUnit.unit evBody
      pure ()
    else pure ()) := rfl

theorem setEv_run (r : EvRef) (x : EvSt) (w : World) :
    setEv r x w = ((setEv r x w).1, .ok ()) := by cases r <;> rfl

theorem futSetResult_pending (f : Nat) (v : Val) (w : World) (hp : (w.fut f).st = .pending) :
    (futSetResult f v w).2 = .ok () ∧
    (f < w.futs.length → (futSetResult f v w).1 = resolveW w f (.result v)) := by
  refine ⟨?_, fun hl => by rw [futSetResult_run f v w hp hl]; rfl⟩
  simp only [futSetResult, getFut_run, M.bind_run, hp, bne_self_eq_false, Bool.false_eq_true,
    ite_false, setFut, modify_run, scheduleCallbacks]

theorem resolveW_self (w : World) (f : Nat) (s : FSt) (hl : f < w.futs.length) :
    ((resolveW w f s).fut f).st = s := by
  rw [resolveW_fut w f s f hl, if_pos rfl]

theorem evBody_ok (a : Nat) (w : World) :
    (evBody a PUnit.unit w).2 = .ok (.yield PUnit.unit) ∧
      FutMono w (evBody a PUnit.unit w).1 ∧ SamePrims w (evBody a PUnit.unit w).1 ∧
      (a < w.futs.length → ((evBody a PUnit.unit w).1.fut a).st ≠ .pending) := by
  simp only [evBody, M.bind_run, getFut_run]
  by_cases hp : (w.fut a).st = .pending
  · have : (!(w.fut a).done) = true := by simp [hp]
    simp only [this, ite_true, M.bind_run]
    obtain ⟨hok, hres⟩ := futSetResult_pending a (.bool true) w hp
    have hm := (futMono_futSetResult a (.bool true)).run w
    have hs := futSetResult_prims a (.bool true) w
    rcases e : futSetResult a (.bool true) w with ⟨w1, r⟩
    rw [e] at hok hm hs hres
    simp only at hok hm hs hres
    subst hok
    simp only [M.pure_run]
    refine ⟨trivial, hm, hs, fun hl => ?_⟩
    rw [hres hl, resolveW_self w a _ hl]; simp
  · have : (!(w.fut a).done) = false := by simp [hp]
    simp only [this, Bool.false_eq_true, ite_false, M.pure_run]
    exact ⟨trivial, FutMono.pre.refl w, SamePrims.refl w, fun _ => hp⟩

/-- `Event.set` (`locks.py:182-192`): nothing when already set; otherwise set `_value`, then
complete every waiter that is not done. -/
theorem evSet_spec (r : EvRef) (w : World) :
    (evSet r w).2 = .ok () ∧
    ((w.evr r).value = true → (evSet r w).1 = w) ∧
    ((w.evr r).value = false →
      FutMono (setEv r { w.evr r with value := true } w).1 (evSet r w).1 ∧
      SamePrims (setEv r { w.evr r with value := true } w).1 (evSet r w).1 ∧
      ∀ f ∈ (w.evr r).waiters, f < w.futs.length → ((evSet r w).1.fut f).st ≠ .pending) := by
  rw [evSet_unfold, M.bind_run, getEv_run]
  dsimp only
  by_cases hv : (w.evr r).value = true
  · simp [hv]
  · have hv' : (w.evr r).value = false := by simpa using hv
    simp only [hv', Bool.not_false, ite_true, M.bind_run]
    rw [setEv_run]
    dsimp only
    have hlen : (setEv r { w.evr r with value := true } w).1.futs = w.futs := (setEv_prims _ _ w).1
    obtain ⟨h1, h2, h3, h4⟩ := forIn_done (w.evr r).waiters evBody evBody_ok
      (setEv r { w.evr r with value := true } w).1
    rcases e : forIn (w.evr r).waiters PUnit.unit evBody (setEv r { w.evr r with value := true } w).1
      with ⟨w2, r2⟩
    rw [e] at h1 h2 h3 h4
    simp only at h1 h2 h3 h4
    subst h1
    simp only [M.pure_run]
    exact ⟨trivial, fun e => absurd e (by decide), fun _ => ⟨h2, h3, fun f hf hl => h4 f hf (by rw [hlen]; exact hl)⟩⟩

@[simp] theorem evr_futs (w : World) (X : List Fut) (r : EvRef) :
    ({ w with futs := X } : World).evr r = w.evr r := by cases r <;> rfl

/-- `Event.wait` up to its `await` (`locks.py:207-211`). -/
theorem evWait0_run (r : EvRef) (w : World) : evWait0 r w =
    if (w.evr r).value = true then (w, .ok none)
    else ((setEv r { w.evr r with waiters := (w.evr r).waiters ++ [w.futs.length] }
            { w with futs := w.futs ++ [{ owner := .ev r }] }).1, .ok (some w.futs.length)) := by
  unfold evWait0
  rw [M.bind_run, getEv_run]
  dsimp only
  by_cases hv : (w.evr r).value = true
  · simp only [hv, ite_true, M.pure_run]
  · simp only [hv, Bool.false_eq_true, ite_false, M.bind_run, newFut_run, getEv_run, evr_futs]
    rw [setEv_run]
    rfl

/-- The `finally` of `Event.wait` (`locks.py:215-216`): `self._waiters.remove(fut)`. -/
theorem evFin_run (r : EvRef) (f : Nat) (w : World) :
    ((do
      let s ← getEv r
      let ws ← rethrow (dequeRemove s.waiters f)
      setEv r { s with waiters := ws }) : M Unit) w =
    if f ∈ (w.evr r).waiters then
      ((setEv r { w.evr r with waiters := (w.evr r).waiters.erase f } w).1, .ok ())
    else (w, .error (.valueError "deque.remove(x): x not in deque")) := by
  rw [M.bind_run, getEv_run]
  dsimp only
  unfold dequeRemove
  by_cases hm : f ∈ (w.evr r).waiters
  · simp only [hm, ite_true, M.bind_run, rethrow_ok]; exact setEv_run _ _ _
  · simp only [hm, ite_false, M.bind_run, rethrow_error]

/-- `Event.wait` after `await fut` (`locks.py:212-216`): the `finally` removes `fut` from
`_waiters` (a `ValueError` if it is gone, changing nothing). -/
theorem evWaitResume_state (r : EvRef) (f : Nat) (exc : Option Exc) (w : World) :
    (evWaitResume r f exc w).1 =
      if f ∈ (w.evr r).waiters then
        (setEv r { w.evr r with waiters := (w.evr r).waiters.erase f } w).1
      else w := by
  unfold evWaitResume
  rw [finallyM_run, discard_run]
  have h : awaitResume f exc w = (w, (awaitResume f exc w).2) :=
    Prod.ext (awaitResume_state f exc w) rfl
  rw [h]
  rcases (awaitResume f exc w).2 with e | v <;>
    (dsimp only; rw [evFin_run]; by_cases hm : f ∈ (w.evr r).waiters <;> simp only [hm, ite_true, ite_false])

theorem evClear_run (r : EvRef) (w : World) :
    evClear r w = ((setEv r { w.evr r with value := false } w).1, .ok ()) := by
  unfold evClear; rw [M.bind_run, getEv_run]; exact setEv_run _ _ _

/-! ### The invariant -/

/-- While event `e` is set every waiter is done; every waiter is a future that exists. -/
def EvOK (w : World) (e : Nat) : Prop :=
  ((w.event e).value = true → ∀ f ∈ (w.event e).waiters, (w.fut f).st ≠ .pending) ∧
  ∀ f ∈ (w.event e).waiters, f < w.futs.length

def EvInv (nE : Nat) (w : World) : Prop := w.events.length = nE ∧ ∀ e < nE, EvOK w e

theorem EvOK.mono {w w' : World} {e : Nat} (h : EvOK w e) (he : w'.event e = w.event e)
    (hm : FutMono w w') : EvOK w' e := by
  refine ⟨fun hv f hf => ?_, fun f hf => ?_⟩
  · rw [he] at hv hf
    have hl := h.2 f hf
    have hp := h.1 hv f hf
    rw [(hm.2 f hl).2 hp]; exact hp
  · rw [he] at hf; exact Nat.lt_of_lt_of_le (h.2 f hf) hm.1

theorem EvInv.mono {nE : Nat} {w w' : World} (h : EvInv nE w) (he : w'.events = w.events)
    (hm : FutMono w w') : EvInv nE w' :=
  ⟨he ▸ h.1, fun e hl => (h.2 e hl).mono (by simp [World.event, he]) hm⟩

theorem FutsMono.futMono {w w' : World} (h : FutsMono w w') : FutMono w w' := by
  refine ⟨by rw [h.1]; exact Nat.le_refl _, fun f _ => ⟨(h.2 f).1, fun hp => ?_⟩⟩
  rcases (h.2 f).2 with e | ⟨p, _⟩
  · exact e
  · exact absurd p hp

theorem Robust.evInv (nE : Nat) : Robust (EvInv nE) :=
  fun _ _ h hm hp => h.mono hp.2.1 hm.futMono

theorem event_set (w : World) (e e' : Nat) (x : EvSt) (hl : e < w.events.length) :
    ({ w with events := w.events.set e x } : World).event e' = if e = e' then x else w.event e' := by
  show (w.events.set e x).getD e' default = _
  rw [getD_set]
  by_cases h : e = e'
  · subst h; simp [hl]
  · simp [h, World.event]

/-- Changing event `e`'s record keeps every other event's `EvOK`, and `e`'s if the new record
is `EvOK`. -/
theorem evInv_setE {nE : Nat} {w : World} (hi : EvInv nE w) {e : Nat} (he : e < nE) (x : EvSt)
    (W : World) (hW : W.events = w.events.set e x) (hm : FutMono w W)
    (hx : EvOK W e) : EvInv nE W := by
  have hl : e < w.events.length := hi.1 ▸ he
  have hev : ∀ e', W.event e' = if e = e' then x else w.event e' := by
    intro e'; show W.events.getD e' default = _
    rw [hW]; exact event_set w e e' x hl
  refine ⟨by rw [hW, List.length_set]; exact hi.1, fun e' he' => ?_⟩
  by_cases h : e = e'
  · subst h; exact hx
  · exact (hi.2 e' he').mono (by rw [hev, if_neg h]) hm

theorem evSet_inv {nE : Nat} {w : World} (hi : EvInv nE w) {e : Nat} (he : e < nE) :
    EvInv nE (evSet (.ev e) w).1 := by
  obtain ⟨_, h1, h2⟩ := evSet_spec (.ev e) w
  cases hv : (w.evr (.ev e)).value
  · obtain ⟨m, sp, d⟩ := h2 hv
    have hm : FutMono w (evSet (.ev e) w).1 := FutMono.pre.trans (futMono_same w _ rfl) m
    have hl : e < w.events.length := hi.1 ▸ he
    have hWe : (evSet (.ev e) w).1.event e = { w.event e with value := true } := by
      show (evSet (.ev e) w).1.events.getD e default = _
      rw [sp.2.1]
      show (w.events.set e _).getD e default = _
      rw [getD_set, if_pos ⟨rfl, hl⟩]; rfl
    have hrange := (hi.2 e he).2
    refine evInv_setE hi he { w.event e with value := true } _ sp.2.1 hm ⟨fun _ f hf => ?_, fun f hf => ?_⟩
    · rw [hWe] at hf; exact d f hf (hrange f hf)
    · rw [hWe] at hf; exact Nat.lt_of_lt_of_le (hrange f hf) hm.1
  · rw [h1 hv]; exact hi

theorem evClear_inv {nE : Nat} {w : World} (hi : EvInv nE w) {e : Nat} (he : e < nE) :
    EvInv nE (evClear (.ev e) w).1 := by
  rw [evClear_run]
  have hl : e < w.events.length := hi.1 ▸ he
  refine evInv_setE hi he { w.event e with value := false } _ rfl (futMono_same w _ rfl) ?_
  have hWe : ((setEv (.ev e) { w.evr (.ev e) with value := false } w).1).event e =
      { w.event e with value := false } := by
    show (w.events.set e _).getD e default = _
    rw [getD_set, if_pos ⟨rfl, hl⟩]; rfl
  refine ⟨fun hv => (by rw [hWe] at hv; cases hv), fun f hf => ?_⟩
  rw [hWe] at hf; exact (hi.2 e he).2 f hf

theorem evWait0_inv {nE : Nat} {w : World} (hi : EvInv nE w) {e : Nat} (he : e < nE) :
    EvInv nE (evWait0 (.ev e) w).1 := by
  rw [evWait0_run]
  split
  · exact hi
  · rename_i hv
    have hl : e < w.events.length := hi.1 ▸ he
    let W0 : World := { w with futs := w.futs ++ [{ owner := .ev (.ev e) }] }
    have hm : FutMono w W0 := (futMono_newFut (.ev (.ev e))).run w
    have hWe : ((setEv (.ev e) { w.evr (.ev e) with waiters := (w.evr (.ev e)).waiters ++ [w.futs.length] }
        W0).1).event e = { w.event e with waiters := (w.event e).waiters ++ [w.futs.length] } := by
      show (w.events.set e _).getD e default = _
      rw [getD_set, if_pos ⟨rfl, hl⟩]; rfl
    refine evInv_setE hi he _ _ rfl hm ⟨fun hv' => ?_, fun f hf => ?_⟩
    · rw [hWe] at hv'; exact absurd hv' hv
    · rw [hWe] at hf
      show f < (w.futs ++ _).length
      rw [List.length_append]
      rcases List.mem_append.1 hf with hf | hf
      · have := (hi.2 e he).2 f hf; simp; omega
      · simp at hf; subst hf; simp

theorem evWaitResume_inv {nE : Nat} {w : World} (hi : EvInv nE w) {e : Nat} (he : e < nE)
    (f : Nat) (exc : Option Exc) : EvInv nE (evWaitResume (.ev e) f exc w).1 := by
  rw [evWaitResume_state]
  split
  · have hl : e < w.events.length := hi.1 ▸ he
    have hWe : ((setEv (.ev e) { w.evr (.ev e) with waiters := (w.evr (.ev e)).waiters.erase f }
        w).1).event e = { w.event e with waiters := (w.event e).waiters.erase f } := by
      show (w.events.set e _).getD e default = _
      rw [getD_set, if_pos ⟨rfl, hl⟩]; rfl
    refine evInv_setE hi he _ _ rfl (futMono_same w _ rfl) ⟨fun hv g hg => ?_, fun g hg => ?_⟩
    · rw [hWe] at hv hg
      exact (hi.2 e he).1 hv g (List.mem_of_mem_erase hg)
    · rw [hWe] at hg; exact (hi.2 e he).2 g (List.mem_of_mem_erase hg)
  · exact hi

/-! ### The step lemma's hypotheses -/

def EvFrame (nE : Nat) : Frame → Prop
  | .start | .sleep0 | .finished => True
  | .evWait (.ev e) _ => e < nE
  | _ => False

theorem runR_evSet (T : Nat) (r : EvRef) : Guar (RunR T) (evSet r) := by
  unfold evSet; runR_tac T
theorem runR_evClear (T : Nat) (r : EvRef) : Guar (RunR T) (evClear r) := by
  unfold evClear; runR_tac T
theorem runR_evWait0 (T : Nat) (r : EvRef) : Guar (RunR T) (evWait0 r) := by
  unfold evWait0; runR_tac T
theorem runR_evWaitResume (T : Nat) (r : EvRef) (f : Nat) (exc : Option Exc) :
    Guar (RunR T) (evWaitResume r f exc) := by
  unfold evWaitResume; runR_tac T

theorem evOpOK (nE : Nat) : OpOK (EvInv nE) (EventOp nE) (EvFrame nE) := by
  intro T op w hA h hs hi
  cases op with
  | eSet e =>
    exact op_ret_good (evSet (.ev e)) (fun _ => .none) w ((runR_evSet T _).run w) h hs
      (evSet_inv hi hA)
  | eClear e =>
    exact op_ret_good (evClear (.ev e)) (fun _ => .none) w ((runR_evClear T _).run w) h hs
      (evClear_inv hi hA)
  | eIsSet e =>
    exact op_ret_good (getEv (.ev e)) (fun s => .bool s.value) w ((runR_getEv T _).run w) h hs
      (by rw [getEv_run]; exact hi)
  | eWait e =>
    have hR := (runR_evWait0 T (.ev e)).run w
    have hI := evWait0_inv hi hA
    show Good _ _ _ T ((evWait0 (.ev e) >>= fun r => match r with
      | none => pure (Susp.ret (.bool true))
      | some f => pure (Susp.wait f (.evWait (.ev e) f))) w)
    rw [M.bind_run]
    revert hR hI
    rw [evWait0_run]
    split
    · intro hR hI; exact ⟨hR.1 h, hs.same hR.2, hI, trivial⟩
    · intro hR hI
      dsimp only at hR hI ⊢
      have hf : ∀ X : EvSt, ((setEv (.ev e) X { w with futs := w.futs ++ [{ owner := .ev (.ev e) }] }).1).fut
          w.futs.length = { owner := .ev (.ev e) } := by
        intro X
        show (w.futs ++ _).getD _ default = _
        rw [fut_append, if_neg (Nat.lt_irrefl _), if_pos rfl]
      exact ⟨hR.1 h, hs.same hR.2, hI, hA, rfl, congrArg Fut.st (hf _), congrArg Fut.cbs (hf _)⟩
  | sleep0 => exact ⟨h, hs, hi, trivial⟩
  | cancel j =>
    exact bind_ret_good (taskCancel j) (fun b => .bool b) w
      (taskCancel_good (Robust.evInv nE) j h hs hi)
  | _ => exact absurd hA id

theorem evFrameOK (nE : Nat) : FrameOK (EvInv nE) (EventOp nE) (EvFrame nE) := by
  intro T fr exc w hF hne hexc hd h hs hi
  match fr, hF with
  | .start, _ => exact absurd rfl hne
  | .sleep0, _ =>
    cases exc
    · exact ⟨h, hs, hi, trivial⟩
    · exact ⟨h, hs, hi, trivial⟩
  | .finished, _ => exact ⟨h, hs, hi, trivial⟩
  | .evWait (.ev e) f, he =>
    exact op_ret_good (evWaitResume (.ev e) f exc) (fun _ => .bool true) w
      ((runR_evWaitResume T _ f exc).run w) h hs (evWaitResume_inv hi he f exc)

theorem init_evInv (progs : List (List Op)) (nE : Nat) :
    EvInv nE (initWorld progs 0 nE [] [] []) := by
  refine ⟨by simp [initWorld], fun e he => ?_⟩
  have : (initWorld progs 0 nE [] [] []).event e = {} := by
    show (List.replicate nE ({} : EvSt)).getD e default = _
    simp [List.getD_eq_getElem?_getD, he]
  refine ⟨fun hv => (by rw [this] at hv; cases hv), fun f hf => (by rw [this] at hf; cases hf)⟩

theorem setEv_ev_event (e : Nat) (X : EvSt) (W : World) (hl : e < W.events.length) :
    (setEv (.ev e) X W).1.event e = X := by
  show (W.events.set e X).getD e default = X
  rw [getD_set, if_pos ⟨rfl, hl⟩]

theorem eventNoLostWakeup_proven : EventNoLostWakeup := by
  intro progs nE w hp hr e he
  obtain ⟨_, _, hi⟩ := reach_pres (Robust.evInv nE) (evOpOK nE) (evFrameOK nE) trivial trivial
    trivial hp (init_evInv progs nE) hr
  have hok := hi.2 e he
  have hl : e < w.events.length := hi.1 ▸ he
  have hset : ∀ X : EvSt, ({ w with events := w.events.set e X } : World).event e = X := by
    intro X; rw [event_set w e e X hl, if_pos rfl]
  have hevr : w.evr (.ev e) = w.event e := rfl
  refine ⟨hok.1, ?_, ?_, ?_, ?_⟩
  · obtain ⟨h0, h1, h2⟩ := evSet_spec (.ev e) w
    refine ⟨h0, ?_⟩
    cases hv : (w.event e).value
    · obtain ⟨m, sp, d⟩ := h2 hv
      have hWe : (evSet (.ev e) w).1.event e = { w.event e with value := true } := by
        show (evSet (.ev e) w).1.events.getD e default = _
        rw [sp.2.1]; exact hset _
      rw [hWe]
      exact ⟨rfl, rfl, fun f hf => d f hf (hok.2 f hf)⟩
    · rw [h1 hv]; exact ⟨hv, rfl, hok.1 hv⟩
  · intro hv; rw [evWait0_run, if_pos (show (w.evr (.ev e)).value = true from hv)]
  · intro hv
    rw [evWait0_run, if_neg (by rw [hevr, hv]; decide)]
    refine ⟨rfl, ?_, ?_⟩
    · exact congrArg EvSt.waiters (setEv_ev_event e _ _ hl)
    · show ((w.futs ++ [({ owner := .ev (.ev e) } : Fut)]).getD w.futs.length default).st = _
      rw [fut_append, if_neg (Nat.lt_irrefl _), if_pos rfl]
  · have hc : (evClear (.ev e) w).1.event e = { w.event e with value := false } := by
      rw [evClear_run]; exact setEv_ev_event e _ w hl
    exact ⟨by rw [hc], by rw [hc]⟩

end PyLean.AsyncioLocks
