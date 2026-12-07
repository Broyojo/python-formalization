import PyLean.AsyncioLocks.Model

/-!
Run equations for the model's atomic actions, and list lemmas, used by every proof file.
-/

namespace PyLean.AsyncioLocks

def World.fut (w : World) (f : Nat) : Fut := w.futs.getD f default
def World.task (w : World) (t : Nat) : Task := w.tasks.getD t default
def World.lock (w : World) (l : Nat) : LockSt := w.locks.getD l default
def World.sem (w : World) (s : Nat) : SemSt := w.sems.getD s default

theorem getD_set {α} [Inhabited α] (l : List α) (i j : Nat) (a : α) :
    (l.set i a).getD j default = if i = j ∧ i < l.length then a else l.getD j default := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : i = j
  · subst h
    by_cases h2 : i < l.length
    · simp [h2]
    · simp [h2]
  · simp [h]

theorem getD_append_lt {α} (l m : List α) (j : Nat) (d : α) (h : j < l.length) :
    (l ++ m).getD j d = l.getD j d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_oob {α} (l : List α) (j : Nat) (d : α) (h : l.length ≤ j) : l.getD j d = d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

/-- A future index out of range reads as the default future, which is pending with no
callbacks. -/
theorem fut_oob (w : World) (f : Nat) (h : w.futs.length ≤ f) : w.fut f = default :=
  getD_oob _ _ _ h

theorem default_fut_st : (default : Fut).st = .pending := rfl
theorem default_fut_cbs : (default : Fut).cbs = [] := rfl

@[simp] theorem Fut.done_eq (x : Fut) : x.done = (x.st != .pending) := rfl

/-! ### Run equations -/

@[simp] theorem M.ite_run {α} (c : Prop) [Decidable c] (a b : M α) (w : World) :
    (if c then a else b) w = if c then a w else b w := by split <;> rfl

theorem read_run {α} (g : World → α) (w : World) : read g w = (w, .ok (g w)) := rfl
theorem modify_run (g : World → World) (w : World) : modify' g w = (g w, .ok ()) := rfl
theorem getFut_run (f : Nat) (w : World) : getFut f w = (w, .ok (w.fut f)) := rfl
theorem getT_run (t : Nat) (w : World) : getT t w = (w, .ok (w.task t)) := rfl
theorem getL_run (l : Nat) (w : World) : getL l w = (w, .ok (w.lock l)) := rfl
theorem getS_run (s : Nat) (w : World) : getS s w = (w, .ok (w.sem s)) := rfl
theorem capture_run {α} (m : M α) (w : World) : capture m w = ((m w).1, .ok (m w).2) := rfl
theorem tryCatch_run {α} (m : M α) (h : Exc → M α) (w : World) :
    (tryCatch m h : M α) w = match m w with
      | (w', .ok a) => (w', .ok a)
      | (w', .error e) => h e w' := rfl
theorem finallyM_run {α} (m : M α) (fin : M Unit) (w : World) :
    finallyM m fin w = match fin (m w).1 with
      | (w2, .ok ()) => (w2, (m w).2)
      | (w2, .error e) => (w2, .error e) := rfl
theorem rethrow_ok {α} (a : α) (w : World) : rethrow (.ok a) w = (w, .ok a) := rfl
theorem rethrow_error {α} (e : Exc) (w : World) : (rethrow (.error e) : M α) w = (w, .error e) := rfl

@[simp] theorem fut_upd (w : World) (X : List Fut) (f : Nat) :
    ({ w with futs := X } : World).fut f = X.getD f default := rfl
@[simp] theorem fut_upd2 (w : World) (X : List Fut) (r : List Handle) (f : Nat) :
    ({ w with futs := X, ready := r } : World).fut f = X.getD f default := rfl

theorem set_getD_self {α} [Inhabited α] (l : List α) (i : Nat) : l.set i (l.getD i default) = l := by
  by_cases h : i < l.length
  · apply List.ext_getElem (by simp)
    intro n h1 h2
    simp only [List.getElem_set]
    split
    · subst_vars; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
    · rfl
  · exact List.set_eq_of_length_le (Nat.le_of_not_lt h)

/-- `Future.set_result` on a pending future in range. -/
theorem futSetResult_run (f : Nat) (v : Val) (w : World) (hp : (w.fut f).st = .pending)
    (hl : f < w.futs.length) :
    futSetResult f v w =
      ({ w with futs := w.futs.set f { w.fut f with st := .result v, cbs := [] },
                ready := w.ready ++ (w.fut f).cbs.map (Handle.wakeup · f) }, .ok ()) := by
  simp only [futSetResult, getFut_run, M.bind_run, hp, bne_self_eq_false, Bool.false_eq_true,
    ite_false, M.pure_run, setFut, modify_run, scheduleCallbacks, fut_upd, getD_set, hl, and_self,
    ite_true, List.set_set]

/-- `Future.set_result` on a future that is not pending raises and changes nothing. -/
theorem futSetResult_done (f : Nat) (v : Val) (w : World) (hp : (w.fut f).st ≠ .pending) :
    futSetResult f v w = (w, .error (.invalidState "~state")) := by
  have : ((w.fut f).st != .pending) = true := by simpa using hp
  simp only [futSetResult, getFut_run, M.bind_run, this, ite_true, M.throw_run]

/-- `Future.cancel`. -/
theorem futCancel_run (f : Nat) (w : World) :
    futCancel f w =
      if (w.fut f).st = .pending then
        (if f < w.futs.length then
          { w with futs := w.futs.set f { w.fut f with st := .cancelled, cbs := [] },
                   ready := w.ready ++ (w.fut f).cbs.map (Handle.wakeup · f) }
         else w, .ok true)
      else (w, .ok false) := by
  by_cases hp : (w.fut f).st = .pending
  · by_cases hl : f < w.futs.length
    · simp only [futCancel, getFut_run, M.bind_run, hp, bne_self_eq_false, Bool.false_eq_true,
        ite_false, ite_true, M.pure_run, setFut, modify_run, scheduleCallbacks, fut_upd, getD_set, hl,
        and_self, List.set_set]
    · have hd : w.fut f = default := fut_oob w f (Nat.le_of_not_lt hl)
      have hs : ∀ x : Fut, w.futs.set f x = w.futs := fun x => List.set_eq_of_length_le (Nat.le_of_not_lt hl)
      simp only [futCancel, getFut_run, M.bind_run, hp, bne_self_eq_false, Bool.false_eq_true,
        ite_false, ite_true, M.pure_run, setFut, modify_run, scheduleCallbacks, fut_upd, hs, hl]
      have hc : (w.futs.getD f default).cbs = [] := by
        show (w.fut f).cbs = []; rw [hd]; rfl
      simp only [hc, List.map_nil, List.append_nil]
  · have : ((w.fut f).st != .pending) = true := by simpa using hp
    simp only [futCancel, getFut_run, M.bind_run, this, ite_true, M.pure_run, hp, ite_false]

theorem newFut_run (o : Owner) (w : World) :
    newFut o w = ({ w with futs := w.futs ++ [{ owner := o }] }, .ok w.futs.length) := rfl

end PyLean.AsyncioLocks

namespace PyLean.AsyncioLocks
theorem setT_run (t : Nat) (x : Task) (w : World) :
    setT t x w = ({ w with tasks := w.tasks.set t x }, .ok ()) := rfl
theorem setL_run (l : Nat) (x : LockSt) (w : World) :
    setL l x w = ({ w with locks := w.locks.set l x }, .ok ()) := rfl
theorem setS_run (s : Nat) (x : SemSt) (w : World) :
    setS s x w = ({ w with sems := w.sems.set s x }, .ok ()) := rfl
theorem schedule_run (h : Handle) (w : World) :
    schedule h w = ({ w with ready := w.ready ++ [h] }, .ok ()) := rfl
end PyLean.AsyncioLocks

namespace PyLean.AsyncioLocks
theorem discard_run {α} (m : M α) (w : World) :
    (discard m : M Unit) w = match m w with
      | (w', .ok _) => (w', .ok ())
      | (w', .error e) => (w', .error e) := by
  show (m >>= fun a => pure (Function.const _ () a)) w = _
  rw [M.bind_run]; rcases m w with ⟨w', r⟩; cases r <;> rfl

theorem awaitResume_state (f : Nat) (exc : Option Exc) (w : World) : (awaitResume f exc w).1 = w := by
  unfold awaitResume
  cases exc with
  | some e => rfl
  | none => simp only [M.bind_run, getFut_run]; cases (w.fut f).st <;> rfl

/-- `await fut` once `fut` has a result and nothing is thrown in. -/
theorem awaitResume_result (f : Nat) (v : Val) (w : World) (h : (w.fut f).st = .result v) :
    awaitResume f none w = (w, .ok v) := by
  simp only [awaitResume, M.bind_run, getFut_run, h]; rfl

/-- `await fut` raises `CancelledError` when it is thrown in, or when `fut` was cancelled. -/
theorem awaitResume_cancel (f : Nat) (exc : Option Exc) (w : World)
    (h : exc = some .cancelled ∨ (exc = none ∧ (w.fut f).st = .cancelled)) :
    awaitResume f exc w = (w, .error .cancelled) := by
  rcases h with rfl | ⟨rfl, h⟩
  · rfl
  · simp only [awaitResume, M.bind_run, getFut_run, h]; rfl

/-- With `exc` nothing or `CancelledError` and `fut` done, `await fut` either returns the result
or raises `CancelledError`. -/
theorem awaitResume_cases (f : Nat) (exc : Option Exc) (w : World)
    (hexc : exc = none ∨ exc = some .cancelled) (hd : (w.fut f).st ≠ .pending) :
    (exc = none ∧ ∃ v, (w.fut f).st = .result v ∧ awaitResume f exc w = (w, .ok v)) ∨
    (¬ (exc = none ∧ ∃ v, (w.fut f).st = .result v) ∧ awaitResume f exc w = (w, .error .cancelled)) := by
  rcases hexc with rfl | rfl
  · cases h : (w.fut f).st with
    | pending => exact absurd h hd
    | result v => exact .inl ⟨rfl, v, rfl, awaitResume_result f v w h⟩
    | cancelled => exact .inr ⟨by simp, awaitResume_cancel f none w (.inr ⟨rfl, h⟩)⟩
  · exact .inr ⟨by simp, awaitResume_cancel f _ w (.inl rfl)⟩
end PyLean.AsyncioLocks
