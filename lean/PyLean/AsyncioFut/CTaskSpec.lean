import PyLean.AsyncioFut.CTask

/-!
What the functions of the C `Task` do (`CTask.lean`), each statement over the function, so that wrong ones can be refuted (`CTaskWrong.lean`).
-/

namespace PyLean.AsyncioFut.CTask

open PyLean.AsyncioFut.CVal
open PyLean.AsyncioFut.Val (Status Ctx Exn Obj M pure_run bind_run)

section
variable {U R : Type} [DecidableEq U]

/-- `s` with other task fields; with another registered-task list is `{ s with tasks }`, and with another future part `s.to f`. -/
def St.tk (s : S U R) (t : Tk U) : S U R := { s with rest := { s.rest with tk := t } }

@[simp] theorem modTk_run (f : Tk U → Tk U) (s : S U R) : modTk f s = (St.tk s (f s.rest.tk), .ok ()) := rfl
@[simp] theorem setCurrent_run (c : Option (Option (Ob U))) (s : S U R) :
    setCurrent c s = ({ s with rest := { s.rest with current := c } }, .ok ()) := rfl

/-! ### The words of the statements -/

/-- The outcome `r` of a call `c` followed by `k`: the exception of `c` goes on; else `k` says what `r` is, for the state and the value that `c` gave. -/
def Then {α β : Type} (c : Res U (Ob U) (Cb U) (W U R) α) (r : Res U (Ob U) (Cb U) (W U R) β) (k : S U R → α → Prop) : Prop :=
  (∀ s e, c = (s, .error e) → r = (s, .error e)) ∧ ∀ s a, c = (s, .ok a) → k s a

theorem then_run {α β : Type} {m : T U R α} {f : α → T U R β} {s : S U R} {k : S U R → α → Prop} (h : ∀ s1 a, m s = (s1, .ok a) → k s1 a) :
    Then (m s) ((m >>= f) s) k :=
  ⟨fun s1 e he => by rw [bind_run, he], h⟩

/-- `loop.call_soon(step, context=ctx)` for a step that is given `exc`: its exception goes on, and nothing is done after it. -/
def Soon {α : Type} (P : Ops U R) (exc : Option Nat) (a : α) (s : S U R) (r : Res U (Ob U) (Cb U) (W U R) α) : Prop :=
  Then (P.callSoon s.fut.loop (.step P.me exc) none (context s) s) r fun s1 _ => r = (s1, .ok a)

/-- The reprs of the objects are made in order; then a new `RuntimeError` with the text of them is given to the next step. -/
def FailsSoon (P : Ops U R) (cls : String) : List (Option (Ob U)) → (List String → String) → S U R → Res U (Ob U) (Cb U) (W U R) (Option Bool) → Prop
  | [], text, s, r => Soon P (some s.exns.length) none { s with exns := s.exns ++ [{ cls, args := [.inl (text [])] }] } r
  | v :: vs, text, s, r => Then (P.reprV v s) r fun s1 t => FailsSoon P cls vs (fun ts => text (t :: ts)) s1 r

/-- The task waits for `v`; if a cancel is still to be delivered, `v.cancel(msg)` is called at once, and if that is true the cancel
is delivered: nothing is left for the next step. -/
def Waits (P : Ops U R) (v : Ob U) (s : S U R) (r : Res U (Ob U) (Cb U) (W U R) (Option Bool)) : Prop :=
  let s1 := St.tk s { s.rest.tk with futWaiter := some v }
  (s.rest.tk.mustCancel = false → r = (s1, .ok none)) ∧
  (s.rest.tk.mustCancel = true → Then (P.cancel v s.fut.cancelMsg s1) r fun s2 b =>
    r = (if b then St.tk s2 { s2.rest.tk with mustCancel := false } else s2, .ok none))

theorem callStepSoon_soon (P : Ops U R) (exc : Option Nat) (a : Option Bool) (s : S U R) :
    Soon P exc a s ((do callStepSoon P exc; return a : T U R (Option Bool)) s) := by
  have : callStepSoon P exc s = P.callSoon s.fut.loop (.step P.me exc) none (context s) s := by simp [callStepSoon, bind_run]
  refine ⟨fun s1 e h => ?_, fun s1 u h => ?_⟩
  · rw [bind_run, this, h]
  · rw [bind_run, this, h]; rfl

theorem failsSoon_nil (P : Ops U R) (cls text : String) (s : S U R) :
    FailsSoon P cls [] (fun _ => text) s (setErrorSoon P cls (pure text) s) := by
  exact callStepSoon_soon P (some s.exns.length) none { s with exns := s.exns ++ [{ cls, args := [.inl text] }] }

theorem setErrorSoon_bind {α : Type} (P : Ops U R) (cls : String) (m : T U R α) (f : α → T U R String) (s : S U R) :
    setErrorSoon P cls (m >>= f) s = match m s with
      | (s1, .ok a) => setErrorSoon P cls (f a) s1
      | (s1, .error e) => (s1, .error e) := by
  simp only [setErrorSoon, bind_run]
  rcases m s with ⟨s1, _ | a⟩ <;> rfl

theorem failsSoon_one (P : Ops U R) (cls : String) (text : String → String) (v : Option (Ob U)) (s : S U R) :
    FailsSoon P cls [v] (fun ts => text (ts.headD "")) s (setErrorSoon P cls (do let a ← P.reprV v; return text a) s) := by
  refine ⟨fun s1 e h => ?_, fun s1 t h => ?_⟩
  · rw [setErrorSoon_bind, h]
  · rw [setErrorSoon_bind, h]; exact failsSoon_nil P cls (text t) s1

theorem failsSoon_two (P : Ops U R) (cls : String) (text : String → String → String) (v w : Option (Ob U)) (s : S U R) :
    FailsSoon P cls [v, w] (fun ts => text (ts.headD "") (ts.getLastD "")) s
      (setErrorSoon P cls (do let a ← P.reprV v; let b ← P.reprV w; return text a b) s) := by
  refine ⟨fun s1 e h => ?_, fun s1 t h => ?_⟩
  · rw [setErrorSoon_bind, h]
  · rw [setErrorSoon_bind, h]
    refine ⟨fun s2 e h => ?_, fun s2 t2 h => ?_⟩
    · dsimp only; rw [setErrorSoon_bind, h]
    · dsimp only; rw [setErrorSoon_bind, h]; exact failsSoon_nil P cls (text t t2) s2

theorem waitFor_waits (P : Ops U R) (v : Ob U) (s : S U R) : Waits P v s (waitFor P v s) := by
  have key : waitFor P v s = if s.rest.tk.mustCancel then
      match P.cancel v s.fut.cancelMsg (St.tk s { s.rest.tk with futWaiter := some v }) with
      | (s2, .ok b) => (if b then St.tk s2 { s2.rest.tk with mustCancel := false } else s2, .ok none)
      | (s2, .error e) => (s2, .error e)
    else (St.tk s { s.rest.tk with futWaiter := some v }, .ok none) := by
    unfold waitFor
    rw [bind_run, modTk_run]
    dsimp only
    rw [bind_run, get_run]
    dsimp only [St.tk]
    cases s.rest.tk.mustCancel
    · rfl
    · simp only [ite_true]
      rw [bind_run]
      rcases P.cancel v s.fut.cancelMsg _ with ⟨s2, _ | b⟩
      · rfl
      · cases b <;> rfl
  rw [key]
  refine ⟨fun h => ?_, fun h => ⟨fun s1 e he => ?_, fun s1 b hb => ?_⟩⟩
  · rw [if_neg (by rw [h]; decide)]
  · rw [if_pos h, he]
  · rw [if_pos h, hb]

/-! ### `cancel`, `uncancel` -/

/-- **`cancel(msg)`**: a done task gives `False` and only its `_log_traceback` is reset. Else the count goes up by one. If the task waits for something,
`cancel(msg)` of that is called, whose exception goes on, and if it is true that is all. Else the next step will throw: `_must_cancel` is set and
the message is stored, in place of an earlier one. -/
def CancelOf (F : Ops U R → Option (String ⊕ Nat) → S U R → Res U (Ob U) (Cb U) (W U R) Bool) : Prop :=
  ∀ (P : Ops U R) (msg : Option (String ⊕ Nat)) (s : S U R),
    let quiet := s.to { s.fut with logTb := false }
    let counted := St.tk quiet { s.rest.tk with cancels := s.rest.tk.cancels + 1 }
    let later (s : S U R) := St.tk (s.to { s.fut with cancelMsg := msg }) { s.rest.tk with mustCancel := true }
    (s.fut.state ≠ .pending → F P msg s = (quiet, .ok false)) ∧
    (s.fut.state = .pending →
      (s.rest.tk.futWaiter = none → F P msg s = (later counted, .ok true)) ∧
      ∀ v, s.rest.tk.futWaiter = some v → Then (P.cancel v msg counted) (F P msg s) fun s1 b =>
        F P msg s = (if b then s1 else later s1, .ok true))

theorem cancel_spec : CancelOf (U := U) (R := R) cancel := by
  intro P msg ⟨⟨loop, cb0, cbs, exc, etb, res, stb, cm, state, ltb, blk, ce, task, awb, aws⟩, exns, cur, tasks, ⟨⟨coro, ctx, name, fw, mc, ld, n⟩, others, l, c, k, ct, rest⟩⟩
  refine ⟨fun h => ?_, fun h => ⟨fun hw => ?_, fun v hw => ?_⟩⟩
  · dsimp only at h
    unfold cancel
    rw [bind_run, modFut_run]; dsimp only
    rw [bind_run, get_run]; dsimp only [St.to]
    rw [if_pos h]; rfl
  · dsimp only at h hw; subst h hw; rfl
  · dsimp only at h hw; subst h hw
    dsimp only [St.to, St.tk]
    refine ⟨fun s1 e he => ?_, fun s1 b hb => ?_⟩
    · unfold cancel
      rw [bind_run, modFut_run]; dsimp only
      rw [bind_run, get_run]; dsimp only [St.to]
      rw [if_neg (by decide), bind_run, modTk_run]; dsimp only [St.tk]
      rw [bind_run, get_run]; dsimp only
      rw [bind_run, he]
    · unfold cancel
      rw [bind_run, modFut_run]; dsimp only
      rw [bind_run, get_run]; dsimp only [St.to]
      rw [if_neg (by decide), bind_run, modTk_run]; dsimp only [St.tk]
      rw [bind_run, get_run]; dsimp only
      rw [bind_run, hb]
      cases b <;> rfl

/-- **`uncancel()` and `cancelling()`**: a positive count goes down by one, and at zero a cancel that was not delivered yet is dropped; a count of
zero stays, and `_must_cancel` too. The result is the count. -/
def UncancelOf (un cancelling : S U R → Res U (Ob U) (Cb U) (W U R) Int) : Prop :=
  ∀ s : S U R, let t := s.rest.tk
    cancelling s = (s, .ok t.cancels) ∧
    (t.cancels ≤ 0 → un s = (s, .ok t.cancels)) ∧
    (t.cancels > 1 → un s = (St.tk s { t with cancels := t.cancels - 1 }, .ok (t.cancels - 1))) ∧
    (t.cancels = 1 → un s = (St.tk s { t with cancels := 0, mustCancel := false }, .ok 0))

theorem uncancel_spec : UncancelOf (U := U) (R := R) uncancel cancelling := by
  intro s
  refine ⟨rfl, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have : ¬ s.rest.tk.cancels > 0 := by omega
    simp only [uncancel, bind_run, get_run, this, ite_false, pure_run]
  · have h1 : s.rest.tk.cancels > 0 := by omega
    have h2 : ¬ s.rest.tk.cancels - 1 = 0 := by omega
    simp only [uncancel, bind_run, get_run, h1, ite_true, modTk_run, St.tk, h2, ite_false, pure_run]
  · simp [uncancel, bind_run, h, St.tk]

/-! ### What the coroutine gives -/

/-- **`task_set_error_soon`** for any class and text, **`task_call_step_soon`** and **`gen_status_from_result`**. -/
def ErrorSoonOf (F : Ops U R → String → T U R String → S U R → Res U (Ob U) (Cb U) (W U R) (Option Bool))
    (soon : Ops U R → Option Nat → S U R → Res U (Ob U) (Cb U) (W U R) Unit) (status : Ops U R → Res U (Ob U) (Cb U) (W U R) (Option (Ob U)) → S U R × Sent U) : Prop :=
  ∀ (P : Ops U R) (s : S U R),
    (∀ cls text, Then (text s) (F P cls text s) fun s1 t =>
      Soon P (some s1.exns.length) none { s1 with exns := s1.exns ++ [{ cls, args := [.inl t] }] } (F P cls text s)) ∧
    (∀ exc, Soon P exc () s (soon P exc s)) ∧
    (∀ v, status P (s, .ok v) = (s, .next v)) ∧
    ∀ e x, s.exns[e]? = some x → status P (s, .error e) = (s, if x.isStop then .ret (P.stopValue x) else .err e)

theorem errorSoon_spec : ErrorSoonOf (U := U) (R := R) setErrorSoon callStepSoon genStatus := by
  intro P s
  refine ⟨fun cls text => ⟨fun s1 e h => ?_, fun s1 t h => ?_⟩, fun exc => ⟨fun s1 e h => ?_, fun s1 u h => ?_⟩, fun v => rfl, fun e x h => ?_⟩
  · simp [setErrorSoon, bind_run, h]
  · have : setErrorSoon P cls text s = setErrorSoon P cls (pure t) s1 := by simp only [setErrorSoon, bind_run, h, pure_run]
    rw [this]; exact failsSoon_nil P cls t s1
  · simp [callStepSoon, bind_run, h]
  · simp [callStepSoon, bind_run, h]
  · cases hs : x.isStop <;> simp [genStatus, exnOf, h, hs]

/-- **`task_step_handle_result_impl`**, for each kind of value that the coroutine gives. -/
def HandleOf (F : Ops U R → Option (Ob U) → S U R → Res U (Ob U) (Cb U) (W U R) (Option Bool)) : Prop :=
  ∀ (P : Ops U R) (s : S U R),
    let task : Option (Ob U) := some (.fut P.me)
    let different (ts : List String) := "Task " ++ ts.headD "" ++ " got Future " ++ ts.getLastD "" ++ " attached to a different loop"
    let instead (ts : List String) := "yield was used instead of yield from in task " ++ ts.headD "" ++ " with " ++ ts.getLastD ""
    -- `None`: another step
    Soon P none none s (F P none s) ∧
    -- the task itself
    FailsSoon P "RuntimeError" [task] (fun ts => "Task cannot await on itself: " ++ ts.headD "") s (F P (some (.fut P.me)) s) ∧
    -- an exact future or task: its fields are read; no method of it is called but `cancel`
    (∀ i, i ≠ P.me → P.exact i = true → let r := F P (some (.fut i)) s
      let o := s.rest.others i
      (o.loop ≠ s.fut.loop → FailsSoon P "RuntimeError" [task, some (.fut i)] different s r) ∧
      (o.loop = s.fut.loop → o.blocking = false → FailsSoon P "RuntimeError" [task, some (.fut i)] instead s r) ∧
      (o.loop = s.fut.loop → o.blocking = true →
        Then (onOther i (awaitedAdd (fun j => onOther i (P.hash j)) P.me) s) r fun s1 _ =>
        let s2 := (onOther i (modFut fun f => { f with blocking := false }) s1).1
        Then (onOther i (addCallback (P.out i) (.wakeup P.me) (context s2)) s2) r fun s3 _ => Waits P (.fut i) s3 r)) ∧
    -- anything else, by its attributes
    ∀ v, (match v with | .fut i => i ≠ P.me ∧ P.exact i = false | .other _ => True) → let r := F P (some v) s
      Then (P.blockingAttr v s) r fun s1 blocking =>
        (∀ o, blocking = some o → Then (P.truth o s1) r fun s2 b => Then (futureLoop P v s2) r fun s3 l =>
          (l ≠ s3.fut.loop → FailsSoon P "RuntimeError" [task, some v] different s3 r) ∧
          (l = s3.fut.loop → b = false → FailsSoon P "RuntimeError" [task, some v] instead s3 r) ∧
          (l = s3.fut.loop → b = true →
            let added := match v with
              | .fut i => on P i (awaitedAdd (fun j => on P i (P.hash j)) P.me) s3
              | .other _ => (s3, .ok ())
            Then added r fun s4 _ => Then (P.clearBlocking v s4) r fun s5 _ =>
            Then (P.addDone v (.wakeup P.me) (context s5) s5) r fun s6 _ => Waits P v s6 r)) ∧
        (blocking = none → Then (P.isGen v s1) r fun s2 gen =>
          (gen = true → FailsSoon P "RuntimeError" [task, some v]
            (fun ts => "yield was used instead of yield from for generator in task " ++ ts.headD "" ++ " with " ++ ts.getLastD "") s2 r) ∧
          (gen = false → FailsSoon P "RuntimeError" [some v] (fun ts => "Task got bad yield: " ++ ts.headD "") s2 r))

theorem duck_spec (P : Ops U R) (v : Ob U) (s : S U R) : let r := handleDuck P v s; let task : Option (Ob U) := some (.fut P.me)
    let different (ts : List String) := "Task " ++ ts.headD "" ++ " got Future " ++ ts.getLastD "" ++ " attached to a different loop"
    let instead (ts : List String) := "yield was used instead of yield from in task " ++ ts.headD "" ++ " with " ++ ts.getLastD "";
      Then (P.blockingAttr v s) r fun s1 blocking =>
        (∀ o, blocking = some o → Then (P.truth o s1) r fun s2 b => Then (futureLoop P v s2) r fun s3 l =>
          (l ≠ s3.fut.loop → FailsSoon P "RuntimeError" [task, some v] different s3 r) ∧
          (l = s3.fut.loop → b = false → FailsSoon P "RuntimeError" [task, some v] instead s3 r) ∧
          (l = s3.fut.loop → b = true →
            let added := match v with
              | .fut i => on P i (awaitedAdd (fun j => on P i (P.hash j)) P.me) s3
              | .other _ => (s3, .ok ())
            Then added r fun s4 _ => Then (P.clearBlocking v s4) r fun s5 _ =>
            Then (P.addDone v (.wakeup P.me) (context s5) s5) r fun s6 _ => Waits P v s6 r)) ∧
        (blocking = none → Then (P.isGen v s1) r fun s2 gen =>
          (gen = true → FailsSoon P "RuntimeError" [task, some v]
            (fun ts => "yield was used instead of yield from for generator in task " ++ ts.headD "" ++ " with " ++ ts.getLastD "") s2 r) ∧
          (gen = false → FailsSoon P "RuntimeError" [some v] (fun ts => "Task got bad yield: " ++ ts.headD "") s2 r)) := by
  dsimp only
  refine ⟨fun s1 e h => by simp only [handleDuck, bind_run, h], fun s1 blocking h1 => ⟨fun o ho => ?_, fun ho => ?_⟩⟩
  · subst ho
    refine ⟨fun s2 e h => by simp only [handleDuck, bind_run, h1, h], fun s2 b h2 => ⟨fun s3 e h => by simp only [handleDuck, bind_run, h1, h2, h],
      fun s3 l h3 => ⟨fun hl => ?_, fun hl hb => ?_, fun hl hb => ?_⟩⟩⟩
    · have : handleDuck P v s = differentLoop P v s3 := by simp only [handleDuck, bind_run, h1, h2, h3, get_run, hl, ne_eq, not_false_eq_true, ite_true]
      rw [this]
      exact failsSoon_two P "RuntimeError" (fun a b => "Task " ++ a ++ " got Future " ++ b ++ " attached to a different loop") _ _ s3
    · subst hb
      have : handleDuck P v s = yieldInstead P v s3 := by
        simp only [handleDuck, bind_run, h1, h2, h3, get_run, hl, ne_eq, not_true_eq_false, ite_false, Bool.not_false, ite_true]
      rw [this]
      exact failsSoon_two P "RuntimeError" (fun a b => "yield was used instead of yield from in task " ++ a ++ " with " ++ b) _ _ s3
    · subst hb
      cases v with
      | other u =>
        refine ⟨fun s4 e h => by simp at h, fun s4 _ h4 => ?_⟩
        simp only [Prod.mk.injEq, and_true] at h4
        subst h4
        refine ⟨fun s5 e h => ?_, fun s5 _ h5 => ⟨fun s6 e h => ?_, fun s6 _ h6 => ?_⟩⟩
        · simp only [handleDuck, bind_run, h1, h2, h3, get_run, hl, ne_eq, not_true_eq_false, ite_false, Bool.not_true, Bool.false_eq_true, pure_run, h]
        · simp only [handleDuck, bind_run, h1, h2, h3, get_run, hl, ne_eq, not_true_eq_false, ite_false, Bool.not_true, Bool.false_eq_true, pure_run, h5, h]
        · have : handleDuck P (.other u) s = waitFor P (.other u) s6 := by
            simp only [handleDuck, bind_run, h1, h2, h3, get_run, hl, ne_eq, not_true_eq_false, ite_false, Bool.not_true, Bool.false_eq_true, pure_run, h5, h6]
          rw [this]; exact waitFor_waits P _ s6
      | fut i =>
        refine ⟨fun s4 e h => ?_, fun s4 _ h4 => ⟨fun s5 e h => ?_, fun s5 _ h5 => ⟨fun s6 e h => ?_, fun s6 _ h6 => ?_⟩⟩⟩
        · simp only [handleDuck, bind_run, h1, h2, h3, get_run, hl, ne_eq, not_true_eq_false, ite_false, Bool.not_true, Bool.false_eq_true, h]
        · simp only [handleDuck, bind_run, h1, h2, h3, get_run, hl, ne_eq, not_true_eq_false, ite_false, Bool.not_true, Bool.false_eq_true, h4, h]
        · simp only [handleDuck, bind_run, h1, h2, h3, get_run, hl, ne_eq, not_true_eq_false, ite_false, Bool.not_true, Bool.false_eq_true, h4, h5, h]
        · have : handleDuck P (.fut i) s = waitFor P (.fut i) s6 := by
            simp only [handleDuck, bind_run, h1, h2, h3, get_run, hl, ne_eq, not_true_eq_false, ite_false, Bool.not_true, Bool.false_eq_true, h4, h5, h6]
          rw [this]; exact waitFor_waits P _ s6
  · subst ho
    refine ⟨fun s2 e h => by simp only [handleDuck, bind_run, h1, h], fun s2 gen h2 => ⟨fun hg => ?_, fun hg => ?_⟩⟩
    · subst hg
      have := failsSoon_two P "RuntimeError" (fun a b => "yield was used instead of yield from for generator in task " ++ a ++ " with " ++ b)
        (some (.fut P.me)) (some v) s2
      simp only [handleDuck, bind_run, h1, h2, ite_true]
      exact this
    · subst hg
      have := failsSoon_one P "RuntimeError" (fun a => "Task got bad yield: " ++ a) (some v) s2
      simp only [handleDuck, bind_run, h1, h2, ite_false, Bool.false_eq_true]
      exact this

theorem handle_spec : HandleOf (U := U) (R := R) handleResult := by
  intro P s
  refine ⟨callStepSoon_soon P none none s, ?_, fun i hi hx => ⟨fun hl => ?_, fun hl hb => ?_, fun hl hb => ?_⟩, fun v hv => ?_⟩
  · have := failsSoon_one P "RuntimeError" (fun a => "Task cannot await on itself: " ++ a) (some (.fut P.me)) s
    simp only [handleResult, ite_true]
    exact this
  · have : handleResult P (some (.fut i)) s = differentLoop P (.fut i) s := by
      simp only [handleResult, hi, ite_false, hx, ite_true, bind_run, get_run, hl, ne_eq, not_false_eq_true]
    rw [this]
    exact failsSoon_two P "RuntimeError" (fun a b => "Task " ++ a ++ " got Future " ++ b ++ " attached to a different loop") _ _ s
  · have : handleResult P (some (.fut i)) s = yieldInstead P (.fut i) s := by
      simp only [handleResult, hi, ite_false, hx, ite_true, bind_run, get_run, hl, ne_eq, not_true_eq_false, hb, Bool.not_false]
    rw [this]
    exact failsSoon_two P "RuntimeError" (fun a b => "yield was used instead of yield from in task " ++ a ++ " with " ++ b) _ _ s
  · refine ⟨fun s1 e h => ?_, fun s1 _ h1 => ⟨fun s3 e h => ?_, fun s3 _ h3 => ?_⟩⟩
    · simp only [handleResult, hi, ite_false, hx, ite_true, bind_run, get_run, hl, ne_eq, not_true_eq_false, hb, Bool.not_true, Bool.false_eq_true, h]
    · simp only [handleResult, hi, ite_false, hx, ite_true, bind_run, get_run, hl, ne_eq, not_true_eq_false, hb, Bool.not_true, Bool.false_eq_true, h1]
      rw [show onOther i (modFut fun f => { f with blocking := false }) s1 = ((onOther i (modFut fun f => { f with blocking := false }) s1).1, .ok ()) from rfl]
      simp only [h]
    · have : handleResult P (some (.fut i)) s = waitFor P (.fut i) s3 := by
        simp only [handleResult, hi, ite_false, hx, ite_true, bind_run, get_run, hl, ne_eq, not_true_eq_false, hb, Bool.not_true, Bool.false_eq_true, h1]
        rw [show onOther i (modFut fun f => { f with blocking := false }) s1 = ((onOther i (modFut fun f => { f with blocking := false }) s1).1, .ok ()) from rfl]
        simp only [h3]
      rw [this]; exact waitFor_waits P _ s3
  · cases v with
    | other u => exact duck_spec P (.other u) s
    | fut i =>
      have : handleResult P (some (.fut i)) s = handleDuck P (.fut i) s := by simp only [handleResult, hv.1, ite_false, hv.2, Bool.false_eq_true]
      rw [this]; exact duck_spec P (.fut i) s

end

end PyLean.AsyncioFut.CTask
