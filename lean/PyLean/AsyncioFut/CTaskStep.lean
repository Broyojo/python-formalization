import PyLean.AsyncioFut.CTaskSpec

/-!
What a step of the C `Task` does, around the coroutine and after it; the start of a task.
-/

namespace PyLean.AsyncioFut.CTask

open PyLean.AsyncioFut.CVal
open PyLean.AsyncioFut.Val (Status Ctx Exn Obj M pure_run bind_run)

section
variable {U R : Type} [DecidableEq U]

/-- The texts are made in order, and an exception of one goes on; then a new exception with the text of them is raised. -/
def Raises {α : Type} (cls : String) : List (T U R String) → (List String → String) → S U R → Res U (Ob U) (Cb U) (W U R) α → Prop
  | [], text, s, r => r = ({ s with exns := s.exns ++ [{ cls, args := [.inl (text [])] }] }, .error s.exns.length)
  | v :: vs, text, s, r => Then (v s) r fun s1 t => Raises cls vs (fun ts => text (t :: ts)) s1 r

theorem nn {p : Prop} (h : p) : ¬¬p := fun f => f h

theorem raises_one {α : Type} (cls : String) (v : T U R String) (text : String → String) (s : S U R) :
    Raises cls [v] (fun ts => text (ts.headD "")) s ((do let a ← v; raiseNew cls (text a) : T U R α) s) := by
  refine ⟨fun s1 e h => ?_, fun s1 t h => ?_⟩
  · rw [bind_run, h]
  · rw [bind_run, h]; rfl

theorem raises_two {α : Type} (cls : String) (v w : T U R String) (text : String → String → String) (s : S U R) :
    Raises cls [v, w] (fun ts => text (ts.headD "") (ts.getLastD "")) s ((do let a ← v; let b ← w; raiseNew cls (text a b) : T U R α) s) := by
  refine ⟨fun s1 e h => ?_, fun s1 t h => ⟨fun s2 e h2 => ?_, fun s2 t2 h2 => ?_⟩⟩
  · rw [bind_run, h]
  · rw [bind_run, h]; dsimp only; rw [bind_run, h2]
  · rw [bind_run, h]; dsimp only; rw [bind_run, h2]; rfl

/-! ### The current task -/

/-- **`enter_task`, `leave_task`, `swap_current_task`** for this task: each is refused unless the loop of the task is the running one; the first is
refused if a task (or `None`) is current, the second unless this task itself is; no refusal changes the current task. -/
def CurrentOf (enter leave : Ops U R → S U R → Res U (Ob U) (Cb U) (W U R) Unit)
    (swap : Ops U R → Option (Ob U) → S U R → Res U (Ob U) (Cb U) (W U R) (Option (Ob U))) : Prop :=
  ∀ (P : Ops U R) (s : S U R),
    let me := P.reprV (some (.fut P.me))
    let set (c : Option (Option (Ob U))) : S U R := { s with rest := { s.rest with current := c } }
    let off {α : Type} (r : Res U (Ob U) (Cb U) (W U R) α) := Raises "RuntimeError" [P.reprV (s.fut.loop.map .other)]
      (fun ts => "loop " ++ ts.headD "" ++ " is not the running loop") s r
    (s.rest.loop ≠ s.fut.loop → off (enter P s) ∧ off (leave P s) ∧ ∀ t, off (swap P t s)) ∧
    (s.rest.loop = s.fut.loop →
      (s.rest.current = none → enter P s = (set (some (some (.fut P.me))), .ok ())) ∧
      (∀ c, s.rest.current = some c → Raises "RuntimeError" [me, P.reprV c]
        (fun ts => "Cannot enter into task " ++ ts.headD "" ++ " while another task " ++ ts.getLastD "" ++ " is being executed.") s (enter P s)) ∧
      (s.rest.current = some (some (.fut P.me)) → leave P s = (set none, .ok ())) ∧
      (s.rest.current ≠ some (some (.fut P.me)) → Raises "RuntimeError" [me, P.reprV (s.rest.current.getD none)]
        (fun ts => "Invalid attempt to leave task " ++ ts.headD "" ++ " while task " ++ ts.getLastD "" ++ " is entered.") s (leave P s)) ∧
      ∀ t, swap P t s = (set (t.map some), .ok (s.rest.current.getD none)))

theorem current_spec : CurrentOf (U := U) (R := R) enter leave swapCurrent := by
  intro P s
  have off : ∀ {α : Type}, Raises "RuntimeError" [P.reprV (s.fut.loop.map .other)]
      (fun ts => "loop " ++ ts.headD "" ++ " is not the running loop") s (notRunning (α := α) P s.fut.loop s) := fun {α} =>
    raises_one (α := α) "RuntimeError" (P.reprV (s.fut.loop.map .other)) (fun a => "loop " ++ a ++ " is not the running loop") s
  refine ⟨fun h => ⟨?_, ?_, fun t => ?_⟩, fun h => ⟨fun hc => ?_, fun c hc => ?_, fun hc => ?_, fun hc => ?_, fun t => ?_⟩⟩
  · unfold enter; rw [bind_run, get_run]; dsimp only; rw [if_pos h]; exact off
  · unfold leave; rw [bind_run, get_run]; dsimp only; rw [if_pos h]; exact off
  · unfold swapCurrent; rw [bind_run, get_run]; dsimp only; rw [if_pos h]; exact off
  · unfold enter; rw [bind_run, get_run]; dsimp only; rw [if_neg (nn h), hc]; rfl
  · unfold enter; rw [bind_run, get_run]; dsimp only; rw [if_neg (nn h), hc]
    exact raises_two "RuntimeError" _ _ (fun a b => "Cannot enter into task " ++ a ++ " while another task " ++ b ++ " is being executed.") s
  · unfold leave; rw [bind_run, get_run]; dsimp only; rw [if_neg (nn h), if_neg (nn hc)]; rfl
  · unfold leave; rw [bind_run, get_run]; dsimp only; rw [if_neg (nn h), if_pos hc]
    exact raises_two "RuntimeError" _ _ (fun a b => "Invalid attempt to leave task " ++ a ++ " while task " ++ b ++ " is entered.") s
  · unfold swapCurrent; rw [bind_run, get_run]; dsimp only; rw [if_neg (nn h)]; rfl

/-! ### The end of a task -/

/-- **`future_cancel` and `future_set_exception`** for the task. A done task: `False` with only `_log_traceback` reset; or `InvalidStateError`.
Else the state, the message or the exception, and the traceback are stored, and after that the callbacks are scheduled (`schedule`, which takes the
task out of the register first): its exception goes on, and the task stays done. -/
def EndsOf (F : Ops U R → Option (String ⊕ Nat) → S U R → Res U (Ob U) (Cb U) (W U R) Bool)
    (G : Ops U R → Nat → S U R → Res U (Ob U) (Cb U) (W U R) Unit) : Prop :=
  ∀ (P : Ops U R) (s : S U R),
    (∀ msg, (s.fut.state ≠ .pending → F P msg s = (s.to { s.fut with logTb := false }, .ok false)) ∧
      (s.fut.state = .pending →
        Then (schedule (P.out P.me) (s.to { s.fut with state := .cancelled, cancelMsg := msg, logTb := false })) (F P msg s) fun s1 _ => F P msg s = (s1, .ok true))) ∧
    ∀ e, (s.fut.state ≠ .pending → Raises "InvalidStateError" [] (fun _ => "invalid state") s (G P e s)) ∧
      (s.fut.state = .pending → G P e s = finish (P.out P.me) (.exn e) s)

theorem ends_spec : EndsOf (U := U) (R := R) futureCancel futureSetException := by
  intro P s
  refine ⟨fun msg => ⟨fun h => ?_, fun h => ⟨fun s1 e he => ?_, fun s1 u hu => ?_⟩⟩, fun e => ⟨fun h => ?_, fun h => ?_⟩⟩
  · unfold futureCancel; rw [bind_run, modFut_run]; dsimp only; rw [bind_run, get_run]; dsimp only [St.to]; rw [if_pos h]; rfl
  · unfold futureCancel; rw [bind_run, modFut_run]; dsimp only; rw [bind_run, get_run]; dsimp only [St.to]; rw [if_neg (nn h)]
    rw [bind_run, modFut_run]; dsimp only [St.to] at he ⊢; rw [bind_run, he]
  · unfold futureCancel; rw [bind_run, modFut_run]; dsimp only; rw [bind_run, get_run]; dsimp only [St.to]; rw [if_neg (nn h)]
    rw [bind_run, modFut_run]; dsimp only [St.to] at hu ⊢; rw [bind_run, hu]; rfl
  · unfold futureSetException; rw [bind_run, get_run]; dsimp only; rw [if_pos h]; rfl
  · unfold futureSetException; rw [bind_run, get_run]; dsimp only; rw [if_neg (nn h)]

/-! ### One step -/

/-- What the step does with the answer of the coroutine, in the state that the coroutine left. -/
def Answered (P : Ops U R) (out : S U R × Sent U) (r : Res U (Ob U) (Cb U) (W U R) (Option Bool)) : Prop :=
  ∀ s : S U R,
    -- a value: `task_step_handle_result_impl`
    (∀ v, out = (s, .next v) → r = handleResult P v s) ∧
    -- it returned: the result, unless a cancel came while it ran; then the task is cancelled with the stored message
    (∀ v, out = (s, .ret v) →
      (s.rest.tk.mustCancel = false → Then (setResult (P.out P.me) v s) r fun s1 _ => r = (s1, .ok none)) ∧
      (s.rest.tk.mustCancel = true → Then (futureCancel P s.fut.cancelMsg (St.tk s { s.rest.tk with mustCancel := false })) r fun s1 _ => r = (s1, .ok none))) ∧
    -- it raised
    ∀ e, out = (s, .err e) →
      (isCancelled (exnOf s e) = true →
        Then (futureCancel P none (s.to { s.fut with cancelledExc := some e })) r fun s1 b => r = (s1, .ok (some b))) ∧
      (isCancelled (exnOf s e) = false → Then (futureSetException P e s) r fun s1 _ =>
        r = (s1, if isExit (exnOf s1 e) then .error e else .ok none))

/-- The coroutine gets `exc` (or `None`) in the state `s`, in which `_fut_waiter` is reset first. -/
def Resumed (P : Ops U R) (exc : Option Nat) (s : S U R) (r : Res U (Ob U) (Cb U) (W U R) (Option Bool)) : Prop :=
  let s1 := St.tk s { s.rest.tk with futWaiter := none }
  (s.rest.tk.coro = none → Raises "RuntimeError" [] (fun _ => "uninitialized Task object") s1 r) ∧
  ∀ coro, s.rest.tk.coro = some coro →
    (exc = none → Answered P (P.send coro s1) r) ∧ ∀ e, exc = some e → Answered P (genStatus P (P.throw coro e s1)) r

/-- **`task_step_impl`**. A done task: `InvalidStateError`. A cancel to be delivered: the coroutine gets a `CancelledError`, the one that was
to be thrown if it is one, else a new one with the stored message, and the flag is reset. -/
def StepImplOf (F : Ops U R → Option Nat → S U R → Res U (Ob U) (Cb U) (W U R) (Option Bool)) : Prop :=
  ∀ (P : Ops U R) (exc : Option Nat) (s : S U R), let r := F P exc s
    let given (s : S U R) := St.tk s { s.rest.tk with mustCancel := false }
    (s.fut.state ≠ .pending → Raises "InvalidStateError" [P.reprV (some (.fut P.me)), match exc with | some e => P.reprE e | none => P.reprV none]
      (fun ts => "__step(): already done: " ++ ts.headD "" ++ " " ++ ts.getLastD "") s r) ∧
    (s.fut.state = .pending →
      (s.rest.tk.mustCancel = false → Resumed P exc s r) ∧
      (s.rest.tk.mustCancel = true →
        (∀ e, exc = some e → isCancelled (exnOf s e) = true → Resumed P exc (given s) r) ∧
        ((∀ e, exc = some e → isCancelled (exnOf s e) = false) → Then ((makeCancelled : T U R Nat) s) r fun s1 e => Resumed P (some e) (given s1) r)))

theorem answered (P : Ops U R) (out : S U R × Sent U) : Answered P out (afterStep P out.2 out.1) := by
  intro s
  refine ⟨fun v h => ?_, fun v h => ⟨fun hm => ?_, fun hm => ?_⟩, fun e h => ⟨fun hc => ?_, fun hc => ?_⟩⟩ <;> subst h
  · rfl
  · unfold afterStep; dsimp only; rw [bind_run, get_run]; dsimp only; rw [if_neg (by rw [hm]; decide)]
    exact then_run fun s1 _ h1 => by rw [bind_run, h1]; rfl
  · unfold afterStep; dsimp only; rw [bind_run, get_run]; dsimp only; rw [if_pos hm, bind_run, modTk_run]; dsimp only
    rw [bind_run, get_run]; dsimp only
    exact then_run fun s1 _ h1 => by dsimp only [St.tk] at h1 ⊢; rw [bind_run, h1]; rfl
  · unfold afterStep; dsimp only; rw [bind_run, get_run]; dsimp only; rw [if_pos hc, bind_run, modFut_run]; dsimp only
    exact then_run fun s1 _ h1 => by dsimp only [St.to] at h1 ⊢; rw [bind_run, h1]; rfl
  · unfold afterStep; dsimp only; rw [bind_run, get_run]; dsimp only; rw [if_neg (by rw [hc]; decide)]
    refine then_run fun s1 _ h1 => ?_
    rw [bind_run, h1]; dsimp only; rw [bind_run, get_run]; dsimp only
    cases isExit (exnOf s1 e) <;> rfl

/-- The part of `stepImpl` after `pending`. -/
def rest (P : Ops U R) (exc : Option Nat) : T U R (Option Bool) := do
  modTk fun t => { t with futWaiter := none }
  match (← get).rest.tk.coro with
  | none => raiseNew "RuntimeError" "uninitialized Task object"
  | some coro => fun s => afterStep P (resume P coro exc s).2 (resume P coro exc s).1

theorem resumed (P : Ops U R) (exc : Option Nat) (s : S U R) : Resumed P exc s (rest P exc s) := by
  refine ⟨fun h => ?_, fun coro h => ⟨fun he => ?_, fun e he => ?_⟩⟩
  · unfold rest; rw [bind_run, modTk_run]; dsimp only; rw [bind_run, get_run]; dsimp only [St.tk]; rw [h]; rfl
  · unfold rest; rw [bind_run, modTk_run]; dsimp only; rw [bind_run, get_run]; dsimp only [St.tk]; rw [h, he]; exact answered P _
  · unfold rest; rw [bind_run, modTk_run]; dsimp only; rw [bind_run, get_run]; dsimp only [St.tk]; rw [h, he]; exact answered P _

theorem stepImpl_eq (P : Ops U R) (exc : Option Nat) (s : S U R) (h : s.fut.state = .pending) :
    stepImpl P exc s = (pending exc >>= rest P) s := by
  unfold stepImpl; rw [bind_run, get_run]; dsimp only; rw [if_neg (nn h)]; rfl

theorem stepImpl_spec : StepImplOf (U := U) (R := R) stepImpl := by
  intro P exc s
  refine ⟨fun h => ?_, fun h => ⟨fun hm => ?_, fun hm => ⟨fun e he hc => ?_, fun hn => ?_⟩⟩⟩
  · have key : stepImpl P exc s = (do
        let a ← P.reprV (some (.fut P.me))
        let b ← (match exc with | some e => P.reprE e | none => P.reprV none)
        raiseNew "InvalidStateError" ("__step(): already done: " ++ a ++ " " ++ b) : T U R (Option Bool)) s := by
      unfold stepImpl; rw [bind_run, get_run]; dsimp only; rw [if_pos h]
      rw [bind_run, bind_run]
      rcases P.reprV (some (.fut P.me)) s with ⟨s1, _ | a⟩
      · rfl
      · dsimp only
        cases exc with
        | none => dsimp only; rw [bind_run, bind_run]; rcases P.reprV none s1 with ⟨s2, _ | b⟩ <;> rfl
        | some e => dsimp only; rw [bind_run, bind_run]; rcases P.reprE e s1 with ⟨s2, _ | b⟩ <;> rfl
    rw [key]
    exact raises_two "InvalidStateError" _ _ (fun a b => "__step(): already done: " ++ a ++ " " ++ b) s
  · rw [stepImpl_eq P exc s h, bind_run]
    have : pending exc s = (s, .ok exc) := by unfold pending; rw [bind_run, get_run]; dsimp only; rw [if_neg (by rw [hm]; decide)]; rfl
    rw [this]; exact resumed P exc s
  · subst he; dsimp only; rw [stepImpl_eq P _ s h, bind_run]
    have : pending (some e) s = (St.tk s { s.rest.tk with mustCancel := false }, .ok (some e)) := by
      unfold pending; rw [bind_run, get_run]; dsimp only; rw [if_pos hm, if_pos hc]; rfl
    rw [this]; exact resumed P _ _
  · dsimp only; rw [stepImpl_eq P exc s h, bind_run]
    have : pending exc s = match (makeCancelled : T U R Nat) s with
        | (s1, .ok e) => (St.tk s1 { s1.rest.tk with mustCancel := false }, .ok (some e))
        | (s1, .error e) => (s1, .error e) := by
      unfold pending; rw [bind_run, get_run]; dsimp only; rw [if_pos hm]
      cases exc with
      | none => dsimp only; rw [bind_run]; rcases (makeCancelled : T U R Nat) s with ⟨s1, _ | a⟩ <;> rfl
      | some e => dsimp only; rw [if_neg (by rw [hn e rfl]; decide), bind_run]; rcases (makeCancelled : T U R Nat) s with ⟨s1, _ | a⟩ <;> rfl
    rw [this]
    refine ⟨fun s1 e he => by rw [he], fun s1 e he => ?_⟩
    rw [he]; exact resumed P _ _

/-- **`task_step`**: the task is made the current one, or nothing is done; it is left after the step in every case, also if the step
raises; if both raise, the exception of the step is the `__context__` of the one of `leave_task`. -/
def StepOf (F : Ops U R → Option Nat → S U R → Res U (Ob U) (Cb U) (W U R) (Option Bool)) : Prop :=
  ∀ (P : Ops U R) (exc : Option Nat) (s : S U R), let r := F P exc s
    Then (enter P s) r fun s1 _ =>
      (∀ s2 a, stepImpl P exc s1 = (s2, .ok a) → Then (leave P s2) r fun s3 _ => r = (s3, .ok a)) ∧
      ∀ s2 e, stepImpl P exc s1 = (s2, .error e) →
        (∀ s3 u, leave P s2 = (s3, .ok u) → r = (s3, .error e)) ∧
        ∀ s3 e', leave P s2 = (s3, .error e') → r = (chain e e' s3).map id fun _ => .error e'

theorem step_spec : StepOf (U := U) (R := R) step := by
  intro P exc s
  refine then_run fun s1 _ h1 => ⟨fun s2 a h2 => ?_, fun s2 e h2 => ⟨fun s3 u h3 => ?_, fun s3 e' h3 => ?_⟩⟩
  · unfold step; rw [bind_run, h1]; dsimp only; rw [h2]; dsimp only
    exact then_run fun s3 _ h3 => by rw [bind_run, h3]; rfl
  · unfold step; rw [bind_run, h1]; dsimp only; rw [h2]; dsimp only; rw [h3]
  · unfold step; rw [bind_run, h1]; dsimp only; rw [h2]; dsimp only; rw [h3]; rfl

/-- **`task_wakeup`**: this task is taken from the set of those that wait for the object, if it is a future; then its result is asked for: of an
exact `Future` or `Task` the fields, of anything else the method. A result, whatever it is, makes a step with `None`, an exception a step with it. -/
def WakeupOf (F : Ops U R → Ob U → S U R → Res U (Ob U) (Cb U) (W U R) (Option Bool)) : Prop :=
  ∀ (P : Ops U R) (s : S U R),
    let next (r : Res U (Ob U) (Cb U) (W U R) (Option Bool)) {β : Type} (o : Res U (Ob U) (Cb U) (W U R) β) (exc : β → Option Nat) : Prop :=
      (∀ s2 e, o = (s2, .error e) → r = step P (some e) s2) ∧ ∀ s2 v, o = (s2, .ok v) → r = step P (exc v) s2
    (∀ u, next (F P (.other u) s) (P.resultOf (.other u) s) fun _ => none) ∧
    ∀ i, Then (on P i (awaitedDiscard (fun j => on P i (P.hash j)) P.me) s) (F P (.fut i) s) fun s1 _ =>
      (P.exact i = true → next (F P (.fut i) s) (on P i getResult s1) fun | .inl _ => none | .inr e => some e) ∧
      (P.exact i = false → next (F P (.fut i) s) (P.resultOf (.fut i) s1) fun _ => none)

theorem wakeup_spec : WakeupOf (U := U) (R := R) wakeup := by
  intro P s
  refine ⟨fun u => ⟨fun s2 e h => ?_, fun s2 v h => ?_⟩, fun i => ?_⟩
  · unfold wakeup; dsimp only; rw [h]
  · unfold wakeup; dsimp only; rw [h]
  · refine then_run fun s1 _ h1 => ⟨fun hx => ⟨fun s2 e h => ?_, fun s2 v h => ?_⟩, fun hx => ⟨fun s2 e h => ?_, fun s2 v h => ?_⟩⟩
    · unfold wakeup; dsimp only; rw [bind_run, h1]; dsimp only; rw [if_pos hx]; dsimp only; rw [h]
    · unfold wakeup; dsimp only; rw [bind_run, h1]; dsimp only; rw [if_pos hx]; dsimp only; rw [h]; cases v <;> rfl
    · unfold wakeup; dsimp only; rw [bind_run, h1]; dsimp only; rw [if_neg (by rw [hx]; decide)]; dsimp only; rw [h]
    · unfold wakeup; dsimp only; rw [bind_run, h1]; dsimp only; rw [if_neg (by rw [hx]; decide)]; dsimp only; rw [h]

/-! ### The start -/

/-- The exception that is left after several calls: the last one. -/
def lastErr : List (Option Nat) → Except Nat Unit
  | [] => .ok ()
  | none :: l => lastErr l
  | some e :: l => match lastErr l with | .ok _ => .error e | x => x

def errOf {α : Type} : Except Nat α → Option Nat
  | .ok _ => none
  | .error e => some e

theorem later_run {α : Type} {m : T U R α} (e : Option Nat) {s s1 : S U R} {x : Except Nat α} (h : m s = (s1, x)) :
    later m e s = (s1, (errOf x).or e) := by
  unfold later; rw [h]; cases x <;> rfl

/-- **`task_eager_start`**: the task that is current is swapped for this one, and is put back in every case; the task is registered; the first step runs in the
context of the task. If the context cannot be entered, no step is made, no pending task will be logged, and the task leaves the register. After the step
the context is left, and the coroutine is dropped if the task is done. Each of these is done also if one before it raised; the last exception goes on. -/
def EagerOf (F : Ops U R → S U R → Res U (Ob U) (Cb U) (W U R) Unit) : Prop :=
  ∀ (P : Ops U R) (s : S U R), Then (swapCurrent P (some (.fut P.me)) s) (F P s) fun s1 prev =>
    let s2 := { s1 with tasks := insertNew P.me s1.tasks }
    (∀ s3 e, P.ctxEnter (context s1) s2 = (s3, .error e) → ∀ s4 x, swapCurrent P prev (St.tk s3 { s3.rest.tk with logDestroy := false }) = (s4, x) →
      F P s = ({ s4 with tasks := s4.tasks.erase P.me }, lastErr [some e, errOf x])) ∧
    ∀ s3 u, P.ctxEnter (context s1) s2 = (s3, .ok u) → ∀ s4 o, stepImpl P none s3 = (s4, o) →
      ∀ s5 x, swapCurrent P prev s4 = (s5, x) → ∀ s6 y, P.ctxExit (context s5) s5 = (s6, y) →
      F P s = (if s6.fut.state ≠ .pending then St.tk s6 { s6.rest.tk with coro := none } else s6, lastErr [errOf o, errOf x, errOf y])

theorem eager_spec : EagerOf (U := U) (R := R) eagerStart := by
  intro P s
  refine then_run fun s1 prev h1 => ⟨fun s3 e h3 s4 x h4 => ?_, fun s3 u h3 s4 o h4 s5 x h5 s6 y h6 => ?_⟩
  · unfold eagerStart; rw [bind_run, h1]; dsimp only
    rw [bind_run]; unfold register; dsimp only; rw [bind_run, get_run]; dsimp only
    rw [show context { s1 with tasks := insertNew P.me s1.tasks } = context s1 from rfl, h3]; dsimp only
    rw [show ({ s3 with rest := { s3.rest with tk := { s3.rest.tk with logDestroy := false } } } : S U R) = St.tk s3 { s3.rest.tk with logDestroy := false } from rfl]
    unfold later; rw [h4]; cases x <;> rfl
  · unfold eagerStart; rw [bind_run, h1]; dsimp only
    rw [bind_run]; unfold register; dsimp only; rw [bind_run, get_run]; dsimp only
    rw [show context { s1 with tasks := insertNew P.me s1.tasks } = context s1 from rfl, h3]; dsimp only
    have l4 := later_run none h4
    have l5 := later_run ((errOf o).or none) h5
    have l6 := later_run (m := fun s => P.ctxExit (context s) s) ((errOf x).or ((errOf o).or none)) h6
    simp only [l4, l5, l6]
    cases o <;> cases x <;> cases y <;> rfl

/-- **`is_coroutine`**: `True` for an exact coroutine and for an object of a type that was asked for before with the answer true, and nothing is
called; else `asyncio.iscoroutine(coro)` is asked; a true answer keeps the type, while fewer than 100 are kept; false and an exception keep nothing.
**`get_future_loop`**: of an exact `Future` or `Task` the field; else `get_loop()`, or `_loop` if there is no such attribute. -/
def AsksOf (F : Ops U R → U → S U R → Res U (Ob U) (Cb U) (W U R) Bool) (G : Ops U R → Ob U → S U R → Res U (Ob U) (Cb U) (W U R) (Option U)) : Prop :=
  ∀ (P : Ops U R) (s : S U R),
    (∀ u, ((P.isCoro u = true ∨ P.typeOf u ∈ s.rest.coroTypes) → F P u s = (s, .ok true)) ∧
      (P.isCoro u = false → P.typeOf u ∉ s.rest.coroTypes → Then (P.isCoroutine u s) (F P u s) fun s1 b =>
        F P u s = (if b = true ∧ s1.rest.coroTypes.length < 100 then { s1 with rest := { s1.rest with coroTypes := insertNew (P.typeOf u) s1.rest.coroTypes } } else s1, .ok b))) ∧
    (∀ i, P.exact i = true → G P (.fut i) s = (s, .ok (if i = P.me then s.fut.loop else (s.rest.others i).loop))) ∧
    ∀ v, (∀ i, v = .fut i → P.exact i = false) → Then (P.getLoopAttr v s) (G P v s) fun s1 g => G P v s = match g with
      | some f => P.call0 f s1
      | none => P.loopAttr v s1

theorem asks_spec : AsksOf (U := U) (R := R) isCoroutine futureLoop := by
  intro P s
  refine ⟨fun u => ⟨fun h => ?_, fun h1 h2 => ?_⟩, fun i h => ?_, fun v h => ?_⟩
  · unfold isCoroutine
    by_cases h1 : P.isCoro u = true
    · rw [if_pos h1]; rfl
    · rw [if_neg h1, bind_run, get_run]; dsimp only
      rw [if_pos (List.contains_iff_mem.2 (h.resolve_left h1))]; rfl
  · have : isCoroutine P u s = askCoroutine P u s := by
      unfold isCoroutine; rw [if_neg (by rw [h1]; decide), bind_run, get_run]; dsimp only
      rw [if_neg (fun h => h2 (List.contains_iff_mem.1 h))]
    rw [this]
    unfold askCoroutine
    refine then_run fun s1 b h3 => ?_
    rw [bind_run, h3]; dsimp only
    cases b
    · rfl
    · by_cases hl : s1.rest.coroTypes.length < 100 <;> simp [bind_run, hl]
  · unfold futureLoop; dsimp only; rw [if_pos h]; rfl
  · have : futureLoop P v s = (do match ← P.getLoopAttr v with
        | some g => P.call0 g
        | none => P.loopAttr v : T U R (Option U)) s := by
      unfold futureLoop
      cases v with
      | other u => rfl
      | fut i => dsimp only; rw [if_neg (by rw [h i rfl]; decide)]; rfl
    rw [this]
    refine then_run fun s1 g h1 => ?_
    rw [bind_run, h1]; cases g <;> rfl

/-- The start: at once if `eager_start` is true and the loop runs, else by `call_soon`, after which the task is registered. -/
def Started (P : Ops U R) (eager : Bool) (s : S U R) (r : Res U (Ob U) (Cb U) (W U R) Unit) : Prop :=
  let soon (s : S U R) := Then (P.callSoon s.fut.loop (.step P.me none) none (context s) s) r fun s1 _ => r = ({ s1 with tasks := insertNew P.me s1.tasks }, .ok ())
  (eager = false → soon s) ∧ (eager = true → Then (P.isRunning s.fut.loop s) r fun s1 b => (b = true → r = eagerStart P s1) ∧ (b = false → soon s1))

/-- **`Task(coro, loop=, name=, context=, eager_start=)`**: the future part; then the check of the coroutine; then the context (a copy of the one that
is current, for `None`); then every field of the task; the name; and the start: at once if `eager_start` is true and the loop runs, else by `call_soon`, after
which the task is registered. A refusal of the coroutine or the context resets `_log_destroy_pending`. -/
def InitOf (F : Ops U R → U → Option U → NameArg U → CtxArg U → Bool → S U R → Res U (Ob U) (Cb U) (W U R) Unit) : Prop :=
  ∀ (P : Ops U R) (coro : U) (loop : Option U) (name : NameArg U) (ctx : CtxArg U) (eager : Bool) (s : S U R), let r := F P coro loop name ctx eager s
    let quiet (s : S U R) := St.tk s { s.rest.tk with logDestroy := false }
    let made (c : Ctx) (n : Option (Name U)) : Tk U := { coro := some coro, context := some c, name := n, futWaiter := none, mustCancel := false, logDestroy := true, cancels := 0 }
    Then (CVal.init (P.out P.me) loop s) r fun s1 _ => Then (isCoroutine P coro s1) r fun s2 b =>
      (b = false → Raises "TypeError" [P.reprV (some (.other coro))] (fun ts => "a coroutine was expected, got " ++ ts.headD "") (quiet s2) r) ∧
      (b = true → (∀ u, ctx = .other u → Raises "TypeError" [] (fun _ => "a contextvars.Context was expected, got " ++ P.typeName u) (quiet s2) r) ∧
        ∀ c, (ctx = .none ∧ c = .copy s2.cur ∨ ctx = .ctx c) →
          (name = .none → let k := s2.rest.counter + 1
            Started P eager (St.tk { s2 with rest := { s2.rest with counter := k } } (made c (some (.num k)))) r) ∧
          (∀ x, name = .text x → Started P eager (St.tk s2 (made c (some (.text x)))) r) ∧
          ∀ o, name = .other o → let s3 := St.tk s2 (made c s2.rest.tk.name)
            (∀ s4 e, P.str (some o) s3 = (s4, .error e) → r = (St.tk s4 { s4.rest.tk with name := none }, .error e)) ∧
            ∀ s4 x, P.str (some o) s3 = (s4, .ok x) → Started P eager (St.tk s4 { s4.rest.tk with name := some x }) r)

/-- The end of `init`. -/
def start (P : Ops U R) (eager : Bool) : T U R Unit := do
  if eager then
    if ← P.isRunning (← get).fut.loop then
      eagerStart P
      return
  callStepSoon P none
  register P

theorem soon_run (P : Ops U R) (s : S U R) :
    Then (P.callSoon s.fut.loop (.step P.me none) none (context s) s) ((do callStepSoon P none; register P : T U R Unit) s) fun s1 _ =>
      (do callStepSoon P none; register P : T U R Unit) s = ({ s1 with tasks := insertNew P.me s1.tasks }, .ok ()) := by
  have : callStepSoon P none s = P.callSoon s.fut.loop (.step P.me none) none (context s) s := rfl
  rw [← this]
  exact then_run fun s1 _ h => by rw [bind_run, h]; rfl

theorem start_spec (P : Ops U R) (eager : Bool) (s : S U R) : Started P eager s (start P eager s) := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> subst h
  · exact soon_run P s
  · have key : start P true s = match P.isRunning s.fut.loop s with
        | (s1, .error e) => (s1, .error e)
        | (s1, .ok true) => eagerStart P s1
        | (s1, .ok false) => (do callStepSoon P none; register P : T U R Unit) s1 := by
      unfold start; rw [if_pos rfl, bind_run, get_run]; dsimp only; rw [bind_run]
      rcases P.isRunning s.fut.loop s with ⟨s1, _ | b⟩
      · rfl
      · cases b
        · rfl
        · dsimp only; rw [if_pos rfl, bind_run]; rcases eagerStart P s1 with ⟨s2, _ | _⟩ <;> rfl
    dsimp only; rw [key]
    refine ⟨fun s1 e h => by rw [h], fun s1 b h => ⟨fun hb => ?_, fun hb => ?_⟩⟩ <;> subst hb <;> rw [h]
    exact soon_run P s1

/-- `str(name)` in `init`. -/
def named (P : Ops U R) (o : Ob U) : T U R Unit := fun s => match P.str (some o) s with
  | (s1, .ok x) => modTk (fun t => { t with name := some x }) s1
  | (s1, .error e) => ({ s1 with rest := { s1.rest with tk := { s1.rest.tk with name := none } } }, .error e)

theorem other_run (P : Ops U R) (o : Ob U) (k : T U R Unit) (s : S U R) : (named P o >>= fun _ => k) s = match P.str (some o) s with
    | (s1, .ok x) => k (St.tk s1 { s1.rest.tk with name := some x })
    | (s1, .error e) => (St.tk s1 { s1.rest.tk with name := none }, .error e) := by
  rw [bind_run]; unfold named
  rcases P.str (some o) s with ⟨s1, _ | x⟩ <;> rfl

theorem init_spec : InitOf (U := U) (R := R) init := by
  intro P coro loop name ctx eager s
  unfold init
  refine then_run fun s1 _ h1 => ?_
  rw [bind_run, h1]; dsimp only
  refine then_run fun s2 b h2 => ⟨fun hb => ?_, fun hb => ⟨fun u hu => ?_, fun c hc => ?_⟩⟩
  · subst hb; rw [bind_run, h2]; dsimp only; rw [if_pos (by rfl), bind_run, modTk_run]; dsimp only
    exact raises_one "TypeError" _ (fun a => "a coroutine was expected, got " ++ a) _
  · subst hb hu; rw [bind_run, h2]; rfl
  · subst hb; rw [bind_run, h2]; dsimp only
    refine ⟨fun hn => ?_, fun x hn => ?_, fun o hn => ⟨fun s4 e h4 => ?_, fun s4 x h4 => ?_⟩⟩ <;> subst hn
    · rcases hc with ⟨h, h'⟩ | h <;> subst h
      · subst h'; exact start_spec P eager _
      · exact start_spec P eager _
    · rcases hc with ⟨h, h'⟩ | h <;> subst h
      · subst h'; exact start_spec P eager _
      · exact start_spec P eager _
    · dsimp only at h4 ⊢
      rcases hc with ⟨h, h'⟩ | h <;> subst h
      · subst h'
        refine Eq.trans (b := match P.str (some o) (St.tk s2 { coro := some coro, context := some (.copy s2.cur), name := s2.rest.tk.name, futWaiter := none, mustCancel := false, logDestroy := true, cancels := 0 }) with
          | (s1, .ok x) => start P eager (St.tk s1 { s1.rest.tk with name := some x })
          | (s1, .error e) => (St.tk s1 { s1.rest.tk with name := none }, .error e)) ?_ (by rw [h4])
        exact other_run P o _ _
      · refine Eq.trans (b := match P.str (some o) (St.tk s2 { coro := some coro, context := some c, name := s2.rest.tk.name, futWaiter := none, mustCancel := false, logDestroy := true, cancels := 0 }) with
          | (s1, .ok x) => start P eager (St.tk s1 { s1.rest.tk with name := some x })
          | (s1, .error e) => (St.tk s1 { s1.rest.tk with name := none }, .error e)) ?_ (by rw [h4])
        exact other_run P o _ _
    · dsimp only at h4 ⊢
      have key : ∀ k : T U R Unit, k = start P eager → ∀ s0, P.str (some o) s0 = (s4, .ok x) → ((named P o) >>= fun _ => k) s0 = start P eager (St.tk s4 { s4.rest.tk with name := some x }) := by
        intro k hk s0 h0; subst hk; rw [other_run, h0]
      rcases hc with ⟨h, h'⟩ | h <;> subst h
      · subst h'
        refine (congrArg (Started P eager _) (?_ : _ = start P eager _)).mpr (start_spec P eager _)
        exact key _ rfl _ h4
      · refine (congrArg (Started P eager _) (?_ : _ = start P eager _)).mpr (start_spec P eager _)
        exact key _ rfl _ h4

end

end PyLean.AsyncioFut.CTask
