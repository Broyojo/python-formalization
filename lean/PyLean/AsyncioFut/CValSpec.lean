import PyLean.AsyncioFut.CVal

/-!
What the methods of the C `Future` do (`CVal.lean`), each statement over the function, so that wrong ones can be refuted (`CValWrong.lean`):
`__init__`, `set_result`, `set_exception`, `cancel`, `result`, `exception`, `add_done_callback`.
-/

namespace PyLean.AsyncioFut.CVal

open PyLean.AsyncioFut.Val (Status Ctx Exn Other Obj M pure_run bind_run modify_last)

section
variable {L V Fn K R : Type}

abbrev Res (L V Fn R α : Type) := St L V Fn R × Except Nat α

/-- The world after `PyErr_SetString(cls, text)` in the world `s`. -/
def raised {α : Type} (s : St L V Fn R) (cls text : String) : Res L V Fn R α :=
  ({ s with exns := s.exns ++ [{ cls, args := [.inl text] }] }, .error s.exns.length)

/-- `s` with another future. -/
def St.to (s : St L V Fn R) (f : Fut L V Fn) : St L V Fn R := { s with fut := f }

@[simp] theorem get_run (s : St L V Fn R) : get s = (s, .ok s) := rfl
@[simp] theorem modFut_run (f : Fut L V Fn → Fut L V Fn) (s : St L V Fn R) :
    modFut f s = ({ s with fut := f s.fut }, .ok ()) := rfl
@[simp] theorem new_run (e : Exn) (s : St L V Fn R) : new e s = ({ s with exns := s.exns ++ [e] }, .ok s.exns.length) := rfl
@[simp] theorem modExn_run (i : Nat) (f : Exn → Exn) (s : St L V Fn R) :
    modExn i f s = ({ s with exns := s.exns.modify i f }, .ok ()) := rfl
@[simp] theorem raise_run {α : Type} (i : Nat) (s : St L V Fn R) : (raise i : C L V Fn R α) s = (s, .error i) := rfl
@[simp] theorem raiseNew_run {α : Type} (c t : String) (s : St L V Fn R) : (raiseNew c t : C L V Fn R α) s = raised s c t := rfl

theorem alive_ok {s : St L V Fn R} {l : L} (h : s.fut.loop = some l) : ensureAlive s = (s, .ok ()) := by
  simp [ensureAlive, bind_run, h]
theorem alive_no {s : St L V Fn R} (h : s.fut.loop = none) : ensureAlive s = raised s "RuntimeError" "Future object is not initialized." := by
  simp [ensureAlive, bind_run, h]

/-! ### The callbacks -/

/-- The calls `loop.call_soon(fn, self, context=ctx)` in order, each in the state that the one before left, up to the first that raises. -/
inductive Calls (P : Out L V Fn K R) : List (Fn × Ctx) → St L V Fn R → St L V Fn R → Except Nat Unit → Prop
  | nil {s} : Calls P [] s s (.ok ())
  | cons {fn ctx cbs s s1 s2 r} : P.callSoon s.fut.loop fn ctx s = (s1, .ok ()) → Calls P cbs s1 s2 r →
      Calls P ((fn, ctx) :: cbs) s s2 r
  | raises {fn ctx cbs s s1 e} : P.callSoon s.fut.loop fn ctx s = (s1, .error e) → Calls P ((fn, ctx) :: cbs) s s1 (.error e)

/-- The callbacks in the list are scheduled: the list is taken out of the future first, so that nothing that a call does to the future
changes which are called. -/
def ListScheduled (P : Out L V Fn K R) (s : St L V Fn R) (r : Res L V Fn R Unit) : Prop :=
  (s.fut.cbs = none → r = (s, .ok ())) ∧ ∀ l, s.fut.cbs = some l → Calls P l (s.to { s.fut with cbs := none }) r.1 r.2

/-- `s` after a finished task was taken out of the registered ones; for a future that is no task it is `s`. -/
def left (s : St L V Fn R) : St L V Fn R :=
  match s.fut.task with
  | none => s
  | some t => { s with tasks := s.tasks.erase t }

/-- A done future schedules its callbacks. First of all a `Task` is taken out of the register, which cannot fail. Then
all callbacks are scheduled in order: the first one with its slot already empty and the list still there; if its call raises, the list
is dropped and the exception goes on; else those that the list has then. -/
def Scheduled (P : Out L V Fn K R) (s0 : St L V Fn R) (r : Res L V Fn R Unit) : Prop :=
  let s := left s0
  (s.fut.cb0 = none → ListScheduled P s r) ∧
  ∀ fn ctx, s.fut.cb0 = some (fn, ctx) →
    let call := P.callSoon s.fut.loop fn ctx (s.to { s.fut with cb0 := none })
    (∀ s1 e, call = (s1, .error e) → r = (s1.to { s1.fut with cbs := none }, .error e)) ∧
    ∀ s1, call = (s1, .ok ()) → ListScheduled P s1 r

theorem callAll_calls (P : Out L V Fn K R) : ∀ (cbs : List (Fn × Ctx)) (s : St L V Fn R),
    Calls P cbs s (callAll P cbs s).1 (callAll P cbs s).2
  | [], _ => .nil
  | (fn, ctx) :: cbs, s => by
    unfold callAll
    rw [bind_run, get_run]; dsimp only
    rw [bind_run]
    cases h : P.callSoon s.fut.loop fn ctx s with
    | mk s1 r => cases r with
      | ok u => exact .cons h (callAll_calls P cbs s1)
      | error e => exact .raises h

theorem calls_run {P : Out L V Fn K R} {cbs : List (Fn × Ctx)} {s s' : St L V Fn R} {r : Except Nat Unit} (h : Calls P cbs s s' r) :
    callAll P cbs s = (s', r) := by
  induction h with
  | nil => rfl
  | cons h1 _ ih => simp only [callAll, bind_run, get_run, h1]; exact ih
  | raises h1 => simp only [callAll, bind_run, get_run, h1]

/-- The second half of `future_schedule_callbacks`. -/
def scheduleList (P : Out L V Fn K R) : C L V Fn R Unit := do
  match (← get).fut.cbs with
  | none => pure ()
  | some cbs => do
    modFut fun f => { f with cbs := none }
    callAll P cbs

theorem scheduleList_spec (P : Out L V Fn K R) (s : St L V Fn R) : ListScheduled P s (scheduleList P s) := by
  refine ⟨fun h => ?_, fun l h => ?_⟩
  · simp [scheduleList, bind_run, h]
  · have : scheduleList P s = callAll P l (s.to { s.fut with cbs := none }) := by simp [scheduleList, bind_run, h, St.to]
    rw [this]; exact callAll_calls P l _

/-- `future_schedule_callbacks` after its first branch. -/
def scheduleBoth (P : Out L V Fn K R) : C L V Fn R Unit := do
  match (← get).fut.cb0 with
  | none => pure ()
  | some (fn, ctx) => do
    modFut fun f => { f with cb0 := none }
    callFirst P fn ctx
  scheduleList P

theorem schedule_left (P : Out L V Fn K R) (s : St L V Fn R) : schedule P s = scheduleBoth P (left s) := by
  cases h : s.fut.task with
  | none => simp only [schedule, bind_run, get_run, h, pure_run, left]; rfl
  | some t => simp only [schedule, bind_run, get_run, h, unregister, left]; rfl

theorem scheduleBoth_spec (P : Out L V Fn K R) (s0 s : St L V Fn R) (hs : left s0 = s) : Scheduled P s0 (scheduleBoth P s) := by
  unfold Scheduled
  simp only [hs]
  refine ⟨fun h => ?_, fun fn ctx h => ⟨fun s1 e hc => ?_, fun s1 hc => ?_⟩⟩
  · have : scheduleBoth P s = scheduleList P s := by simp only [scheduleBoth, bind_run, get_run, h, pure_run]
    rw [this]; exact scheduleList_spec P s
  · have hc : P.callSoon s.fut.loop fn ctx { s with fut := { s.fut with cb0 := none } } = (s1, .error e) := hc
    simp only [scheduleBoth, bind_run, get_run, h, modFut_run, callFirst, hc, St.to]
  · have hc : P.callSoon s.fut.loop fn ctx { s with fut := { s.fut with cb0 := none } } = (s1, .ok ()) := hc
    have : scheduleBoth P s = scheduleList P s1 := by
      simp only [scheduleBoth, bind_run, get_run, h, modFut_run, callFirst, hc]
    rw [this]; exact scheduleList_spec P s1

theorem schedule_spec (P : Out L V Fn K R) (s : St L V Fn R) : Scheduled P s (schedule P s) := by
  rw [schedule_left]; exact scheduleBoth_spec P s _ rfl

/-! ### Statements -/

/-- What every method but `result` and `exception` does with an object made by `__new__` alone. -/
def Uninit {α : Type} (F : St L V Fn R → Res L V Fn R α) : Prop :=
  ∀ s, s.fut.loop = none → F s = raised s "RuntimeError" "Future object is not initialized."

/-- **`Future.__init__(loop=loop)`**. -/
def InitSpec (F : Out L V Fn K R → Option L → St L V Fn R → Res L V Fn R Unit) : Prop :=
  ∀ (P : Out L V Fn K R) (s : St L V Fn R) (loop : Option L),
    (s.fut.loop.isSome → F P loop s = raised s "RuntimeError"
        ((if s.fut.task = none then "_asyncio.Future" else "_asyncio.Task") ++ " object is already initialized")) ∧
    (s.fut.loop = none →
      let s0 := s.to { s.fut with state := .pending, logTb := false, blocking := false, awSet := false }
      let rest (s1 : St L V Fn R) (l : L) (r : Res L V Fn R Unit) : Prop :=
        let s2 := s1.to { s1.fut with loop := some l }
        (∀ s3 e, P.getDebug l s2 = (s3, .error e) → r = (s3, .error e)) ∧
        (∀ s3, P.getDebug l s2 = (s3, .ok false) → r = (s3, .ok ())) ∧
        (∀ s3, P.getDebug l s2 = (s3, .ok true) →
          (∀ s4 e, P.extractStack s3 = (s4, .error e) → r = (s4, .error e)) ∧
          (∀ s4 tb, P.extractStack s3 = (s4, .ok tb) → r = (s4.to { s4.fut with srcTb := some tb }, .ok ())))
      (∀ l, loop = some l → rest s0 l (F P loop s)) ∧
      (loop = none → (∀ s1 e, P.getEventLoop s0 = (s1, .error e) → F P loop s = (s1, .error e)) ∧
        ∀ s1 l, P.getEventLoop s0 = (s1, .ok l) → rest s1 l (F P loop s)))

/-- **`set_result(v)`**. -/
def SetResultSpec (F : Out L V Fn K R → Option V → St L V Fn R → Res L V Fn R Unit) : Prop :=
  ∀ (P : Out L V Fn K R) (v : Option V), Uninit (F P v) ∧ ∀ s : St L V Fn R, s.fut.loop.isSome →
    (s.fut.state ≠ .pending → F P v s = raised s "InvalidStateError" "invalid state") ∧
    (s.fut.state = .pending → Scheduled P (s.to { s.fut with result := v, state := .finished }) (F P v s))

/-- The exception object that is stored for `e`: itself, or for a `StopIteration`, of a subclass too, a new `RuntimeError` with it as cause and
context. -/
def stored (s : St L V Fn R) (e : Nat) : St L V Fn R × Nat :=
  if isStop s e then
    let text := "StopIteration interacts badly with generators and cannot be raised into a Future"
    ({ s with exns := s.exns ++ [{ cls := "RuntimeError", args := [.inl text], cause := some e, ctx := some e, suppress := true }] }, s.exns.length)
  else (s, e)

/-- The traceback that an exception object has. -/
def tbOf (s : St L V Fn R) (e : Nat) : Option Nat := (s.exns[e]?.map (·.tb)).getD none

/-- The end of `set_exception`, for the object `o` in the state `s`. -/
def Stored (P : Out L V Fn K R) (s : St L V Fn R) (o : Obj) (r : Res L V Fn R Unit) : Prop :=
  ((∀ e, o ≠ .exn e) → r = raised s "TypeError" "invalid exception object") ∧
  ∀ e, o = .exn e →
    let (s', n) := stored s e
    ∃ q, Scheduled P (s'.to { s'.fut with exception := some n, excTb := tbOf s' n, state := .finished }) q ∧
      (∀ e', q.2 = .error e' → r = (q.1, .error e')) ∧ (q.2 = .ok () → r = (q.1.to { q.1.fut with logTb := true }, .ok ()))

/-- **`set_exception(a)`**. -/
def SetExceptionSpec (F : Out L V Fn K R → EArg K → St L V Fn R → Res L V Fn R Unit) : Prop :=
  ∀ (P : Out L V Fn K R) (a : EArg K), Uninit (F P a) ∧ ∀ s : St L V Fn R, s.fut.loop.isSome →
    (s.fut.state ≠ .pending → F P a s = raised s "InvalidStateError" "invalid state") ∧
    (s.fut.state = .pending →
      (∀ o, a = .inst o → Stored P s o (F P a s)) ∧
      ∀ k, a = .cls k →
        (∀ s1 e, P.make k s = (s1, .error e) → F P a s = (s1, .error e)) ∧
        ∀ s1 o, P.make k s = (s1, .ok o) →
          (s1.fut.state ≠ .pending → F P a s = raised s1 "InvalidStateError" "invalid state") ∧
          (s1.fut.state = .pending → Stored P s1 o (F P a s)))

/-- **`cancel(msg)`**. -/
def CancelSpec (F : Out L V Fn K R → Option (String ⊕ Nat) → St L V Fn R → Res L V Fn R Bool) : Prop :=
  ∀ (P : Out L V Fn K R) (msg : Option (String ⊕ Nat)), Uninit (F P msg) ∧ ∀ s : St L V Fn R, s.fut.loop.isSome →
    (s.fut.state ≠ .pending → F P msg s = (s.to { s.fut with logTb := false }, .ok false)) ∧
    (s.fut.state = .pending → ∃ q, Scheduled P (s.to { s.fut with logTb := false, state := .cancelled, cancelMsg := msg }) q ∧
      (∀ e, q.2 = .error e → F P msg s = (q.1, .error e)) ∧ (q.2 = .ok () → F P msg s = (q.1, .ok true)))

/-- The exception of a cancelled future: the one that a task saved, once; else a new `CancelledError`, with the message of `cancel()` as its
argument if that is not `None`. -/
def Cancelled {α : Type} (s : St L V Fn R) (r : Res L V Fn R α) : Prop :=
  match s.fut.cancelledExc with
  | some e => r = (s.to { s.fut with cancelledExc := none }, .error e)
  | none => r = ({ s with exns := s.exns ++ [{ cls := "CancelledError", args := s.fut.cancelMsg.toList }] }, .error s.exns.length)

/-- **`result()`**. The second call for a stored exception finds no traceback any more and sets `None`. -/
def ResultSpec (F : St L V Fn R → Res L V Fn R (Option V)) : Prop :=
  ∀ s : St L V Fn R,
    (s.fut.loop = none → F s = raised s "InvalidStateError" "Future object is not initialized.") ∧
    (s.fut.loop.isSome →
      (s.fut.state = .cancelled → Cancelled s (F s)) ∧
      (s.fut.state = .pending → F s = raised s "InvalidStateError" "Result is not set.") ∧
      (s.fut.state = .finished →
        (s.fut.exception = none → F s = (s.to { s.fut with logTb := false }, .ok s.fut.result)) ∧
        ∀ e, s.fut.exception = some e →
          F s = ({ s with fut := { s.fut with logTb := false, excTb := none },
                          exns := s.exns.modify e fun x => { x with tb := s.fut.excTb } }, .error e)))

/-- **`exception()`**. -/
def ExceptionSpec (F : St L V Fn R → Res L V Fn R (Option Nat)) : Prop :=
  ∀ s : St L V Fn R,
    (s.fut.loop = none → F s = raised s "InvalidStateError" "Future object is not initialized.") ∧
    (s.fut.loop.isSome →
      (s.fut.state = .cancelled → Cancelled s (F s)) ∧
      (s.fut.state = .pending → F s = raised s "InvalidStateError" "Exception is not set.") ∧
      (s.fut.state = .finished → F s = (if s.fut.exception.isSome then s.to { s.fut with logTb := false } else s, .ok s.fut.exception)))

/-- The callbacks of a future in the order in which they are called: the first in its slot, then the list. -/
def Fut.all (f : Fut L V Fn) : List (Fn × Ctx) := f.cb0.toList ++ f.cbs.getD []

/-- **`add_done_callback(fn, context=ctx)`**. -/
def AddSpec (F : Out L V Fn K R → Fn → Option Ctx → St L V Fn R → Res L V Fn R Unit) : Prop :=
  ∀ (P : Out L V Fn K R) (s : St L V Fn R) (fn : Fn) (ctx : Option Ctx),
    let c := ctx.getD (.copy s.cur)
    (s.fut.loop = none → F P fn ctx s = raised s "RuntimeError" "uninitialized Future object") ∧
    (s.fut.loop.isSome →
      (s.fut.state ≠ .pending → F P fn ctx s = P.callSoon s.fut.loop fn c s) ∧
      (s.fut.state = .pending → ∃ cb0 cbs, F P fn ctx s = (s.to { s.fut with cb0, cbs }, .ok ()) ∧
        cb0.toList ++ cbs.getD [] = s.fut.all ++ [(fn, c)] ∧
        (cb0 = if s.fut.cb0 = none ∧ s.fut.cbs = none then some (fn, c) else s.fut.cb0)))

/-! ### Proofs -/

theorem init_spec : InitSpec (L := L) (V := V) (Fn := Fn) (K := K) (R := R) init := by
  intro P s loop
  refine ⟨fun h => ?_, fun h => ⟨fun l hl => ?_, fun hl => ⟨fun s1 e he => ?_, fun s1 l he => ?_⟩⟩⟩
  · cases ht : s.fut.task <;> simp [init, bind_run, h, raised, Fut.typeName, ht]
  · subst hl
    refine ⟨fun s3 e hd => ?_, fun s3 hd => ?_, fun s3 hd => ⟨fun s4 e hx => ?_, fun s4 tb hx => ?_⟩⟩ <;>
      simp only [St.to] at hd <;> simp [init, bind_run, h, hd, St.to, *]
  · subst hl; simp only [St.to, h] at he; simp [init, bind_run, h, he]
  · subst hl; simp only [St.to, h] at he
    refine ⟨fun s3 e hd => ?_, fun s3 hd => ?_, fun s3 hd => ⟨fun s4 e hx => ?_, fun s4 tb hx => ?_⟩⟩ <;>
      simp only [St.to] at hd <;> simp [init, bind_run, h, he, hd, St.to, *]

theorem some_of {α : Type} {o : Option α} (h : o.isSome) : ∃ a, o = some a := Option.isSome_iff_exists.1 h

theorem setResult_spec : SetResultSpec (L := L) (V := V) (Fn := Fn) (K := K) (R := R) setResult := by
  intro P v
  refine ⟨fun s h => ?_, fun s h => ⟨fun hs => ?_, fun hs => ?_⟩⟩
  · simp only [setResult, bind_run, alive_no h, raised]
  · obtain ⟨l, h⟩ := some_of h
    simp [setResult, bind_run, alive_ok h, hs, raised]
  · obtain ⟨l, h⟩ := some_of h
    have : setResult P v s = schedule P (s.to { s.fut with result := v, state := .finished }) := by
      simp [setResult, bind_run, alive_ok h, hs, St.to]
    rw [this]; exact schedule_spec P _

/-- What follows the class call in `set_exception`. -/
def finish (P : Out L V Fn K R) (o : Obj) : C L V Fn R Unit := do
  match o with
  | .none | .other _ => raiseNew "TypeError" "invalid exception object"
  | .exn e => do
    let e ← if isStop (← get) e then do
        let n ← new { cls := "RuntimeError",
                      args := [.inl "StopIteration interacts badly with generators and cannot be raised into a Future"] }
        modExn n fun x => { x with cause := some e, suppress := true }
        modExn n fun x => { x with ctx := some e }
        pure n
      else (pure e : C L V Fn R Nat)
    modFut fun f => { f with exception := some e }
    let tb := ((← get).exns[e]?.map (·.tb)).getD none
    modFut fun f => { f with excTb := tb }
    modFut fun f => { f with state := .finished }
    schedule P
    modFut fun f => { f with logTb := true }

theorem finish_exn (P : Out L V Fn K R) (s : St L V Fn R) (e : Nat) :
    finish P (.exn e) s = (schedule P >>= fun _ => modFut fun f => { f with logTb := true })
      ((stored s e).1.to { (stored s e).1.fut with
        exception := some (stored s e).2, excTb := tbOf (stored s e).1 (stored s e).2, state := .finished }) := by
  by_cases hs : isStop s e = true
  · simp only [finish, bind_run, get_run, hs, ite_true, new_run, modExn_run, modify_last, pure_run, modFut_run, stored, tbOf, St.to]
  · simp only [finish, bind_run, get_run, hs, Bool.false_eq_true, ite_false, pure_run, modFut_run, stored, tbOf, St.to]

theorem finish_stored (P : Out L V Fn K R) (s : St L V Fn R) (o : Obj) : Stored P s o (finish P o s) := by
  refine ⟨fun h => ?_, fun e h => ?_⟩
  · cases o with
    | exn e => exact absurd rfl (h e)
    | none => rfl
    | other x => rfl
  · subst h
    rw [finish_exn]
    generalize stored s e = p
    obtain ⟨s', n⟩ := p
    refine ⟨_, schedule_spec P _, fun e' hq => ?_, fun hq => ?_⟩ <;>
    · rw [bind_run]
      dsimp only at hq ⊢
      generalize schedule P _ = G at hq ⊢
      obtain ⟨g1, g2⟩ := G
      dsimp only at hq; subst hq; rfl

theorem setException_spec : SetExceptionSpec (L := L) (V := V) (Fn := Fn) (K := K) (R := R) setException := by
  intro P a
  refine ⟨fun s h => ?_, fun s h => ?_⟩
  · simp only [setException, bind_run, alive_no h, raised]
  obtain ⟨l, h⟩ := some_of h
  refine ⟨fun hs => ?_, fun hs => ⟨fun o ha => ?_, fun k ha => ⟨fun s1 e hm => ?_, fun s1 o hm => ⟨fun h1 => ?_, fun h1 => ?_⟩⟩⟩⟩
  · simp [setException, bind_run, alive_ok h, hs, raised]
  · subst ha
    have : setException P (.inst o) s = finish P o s := by
      simp only [setException, bind_run, alive_ok h, get_run, hs, ne_eq, not_true_eq_false, ite_false, pure_run]; rfl
    rw [this]; exact finish_stored P s o
  · subst ha
    simp only [setException, bind_run, alive_ok h, get_run, hs, ne_eq, not_true_eq_false, ite_false, pure_run, hm]
  · subst ha
    simp only [setException, bind_run, alive_ok h, get_run, hs, ne_eq, not_true_eq_false, ite_false, pure_run, hm, h1, not_false_eq_true, ite_true,
      raiseNew_run, raised]
  · subst ha
    have : setException P (.cls k) s = finish P o s1 := by
      simp only [setException, bind_run, alive_ok h, get_run, hs, ne_eq, not_true_eq_false, ite_false, pure_run, hm, h1]; rfl
    rw [this]; exact finish_stored P s1 o

theorem cancel_spec : CancelSpec (L := L) (V := V) (Fn := Fn) (K := K) (R := R) cancel := by
  intro P msg
  refine ⟨fun s h => ?_, fun s h => ⟨fun hs => ?_, fun hs => ?_⟩⟩
  · simp only [cancel, bind_run, alive_no h, raised]
  · obtain ⟨l, h⟩ := some_of h
    simp [cancel, bind_run, alive_ok h, hs, St.to]
  · obtain ⟨l, h⟩ := some_of h
    refine ⟨_, schedule_spec P _, ?_⟩
    have : cancel P msg s = (schedule P >>= fun _ => pure true) (s.to { s.fut with logTb := false, state := .cancelled, cancelMsg := msg }) := by
      simp [cancel, bind_run, alive_ok h, hs, St.to]
    rw [this, bind_run]
    generalize schedule P _ = G
    obtain ⟨g1, g2⟩ := G
    exact ⟨fun e hq => by dsimp only at hq; subst hq; rfl, fun hq => by dsimp only at hq; subst hq; rfl⟩

theorem cancelled_run {α : Type} (s : St L V Fn R) : Cancelled s ((makeCancelled >>= fun e => (raise e : C L V Fn R α)) s) := by
  unfold Cancelled
  cases hc : s.fut.cancelledExc with
  | some e => simp [makeCancelled, bind_run, hc, St.to]
  | none => cases hm : s.fut.cancelMsg <;> simp [makeCancelled, bind_run, hc, hm]

theorem cancelled_ne {α : Type} (s s' : St L V Fn R) (a : α) :
    (makeCancelled >>= fun e => (raise e : C L V Fn R α)) s ≠ (s', .ok a) := by
  rw [bind_run]
  rcases makeCancelled s with ⟨_, _ | _⟩ <;> simp

theorem result_spec : ResultSpec (L := L) (V := V) (Fn := Fn) (R := R) result := by
  intro s
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp [result, bind_run, h, raised]
  obtain ⟨l, h⟩ := some_of h
  refine ⟨fun hs => ?_, fun hs => ?_, fun hs => ⟨fun he => ?_, fun e he => ?_⟩⟩
  · unfold Cancelled
    cases hc : s.fut.cancelledExc with
    | some e => simp [result, getResult, makeCancelled, bind_run, h, hs, hc, St.to]
    | none => cases hm : s.fut.cancelMsg <;> simp [result, getResult, makeCancelled, bind_run, h, hs, hc, hm]
  · simp [result, getResult, bind_run, h, hs, raised]
  · simp [result, getResult, bind_run, h, hs, he, St.to]
  · simp [result, getResult, bind_run, h, hs, he]

theorem exception_spec : ExceptionSpec (L := L) (V := V) (Fn := Fn) (R := R) exception := by
  intro s
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp [exception, bind_run, h, raised]
  obtain ⟨l, h⟩ := some_of h
  refine ⟨fun hs => ?_, fun hs => ?_, fun hs => ?_⟩
  · unfold Cancelled
    cases hc : s.fut.cancelledExc with
    | some e => simp [exception, makeCancelled, bind_run, h, hs, hc, St.to]
    | none => cases hm : s.fut.cancelMsg <;> simp [exception, makeCancelled, bind_run, h, hs, hc, hm]
  · simp [exception, bind_run, h, hs, raised]
  · cases he : s.fut.exception <;> simp [exception, bind_run, h, hs, he, St.to]

theorem addCallback_spec (P : Out L V Fn K R) (s : St L V Fn R) (fn : Fn) (c : Ctx) :
    (s.fut.loop = none → addCallback P fn c s = raised s "RuntimeError" "uninitialized Future object") ∧
    (s.fut.loop.isSome →
      (s.fut.state ≠ .pending → addCallback P fn c s = P.callSoon s.fut.loop fn c s) ∧
      (s.fut.state = .pending → ∃ cb0 cbs, addCallback P fn c s = (s.to { s.fut with cb0, cbs }, .ok ()) ∧
        cb0.toList ++ cbs.getD [] = s.fut.all ++ [(fn, c)] ∧
        (cb0 = if s.fut.cb0 = none ∧ s.fut.cbs = none then some (fn, c) else s.fut.cb0))) := by
  refine ⟨fun h => ?_, fun h => ⟨fun hs => ?_, fun hs => ?_⟩⟩
  · simp [addCallback, bind_run, h, raised]
  · obtain ⟨l, h⟩ := some_of h
    simp [addCallback, bind_run, h, hs]
  · obtain ⟨l, h⟩ := some_of h
    cases h0 : s.fut.cb0 with
    | none => cases h1 : s.fut.cbs with
      | none => exact ⟨some (fn, c), none, by simp [addCallback, bind_run, h, hs, h0, h1, St.to], by simp [Fut.all, h0, h1], by simp⟩
      | some l => exact ⟨none, some (l ++ [(fn, c)]), by simp [addCallback, bind_run, h, hs, h0, h1, St.to], by simp [Fut.all, h0, h1], by simp⟩
    | some p => cases h1 : s.fut.cbs with
      | none => exact ⟨some p, some [(fn, c)], by simp [addCallback, bind_run, h, hs, h0, h1, St.to], by simp [Fut.all, h0, h1], by simp⟩
      | some l => exact ⟨some p, some (l ++ [(fn, c)]), by simp [addCallback, bind_run, h, hs, h0, h1, St.to], by simp [Fut.all, h0, h1], by simp⟩

theorem addDone_spec : AddSpec (L := L) (V := V) (Fn := Fn) (K := K) (R := R) addDone := by
  intro P s fn ctx
  have : addDone P fn ctx s = addCallback P fn (ctx.getD (.copy s.cur)) s := by cases ctx <;> simp [addDone, bind_run]
  dsimp only
  rw [this]
  exact addCallback_spec P s fn _

end

/-- `set_result`, `set_exception` and `cancel` of every future. -/
def Set : Prop := ∀ L V Fn K R : Type,
  SetResultSpec (L := L) (V := V) (Fn := Fn) (K := K) (R := R) setResult ∧
  SetExceptionSpec (L := L) (V := V) (Fn := Fn) (K := K) (R := R) setException ∧
  CancelSpec (L := L) (V := V) (Fn := Fn) (K := K) (R := R) cancel
theorem set_proven : Set := fun _ _ _ _ _ => ⟨setResult_spec, setException_spec, cancel_spec⟩

/-- `result()` and `exception()`. -/
def Outcome : Prop := ∀ L V Fn R : Type,
  ResultSpec (L := L) (V := V) (Fn := Fn) (R := R) result ∧ ExceptionSpec (L := L) (V := V) (Fn := Fn) (R := R) exception
theorem outcome_proven : Outcome := fun _ _ _ _ => ⟨result_spec, exception_spec⟩

/-- `__init__` and `add_done_callback`. -/
def InitAdd : Prop := ∀ L V Fn K R : Type,
  InitSpec (L := L) (V := V) (Fn := Fn) (K := K) (R := R) init ∧ AddSpec (L := L) (V := V) (Fn := Fn) (K := K) (R := R) addDone
theorem initAdd_proven : InitAdd := fun _ _ _ _ _ => ⟨init_spec, addDone_spec⟩

end PyLean.AsyncioFut.CVal
