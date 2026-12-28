import PyLean.AsyncioFut.CTaskMore

/-!
Whole runs of a C task: the loop makes one step after another, the coroutine is any function of what it was given so far, and it waits with a bare `yield`.
-/

namespace PyLean.AsyncioFut.CTask

open PyLean.AsyncioFut.CVal
open PyLean.AsyncioFut.Val (Status Ctx Exn Obj M pure_run bind_run)

/-- What a coroutine does when it is resumed: `yield`, `return v`, or an exception. -/
inductive Ans where
  | yields
  | ret (v : Nat)
  | err (x : Exn)

/-- What was given to the coroutine: `None`, or an exception; and the steps that the loop still has to make. -/
structure Loop where
  given : List (Option Exn) := []
  queue : List (Option Nat) := []

abbrev Sr := S Nat Loop

def answer (body : List (Option Exn) → Ans) (x : Option Exn) (s : Sr) : Sr × Sent Nat :=
  let g := s.rest.rest.given ++ [x]
  let s := { s with rest := { s.rest with rest := { s.rest.rest with given := g } } }
  match body g with
  | .yields => (s, .next none)
  | .ret v => (s, .ret (some (.other v)))
  | .err x => ({ s with exns := s.exns ++ [x] }, .err s.exns.length)

/-- A plain loop: `call_soon` puts the step into the queue. -/
def plain (body : List (Option Exn) → Ans) : Ops Nat Loop where
  me := 0
  exact _ := true
  policyLoop := pure 0
  getDebug _ := pure false
  extractStack := pure none
  callSoon _ f _ _ := fun s => (match f with
    | .step _ e => { s with rest := { s.rest with rest := { s.rest.rest with queue := s.rest.rest.queue ++ [e] } } }
    | _ => s, .ok ())
  send _ s := answer body none s
  throw _ e := fun s => match answer body (some (exnOf s e)) s with
    | (s, .next v) => (s, .ok v)
    | (s, .ret v) => ({ s with exns := s.exns ++ [{ cls := "StopIteration", isStop := true, args := match v with | some (.other n) => [.inr n] | _ => [] }] }, .error s.exns.length)
    | (s, .err e) => (s, .error e)
  stopValue x := match x.args with | [.inr n] => some (.other n) | _ => none
  reprV _ := pure ""
  reprE _ := pure ""
  cancel _ _ := pure false
  blockingAttr _ := pure none
  truth _ := pure false
  getLoopAttr _ := pure none
  call0 _ := pure none
  loopAttr _ := pure none
  clearBlocking _ := pure ()
  addDone _ _ _ := pure ()
  isGen _ := pure false
  resultOf _ := pure none
  hash _ := pure ()
  isCoro _ := true
  typeOf _ := 0
  isCoroutine _ := pure true
  str _ := pure (.text "")
  typeName _ := ""
  isRunning _ := pure false
  ctxEnter _ := pure ()
  ctxExit _ := pure ()

/-- The loop takes the first step of its queue and makes it. -/
def turn (body : List (Option Exn) → Ans) (s : Sr) : Sr :=
  match s.rest.rest.queue with
  | [] => s
  | e :: q => (step (plain body) e { s with rest := { s.rest with rest := { s.rest.rest with queue := q } } }).1
def turns (body : List (Option Exn) → Ans) : Nat → Sr → Sr
  | 0, s => s
  | n + 1, s => turns body n (turn body s)

/-- A task that runs, with one step in the queue; `g` was given to its coroutine so far; `m` is the message of a cancel that is not delivered yet. -/
structure Runs (g : List (Option Exn)) (m : Option (Option (String ⊕ Nat))) (s : Sr) : Prop where
  loop : s.fut.loop = some 1
  here : s.rest.loop = some 1
  pending : s.fut.state = .pending
  cb0 : s.fut.cb0 = none
  cbs : s.fut.cbs = none
  tk : s.fut.task = some 0
  tasks : s.tasks.Nodup
  current : s.rest.current = none
  coro : s.rest.tk.coro = some 5
  must : s.rest.tk.mustCancel = m.isSome
  msg : ∀ x, m = some x → s.fut.cancelMsg = x
  wait : s.rest.tk.futWaiter = none
  noexc : s.fut.exception = none
  nores : s.fut.result = none
  exc : s.fut.cancelledExc = none
  given : s.rest.rest.given = g
  queue : s.rest.rest.queue = [none]

/-- What the coroutine is given next: `None`, or the `CancelledError` with the message. -/
def next : Option (Option (String ⊕ Nat)) → Option Exn
  | none => none
  | some msg => some { cls := "CancelledError", args := match msg with | none => [] | some x => [x] }

/-- How a task is when its coroutine has answered `a`. -/
def Ended (a : Ans) (s : Sr) : Prop :=
  s.rest.current = none ∧ s.rest.rest.queue = [] ∧ 0 ∉ s.tasks ∧ match a with
  | .yields => False
  | .ret v => s.fut.state = .finished ∧ s.fut.result = some (.other v) ∧ s.fut.exception = none
  | .err x => if isCancelled x then s.fut.state = .cancelled ∧ s.fut.result = none ∧ s.fut.exception = none else
      s.fut.state = .finished ∧ s.fut.result = none ∧ ∃ e, s.fut.exception = some e ∧ s.exns[e]? = some x

set_option maxHeartbeats 3000000 in
theorem turn_spec (body : List (Option Exn) → Ans) (g : List (Option Exn)) (m : Option (Option (String ⊕ Nat))) (s : Sr) (h : Runs g m s)
    (hs : ∀ x, body (g ++ [next m]) = .err x → x.isStop = false) :
    match body (g ++ [next m]) with
    | .yields => Runs (g ++ [next m]) none (turn body s)
    | a => Ended a (turn body s) := by
  rcases s with ⟨⟨loop, cb0, cbs, exc, etb, res, stb, cm, state, ltb, blk, ce, task, awb, aws⟩, exns, cur, tasks, ⟨⟨coro, ctx, name, fw, mc, ld, n⟩, others, l, c, k, ct, ⟨gi, q⟩⟩⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := h
  dsimp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
  subst h1 h2 h3 h4 h5 h6 h8 h9 h10 h12 h13 h14 h15 h16 h17
  cases m with
  | none =>
    cases hb : body (gi ++ [next none]) with
    | yields =>
      simp only [next] at hb
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [St.tk, turn, step, enter, leave, stepImpl, pending, resume, plain, answer, hb, bind_run, afterStep, setCurrent, next, handleResult, callStepSoon, h7]
    | ret v =>
      simp only [next] at hb
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp [St.tk, turn, step, enter, leave, stepImpl, pending, resume, plain, answer, hb, bind_run, afterStep, setCurrent, next, setResult, ensureAlive, schedule, unregister, List.Nodup.not_mem_erase h7]
    | err x =>
      have hx := hs x hb
      simp only [next] at hb
      cases hi : isCancelled x <;> cases hk : isExit x <;> refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp [St.tk, turn, step, enter, leave, stepImpl, pending, resume, plain, answer, hb, bind_run, afterStep, setCurrent, next, futureCancel, futureSetException, finish, isStop, schedule, unregister, Ops.out, hi, hk, hx, exnOf, CVal.raise, List.Nodup.not_mem_erase h7]
  | some msg =>
    have := h11 msg rfl; subst this
    cases hb : body (gi ++ [next (some cm)]) with
    | yields =>
      cases cm <;> simp only [next] at hb <;>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [St.tk, turn, step, enter, leave, stepImpl, pending, resume, plain, answer, hb, bind_run, afterStep, setCurrent, next, makeCancelled, genStatus, exnOf, handleResult, callStepSoon, h7]
    | ret v =>
      cases cm <;> simp only [next] at hb <;>
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp [St.tk, turn, step, enter, leave, stepImpl, pending, resume, plain, answer, hb, bind_run, afterStep, setCurrent, next, makeCancelled, genStatus, exnOf, setResult, ensureAlive, schedule, unregister, List.Nodup.not_mem_erase h7]
    | err x =>
      have hx := hs x hb
      cases cm <;> simp only [next] at hb <;>
      cases hi : isCancelled x <;> cases hk : isExit x <;> refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp [St.tk, turn, step, enter, leave, stepImpl, pending, resume, plain, answer, hb, bind_run, afterStep, setCurrent, next, makeCancelled, genStatus, exnOf, futureCancel, futureSetException, finish, isStop, schedule, unregister, Ops.out, hi, hk, hx, CVal.raise, List.Nodup.not_mem_erase h7]

/-- A turn with nothing in the queue. -/
theorem turns_empty (body : List (Option Exn) → Ans) (n : Nat) (s : Sr) (h : s.rest.rest.queue = []) : turns body n s = s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have : turn body s = s := by unfold turn; rw [h]
    unfold turns; rw [this, ih]

/-- What the coroutine is given in `n + 1` turns: first the cancel, if there is one, then `None` each time. -/
def gifts (m : Option (Option (String ⊕ Nat))) (n : Nat) : List (Option Exn) := next m :: List.replicate n none

/-- **A run.** While the coroutine yields, the task is pending and has one step in the queue, and what the coroutine was given is the cancel, if one
was made before, and `None` at every other time. The turn at which it returns or raises ends the task with that: the result, or the exception, or
cancelled for a `CancelledError`; the task is no longer registered nor current; and no later turn changes anything. -/
def RunLaw (tn : (List (Option Exn) → Ans) → Nat → Sr → Sr) : Prop :=
  ∀ (body : List (Option Exn) → Ans) (g : List (Option Exn)) (m : Option (Option (String ⊕ Nat))) (s : Sr), Runs g m s →
    (∀ l x, body l = .err x → x.isStop = false) →
    ∀ n, (∀ k, k < n → body (g ++ gifts m k) = .yields) →
      (body (g ++ gifts m n) = .yields → Runs (g ++ gifts m n) none (tn body (n + 1) s)) ∧
      (body (g ++ gifts m n) ≠ .yields → ∀ more, Ended (body (g ++ gifts m n)) (tn body (n + 1 + more) s))

theorem turns_add (body : List (Option Exn) → Ans) (n k : Nat) (s : Sr) : turns body (n + k) s = turns body k (turns body n s) := by
  induction n generalizing s with
  | zero => simp [turns]
  | succ n ih => rw [Nat.succ_add]; exact ih _

theorem run_law : RunLaw turns := by
  intro body g m s h hs n
  induction n generalizing g m s with
  | zero =>
    intro _
    have := turn_spec body g m s h (hs _)
    refine ⟨fun hy => ?_, fun hy more => ?_⟩
    · have hy' : body (g ++ [next m]) = .yields := hy
      rw [hy'] at this; exact this
    · have hE : Ended (body (g ++ [next m])) (turn body s) := by
        have hy' : body (g ++ [next m]) ≠ .yields := hy
        split at this
        · contradiction
        · exact this
      rw [turns_add]
      show Ended _ (turns body more (turn body s))
      rw [turns_empty body more _ hE.2.1]; exact hE
  | succ n ih =>
    intro hk
    have h0 : body (g ++ [next m]) = .yields := hk 0 (Nat.succ_pos n)
    have := turn_spec body g m s h (hs _)
    rw [h0] at this
    have e : ∀ k, (g ++ [next m]) ++ gifts none k = g ++ gifts m (k + 1) := by
      intro k; simp [gifts, next, List.replicate_succ]
    have := ih _ none _ this (fun k hk' => by rw [e]; exact hk (k + 1) (by omega))
    rw [e] at this
    refine ⟨fun hy => this.1 hy, fun hy more => ?_⟩
    have := this.2 hy more
    rwa [show n + 1 + 1 + more = (n + 1 + more) + 1 from by omega]

/-- **A cancel** of a running task is `True`, and is what the coroutine is given at the next turn; of several, the last. An `uncancel` that makes the count
zero takes it back; one that leaves a count does not. -/
def CancelLaw (can : Ops Nat Loop → Option (String ⊕ Nat) → T Nat Loop Bool) (un : T Nat Loop Int) : Prop :=
  ∀ (body : List (Option Exn) → Ans) (g : List (Option Exn)) (m : Option (Option (String ⊕ Nat))) (s : Sr) (msg : Option (String ⊕ Nat)), Runs g m s →
    (can (plain body) msg s).2.toOption = some true ∧ Runs g (some msg) (can (plain body) msg s).1 ∧
    (s.rest.tk.cancels = 0 → Runs g none (un (can (plain body) msg s).1).1) ∧
    (s.rest.tk.cancels > 0 → Runs g (some msg) (un (can (plain body) msg s).1).1)

theorem cancel_law : CancelLaw cancel uncancel := by
  intro body g m s msg h
  rcases s with ⟨⟨loop, cb0, cbs, exc, etb, res, stb, cm, state, ltb, blk, ce, task, awb, aws⟩, exns, cur, tasks, ⟨⟨coro, ctx, name, fw, mc, ld, n⟩, others, l, c, k, ct, ⟨gi, q⟩⟩⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := h
  dsimp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
  subst h1 h2 h3 h4 h5 h6 h8 h9 h10 h12 h13 h14 h15 h16 h17
  refine ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, h7, rfl, rfl, rfl, fun x hx => by cases hx; rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun hn => ?_, fun hn => ?_⟩
  · dsimp only at hn; subst hn
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, h7, rfl, rfl, rfl, (fun x hx => by cases hx), rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have h0 : ∀ s1 : Sr, s1.rest.tk.cancels > 1 → uncancel s1 = _ := fun s1 h => (uncancel_spec s1).2.2.1 h
    rw [h0 _ (by show n + 1 > 1; dsimp only at hn; omega)]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, h7, rfl, rfl, rfl, (fun x hx => by cases hx; rfl), rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A new task on such a loop is a running one. -/
theorem init_runs (body : List (Option Exn) → Ans) :
    Runs [] none (init (plain body) 5 (some 1) .none .none false
      { fut := { task := some 0 }, exns := [], cur := 0, rest := { tk := {}, loop := some 1, others := fun _ => {}, rest := {} } }).1 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, (fun x hx => by cases hx), rfl, rfl, rfl, rfl, rfl, rfl⟩
  show [0].Nodup
  simp

def LoopLaw (tn : (List (Option Exn) → Ans) → Nat → Sr → Sr) (can : Ops Nat Loop → Option (String ⊕ Nat) → T Nat Loop Bool) (un : T Nat Loop Int) : Prop :=
  (∀ body, Runs [] none (init (plain body) 5 (some 1) .none .none false
    { fut := { task := some 0 }, exns := [], cur := 0, rest := { tk := {}, loop := some 1, others := fun _ => {}, rest := {} } }).1) ∧ RunLaw tn ∧ CancelLaw can un

theorem loop_law : LoopLaw turns cancel uncancel := ⟨init_runs, run_law, cancel_law⟩

/-- Turns that forget a cancel. -/
def turnsForget (body : List (Option Exn) → Ans) (n : Nat) (s : Sr) : Sr := turns body n (St.tk s { s.rest.tk with mustCancel := false })
/-- An `uncancel` that does not take the cancel back. -/
def unKeeps : T Nat Loop Int := do
  let m := (← get).rest.tk.mustCancel
  let r ← uncancel
  modTk fun t => { t with mustCancel := m }
  return r
def body0 : List (Option Exn) → Ans
  | [none] => .ret 3
  | _ => .err { cls := "E" }
theorem not_forget {can un} : ¬ LoopLaw turnsForget can un := fun h => by
  have r := (cancel_law body0 [] none _ none (init_runs body0)).2.1
  have := (h.2.1 body0 [] (some none) _ r (by
    intro l x hx; unfold body0 at hx; split at hx <;> cases hx; rfl) 0 (by omega)).2 (by unfold gifts next body0; simp) 0
  exact absurd this.2.2.2.2.1 (by decide)
theorem not_unKeeps {tn} : ¬ LoopLaw tn cancel unKeeps := fun h => by
  have := (h.2.2 body0 [] none _ none (init_runs body0)).2.2.1 rfl
  exact absurd this.must (by decide)
theorem not_cancelFalse {tn un} : ¬ LoopLaw tn (fun _ _ => pure false) un := fun h =>
  absurd (h.2.2 body0 [] none _ none (init_runs body0)).1 (by decide)

end PyLean.AsyncioFut.CTask
