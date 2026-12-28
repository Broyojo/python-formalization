import PyLean.TextLibs.Pdb.Stop
import PyLean.TextLibs.Pdb.ChainWrong
import PyLean.TextLibs.Bd.StepWrong

/-! The laws of Pdb/Stop.lean, wrong functions, and the statement of the entry -/

set_option linter.unusedSimpArgs false
namespace PyLean.TextLibs.Pdb

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T E err W numE dget dset ddel strip)

/-! ### set_trace and the handler of SIGINT -/
/-- `set_trace`, for a frame or None, which means the caller, and commands left out or given: they come behind the lines that wait. Within a dispatched event nothing else happens; else that of the Bdb, and what forget does. -/
def SetTraceLaw (p : Env → Nat → Option Nat → Option (List T) → C Unit) : Prop := ∀ env caller frame commands s,
  let s1 := { s with last := true, rc := match commands with | some c => s.rc ++ c | none => s.rc }
  (s.w.enter ≠ none → p env caller frame commands s = (.ok (), s1)) ∧
  (s.w.enter = none → (∀ f, frame = some f → p env caller frame commands s = forget env { s1 with w := Bd.setTrace (some caller) (some f) s.w }) ∧
    (frame = none → p env caller frame commands s = forget env { s1 with w := Bd.setTrace (some caller) (some caller) s.w }))
theorem trace_eq (env : Env) (c f m s) : setTraceP env c f m s =
    let s1 := { s with last := true, rc := match m with | some c => s.rc ++ c | none => s.rc }
    if s.w.enter ≠ none then (.ok (), s1) else forget env { s1 with w := Bd.setTrace (some c) (some (f.getD c)) s.w } := by
  unfold setTraceP
  cases m <;> simp only [then_eq, modify, get, Then, pure_eq] <;> by_cases h : s.w.enter = none <;> simp [h] <;> rfl
theorem setTrace_proven : SetTraceLaw setTraceP := fun env c f m s => by
  refine ⟨fun h => ?_, fun h => ⟨fun g e => ?_, fun e => ?_⟩⟩ <;> rw [trace_eq] <;> simp only
  · rw [if_pos h]
  · rw [if_neg (fun k => k h), e]; rfl
  · rw [if_neg (fun k => k h), e]; rfl
theorem setTrace_only {p} (L : SetTraceLaw p) : p = setTraceP := by
  funext env c f m s
  have l := L env c f m s; have r := setTrace_proven env c f m s
  by_cases h : s.w.enter = none
  · cases f with
    | none => rw [(l.2 h).2 rfl, (r.2 h).2 rfl]
    | some f => rw [(l.2 h).1 f rfl, (r.2 h).1 f rfl]
  · rw [l.1 h, r.1 h]
/-- `sigint_handler`: at the prompt a KeyboardInterrupt; else the message, set_step, and set_trace without commands. -/
def SigintLaw (p : Env → Nat → Option Nat → C Unit) : Prop := ∀ env self frame s,
  (s.allowInt = true → p env self frame s = (.error ⟨"KeyboardInterrupt", []⟩, s)) ∧
  (s.allowInt = false → p env self frame s = setTraceP env self frame none (let s1 := say (cs "\nProgram interrupted. (Use 'cont' to resume).") s; { s1 with w := Bd.setStep s.w }))
theorem sigint_proven : SigintLaw sigint := fun env g f s => by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> unfold sigint <;> rw [then_eq] <;> simp only [get, Then, h]
  · rfl
  · simp only [Bool.false_eq_true, if_false, then_eq, message_eq, modify, Then]; rfl
theorem sigint_only {p} (L : SigintLaw p) : p = sigint := by
  funext env g f s
  cases h : s.allowInt with
  | true => rw [(L env g f s).1 h, (sigint_proven env g f s).1 h]
  | false => rw [(L env g f s).2 h, (sigint_proven env g f s).2 h]

/-! ### What the Bdb calls. inter is self.interaction, which may do and raise anything. -/
def CallLaw (p : Bd.Dbg → Inter → Nat → C Unit) : Prop := ∀ d inter f s,
  ((s.waitMain = true ∨ Bd.stopHere d f s.w = false) → p d inter f s = (.ok (), s)) ∧
  (s.waitMain = false → Bd.stopHere d f s.w = true → p d inter f s = inter (some f) (.inl none) (say (cs "--Call--") s))
theorem call_proven : CallLaw userCall := fun d inter f s => by
  refine ⟨fun h => ?_, fun h h1 => ?_⟩ <;> unfold userCall <;> rw [then_eq] <;> simp only [get, Then]
  · rcases h with h | h
    · simp only [h, if_true]; rfl
    · cases h1 : s.waitMain <;> simp only [h, h1, Bool.false_eq_true, if_false, if_true] <;> rfl
  · simp only [h, h1, Bool.false_eq_true, if_false, if_true, then_eq, message_eq, Then, pure_eq]
theorem call_only {p} (L : CallLaw p) : p = userCall := by
  funext d inter f s
  have l := L d inter f s; have r := call_proven d inter f s
  cases h : s.waitMain with
  | true => rw [l.1 (.inl h), r.1 (.inl h)]
  | false => cases h1 : Bd.stopHere d f s.w with
    | false => rw [l.1 (.inr h1), r.1 (.inr h1)]
    | true => rw [l.2 h h1, r.2 h h1]
/-- A stop at a line: with trace_opcodes and no line number, set_stepinstr; else the commands of the breakpoint and interaction -/
def LineStop (env : Env) (inter : Inter) (f : Nat) (s : P) (y : Res) : Prop :=
  (s.w.opcodes = true → env.noLine f = true → y = (.ok (), { s with w := Bd.setStepinstr s.w })) ∧
  ((s.w.opcodes = false ∨ env.noLine f = false) → y = Then (bpCommands s) fun _ => inter (some f) (.inl none))
/-- `user_line`: as long as the main file was not met, only a line of that file is a stop, and the waiting is over then. -/
def UserLineLaw (p : Env → Inter → Nat → C Unit) : Prop := ∀ env inter f s,
  (s.waitMain = false → LineStop env inter f s (p env inter f s)) ∧
  (s.waitMain = true → ∀ file w, Bd.canonic (s.w.fr f).code.file s.w = (file, w) →
    (s.main ≠ file → p env inter f s = (.ok (), { s with w := w })) ∧ (s.main = file → LineStop env inter f { s with w := w, waitMain := false } (p env inter f s)))
def lineGo (env : Env) (inter : Inter) (f : Nat) (s : P) : Res := if s.w.opcodes = true ∧ env.noLine f = true then (.ok (), { s with w := Bd.setStepinstr s.w }) else Then (bpCommands s) fun _ => inter (some f) (.inl none)
theorem lineStop_iff {env inter f s y} : LineStop env inter f s y ↔ y = lineGo env inter f s := by
  unfold LineStop lineGo
  cases s.w.opcodes <;> cases env.noLine f <;> simp
theorem userLine_eq (env : Env) (inter f s) : userLine env inter f s = if s.waitMain = true then (let r := Bd.canonic (s.w.fr f).code.file s.w; if s.main ≠ r.1 then (.ok (), { s with w := r.2 }) else lineGo env inter f { s with w := r.2, waitMain := false }) else lineGo env inter f s := by
  have go : ∀ s, (do if (← get).w.opcodes = true ∧ env.noLine f = true then modify fun s => { s with w := Bd.setStepinstr s.w } else do bpCommands; inter (some f) (.inl none) : C Unit) s = lineGo env inter f s := fun s => by
    unfold lineGo; rw [then_eq]; simp only [get, Then]
    by_cases h : s.w.opcodes = true ∧ env.noLine f = true
    · rw [if_pos h, if_pos h]; rfl
    · rw [if_neg h, if_neg h]; rfl
  unfold userLine
  rw [then_eq]; simp only [get, Then]
  by_cases h : s.waitMain = true
  · rw [if_pos h, if_pos h]
    by_cases h1 : s.main = (Bd.canonic (s.w.fr f).code.file s.w).1
    · simp only [then_eq, modify, Then, h1, ne_eq, not_true_eq_false, if_false]; exact go _
    · simp only [then_eq, modify, Then, h1, ne_eq, not_false_eq_true, if_true]; rfl
  · rw [if_neg h, if_neg h]; exact go s
theorem userLine_proven : UserLineLaw userLine := fun env inter f s => by
  refine ⟨fun h => ?_, fun h file w h1 => ⟨fun h2 => ?_, fun h2 => ?_⟩⟩
  · rw [lineStop_iff, userLine_eq, if_neg (by simp [h])]
  · rw [userLine_eq, if_pos h, h1]; simp only; rw [if_pos h2]
  · rw [lineStop_iff, userLine_eq, if_pos h, h1]; simp only; rw [if_neg (fun k => k h2)]
theorem userLine_only {p} (L : UserLineLaw p) : p = userLine := by
  funext env inter f s
  have l := L env inter f s; have r := userLine_proven env inter f s
  cases h : s.waitMain with
  | false => rw [lineStop_iff.1 (l.1 h), lineStop_iff.1 (r.1 h)]
  | true =>
    have l := l.2 h _ _ rfl; have r := r.2 h _ _ rfl
    by_cases h1 : s.main = (Bd.canonic (s.w.fr f).code.file s.w).1
    · rw [lineStop_iff.1 (l.2 h1), lineStop_iff.1 (r.2 h1)]
    · rw [l.1 h1, r.1 h1]
/-- What is written into f_locals of a frame -/
def putLoc (f : Nat) (k : T) (v : List Nat) (c : List (Nat × List (T × List Nat))) : List (Nat × List (T × List Nat)) := dset f (dset k v ((dget f c).getD [])) c
def UserReturnLaw (p : Env → Inter → Nat → Nat → C Unit) : Prop := ∀ env inter f v s,
  (s.waitMain = true → p env inter f v s = (.ok (), s)) ∧
  (s.waitMain = false → p env inter f v s = inter (some f) (.inl none) (say (cs "--Return--") { s with locs := putLoc f (cs "__return__") [v] s.locs, conv := putConv env f (cs "_retval") v s.conv }))
theorem userReturn_proven : UserReturnLaw userReturn := fun env inter f v s => by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> unfold userReturn <;> rw [then_eq] <;> simp only [get, Then]
  · rw [if_pos h]; rfl
  · rw [if_neg (by simp [h])]; simp only [then_eq, message_eq, modify, Then, setLoc, setConv, pure_eq]; rfl
theorem userReturn_only {p} (L : UserReturnLaw p) : p = userReturn := by
  funext env inter f v s
  cases h : s.waitMain with
  | true => rw [(L env inter f v s).1 h, (userReturn_proven env inter f v s).1 h]
  | false => rw [(L env inter f v s).2 h, (userReturn_proven env inter f v s).2 h]
/-- `user_exception`: the pair and the value are kept before the text of the exception is made, which can raise. 'Internal ' stands for a StopIteration without a traceback. -/
def ExceptionLaw (p : Env → Inter → Nat → Bool → Nat → Nat → Option (List TbE) → C Unit) : Prop := ∀ env inter f stop ty v tb s,
  (s.waitMain = true → p env inter f stop ty v tb s = (.ok (), s)) ∧
  (s.waitMain = false →
    let s1 := { tock s with locs := putLoc f (cs "__exception__") [ty, v] s.locs, conv := putConv env f (cs "_exception") v s.conv }
    (∀ r, env.excLines s.tick v = .error r → p env inter f stop ty v tb s = (.error r.e, s1)) ∧
    ∀ l, env.excLines s.tick v = .ok l →
      ((tb = none ∧ stop = true) → p env inter f stop ty v tb s = inter (some f) (.inl tb) (say (cs "Internal " ++ formatExc l) s1)) ∧
      ((tb ≠ none ∨ stop = false) → p env inter f stop ty v tb s = inter (some f) (.inl tb) (say (formatExc l) s1)))
theorem exc_eq (env : Env) (inter f stop ty v tb s) (h : s.waitMain = false) : userException env inter f stop ty v tb s =
    let s1 := { tock s with locs := putLoc f (cs "__exception__") [ty, v] s.locs, conv := putConv env f (cs "_exception") v s.conv }
    match env.excLines s.tick v with
    | .error r => (.error r.e, s1)
    | .ok l => inter (some f) (.inl tb) (say ((if tb.isNone = true ∧ stop = true then cs "Internal " else []) ++ formatExc l) s1) := by
  unfold userException
  rw [then_eq]; simp only [get, Then]; rw [if_neg (by simp [h])]; simp only [then_eq, message_eq, modify, Then, setLoc, setConv, pure_eq, ask]
  show Then (orRaise (env.excLines s.tick v) _) _ = _
  cases env.excLines s.tick v with
  | error r => rfl
  | ok l => simp only [orRaise, pure_eq, Then, message_eq]; try rfl
theorem exception_proven : ExceptionLaw userException := fun env inter f stop ty v tb s => by
  refine ⟨fun h => ?_, fun h => ⟨fun r h1 => ?_, fun l h1 => ⟨fun h2 => ?_, fun h2 => ?_⟩⟩⟩
  · unfold userException; rw [then_eq]; simp only [get, Then, h]; rfl
  all_goals rw [exc_eq _ _ _ _ _ _ _ _ h, h1]
  all_goals simp only
  · rw [if_pos ⟨by simp [h2.1], h2.2⟩]
  · rw [if_neg (by rintro ⟨a, b⟩; rcases h2 with h2 | h2; exact h2 (Option.isNone_iff_eq_none.1 a); simp [h2] at b)]; rfl
theorem exception_only {p} (L : ExceptionLaw p) : p = userException := by
  funext env inter f stop ty v tb s
  have l := L env inter f stop ty v tb s; have r := exception_proven env inter f stop ty v tb s
  cases h : s.waitMain with
  | true => rw [l.1 h, r.1 h]
  | false =>
    have l := l.2 h; have r := r.2 h
    cases h1 : env.excLines s.tick v with
    | error e => rw [l.1 e h1, r.1 e h1]
    | ok t =>
      by_cases h2 : tb = none ∧ stop = true
      · rw [(l.2 t h1).1 h2, (r.2 t h1).1 h2]
      · have h3 : tb ≠ none ∨ stop = false := by cases tb <;> cases stop <;> simp_all
        rw [(l.2 t h1).2 h3, (r.2 t h1).2 h3]

/-! ### interaction -/
/-- `_get_asyncio_task`: a RuntimeError means no task. -/
def TaskLaw (p : Env → C (Option Nat)) : Prop := ∀ env s, (∀ t, env.taskNow = .ok t → p env s = (.ok t, s)) ∧ ∀ e, (env.taskNow = .error (e, true) → p env s = (.ok none, s)) ∧ (env.taskNow = .error (e, false) → p env s = (.error e, s))
theorem task_proven : TaskLaw asyncTask := fun env s => by
  refine ⟨fun t h => ?_, fun e => ⟨fun h => ?_, fun h => ?_⟩⟩ <;> unfold asyncTask <;> rw [h] <;> rfl
theorem task_only {p} (L : TaskLaw p) : p = asyncTask := by
  funext env s
  rcases h : env.taskNow with ⟨e, _ | _⟩ | t
  · rw [((L env s).2 e).2 h, ((task_proven env s).2 e).2 h]
  · rw [((L env s).2 e).1 h, ((task_proven env s).2 e).1 h]
  · rw [(L env s).1 t h, (task_proven env s).1 t h]
/-- The handler of SIGINT before the prompt: one that is there and is true comes back, once. A ValueError of signal.signal leaves it for the next time, another exception goes on. A handler that is not true (SIG_DFL) does not come back. -/
def Given (env : Env) (s : P) (y : Res) : Prop :=
  ((s.previous = none ∨ ∃ h, s.previous = some h ∧ env.falsy h = true) → y = (.ok (), s)) ∧
  ∀ h, s.previous = some h → env.falsy h = false →
    (env.sigErr = none → y = (.ok (), { s with handler := h, previous := none })) ∧
    ∀ e, env.sigErr = some e → (e.cls = "ValueError" → y = (.ok (), s)) ∧ (e.cls ≠ "ValueError" → y = (.error e, s))
theorem given_ok (env s) : Given env s (giveBack env s) := by
  refine ⟨fun h => ?_, fun h h1 h2 => ⟨fun h3 => ?_, fun e h3 => ⟨fun h4 => ?_, fun h4 => ?_⟩⟩⟩ <;> unfold giveBack <;> rw [then_eq] <;> simp only [get, Then]
  · rcases h with h | ⟨h, h1, h2⟩
    · rw [h]; rfl
    · rw [h1]; simp only [h2, if_true]; rfl
  · rw [h1]; simp only [h2, h3, Bool.false_eq_true, if_false]; rfl
  · rw [h1]; simp only [h2, h3, h4, Bool.false_eq_true, if_false, if_true]; rfl
  · rw [h1]; simp only [h2, h3, h4, Bool.false_eq_true, if_false]; rfl
theorem given_unique {env s y} (h : Given env s y) : y = giveBack env s := by
  have g := given_ok env s
  cases h1 : s.previous with
  | none => rw [h.1 (.inl h1), g.1 (.inl h1)]
  | some a => cases h2 : env.falsy a with
    | true => rw [h.1 (.inr ⟨a, h1, h2⟩), g.1 (.inr ⟨a, h1, h2⟩)]
    | false => cases h3 : env.sigErr with
      | none => rw [(h.2 a h1 h2).1 h3, (g.2 a h1 h2).1 h3]
      | some e => by_cases h4 : e.cls = "ValueError"
                  · rw [((h.2 a h1 h2).2 e h3).1 h4, ((g.2 a h1 h2).2 e h3).1 h4]
                  · rw [((h.2 a h1 h2).2 e h3).2 h4, ((g.2 a h1 h2).2 e h3).2 h4]
/-- The queue without the command that prints the entry, when that is still the last one -/
def unasked (q : List T) : List T := match q.reverse with | c :: r => if c = statusCmd then r.reverse else q | [] => []
/-- The stop itself: setup, the command that prints the entry behind the queue, the loop, and forget. What the loop raises goes on, without forget. -/
def During (env : Env) (loop : C Unit) (f : Option Nat) (tb : Option (List TbE)) : C Unit := fun s =>
  Then (setup env f tb s) fun _ s => Then (loop { s with queue := s.queue ++ [statusCmd] }) fun _ s => forget env { s with queue := unasked s.queue }
theorem during_eq (env loop f tb) : stopped env loop f tb = During env loop f tb := by
  funext s
  unfold stopped During
  rw [then_eq]; congr 1; funext _ s; rw [then_eq]; simp only [modify, Then]; rw [then_eq]
  show Then (loop _) _ = Then (loop _) _
  congr 1; funext _ s; rw [then_eq]; simp only [modify, Then]
  congr 1
  unfold unasked
  rcases s.queue.eq_nil_or_concat with h | ⟨q, c, h⟩
  · rw [h]; simp only [ne_eq, not_true_eq_false, false_and, if_false, List.reverse_nil]; rw [← h]
  · have h : s.queue = q ++ [c] := by simpa using h
    rw [h]
    by_cases k : c = statusCmd
    · simp [k]
    · simp [k]; rw [← h]
/-- `interaction`, for any loop: the handler, the task, the chain and the traceback, and the stop with the exceptions held -/
def InteractionLaw (p : Env → C Unit → Option Nat → Option (List TbE) ⊕ Nat → C Unit) : Prop := ∀ env loop f x s y, Given env s y →
  (∀ e s1, y = (.error e, s1) → p env loop f x s = (.error e, s1)) ∧
  ∀ s1, y = (.ok (), s1) →
    (∀ e s2, asyncTask env s1 = (.error e, s2) → p env loop f x s = (.error e, s2)) ∧
    ∀ t s2, asyncTask env s1 = (.ok t, s2) →
      (∀ e s3, tbAndExceptions env x { s2 with task := t } = (.error e, s3) → p env loop f x s = (.error e, s3)) ∧
      ∀ l tb s3, tbAndExceptions env x { s2 with task := t } = (.ok (l, tb), s3) →
        ((∃ n, x = .inr n) → tb = none → p env loop f x s = (.error (err "AssertionError" (cs "main exception must have a traceback")), s3)) ∧
        (((∃ t, x = .inl t) ∨ tb ≠ none) → p env loop f x s = hold l (During env loop f tb) s3)
theorem interaction_proven : InteractionLaw interaction := fun env loop f x s y G => by
  have G := given_unique G; subst G
  refine ⟨fun e s1 h => ?_, fun s1 h => ⟨fun e s2 h1 => ?_, fun t s2 h1 => ⟨fun e s3 h2 => ?_, fun l tb s3 h2 => ⟨fun h3 h4 => ?_, fun h3 => ?_⟩⟩⟩⟩ <;> unfold interaction <;> rw [then_eq, h] <;> simp only [Then]
  all_goals rw [then_eq, h1]; simp only [Then]
  all_goals rw [then_eq]; simp only [modify, Then]; rw [then_eq, h2]; simp only [Then]
  · obtain ⟨n, e⟩ := h3; subst e; subst h4; rfl
  · rw [if_neg (by rintro ⟨a, b⟩; rcases h3 with ⟨t, e⟩ | h3; (subst e; cases a); exact h3 (Option.isNone_iff_eq_none.1 b)), during_eq]
theorem interaction_only {p} (L : InteractionLaw p) : p = interaction := by
  funext env loop f x s
  have l := L env loop f x s _ (given_ok env s); have r := interaction_proven env loop f x s _ (given_ok env s)
  rcases h : giveBack env s with ⟨e | _, s1⟩
  · rw [l.1 e s1 h, r.1 e s1 h]
  have l := l.2 s1 h; have r := r.2 s1 h
  rcases h1 : asyncTask env s1 with ⟨e | t, s2⟩
  · rw [l.1 e s2 h1, r.1 e s2 h1]
  have l := l.2 t s2 h1; have r := r.2 t s2 h1
  rcases h2 : tbAndExceptions env x { s2 with task := t } with ⟨e | ⟨c, tb⟩, s3⟩
  · rw [l.1 e s3 h2, r.1 e s3 h2]
  have l := l.2 c tb s3 h2; have r := r.2 c tb s3 h2
  cases x with
  | inl a => rw [l.2 (.inl ⟨a, rfl⟩), r.2 (.inl ⟨a, rfl⟩)]
  | inr n => cases tb with
    | none => rw [l.1 ⟨n, rfl⟩ rfl, r.1 ⟨n, rfl⟩ rfl]
    | some a => rw [l.2 (.inr (by simp)), r.2 (.inr (by simp))]

/-! ### Wrong functions -/
structure Stopped (α : Type) where
  rest : Held α
  locs : List (Nat × List (T × List Nat))
  flags : Bool × Bool × Bool × Bool
  handler : Nat
  previous : Option Nat
  enter : Option Nat
  cache : List (T × T)
  on : Bool
  frames : List (Bool × Bool × Bool)
  deriving DecidableEq
def stopS {α : Type} (x : Except E α × P) : Stopped α :=
  let s := x.2
  ⟨heldS x, s.locs, (s.waitMain, s.last, s.allowInt, s.w.opcodes), s.handler, s.previous, s.w.enter, s.w.cache, s.w.on.isSome, [0, 1, 2].map fun i => ((s.w.fr i).trace, (s.w.fr i).ops, (s.w.fr i).lns)⟩
/-- 1 raises, 2 has no line; the handler 7 is not true. -/
def V3 : Env := { V2 with
  excLines := fun _ n => if n = 1 then .error RV else .ok [cs "X\n"]
  noLine := fun f => f = 2
  falsy := fun h => h = 7
  taskNow := .ok (some 60) }
def Z6 : P := { Z3 with w := { Z3.w with enter := none, stopf := none, opcodes := true, current := some 1 }, cmds := [(1, [cs "p x"])], previous := some 3 }
/-- The main file was not met. -/
def Z7 : P := { Z6 with waitMain := true, main := cs "/a.py" }
def interZ : Inter := fun f x => message (cs "i" ++ Bd.num (f.getD 9) ++ (match x with | .inl none => cs "n" | .inl (some l) => Bd.num l.length | .inr n => cs "x" ++ Bd.num n))
def dZ : Bd.Dbg := Bd.dGo
theorem setTrace_wrong {p : Env → Nat → Option Nat → Option (List T) → C Unit} (f m) (s) (h : stopS (p V3 1 f m s) ≠ stopS (setTraceP V3 1 f m s)) : ¬SetTraceLaw p := fun L => h (by rw [setTrace_only L])
/-- The frame is not read -/
theorem setTrace_wrong1 : ¬SetTraceLaw (fun env c _ => setTraceP env c none) := setTrace_wrong (some 0) none Z6 (by decide +kernel)
/-- The commands take the place of the lines that wait -/
theorem setTrace_wrong2 : ¬SetTraceLaw (fun env c f m s => match setTraceP env c f m s with | (r, s') => (r, { s' with rc := m.getD s.rc })) := setTrace_wrong none (some [cs "p 1"]) Z6 (by decide +kernel)
/-- Only that of the Bdb, with its own reset -/
theorem setTrace_wrong3 : ¬SetTraceLaw (fun env c f m s => match setTraceP env c f m s with | (r, s') => (r, { s' with conv := s.conv })) := setTrace_wrong none none { Z6 with cur := some 1 } (by decide +kernel)
/-- Within an event it goes on -/
theorem setTrace_wrong4 : ¬SetTraceLaw (fun env c f m s => setTraceP env c f m { s with w := { s.w with enter := none } }) := setTrace_wrong none none { Z6 with w := { Z6.w with enter := some 1 } } (by decide +kernel)
theorem sigint_wrong {p : Env → Nat → Option Nat → C Unit} (s) (h : stopS (p V3 1 (some 0) s) ≠ stopS (sigint V3 1 (some 0) s)) : ¬SigintLaw p := fun L => h (by rw [sigint_only L])
/-- No KeyboardInterrupt at the prompt -/
theorem sigint_wrong1 : ¬SigintLaw (fun env g f s => match sigint env g f { s with allowInt := false } with | (r, s') => (r, { s' with allowInt := s.allowInt })) := sigint_wrong { Z6 with allowInt := true } (by decide +kernel)
/-- The frame of the handler, not the one that was interrupted -/
theorem sigint_wrong2 : ¬SigintLaw (fun env g _ => sigint env g none) := sigint_wrong Z6 (by decide +kernel)
/-- Nothing is said -/
theorem sigint_wrong3 : ¬SigintLaw (fun env g f s => match sigint env g f s with | (r, s') => (r, { s' with out := s.out })) := sigint_wrong Z6 (by decide +kernel)
theorem call_wrong {p : Bd.Dbg → Inter → Nat → C Unit} (s) (h : stopS (p dZ interZ 1 s) ≠ stopS (userCall dZ interZ 1 s)) : ¬CallLaw p := fun L => h (by rw [call_only L])
/-- stop_here is not asked -/
theorem call_wrong1 : ¬CallLaw (fun _ inter f s => if s.waitMain = true then (.ok (), s) else inter (some f) (.inl none) (say (cs "--Call--") s)) := call_wrong { Z6 with w := { Z6.w with stopf := some 0 } } (by decide +kernel)
/-- It does not wait for the main file -/
theorem call_wrong2 : ¬CallLaw (fun d inter f s => userCall d inter f { s with waitMain := false }) := call_wrong Z7 (by decide +kernel)
/-- interaction is not told the frame -/
theorem call_wrong3 : ¬CallLaw (fun d inter f => userCall d (fun _ => inter none) f) := call_wrong Z6 (by decide +kernel)
theorem userLine_wrong {p : Env → Inter → Nat → C Unit} (f s) (h : stopS (p V3 interZ f s) ≠ stopS (userLine V3 interZ f s)) : ¬UserLineLaw p := fun L => h (by rw [userLine_only L])
/-- A line in another file ends the waiting -/
theorem userLine_wrong1 : ¬UserLineLaw (fun env inter f s => userLine env inter f { s with waitMain := false }) := userLine_wrong 1 { Z7 with main := cs "/b.py" } (by decide +kernel)
/-- The waiting goes on -/
theorem userLine_wrong2 : ¬UserLineLaw (fun env inter f s => match userLine env inter f s with | (r, s') => (r, { s' with waitMain := s.waitMain })) := userLine_wrong 1 Z7 (by decide +kernel)
/-- It stops where there is no line -/
theorem userLine_wrong3 : ¬UserLineLaw (fun env => userLine { env with noLine := fun _ => false }) := userLine_wrong 2 Z6 (by decide +kernel)
/-- The commands of the breakpoint are left out -/
theorem userLine_wrong4 : ¬UserLineLaw (fun env inter f s => match userLine env inter f { s with cmds := [] } with | (r, s') => (r, { s' with cmds := s.cmds })) := userLine_wrong 1 Z6 (by decide +kernel)
theorem userReturn_wrong {p : Env → Inter → Nat → Nat → C Unit} (s) (h : stopS (p V3 interZ 1 8 s) ≠ stopS (userReturn V3 interZ 1 8 s)) : ¬UserReturnLaw p := fun L => h (by rw [userReturn_only L])
/-- `__return__` is not kept -/
theorem userReturn_wrong1 : ¬UserReturnLaw (fun env inter f v s => match userReturn env inter f v s with | (r, s') => (r, { s' with locs := s.locs })) := userReturn_wrong Z6 (by decide +kernel)
/-- `$_retval` is not kept -/
theorem userReturn_wrong2 : ¬UserReturnLaw (fun env inter f v s => match userReturn env inter f v s with | (r, s') => (r, { s' with conv := s.conv })) := userReturn_wrong Z6 (by decide +kernel)
/-- It does not wait for the main file -/
theorem userReturn_wrong3 : ¬UserReturnLaw (fun env inter f v s => userReturn env inter f v { s with waitMain := false }) := userReturn_wrong Z7 (by decide +kernel)
theorem exception_wrong {p : Env → Inter → Nat → Bool → Nat → Nat → Option (List TbE) → C Unit} (v tb) (h : stopS (p V3 interZ 1 true 1 v tb Z6) ≠ stopS (userException V3 interZ 1 true 1 v tb Z6)) : ¬ExceptionLaw p := fun L => h (by rw [exception_only L])
/-- 'Internal ' for any StopIteration -/
theorem exception_wrong1 : ¬ExceptionLaw (fun env inter f stop ty v tb => userException env (fun g _ => inter g (.inl tb)) f stop ty v none) := exception_wrong 2 (some []) (by decide +kernel)
/-- The traceback is not handed on -/
theorem exception_wrong2 : ¬ExceptionLaw (fun env inter => userException env (fun g _ => inter g (.inl none))) := exception_wrong 2 (some []) (by decide +kernel)
/-- An exception of the text is passed over -/
theorem exception_wrong3 : ¬ExceptionLaw (fun env inter f stop ty v tb s => match userException env inter f stop ty v tb s with | (.error _, s) => (.ok (), s) | r => r) := exception_wrong 1 none (by decide +kernel)
/-- Nothing is kept when the text raises -/
theorem exception_wrong4 : ¬ExceptionLaw (fun env inter f stop ty v tb s => match userException env inter f stop ty v tb s with | (.error e, s') => (.error e, { s' with locs := s.locs, conv := s.conv }) | r => r) := exception_wrong 1 none (by decide +kernel)
theorem task_wrong {p : Env → C (Option Nat)} (t) (h : stopS (p { V3 with taskNow := t } Z6) ≠ stopS (asyncTask { V3 with taskNow := t } Z6)) : ¬TaskLaw p := fun L => h (by rw [task_only L])
/-- A RuntimeError goes on -/
theorem task_wrong1 : ¬TaskLaw (fun env => match env.taskNow with | .ok t => pure t | .error (e, _) => raise e) := task_wrong (.error (⟨"RuntimeError", []⟩, true)) (by decide +kernel)
/-- Every exception is passed over -/
theorem task_wrong2 : ¬TaskLaw (fun env => match env.taskNow with | .ok t => pure t | .error _ => pure none) := task_wrong (.error (⟨"ValueError", []⟩, false)) (by decide +kernel)
/-- Never a task -/
theorem task_wrong3 : ¬TaskLaw (fun _ => pure none) := task_wrong (.ok (some 1)) (by decide +kernel)
theorem interaction_wrong {p : Env → C Unit → Option Nat → Option (List TbE) ⊕ Nat → C Unit} (loop x s) (h : stopS (p V3 loop (some 1) x s) ≠ stopS (interaction V3 loop (some 1) x s)) : ¬InteractionLaw p := fun L => h (by rw [interaction_only L])
/-- The handler of SIGINT stays that of pdb -/
theorem interaction_wrong1 : ¬InteractionLaw (fun env loop f x s => match interaction env loop f x { s with previous := none } with | (r, s') => (r, { s' with previous := s.previous })) := interaction_wrong (pure ()) (.inl none) Z6 (by decide +kernel)
/-- SIG_DFL comes back too -/
theorem interaction_wrong2 : ¬InteractionLaw (fun env => interaction { env with falsy := fun _ => false }) := interaction_wrong (pure ()) (.inl none) { Z6 with previous := some 7 } (by decide +kernel)
/-- An exception without a traceback is taken -/
theorem interaction_wrong3 : ¬InteractionLaw (fun env loop f x => interaction { env with tb := fun n => some ((env.tb n).getD []) } loop f x) := interaction_wrong (pure ()) (.inr 2) Z6 (by decide +kernel)
/-- The command that prints the entry stays in the queue -/
theorem interaction_wrong4 : ¬InteractionLaw (fun env loop f x s => match interaction env loop f x s with | (r, s') => (r, { s' with queue := s'.queue ++ [statusCmd] })) := interaction_wrong (pure ()) (.inl none) Z6 (by decide +kernel)
/-- forget also when the loop raises -/
theorem interaction_wrong5 : ¬InteractionLaw (fun env loop f x s => match interaction env loop f x s with | (.error e, s') => (.error e, (forget env s').2) | r => r) := interaction_wrong (raise RV.e) (.inl none) Z6 (by decide +kernel)
def EventsHere : Prop := SetTraceLaw setTraceP ∧ SigintLaw sigint ∧ CallLaw userCall ∧ UserLineLaw userLine ∧ UserReturnLaw userReturn ∧ ExceptionLaw userException
theorem eventsHere : EventsHere := ⟨setTrace_proven, sigint_proven, call_proven, userLine_proven, userReturn_proven, exception_proven⟩
def InteractionHere : Prop := TaskLaw asyncTask ∧ InteractionLaw interaction
theorem interactionHere : InteractionHere := ⟨task_proven, interaction_proven⟩
end PyLean.TextLibs.Pdb
