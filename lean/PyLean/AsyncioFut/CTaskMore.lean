import PyLean.AsyncioFut.CTaskStep

/-!
The rest of the C `Task`: `Modules/_asynciomodule.c` 3.15.2, the finalizers (`:1661-1719`, `:2862-2922`), the wrapper of a step (`:2098-2177`),
`call_soon` (`:367-398`), the getters and setters, the methods that call a function of `asyncio.base_tasks`, `_make_cancelled_error`.
-/

namespace PyLean.AsyncioFut.CTask

open PyLean.AsyncioFut.CVal
open PyLean.AsyncioFut.Val (Status Ctx Exn Obj M pure_run bind_run)

section
variable {U R : Type} [DecidableEq U]

/-! ### The finalizers -/

/-- An entry of the dict that the exception handler gets. -/
inductive Item (U : Type) where
  | text (s : String)
  | exn (e : Nat)
  | obj (v : Option (Ob U))
  deriving DecidableEq

/-- `loop.call_exception_handler` as an attribute, the call of it, and `PyErr_FormatUnraisable` (which runs `sys.unraisablehook`). -/
structure Handler (U R : Type) where
  attr : Option U → T U R U
  call : U → List (String × Item U) → T U R Unit
  unraisable : Nat → U → T U R Unit

def report (H : Handler U R) (entries : List (String × Item U)) : T U R Unit := fun s =>
  match H.attr s.fut.loop s with
  | (s1, .error _) => (s1, .ok ())
  | (s1, .ok f) => match H.call f entries s1 with
    | (s2, .ok _) => (s2, .ok ())
    | (s2, .error e) => ((H.unraisable e f s2).1, .ok ())

def source (s : S U R) : List (String × Item U) := match s.fut.srcTb with
  | some v => [("source_traceback", .obj v)]
  | none => []

/-- `FutureObj_finalize`; `cls` is the name of the type. -/
def finalizeFut (H : Handler U R) (me : Nat) (cls : String) : T U R Unit := do
  if !(← get).fut.logTb then return
  modFut fun f => { f with logTb := false }
  let s ← get
  report H ([("message", .text (cls ++ " exception was never retrieved")), ("exception", match s.fut.exception with | some e => .exn e | none => .obj none),
    ("future", .obj (some (.fut me)))] ++ source s)

/-- `TaskObj_finalize`. -/
def finalizeTask (H : Handler U R) (me : Nat) (cls : String) : T U R Unit := do
  let s ← get
  if !(s.fut.state ≠ .pending || !s.rest.tk.logDestroy) then
    report H ([("message", .text "Task was destroyed but it is pending!"), ("task", .obj (some (.fut me)))] ++ source s)
  finalizeFut H me cls

/-! ### The wrapper of a step, and `call_soon` -/

/-- `TaskStepMethWrapper_new` and `__self__`: the wrapper is the task and the exception. -/
def wrapperNew (me : Nat) (exc : Option Nat) : Cb U := .step me exc
def wrapperSelf : Cb U → Option Nat
  | .step t _ => some t
  | _ => none
/-- A call of the wrapper with `nargs` positional arguments and `nkw` keywords. -/
def wrapperCall (P : Ops U R) (exc : Option Nat) (nargs nkw : Nat) : T U R (Option Bool) := do
  if nkw ≠ 0 then raiseNew "TypeError" "function takes no keyword arguments"
  if nargs ≠ 0 then raiseNew "TypeError" "function takes no positional arguments"
  step P exc

/-- An argument of `loop.call_soon`. -/
inductive Arg (U : Type) where
  | cb (c : Cb U)
  | ob (o : Ob U)
  deriving DecidableEq

/-- `call_soon` with a context: `loop.call_soon(func[, arg], context=ctx)`, whose result is dropped. The branch for no context (`:373-377`) has no caller. -/
def callSoon {V : Type} (meth : Option U → List (Arg U) → Ctx → T U R V) (loop : Option U) (func : Cb U) (arg : Option (Ob U)) (ctx : Ctx) : T U R Unit := do
  let _ ← meth loop (match arg with | some a => [.cb func, .ob a] | none => [.cb func]) ctx
  return ()

/-! ### Constants, and functions of `asyncio.base_tasks` and `asyncio.base_futures` -/

def setResultC (_ : Option (Ob U)) : T U R Unit := raiseNew "RuntimeError" "Task does not support set_result operation"
def setExceptionC (_ : Option (Ob U)) : T U R Unit := raiseNew "RuntimeError" "Task does not support set_exception operation"

/-- The functions that the module took when it was made (`:4309-4330`); `None` is `none`. -/
structure Helpers (U R : Type) where
  futureRepr : Nat → T U R String
  taskRepr : Nat → T U R String
  getStack : Nat → Option U → T U R (Option (Ob U))
  printStack : Nat → Option U → Option U → T U R (Option (Ob U))

def futureReprC (H : Helpers U R) (me : Nat) : T U R String := do
  ensureAlive
  H.futureRepr me
def taskReprC (H : Helpers U R) (me : Nat) : T U R String := H.taskRepr me
def getStackC (H : Helpers U R) (me : Nat) (limit : Option U := none) : T U R (Option (Ob U)) := H.getStack me limit
def printStackC (H : Helpers U R) (me : Nat) (limit file : Option U := none) : T U R (Option (Ob U)) := H.printStack me limit file

/-! ### What they do -/

/-- **The finalizers.** A task that is pending, with `_log_destroy_pending` true: the handler of the loop gets the message, the task, and the stack
if there is one. Then, and for a future: if `_log_traceback` is true it is reset, and the handler gets the message, the exception, the future and the stack.
No exception comes out: that of the attribute is dropped, that of the call goes to the unraisable hook. The two hypotheses leave out an object with
something to report and no loop: a task made by `__new__` alone, whose `_log_destroy_pending` was then set. -/
def FinalizeOf (F G : Handler U R → Nat → String → S U R → Res U (Ob U) (Cb U) (W U R) Unit) : Prop :=
  ∀ (H : Handler U R) (me : Nat) (cls : String) (s : S U R),
    (s.fut.state = .pending ∧ s.rest.tk.logDestroy = true → s.fut.loop ≠ none) → (s.fut.logTb = true → s.fut.loop ≠ none) →
    let tells (entries : List (String × Item U)) (s s' : S U R) : Prop :=
      (∀ s1 e, H.attr s.fut.loop s = (s1, .error e) → s' = s1) ∧
      ∀ s1 f, H.attr s.fut.loop s = (s1, .ok f) →
        (∀ s2 u, H.call f entries s1 = (s2, .ok u) → s' = s2) ∧ ∀ s2 e, H.call f entries s1 = (s2, .error e) → s' = (H.unraisable e f s2).1
    let stack := match s.fut.srcTb with | some v => [("source_traceback", Item.obj v)] | none => []
    (F H me cls s).2 = .ok () ∧ (G H me cls s).2 = .ok () ∧
    (s.fut.logTb = false → F H me cls s = (s, .ok ())) ∧
    (s.fut.logTb = true → ∀ e, s.fut.exception = some e →
      tells ([("message", .text (cls ++ " exception was never retrieved")), ("exception", .exn e), ("future", .obj (some (.fut me)))] ++ stack)
        (s.to { s.fut with logTb := false }) (F H me cls s).1) ∧
    (s.fut.state = .pending ∧ s.rest.tk.logDestroy = true → ∃ s1,
      tells ([("message", .text "Task was destroyed but it is pending!"), ("task", .obj (some (.fut me)))] ++ stack) s s1 ∧ G H me cls s = F H me cls s1) ∧
    (¬(s.fut.state = .pending ∧ s.rest.tk.logDestroy = true) → G H me cls s = F H me cls s)

theorem report_ok (H : Handler U R) (l : List (String × Item U)) (s : S U R) : report H l s = ((report H l s).1, .ok ()) := by
  unfold report
  rcases H.attr s.fut.loop s with ⟨s1, _ | f⟩
  · rfl
  · dsimp only; rcases H.call f l s1 with ⟨s2, _ | _⟩ <;> rfl

theorem report_tells (H : Handler U R) (l : List (String × Item U)) (s : S U R) :
    (∀ s1 e, H.attr s.fut.loop s = (s1, .error e) → (report H l s).1 = s1) ∧
      ∀ s1 f, H.attr s.fut.loop s = (s1, .ok f) →
        (∀ s2 u, H.call f l s1 = (s2, .ok u) → (report H l s).1 = s2) ∧ ∀ s2 e, H.call f l s1 = (s2, .error e) → (report H l s).1 = (H.unraisable e f s2).1 := by
  refine ⟨fun s1 e h => ?_, fun s1 f h => ⟨fun s2 u h2 => ?_, fun s2 e h2 => ?_⟩⟩
  · unfold report; rw [h]
  · unfold report; rw [h]; dsimp only; rw [h2]
  · unfold report; rw [h]; dsimp only; rw [h2]

theorem finalizeFut_ok (H : Handler U R) (me : Nat) (cls : String) (s : S U R) : (finalizeFut H me cls s).2 = .ok () := by
  unfold finalizeFut; rw [bind_run, get_run]; dsimp only
  cases s.fut.logTb
  · rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    rw [bind_run, modFut_run]; dsimp only; rw [bind_run, get_run]; dsimp only; rw [report_ok]

theorem finalizeTask_yes (H : Handler U R) (me : Nat) (cls : String) (s : S U R) (h : s.fut.state = .pending ∧ s.rest.tk.logDestroy = true) :
    finalizeTask H me cls s =
      finalizeFut H me cls (report H ([("message", .text "Task was destroyed but it is pending!"), ("task", .obj (some (.fut me)))] ++ source s) s).1 := by
  unfold finalizeTask; rw [bind_run, get_run]; dsimp only
  rw [if_pos (by rw [h.1, h.2]; rfl), bind_run, report_ok]

theorem finalizeTask_no (H : Handler U R) (me : Nat) (cls : String) (s : S U R) (h : ¬(s.fut.state = .pending ∧ s.rest.tk.logDestroy = true)) :
    finalizeTask H me cls s = finalizeFut H me cls s := by
  unfold finalizeTask; rw [bind_run, get_run]; dsimp only
  rw [if_neg]
  intro hc; apply h
  cases hs : s.fut.state <;> cases hd : s.rest.tk.logDestroy <;> simp_all

theorem finalize_spec : FinalizeOf (U := U) (R := R) finalizeFut finalizeTask := by
  intro H me cls s _ _
  refine ⟨finalizeFut_ok H me cls s, ?_, fun h => ?_, fun h e he => ?_, fun h => ⟨_, report_tells H _ s, finalizeTask_yes H me cls s h⟩, finalizeTask_no H me cls s⟩
  · by_cases h : s.fut.state = .pending ∧ s.rest.tk.logDestroy = true
    · rw [finalizeTask_yes H me cls s h]; exact finalizeFut_ok ..
    · rw [finalizeTask_no H me cls s h]; exact finalizeFut_ok ..
  · unfold finalizeFut; rw [bind_run, get_run]; dsimp only; rw [h]; rfl
  · have : finalizeFut H me cls s = report H ([("message", .text (cls ++ " exception was never retrieved")), ("exception", .exn e), ("future", .obj (some (.fut me)))] ++ source s)
        (s.to { s.fut with logTb := false }) := by
      unfold finalizeFut; rw [bind_run, get_run]; dsimp only
      rw [if_neg (by rw [h]; decide), bind_run, modFut_run]; dsimp only; rw [bind_run, get_run]; dsimp only [St.to]; rw [he]; rfl
    rw [this]; exact report_tells H _ _

/-- **The wrapper of a step and `call_soon`.** The wrapper keeps the task and the exception; `__self__` is the task; a call with a keyword is refused, then one with a
positional argument, and nothing is done; else it is a step. `loop.call_soon` gets the function, the argument if there is one, and the context as a keyword; its
result is dropped and its exception goes on. -/
def WrapperOf (mk : Nat → Option Nat → Cb U) (self : Cb U → Option Nat) (F : Ops U R → Option Nat → Nat → Nat → S U R → Res U (Ob U) (Cb U) (W U R) (Option Bool))
    (G : (Option U → List (Arg U) → Ctx → T U R Nat) → Option U → Cb U → Option (Ob U) → Ctx → T U R Unit) : Prop :=
  (∀ me exc, mk me exc = .step me exc ∧ self (mk me exc) = some me) ∧
  ∀ (P : Ops U R) (exc : Option Nat) (s : S U R),
    (∀ n k, k ≠ 0 → Raises "TypeError" [] (fun _ => "function takes no keyword arguments") s (F P exc n k s)) ∧
    (∀ n, n ≠ 0 → Raises "TypeError" [] (fun _ => "function takes no positional arguments") s (F P exc n 0 s)) ∧
    F P exc 0 0 s = step P exc s ∧
    ∀ meth loop func ctx,
      (Then (meth loop [.cb func] ctx s) (G meth loop func none ctx s) fun s1 _ => G meth loop func none ctx s = (s1, .ok ())) ∧
      ∀ a, Then (meth loop [.cb func, .ob a] ctx s) (G meth loop func (some a) ctx s) fun s1 _ => G meth loop func (some a) ctx s = (s1, .ok ())

theorem wrapper_spec : WrapperOf (U := U) (R := R) wrapperNew wrapperSelf wrapperCall callSoon := by
  refine ⟨fun me exc => ⟨rfl, rfl⟩, fun P exc s => ⟨fun n k hk => ?_, fun n hn => ?_, rfl, fun meth loop func ctx => ⟨?_, fun a => ?_⟩⟩⟩
  · unfold wrapperCall; rw [if_pos hk]; rfl
  · unfold wrapperCall; rw [if_neg (by decide), if_pos hn]; rfl
  · unfold callSoon; exact then_run fun s1 _ h => by rw [bind_run, h]; rfl
  · unfold callSoon; exact then_run fun s1 _ h => by rw [bind_run, h]; rfl

/-- **The fields.** Each getter gives its field and changes nothing; `None` for a field that is `NULL`. `get_name()` makes the text of a number and keeps
it. `set_name(v)` takes `str(v)` unless it is a `str`, and `_log_destroy_pending = v` the truth of it; if that raises nothing is changed. `_make_cancelled_error()` hands
out the exception that is kept, once; else makes one with the message. -/
def FieldsOf (logD mustC : S U R → Res U (Ob U) (Cb U) (W U R) Bool) (coro coro2 : S U R → Res U (Ob U) (Cb U) (W U R) (Option U))
    (waiter : S U R → Res U (Ob U) (Cb U) (W U R) (Option (Ob U))) (ctx : S U R → Res U (Ob U) (Cb U) (W U R) (Option Ctx))
    (name : S U R → Res U (Ob U) (Cb U) (W U R) (Option (Name U))) (setLog : T U R Bool → S U R → Res U (Ob U) (Cb U) (W U R) Unit)
    (setName : Ops U R → NameArg U → S U R → Res U (Ob U) (Cb U) (W U R) Unit) (make : S U R → Res U (Ob U) (Cb U) (W U R) Nat) : Prop :=
  ∀ s : S U R, let t := s.rest.tk
    logD s = (s, .ok t.logDestroy) ∧ mustC s = (s, .ok t.mustCancel) ∧ coro s = (s, .ok t.coro) ∧ coro2 s = (s, .ok t.coro) ∧
    waiter s = (s, .ok t.futWaiter) ∧ ctx s = (s, .ok t.context) ∧
    (∀ n, t.name = some (.num n) → let x : Name U := .text ("Task-" ++ toString n)
      name s = (St.tk s { t with name := some x }, .ok (some x))) ∧
    ((∀ n, t.name ≠ some (.num n)) → name s = (s, .ok t.name)) ∧
    (∀ truth, Then (truth s) (setLog truth s) fun s1 b => setLog truth s = (St.tk s1 { s1.rest.tk with logDestroy := b }, .ok ())) ∧
    (∀ P x, setName P (.text x) s = (St.tk s { t with name := some (.text x) }, .ok ())) ∧
    (∀ P, Then (P.str none s) (setName P .none s) fun s1 x => setName P .none s = (St.tk s1 { s1.rest.tk with name := some x }, .ok ())) ∧
    (∀ P o, Then (P.str (some o) s) (setName P (.other o) s) fun s1 x => setName P (.other o) s = (St.tk s1 { s1.rest.tk with name := some x }, .ok ())) ∧
    (∀ e, s.fut.cancelledExc = some e → make s = (s.to { s.fut with cancelledExc := none }, .ok e)) ∧
    (s.fut.cancelledExc = none → make s =
      ({ s with exns := s.exns ++ [{ cls := "CancelledError", args := match s.fut.cancelMsg with | none => [] | some m => [m] }] }, .ok s.exns.length))

theorem fields_spec : FieldsOf (U := U) (R := R) logDestroyGet mustCancelGet coroGet coroGet futWaiterGet contextGet nameGet logDestroySet nameSet makeCancelled := by
  intro s
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun n h => ?_, fun h => ?_, fun t => ?_, fun P x => rfl, fun P => ?_, fun P o => ?_, fun e h => ?_, fun h => ?_⟩
  · unfold nameGet; rw [bind_run, get_run]; dsimp only; rw [h]; rfl
  · unfold nameGet; rw [bind_run, get_run]; dsimp only
    cases hn : s.rest.tk.name with
    | none => rfl
    | some x => cases x with
      | num n => exact absurd hn (h n)
      | text t => rfl
      | obj u => rfl
  · unfold logDestroySet; exact then_run fun s1 b h => by rw [bind_run, h]; rfl
  · unfold nameSet; exact then_run fun s1 b h => by dsimp only; rw [bind_run, h]; rfl
  · unfold nameSet; exact then_run fun s1 b h => by dsimp only; rw [bind_run, h]; rfl
  · unfold makeCancelled; rw [bind_run, get_run]; dsimp only; rw [h]; rfl
  · unfold makeCancelled; rw [bind_run, get_run]; dsimp only; rw [h]; dsimp only; rw [bind_run, get_run]; dsimp only
    cases s.fut.cancelMsg <;> rfl

/-- **Constant bodies and calls of another function**: `set_result`, `set_exception`, `repr()`, `get_stack()`, `print_stack()`. -/
def ConstOf (setR setE : Option (Ob U) → S U R → Res U (Ob U) (Cb U) (W U R) Unit) (fr tr : Helpers U R → Nat → S U R → Res U (Ob U) (Cb U) (W U R) String)
    (gs : Helpers U R → Nat → Option U → S U R → Res U (Ob U) (Cb U) (W U R) (Option (Ob U)))
    (ps : Helpers U R → Nat → Option U → Option U → S U R → Res U (Ob U) (Cb U) (W U R) (Option (Ob U))) : Prop :=
  ∀ (s : S U R),
    (∀ v, setR v s = ({ s with exns := s.exns ++ [{ cls := "RuntimeError", args := [.inl "Task does not support set_result operation"] }] }, .error s.exns.length)) ∧
    (∀ v, setE v s = ({ s with exns := s.exns ++ [{ cls := "RuntimeError", args := [.inl "Task does not support set_exception operation"] }] }, .error s.exns.length)) ∧
    ∀ H me, (s.fut.loop ≠ none → fr H me s = H.futureRepr me s) ∧
      (s.fut.loop = none → fr H me s = ({ s with exns := s.exns ++ [{ cls := "RuntimeError", args := [.inl "Future object is not initialized."] }] }, .error s.exns.length)) ∧
      tr H me s = H.taskRepr me s ∧ (∀ l, gs H me l s = H.getStack me l s) ∧ ∀ l f, ps H me l f s = H.printStack me l f s

theorem const_spec : ConstOf (U := U) (R := R) setResultC setExceptionC futureReprC taskReprC
    (fun H me l => getStackC H me l) (fun H me l f => printStackC H me l f) := by
  refine fun s => ⟨fun _ => rfl, fun _ => rfl, fun H me => ⟨fun h => ?_, fun h => ?_, rfl, fun _ => rfl, fun _ _ => rfl⟩⟩
  · obtain ⟨l, h⟩ := Option.ne_none_iff_exists'.1 h
    unfold futureReprC; rw [bind_run, alive_ok h]
  · unfold futureReprC; rw [bind_run, alive_no h]; rfl

end

end PyLean.AsyncioFut.CTask
