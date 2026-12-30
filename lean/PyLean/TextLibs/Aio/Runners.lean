import PyLean.TextLibs.Aio.Groups

/-! Lib/asyncio/runners.py, CPython 3.15.2: Runner and run(), with their laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-! ### Runner (:50-167) -/
/-- a is self, debug and loop_factory. -/
def rnInit (a : V × Option V × Option V) : L V := do
  let _ ← sets a.1 "_state" (stT "CREATED"); let _ ← sets a.1 "_debug" (dflt a.2.1 .none); let _ ← sets a.1 "_loop_factory" (dflt a.2.2 .none); let _ ← sets a.1 "_loop" .none; let _ ← sets a.1 "_context" .none
  let _ ← sets a.1 "_interrupt_count" (.int 0); let _ ← sets a.1 "_set_event_loop" (.bool false); return .none
def RnInitAt (a : V × Option V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ d, Arg a.2.1 .none d → ∀ f, Arg a.2.2 .none f → Put a.1 "_state" (stT "CREATED") w s y fun s => Put a.1 "_debug" d w s y fun s => Put a.1 "_loop_factory" f w s y fun s => Put a.1 "_loop" .none w s y fun s =>
  Put a.1 "_context" .none w s y fun s => Put a.1 "_interrupt_count" (.int 0) w s y fun s => Put a.1 "_set_event_loop" (.bool false) w s y fun s => y = (.ok .none, s)
theorem rnInit_iff {a w s y} : RnInitAt a w s y ↔ Gives (rnInit a) w s y := by unfold RnInitAt rnInit; rw [one_iff fun _ => arg_iff, one_iff fun _ => arg_iff]; gk
def rnEnter (o : V) : L V := do let _ ← me o "_lazy_init"; return o
def RnEnterAt (o : V) (w : World) (s : S) (y : R V) : Prop := MethK o "_lazy_init" [] [] w s y fun _ s => y = (.ok o, s)
theorem rnEnter_iff {o w s y} : RnEnterAt o w s y ↔ Gives (rnEnter o) w s y := by unfold RnEnterAt rnEnter; gk
/-- The three arguments of the exception are not looked at. -/
def rnExit (a : ExitArgs) : L V := do let _ ← me a.self "close"; return .none
def RnExitAt (a : ExitArgs) (w : World) (s : S) (y : R V) : Prop := MethK a.self "close" [] [] w s y fun _ s => y = (.ok .none, s)
theorem rnExit_iff {a w s y} : RnExitAt a w s y ↔ Gives (rnExit a) w s y := by unfold RnExitAt rnExit; gk
/-- The finally of close() behind the loop of the thread; l is the loop, h the exception that goes on. -/
def rnGone (o l : V) (h : Names) : L Unit := do
  let _ ← whenL (← flagL o "_set_event_loop") (do let _ ← fn "events.set_event_loop" [.none] h; return ())
  let _ ← me l "close" [] h; let _ ← sets o "_loop" .none; let _ ← sets o "_state" (stT "CLOSED"); return ()
def RnGone (o l : V) (h : Names) (w : World) (s : S) (y : R Unit) : Prop := Behind (FlagL o "_set_event_loop" w s) y fun b s => Behind (WhenL b (fun s r => On (w.ask "events.set_event_loop" [.none] s h) r fun _ s => r = (.ok (), s)) s) y fun _ s =>
  MethK l "close" [] h w s y fun _ s => Put o "_loop" .none w s y fun s => Put o "_state" (stT "CLOSED") w s y fun s => y = (.ok (), s)
theorem rnGone_iff {o l h w s y} : RnGone o l h w s y ↔ Gives (rnGone o l h) w s y := by unfold RnGone rnGone; gk
/-- The try of close() behind `loop = self._loop` -/
def rnEnd (l : V) : L V := do
  let _ ← fn "_cancel_all_tasks" [l]
  let f ← rd l "run_until_complete"; let c ← me l "shutdown_asyncgens"; let _ ← app f [c]
  let f ← rd l "run_until_complete"; let c ← me l "shutdown_default_executor" [.int 300]; let _ ← app f [c]; return .none
def RnEnd (l : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "_cancel_all_tasks" [l] s) y fun _ s => ReadP l "run_until_complete" w s y fun f s => MethK l "shutdown_asyncgens" [] [] w s y fun c s => Called f [c] [] w s y fun _ s =>
  ReadP l "run_until_complete" w s y fun f s => MethK l "shutdown_default_executor" [.int 300] [] w s y fun c s => Called f [c] [] w s y fun _ s => y = (.ok .none, s)
theorem rnEnd_iff {l w s y} : RnEnd l w s y ↔ Gives (rnEnd l) w s y := by unfold RnEnd rnEnd; gk
/-- self._loop could not be read: the finally wants the name `loop`, which has no value. -/
def rnNoLoop (o : V) (e : X) : L V := do
  let _ ← whenL (← flagL o "_set_event_loop") (do let _ ← fn "events.set_event_loop" [.none] (handling e); return ())
  fail (builtinX "UnboundLocalError" ["NameError"] (cs "cannot access local variable 'loop' where it is not associated with a value"))
def RnNoLoop (o : V) (e : X) (w : World) (s : S) (y : R V) : Prop := Behind (FlagL o "_set_event_loop" w s) y fun b s => Behind (WhenL b (fun s r => On (w.ask "events.set_event_loop" [.none] s (handling e)) r fun _ s => r = (.ok (), s)) s) y fun _ s =>
  y = (.error (builtinX "UnboundLocalError" ["NameError"] (cs "cannot access local variable 'loop' where it is not associated with a value")), s)
theorem rnNoLoop_iff {o e w s y} : RnNoLoop o e w s y ↔ Gives (rnNoLoop o e) w s y := by unfold RnNoLoop rnNoLoop; gk
def rnClose (o : V) : L V := do
  if (← rd o "_state") = stT "INITIALIZED" then do
    match ← tryL (rd o "_loop" >>= fun v => return v) ["BaseException"] with
    | .inl e => rnNoLoop o e
    | .inr l => do match ← tryL (rnEnd l) ["BaseException"] with
      | .inl e => do let _ ← rnGone o l (handling e); fail e
      | .inr _ => do let _ ← rnGone o l []; return .none
  else return .none
def RnCloseAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_state" w s y fun v s => (v = stT "INITIALIZED" → Caught (fun r : R V => ReadP o "_loop" w s r fun v s => r = (.ok v, s)) ["BaseException"] y (fun e s => RnNoLoop o e w s y)
    fun l s => Caught (RnEnd l w s) ["BaseException"] y (fun e s => Behind (RnGone o l (handling e) w s) y fun _ s => y = (.error e, s)) fun _ s => Behind (RnGone o l [] w s) y fun _ s => y = (.ok .none, s)) ∧
  (¬v = stT "INITIALIZED" → y = (.ok .none, s))
theorem rnClose_iff {o w s y} : RnCloseAt o w s y ↔ Gives (rnClose o) w s y := by
  unfold RnCloseAt rnClose; refine step_iff (fun _ h => readP_iff h) fun _ _ => gives_if ?_ gives_pure
  refine caught_iff (fun _ => by gk) (fun _ _ => rnNoLoop_iff) fun _ _ => caught_iff (fun _ => rnEnd_iff) (fun _ _ => behind_iff (fun _ => rnGone_iff) fun _ _ => gives_raise) fun _ _ => behind_iff (fun _ => rnGone_iff) fun _ _ => gives_pure
def rnLoop (o : V) : L V := do let _ ← me o "_lazy_init"; let v ← rd o "_loop"; return v
def RnLoopAt (o : V) (w : World) (s : S) (y : R V) : Prop := MethK o "_lazy_init" [] [] w s y fun _ s => ReadP o "_loop" w s y fun v s => y = (.ok v, s)
theorem rnLoop_iff {o w s y} : RnLoopAt o w s y ↔ Gives (rnLoop o) w s y := by unfold RnLoopAt rnLoop; gk
/-- _lazy_init() behind the loop -/
def rnReady (o : V) : L V := do
  if (← rd o "_debug") = .none then rnCopy o else do let f ← rd o "_loop"; let f ← rd f "set_debug"; let d ← rd o "_debug"; let _ ← app f [d]; rnCopy o
where rnCopy (o : V) : L V := do let c ← fn "contextvars.copy_context"; let _ ← sets o "_context" c; let _ ← sets o "_state" (stT "INITIALIZED"); return .none
def RnCopy (o : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "contextvars.copy_context" [] s) y fun c s => Put o "_context" c w s y fun s => Put o "_state" (stT "INITIALIZED") w s y fun s => y = (.ok .none, s)
def RnReady (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_debug" w s y fun d s => (d = .none → RnCopy o w s y) ∧ (¬d = .none → ReadP o "_loop" w s y fun l s => ReadP l "set_debug" w s y fun f s => ReadP o "_debug" w s y fun d s => Called f [d] [] w s y fun _ s => RnCopy o w s y)
theorem rnReady_iff {o w s y} : RnReady o w s y ↔ Gives (rnReady o) w s y := by unfold RnReady rnReady RnCopy rnReady.rnCopy; gk
def rnLazy (o : V) : L V := do
  if (← rd o "_state") = stT "CLOSED" then fail (rtX (cs "Runner is closed")) else do
    if (← rd o "_state") = stT "INITIALIZED" then return .none else do
      if (← rd o "_loop_factory") = .none then do
        let l ← fn "events.new_event_loop"; let _ ← sets o "_loop" l; let b ← flagL o "_set_event_loop"
        let _ ← whenL (!b) (do let l ← rd o "_loop"; let _ ← fn "events.set_event_loop" [l]; let _ ← sets o "_set_event_loop" (.bool true); return ()); rnReady o
      else do let l ← me o "_loop_factory"; let _ ← sets o "_loop" l; rnReady o
def RnLazyAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_state" w s y fun v s => (v = stT "CLOSED" → y = (.error (builtinX "RuntimeError" [] (cs "Runner is closed")), s)) ∧ (¬v = stT "CLOSED" → ReadP o "_state" w s y fun v s =>
  (v = stT "INITIALIZED" → y = (.ok .none, s)) ∧ (¬v = stT "INITIALIZED" → ReadP o "_loop_factory" w s y fun f s => (f = .none → On (w.ask "events.new_event_loop" [] s) y fun l s => Put o "_loop" l w s y fun s => Behind (FlagL o "_set_event_loop" w s) y fun b s =>
      Behind (WhenL (!b) (fun s r => ReadP o "_loop" w s r fun l s => On (w.ask "events.set_event_loop" [l] s) r fun _ s => Put o "_set_event_loop" (.bool true) w s r fun s => r = (.ok (), s)) s) y fun _ s => RnReady o w s y) ∧
    (¬f = .none → MethK o "_loop_factory" [] [] w s y fun l s => Put o "_loop" l w s y fun s => RnReady o w s y)))
theorem rnLazy_iff {o w s y} : RnLazyAt o w s y ↔ Gives (rnLazy o) w s y := by unfold RnLazyAt rnLazy; gk <;> exact rnReady_iff
structure SigArgs where
  self : V
  signum : V
  frame : V
  task : V
abbrev kiX : X := ⟨[cs "KeyboardInterrupt", cs "BaseException", cs "object"], []⟩
/-- _on_sigint(signum, frame, main_task): the first two are not looked at. -/
def rnSigint (a : SigArgs) : L V := do
  let n ← rd a.self "_interrupt_count"; let m ← lift (plusM "+=" n (.int 1)); let _ ← sets a.self "_interrupt_count" m
  let n ← rd a.self "_interrupt_count"; let b ← is (← lift (eqZ n (.int 1)))
  if b = true then do
    if (← is (← me a.task "done")) = true then fail kiX else do let _ ← me a.task "cancel"; let l ← rd a.self "_loop"; let _ ← me l "call_soon_threadsafe" [funV "<lambda>" []]; return .none
  else fail kiX
def RnSigintAt (a : SigArgs) (w : World) (s : S) (y : R V) : Prop := ReadP a.self "_interrupt_count" w s y fun n s => PlusAt "+=" n (.int 1) w s y fun m s => Put a.self "_interrupt_count" m w s y fun s => ReadP a.self "_interrupt_count" w s y fun n s => EqZ w y n (.int 1) s fun b s => Truth b w s y fun b s =>
  (b = true → MethK a.task "done" [] [] w s y fun d s => Truth d w s y fun d s => (d = true → y = (.error ⟨[cs "KeyboardInterrupt", cs "BaseException", cs "object"], []⟩, s)) ∧
    (¬d = true → MethK a.task "cancel" [] [] w s y fun _ s => ReadP a.self "_loop" w s y fun l s => MethK l "call_soon_threadsafe" [V.list [.meth (cs "<lambda>")]] [] w s y fun _ s => y = (.ok .none, s))) ∧
  (¬b = true → y = (.error ⟨[cs "KeyboardInterrupt", cs "BaseException", cs "object"], []⟩, s))
theorem rnSigint_iff {a w s y} : RnSigintAt a w s y ↔ Gives (rnSigint a) w s y := by unfold RnSigintAt rnSigint; gk
/-- `lambda: None` -/
def lamNone (_ : Unit) : L V := return .none
def LamNoneAt (_ : Unit) (_ : World) (s : S) (y : R V) : Prop := y = (.ok .none, s)
theorem lamNone_iff {a w s y} : LamNoneAt a w s y ↔ Gives (lamNone a) w s y := gives_pure
/-- `async def _wrap_awaitable(awaitable): return await awaitable`: a is the awaitable, and whether the coroutine is awaited. -/
def wrapAw (a : V × Bool) : L V := coF "Runner.run.<locals>._wrap_awaitable" id awaitL a
def WrapAwAt : V × Bool → World → S → R V → Prop := CoAt "Runner.run.<locals>._wrap_awaitable" id fun v w s y => Awaited v w s y fun v s => y = (.ok v, s)
theorem wrapAw_iff {a w s y} : WrapAwAt a w s y ↔ Gives (wrapAw a) w s y := coF_iff fun {a w s y} => by rw [← gives_ret (m := awaitL a)]; exact awaited_iff fun _ _ => gives_pure

/-! ### run() -/
structure RunArgs where
  self : V
  coro : V
  context : Option V
def sigInt : V := .meth (cs "SIGINT")
def sigDef : V := .meth (cs "default_int_handler")
/-- The handler of SIGINT while the task t runs, or None -/
def rnHandler (o t : V) : L V := do
  let a ← fn "threading.current_thread"; let b ← fn "threading.main_thread"
  if a = b then do
    let g ← fn "signal.getsignal" [sigInt]
    if g = sigDef then do
      let f ← rd o "_on_sigint"; let h ← fn "functools.partial" [f] [(cs "main_task", t)]
      match ← tryL (fn "signal.signal" [sigInt, h] >>= fun v => return v) ["ValueError"] with | .inl _ => return .none | .inr _ => return h
    else return .none
  else return .none
def RnHandler (o t : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "threading.current_thread" [] s) y fun a s => On (w.ask "threading.main_thread" [] s) y fun b s => (a = b → On (w.ask "signal.getsignal" [sigInt] s) y fun g s =>
    (g = sigDef → ReadP o "_on_sigint" w s y fun f s => On (w.ask "functools.partial" [f] s [(cs "main_task", t)]) y fun h s =>
      Caught (fun r : R V => On (w.ask "signal.signal" [sigInt, h] s) r fun v s => r = (.ok v, s)) ["ValueError"] y (fun _ s => y = (.ok .none, s)) fun _ s => y = (.ok h, s)) ∧ (¬g = sigDef → y = (.ok .none, s))) ∧ (¬a = b → y = (.ok .none, s))
theorem rnHandler_iff {o t w s y} : RnHandler o t w s y ↔ Gives (rnHandler o t) w s y := by unfold RnHandler rnHandler; gk
/-- `getattr(t, "uncancel", None)` -/
def uncancelOf (t : V) : L V := do match ← tryL (rd t "uncancel" >>= fun v => return v) ["AttributeError"] with | .inl _ => return .none | .inr v => return v
/-- The CancelledError e of the task t: a KeyboardInterrupt takes its place when it comes from Ctrl-C. -/
def rnCut (o t : V) (e : X) : L V := do
  let n ← rd o "_interrupt_count"
  if (← is (← lift (gtZ n (.int 0)))) = true then do
    let u ← uncancelOf t
    if u = .none then fail e else do let c ← app u [] (handling e); if (← is (← lift (eqZ c (.int 0)))) = true then fail kiX else fail e
  else fail e
def RnCut (o t : V) (e : X) (w : World) (s : S) (y : R V) : Prop := ReadP o "_interrupt_count" w s y fun n s => GtZ n (.int 0) w s y fun b s => Truth b w s y fun b s =>
  (b = true → Behind (fun q : R V => Caught (fun r : R V => ReadP t "uncancel" w s r fun v s => r = (.ok v, s)) ["AttributeError"] q (fun _ s => q = (.ok .none, s)) fun v s => q = (.ok v, s)) y fun u s =>
    (u = .none → y = (.error e, s)) ∧ (¬u = .none → Called u [] (handling e) w s y fun c s => EqZ w y c (.int 0) s fun z s => Truth z w s y fun z s =>
      (z = true → y = (.error ⟨[cs "KeyboardInterrupt", cs "BaseException", cs "object"], []⟩, s)) ∧ (¬z = true → y = (.error e, s)))) ∧
  (¬b = true → y = (.error e, s))
theorem uncancelOf_iff {t w s} {q : R V} : Caught (fun r : R V => ReadP t "uncancel" w s r fun v s => r = (.ok v, s)) ["AttributeError"] q (fun _ s => q = (.ok .none, s)) (fun v s => q = (.ok v, s)) ↔ Gives (uncancelOf t) w s q := by
  unfold uncancelOf; gk
theorem rnCut_iff {o t e w s y} : RnCut o t e w s y ↔ Gives (rnCut o t e) w s y := by unfold RnCut rnCut; gk; refine behind_iff (fun _ => uncancelOf_iff) fun _ _ => ?_; gk
/-- `return self._loop.run_until_complete(task)` with its except clause -/
def rnWait (o t : V) : L V := do
  match ← tryL (do let l ← rd o "_loop"; let v ← me l "run_until_complete" [t]; return v) ["CancelledError"] with | .inl e => rnCut o t e | .inr v => return v
def RnWait (o t : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun r : R V => ReadP o "_loop" w s r fun l s => MethK l "run_until_complete" [t] [] w s r fun v s => r = (.ok v, s)) ["CancelledError"] y (fun e s => RnCut o t e w s y) fun v s => y = (.ok v, s)
theorem rnWait_iff {o t w s y} : RnWait o t w s y ↔ Gives (rnWait o t) w s y := by unfold RnWait rnWait; exact caught_iff (fun _ => by gk) (fun _ _ => rnCut_iff) fun _ _ => gives_pure
/-- The finally: h is the handler of SIGINT, or None; k is the exception that goes on. -/
def rnBack (h : V) (k : Names) : L Unit := do
  if h = .none then return () else do let g ← fn "signal.getsignal" [sigInt] k; if g = h then do let _ ← fn "signal.signal" [sigInt, sigDef] k; return () else return ()
def RnBack (h : V) (k : Names) (w : World) (s : S) (y : R Unit) : Prop := (h = .none → y = (.ok (), s)) ∧ (¬h = .none → On (w.ask "signal.getsignal" [sigInt] s k) y fun g s => (g = h → On (w.ask "signal.signal" [sigInt, sigDef] s k) y fun _ s => y = (.ok (), s)) ∧ (¬g = h → y = (.ok (), s)))
theorem rnBack_iff {h k w s y} : RnBack h k w s y ↔ Gives (rnBack h k) w s y := by unfold RnBack rnBack; gk
/-- c is the context that is used. -/
def rnTask (o c x : V) : L V := do
  let l ← rd o "_loop"; let t ← me l "create_task" [c] [(cs "context", x)]; let h ← rnHandler o t; let _ ← sets o "_interrupt_count" (.int 0)
  match ← tryL (rnWait o t) ["BaseException"] with | .inl e => do let _ ← rnBack h (handling e); fail e | .inr v => do let _ ← rnBack h []; return v
def RnTask (o c x : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_loop" w s y fun l s => MethK l "create_task" [c] [(cs "context", x)] w s y fun t s => Behind (RnHandler o t w s) y fun h s => Put o "_interrupt_count" (.int 0) w s y fun s =>
  Caught (RnWait o t w s) ["BaseException"] y (fun e s => Behind (RnBack h (handling e) w s) y fun _ s => y = (.error e, s)) fun v s => Behind (RnBack h [] w s) y fun _ s => y = (.ok v, s)
theorem rnTask_iff {o c x w s y} : RnTask o c x w s y ↔ Gives (rnTask o c x) w s y := by
  unfold RnTask rnTask; gk; refine behind_iff (fun _ => rnHandler_iff) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => ?_
  exact caught_iff (fun _ => rnWait_iff) (fun _ _ => behind_iff (fun _ => rnBack_iff) fun _ _ => gives_raise) fun _ _ => behind_iff (fun _ => rnBack_iff) fun _ _ => gives_pure
/-- Behind the look at the coroutine c -/
def rnIn (o c x : V) : L V := do if x = .none then do let x ← rd o "_context"; rnTask o c x else rnTask o c x
def RnIn (o c x : V) (w : World) (s : S) (y : R V) : Prop := (x = .none → ReadP o "_context" w s y fun x s => RnTask o c x w s y) ∧ (¬x = .none → RnTask o c x w s y)
theorem rnIn_iff {o c x w s y} : RnIn o c x w s y ↔ Gives (rnIn o c x) w s y := by unfold RnIn rnIn; gk <;> exact rnTask_iff
def rnRun (a : RunArgs) : L V := do
  if (← fn "events._get_running_loop") = .none then do
    let _ ← me a.self "_lazy_init"
    if (← is (← fn "coroutines.iscoroutine" [a.coro])) = true then rnIn a.self a.coro (dflt a.context .none) else do
      if (← is (← fn "inspect.isawaitable" [a.coro])) = true then rnIn a.self (funV "coroutine _wrap_awaitable" [a.coro]) (dflt a.context .none)
      else fail (typeX (cs "An asyncio.Future, a coroutine or an awaitable is required"))
  else fail (rtX (cs "Runner.run() cannot be called from a running event loop"))
def RnRunAt (a : RunArgs) (w : World) (s : S) (y : R V) : Prop := ∀ x, Arg a.context .none x → On (w.ask "events._get_running_loop" [] s) y fun r s => (r = .none → MethK a.self "_lazy_init" [] [] w s y fun _ s => On (w.ask "coroutines.iscoroutine" [a.coro] s) y fun b s => Truth b w s y fun b s =>
    (b = true → RnIn a.self a.coro x w s y) ∧ (¬b = true → On (w.ask "inspect.isawaitable" [a.coro] s) y fun b s => Truth b w s y fun b s => (b = true → RnIn a.self (V.list [.meth (cs "coroutine _wrap_awaitable"), a.coro]) x w s y) ∧
      (¬b = true → y = (.error (typeX (cs "An asyncio.Future, a coroutine or an awaitable is required")), s)))) ∧
  (¬r = .none → y = (.error (builtinX "RuntimeError" [] (cs "Runner.run() cannot be called from a running event loop")), s))
theorem rnRun_iff {a w s y} : RnRunAt a w s y ↔ Gives (rnRun a) w s y := by unfold RnRunAt rnRun; rw [one_iff fun _ => arg_iff]; gk <;> exact rnIn_iff

/-! ### run() and _cancel_all_tasks() (:170-226) -/
/-- a is main, debug and loop_factory. `with Runner(...) as runner`: r is what __enter__() gives, and an exception goes on unless __exit__() gives something true. -/
def runMain (a : V × Option V × Option V) : L V := do
  if (← fn "events._get_running_loop") = .none then do
    let m ← fn "Runner" [] [(cs "debug", dflt a.2.1 .none), (cs "loop_factory", dflt a.2.2 .none)]; withA m fun r => do let v ← me r "run" [a.1]; return v
  else fail (rtX (cs "asyncio.run() cannot be called from a running event loop"))
def RunMainAt (a : V × Option V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ d, Arg a.2.1 .none d → ∀ f, Arg a.2.2 .none f → On (w.ask "events._get_running_loop" [] s) y fun r s =>
  (r = .none → On (w.ask "Runner" [] s [(cs "debug", d), (cs "loop_factory", f)]) y fun m s => WithA m (fun r s q => MethK r "run" [a.1] [] w s q fun v s => q = (.ok v, s)) w s y) ∧
  (¬r = .none → y = (.error (builtinX "RuntimeError" [] (cs "asyncio.run() cannot be called from a running event loop")), s))
theorem runMain_iff {a w s y} : RunMainAt a w s y ↔ Gives (runMain a) w s y := by
  unfold RunMainAt runMain; rw [one_iff fun _ => arg_iff, one_iff fun _ => arg_iff]; gk; exact withA_iff fun _ _ _ => by gk
/-- The task t is done: its exception is told to the loop l. -/
def tellTask (l t : V) : L Unit := do
  if (← is (← me t "cancelled")) = true then return () else do
    if (← me t "exception") = .none then return () else do
      let f ← rd l "call_exception_handler"; let e ← me t "exception"
      let d ← lift (newM 0 (.dict (V.list [pairV "message" (.str (cs "unhandled exception during asyncio.run() shutdown")), pairV "exception" e, pairV "task" t]))); let _ ← app f [d]; return ()
def TellTask (l t : V) (w : World) (s : S) (y : R Unit) : Prop := MethK t "cancelled" [] [] w s y fun c s => Truth c w s y fun c s => (c = true → y = (.ok (), s)) ∧ (¬c = true → MethK t "exception" [] [] w s y fun e s => (e = .none → y = (.ok (), s)) ∧
  (¬e = .none → ReadP l "call_exception_handler" w s y fun f s => MethK t "exception" [] [] w s y fun e s =>
    Called f [newV s 0 (.dict (V.list [V.list [.str (cs "message"), .str (cs "unhandled exception during asyncio.run() shutdown")], V.list [.str (cs "exception"), e], V.list [.str (cs "task"), t]]))] [] w s y fun _ s => y = (.ok (), s)))
theorem tellTask_iff {l t w s y} : TellTask l t w s y ↔ Gives (tellTask l t) w s y := by unfold TellTask tellTask; gk; refine newM_stepU ?_; gk
def cancelAll (l : V) : L V := do
  let q ← fn "tasks.all_tasks" [l]
  if (← is q) = true then do
    let _ ← forL q () fun _ t => (do let _ ← me t "cancel"; return () : L Unit)
    let f ← rd l "run_until_complete"; let m ← starL q; let g ← fn "tasks.gather" m [(cs "return_exceptions", .bool true)]; let _ ← app f [g]
    let _ ← forL q () fun _ t => tellTask l t; return .none
  else return .none
def CancelAllAt (l : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "tasks.all_tasks" [l] s) y fun q s => Truth q w s y fun b s => (b = true → For q () (fun _ t s r => MethK t "cancel" [] [] w s r fun _ s => r = (.ok (), s)) w s y fun _ s =>
    ReadP l "run_until_complete" w s y fun f s => Behind (StarL q w s) y fun m s => On (w.ask "tasks.gather" m s [(cs "return_exceptions", .bool true)]) y fun g s => Called f [g] [] w s y fun _ s =>
    For q () (fun _ t s r => TellTask l t w s r) w s y fun _ s => y = (.ok .none, s)) ∧ (¬b = true → y = (.ok .none, s))
theorem cancelAll_iff {l w s y} : CancelAllAt l w s y ↔ Gives (cancelAll l) w s y := by
  unfold CancelAllAt cancelAll; gk; refine behind_iff (fun _ => starL_iff) fun _ _ => ?_; gk; exact tellTask_iff
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
