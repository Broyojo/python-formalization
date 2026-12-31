import PyLean.TextLibs.Aio.BeBase
import PyLean.TextLibs.Aio.Policy

/-! Lib/asyncio/base_events.py, CPython 3.15.2: futures, tasks, executors, asynchronous generators and the handling of exceptions in BaseEventLoop, with the laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-! ### The bodies that are `raise NotImplementedError` (:503-551) -/
def beStubs : List Stub := [
  ⟨"BaseEventLoop._make_socket_transport", false, ["self", "sock", "protocol", "waiter"], 3, false, ["extra", "server"], false⟩,
  ⟨"BaseEventLoop._make_ssl_transport", false, ["self", "rawsock", "protocol", "sslcontext", "waiter"], 4, false, ["server_side", "server_hostname", "extra", "server", "ssl_handshake_timeout", "ssl_shutdown_timeout", "call_connection_made", "context"], false⟩,
  ⟨"BaseEventLoop._make_datagram_transport", false, ["self", "sock", "protocol", "address", "waiter", "extra"], 3, false, [], false⟩,
  ⟨"BaseEventLoop._make_read_pipe_transport", false, ["self", "pipe", "protocol", "waiter", "extra"], 3, false, [], false⟩,
  ⟨"BaseEventLoop._make_write_pipe_transport", false, ["self", "pipe", "protocol", "waiter", "extra"], 3, false, [], false⟩,
  ⟨"BaseEventLoop._make_subprocess_transport", true, ["self", "protocol", "args", "shell", "stdin", "stdout", "stderr", "bufsize", "extra"], 8, false, [], true⟩,
  ⟨"BaseEventLoop._write_to_self", false, ["self"], 1, false, [], false⟩,
  ⟨"BaseEventLoop._process_events", false, ["self", "event_list"], 2, false, [], false⟩]

/-! ### Futures and tasks (:461-501) -/
/-- create_future() -/
def beFuture (o : V) : L V := fn "futures.Future" [] [(cs "loop",o)] >>= fun f => return f
def BeFuture (o : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "futures.Future" [] s [(cs "loop",o)]) y fun f s => y = (.ok (f), s)
theorem beFuture_iff {o w s y} : BeFuture o w s y ↔ Gives (beFuture o) w s y := by
  unfold BeFuture beFuture; exact step_iff (fun _ h => on_iff h) fun _ _ => gives_pure
/-- `if t._source_traceback: del t._source_traceback[-1]` -/
def beTrim (h : V) : L Unit := do let b ← flagL h "_source_traceback"; whenL b (do let t ← rd h "_source_traceback"; let _ ← lift (delLast t); return ())
def BeTrim (h : V) (w : World) (s : S) (y : R Unit) : Prop := Behind (FlagL h "_source_traceback" w s) y fun b s => WhenL b (fun s z' => ReadP h "_source_traceback" w s z' fun t s => DelLast t w s z' fun _ s => z' = (.ok (()), s)) s y
theorem beTrim_iff {h w s y} : BeTrim h w s y ↔ Gives (beTrim h) w s y := by
  unfold BeTrim beTrim; exact behind_iff (fun _ => flagL_iff) fun _ _ => whenL_iff fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => delLast_iff h) fun _ _ => gives_pure
/-- self, the coroutine and the other arguments by name -/
structure TaskBy where
  self : V
  coro : V
  kw : Names
/-- create_task(coro, **kwargs) -/
def beTask (a : TaskBy) : L V := do let _ ← me a.self "_check_closed" [] []; let f ← rd a.self "_task_factory"; if f = .none then do if a.kw.any (fun x => x.1 = cs "loop") = true then fail (typeX (cs "_asyncio.Task() got multiple values for keyword argument 'loop'")) else do let t ← fn "tasks.Task" [a.coro] ((cs "loop",a.self)::a.kw); let _ ← beTrim t; return t else do let f ← rd a.self "_task_factory"; app f [a.self,a.coro] a.kw >>= fun t => return t
def BeTask (a : TaskBy) (w : World) (s : S) (y : R V) : Prop := MethK a.self "_check_closed" [] [] w s y fun _ s => ReadP a.self "_task_factory" w s y fun f s => (f = .none → (a.kw.any (fun x => x.1 = cs "loop") = true → y = (.error (typeX (cs "_asyncio.Task() got multiple values for keyword argument 'loop'")), s)) ∧ (¬(a.kw.any (fun x => x.1 = cs "loop") = true) → On (w.ask "tasks.Task" [a.coro] s ((cs "loop",a.self)::a.kw)) y fun t s => Behind (BeTrim t w s) y fun _ s => y = (.ok (t), s))) ∧ (¬f = .none → ReadP a.self "_task_factory" w s y fun f s => Called f [a.self,a.coro] a.kw w s y fun t s => y = (.ok (t), s))
theorem beTask_iff {a w s y} : BeTask a w s y ↔ Gives (beTask a) w s y := by
  unfold BeTask beTask; exact step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (gives_if (gives_raise) (step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => beTrim_iff) fun _ _ => gives_pure)) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure)
/-- set_task_factory(factory) -/
def beSetFactory (a : V × V) : L V := do if a.2 = .none then do let _ ← sets a.1 "_task_factory" .none; return .none else do let c ← askF "callable" [a.2] []; if c = true then do let _ ← sets a.1 "_task_factory" a.2; return .none else fail (typeX (cs "task factory must be a callable or None"))
def BeSetFactory (a : V × V) (w : World) (s : S) (y : R V) : Prop := (a.2 = .none → Put a.1 "_task_factory" .none w s y fun s => y = (.ok (.none), s)) ∧ (¬a.2 = .none → Behind (AskF "callable" [a.2] [] w s) y fun c s => (c = true → Put a.1 "_task_factory" a.2 w s y fun s => y = (.ok (.none), s)) ∧ (¬c = true → y = (.error (typeX (cs "task factory must be a callable or None")), s)))
theorem beSetFactory_iff {a w s y} : BeSetFactory a w s y ↔ Gives (beSetFactory a) w s y := by
  unfold BeSetFactory beSetFactory; exact gives_if (step_iff (fun _ h => put_iff h) fun _ _ => gives_pure) (behind_iff (fun _ => askF_iff) fun _ _ => gives_if (step_iff (fun _ h => put_iff h) fun _ _ => gives_pure) (gives_raise))

/-! ### Asynchronous generators (:561-598) -/
/-- _asyncgen_finalizer_hook(agen) -/
def beFinal (a : V × V) : L V := do let q ← rd a.1 "_asyncgens"; let _ ← me q "discard" [a.2] []; let c ← askB a.1 "is_closed" [] []; if c = true then return .none else do let f ← rd a.1 "call_soon_threadsafe"; let g ← rd a.1 "create_task"; let c ← me a.2 "aclose" [] []; let _ ← app f [g,c] []; return .none
def BeFinal (a : V × V) (w : World) (s : S) (y : R V) : Prop := ReadP a.1 "_asyncgens" w s y fun q s => MethK q "discard" [a.2] [] w s y fun _ s => Behind (AskB a.1 "is_closed" [] [] w s) y fun c s => (c = true → y = (.ok (.none), s)) ∧ (¬c = true → ReadP a.1 "call_soon_threadsafe" w s y fun f s => ReadP a.1 "create_task" w s y fun g s => MethK a.2 "aclose" [] [] w s y fun c s => Called f [g,c] [] w s y fun _ s => y = (.ok (.none), s))
theorem beFinal_iff {a w s y} : BeFinal a w s y ↔ Gives (beFinal a) w s y := by
  unfold BeFinal beFinal; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => behind_iff (fun _ => askB_iff) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure)
/-- _asyncgen_firstiter_hook(agen) -/
def beFirst (a : V × V) : L V := do let b ← flagL a.1 "_asyncgens_shutdown_called"; let _ ← whenL b (do let r ← lift (repA a.2); let _ ← fn "warnings.warn" [.str (cs "asynchronous generator " ++ (r ++ cs " was scheduled after loop.shutdown_asyncgens() call")),cls "ResourceWarning"] [(cs "source",a.1)]; return ()); let q ← rd a.1 "_asyncgens"; let _ ← me q "add" [a.2] []; return .none
def BeFirst (a : V × V) (w : World) (s : S) (y : R V) : Prop := Behind (FlagL a.1 "_asyncgens_shutdown_called" w s) y fun b s => Behind (WhenL b (fun s z' => RepW w z' .whole a.2 s fun r s => On (w.ask "warnings.warn" [.str (cs "asynchronous generator " ++ (r ++ cs " was scheduled after loop.shutdown_asyncgens() call")),cls "ResourceWarning"] s [(cs "source",a.1)]) z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => ReadP a.1 "_asyncgens" w s y fun q s => MethK q "add" [a.2] [] w s y fun _ s => y = (.ok (.none), s)
theorem beFirst_iff {a w s y} : BeFirst a w s y ↔ Gives (beFirst a) w s y := by
  unfold BeFirst beFirst; exact behind_iff (fun _ => flagL_iff) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => repW_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- r is what the end of the generator g gave. -/
def genLost (o r g : V) : L Unit := do let e ← askF "isinstance" [r,cls "Exception"] []; whenL e (do let f ← rd o "call_exception_handler"; let t ← lift (repA g); let d ← lift (newM 0 (.dict (V.list [pairV "message" (.str (cs "an error occurred during closing of asynchronous generator " ++ t)),pairV "exception" r,pairV "asyncgen" g]))); let _ ← app f [d] []; return ())
def GenLost (o r g : V) (w : World) (s : S) (y : R Unit) : Prop := Behind (AskF "isinstance" [r,cls "Exception"] [] w s) y fun e s => WhenL e (fun s z' => ReadP o "call_exception_handler" w s z' fun f s => RepW w z' .whole g s fun t s => NewD (.dict (V.list [pairV "message" (.str (cs "an error occurred during closing of asynchronous generator " ++ t)),pairV "exception" r,pairV "asyncgen" g])) s z' fun d s => Called f [d] [] w s z' fun _ s => z' = (.ok (()), s)) s y
theorem genLost_iff {o r g w s y} : GenLost o r g w s y ↔ Gives (genLost o r g) w s y := by
  unfold GenLost genLost; exact behind_iff (fun _ => askF_iff) fun _ _ => whenL_iff fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => repW_iff h) fun _ _ => step_iff (fun _ h => newD_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure
/-- One turn of `for result, agen in zip(results, closing_agens)`: the next result is taken first, then the next generator. -/
def zipTurn (o : V) (p : Src × List V) : L ((Src × List V) ⊕ Unit) := do match ← lift (nextM p.1) with
  | none => return .inr ()
  | some (x, q) => match p.2 with | [] => return .inr () | g :: l => do let _ ← genLost o x g; return .inl (q, l)
def ZipTurn (o : V) (w : World) (p : Src × List V) (s : S) (y : R ((Src × List V) ⊕ Unit)) : Prop := Member p.1 w s y (fun s => y = (.ok (.inr ()), s)) fun x q s =>
  (p.2 = [] → y = (.ok (.inr ()), s)) ∧ ∀ g l, p.2 = g :: l → Behind (GenLost o x g w s) y fun _ s => y = (.ok (.inl (q, l)), s)
theorem zipTurn_iff {o w p s y} : ZipTurn o w p s y ↔ Gives (zipTurn o p) w s y :=
  step_iff (K := fun r s => match r with | none => y = (.ok (.inr ()), s) | some (x, q) => (p.2 = [] → y = (.ok (.inr ()), s)) ∧ ∀ g l, p.2 = g :: l → Behind (GenLost o x g w s) y fun _ s => y = (.ok (.inl (q, l)), s)) (fun _ h => member_iff (fun s => h none s) fun x q s => h (some (x, q)) s) fun r s => by
    rcases r with _ | ⟨x, q⟩
    · exact gives_pure
    · obtain ⟨p1, p2⟩ := p
      cases p2 with
      | nil => exact Iff.trans ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, fun _ _ e => by cases e⟩⟩ gives_pure
      | cons g l => exact Iff.trans ⟨fun h => h.2 g l rfl, fun h => ⟨fun e => (by cases e), fun _ _ e => by cases e; exact h⟩⟩ (behind_iff (fun _ => genLost_iff) fun _ _ => gives_pure)
/-- `[ag.aclose() for ag in closing_agens]` -/
def endGens (l : List V) : L (List V) := (forL (V.list l) [] fun r g => (do let c ← me g "aclose" [] []; return r ++ [c])) >>= fun r => return r
def EndGens (l : List V) (w : World) (s : S) (y : R (List V)) : Prop := For (V.list l) [] (fun r g s z' => MethK g "aclose" [] [] w s z' fun c s => z' = (.ok (r ++ [c]), s)) w s y fun r s => y = (.ok (r), s)
theorem endGens_iff {l w s y} : EndGens l w s y ↔ Gives (endGens l) w s y := by
  unfold EndGens endGens; exact for_iff (fun _ _ _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) fun _ _ => gives_pure
/-- shutdown_asyncgens() -/
def beGens (o : V) : L V := do let _ ← sets o "_asyncgens_shutdown_called" (.bool true); let q ← rd o "_asyncgens"; let n ← lift (lenZ q); if n = 0 then return .none else do let q ← rd o "_asyncgens"; let l ← listL q; let q ← rd o "_asyncgens"; let _ ← me q "clear" [] []; let r ← endGens l; let g ← fn "tasks.gather" r [(cs "return_exceptions",.bool true)]; let r ← awaitL g; let i ← lift (srcM r); let _ ← loop (zipTurn o) (i,l); return .none
def BeGens (o : V) (w : World) (s : S) (y : R V) : Prop := Put o "_asyncgens_shutdown_called" (.bool true) w s y fun s => ReadP o "_asyncgens" w s y fun q s => LenZ q w s y fun n s => (n = 0 → y = (.ok (.none), s)) ∧ (¬n = 0 → ReadP o "_asyncgens" w s y fun q s => ListOf q w s y fun l s => ReadP o "_asyncgens" w s y fun q s => MethK q "clear" [] [] w s y fun _ s => Behind (EndGens l w s) y fun r s => On (w.ask "tasks.gather" r s [(cs "return_exceptions",.bool true)]) y fun g s => Awaited g w s y fun r s => Source r w s y fun i s => Behind (Runs (ZipTurn o w) (i,l) s) y fun _ s => y = (.ok (.none), s))
theorem beGens_iff {o w s y} : BeGens o w s y ↔ Gives (beGens o) w s y := by
  unfold BeGens beGens; exact step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => lenZ_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => listOf_iff fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => behind_iff (fun _ => endGens_iff) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => awaited_iff fun _ _ => step_iff (fun _ h => source_iff h) fun _ _ => behind_iff (fun _ => gives_loop (At := ZipTurn _ w) (step := zipTurn _) fun _ _ _ => zipTurn_iff) fun _ _ => gives_pure)

/-! ### Executors (:600-632, 889-908) -/
/-- `async with f: ...` for a block that gives None; an exception of the block goes to __aexit__(), and when its answer is true it is over. -/
def withAs (f : V) (m : L V) : L V := do
  if plain f = true then fail (typeX (cs "'" ++ (kindName f ++ cs "' object does not support the asynchronous context manager protocol (missed __aexit__ method)"))) else do
    let _ ← fn "async with" [f]
    match ← tryL m ["BaseException"] with
    | .inl e => do let x ← fn "async with end" [f, excObj e] (handling e); if (← is x) = true then return .none else fail e
    | .inr _ => do let _ ← fn "async with end" [f, .none]; return .none
def WithAs (f : V) (A : S → R V → Prop) (w : World) (s : S) (y : R V) : Prop := (plain f = true → y = (.error (typeX (cs "'" ++ (kindName f ++ cs "' object does not support the asynchronous context manager protocol (missed __aexit__ method)"))), s)) ∧
  (¬plain f = true → On (w.ask "async with" [f] s) y fun _ s => Caught (A s) ["BaseException"] y (fun e s => On (w.ask "async with end" [f, excObj e] s (handling e)) y fun x s => Truth x w s y fun b s => (b = true → y = (.ok .none, s)) ∧ (¬b = true → y = (.error e, s)))
    fun _ s => On (w.ask "async with end" [f, .none] s) y fun _ s => y = (.ok .none, s))
theorem withAs_iff {f : V} {A : S → R V → Prop} {m : L V} {w s y} (hA : ∀ s r, A s r ↔ Gives m w s r) : WithAs f A w s y ↔ Gives (withAs f m) w s y := by
  unfold WithAs withAs; refine gives_if gives_raise ?_
  refine step_iff (fun _ h => on_iff h) fun g s => caught_iff (hA s) (fun e s => ?_) fun v s => ?_
  · exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if gives_pure gives_raise
  · exact step_iff (fun _ h => on_iff h) fun _ _ => gives_pure
/-- `async with timeouts.timeout(t): await f` -/
def awaitFor (f t : V) : L V := do let c ← fn "timeouts.timeout" [t]; withAs c (awaitL f >>= fun v => return v)
def AwaitFor (f t : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "timeouts.timeout" [t] s) y fun c s => WithAs c (fun s r => Awaited f w s r fun v s => r = (.ok v, s)) w s y
theorem awaitFor_iff {f t w s y} : AwaitFor f t w s y ↔ Gives (awaitFor f t) w s y := by
  unfold AwaitFor awaitFor; exact step_iff (fun _ h => on_iff h) fun _ _ => withAs_iff fun _ _ => awaited_iff fun _ _ => gives_pure
/-- shutdown_default_executor(timeout=None); a is self and timeout. -/
def beEndExec (a : V × Option V) : L V := do let t := dflt a.2 .none; let _ ← sets a.1 "_executor_shutdown_called" (.bool true); let x ← rd a.1 "_default_executor"; if x = .none then return .none else do let f ← me a.1 "create_future" [] []; let d ← rd a.1 "_do_shutdown"; let h ← fn "threading.Thread" [] [(cs "target",d),(cs "args",V.list [f])]; let _ ← me h "start" [] []; match ← tryL (α := V) (awaitFor f t) ["TimeoutError"] with | .inl e => (do let u ← lift (fmtA t); let _ ← fn "warnings.warn" [.str (cs "The executor did not finishing joining its threads within " ++ (u ++ cs " seconds.")),cls "RuntimeWarning"] ((cs "stacklevel",.int 2)::handling e); let x ← rd a.1 "_default_executor"; let _ ← me x "shutdown" [] ((cs "wait",.bool false)::handling e); return .none) | .inr _ => (do let _ ← me h "join" [] []; return .none)
def BeEndExec (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ t, Arg a.2 .none t → Put a.1 "_executor_shutdown_called" (.bool true) w s y fun s => ReadP a.1 "_default_executor" w s y fun x s => (x = .none → y = (.ok (.none), s)) ∧ (¬x = .none → MethK a.1 "create_future" [] [] w s y fun f s => ReadP a.1 "_do_shutdown" w s y fun d s => On (w.ask "threading.Thread" [] s [(cs "target",d),(cs "args",V.list [f])]) y fun h s => MethK h "start" [] [] w s y fun _ s => Caught (fun z' : R V => AwaitFor f t w s z') ["TimeoutError"] y (fun e s => FmtA t w s y fun u s => On (w.ask "warnings.warn" [.str (cs "The executor did not finishing joining its threads within " ++ (u ++ cs " seconds.")),cls "RuntimeWarning"] s ((cs "stacklevel",.int 2)::handling e)) y fun _ s => ReadP a.1 "_default_executor" w s y fun x s => MethK x "shutdown" [] ((cs "wait",.bool false)::handling e) w s y fun _ s => y = (.ok (.none), s)) (fun _ s => MethK h "join" [] [] w s y fun _ s => y = (.ok (.none), s)))
theorem beEndExec_iff {a w s y} : BeEndExec a w s y ↔ Gives (beEndExec a) w s y := by
  unfold BeEndExec beEndExec; exact (one_iff fun _ => arg_iff).trans (step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => caught_iff (fun _ => awaitFor_iff) (fun _ _ => step_iff (fun _ h => fmtA_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)))
/-- The try clause of _do_shutdown() -/
def shutNow (o f : V) : L V := do let x ← rd o "_default_executor"; let _ ← me x "shutdown" [] [(cs "wait",.bool true)]; let c ← askB o "is_closed" [] []; if c = true then return .none else do let g ← rd o "call_soon_threadsafe"; let _ ← app g [.meth (cs "_set_result_unless_cancelled"),f,.none] []; return .none
def ShutNow (o f : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_default_executor" w s y fun x s => MethK x "shutdown" [] [(cs "wait",.bool true)] w s y fun _ s => Behind (AskB o "is_closed" [] [] w s) y fun c s => (c = true → y = (.ok (.none), s)) ∧ (¬c = true → ReadP o "call_soon_threadsafe" w s y fun g s => Called g [.meth (cs "_set_result_unless_cancelled"),f,.none] [] w s y fun _ s => y = (.ok (.none), s))
theorem shutNow_iff {o f w s y} : ShutNow o f w s y ↔ Gives (shutNow o f) w s y := by
  unfold ShutNow shutNow; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => behind_iff (fun _ => askB_iff) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure)
/-- _do_shutdown(future); a is self and the future. -/
def beDoShut (a : V × V) : L V := do match ← tryL (α := V) (shutNow a.1 a.2) ["Exception"] with | .inl e => (do let c ← askB a.1 "is_closed" [] (handling e); if c = true then return .none else do let c ← askB a.2 "cancelled" [] (handling e); if c = true then return .none else do let g ← rd a.1 "call_soon_threadsafe"; let h ← rd a.2 "set_exception"; let _ ← app g [h,excObj e] (handling e); return .none) | .inr _ => (return .none)
def BeDoShut (a : V × V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => ShutNow a.1 a.2 w s z') ["Exception"] y (fun e s => Behind (AskB a.1 "is_closed" [] (handling e) w s) y fun c s => (c = true → y = (.ok (.none), s)) ∧ (¬c = true → Behind (AskB a.2 "cancelled" [] (handling e) w s) y fun c s => (c = true → y = (.ok (.none), s)) ∧ (¬c = true → ReadP a.1 "call_soon_threadsafe" w s y fun g s => ReadP a.2 "set_exception" w s y fun h s => Called g [h,excObj e] (handling e) w s y fun _ s => y = (.ok (.none), s)))) (fun _ s => y = (.ok (.none), s))
theorem beDoShut_iff {a w s y} : BeDoShut a w s y ↔ Gives (beDoShut a) w s y := by
  unfold BeDoShut beDoShut; exact caught_iff (fun _ => shutNow_iff) (fun _ _ => behind_iff (fun _ => askB_iff) fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => askB_iff) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure))) (fun _ _ => gives_pure)
/-- self, the executor or None, the function and *args -/
structure ExecBy where
  self : V
  executor : V
  func : V
  args : List V
/-- `futures.wrap_future(x.submit(func, *args), loop=self)` -/
def subTo (a : ExecBy) (x : V) : L V := do let f ← me x "submit" (a.func::a.args) []; fn "futures.wrap_future" [f] [(cs "loop",a.self)] >>= fun r => return r
def SubTo (a : ExecBy) (x : V) (w : World) (s : S) (y : R V) : Prop := MethK x "submit" (a.func::a.args) [] w s y fun f s => On (w.ask "futures.wrap_future" [f] s [(cs "loop",a.self)]) y fun r s => y = (.ok (r), s)
theorem subTo_iff {a x w s y} : SubTo a x w s y ↔ Gives (subTo a x) w s y := by
  unfold SubTo subTo; exact step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure
/-- run_in_executor(executor, func, *args) -/
def beRunIn (a : ExecBy) : L V := do let _ ← me a.self "_check_closed" [] []; let d ← flagL a.self "_debug"; let _ ← whenL d (do let _ ← me a.self "_check_callback" [a.func,st "run_in_executor"] []; return ()); if a.executor = .none then do let x ← rd a.self "_default_executor"; let _ ← me a.self "_check_default_executor" [] []; if x = .none then do let x ← fn "concurrent.futures.ThreadPoolExecutor" [] [(cs "thread_name_prefix",st "asyncio")]; let _ ← sets a.self "_default_executor" x; subTo a x else subTo a x else subTo a a.executor
def BeRunIn (a : ExecBy) (w : World) (s : S) (y : R V) : Prop := MethK a.self "_check_closed" [] [] w s y fun _ s => Behind (FlagL a.self "_debug" w s) y fun d s => Behind (WhenL d (fun s z' => MethK a.self "_check_callback" [a.func,st "run_in_executor"] [] w s z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => (a.executor = .none → ReadP a.self "_default_executor" w s y fun x s => MethK a.self "_check_default_executor" [] [] w s y fun _ s => (x = .none → On (w.ask "concurrent.futures.ThreadPoolExecutor" [] s [(cs "thread_name_prefix",st "asyncio")]) y fun x s => Put a.self "_default_executor" x w s y fun s => SubTo a x w s y) ∧ (¬x = .none → SubTo a x w s y)) ∧ (¬a.executor = .none → SubTo a a.executor w s y)
theorem beRunIn_iff {a w s y} : BeRunIn a w s y ↔ Gives (beRunIn a) w s y := by
  unfold BeRunIn beRunIn; exact step_iff (fun _ h => methK_iff' h) fun _ _ => behind_iff (fun _ => flagL_iff) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_if (step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => subTo_iff) (subTo_iff)) (subTo_iff)
/-- set_default_executor(executor) -/
def beSetExec (a : V × V) : L V := do let c ← askF "isinstance" [a.2,cls "concurrent.futures.ThreadPoolExecutor"] []; if c = true then do let _ ← sets a.1 "_default_executor" a.2; return .none else fail (typeX (cs "executor must be ThreadPoolExecutor instance"))
def BeSetExec (a : V × V) (w : World) (s : S) (y : R V) : Prop := Behind (AskF "isinstance" [a.2,cls "concurrent.futures.ThreadPoolExecutor"] [] w s) y fun c s => (c = true → Put a.1 "_default_executor" a.2 w s y fun s => y = (.ok (.none), s)) ∧ (¬c = true → y = (.error (typeX (cs "executor must be ThreadPoolExecutor instance")), s))
theorem beSetExec_iff {a w s y} : BeSetExec a w s y ↔ Gives (beSetExec a) w s y := by
  unfold BeSetExec beSetExec; exact behind_iff (fun _ => askF_iff) fun _ _ => gives_if (step_iff (fun _ h => put_iff h) fun _ _ => gives_pure) (gives_raise)

/-! ### The handling of exceptions (:1829-1973) -/
/-- set_exception_handler(handler) -/
def beSetHandler (a : V × V) : L V := do if a.2 = .none then do let _ ← sets a.1 "_exception_handler" .none; return .none else do let c ← askF "callable" [a.2] []; if c = true then do let _ ← sets a.1 "_exception_handler" a.2; return .none else do let r ← lift (repA a.2); fail (typeX (cs "A callable object or None is expected, got " ++ r))
def BeSetHandler (a : V × V) (w : World) (s : S) (y : R V) : Prop := (a.2 = .none → Put a.1 "_exception_handler" .none w s y fun s => y = (.ok (.none), s)) ∧ (¬a.2 = .none → Behind (AskF "callable" [a.2] [] w s) y fun c s => (c = true → Put a.1 "_exception_handler" a.2 w s y fun s => y = (.ok (.none), s)) ∧ (¬c = true → RepW w y .whole a.2 s fun r s => y = (.error (typeX (cs "A callable object or None is expected, got " ++ r)), s)))
theorem beSetHandler_iff {a w s y} : BeSetHandler a w s y ↔ Gives (beSetHandler a) w s y := by
  unfold BeSetHandler beSetHandler; exact gives_if (step_iff (fun _ h => put_iff h) fun _ _ => gives_pure) (behind_iff (fun _ => askF_iff) fun _ _ => gives_if (step_iff (fun _ h => put_iff h) fun _ _ => gives_pure) (step_iff (fun _ h => repW_iff h) fun _ _ => gives_raise))
/-- The keys and values of a context: a dict whose keys are texts. Another one is outside of the entry, behind the two calls of get(). -/
def ctxM (c : V) : M Names := match (pairsIn c).bind textKeys with | some l => return l | none => raise badShape
def CtxM {β : Type} (c : V) (_ : World) (s : S) (y : R β) (K : Names → S → Prop) : Prop := (∀ l, (pairsIn c).bind textKeys = some l → K l s) ∧ ((pairsIn c).bind textKeys = none → y = (.error badShape, s))
theorem ctxM_iff {β : Type} {c w s} {y : R β} {K} {k : Names → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : CtxM c w s y K ↔ y = Then (ctxM c w s) k := by
  unfold CtxM ctxM; rw [opt_two]; cases (pairsIn c).bind textKeys with | some i => exact h _ _ | none => exact Iff.rfl
/-- `d[k] = v`: a key that is there keeps its place. -/
def putKey (k : T) (v : V) (l : Names) : Names := if l.any (fun p => p.1 = k) then l.map fun p => if p.1 = k then (k, v) else p else l ++ [(k, v)]
/-- a <= b for texts, by code points -/
def leT : T → T → Bool | [], _ => true | _ :: _, [] => false | a :: l, b :: m => if a = b then leT l m else decide (a < b)
/-- The member p put before the first one whose key is not below that of p -/
def insK (p : T × V) : Names → Names | [] => [p] | q :: l => if leT p.1 q.1 = true then p :: q :: l else q :: insK p l
/-- The members of `sorted(context)`, each with its value -/
def sortK (l : Names) : Names := l.foldr insK []
theorem leT_trans : ∀ {a b c : T}, leT a b = true → leT b c = true → leT a c = true
  | [], _, _, _, _ => by simp [leT]
  | a :: l, [], _, h, _ => by simp [leT] at h
  | a :: l, b :: m, [], _, h => by simp [leT] at h
  | a :: l, b :: m, c :: n, h, g => by
    unfold leT at h g ⊢; split at h <;> split at g
    · subst_vars; rw [if_pos rfl]; exact leT_trans h g
    · subst_vars; rw [if_neg (by assumption)]; exact g
    · subst_vars; rw [if_neg (by assumption)]; exact h
    · have p := of_decide_eq_true h; have q := of_decide_eq_true g
      rw [if_neg (by omega)]; exact decide_eq_true (by omega)
theorem leT_total : ∀ a b : T, (leT a b || leT b a) = true
  | [], _ => by simp [leT]
  | _ :: _, [] => by simp [leT]
  | a :: l, b :: m => by
    unfold leT; by_cases e : a = b
    · subst e; simpa using leT_total l m
    · rw [if_neg e, if_neg (Ne.symm e)]; simp; omega
/-- The members stand in the order of their keys, and none is lost, added or changed. -/
def SortedKeys : Prop := ∀ l : Names, (sortK l).Perm l ∧ (sortK l).Pairwise fun a b => leT a.1 b.1 = true
theorem insK_perm {p} : ∀ l : Names, (insK p l).Perm (p :: l)
  | [] => .refl _
  | q :: l => by unfold insK; split; exact .refl _; exact ((insK_perm l).cons q).trans (.swap p q l)
theorem insK_sorted {p} : ∀ {l : Names}, l.Pairwise (fun a b => leT a.1 b.1 = true) → (insK p l).Pairwise fun a b => leT a.1 b.1 = true
  | [], _ => List.pairwise_singleton _ _
  | q :: l, h => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    unfold insK; split
    · next c => exact List.pairwise_cons.2 ⟨fun b m => by rcases List.mem_cons.1 m with rfl | m; exact c; exact leT_trans c (h1 b m), h⟩
    · next c => exact List.pairwise_cons.2 ⟨fun b m => by
        rcases List.mem_cons.1 ((insK_perm l).mem_iff.1 m) with rfl | m
        · have := leT_total b.1 q.1; simp only [Bool.or_eq_true] at this; exact this.resolve_left c
        · exact h1 b m, insK_sorted h2⟩
theorem sortedKeys : SortedKeys := fun l => by
  induction l with
  | nil => exact ⟨.refl _, .nil⟩
  | cons p l ih => exact ⟨(insK_perm _).trans (ih.1.cons p), insK_sorted ih.2⟩
/-- The frames v under the head h -/
def tbText (h : String) (v : V) : L T := do let l ← fn "traceback.format_list" [v] []; let t ← lift (joinV l); return cs h ++ Pdb.rstrip t
def TbText (h : String) (v : V) (w : World) (s : S) (y : R T) : Prop := On (w.ask "traceback.format_list" [v] s []) y fun l s => JoinAt l w s y fun t s => y = (.ok (cs h ++ Pdb.rstrip t), s)
theorem tbText_iff {h v w s y} : TbText h v w s y ↔ Gives (tbText h v) w s y := by
  unfold TbText tbText; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => joinV_iff h) fun _ _ => gives_pure
/-- What is told of the value v of the key k -/
def ctxValue (k : T) (v : V) : L T := do if k = cs "source_traceback" then tbText "Object created at (most recent call last):\n" v else do if k = cs "handle_traceback" then tbText "Handle created at (most recent call last):\n" v else lift (repA v) >>= fun r => return r
def CtxValue (k : T) (v : V) (w : World) (s : S) (y : R T) : Prop := (k = cs "source_traceback" → TbText "Object created at (most recent call last):\n" v w s y) ∧ (¬(k = cs "source_traceback") → (k = cs "handle_traceback" → TbText "Handle created at (most recent call last):\n" v w s y) ∧ (¬(k = cs "handle_traceback") → RepW w y .whole v s fun r s => y = (.ok (r), s)))
theorem ctxValue_iff {k v w s y} : CtxValue k v w s y ↔ Gives (ctxValue k v) w s y := by
  unfold CtxValue ctxValue; exact gives_if (tbText_iff) (gives_if (tbText_iff) (step_iff (fun _ h => repW_iff h) fun _ _ => gives_pure))
/-- The lines behind l: one for each key but message and exception -/
def ctxLines : Names → List V → L (List V)
  | [], l => return l
  | p :: ps, l => if p.1 = cs "message" ∨ p.1 = cs "exception" then ctxLines ps l else do let v ← ctxValue p.1 p.2; ctxLines ps (l ++ [.str (p.1 ++ (cs ": " ++ v))])
def CtxLines : Names → List V → World → S → R (List V) → Prop
  | [], l, _, s, y => y = (.ok l, s)
  | p :: ps, l, w, s, y => (p.1 = cs "message" ∨ p.1 = cs "exception" → CtxLines ps l w s y) ∧ (¬(p.1 = cs "message" ∨ p.1 = cs "exception") → Behind (CtxValue p.1 p.2 w s) y fun v s => CtxLines ps (l ++ [.str (p.1 ++ (cs ": " ++ v))]) w s y)
theorem ctxLines_iff {w} : ∀ {ps l s y}, CtxLines ps l w s y ↔ Gives (ctxLines ps l) w s y
  | [], _, _, _ => gives_pure
  | _ :: _, _, _, _ => gives_if ctxLines_iff (behind_iff (fun _ => ctxValue_iff) fun _ _ => ctxLines_iff)
/-- The name of the class of v, of at most 80 bytes: that of an exception which is known as an object, too -/
def clsO (v : V) : T := cut80 (match v with | .dict (.cons (.int _) (.cons (.cons (.str n) _) (.cons (.str _) .nil))) => n | v => tName v)
/-- The members of l as texts, from the number i on (Objects/unicodeobject.c:10112-10121); the class of an object is called AnObject. -/
def textsO : Nat → List V → L (List T)
  | _, [] => return []
  | i, v :: l => match v with | .str t => do let r ← textsO (i + 1) l; return t :: r | v => fail (typeX (cs "sequence item " ++ (Bd.num i ++ (cs ": expected str instance, " ++ (clsO v ++ cs " found")))))
def TextsO : Nat → List V → S → R (List T) → Prop
  | _, [], s, y => y = (.ok [], s)
  | i, v :: l, s, y => (∀ t, v = .str t → Behind (TextsO (i + 1) l s) y fun r s => y = (.ok (t :: r), s)) ∧ ((∀ t, v ≠ .str t) → y = (.error (typeX (cs "sequence item " ++ (Bd.num i ++ (cs ": expected str instance, " ++ (clsO v ++ cs " found"))))), s))
theorem textsO_iff {w} : ∀ {l i s y}, TextsO i l s y ↔ Gives (textsO i l) w s y
  | [], _, _, _ => gives_pure
  | v :: l, i, s, y => by
    unfold TextsO textsO; cases v with
    | str t => exact Iff.trans ⟨fun g => g.1 t rfl, fun g => ⟨fun _ e => (by cases e; exact g), fun n => absurd rfl (n t)⟩⟩ (behind_iff (fun _ => textsO_iff) fun _ _ => gives_pure)
    | _ => exact Iff.trans ⟨fun g => g.2 fun _ e => (by cases e), fun g => ⟨fun _ e => (by cases e), fun _ => g⟩⟩ gives_raise
/-- `'\n'.join(l)` -/
def linesJ (l : List V) : L T := do let t ← textsO 0 l; return Ut.joinT (cs "\n") t
def LinesJ (l : List V) (_ : World) (s : S) (y : R T) : Prop := Behind (TextsO 0 l s) y fun t s => y = (.ok (Ut.joinT (cs "\n") t), s)
theorem linesJ_iff {l w s y} : LinesJ l w s y ↔ Gives (linesJ l) w s y := behind_iff (fun _ => textsO_iff) fun _ _ => gives_pure
/-- exc_info for logger.error() -/
def excInfo (e : V) : L V := do if e = .none then return .bool false else do let t ← fn "type" [e] []; let b ← rd e "__traceback__"; return V.list [t,e,b]
def ExcInfo (e : V) (w : World) (s : S) (y : R V) : Prop := (e = .none → y = (.ok (.bool false), s)) ∧ (¬e = .none → On (w.ask "type" [e] s []) y fun t s => ReadP e "__traceback__" w s y fun b s => y = (.ok (V.list [t,e,b]), s))
theorem excInfo_iff {e w s y} : ExcInfo e w s y ↔ Gives (excInfo e) w s y := by
  unfold ExcInfo excInfo; exact gives_if (gives_pure) (step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure)
/-- The traceback of the current handle is put into the context, unless a source_traceback is there. -/
def withHandle (o c : V) (l : Names) : L Names := do if l.any (fun p => p.1 = cs "source_traceback") = true then return l else do let h ← rd o "_current_handle"; if h = .none then return l else do let h ← rd o "_current_handle"; let b ← flagL h "_source_traceback"; if b = true then do let h ← rd o "_current_handle"; let v ← rd h "_source_traceback"; let _ ← fn "[]=" [c,st "handle_traceback",v] []; return putKey (cs "handle_traceback") v l else return l
def WithHandle (o c : V) (l : Names) (w : World) (s : S) (y : R Names) : Prop := (l.any (fun p => p.1 = cs "source_traceback") = true → y = (.ok (l), s)) ∧ (¬(l.any (fun p => p.1 = cs "source_traceback") = true) → ReadP o "_current_handle" w s y fun h s => (h = .none → y = (.ok (l), s)) ∧ (¬h = .none → ReadP o "_current_handle" w s y fun h s => Behind (FlagL h "_source_traceback" w s) y fun b s => (b = true → ReadP o "_current_handle" w s y fun h s => ReadP h "_source_traceback" w s y fun v s => On (w.ask "[]=" [c,st "handle_traceback",v] s []) y fun _ s => y = (.ok (putKey (cs "handle_traceback") v l), s)) ∧ (¬b = true → y = (.ok (l), s))))
theorem withHandle_iff {o c l w s y} : WithHandle o c l w s y ↔ Gives (withHandle o c l) w s y := by
  unfold WithHandle withHandle; exact gives_if (gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (gives_pure)))
/-- default_exception_handler(context); a is self and the context. -/
def beDefault (a : V × V) : L V := do let m ← lift (getM a.2 (st "message") .none); let t ← lift (truthM m); let e ← lift (getM a.2 (st "exception") .none); let i ← excInfo e; let l ← lift (ctxM a.2); let l ← withHandle a.1 a.2 l; let r ← ctxLines (sortK l) [if t = true then m else st "Unhandled exception in event loop"]; let x ← linesJ r; let _ ← fn "logger.error" [.str x] [(cs "exc_info",i)]; return .none
def BeDefault (a : V × V) (w : World) (s : S) (y : R V) : Prop := GetAt a.2 (st "message") .none w s y fun m s => Truth m w s y fun t s => GetAt a.2 (st "exception") .none w s y fun e s => Behind (ExcInfo e w s) y fun i s => CtxM a.2 w s y fun l s => Behind (WithHandle a.1 a.2 l w s) y fun l s => Behind (CtxLines (sortK l) [if t = true then m else st "Unhandled exception in event loop"] w s) y fun r s => Behind (LinesJ r w s) y fun x s => On (w.ask "logger.error" [.str x] s [(cs "exc_info",i)]) y fun _ s => y = (.ok (.none), s)
theorem beDefault_iff {a w s y} : BeDefault a w s y ↔ Gives (beDefault a) w s y := by
  unfold BeDefault beDefault; exact step_iff (fun _ h => getM_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => step_iff (fun _ h => getM_iff h) fun _ _ => behind_iff (fun _ => excInfo_iff) fun _ _ => step_iff (fun _ h => ctxM_iff h) fun _ _ => behind_iff (fun _ => withHandle_iff) fun _ _ => behind_iff (fun _ => ctxLines_iff) fun _ _ => behind_iff (fun _ => linesJ_iff) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure
/-- Behind `except (SystemExit, KeyboardInterrupt): raise`, an exception e is only told. -/
def logFail (t : String) (e : X) : L V := do if isExit e = true then fail e else do let _ ← fn "logger.error" [st t] ((cs "exc_info",.bool true)::handling e); return .none
def LogFail (t : String) (e : X) (w : World) (s : S) (y : R V) : Prop := (isExit e = true → y = (.error e, s)) ∧ (¬(isExit e = true) → On (w.ask "logger.error" [st t] s ((cs "exc_info",.bool true)::handling e)) y fun _ s => y = (.ok (.none), s))
theorem logFail_iff {t e w s y} : LogFail t e w s y ↔ Gives (logFail t e) w s y := by
  unfold LogFail logFail; exact gives_if (gives_raise) (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure)
/-- Without a handler of the user -/
def tellDefault (a : V × V) : L V := do match ← tryL (α := V) (do let _ ← me a.1 "default_exception_handler" [a.2] []; return .none) ["BaseException"] with | .inl e => (logFail "Exception in default exception handler" e) | .inr _ => (return .none)
def TellDefault (a : V × V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => MethK a.1 "default_exception_handler" [a.2] [] w s z' fun _ s => z' = (.ok (.none), s)) ["BaseException"] y (fun e s => LogFail "Exception in default exception handler" e w s y) (fun _ s => y = (.ok (.none), s))
theorem tellDefault_iff {a w s y} : TellDefault a w s y ↔ Gives (tellDefault a) w s y := by
  unfold TellDefault tellDefault; exact caught_iff (fun _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (fun _ _ => logFail_iff) (fun _ _ => gives_pure)
/-- The task, the future or the handle of the context: the first that is not None -/
def thingOf (c : V) : L V := do let t ← lift (getM c (st "task") .none); if t = .none then do let t ← lift (getM c (st "future") .none); if t = .none then lift (getM c (st "handle") .none) >>= fun t => return t else return t else return t
def ThingOf (c : V) (w : World) (s : S) (y : R V) : Prop := GetAt c (st "task") .none w s y fun t s => (t = .none → GetAt c (st "future") .none w s y fun t s => (t = .none → GetAt c (st "handle") .none w s y fun t s => y = (.ok (t), s)) ∧ (¬t = .none → y = (.ok (t), s))) ∧ (¬t = .none → y = (.ok (t), s))
theorem thingOf_iff {c w s y} : ThingOf c w s y ↔ Gives (thingOf c) w s y := by
  unfold ThingOf thingOf; exact step_iff (fun _ h => getM_iff h) fun _ _ => gives_if (step_iff (fun _ h => getM_iff h) fun _ _ => gives_if (step_iff (fun _ h => getM_iff h) fun _ _ => gives_pure) (gives_pure)) (gives_pure)
/-- Its context, or None -/
def contextOf (t : V) : L V := do if t = .none then return .none else do let g ← tryA t "get_context"; if g = none then return .none else me t "get_context" [] [] >>= fun x => return x
def ContextOf (t : V) (w : World) (s : S) (y : R V) : Prop := (t = .none → y = (.ok (.none), s)) ∧ (¬t = .none → Behind (TryA t "get_context" w s) y fun g s => (g = none → y = (.ok (.none), s)) ∧ (¬g = none → MethK t "get_context" [] [] w s y fun x s => y = (.ok (x), s)))
theorem contextOf_iff {t w s y} : ContextOf t w s y ↔ Gives (contextOf t) w s y := by
  unfold ContextOf contextOf; exact gives_if (gives_pure) (behind_iff (fun _ => tryA_iff) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure))
def plainHand (a : V × V) : L V := do let h ← rd a.1 "_exception_handler"; let _ ← app h [a.1,a.2] []; return .none
def PlainHand (a : V × V) (w : World) (s : S) (y : R V) : Prop := ReadP a.1 "_exception_handler" w s y fun h s => Called h [a.1,a.2] [] w s y fun _ s => y = (.ok (.none), s)
theorem plainHand_iff {a w s y} : PlainHand a w s y ↔ Gives (plainHand a) w s y := by
  unfold PlainHand plainHand; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure
/-- The handler of the user, in the context when there is one that can run it -/
def userHand (a : V × V) : L V := do let t ← thingOf a.2; let x ← contextOf t; if x = .none then plainHand a else do let r ← tryA x "run"; if r = none then plainHand a else do let f ← rd x "run"; let h ← rd a.1 "_exception_handler"; let _ ← app f [h,a.1,a.2] []; return .none
def UserHand (a : V × V) (w : World) (s : S) (y : R V) : Prop := Behind (ThingOf a.2 w s) y fun t s => Behind (ContextOf t w s) y fun x s => (x = .none → PlainHand a w s y) ∧ (¬x = .none → Behind (TryA x "run" w s) y fun r s => (r = none → PlainHand a w s y) ∧ (¬r = none → ReadP x "run" w s y fun f s => ReadP a.1 "_exception_handler" w s y fun h s => Called f [h,a.1,a.2] [] w s y fun _ s => y = (.ok (.none), s)))
theorem userHand_iff {a w s y} : UserHand a w s y ↔ Gives (userHand a) w s y := by
  unfold UserHand userHand; exact behind_iff (fun _ => thingOf_iff) fun _ _ => behind_iff (fun _ => contextOf_iff) fun _ _ => gives_if (plainHand_iff) (behind_iff (fun _ => tryA_iff) fun _ _ => gives_if (plainHand_iff) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure))
/-- The handler of the user raised e: the default one is tried. -/
def secondTry (a : V × V) (e : X) : L V := do match ← tryL (α := V) (do let f ← rd a.1 "default_exception_handler"; let d ← lift (newM 0 (.dict (V.list [pairV "message" (st "Unhandled error in exception handler"),pairV "exception" (excV 0 e),pairV "context" a.2]))); let _ ← app f [d] (handling e); return .none) ["BaseException"] with | .inl e => (logFail "Exception in default exception handler while handling an unexpected error in custom exception handler" e) | .inr _ => (return .none)
def SecondTry (a : V × V) (e : X) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => ReadP a.1 "default_exception_handler" w s z' fun f s => NewD (.dict (V.list [pairV "message" (st "Unhandled error in exception handler"),pairV "exception" (excV 0 e),pairV "context" a.2])) s z' fun d s => Called f [d] (handling e) w s z' fun _ s => z' = (.ok (.none), s)) ["BaseException"] y (fun e s => LogFail "Exception in default exception handler while handling an unexpected error in custom exception handler" e w s y) (fun _ s => y = (.ok (.none), s))
theorem secondTry_iff {a e w s y} : SecondTry a e w s y ↔ Gives (secondTry a e) w s y := by
  unfold SecondTry secondTry; exact caught_iff (fun _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => newD_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure) (fun _ _ => logFail_iff) (fun _ _ => gives_pure)
/-- call_exception_handler(context); a is self and the context. -/
def beTell (a : V × V) : L V := do let h ← rd a.1 "_exception_handler"; if h = .none then tellDefault a else do match ← tryL (α := V) (userHand a) ["BaseException"] with | .inl e => (do if isExit e = true then fail e else secondTry a e) | .inr _ => (return .none)
def BeTell (a : V × V) (w : World) (s : S) (y : R V) : Prop := ReadP a.1 "_exception_handler" w s y fun h s => (h = .none → TellDefault a w s y) ∧ (¬h = .none → Caught (fun z' : R V => UserHand a w s z') ["BaseException"] y (fun e s => (isExit e = true → y = (.error e, s)) ∧ (¬(isExit e = true) → SecondTry a e w s y)) (fun _ s => y = (.ok (.none), s)))
theorem beTell_iff {a w s y} : BeTell a w s y ↔ Gives (beTell a) w s y := by
  unfold BeTell beTell; exact step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (tellDefault_iff) (caught_iff (fun _ => userHand_iff) (fun _ _ => gives_if (gives_raise) (secondTry_iff)) (fun _ _ => gives_pure))
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

