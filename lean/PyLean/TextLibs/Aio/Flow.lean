import PyLean.TextLibs.Aio.Reader
import PyLean.TextLibs.Sy.Cond

/-! Lib/asyncio/streams.py:26-421, CPython 3.15.2: the four openers, FlowControlMixin, StreamReaderProtocol and StreamWriter, with their laws. self is an object of the outside. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

macro "fk" : tactic => `(tactic| repeat' first
  | with_reducible refine step_iff (fun _ h => unpackS_iff h) fun _ _ => ?_
  | with_reducible exact gives_raise
  | hk)
abbrev assertN : X := builtinX "AssertionError" [] []
/-- A function that a body makes, with the objects that it holds on to -/
def funV (n : String) (held : List V) : V := V.list (.meth (cs n) :: held)

/-! ### FlowControlMixin (:126-177) -/
def flowSet (o l : V) (k : L V) : L V := do
  let _ ← sets o "_loop" l; let _ ← sets o "_paused" (.bool false); let d ← fn "collections.deque"; let _ ← sets o "_drain_waiters" d; let _ ← sets o "_connection_lost" (.bool false); k
/-- What __init__() does for the argument l; K is what is behind it. -/
def flowRun (o l : V) (k : L V) : L V := do if l = .none then do let l ← fn "events.get_event_loop"; flowSet o l k else flowSet o l k
def FlowSet (o l : V) (w : World) (s : S) (y : R V) (K : S → Prop) : Prop := Put o "_loop" l w s y fun s => Put o "_paused" (.bool false) w s y fun s => On (w.ask "collections.deque" [] s) y fun d s => Put o "_drain_waiters" d w s y fun s => Put o "_connection_lost" (.bool false) w s y K
def FlowRun (o l : V) (w : World) (s : S) (y : R V) (K : S → Prop) : Prop := (l = .none → On (w.ask "events.get_event_loop" [] s) y fun l s => FlowSet o l w s y K) ∧ (¬l = .none → FlowSet o l w s y K)
theorem flowSet_iff {o l} {k : L V} {w s y K} (h : ∀ s, K s ↔ Gives k w s y) : FlowSet o l w s y K ↔ Gives (flowSet o l k) w s y := by unfold FlowSet flowSet; hk; exact h _
theorem flowRun_iff {o l} {k : L V} {w s y K} (h : ∀ s, K s ↔ Gives k w s y) : FlowRun o l w s y K ↔ Gives (flowRun o l k) w s y := by unfold FlowRun flowRun; hk <;> exact flowSet_iff h
/-- a is self and loop. -/
def flowMix (a : V × Option V) : L V := flowRun a.1 (dflt a.2 .none) (return .none)
def FlowMixAt (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ l, Arg a.2 .none l → FlowRun a.1 l w s y fun s => y = (.ok .none, s)
theorem flowMix_iff {a w s y} : FlowMixAt a w s y ↔ Gives (flowMix a) w s y := by unfold FlowMixAt flowMix; rw [one_iff fun _ => arg_iff]; exact flowRun_iff fun _ => gives_pure
/-- `if self._loop.get_debug(): logger.debug(t, self)` -/
def sayFlow (t : String) (o : V) : L V := do let l ← rd o "_loop"; let d ← me l "get_debug"; if (← is d) = true then do let _ ← fn "logger.debug" [.str (cs t), o]; return .none else return .none
def SayFlow (t : String) (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_loop" w s y fun l s => MethK l "get_debug" [] [] w s y fun d s => Truth d w s y fun d s => (d = true → On (w.ask "logger.debug" [.str (cs t), o] s) y fun _ s => y = (.ok .none, s)) ∧ (¬d = true → y = (.ok .none, s))
theorem sayFlow_iff {t o w s y} : SayFlow t o w s y ↔ Gives (sayFlow t o) w s y := by unfold SayFlow sayFlow; hk
def pauseW (o : V) : L V := do if (← is (← rd o "_paused")) = true then fail assertN else do let _ ← sets o "_paused" (.bool true); sayFlow "%r pauses writing" o
def PauseWAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_paused" w s y fun p s => Truth p w s y fun p s => (p = true → y = (.error (builtinX "AssertionError" [] []), s)) ∧ (¬p = true → Put o "_paused" (.bool true) w s y fun s => SayFlow "%r pauses writing" o w s y)
theorem pauseW_iff {o w s y} : PauseWAt o w s y ↔ Gives (pauseW o) w s y := by unfold PauseWAt pauseW; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if gives_raise (step_iff (fun _ h => put_iff h) fun _ _ => sayFlow_iff)
/-- One waiter: it is told with the method n unless it is done. -/
def tellOne (n : String) (v f : V) : L Unit := do if (← is (← me f "done")) = true then return () else do let _ ← me f n [v]; return ()
def TellOne (n : String) (v f : V) (w : World) (s : S) (y : R Unit) : Prop := MethK f "done" [] [] w s y fun d s => Truth d w s y fun d s => (d = true → y = (.ok (), s)) ∧ (¬d = true → MethK f n [v] [] w s y fun _ s => y = (.ok (), s))
theorem tellOne_iff {n v f w s y} : TellOne n v f w s y ↔ Gives (tellOne n v f) w s y := by unfold TellOne tellOne; hk
/-- `for waiter in self._drain_waiters: ...` -/
def tellAll (o : V) (n : String) (v : V) : L V := do let q ← rd o "_drain_waiters"; let _ ← forL q () fun _ f => tellOne n v f; return .none
def TellAll (o : V) (n : String) (v : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_drain_waiters" w s y fun q s => For q () (fun _ f s r => TellOne n v f w s r) w s y fun _ s => y = (.ok .none, s)
theorem tellAll_iff {o n v w s y} : TellAll o n v w s y ↔ Gives (tellAll o n v) w s y := by unfold TellAll tellAll; exact step_iff (fun _ h => readP_iff h) fun _ _ => for_iff (fun _ _ _ _ => tellOne_iff) fun _ _ => gives_pure
def resumeW (o : V) : L V := do if (← is (← rd o "_paused")) = true then do let _ ← sets o "_paused" (.bool false); let _ ← sayFlow "%r resumes writing" o; tellAll o "set_result" .none else fail assertN
def ResumeWAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_paused" w s y fun p s => Truth p w s y fun p s => (p = true → Put o "_paused" (.bool false) w s y fun s => Behind (SayFlow "%r resumes writing" o w s) y fun _ s => TellAll o "set_result" .none w s y) ∧
  (¬p = true → y = (.error (builtinX "AssertionError" [] []), s))
theorem resumeW_iff {o w s y} : ResumeWAt o w s y ↔ Gives (resumeW o) w s y := by unfold ResumeWAt resumeW; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => put_iff h) fun _ _ => behind_iff (fun _ => sayFlow_iff) fun _ _ => tellAll_iff) gives_raise
/-- connection_lost(e) of FlowControlMixin -/
def flowLost (o e : V) : L V := do let _ ← sets o "_connection_lost" (.bool true); if (← is (← rd o "_paused")) = true then (if e = .none then tellAll o "set_result" .none else tellAll o "set_exception" e) else return .none
def FlowLost (o e : V) (w : World) (s : S) (y : R V) : Prop := Put o "_connection_lost" (.bool true) w s y fun s => ReadP o "_paused" w s y fun p s => Truth p w s y fun p s => (p = true → (e = .none → TellAll o "set_result" .none w s y) ∧ (¬e = .none → TellAll o "set_exception" e w s y)) ∧ (¬p = true → y = (.ok .none, s))
theorem flowLost_iff {o e w s y} : FlowLost o e w s y ↔ Gives (flowLost o e) w s y := by unfold FlowLost flowLost; hk <;> exact tellAll_iff
def flowLostA (a : V × V) : L V := flowLost a.1 a.2
def FlowLostAt (a : V × V) : World → S → R V → Prop := FlowLost a.1 a.2
theorem flowLostA_iff {a w s y} : FlowLostAt a w s y ↔ Gives (flowLostA a) w s y := flowLost_iff
abbrev resetX : X := builtinX "ConnectionResetError" ["ConnectionError", "OSError"] (cs "Connection lost")
/-- `self._drain_waiters.remove(f)`; h is the exception that goes on. -/
def dropW (o f : V) (h : Names) : L V := do let q ← rd o "_drain_waiters"; let _ ← me q "remove" [f] h; return .none
def DropW (o f : V) (h : Names) (w : World) (s : S) (y : R V) : Prop := ReadP o "_drain_waiters" w s y fun q s => MethK q "remove" [f] h w s y fun _ s => y = (.ok .none, s)
theorem dropW_iff {o f h w s y} : DropW o f h w s y ↔ Gives (dropW o f h) w s y := by unfold DropW dropW; hk
def drainHelp (o : V) : L V := do
  if (← is (← rd o "_connection_lost")) = true then fail resetX else do
    if (← is (← rd o "_paused")) = true then do
      let l ← rd o "_loop"; let f ← me l "create_future"; let q ← rd o "_drain_waiters"; let _ ← me q "append" [f]
      match ← tryL (awaitL f) ["BaseException"] with
      | .inl e => do let _ ← dropW o f (handling e); fail e
      | .inr _ => dropW o f []
    else return .none
def DrainHelpAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_connection_lost" w s y fun c s => Truth c w s y fun c s => (c = true → y = (.error (builtinX "ConnectionResetError" ["ConnectionError", "OSError"] (cs "Connection lost")), s)) ∧
  (¬c = true → ReadP o "_paused" w s y fun p s => Truth p w s y fun p s => (p = true → ReadP o "_loop" w s y fun l s => MethK l "create_future" [] [] w s y fun f s => ReadP o "_drain_waiters" w s y fun q s => MethK q "append" [f] [] w s y fun _ s =>
    Caught (fun r : R V => Awaited f w s r fun v s => r = (.ok v, s)) ["BaseException"] y (fun e s => Behind (DropW o f (handling e) w s) y fun _ s => y = (.error e, s)) fun _ s => DropW o f [] w s y) ∧ (¬p = true → y = (.ok .none, s)))
theorem drainHelp_iff {o w s y} : DrainHelpAt o w s y ↔ Gives (drainHelp o) w s y := by
  unfold DrainHelpAt drainHelp
  refine step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if gives_raise (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if ?_ gives_pure)
  refine step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => ?_
  refine caught_iff (fun _ => ?_) (fun _ _ => behind_iff (fun _ => dropW_iff) fun _ _ => gives_raise) fun _ _ => dropW_iff
  rw [← gives_ret]; exact awaited_iff fun _ _ => gives_pure
/-- FlowControlMixin._get_close_waiter(self, stream): the body is constant. -/
def noWaiter (_ : V × V) : L V := fail notImplX
def NoWaiterAt (_ : V × V) (_ : World) (s : S) (y : R V) : Prop := y = (.error (builtinX "NotImplementedError" ["RuntimeError"] []), s)
theorem noWaiter_iff {a w s y} : NoWaiterAt a w s y ↔ Gives (noWaiter a) w s y := gives_raise

/-! ### StreamReaderProtocol (:180-317) -/
structure ProtoArgs where
  self : V
  reader : V
  cb : Option V
  loop : Option V
/-- What is behind the reader; c is client_connected_cb. -/
def protoRest (a : ProtoArgs) (c : V) : L V := do
  let k : L V := do
    let _ ← sets a.self "_reject_connection" (.bool false); let _ ← sets a.self "_task" .none; let _ ← sets a.self "_transport" .none; let _ ← sets a.self "_client_connected_cb" c; let _ ← sets a.self "_over_ssl" (.bool false)
    let l ← rd a.self "_loop"; let f ← me l "create_future"; let _ ← sets a.self "_closed" f; return .none
  if c = .none then k else do let _ ← sets a.self "_strong_reader" a.reader; k
def ProtoLast (o c : V) (w : World) (s : S) (y : R V) : Prop := Put o "_reject_connection" (.bool false) w s y fun s => Put o "_task" .none w s y fun s => Put o "_transport" .none w s y fun s => Put o "_client_connected_cb" c w s y fun s => Put o "_over_ssl" (.bool false) w s y fun s =>
  ReadP o "_loop" w s y fun l s => MethK l "create_future" [] [] w s y fun f s => Put o "_closed" f w s y fun s => y = (.ok .none, s)
def ProtoRest (a : ProtoArgs) (c : V) (w : World) (s : S) (y : R V) : Prop := (c = .none → ProtoLast a.self c w s y) ∧ (¬c = .none → Put a.self "_strong_reader" a.reader w s y fun s => ProtoLast a.self c w s y)
theorem protoRest_iff {a c w s y} : ProtoRest a c w s y ↔ Gives (protoRest a c) w s y := by unfold ProtoRest protoRest ProtoLast; hk
def protoInit (a : ProtoArgs) : L V := flowRun a.self (dflt a.loop .none) do
  if a.reader = .none then do let _ ← sets a.self "_stream_reader_wr" .none; protoRest a (dflt a.cb .none)
  else do let r ← fn "weakref.ref" [a.reader]; let _ ← sets a.self "_stream_reader_wr" r; let t ← rd a.reader "_source_traceback"; let _ ← sets a.self "_source_traceback" t; protoRest a (dflt a.cb .none)
def ProtoInitAt (a : ProtoArgs) (w : World) (s : S) (y : R V) : Prop := ∀ l, Arg a.loop .none l → ∀ c, Arg a.cb .none c → FlowRun a.self l w s y fun s => (a.reader = .none → Put a.self "_stream_reader_wr" .none w s y fun s => ProtoRest a c w s y) ∧
  (¬a.reader = .none → On (w.ask "weakref.ref" [a.reader] s) y fun r s => Put a.self "_stream_reader_wr" r w s y fun s => ReadP a.reader "_source_traceback" w s y fun t s => Put a.self "_source_traceback" t w s y fun s => ProtoRest a c w s y)
theorem protoInit_iff {a w s y} : ProtoInitAt a w s y ↔ Gives (protoInit a) w s y := by
  unfold ProtoInitAt protoInit; rw [one_iff fun _ => arg_iff, one_iff fun _ => arg_iff]; refine flowRun_iff fun _ => ?_; hk <;> exact protoRest_iff
/-- The property _stream_reader -/
def theReader (o : V) : L V := do if (← rd o "_stream_reader_wr") = .none then return .none else do let r ← me o "_stream_reader_wr"; return r
def TheReaderAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_stream_reader_wr" w s y fun r s => (r = .none → y = (.ok .none, s)) ∧ (¬r = .none → MethK o "_stream_reader_wr" [] [] w s y fun v s => y = (.ok v, s))
theorem theReader_iff {o w s y} : TheReaderAt o w s y ↔ Gives (theReader o) w s y := by unfold TheReaderAt theReader; hk
/-- `self._over_ssl = transport.get_extra_info('sslcontext') is not None` -/
def overSsl (o t : V) : L Unit := do let x ← me t "get_extra_info" [.str (cs "sslcontext")]; let _ ← sets o "_over_ssl" (.bool (decide (x ≠ .none))); return ()
def OverSsl (o t : V) (w : World) (s : S) (y : R Unit) : Prop := MethK t "get_extra_info" [.str (cs "sslcontext")] [] w s y fun x s => Put o "_over_ssl" (.bool (decide (x ≠ .none))) w s y fun s => y = (.ok (), s)
theorem overSsl_iff {o t w s y} : OverSsl o t w s y ↔ Gives (overSsl o t) w s y := by unfold OverSsl overSsl; hk
/-- a is self and transport. -/
def newTransP (a : V × V) : L V := do let _ ← sets a.1 "_transport" a.2; let _ ← overSsl a.1 a.2; let r ← rd a.1 "_stream_reader"; if r = .none then return .none else do let _ ← me r "_replace_transport" [a.2]; return .none
def NewTransPAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := Put a.1 "_transport" a.2 w s y fun s => Behind (OverSsl a.1 a.2 w s) y fun _ s => ReadP a.1 "_stream_reader" w s y fun r s => (r = .none → y = (.ok .none, s)) ∧ (¬r = .none → MethK r "_replace_transport" [a.2] [] w s y fun _ s => y = (.ok .none, s))
theorem newTransP_iff {a w s y} : NewTransPAt a w s y ↔ Gives (newTransP a) w s y := by unfold NewTransPAt newTransP; refine step_iff (fun _ h => put_iff h) fun _ _ => behind_iff (fun _ => overSsl_iff) fun _ _ => ?_; hk
def rejectT : T := cs "An open stream was garbage collected prior to establishing network connection; call \"stream.close()\" explicitly."
def unhandledT : T := cs "Unhandled exception in client_connected_cb"
/-- `self._loop.call_exception_handler(d)` for a new dict d -/
def tellL (o : V) (d : List V) (h : Names) : L Unit := do let l ← rd o "_loop"; let f ← rd l "call_exception_handler"; let d ← lift (newM 0 (.dict (V.list d))); let _ ← app f [d] h; return ()
def TellL (o : V) (d : List V) (h : Names) (w : World) (s : S) (y : R Unit) : Prop := ReadP o "_loop" w s y fun l s => ReadP l "call_exception_handler" w s y fun f s => Called f [newV s 0 (.dict (V.list d))] h w s y fun _ s => y = (.ok (), s)
theorem newM_stepU {k : V → L Unit} {v : V} {w : World} {s y} {P : Prop} (h : P ↔ Gives (k (newV s 0 v)) w s y) : P ↔ Gives (lift (newM 0 v) >>= k) w s y :=
  h.trans (step_iff (P := Gives (k (newV s 0 v)) w s y) (K := fun v s => Gives (k v) w s y) (fun _ h => h _ _) fun _ _ => Iff.rfl)
theorem tellL_iff {o d h w s y} : TellL o d h w s y ↔ Gives (tellL o d h) w s y := by unfold TellL tellL; refine step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => newM_stepU ?_; hk
def pairV (n : String) (v : V) : V := V.list [.str (cs n), v]
/-- The callback of the task, which holds on to self and the transport: a is these two and the task. -/
def doneCb (a : V × V × V) : L V := do
  if (← is (← me a.2.2 "cancelled")) = true then do let _ ← me a.2.1 "close"; return .none else do
    let e ← me a.2.2 "exception"
    if e = .none then return .none else do let _ ← tellL a.1 [pairV "message" (.str unhandledT), pairV "exception" e, pairV "transport" a.2.1] []; let _ ← me a.2.1 "close"; return .none
def DoneCbAt (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := MethK a.2.2 "cancelled" [] [] w s y fun c s => Truth c w s y fun c s => (c = true → MethK a.2.1 "close" [] [] w s y fun _ s => y = (.ok .none, s)) ∧
  (¬c = true → MethK a.2.2 "exception" [] [] w s y fun e s => (e = .none → y = (.ok .none, s)) ∧
    (¬e = .none → Behind (TellL a.1 [V.list [.str (cs "message"), .str (cs "Unhandled exception in client_connected_cb")], V.list [.str (cs "exception"), e], V.list [.str (cs "transport"), a.2.1]] [] w s) y fun _ s => MethK a.2.1 "close" [] [] w s y fun _ s => y = (.ok .none, s)))
theorem doneCb_iff {a w s y} : DoneCbAt a w s y ↔ Gives (doneCb a) w s y := by unfold DoneCbAt doneCb; hk; refine behind_iff (fun _ => tellL_iff) fun _ _ => ?_; hk
/-- What is done with the answer v of client_connected_cb -/
def madeRun (o t v : V) : L V := do
  if (← is (← fn "coroutines.iscoroutine" [v])) = true then do
    let l ← rd o "_loop"; let k ← me l "create_task" [v]; let _ ← sets o "_task" k; let k ← rd o "_task"; let _ ← me k "add_done_callback" [funV "callback" [o, t]]; let _ ← sets o "_strong_reader" .none; return .none
  else do let _ ← sets o "_strong_reader" .none; return .none
def MadeRun (o t v : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "coroutines.iscoroutine" [v] s) y fun c s => Truth c w s y fun c s =>
  (c = true → ReadP o "_loop" w s y fun l s => MethK l "create_task" [v] [] w s y fun k s => Put o "_task" k w s y fun s => ReadP o "_task" w s y fun k s => MethK k "add_done_callback" [V.list [.meth (cs "callback"), o, t]] [] w s y fun _ s => Put o "_strong_reader" .none w s y fun s => y = (.ok .none, s)) ∧
  (¬c = true → Put o "_strong_reader" .none w s y fun s => y = (.ok .none, s))
theorem madeRun_iff {o t v w s y} : MadeRun o t v w s y ↔ Gives (madeRun o t v) w s y := by unfold MadeRun madeRun; hk
/-- `except Exception as e` -/
def madeBad (o t : V) (e : X) : L V := do let _ ← tellL o [pairV "message" (.str unhandledT), pairV "exception" (excObj e), pairV "transport" t] (handling e); let _ ← me t "close" [] (handling e); let _ ← sets o "_strong_reader" .none; return .none
def MadeBad (o t : V) (e : X) (w : World) (s : S) (y : R V) : Prop := Behind (TellL o [V.list [.str (cs "message"), .str (cs "Unhandled exception in client_connected_cb")], V.list [.str (cs "exception"), excObj e], V.list [.str (cs "transport"), t]] (handling e) w s) y fun _ s =>
  MethK t "close" [] (handling e) w s y fun _ s => Put o "_strong_reader" .none w s y fun s => y = (.ok .none, s)
theorem madeBad_iff {o t e w s y} : MadeBad o t e w s y ↔ Gives (madeBad o t e) w s y := by unfold MadeBad madeBad; refine behind_iff (fun _ => tellL_iff) fun _ _ => ?_; hk
/-- Behind the reader: r is the reader, or None. -/
def madeCb (o t r : V) : L V := do
  let _ ← overSsl o t
  if (← rd o "_client_connected_cb") = .none then return .none else do
    let l ← rd o "_loop"; let m ← fn "StreamWriter" [t, o, r, l]
    match ← tryL (me o "_client_connected_cb" [r, m] >>= fun v => return v) ["Exception"] with
    | .inl e => madeBad o t e
    | .inr v => madeRun o t v
def MadeCb (o t r : V) (w : World) (s : S) (y : R V) : Prop := Behind (OverSsl o t w s) y fun _ s => ReadP o "_client_connected_cb" w s y fun c s => (c = .none → y = (.ok .none, s)) ∧ (¬c = .none → ReadP o "_loop" w s y fun l s => On (w.ask "StreamWriter" [t, o, r, l] s) y fun m s =>
  Caught (fun q : R V => MethK o "_client_connected_cb" [r, m] [] w s q fun v s => q = (.ok v, s)) ["Exception"] y (fun e s => MadeBad o t e w s y) fun v s => MadeRun o t v w s y)
theorem madeCb_iff {o t r w s y} : MadeCb o t r w s y ↔ Gives (madeCb o t r) w s y := by
  unfold MadeCb madeCb; refine behind_iff (fun _ => overSsl_iff) fun _ _ => ?_; hk
  · exact madeBad_iff
  · exact madeRun_iff
def connMade (a : V × V) : L V := do
  if (← is (← rd a.1 "_reject_connection")) = true then do
    let end_ : List V → L V := fun d => do let _ ← tellL a.1 (pairV "message" (.str rejectT) :: d) []; let _ ← me a.2 "abort"; return .none
    if (← is (← rd a.1 "_source_traceback")) = true then do let b ← rd a.1 "_source_traceback"; end_ [pairV "source_traceback" b] else end_ []
  else do
    let _ ← sets a.1 "_transport" a.2; let r ← rd a.1 "_stream_reader"
    if r = .none then madeCb a.1 a.2 r else do let _ ← me r "set_transport" [a.2]; madeCb a.1 a.2 r
def RejectAt (o t : V) (d : List V) (w : World) (s : S) (y : R V) : Prop := Behind (TellL o (V.list [.str (cs "message"), .str (cs "An open stream was garbage collected prior to establishing network connection; call \"stream.close()\" explicitly.")] :: d) [] w s) y fun _ s => MethK t "abort" [] [] w s y fun _ s => y = (.ok .none, s)
def ConnMadeAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := ReadP a.1 "_reject_connection" w s y fun j s => Truth j w s y fun j s =>
  (j = true → ReadP a.1 "_source_traceback" w s y fun b s => Truth b w s y fun b s => (b = true → ReadP a.1 "_source_traceback" w s y fun b s => RejectAt a.1 a.2 [V.list [.str (cs "source_traceback"), b]] w s y) ∧ (¬b = true → RejectAt a.1 a.2 [] w s y)) ∧
  (¬j = true → Put a.1 "_transport" a.2 w s y fun s => ReadP a.1 "_stream_reader" w s y fun r s => (r = .none → MadeCb a.1 a.2 r w s y) ∧ (¬r = .none → MethK r "set_transport" [a.2] [] w s y fun _ s => MadeCb a.1 a.2 r w s y))
theorem connMade_iff {a w s y} : ConnMadeAt a w s y ↔ Gives (connMade a) w s y := by
  have e : ∀ {d s}, RejectAt a.1 a.2 d w s y ↔ Gives (do let _ ← tellL a.1 (pairV "message" (.str rejectT) :: d) []; let _ ← me a.2 "abort"; return .none : L V) w s y := by
    intro d s; unfold RejectAt; refine behind_iff (fun _ => tellL_iff) fun _ _ => ?_; hk
  unfold ConnMadeAt connMade; hk <;> first | exact madeCb_iff | exact e
/-- `f.n(None)` for no exception, and else `f.m(e)` -/
def tellBy (f e : V) (n m : String) (l : List V) : L Unit := do if e = .none then do let _ ← me f n l; return () else do let _ ← me f m [e]; return ()
def TellBy (f e : V) (n m : String) (l : List V) (w : World) (s : S) (y : R Unit) : Prop := (e = .none → MethK f n l [] w s y fun _ s => y = (.ok (), s)) ∧ (¬e = .none → MethK f m [e] [] w s y fun _ s => y = (.ok (), s))
theorem tellBy_iff {f e n m l w s y} : TellBy f e n m l w s y ↔ Gives (tellBy f e n m l) w s y := by unfold TellBy tellBy; hk
def connLost (a : V × V) : L V := do
  let r ← rd a.1 "_stream_reader"; let _ ← (if r = .none then return () else tellBy r a.2 "feed_eof" "set_exception" [])
  let f ← rd a.1 "_closed"; let d ← is (← me f "done"); let _ ← (if d = true then return () else do let f ← rd a.1 "_closed"; tellBy f a.2 "set_result" "set_exception" [.none])
  let _ ← flowLost a.1 a.2; let _ ← sets a.1 "_stream_reader_wr" .none; let _ ← sets a.1 "_task" .none; let _ ← sets a.1 "_transport" .none; return .none
def ConnLostAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := ReadP a.1 "_stream_reader" w s y fun r s => Behind (fun q : R Unit => (r = .none → q = (.ok (), s)) ∧ (¬r = .none → TellBy r a.2 "feed_eof" "set_exception" [] w s q)) y fun _ s =>
  ReadP a.1 "_closed" w s y fun f s => MethK f "done" [] [] w s y fun d s => Truth d w s y fun d s => Behind (fun q : R Unit => (d = true → q = (.ok (), s)) ∧ (¬d = true → ReadP a.1 "_closed" w s q fun f s => TellBy f a.2 "set_result" "set_exception" [.none] w s q)) y fun _ s =>
  Behind (FlowLost a.1 a.2 w s) y fun _ s => Put a.1 "_stream_reader_wr" .none w s y fun s => Put a.1 "_task" .none w s y fun s => Put a.1 "_transport" .none w s y fun s => y = (.ok .none, s)
theorem connLost_iff {a w s y} : ConnLostAt a w s y ↔ Gives (connLost a) w s y := by
  unfold ConnLostAt connLost; refine step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => gives_if gives_pure tellBy_iff) fun _ _ => ?_
  refine step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => ?_
  refine behind_iff (fun _ => gives_if gives_pure (step_iff (fun _ h => readP_iff h) fun _ _ => tellBy_iff)) fun _ _ => behind_iff (fun _ => flowLost_iff) fun _ _ => ?_; hk
def dataIn (a : V × V) : L V := do let r ← rd a.1 "_stream_reader"; if r = .none then return .none else do let _ ← me r "feed_data" [a.2]; return .none
def DataInAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := ReadP a.1 "_stream_reader" w s y fun r s => (r = .none → y = (.ok .none, s)) ∧ (¬r = .none → MethK r "feed_data" [a.2] [] w s y fun _ s => y = (.ok .none, s))
theorem dataIn_iff {a w s y} : DataInAt a w s y ↔ Gives (dataIn a) w s y := by unfold DataInAt dataIn; hk
def eofIn (o : V) : L V := do
  let r ← rd o "_stream_reader"; let _ ← (if r = .none then return () else do let _ ← me r "feed_eof"; return ()); let b ← is (← rd o "_over_ssl"); return .bool (!b)
def EofInAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_stream_reader" w s y fun r s => Behind (fun q : R Unit => (r = .none → q = (.ok (), s)) ∧ (¬r = .none → MethK r "feed_eof" [] [] w s q fun _ s => q = (.ok (), s))) y fun _ s =>
  ReadP o "_over_ssl" w s y fun b s => Truth b w s y fun b s => y = (.ok (.bool (!b)), s)
theorem eofIn_iff {o w s y} : EofInAt o w s y ↔ Gives (eofIn o) w s y := by unfold EofInAt eofIn; refine step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => by hk) fun _ _ => ?_; hk
/-- StreamReaderProtocol._get_close_waiter(self, stream): stream is not looked at. -/
def closeW (a : V × V) : L V := readOf "_closed" a.1
def CloseWAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := ReadP a.1 "_closed" w s y fun v s => y = (.ok v, s)
theorem closeW_iff {a w s y} : CloseWAt a w s y ↔ Gives (closeW a) w s y := readOf_iff
def delP (o : V) : L V := do
  match ← tryL (rd o "_closed" >>= fun v => return v) ["AttributeError"] with
  | .inl _ => return .none
  | .inr f => do if (← is (← me f "done")) = true then do if (← is (← me f "cancelled")) = true then return .none else do let _ ← me f "exception"; return .none else return .none
def DelPAt (o : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun r : R V => ReadP o "_closed" w s r fun v s => r = (.ok v, s)) ["AttributeError"] y (fun _ s => y = (.ok .none, s)) fun f s => MethK f "done" [] [] w s y fun d s => Truth d w s y fun d s =>
  (d = true → MethK f "cancelled" [] [] w s y fun c s => Truth c w s y fun c s => (c = true → y = (.ok .none, s)) ∧ (¬c = true → MethK f "exception" [] [] w s y fun _ s => y = (.ok .none, s))) ∧ (¬d = true → y = (.ok .none, s))
theorem delP_iff {o w s y} : DelPAt o w s y ↔ Gives (delP o) w s y := by unfold DelPAt delP; exact caught_iff (fun _ => by hk) (fun _ _ => gives_pure) fun _ _ => by hk

/-! ### StreamWriter (:320-421) -/
structure WriterArgs where
  self : V
  transport : V
  protocol : V
  reader : V
  loop : V
def writerInit (a : WriterArgs) : L V := do
  let k : L V := do let _ ← sets a.self "_reader" a.reader; let _ ← sets a.self "_loop" a.loop; let l ← rd a.self "_loop"; let f ← me l "create_future"; let _ ← sets a.self "_complete_fut" f; let f ← rd a.self "_complete_fut"; let _ ← me f "set_result" [.none]; return .none
  let _ ← sets a.self "_transport" a.transport; let _ ← sets a.self "_protocol" a.protocol
  if a.reader = .none then k else do if (← is (← fn "isinstance" [a.reader, cls "StreamReader"])) = true then k else fail assertN
def WriterRest (a : WriterArgs) (w : World) (s : S) (y : R V) : Prop := Put a.self "_reader" a.reader w s y fun s => Put a.self "_loop" a.loop w s y fun s => ReadP a.self "_loop" w s y fun l s => MethK l "create_future" [] [] w s y fun f s => Put a.self "_complete_fut" f w s y fun s =>
  ReadP a.self "_complete_fut" w s y fun f s => MethK f "set_result" [.none] [] w s y fun _ s => y = (.ok .none, s)
def WriterInitAt (a : WriterArgs) (w : World) (s : S) (y : R V) : Prop := Put a.self "_transport" a.transport w s y fun s => Put a.self "_protocol" a.protocol w s y fun s => (a.reader = .none → WriterRest a w s y) ∧
  (¬a.reader = .none → On (w.ask "isinstance" [a.reader, .meth (cs "StreamReader")] s) y fun b s => Truth b w s y fun b s => (b = true → WriterRest a w s y) ∧ (¬b = true → y = (.error (builtinX "AssertionError" [] []), s)))
theorem writerInit_iff {a w s y} : WriterInitAt a w s y ↔ Gives (writerInit a) w s y := by unfold WriterInitAt writerInit WriterRest; fk
def writerRepr (o : V) : L V := do
  let c ← rd o "__class__"; let n ← rd c "__name__"; let t ← rd o "_transport"; let t ← lift (repA t); let r ← rd o "_reader"
  let l ← (if r = .none then return [n, .str (cs "transport=" ++ t)] else do let r ← rd o "_reader"; let r ← lift (repA r); return [n, .str (cs "transport=" ++ t), .str (cs "reader=" ++ r)] : L (List V))
  let x ← lift (textsM 0 l); return .str (cs "<" ++ (spaced x ++ cs ">"))
def WriterReprAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "__class__" w s y fun c s => ReadP c "__name__" w s y fun n s => ReadP o "_transport" w s y fun t s => RepW w y .whole t s fun t s => ReadP o "_reader" w s y fun r s =>
  Behind (fun q : R (List V) => (r = .none → q = (.ok [n, .str (cs "transport=" ++ t)], s)) ∧ (¬r = .none → ReadP o "_reader" w s q fun r s => RepW w q .whole r s fun r s => q = (.ok [n, .str (cs "transport=" ++ t), .str (cs "reader=" ++ r)], s))) y fun l s =>
  Texts s y 0 l fun x => y = (.ok (.str (cs "<" ++ ((x.intersperse (cs " ")).flatten ++ cs ">"))), s)
theorem writerRepr_iff {o w s y} : WriterReprAt o w s y ↔ Gives (writerRepr o) w s y := by
  unfold WriterReprAt writerRepr; refine step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => repW_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => ?_
  refine behind_iff (fun _ => gives_if gives_pure (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => repW_iff h) fun _ _ => gives_pure)) fun _ s => ?_
  exact step_iff (K := fun t s => y = (.ok (.str (cs "<" ++ ((t.intersperse (cs " ")).flatten ++ cs ">"))), s)) (fun _ h => texts_iff fun _ => h _ _) fun _ _ => gives_pure
/-- `return self._transport.n(*l)` -/
def askT (n : String) (l : List V) (o : V) : L V := do let t ← rd o "_transport"; let v ← me t n l; return v
def AskT (n : String) (l : List V) (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_transport" w s y fun t s => MethK t n l [] w s y fun v s => y = (.ok v, s)
theorem askT_iff {n l o w s y} : AskT n l o w s y ↔ Gives (askT n l o) w s y := by unfold AskT askT; hk
/-- `self._transport.n(data)`: None -/
def writeT (n : String) (a : V × V) : L V := do let t ← rd a.1 "_transport"; let _ ← me t n [a.2]; return .none
def WriteTAt (n : String) (a : V × V) (w : World) (s : S) (y : R V) : Prop := ReadP a.1 "_transport" w s y fun t s => MethK t n [a.2] [] w s y fun _ s => y = (.ok .none, s)
theorem writeT_iff {n a w s y} : WriteTAt n a w s y ↔ Gives (writeT n a) w s y := by unfold WriteTAt writeT; hk
/-- a is self, name and default. -/
def extraW (a : V × V × Option V) : L V := askT "get_extra_info" [a.2.1, dflt a.2.2 .none] a.1
def ExtraWAt (a : V × V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ d, Arg a.2.2 .none d → ReadP a.1 "_transport" w s y fun t s => MethK t "get_extra_info" [a.2.1, d] [] w s y fun v s => y = (.ok v, s)
theorem extraW_iff {a w s y} : ExtraWAt a w s y ↔ Gives (extraW a) w s y := by unfold ExtraWAt extraW; rw [one_iff fun _ => arg_iff]; exact askT_iff
def waitClosed (o : V) : L V := do let p ← rd o "_protocol"; let f ← me p "_get_close_waiter" [o]; let _ ← awaitL f; return .none
def WaitClosedAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_protocol" w s y fun p s => MethK p "_get_close_waiter" [o] [] w s y fun f s => Awaited f w s y fun _ s => y = (.ok .none, s)
theorem waitClosed_iff {o w s y} : WaitClosedAt o w s y ↔ Gives (waitClosed o) w s y := by unfold WaitClosedAt waitClosed; hk; exact awaited_iff fun _ _ => gives_pure
/-- What is behind the look at the reader -/
def drainEnd (o : V) : L V := do
  let last : L V := do let p ← rd o "_protocol"; let f ← me p "_drain_helper"; let _ ← awaitL f; return .none
  let t ← rd o "_transport"; if (← is (← me t "is_closing")) = true then do let z ← fn "sleep" [.int 0]; let _ ← awaitL z; last else last
def DrainLast (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_protocol" w s y fun p s => MethK p "_drain_helper" [] [] w s y fun f s => Awaited f w s y fun _ s => y = (.ok .none, s)
def DrainEnd (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_transport" w s y fun t s => MethK t "is_closing" [] [] w s y fun c s => Truth c w s y fun c s => (c = true → On (w.ask "sleep" [.int 0] s) y fun z s => Awaited z w s y fun _ s => DrainLast o w s y) ∧ (¬c = true → DrainLast o w s y)
theorem drainEnd_iff {o w s y} : DrainEnd o w s y ↔ Gives (drainEnd o) w s y := by
  unfold DrainEnd drainEnd DrainLast; hk
  · refine awaited_iff fun _ _ => ?_; hk; exact awaited_iff fun _ _ => gives_pure
  · exact awaited_iff fun _ _ => gives_pure
def drainW (o : V) : L V := do
  if (← rd o "_reader") = .none then drainEnd o else do let r ← rd o "_reader"; let e ← me r "exception"; if e = .none then drainEnd o else raiseE e
def DrainWAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_reader" w s y fun r s => (r = .none → DrainEnd o w s y) ∧ (¬r = .none → ReadP o "_reader" w s y fun r s => MethK r "exception" [] [] w s y fun e s => (e = .none → DrainEnd o w s y) ∧ (¬e = .none → RaiseE e s y))
theorem drainW_iff {o w s y} : DrainWAt o w s y ↔ Gives (drainW o) w s y := by unfold DrainWAt drainW; hk <;> first | exact drainEnd_iff | exact raiseE_iff
structure TlsArgs where
  self : V
  ctx : V
  host : Option V
  shake : Option V
  shut : Option V
def startTls (a : TlsArgs) : L V := do
  let p ← rd a.self "_protocol"; let c ← rd p "_client_connected_cb"; let p ← rd a.self "_protocol"; let d ← me a.self "drain"; let _ ← awaitL d
  let l ← rd a.self "_loop"; let f ← rd l "start_tls"; let t ← rd a.self "_transport"
  let v ← app f [t, p, a.ctx] [(cs "server_side", .bool (decide (c ≠ .none))), (cs "server_hostname", dflt a.host .none), (cs "ssl_handshake_timeout", dflt a.shake .none), (cs "ssl_shutdown_timeout", dflt a.shut .none)]
  let n ← awaitL v; let _ ← sets a.self "_transport" n; let _ ← me p "_replace_transport" [n]; return .none
def StartTlsAt (a : TlsArgs) (w : World) (s : S) (y : R V) : Prop := ∀ h, Arg a.host .none h → ∀ i, Arg a.shake .none i → ∀ j, Arg a.shut .none j → ReadP a.self "_protocol" w s y fun p s => ReadP p "_client_connected_cb" w s y fun c s => ReadP a.self "_protocol" w s y fun p s =>
  MethK a.self "drain" [] [] w s y fun d s => Awaited d w s y fun _ s => ReadP a.self "_loop" w s y fun l s => ReadP l "start_tls" w s y fun f s => ReadP a.self "_transport" w s y fun t s =>
  Called f [t, p, a.ctx] [(cs "server_side", .bool (decide (c ≠ .none))), (cs "server_hostname", h), (cs "ssl_handshake_timeout", i), (cs "ssl_shutdown_timeout", j)] w s y fun v s => Awaited v w s y fun n s => Put a.self "_transport" n w s y fun s => MethK p "_replace_transport" [n] [] w s y fun _ s => y = (.ok .none, s)
theorem startTls_iff {a w s y} : StartTlsAt a w s y ↔ Gives (startTls a) w s y := by
  unfold StartTlsAt startTls; rw [one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff]; hk; refine awaited_iff fun _ _ => ?_; hk; refine awaited_iff fun _ _ => ?_; hk
/-- a is self and warnings, whose default is the module. -/
def delW (a : V × Option V) : L V := do
  let t ← rd a.1 "_transport"
  if (← is (← me t "is_closing")) = true then return .none else do
    let l ← rd a.1 "_loop"
    if (← is (← me l "is_closed")) = true then do let _ ← me (dflt a.2 (cls "warnings")) "warn" [.str (cs "loop is closed"), cls "ResourceWarning"]; return .none
    else do let _ ← me a.1 "close"; let f ← rd (dflt a.2 (cls "warnings")) "warn"; let r ← lift (repA a.1); let _ ← app f [.str (cs "unclosed " ++ r), cls "ResourceWarning"]; return .none
def DelWAt (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ m, Arg a.2 (.meth (cs "warnings")) m → ReadP a.1 "_transport" w s y fun t s => MethK t "is_closing" [] [] w s y fun c s => Truth c w s y fun c s => (c = true → y = (.ok .none, s)) ∧
  (¬c = true → ReadP a.1 "_loop" w s y fun l s => MethK l "is_closed" [] [] w s y fun d s => Truth d w s y fun d s => (d = true → MethK m "warn" [.str (cs "loop is closed"), .meth (cs "ResourceWarning")] [] w s y fun _ s => y = (.ok .none, s)) ∧
    (¬d = true → MethK a.1 "close" [] [] w s y fun _ s => ReadP m "warn" w s y fun f s => RepW w y .whole a.1 s fun r s => Called f [.str (cs "unclosed " ++ r), .meth (cs "ResourceWarning")] [] w s y fun _ s => y = (.ok .none, s)))
theorem delW_iff {a w s y} : DelWAt a w s y ↔ Gives (delW a) w s y := by unfold DelWAt delW; rw [one_iff fun _ => arg_iff]; hk

/-! ### The openers (:26-113) -/
structure OpenArgs where
  /-- host and port, or path -/
  place : List V
  limit : Option V
  kwds : Names
/-- open_connection() with n = "create_connection", and open_unix_connection() with n = "create_unix_connection"; the function that makes the protocol gives the one that is there. -/
def openBy (n : String) (a : OpenArgs) : L V := do
  let l ← fn "events.get_running_loop"; let r ← fn "StreamReader" [] [(cs "limit", dflt a.limit (.int 65536)), (cs "loop", l)]; let p ← fn "StreamReaderProtocol" [r] [(cs "loop", l)]
  let c ← me l n (funV "<lambda>" [p] :: a.place) a.kwds; let v ← awaitL c; let q ← lift (unpackS 2 v); let m ← fn "StreamWriter" [q.getD 0 .none, p, r, l]; return V.list [r, m]
def OpenByAt (n : String) (a : OpenArgs) (w : World) (s : S) (y : R V) : Prop := ∀ m, Arg a.limit (.int 65536) m → On (w.ask "events.get_running_loop" [] s) y fun l s => On (w.ask "StreamReader" [] s [(cs "limit", m), (cs "loop", l)]) y fun r s => On (w.ask "StreamReaderProtocol" [r] s [(cs "loop", l)]) y fun p s =>
  MethK l n (V.list [.meth (cs "<lambda>"), p] :: a.place) a.kwds w s y fun c s => Awaited c w s y fun v s => UnpackS 2 v w s y fun q s => On (w.ask "StreamWriter" [q.getD 0 .none, p, r, l] s) y fun m s => y = (.ok (V.list [r, m]), s)
theorem openBy_iff {n a w s y} : OpenByAt n a w s y ↔ Gives (openBy n a) w s y := by unfold OpenByAt openBy; rw [one_iff fun _ => arg_iff]; hk; refine awaited_iff fun _ _ => step_iff (fun _ h => unpackS_iff h) fun _ _ => ?_; hk
/-- host and port are None when they are left out, as path is. -/
def openConn (a : Option V × Option V × Option V × Names) : L V := openBy "create_connection" ⟨[dflt a.1 .none, dflt a.2.1 .none], a.2.2.1, a.2.2.2⟩
def OpenConnAt (a : Option V × Option V × Option V × Names) (w : World) (s : S) (y : R V) : Prop := ∀ h, Arg a.1 .none h → ∀ p, Arg a.2.1 .none p → OpenByAt "create_connection" ⟨[h, p], a.2.2.1, a.2.2.2⟩ w s y
theorem openConn_iff {a w s y} : OpenConnAt a w s y ↔ Gives (openConn a) w s y := by unfold OpenConnAt openConn; rw [one_iff fun _ => arg_iff, one_iff fun _ => arg_iff]; exact openBy_iff
def openUnix (a : Option V × Option V × Names) : L V := openBy "create_unix_connection" ⟨[dflt a.1 .none], a.2.1, a.2.2⟩
def OpenUnixAt (a : Option V × Option V × Names) (w : World) (s : S) (y : R V) : Prop := ∀ p, Arg a.1 .none p → OpenByAt "create_unix_connection" ⟨[p], a.2.1, a.2.2⟩ w s y
theorem openUnix_iff {a w s y} : OpenUnixAt a w s y ↔ Gives (openUnix a) w s y := by unfold OpenUnixAt openUnix; rw [one_iff fun _ => arg_iff]; exact openBy_iff
/-- `lambda: protocol` -/
def lamP (p : V) : L V := return p
def LamPAt (p : V) (_ : World) (s : S) (y : R V) : Prop := y = (.ok p, s)
theorem lamP_iff {p w s y} : LamPAt p w s y ↔ Gives (lamP p) w s y := gives_pure
/-- What start_server() and start_unix_server() do with the callback c; the function that makes a protocol holds on to it, to the limit and to the loop. -/
def startBy (n : String) (c : V) (a : OpenArgs) : L V := do let l ← fn "events.get_running_loop"; let v ← me l n (funV "factory" [c, dflt a.limit (.int 65536), l] :: a.place) a.kwds; let v ← awaitL v; return v
def StartByAt (n : String) (c : V) (a : OpenArgs) (w : World) (s : S) (y : R V) : Prop := ∀ m, Arg a.limit (.int 65536) m → On (w.ask "events.get_running_loop" [] s) y fun l s => MethK l n (V.list [.meth (cs "factory"), c, m, l] :: a.place) a.kwds w s y fun v s => Awaited v w s y fun v s => y = (.ok v, s)
theorem startBy_iff {n c a w s y} : StartByAt n c a w s y ↔ Gives (startBy n c a) w s y := by unfold StartByAt startBy; rw [one_iff fun _ => arg_iff]; hk; rw [← gives_ret]; exact awaited_iff fun _ _ => gives_pure
def startServer (a : V × Option V × Option V × Option V × Names) : L V := startBy "create_server" a.1 ⟨[dflt a.2.1 .none, dflt a.2.2.1 .none], a.2.2.2.1, a.2.2.2.2⟩
def StartServerAt (a : V × Option V × Option V × Option V × Names) (w : World) (s : S) (y : R V) : Prop := ∀ h, Arg a.2.1 .none h → ∀ p, Arg a.2.2.1 .none p → StartByAt "create_server" a.1 ⟨[h, p], a.2.2.2.1, a.2.2.2.2⟩ w s y
theorem startServer_iff {a w s y} : StartServerAt a w s y ↔ Gives (startServer a) w s y := by unfold StartServerAt startServer; rw [one_iff fun _ => arg_iff, one_iff fun _ => arg_iff]; exact startBy_iff
def startUnix (a : V × Option V × Option V × Names) : L V := startBy "create_unix_server" a.1 ⟨[dflt a.2.1 .none], a.2.2.1, a.2.2.2⟩
def StartUnixAt (a : V × Option V × Option V × Names) (w : World) (s : S) (y : R V) : Prop := ∀ p, Arg a.2.1 .none p → StartByAt "create_unix_server" a.1 ⟨[p], a.2.2.1, a.2.2.2⟩ w s y
theorem startUnix_iff {a w s y} : StartUnixAt a w s y ↔ Gives (startUnix a) w s y := by unfold StartUnixAt startUnix; rw [one_iff fun _ => arg_iff]; exact startBy_iff
/-- A call of `factory`: a is the callback, the limit and the loop that it holds on to. -/
def factoryP (a : V × V × V) : L V := do let r ← fn "StreamReader" [] [(cs "limit", a.2.1), (cs "loop", a.2.2)]; let p ← fn "StreamReaderProtocol" [r, a.1] [(cs "loop", a.2.2)]; return p
def FactoryPAt (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "StreamReader" [] s [(cs "limit", a.2.1), (cs "loop", a.2.2)]) y fun r s => On (w.ask "StreamReaderProtocol" [r, a.1] s [(cs "loop", a.2.2)]) y fun p s => y = (.ok p, s)
theorem factoryP_iff {a w s y} : FactoryPAt a w s y ↔ Gives (factoryP a) w s y := by unfold FactoryPAt factoryP; hk
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
