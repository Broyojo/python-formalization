import PyLean.TextLibs.Aio.SelGram
import PyLean.TextLibs.Aio.SelServe

/-! Lib/asyncio/unix_events.py, CPython 3.15.2: the event loop and its signals, the factories of pipe transports (:39-196, 1012-1021), with the laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- _sighandler_noop(signum, frame) (:39-41), a constant -/
def usgNoop (_a : V × V) : L V := return .none
def UsgNoop (_a : V × V) (_ : World) (s : S) (y : R V) : Prop := y = (.ok (.none), s)
theorem usgNoop_iff {_a w s y} : UsgNoop _a w s y ↔ Gives (usgNoop _a) w s y := by
  unfold UsgNoop usgNoop; exact gives_pure
/-- waitstatus_to_exitcode(status) (:44-51) -/
def usgCode (v : V) : L V := do match ← tryL (α := V) (fn "os.waitstatus_to_exitcode" [v] [] >>= fun r => return r) ["ValueError"] with | .inl _e => (return v) | .inr r => (return r)
def UsgCode (v : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => On (w.ask "os.waitstatus_to_exitcode" [v] s []) z' fun r s => z' = (.ok (r), s)) ["ValueError"] y (fun _e s => y = (.ok (v), s)) (fun r s => y = (.ok (r), s))
theorem usgCode_iff {v w s y} : UsgCode v w s y ↔ Gives (usgCode v) w s y := by
  unfold UsgCode usgCode; exact caught_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (fun _ _ => gives_pure) (fun _ _ => gives_pure)

/-- can_use_pidfd() (:1012-1021) -/
def usgCan (_u : Unit) : L V := do let h ← askF "hasattr" [cls "os", st "pidfd_open"] []; if h = true then do match ← tryL (α := V) (do let i ← fn "os.getpid" [] []; let d ← fn "os.pidfd_open" [i,.int 0] []; let _ ← fn "os.close" [d] []; return .bool true) ["OSError"] with | .inl _e => (return .bool false) | .inr r => (return r) else return .bool false
def UsgCan (_u : Unit) (w : World) (s : S) (y : R V) : Prop := Behind (AskF "hasattr" [cls "os", st "pidfd_open"] [] w s) y fun h s => (h = true → Caught (fun z' : R V => On (w.ask "os.getpid" [] s []) z' fun i s => On (w.ask "os.pidfd_open" [i,.int 0] s []) z' fun d s => On (w.ask "os.close" [d] s []) z' fun _ s => z' = (.ok (.bool true), s)) ["OSError"] y (fun _e s => y = (.ok (.bool false), s)) (fun r s => y = (.ok (r), s))) ∧ (¬h = true → y = (.ok (.bool false), s))
theorem usgCan_iff {_u w s y} : UsgCan _u w s y ↔ Gives (usgCan _u) w s y := by
  unfold UsgCan usgCan; exact behind_iff (fun _ => askF_iff) fun _ _ => gives_if (caught_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (fun _ _ => gives_pure) (fun _ _ => gives_pure)) (gives_pure)
/-- __init__(selector=None) (:61-68); super().__init__(selector) is that of BaseSelectorEventLoop. -/
def usgInit (a : V × Option V) : L V := do let p := dflt a.2 .none; let _ ← slInit (a.1, some p); let d ← lift (newM 0 (.dict .nil)); let _ ← sets a.1 "_signal_handlers" d; let d ← lift (newM 0 (.dict .nil)); let _ ← sets a.1 "_unix_server_sockets" d; let c ← usgCan (); let b ← lift (truthM c); if b = true then do let r ← fn "_PidfdChildWatcher" [] []; let _ ← sets a.1 "_watcher" r; return .none else do let r ← fn "_ThreadedChildWatcher" [] []; let _ ← sets a.1 "_watcher" r; return .none
def UsgInit (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ p, Arg a.2 .none p → Behind (SlInit (a.1, some p) w s) y fun _ s => NewD (.dict .nil) s y fun d s => Put a.1 "_signal_handlers" d w s y fun s => NewD (.dict .nil) s y fun d s => Put a.1 "_unix_server_sockets" d w s y fun s => Behind (UsgCan () w s) y fun c s => Truth c w s y fun b s => (b = true → On (w.ask "_PidfdChildWatcher" [] s []) y fun r s => Put a.1 "_watcher" r w s y fun s => y = (.ok (.none), s)) ∧ (¬b = true → On (w.ask "_ThreadedChildWatcher" [] s []) y fun r s => Put a.1 "_watcher" r w s y fun s => y = (.ok (.none), s))
theorem usgInit_iff {a w s y} : UsgInit a w s y ↔ Gives (usgInit a) w s y := by
  unfold UsgInit usgInit; exact (one_iff fun _ => arg_iff).trans (behind_iff (fun _ => slInit_iff) fun _ _ => step_iff (fun _ h => newD_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => newD_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => behind_iff (fun _ => usgCan_iff) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure) (step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure))
/-- close() (:70-82); super().close() is that of BaseSelectorEventLoop. -/
def usgClose (o : V) : L V := do let _ ← slClose o; let z ← askF "sys.is_finalizing" [] []; if z = true then do let b ← flagL o "_signal_handlers"; if b = true then do let r ← lift (repA o); let _ ← fn "warnings.warn" [.str (cs "Closing the loop " ++ (r ++ cs " on interpreter shutdown stage, skipping signal handlers removal")),cls "ResourceWarning"] [(cs "source",o)]; let d ← rd o "_signal_handlers"; let _ ← me d "clear" [] []; return .none else return .none else do let d ← rd o "_signal_handlers"; let l ← listL d; let _ ← forL (V.list l) () fun _ n => (do let _ ← me o "remove_signal_handler" [n] []; return () : L Unit); return .none
def UsgClose (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (SlClose o w s) y fun _ s => Behind (AskF "sys.is_finalizing" [] [] w s) y fun z s => (z = true → Behind (FlagL o "_signal_handlers" w s) y fun b s => (b = true → RepW w y .whole o s fun r s => On (w.ask "warnings.warn" [.str (cs "Closing the loop " ++ (r ++ cs " on interpreter shutdown stage, skipping signal handlers removal")),cls "ResourceWarning"] s [(cs "source",o)]) y fun _ s => ReadP o "_signal_handlers" w s y fun d s => MethK d "clear" [] [] w s y fun _ s => y = (.ok (.none), s)) ∧ (¬b = true → y = (.ok (.none), s))) ∧ (¬z = true → ReadP o "_signal_handlers" w s y fun d s => ListOf d w s y fun l s => For (V.list l) () (fun _ n s z' => MethK o "remove_signal_handler" [n] [] w s z' fun _ s => z' = (.ok (()), s)) w s y fun _ s => y = (.ok (.none), s))
theorem usgClose_iff {o w s y} : UsgClose o w s y ↔ Gives (usgClose o) w s y := by
  unfold UsgClose usgClose; exact behind_iff (fun _ => slClose_iff) fun _ _ => behind_iff (fun _ => askF_iff) fun _ _ => gives_if (behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (step_iff (fun _ h => repW_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (gives_pure)) (step_iff (fun _ h => readP_iff h) fun _ _ => listOf_iff fun _ _ => for_iff (fun _ _ _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) fun _ _ => gives_pure)
/-- _process_self_data(data) (:84-89) -/
def usgData (a : V × V) : L V := do let _ ← forL a.2 () fun _ n => (do let b ← lift (truthM n); whenL b (do let _ ← me a.1 "_handle_signal" [n] []; return ()) : L Unit); return .none
def UsgData (a : V × V) (w : World) (s : S) (y : R V) : Prop := For a.2 () (fun _ n s z' => Truth n w s z' fun b s => WhenL b (fun s z' => MethK a.1 "_handle_signal" [n] [] w s z' fun _ s => z' = (.ok (()), s)) s z') w s y fun _ s => y = (.ok (.none), s)
theorem usgData_iff {a w s y} : UsgData a w s y ↔ Gives (usgData a) w s y := by
  unfold UsgData usgData; exact for_iff (fun _ _ _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => whenL_iff fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) fun _ _ => gives_pure
/-- _check_signal(sig) (:178-188) -/
def usgCheck (a : V × V) : L V := do let b ← isIntL a.2; if b = true then do let l ← fn "signal.valid_signals" [] []; let i ← lift (inM a.2 l); if i = true then return .none else do let t ← lift (fmtA a.2); fail (builtinX "ValueError" [] (cs "invalid signal number " ++ t)) else do let r ← lift (repA a.2); fail (typeX (cs "sig must be an int, not " ++ r))
def UsgCheck (a : V × V) (w : World) (s : S) (y : R V) : Prop := Behind (IsIntL a.2 w s) y fun b s => (b = true → On (w.ask "signal.valid_signals" [] s []) y fun l s => InAt a.2 l w s y fun i s => (i = true → y = (.ok (.none), s)) ∧ (¬i = true → FmtA a.2 w s y fun t s => y = (.error (builtinX "ValueError" [] (cs "invalid signal number " ++ t)), s))) ∧ (¬b = true → RepW w y .whole a.2 s fun r s => y = (.error (typeX (cs "sig must be an int, not " ++ r)), s))
theorem usgCheck_iff {a w s y} : UsgCheck a w s y ↔ Gives (usgCheck a) w s y := by
  unfold UsgCheck usgCheck; exact behind_iff (fun _ => isIntL_iff) fun _ _ => gives_if (step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => in_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => fmtA_iff h) fun _ _ => gives_raise)) (step_iff (fun _ h => repW_iff h) fun _ _ => gives_raise)
/-- When no handler is left, the number of a signal is written nowhere any more (:122-126, :170-174); k is the exception that is handled. -/
def usgLast (o : V) (k : Names) : L Unit := do let b ← flagL o "_signal_handlers"; whenL (!b) (do match ← tryL (α := V) (do let _ ← fn "signal.set_wakeup_fd" [.int (-1)] k; return .none) ["ValueError", "OSError"] with | .inl e => (do let _ ← fn "logger.info" [st "set_wakeup_fd(-1) failed: %s",excObj e] (handling e); return ()) | .inr _v => (return ()))
def UsgLast (o : V) (k : Names) (w : World) (s : S) (y : R Unit) : Prop := Behind (FlagL o "_signal_handlers" w s) y fun b s => WhenL (!b) (fun s z' => Caught (fun z' : R V => On (w.ask "signal.set_wakeup_fd" [.int (-1)] s k) z' fun _ s => z' = (.ok (.none), s)) ["ValueError", "OSError"] z' (fun e s => On (w.ask "logger.info" [st "set_wakeup_fd(-1) failed: %s",excObj e] s (handling e)) z' fun _ s => z' = (.ok (()), s)) (fun _v s => z' = (.ok (()), s))) s y
theorem usgLast_iff {o k w s y} : UsgLast o k w s y ↔ Gives (usgLast o k) w s y := by
  unfold UsgLast usgLast; exact behind_iff (fun _ => flagL_iff) fun _ _ => whenL_iff fun _ _ => caught_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (fun _ _ => gives_pure)
/-- The OSError e of signal.signal() goes on, or is a RuntimeError for EINVAL (22 on Linux) (:128-131, :164-168). -/
def usgCaught (v : V) (e : X) : L V := do let i ← fn "errno" [excObj e] (handling e); if numOf i = some 22 then do let t ← lift (fmtA v); fail (rtX (cs "sig " ++ (t ++ cs " cannot be caught"))) else fail e
def UsgCaught (v : V) (e : X) (w : World) (s : S) (y : R V) : Prop := On (w.ask "errno" [excObj e] s (handling e)) y fun i s => (numOf i = some 22 → FmtA v w s y fun t s => y = (.error (rtX (cs "sig " ++ (t ++ cs " cannot be caught"))), s)) ∧ (¬(numOf i = some 22) → y = (.error e, s))
theorem usgCaught_iff {v e w s y} : UsgCaught v e w s y ↔ Gives (usgCaught v e) w s y := by
  unfold UsgCaught usgCaught; exact step_iff (fun _ h => on_iff h) fun _ _ => gives_if (step_iff (fun _ h => fmtA_iff h) fun _ _ => gives_raise) (gives_raise)
/-- The signals are written into the self-pipe (:104-111). -/
def usgWake (o : V) : L V := do match ← tryL (α := V) (do let c ← rd o "_csock"; let n ← me c "fileno" [] []; let _ ← fn "signal.set_wakeup_fd" [n] []; return .none) ["ValueError", "OSError"] with | .inl e => (fail (rtX e.text)) | .inr _v => (return .none)
def UsgWake (o : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => ReadP o "_csock" w s z' fun c s => MethK c "fileno" [] [] w s z' fun n s => On (w.ask "signal.set_wakeup_fd" [n] s []) z' fun _ s => z' = (.ok (.none), s)) ["ValueError", "OSError"] y (fun e s => y = (.error (rtX e.text), s)) (fun _v s => y = (.ok (.none), s))
theorem usgWake_iff {o w s y} : UsgWake o w s y ↔ Gives (usgWake o) w s y := by
  unfold UsgWake usgWake; exact caught_iff (fun _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (fun _ _ => gives_raise) (fun _ _ => gives_pure)
structure SigBy where
  self : V
  sig : V
  callback : V
  args : List V
/-- Is the callback a coroutine, or a function that makes one? (:97-98) -/
def usgCoro (c : V) : L Bool := do let b ← askF "coroutines.iscoroutine" [c] []; if b = true then return true else askF "coroutines._iscoroutinefunction" [c] [] >>= fun b => return b
def UsgCoro (c : V) (w : World) (s : S) (y : R Bool) : Prop := Behind (AskF "coroutines.iscoroutine" [c] [] w s) y fun b s => (b = true → y = (.ok (true), s)) ∧ (¬b = true → Behind (AskF "coroutines._iscoroutinefunction" [c] [] w s) y fun b s => y = (.ok (b), s))
theorem usgCoro_iff {c w s y} : UsgCoro c w s y ↔ Gives (usgCoro c) w s y := by
  unfold UsgCoro usgCoro; exact behind_iff (fun _ => askF_iff) fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => askF_iff) fun _ _ => gives_pure)
/-- add_signal_handler(sig, callback, *args) (:91-134) -/
def usgAdd (a : SigBy) : L V := do let b ← usgCoro a.callback; if b = true then fail (typeX (cs "coroutines cannot be used with add_signal_handler()")) else do let _ ← me a.self "_check_signal" [a.sig] []; let _ ← me a.self "_check_closed" [] []; let _ ← usgWake a.self; let h ← fn "events.Handle" [a.callback,V.list a.args,a.self,.none] []; let d ← rd a.self "_signal_handlers"; let _ ← lift (itemSet d a.sig h); match ← tryL (α := V) (do let _ ← fn "signal.signal" [a.sig,cls "_sighandler_noop"] []; let _ ← fn "signal.siginterrupt" [a.sig,.bool false] []; return .none) ["OSError"] with | .inl e => (do let d ← rd a.self "_signal_handlers"; let _ ← lift (itemDel d a.sig); let _ ← usgLast a.self (handling e); usgCaught a.sig e) | .inr _v => (return .none)
def UsgAdd (a : SigBy) (w : World) (s : S) (y : R V) : Prop := Behind (UsgCoro a.callback w s) y fun b s => (b = true → y = (.error (typeX (cs "coroutines cannot be used with add_signal_handler()")), s)) ∧ (¬b = true → MethK a.self "_check_signal" [a.sig] [] w s y fun _ s => MethK a.self "_check_closed" [] [] w s y fun _ s => Behind (UsgWake a.self w s) y fun _ s => On (w.ask "events.Handle" [a.callback,V.list a.args,a.self,.none] s []) y fun h s => ReadP a.self "_signal_handlers" w s y fun d s => ItemSet d a.sig h w s y fun s => Caught (fun z' : R V => On (w.ask "signal.signal" [a.sig,cls "_sighandler_noop"] s []) z' fun _ s => On (w.ask "signal.siginterrupt" [a.sig,.bool false] s []) z' fun _ s => z' = (.ok (.none), s)) ["OSError"] y (fun e s => ReadP a.self "_signal_handlers" w s y fun d s => ItemDel d a.sig w s y fun _ s => Behind (UsgLast a.self (handling e) w s) y fun _ s => UsgCaught a.sig e w s y) (fun _v s => y = (.ok (.none), s)))
theorem usgAdd_iff {a w s y} : UsgAdd a w s y ↔ Gives (usgAdd a) w s y := by
  unfold UsgAdd usgAdd; exact behind_iff (fun _ => usgCoro_iff) fun _ _ => gives_if (gives_raise) (step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => behind_iff (fun _ => usgWake_iff) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => itemSet_iff h) fun _ _ => caught_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => itemDel_iff h) fun _ _ => behind_iff (fun _ => usgLast_iff) fun _ _ => usgCaught_iff) (fun _ _ => gives_pure))
/-- _handle_signal(sig) (:136-144) -/
def usgHandle (a : V × V) : L V := do let d ← rd a.1 "_signal_handlers"; let h ← me d "get" [a.2] []; if h = .none then return .none else do let c ← flagL h "_cancelled"; if c = true then do let _ ← me a.1 "remove_signal_handler" [a.2] []; return .none else do let _ ← me a.1 "_add_callback_signalsafe" [h] []; return .none
def UsgHandle (a : V × V) (w : World) (s : S) (y : R V) : Prop := ReadP a.1 "_signal_handlers" w s y fun d s => MethK d "get" [a.2] [] w s y fun h s => (h = .none → y = (.ok (.none), s)) ∧ (¬h = .none → Behind (FlagL h "_cancelled" w s) y fun c s => (c = true → MethK a.1 "remove_signal_handler" [a.2] [] w s y fun _ s => y = (.ok (.none), s)) ∧ (¬c = true → MethK a.1 "_add_callback_signalsafe" [h] [] w s y fun _ s => y = (.ok (.none), s)))
theorem usgHandle_iff {a w s y} : UsgHandle a w s y ↔ Gives (usgHandle a) w s y := by
  unfold UsgHandle usgHandle; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure))
/-- remove_signal_handler(sig) (:146-176); SIGINT is 2 and SIG_DFL is 0. -/
def usgRemove (a : V × V) : L V := do let _ ← me a.1 "_check_signal" [a.2] []; match ← tryL (α := V) (do let d ← rd a.1 "_signal_handlers"; let _ ← lift (itemDel d a.2); return .none) ["KeyError"] with | .inl _e => (return .bool false) | .inr _d => (do let i ← lift (eqNum a.2 2); let i ← lift (truthM i); match ← tryL (α := V) (do let _ ← fn "signal.signal" [a.2,if i = true then cls "signal.default_int_handler" else .int 0] []; return .none) ["OSError"] with | .inl e => (usgCaught a.2 e) | .inr _v => (do let _ ← usgLast a.1 []; return .bool true))
def UsgRemove (a : V × V) (w : World) (s : S) (y : R V) : Prop := MethK a.1 "_check_signal" [a.2] [] w s y fun _ s => Caught (fun z' : R V => ReadP a.1 "_signal_handlers" w s z' fun d s => ItemDel d a.2 w s z' fun _ s => z' = (.ok (.none), s)) ["KeyError"] y (fun _e s => y = (.ok (.bool false), s)) (fun _d s => EqNum a.2 2 w s y fun i s => Truth i w s y fun i s => Caught (fun z' : R V => On (w.ask "signal.signal" [a.2,if i = true then cls "signal.default_int_handler" else .int 0] s []) z' fun _ s => z' = (.ok (.none), s)) ["OSError"] y (fun e s => UsgCaught a.2 e w s y) (fun _v s => Behind (UsgLast a.1 [] w s) y fun _ s => y = (.ok (.bool true), s)))
theorem usgRemove_iff {a w s y} : UsgRemove a w s y ↔ Gives (usgRemove a) w s y := by
  unfold UsgRemove usgRemove; exact step_iff (fun _ h => methK_iff' h) fun _ _ => caught_iff (fun _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => itemDel_iff h) fun _ _ => gives_pure) (fun _ _ => gives_pure) (fun _ _ => step_iff (fun _ h => eqNum_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => caught_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (fun _ _ => usgCaught_iff) (fun _ _ => behind_iff (fun _ => usgLast_iff) fun _ _ => gives_pure))
structure PipeBy where
  self : V
  pipe : V
  protocol : V
  waiter : Option V
  extra : Option V
/-- _make_read_pipe_transport(pipe, protocol, waiter=None, extra=None) and _make_write_pipe_transport() (:190-196); c is the class of the transport. -/
def usgPipe (c : String) (a : PipeBy) : L V := do let aw := dflt a.waiter .none; let x := dflt a.extra .none; fn c [a.self,a.pipe,a.protocol,aw,x] [] >>= fun r => return r
def UsgPipe (c : String) (a : PipeBy) (w : World) (s : S) (y : R V) : Prop := ∀ aw, Arg a.waiter .none aw → ∀ x, Arg a.extra .none x → On (w.ask c [a.self,a.pipe,a.protocol,aw,x] s []) y fun r s => y = (.ok (r), s)
theorem usgPipe_iff {c a w s y} : UsgPipe c a w s y ↔ Gives (usgPipe c a) w s y := by
  unfold UsgPipe usgPipe; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure))
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

