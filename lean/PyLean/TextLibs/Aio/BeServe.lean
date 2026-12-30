import PyLean.TextLibs.Aio.BeBase

/-! Lib/asyncio/base_events.py, CPython 3.15.2: the small functions of the module, _SendfileFallbackProtocol and Server, with the laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-! ### _format_handle(), _format_pipe(), _set_reuseport() (:73-99) -/
/-- _format_handle(handle) -/
def bvHandle (h : V) : L V := do let c ← rd h "_callback"; let t ← tryA c "__self__"; let i ← askF "isinstance" [t.getD .none,cls "tasks.Task"] []; if i = true then do let t ← rd c "__self__"; let r ← lift (repA t); return .str r else do let r ← lift (strA h); return .str r
def BvHandle (h : V) (w : World) (s : S) (y : R V) : Prop := ReadP h "_callback" w s y fun c s => Behind (TryA c "__self__" w s) y fun t s => Behind (AskF "isinstance" [t.getD .none,cls "tasks.Task"] [] w s) y fun i s => (i = true → ReadP c "__self__" w s y fun t s => RepW w y .whole t s fun r s => y = (.ok (.str r), s)) ∧ (¬i = true → StrA h w s y fun r s => y = (.ok (.str r), s))
theorem bvHandle_iff {h w s y} : BvHandle h w s y ↔ Gives (bvHandle h) w s y := by
  unfold BvHandle bvHandle; exact step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => tryA_iff) fun _ _ => behind_iff (fun _ => askF_iff) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => repW_iff h) fun _ _ => gives_pure) (step_iff (fun _ h => strA_iff h) fun _ _ => gives_pure)
/-- _format_pipe(fd); PIPE is -1 and STDOUT -2. -/
def bvPipe (f : V) : L V := do let e ← lift (eqZ f (.int (-1))); let b ← lift (truthM e); if b = true then return st "<pipe>" else do let e ← lift (eqZ f (.int (-2))); let b ← lift (truthM e); if b = true then return st "<stdout>" else do let r ← lift (repA f); return .str r
def BvPipe (f : V) (w : World) (s : S) (y : R V) : Prop := EqZ w y f (.int (-1)) s fun e s => Truth e w s y fun b s => (b = true → y = (.ok (st "<pipe>"), s)) ∧ (¬b = true → EqZ w y f (.int (-2)) s fun e s => Truth e w s y fun b s => (b = true → y = (.ok (st "<stdout>"), s)) ∧ (¬b = true → RepW w y .whole f s fun r s => y = (.ok (.str r), s)))
theorem bvPipe_iff {f w s y} : BvPipe f w s y ↔ Gives (bvPipe f) w s y := by
  unfold BvPipe bvPipe; exact step_iff (fun _ h => eqZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => eqZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => repW_iff h) fun _ _ => gives_pure))
/-- _set_reuseport(sock); the constants are SOL_SOCKET and SO_REUSEPORT of Linux. -/
def bvPort (o : V) : L V := do let h ← askF "hasattr" [cls "socket",st "SO_REUSEPORT"] []; if h = true then do match ← tryL (α := V) (do let _ ← me o "setsockopt" [.int 1,.int 15,.int 1] []; return .none) ["OSError"] with | .inl _e => (fail (builtinX "ValueError" [] (cs "reuse_port not supported by socket module, SO_REUSEPORT defined but not implemented."))) | .inr _ => (return .none) else fail (builtinX "ValueError" [] (cs "reuse_port not supported by socket module"))
def BvPort (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (AskF "hasattr" [cls "socket",st "SO_REUSEPORT"] [] w s) y fun h s => (h = true → Caught (fun z' : R V => MethK o "setsockopt" [.int 1,.int 15,.int 1] [] w s z' fun _ s => z' = (.ok (.none), s)) ["OSError"] y (fun _e s => y = (.error (builtinX "ValueError" [] (cs "reuse_port not supported by socket module, SO_REUSEPORT defined but not implemented.")), s)) (fun _ s => y = (.ok (.none), s))) ∧ (¬h = true → y = (.error (builtinX "ValueError" [] (cs "reuse_port not supported by socket module")), s))
theorem bvPort_iff {o w s y} : BvPort o w s y ↔ Gives (bvPort o) w s y := by
  unfold BvPort bvPort; exact behind_iff (fun _ => askF_iff) fun _ _ => gives_if (caught_iff (fun _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (fun _ _ => gives_raise) (fun _ _ => gives_pure)) (gives_raise)

/-! ### _run_until_complete_cb(), _set_nodelay(), _check_ssl_socket() (:183-206) -/
/-- `futures._get_loop(fut).stop()` -/
def stopLoop (f : V) : L V := do let l ← fn "futures._get_loop" [f] []; let _ ← me l "stop" [] []; return .none
def StopLoop (f : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "futures._get_loop" [f] s []) y fun l s => MethK l "stop" [] [] w s y fun _ s => y = (.ok (.none), s)
theorem stopLoop_iff {f w s y} : StopLoop f w s y ↔ Gives (stopLoop f) w s y := by
  unfold StopLoop stopLoop; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- _run_until_complete_cb(fut) -/
def bvDone (f : V) : L V := do let c ← askB f "cancelled" [] []; if c = true then stopLoop f else do let e ← me f "exception" [] []; let i ← askF "isinstance" [e,V.list [cls "SystemExit",cls "KeyboardInterrupt"]] []; if i = true then return .none else stopLoop f
def BvDone (f : V) (w : World) (s : S) (y : R V) : Prop := Behind (AskB f "cancelled" [] [] w s) y fun c s => (c = true → StopLoop f w s y) ∧ (¬c = true → MethK f "exception" [] [] w s y fun e s => Behind (AskF "isinstance" [e,V.list [cls "SystemExit",cls "KeyboardInterrupt"]] [] w s) y fun i s => (i = true → y = (.ok (.none), s)) ∧ (¬i = true → StopLoop f w s y))
theorem bvDone_iff {f w s y} : BvDone f w s y ↔ Gives (bvDone f) w s y := by
  unfold BvDone bvDone; exact behind_iff (fun _ => askB_iff) fun _ _ => gives_if (stopLoop_iff) (step_iff (fun _ h => methK_iff' h) fun _ _ => behind_iff (fun _ => askF_iff) fun _ _ => gives_if (gives_pure) (stopLoop_iff))
/-- `v in {n, ...}` for a set of ints: a value that cannot be hashed is a TypeError, and an object is none of them. -/
def inInts (v : V) (l : List Int) : M Bool := match Cx.noHash v with
  | some t => raise (typeX (cs "cannot use '" ++ (kindName v ++ (cs "' as a set element (unhashable type: '" ++ (t ++ cs "')")))))
  | none => return l.any fun n => keyEq v (.int n)
def InInts {β : Type} (v : V) (l : List Int) (_ : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop :=
  (∀ t, Cx.noHash v = some t → y = (.error (typeX (cs "cannot use '" ++ (kindName v ++ (cs "' as a set element (unhashable type: '" ++ (t ++ cs "')"))))), s)) ∧ (Cx.noHash v = none → K (l.any fun n => keyEq v (.int n)) s)
theorem inInts_iff {β : Type} {v l w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : InInts v l w s y K ↔ y = Then (inInts v l w s) k := by
  unfold InInts inInts; rw [opt_two]; cases Cx.noHash v with | some i => exact Iff.rfl | none => exact h _ _
/-- _set_nodelay(sock), where the module socket has a TCP_NODELAY; AF_INET is 2, AF_INET6 10, SOCK_STREAM 1, IPPROTO_TCP 6 and TCP_NODELAY 1. -/
def bvDelay (o : V) : L V := do let f ← rd o "family"; let i ← lift (inInts f [2,10]); if i = true then do let t ← rd o "type"; let e ← lift (eqZ t (.int 1)); let b ← lift (truthM e); if b = true then do let p ← rd o "proto"; let e ← lift (eqZ p (.int 6)); let b ← lift (truthM e); if b = true then do let _ ← me o "setsockopt" [.int 6,.int 1,.int 1] []; return .none else return .none else return .none else return .none
def BvDelay (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "family" w s y fun f s => InInts f [2,10] w s y fun i s => (i = true → ReadP o "type" w s y fun t s => EqZ w y t (.int 1) s fun e s => Truth e w s y fun b s => (b = true → ReadP o "proto" w s y fun p s => EqZ w y p (.int 6) s fun e s => Truth e w s y fun b s => (b = true → MethK o "setsockopt" [.int 6,.int 1,.int 1] [] w s y fun _ s => y = (.ok (.none), s)) ∧ (¬b = true → y = (.ok (.none), s))) ∧ (¬b = true → y = (.ok (.none), s))) ∧ (¬i = true → y = (.ok (.none), s))
theorem bvDelay_iff {o w s y} : BvDelay o w s y ↔ Gives (bvDelay o) w s y := by
  unfold BvDelay bvDelay; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => inInts_iff h) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => eqZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => eqZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (gives_pure)) (gives_pure)) (gives_pure)
/-- _set_nodelay(sock) of a platform without TCP_NODELAY: the body is constant. -/
def bvNoDelay (_ : V) : L V := return .none
def BvNoDelay (_ : V) (_ : World) (s : S) (y : R V) : Prop := y = (.ok .none, s)
theorem bvNoDelay_iff {a w s y} : BvNoDelay a w s y ↔ Gives (bvNoDelay a) w s y := gives_pure
/-- _check_ssl_socket(sock); a is sock and whether the module ssl could be imported. -/
def bvSsl (a : V × Bool) : L V := do if a.2 = true then do let i ← askF "isinstance" [a.1,cls "ssl.SSLSocket"] []; if i = true then fail (typeX (cs "Socket cannot be of type SSLSocket")) else return .none else return .none
def BvSsl (a : V × Bool) (w : World) (s : S) (y : R V) : Prop := (a.2 = true → Behind (AskF "isinstance" [a.1,cls "ssl.SSLSocket"] [] w s) y fun i s => (i = true → y = (.error (typeX (cs "Socket cannot be of type SSLSocket")), s)) ∧ (¬i = true → y = (.ok (.none), s))) ∧ (¬a.2 = true → y = (.ok (.none), s))
theorem bvSsl_iff {a w s y} : BvSsl a w s y ↔ Gives (bvSsl a) w s y := by
  unfold BvSsl bvSsl; exact gives_if (behind_iff (fun _ => askF_iff) fun _ _ => gives_if (gives_raise) (gives_pure)) (gives_pure)

/-! ### _SendfileFallbackProtocol (:209-274) -/
/-- __init__(transp); a is self and transp. -/
def sfMake (a : V × V) : L V := do let i ← askF "isinstance" [a.2,cls "transports._FlowControlMixin"] []; if i = true then do let _ ← sets a.1 "_transport" a.2; let p ← me a.2 "get_protocol" [] []; let _ ← sets a.1 "_proto" p; let r ← me a.2 "is_reading" [] []; let _ ← sets a.1 "_should_resume_reading" r; let q ← rd a.2 "_protocol_paused"; let _ ← sets a.1 "_should_resume_writing" q; let _ ← me a.2 "pause_reading" [] []; let _ ← me a.2 "set_protocol" [a.1] []; let b ← flagL a.1 "_should_resume_writing"; if b = true then do let t ← rd a.1 "_transport"; let l ← rd t "_loop"; let f ← me l "create_future" [] []; let _ ← sets a.1 "_write_ready_fut" f; return .none else do let _ ← sets a.1 "_write_ready_fut" .none; return .none else fail (typeX (cs "transport should be _FlowControlMixin instance"))
def SfMake (a : V × V) (w : World) (s : S) (y : R V) : Prop := Behind (AskF "isinstance" [a.2,cls "transports._FlowControlMixin"] [] w s) y fun i s => (i = true → Put a.1 "_transport" a.2 w s y fun s => MethK a.2 "get_protocol" [] [] w s y fun p s => Put a.1 "_proto" p w s y fun s => MethK a.2 "is_reading" [] [] w s y fun r s => Put a.1 "_should_resume_reading" r w s y fun s => ReadP a.2 "_protocol_paused" w s y fun q s => Put a.1 "_should_resume_writing" q w s y fun s => MethK a.2 "pause_reading" [] [] w s y fun _ s => MethK a.2 "set_protocol" [a.1] [] w s y fun _ s => Behind (FlagL a.1 "_should_resume_writing" w s) y fun b s => (b = true → ReadP a.1 "_transport" w s y fun t s => ReadP t "_loop" w s y fun l s => MethK l "create_future" [] [] w s y fun f s => Put a.1 "_write_ready_fut" f w s y fun s => y = (.ok (.none), s)) ∧ (¬b = true → Put a.1 "_write_ready_fut" .none w s y fun s => y = (.ok (.none), s))) ∧ (¬i = true → y = (.error (typeX (cs "transport should be _FlowControlMixin instance")), s))
theorem sfMake_iff {a w s y} : SfMake a w s y ↔ Gives (sfMake a) w s y := by
  unfold SfMake sfMake; exact behind_iff (fun _ => askF_iff) fun _ _ => gives_if (step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure) (step_iff (fun _ h => put_iff h) fun _ _ => gives_pure)) (gives_raise)
def goneX (t : String) : X := builtinX "ConnectionError" ["OSError"] (cs t)
/-- drain() -/
def sfDrain (o : V) : L V := do let t ← rd o "_transport"; let c ← askB t "is_closing" [] []; if c = true then fail (goneX "Connection closed by peer") else do let f ← rd o "_write_ready_fut"; if f = .none then return .none else do let _ ← awaitL f; return .none
def SfDrain (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_transport" w s y fun t s => Behind (AskB t "is_closing" [] [] w s) y fun c s => (c = true → y = (.error (goneX "Connection closed by peer"), s)) ∧ (¬c = true → ReadP o "_write_ready_fut" w s y fun f s => (f = .none → y = (.ok (.none), s)) ∧ (¬f = .none → Awaited f w s y fun _ s => y = (.ok (.none), s)))
theorem sfDrain_iff {o w s y} : SfDrain o w s y ↔ Gives (sfDrain o) w s y := by
  unfold SfDrain sfDrain; exact step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => askB_iff) fun _ _ => gives_if (gives_raise) (step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (gives_pure) (awaited_iff fun _ _ => gives_pure))
/-- connection_made(transport); a is self and the argument. The body is constant. -/
def sfMade (_ : V × V) : L V := fail (rtX (cs "Invalid state: connection should have been established already."))
def SfMade (_ : V × V) (_ : World) (s : S) (y : R V) : Prop := y = (.error (rtX (cs "Invalid state: connection should have been established already.")), s)
theorem sfMade_iff {a w s y} : SfMade a w s y ↔ Gives (sfMade a) w s y := gives_raise
/-- data_received(data) and eof_received(); a is self and data. The bodies are constant. -/
def sfData (_ : V × Option V) : L V := fail (rtX (cs "Invalid state: reading should be paused"))
def SfData (_ : V × Option V) (_ : World) (s : S) (y : R V) : Prop := y = (.error (rtX (cs "Invalid state: reading should be paused")), s)
theorem sfData_iff {a w s y} : SfData a w s y ↔ Gives (sfData a) w s y := gives_raise
/-- connection_lost(exc); a is self and exc. -/
def sfLost (a : V × V) : L V := do let f ← rd a.1 "_write_ready_fut"; let _ ← whenL (decide (f ≠ .none)) (do let f ← rd a.1 "_write_ready_fut"; let _ ← me f "set_exception" [if a.2 = .none then excObj (goneX "Connection is closed by peer") else a.2] []; return ()); let p ← rd a.1 "_proto"; let _ ← me p "connection_lost" [a.2] []; return .none
def SfLost (a : V × V) (w : World) (s : S) (y : R V) : Prop := ReadP a.1 "_write_ready_fut" w s y fun f s => Behind (WhenL (decide (f ≠ .none)) (fun s z' => ReadP a.1 "_write_ready_fut" w s z' fun f s => MethK f "set_exception" [if a.2 = .none then excObj (goneX "Connection is closed by peer") else a.2] [] w s z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => ReadP a.1 "_proto" w s y fun p s => MethK p "connection_lost" [a.2] [] w s y fun _ s => y = (.ok (.none), s)
theorem sfLost_iff {a w s y} : SfLost a w s y ↔ Gives (sfLost a) w s y := by
  unfold SfLost sfLost; exact step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- pause_writing() -/
def sfPause (o : V) : L V := do let f ← rd o "_write_ready_fut"; if f = .none then do let t ← rd o "_transport"; let l ← rd t "_loop"; let f ← me l "create_future" [] []; let _ ← sets o "_write_ready_fut" f; return .none else return .none
def SfPause (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_write_ready_fut" w s y fun f s => (f = .none → ReadP o "_transport" w s y fun t s => ReadP t "_loop" w s y fun l s => MethK l "create_future" [] [] w s y fun f s => Put o "_write_ready_fut" f w s y fun s => y = (.ok (.none), s)) ∧ (¬f = .none → y = (.ok (.none), s))
theorem sfPause_iff {o w s y} : SfPause o w s y ↔ Gives (sfPause o) w s y := by
  unfold SfPause sfPause; exact step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure) (gives_pure)
/-- resume_writing() -/
def sfResume (o : V) : L V := do let f ← rd o "_write_ready_fut"; if f = .none then return .none else do let f ← rd o "_write_ready_fut"; let _ ← me f "set_result" [.bool false] []; let _ ← sets o "_write_ready_fut" .none; return .none
def SfResume (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_write_ready_fut" w s y fun f s => (f = .none → y = (.ok (.none), s)) ∧ (¬f = .none → ReadP o "_write_ready_fut" w s y fun f s => MethK f "set_result" [.bool false] [] w s y fun _ s => Put o "_write_ready_fut" .none w s y fun s => y = (.ok (.none), s))
theorem sfResume_iff {o w s y} : SfResume o w s y ↔ Gives (sfResume o) w s y := by
  unfold SfResume sfResume; exact step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure)
/-- restore() -/
def sfRestore (o : V) : L V := do let t ← rd o "_transport"; let f ← rd t "set_protocol"; let p ← rd o "_proto"; let _ ← app f [p] []; let b ← flagL o "_should_resume_reading"; let _ ← whenL b (do let t ← rd o "_transport"; let _ ← me t "resume_reading" [] []; return ()); let f ← rd o "_write_ready_fut"; let _ ← whenL (decide (f ≠ .none)) (do let f ← rd o "_write_ready_fut"; let _ ← me f "cancel" [] []; return ()); let b ← flagL o "_should_resume_writing"; if b = true then do let p ← rd o "_proto"; let _ ← me p "resume_writing" [] []; return .none else return .none
def SfRestore (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_transport" w s y fun t s => ReadP t "set_protocol" w s y fun f s => ReadP o "_proto" w s y fun p s => Called f [p] [] w s y fun _ s => Behind (FlagL o "_should_resume_reading" w s) y fun b s => Behind (WhenL b (fun s z' => ReadP o "_transport" w s z' fun t s => MethK t "resume_reading" [] [] w s z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => ReadP o "_write_ready_fut" w s y fun f s => Behind (WhenL (decide (f ≠ .none)) (fun s z' => ReadP o "_write_ready_fut" w s z' fun f s => MethK f "cancel" [] [] w s z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => Behind (FlagL o "_should_resume_writing" w s) y fun b s => (b = true → ReadP o "_proto" w s y fun p s => MethK p "resume_writing" [] [] w s y fun _ s => y = (.ok (.none), s)) ∧ (¬b = true → y = (.ok (.none), s))
theorem sfRestore_iff {o w s y} : SfRestore o w s y ↔ Gives (sfRestore o) w s y := by
  unfold SfRestore sfRestore; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => behind_iff (fun _ => flagL_iff) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) fun _ _ => behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (gives_pure)

/-! ### Server (:277-418) -/
/-- self and the arguments of Server() -/
structure SrvBy where
  self : V
  loop : V
  sockets : V
  factory : V
  ssl : V
  backlog : V
  handshake : V
  shutdown : Option V
/-- __init__(loop, sockets, protocol_factory, ssl_context, backlog, ssl_handshake_timeout, ssl_shutdown_timeout=None) -/
def svMake (a : SrvBy) : L V := do let _ ← sets a.self "_loop" a.loop; let _ ← sets a.self "_sockets" a.sockets; let c ← fn "weakref.WeakSet" [] []; let _ ← sets a.self "_clients" c; let l ← lift (newOf []); let _ ← sets a.self "_waiters" l; let _ ← sets a.self "_protocol_factory" a.factory; let _ ← sets a.self "_backlog" a.backlog; let _ ← sets a.self "_ssl_context" a.ssl; let _ ← sets a.self "_ssl_handshake_timeout" a.handshake; let t := dflt a.shutdown .none; let _ ← sets a.self "_ssl_shutdown_timeout" t; let _ ← sets a.self "_serving" (.bool false); let _ ← sets a.self "_serving_forever_fut" .none; let x ← fn "contextvars.copy_context" [] []; let _ ← sets a.self "_context" x; return .none
def SvMake (a : SrvBy) (w : World) (s : S) (y : R V) : Prop := Put a.self "_loop" a.loop w s y fun s => Put a.self "_sockets" a.sockets w s y fun s => On (w.ask "weakref.WeakSet" [] s []) y fun c s => Put a.self "_clients" c w s y fun s => NewOf [] s y fun l s => Put a.self "_waiters" l w s y fun s => Put a.self "_protocol_factory" a.factory w s y fun s => Put a.self "_backlog" a.backlog w s y fun s => Put a.self "_ssl_context" a.ssl w s y fun s => Put a.self "_ssl_handshake_timeout" a.handshake w s y fun s => ∀ t, Arg a.shutdown .none t → Put a.self "_ssl_shutdown_timeout" t w s y fun s => Put a.self "_serving" (.bool false) w s y fun s => Put a.self "_serving_forever_fut" .none w s y fun s => On (w.ask "contextvars.copy_context" [] s []) y fun x s => Put a.self "_context" x w s y fun s => y = (.ok (.none), s)
theorem svMake_iff {a w s y} : SvMake a w s y ↔ Gives (svMake a) w s y := by
  unfold SvMake svMake; exact step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => newOf_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => (one_iff fun _ => arg_iff).trans (step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure)
/-- __repr__() -/
def svShow (o : V) : L V := do let c ← rd o "__class__"; let n ← rd c "__name__"; let n ← lift (fmtA n); let l ← rd o "sockets"; let r ← lift (repA l); return .str (cs "<" ++ (n ++ (cs " sockets=" ++ (r ++ cs ">"))))
def SvShow (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "__class__" w s y fun c s => ReadP c "__name__" w s y fun n s => FmtA n w s y fun n s => ReadP o "sockets" w s y fun l s => RepW w y .whole l s fun r s => y = (.ok (.str (cs "<" ++ (n ++ (cs " sockets=" ++ (r ++ cs ">"))))), s)
theorem svShow_iff {o w s y} : SvShow o w s y ↔ Gives (svShow o) w s y := by
  unfold SvShow svShow; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => fmtA_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => repW_iff h) fun _ _ => gives_pure
/-- _attach(transport); a is self and the transport. -/
def svAttach (a : V × V) : L V := do let l ← rd a.1 "_sockets"; if l = .none then fail (builtinX "AssertionError" [] []) else do let c ← rd a.1 "_clients"; let _ ← me c "add" [a.2] []; return .none
def SvAttach (a : V × V) (w : World) (s : S) (y : R V) : Prop := ReadP a.1 "_sockets" w s y fun l s => (l = .none → y = (.error (builtinX "AssertionError" [] []), s)) ∧ (¬l = .none → ReadP a.1 "_clients" w s y fun c s => MethK c "add" [a.2] [] w s y fun _ s => y = (.ok (.none), s))
theorem svAttach_iff {a w s y} : SvAttach a w s y ↔ Gives (svAttach a) w s y := by
  unfold SvAttach svAttach; exact step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (gives_raise) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)
/-- `if len(self._clients) == 0 and ...: self._wakeup()`; b says whether _sockets is looked at. -/
def svWakeIf (o : V) (b : Bool) : L V := do let c ← rd o "_clients"; let n ← lift (lenZ c); if n = 0 then do if b = true then do let l ← rd o "_sockets"; if l = .none then do let _ ← me o "_wakeup" [] []; return .none else return .none else do let _ ← me o "_wakeup" [] []; return .none else return .none
def SvWakeIf (o : V) (b : Bool) (w : World) (s : S) (y : R V) : Prop := ReadP o "_clients" w s y fun c s => LenZ c w s y fun n s => (n = 0 → (b = true → ReadP o "_sockets" w s y fun l s => (l = .none → MethK o "_wakeup" [] [] w s y fun _ s => y = (.ok (.none), s)) ∧ (¬l = .none → y = (.ok (.none), s))) ∧ (¬b = true → MethK o "_wakeup" [] [] w s y fun _ s => y = (.ok (.none), s))) ∧ (¬n = 0 → y = (.ok (.none), s))
theorem svWakeIf_iff {o b w s y} : SvWakeIf o b w s y ↔ Gives (svWakeIf o b) w s y := by
  unfold SvWakeIf svWakeIf; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => lenZ_iff h) fun _ _ => gives_if (gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (gives_pure)) (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)) (gives_pure)
/-- _detach(transport) -/
def svDetach (a : V × V) : L V := do let c ← rd a.1 "_clients"; let _ ← me c "discard" [a.2] []; svWakeIf a.1 true
def SvDetach (a : V × V) (w : World) (s : S) (y : R V) : Prop := ReadP a.1 "_clients" w s y fun c s => MethK c "discard" [a.2] [] w s y fun _ s => SvWakeIf a.1 true w s y
theorem svDetach_iff {a w s y} : SvDetach a w s y ↔ Gives (svDetach a) w s y := by
  unfold SvDetach svDetach; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => svWakeIf_iff
/-- _wakeup() -/
def svWake (o : V) : L V := do let l ← rd o "_waiters"; let _ ← sets o "_waiters" .none; let _ ← forL l () fun _ t => (do let d ← askB t "done" [] []; if d = true then return () else do let _ ← me t "set_result" [.none] []; return () : L Unit); return .none
def SvWake (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_waiters" w s y fun l s => Put o "_waiters" .none w s y fun s => For l () (fun _ t s z' => Behind (AskB t "done" [] [] w s) z' fun d s => (d = true → z' = (.ok (()), s)) ∧ (¬d = true → MethK t "set_result" [.none] [] w s z' fun _ s => z' = (.ok (()), s))) w s y fun _ s => y = (.ok (.none), s)
theorem svWake_iff {o w s y} : SvWake o w s y ↔ Gives (svWake o) w s y := by
  unfold SvWake svWake; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => for_iff (fun _ _ _ _ => behind_iff (fun _ => askB_iff) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)) fun _ _ => gives_pure
/-- One socket of _start_serving() -/
def svListen (o k : V) : L Unit := do let f ← rd k "listen"; let b ← rd o "_backlog"; let _ ← app f [b] []; let l ← rd o "_loop"; let f ← rd l "_start_serving"; let p ← rd o "_protocol_factory"; let x ← rd o "_ssl_context"; let b ← rd o "_backlog"; let h ← rd o "_ssl_handshake_timeout"; let t ← rd o "_ssl_shutdown_timeout"; let c ← rd o "_context"; let _ ← app f [p,k,x,o,b,h,t] [(cs "context",c)]; return ()
def SvListen (o k : V) (w : World) (s : S) (y : R Unit) : Prop := ReadP k "listen" w s y fun f s => ReadP o "_backlog" w s y fun b s => Called f [b] [] w s y fun _ s => ReadP o "_loop" w s y fun l s => ReadP l "_start_serving" w s y fun f s => ReadP o "_protocol_factory" w s y fun p s => ReadP o "_ssl_context" w s y fun x s => ReadP o "_backlog" w s y fun b s => ReadP o "_ssl_handshake_timeout" w s y fun h s => ReadP o "_ssl_shutdown_timeout" w s y fun t s => ReadP o "_context" w s y fun c s => Called f [p,k,x,o,b,h,t] [(cs "context",c)] w s y fun _ s => y = (.ok (()), s)
theorem svListen_iff {o k w s y} : SvListen o k w s y ↔ Gives (svListen o k) w s y := by
  unfold SvListen svListen; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure
/-- _start_serving() -/
def svStart (o : V) : L V := do let b ← flagL o "_serving"; if b = true then return .none else do let _ ← sets o "_serving" (.bool true); let l ← rd o "_sockets"; let _ ← forL l () fun _ k => (svListen o k : L Unit); return .none
def SvStart (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (FlagL o "_serving" w s) y fun b s => (b = true → y = (.ok (.none), s)) ∧ (¬b = true → Put o "_serving" (.bool true) w s y fun s => ReadP o "_sockets" w s y fun l s => For l () (fun _ k s z' => SvListen o k w s z') w s y fun _ s => y = (.ok (.none), s))
theorem svStart_iff {o w s y} : SvStart o w s y ↔ Gives (svStart o) w s y := by
  unfold SvStart svStart; exact behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => for_iff (fun _ _ _ _ => svListen_iff) fun _ _ => gives_pure)
/-- One turn of the generator expression: a StopIteration cannot leave it. -/
def oneSock (k : V) : L V := do match ← tryL (α := V) (fn "trsock.TransportSocket" [k] [] >>= fun v => return v) ["StopIteration"] with | .inl _e => (fail (builtinX "RuntimeError" [] (cs "generator raised StopIteration"))) | .inr v => (return v)
def OneSock (k : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => On (w.ask "trsock.TransportSocket" [k] s []) z' fun v s => z' = (.ok (v), s)) ["StopIteration"] y (fun _e s => y = (.error (builtinX "RuntimeError" [] (cs "generator raised StopIteration")), s)) (fun v s => y = (.ok (v), s))
theorem oneSock_iff {k w s y} : OneSock k w s y ↔ Gives (oneSock k) w s y := by
  unfold OneSock oneSock; exact caught_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (fun _ _ => gives_raise) (fun _ _ => gives_pure)
/-- sockets -/
def svSocks (o : V) : L V := do let l ← rd o "_sockets"; if l = .none then return V.list [] else do let l ← rd o "_sockets"; let r ← forL l [] fun r k => (do let v ← oneSock k; return r ++ [v]); return V.list r
def SvSocks (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_sockets" w s y fun l s => (l = .none → y = (.ok (V.list []), s)) ∧ (¬l = .none → ReadP o "_sockets" w s y fun l s => For l [] (fun r k s z' => Behind (OneSock k w s) z' fun v s => z' = (.ok (r ++ [v]), s)) w s y fun r s => y = (.ok (V.list r), s))
theorem svSocks_iff {o w s y} : SvSocks o w s y ↔ Gives (svSocks o) w s y := by
  unfold SvSocks svSocks; exact step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => for_iff (fun _ _ _ _ => behind_iff (fun _ => oneSock_iff) fun _ _ => gives_pure) fun _ _ => gives_pure)
/-- close() -/
def svClose (o : V) : L V := do let l ← rd o "_sockets"; if l = .none then return .none else do let _ ← sets o "_sockets" .none; let _ ← forL l () fun _ k => (do let p ← rd o "_loop"; let _ ← me p "_stop_serving" [k] []; return () : L Unit); let _ ← sets o "_serving" (.bool false); let f ← rd o "_serving_forever_fut"; let _ ← whenL (decide (f ≠ .none)) (do let f ← rd o "_serving_forever_fut"; let d ← askB f "done" [] []; whenL (!d) (do let f ← rd o "_serving_forever_fut"; let _ ← me f "cancel" [] []; let _ ← sets o "_serving_forever_fut" .none; return ())); svWakeIf o false
def SvClose (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_sockets" w s y fun l s => (l = .none → y = (.ok (.none), s)) ∧ (¬l = .none → Put o "_sockets" .none w s y fun s => For l () (fun _ k s z' => ReadP o "_loop" w s z' fun p s => MethK p "_stop_serving" [k] [] w s z' fun _ s => z' = (.ok (()), s)) w s y fun _ s => Put o "_serving" (.bool false) w s y fun s => ReadP o "_serving_forever_fut" w s y fun f s => Behind (WhenL (decide (f ≠ .none)) (fun s z' => ReadP o "_serving_forever_fut" w s z' fun f s => Behind (AskB f "done" [] [] w s) z' fun d s => WhenL (!d) (fun s z' => ReadP o "_serving_forever_fut" w s z' fun f s => MethK f "cancel" [] [] w s z' fun _ s => Put o "_serving_forever_fut" .none w s z' fun s => z' = (.ok (()), s)) s z') s) y fun _ s => SvWakeIf o false w s y)
theorem svClose_iff {o w s y} : SvClose o w s y ↔ Gives (svClose o) w s y := by
  unfold SvClose svClose; exact step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => put_iff h) fun _ _ => for_iff (fun _ _ _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => askB_iff) fun _ _ => whenL_iff fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure) fun _ _ => svWakeIf_iff)
/-- close_clients() and abort_clients(): the method m of each client -/
def svEach (o : V) (m : String) : L V := do let c ← rd o "_clients"; let l ← me c "copy" [] []; let _ ← forL l () fun _ t => (do let _ ← me t m [] []; return () : L Unit); return .none
def SvEach (o : V) (m : String) (w : World) (s : S) (y : R V) : Prop := ReadP o "_clients" w s y fun c s => MethK c "copy" [] [] w s y fun l s => For l () (fun _ t s z' => MethK t m [] [] w s z' fun _ s => z' = (.ok (()), s)) w s y fun _ s => y = (.ok (.none), s)
theorem svEach_iff {o m w s y} : SvEach o m w s y ↔ Gives (svEach o m) w s y := by
  unfold SvEach svEach; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => for_iff (fun _ _ _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) fun _ _ => gives_pure
def svCloseAll (o : V) : L V := svEach o "close"
def SvCloseAll (o : V) (w : World) (s : S) (y : R V) : Prop := SvEach o "close" w s y
theorem svCloseAll_iff {o w s y} : SvCloseAll o w s y ↔ Gives (svCloseAll o) w s y := by
  unfold SvCloseAll svCloseAll; exact svEach_iff
def svAbortAll (o : V) : L V := svEach o "abort"
def SvAbortAll (o : V) (w : World) (s : S) (y : R V) : Prop := SvEach o "abort" w s y
theorem svAbortAll_iff {o w s y} : SvAbortAll o w s y ↔ Gives (svAbortAll o) w s y := by
  unfold SvAbortAll svAbortAll; exact svEach_iff
/-- start_serving() -/
def svBegin (o : V) : L V := do let _ ← me o "_start_serving" [] []; let t ← fn "tasks.sleep" [.int 0] []; let _ ← awaitL t; return .none
def SvBegin (o : V) (w : World) (s : S) (y : R V) : Prop := MethK o "_start_serving" [] [] w s y fun _ s => On (w.ask "tasks.sleep" [.int 0] s []) y fun t s => Awaited t w s y fun _ s => y = (.ok (.none), s)
theorem svBegin_iff {o w s y} : SvBegin o w s y ↔ Gives (svBegin o) w s y := by
  unfold SvBegin svBegin; exact step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => awaited_iff fun _ _ => gives_pure
/-- `await v` while the exception e is handled -/
def awaitIn (v : V) (e : X) : L V := if isObj v = true then fn "await" [v] (handling e) else fail (typeX (cs "'" ++ (kindName v ++ cs "' object can't be awaited")))
def AwaitIn (v : V) (e : X) (w : World) (s : S) (y : R V) : Prop := (isObj v = true → On (w.ask "await" [v] s (handling e)) y fun v s => y = (.ok v, s)) ∧ (¬isObj v = true → y = (.error (typeX (cs "'" ++ (kindName v ++ cs "' object can't be awaited"))), s))
theorem awaitIn_iff {v e w s y} : AwaitIn v e w s y ↔ Gives (awaitIn v e) w s y := by
  unfold AwaitIn awaitIn; refine gives_if ?_ gives_raise
  rw [← gives_ret (m := fn "await" [v] (handling e))]; exact step_iff (fun _ h => on_iff h) fun _ _ => gives_pure
/-- What is done after the cancellation e: an exception of it takes the place of e. -/
def svEnd (o : V) (e : X) : L V := do let _ ← me o "close" [] (handling e); let _ ← me o "close_clients" [] (handling e); let t ← me o "wait_closed" [] (handling e); let _ ← awaitIn t e; fail e
def SvEnd (o : V) (e : X) (w : World) (s : S) (y : R V) : Prop := MethK o "close" [] (handling e) w s y fun _ s => MethK o "close_clients" [] (handling e) w s y fun _ s => MethK o "wait_closed" [] (handling e) w s y fun t s => Behind (AwaitIn t e w s) y fun _ s => y = (.error e, s)
theorem svEnd_iff {o e w s y} : SvEnd o e w s y ↔ Gives (svEnd o e) w s y := by
  unfold SvEnd svEnd; exact step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => behind_iff (fun _ => awaitIn_iff) fun _ _ => gives_raise
/-- The inner try statement of serve_forever() -/
def svWaitEnd (o : V) : L V := do match ← tryL (α := V) (do let f ← rd o "_serving_forever_fut"; let _ ← awaitL f; return .none) ["CancelledError"] with | .inl e => (svEnd o e) | .inr _ => (return .none)
def SvWaitEnd (o : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => ReadP o "_serving_forever_fut" w s z' fun f s => Awaited f w s z' fun _ s => z' = (.ok (.none), s)) ["CancelledError"] y (fun e s => SvEnd o e w s y) (fun _ s => y = (.ok (.none), s))
theorem svWaitEnd_iff {o w s y} : SvWaitEnd o w s y ↔ Gives (svWaitEnd o) w s y := by
  unfold SvWaitEnd svWaitEnd; exact caught_iff (fun _ => step_iff (fun _ h => readP_iff h) fun _ _ => awaited_iff fun _ _ => gives_pure) (fun _ _ => svEnd_iff) (fun _ _ => gives_pure)
/-- serve_forever() -/
def svForever (o : V) : L V := do let f ← rd o "_serving_forever_fut"; if f = .none then do let l ← rd o "_sockets"; if l = .none then do let r ← lift (repA o); fail (rtX (cs "server " ++ (r ++ cs " is closed"))) else do let _ ← me o "_start_serving" [] []; let l ← rd o "_loop"; let f ← me l "create_future" [] []; let _ ← sets o "_serving_forever_fut" f; match ← tryL (α := V) (svWaitEnd o) ["BaseException"] with | .inl e => (do let _ ← sets o "_serving_forever_fut" .none; fail e) | .inr _ => (do let _ ← sets o "_serving_forever_fut" .none; return .none) else do let r ← lift (repA o); fail (rtX (cs "server " ++ (r ++ cs " is already being awaited on serve_forever()")))
def SvForever (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_serving_forever_fut" w s y fun f s => (f = .none → ReadP o "_sockets" w s y fun l s => (l = .none → RepW w y .whole o s fun r s => y = (.error (rtX (cs "server " ++ (r ++ cs " is closed"))), s)) ∧ (¬l = .none → MethK o "_start_serving" [] [] w s y fun _ s => ReadP o "_loop" w s y fun l s => MethK l "create_future" [] [] w s y fun f s => Put o "_serving_forever_fut" f w s y fun s => Caught (fun z' : R V => SvWaitEnd o w s z') ["BaseException"] y (fun e s => Put o "_serving_forever_fut" .none w s y fun s => y = (.error e, s)) (fun _ s => Put o "_serving_forever_fut" .none w s y fun s => y = (.ok (.none), s)))) ∧ (¬f = .none → RepW w y .whole o s fun r s => y = (.error (rtX (cs "server " ++ (r ++ cs " is already being awaited on serve_forever()"))), s))
theorem svForever_iff {o w s y} : SvForever o w s y ↔ Gives (svForever o) w s y := by
  unfold SvForever svForever; exact step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (step_iff (fun _ h => repW_iff h) fun _ _ => gives_raise) (step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => caught_iff (fun _ => svWaitEnd_iff) (fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_raise) (fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure))) (step_iff (fun _ h => repW_iff h) fun _ _ => gives_raise)
/-- wait_closed() -/
def svWait (o : V) : L V := do let l ← rd o "_waiters"; if l = .none then return .none else do let p ← rd o "_loop"; let t ← me p "create_future" [] []; let l ← rd o "_waiters"; let _ ← me l "append" [t] []; let _ ← awaitL t; return .none
def SvWait (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_waiters" w s y fun l s => (l = .none → y = (.ok (.none), s)) ∧ (¬l = .none → ReadP o "_loop" w s y fun p s => MethK p "create_future" [] [] w s y fun t s => ReadP o "_waiters" w s y fun l s => MethK l "append" [t] [] w s y fun _ s => Awaited t w s y fun _ s => y = (.ok (.none), s))
theorem svWait_iff {o w s y} : SvWait o w s y ↔ Gives (svWait o) w s y := by
  unfold SvWait svWait; exact step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => awaited_iff fun _ _ => gives_pure)
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

