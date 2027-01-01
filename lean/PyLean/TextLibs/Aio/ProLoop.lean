import PyLean.TextLibs.Aio.ProGram

/-! Lib/asyncio/proactor_events.py, CPython 3.15.2: BaseProactorEventLoop (:657-923), with the laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-! ### The loop and its self-pipe -/
/-- `threading.current_thread() is threading.main_thread()`, two objects -/
def qlMain (_u : Unit) : L Bool := do let a ← fn "threading.current_thread" [] []; let b ← fn "threading.main_thread" [] []; return sameThing a b
def QlMain (_u : Unit) (w : World) (s : S) (y : R Bool) : Prop := On (w.ask "threading.current_thread" [] s []) y fun a s => On (w.ask "threading.main_thread" [] s []) y fun b s => y = (.ok (sameThing a b), s)
theorem qlMain_iff {_u w s y} : QlMain _u w s y ↔ Gives (qlMain _u) w s y := by
  unfold QlMain qlMain; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure
/-- __init__(proactor) (:659-670); super().__init__() is that of BaseEventLoop. -/
def qlInit (a : V × V) : L V := do let _ ← beMake a.1; let c ← rd a.2 "__class__"; let n ← rd c "__name__"; let _ ← fn "logger.debug" [st "Using proactor: %s",n] []; let _ ← sets a.1 "_proactor" a.2; let _ ← sets a.1 "_selector" a.2; let _ ← sets a.1 "_self_reading_future" .none; let d ← lift (newM 0 (.dict (V.list []))); let _ ← sets a.1 "_accept_futures" d; let _ ← me a.2 "set_loop" [a.1] []; let _ ← me a.1 "_make_self_pipe" [] []; let m ← qlMain (); if m = true then do let q ← rd a.1 "_csock"; let i ← me q "fileno" [] []; let _ ← fn "signal.set_wakeup_fd" [i] []; return .none else return .none
def QlInit (a : V × V) (w : World) (s : S) (y : R V) : Prop := Behind (BeMake a.1 w s) y fun _ s => ReadP a.2 "__class__" w s y fun c s => ReadP c "__name__" w s y fun n s => On (w.ask "logger.debug" [st "Using proactor: %s",n] s []) y fun _ s => Put a.1 "_proactor" a.2 w s y fun s => Put a.1 "_selector" a.2 w s y fun s => Put a.1 "_self_reading_future" .none w s y fun s => NewD (.dict (V.list [])) s y fun d s => Put a.1 "_accept_futures" d w s y fun s => MethK a.2 "set_loop" [a.1] [] w s y fun _ s => MethK a.1 "_make_self_pipe" [] [] w s y fun _ s => Behind (QlMain () w s) y fun m s => (m = true → ReadP a.1 "_csock" w s y fun q s => MethK q "fileno" [] [] w s y fun i s => On (w.ask "signal.set_wakeup_fd" [i] s []) y fun _ s => y = (.ok (.none), s)) ∧ (¬m = true → y = (.ok (.none), s))
theorem qlInit_iff {a w s y} : QlInit a w s y ↔ Gives (qlInit a) w s y := by
  unfold QlInit qlInit; exact behind_iff (fun _ => beMake_iff) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => newD_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => behind_iff (fun _ => qlMain_iff) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (gives_pure)
/-- close() (:712-730); super().close() is that of BaseEventLoop. -/
def qlClose (o : V) : L V := do let b ← askB o "is_running" [] []; if b = true then fail (rtX (cs "Cannot close a running event loop")) else do let b ← askB o "is_closed" [] []; if b = true then return .none else do let m ← qlMain (); let _ ← whenL m (do let _ ← fn "signal.set_wakeup_fd" [.int (-1)] []; return ()); let _ ← me o "_stop_accept_futures" [] []; let _ ← me o "_close_self_pipe" [] []; let p ← rd o "_proactor"; let _ ← me p "close" [] []; let _ ← sets o "_proactor" .none; let _ ← sets o "_selector" .none; let _ ← beClose o; return .none
def QlClose (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (AskB o "is_running" [] [] w s) y fun b s => (b = true → y = (.error (rtX (cs "Cannot close a running event loop")), s)) ∧ (¬b = true → Behind (AskB o "is_closed" [] [] w s) y fun b s => (b = true → y = (.ok (.none), s)) ∧ (¬b = true → Behind (QlMain () w s) y fun m s => Behind (WhenL m (fun s z' => On (w.ask "signal.set_wakeup_fd" [.int (-1)] s []) z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => MethK o "_stop_accept_futures" [] [] w s y fun _ s => MethK o "_close_self_pipe" [] [] w s y fun _ s => ReadP o "_proactor" w s y fun p s => MethK p "close" [] [] w s y fun _ s => Put o "_proactor" .none w s y fun s => Put o "_selector" .none w s y fun s => Behind (BeClose o w s) y fun _ s => y = (.ok (.none), s)))
theorem qlClose_iff {o w s y} : QlClose o w s y ↔ Gives (qlClose o) w s y := by
  unfold QlClose qlClose; exact behind_iff (fun _ => askB_iff) fun _ _ => gives_if (gives_raise) (behind_iff (fun _ => askB_iff) fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => qlMain_iff) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => behind_iff (fun _ => beClose_iff) fun _ _ => gives_pure))
/-- _close_self_pipe() (:801-809) -/
def qlPipeEnd (o : V) : L V := do let _ ← qbStop "_self_reading_future" o; let q ← rd o "_ssock"; let _ ← me q "close" [] []; let _ ← sets o "_ssock" .none; let q ← rd o "_csock"; let _ ← me q "close" [] []; let _ ← sets o "_csock" .none; let i ← rd o "_internal_fds"; let i ← lift (lessM i 1); let _ ← sets o "_internal_fds" i; return .none
def QlPipeEnd (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (QbStop "_self_reading_future" o w s) y fun _ s => ReadP o "_ssock" w s y fun q s => MethK q "close" [] [] w s y fun _ s => Put o "_ssock" .none w s y fun s => ReadP o "_csock" w s y fun q s => MethK q "close" [] [] w s y fun _ s => Put o "_csock" .none w s y fun s => ReadP o "_internal_fds" w s y fun i s => LessM i 1 w s y fun i s => Put o "_internal_fds" i w s y fun s => y = (.ok (.none), s)
theorem qlPipeEnd_iff {o w s y} : QlPipeEnd o w s y ↔ Gives (qlPipeEnd o) w s y := by
  unfold QlPipeEnd qlPipeEnd; exact behind_iff (fun _ => qbStop_iff) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => lessM_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure
/-- _make_self_pipe() (:811-816) -/
def qlPipe (o : V) : L V := do let p ← fn "socket.socketpair" [] []; let l ← lift (unpackS 2 p); let _ ← sets o "_ssock" (nthV l 0); let _ ← sets o "_csock" (nthV l 1); let q ← rd o "_ssock"; let _ ← me q "setblocking" [.bool false] []; let q ← rd o "_csock"; let _ ← me q "setblocking" [.bool false] []; let i ← rd o "_internal_fds"; let i ← lift (plusM "+=" i (.int 1)); let _ ← sets o "_internal_fds" i; return .none
def QlPipe (o : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "socket.socketpair" [] s []) y fun p s => UnpackS 2 p w s y fun l s => Put o "_ssock" (nthV l 0) w s y fun s => Put o "_csock" (nthV l 1) w s y fun s => ReadP o "_ssock" w s y fun q s => MethK q "setblocking" [.bool false] [] w s y fun _ s => ReadP o "_csock" w s y fun q s => MethK q "setblocking" [.bool false] [] w s y fun _ s => ReadP o "_internal_fds" w s y fun i s => PlusAt "+=" i (.int 1) w s y fun i s => Put o "_internal_fds" i w s y fun s => y = (.ok (.none), s)
theorem qlPipe_iff {o w s y} : QlPipe o w s y ↔ Gives (qlPipe o) w s y := by
  unfold QlPipe qlPipe; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => unpackS_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => plusAt_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure
/-- The body of the try of _loop_self_reading() (:820-830); none for its `return` -/
def qlSelfRead (o f : V) : L (Option V) := do let _ ← whenL (decide (f ≠ .none)) (do let _ ← me f "result" [] []; return ()); let q ← rd o "_self_reading_future"; if sameThing q f = true then do let p ← rd o "_proactor"; let r ← rd p "recv"; let q ← rd o "_ssock"; let v ← app r [q,.int 4096] []; return some v else return none
def QlSelfRead (o f : V) (w : World) (s : S) (y : R (Option V)) : Prop := Behind (WhenL (decide (f ≠ .none)) (fun s z' => MethK f "result" [] [] w s z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => ReadP o "_self_reading_future" w s y fun q s => (sameThing q f = true → ReadP o "_proactor" w s y fun p s => ReadP p "recv" w s y fun r s => ReadP o "_ssock" w s y fun q s => Called r [q,.int 4096] [] w s y fun v s => y = (.ok (some v), s)) ∧ (¬(sameThing q f = true) → y = (.ok (none), s))
theorem qlSelfRead_iff {o f w s y} : QlSelfRead o f w s y ↔ Gives (qlSelfRead o f) w s y := by
  unfold QlSelfRead qlSelfRead; exact behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure) (gives_pure)
/-- _loop_self_reading(f=None) (:818-844) -/
def qlSelf (a : V × Option V) : L V := do let f := dflt a.2 .none; match ← tryL (α := (Option V)) (qlSelfRead a.1 f >>= fun r => return r) ["BaseException"] with | .inl e => (do if e.is "CancelledError" = true then return .none else do if exitsX e = true then fail e else do let h ← rd a.1 "call_exception_handler"; let d ← lift (newM 0 (.dict (V.list [V.list [st "message", st "Error on reading from the event loop self pipe"], V.list [st "exception", excObj e], V.list [st "loop", a.1]]))); let _ ← app h [d] (handling e); return .none) | .inr r => (optL r (fun f => (do let _ ← sets a.1 "_self_reading_future" f; let h ← rd f "add_done_callback"; let g ← rd a.1 "_loop_self_reading"; let _ ← app h [g] []; return .none)) (return .none))
def QlSelf (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ f, Arg a.2 .none f → Caught (fun z' : R (Option V) => Behind (QlSelfRead a.1 f w s) z' fun r s => z' = (.ok (r), s)) ["BaseException"] y (fun e s => (e.is "CancelledError" = true → y = (.ok (.none), s)) ∧ (¬(e.is "CancelledError" = true) → (exitsX e = true → y = (.error e, s)) ∧ (¬(exitsX e = true) → ReadP a.1 "call_exception_handler" w s y fun h s => NewD (.dict (V.list [V.list [st "message", st "Error on reading from the event loop self pipe"], V.list [st "exception", excObj e], V.list [st "loop", a.1]])) s y fun d s => Called h [d] (handling e) w s y fun _ s => y = (.ok (.none), s)))) (fun r s => (∀ f, r = some f → Put a.1 "_self_reading_future" f w s y fun s => ReadP f "add_done_callback" w s y fun h s => ReadP a.1 "_loop_self_reading" w s y fun g s => Called h [g] [] w s y fun _ s => y = (.ok (.none), s)) ∧ (r = none → y = (.ok (.none), s)))
theorem qlSelf_iff {a w s y} : QlSelf a w s y ↔ Gives (qlSelf a) w s y := by
  unfold QlSelf qlSelf; exact (one_iff fun _ => arg_iff).trans (caught_iff (fun _ => behind_iff (fun _ => qlSelfRead_iff) fun _ _ => gives_pure) (fun _ _ => gives_if (gives_pure) (gives_if (gives_raise) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => newD_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure))) (fun _ _ => optL_iff (fun _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure) (gives_pure)))
/-- _write_to_self() (:846-862) -/
def qlWake (o : V) : L V := do let c ← rd o "_csock"; if c = .none then return .none else do match ← tryL (α := V) (do let _ ← me c "send" [bytesV [0]] []; return .none) ["OSError"] with | .inl e => (do let d ← flagL o "_debug"; let _ ← whenL d (do let _ ← fn "logger.debug" [st "Fail to write a null byte into the self-pipe socket"] ((cs "exc_info",.bool true)::handling e); return ()); return .none) | .inr _v => (return .none)
def QlWake (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_csock" w s y fun c s => (c = .none → y = (.ok (.none), s)) ∧ (¬c = .none → Caught (fun z' : R V => MethK c "send" [bytesV [0]] [] w s z' fun _ s => z' = (.ok (.none), s)) ["OSError"] y (fun e s => Behind (FlagL o "_debug" w s) y fun d s => Behind (WhenL d (fun s z' => On (w.ask "logger.debug" [st "Fail to write a null byte into the self-pipe socket"] s ((cs "exc_info",.bool true)::handling e)) z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => y = (.ok (.none), s)) (fun _v s => y = (.ok (.none), s)))
theorem qlWake_iff {o w s y} : QlWake o w s y ↔ Gives (qlWake o) w s y := by
  unfold QlWake qlWake; exact step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (gives_pure) (caught_iff (fun _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (fun _ _ => behind_iff (fun _ => flagL_iff) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) fun _ _ => gives_pure) (fun _ _ => gives_pure))
/-- _process_events(event_list) (:909-911), which does nothing -/
def qlEvents (_a : V × V) : L V := return .none
def QlEvents (_a : V × V) (_ : World) (s : S) (y : R V) : Prop := y = (.ok (.none), s)
theorem qlEvents_iff {_a w s y} : QlEvents _a w s y ↔ Gives (qlEvents _a) w s y := by
  unfold QlEvents qlEvents; exact gives_pure
/-! ### The transports that the loop makes (:672-710) -/
structure ProMakeBy where
  self : V
  sock : V
  protocol : V
  waiter : Option V
  extra : Option V
  server : Option V
  context : Option V
/-- _make_socket_transport(sock, protocol, waiter=None, extra=None, server=None, context=None) (:672-675); context is not looked at. -/
def qlSocket (a : ProMakeBy) : L V := do let aw := dflt a.waiter .none; let x := dflt a.extra .none; let g := dflt a.server .none; fn "_ProactorSocketTransport" [a.self,a.sock,a.protocol,aw,x,g] [] >>= fun t => return t
def QlSocket (a : ProMakeBy) (w : World) (s : S) (y : R V) : Prop := ∀ aw, Arg a.waiter .none aw → ∀ x, Arg a.extra .none x → ∀ g, Arg a.server .none g → On (w.ask "_ProactorSocketTransport" [a.self,a.sock,a.protocol,aw,x,g] s []) y fun t s => y = (.ok (t), s)
theorem qlSocket_iff {a w s y} : QlSocket a w s y ↔ Gives (qlSocket a) w s y := by
  unfold QlSocket qlSocket; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure)))
/-- _make_ssl_transport(rawsock, protocol, sslcontext, waiter=None, *, server_side=False, server_hostname=None, extra=None, server=None, ssl_handshake_timeout=None, ssl_shutdown_timeout=None, context=None) (:677-690); context is not looked at. -/
def qlTls (a : SvTlsBy) : L V := do let aw := dflt a.waiter .none; let b := dflt a.side (.bool false); let h := dflt a.host .none; let x := dflt a.extra .none; let g := dflt a.server .none; let i := dflt a.shake .none; let j := dflt a.shut .none; let p ← fn "sslproto.SSLProtocol" [a.self,a.protocol,a.ssl,aw,b,h] [(cs "ssl_handshake_timeout",i),(cs "ssl_shutdown_timeout",j)]; let _ ← fn "_ProactorSocketTransport" [a.self,a.sock,p] [(cs "extra",x),(cs "server",g)]; rd p "_app_transport" >>= fun t => return t
def QlTls (a : SvTlsBy) (w : World) (s : S) (y : R V) : Prop := ∀ aw, Arg a.waiter .none aw → ∀ b, Arg a.side (.bool false) b → ∀ h, Arg a.host .none h → ∀ x, Arg a.extra .none x → ∀ g, Arg a.server .none g → ∀ i, Arg a.shake .none i → ∀ j, Arg a.shut .none j → On (w.ask "sslproto.SSLProtocol" [a.self,a.protocol,a.ssl,aw,b,h] s [(cs "ssl_handshake_timeout",i),(cs "ssl_shutdown_timeout",j)]) y fun p s => On (w.ask "_ProactorSocketTransport" [a.self,a.sock,p] s [(cs "extra",x),(cs "server",g)]) y fun _ s => ReadP p "_app_transport" w s y fun t s => y = (.ok (t), s)
theorem qlTls_iff {a w s y} : QlTls a w s y ↔ Gives (qlTls a) w s y := by
  unfold QlTls qlTls; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure)))))))
/-- _make_datagram_transport(sock, protocol, address=None, waiter=None, extra=None) (:692-695) -/
def qlGram (a : SvGramBy) : L V := do let t := dflt a.address .none; let aw := dflt a.waiter .none; let x := dflt a.extra .none; fn "_ProactorDatagramTransport" [a.self,a.sock,a.protocol,t,aw,x] [] >>= fun r => return r
def QlGram (a : SvGramBy) (w : World) (s : S) (y : R V) : Prop := ∀ t, Arg a.address .none t → ∀ aw, Arg a.waiter .none aw → ∀ x, Arg a.extra .none x → On (w.ask "_ProactorDatagramTransport" [a.self,a.sock,a.protocol,t,aw,x] s []) y fun r s => y = (.ok (r), s)
theorem qlGram_iff {a w s y} : QlGram a w s y ↔ Gives (qlGram a) w s y := by
  unfold QlGram qlGram; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure)))
structure ProPipeBy where
  self : V
  sock : V
  protocol : V
  waiter : Option V
  extra : Option V
/-- _make_duplex_pipe_transport(), _make_read_pipe_transport() and _make_write_pipe_transport() (:697-710), each (sock, protocol, waiter=None, extra=None): n is the class. -/
def qlPipeOf (n : String) (a : ProPipeBy) : L V := do let aw := dflt a.waiter .none; let x := dflt a.extra .none; fn n [a.self,a.sock,a.protocol,aw,x] [] >>= fun t => return t
def QlPipeOf (n : String) (a : ProPipeBy) (w : World) (s : S) (y : R V) : Prop := ∀ aw, Arg a.waiter .none aw → ∀ x, Arg a.extra .none x → On (w.ask n [a.self,a.sock,a.protocol,aw,x] s []) y fun t s => y = (.ok (t), s)
theorem qlPipeOf_iff {n a w s y} : QlPipeOf n a w s y ↔ Gives (qlPipeOf n a) w s y := by
  unfold QlPipeOf qlPipeOf; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure))
/-! ### The coroutines for sockets (:732-799) -/
/-- `return await self._proactor.n(*l)` -/
def qlAsk (n : String) (o : V) (l : List V) : L V := do let p ← rd o "_proactor"; let r ← me p n l []; awaitL r >>= fun v => return v
def QlAsk (n : String) (o : V) (l : List V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_proactor" w s y fun p s => MethK p n l [] w s y fun r s => Awaited r w s y fun v s => y = (.ok (v), s)
theorem qlAsk_iff {n o l w s y} : QlAsk n o l w s y ↔ Gives (qlAsk n o l) w s y := by
  unfold QlAsk qlAsk; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => awaited_iff fun _ _ => gives_pure
/-- sock_recv(sock, n) (:732-733) -/
def qlRecv (a : V × V × V) : L V := qlAsk "recv" a.1 [a.2.1,a.2.2]
def QlRecv (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := QlAsk "recv" a.1 [a.2.1,a.2.2] w s y
theorem qlRecv_iff {a w s y} : QlRecv a w s y ↔ Gives (qlRecv a) w s y := by
  unfold QlRecv qlRecv; exact qlAsk_iff
/-- sock_recv_into(sock, buf) (:735-736) -/
def qlInto (a : V × V × V) : L V := qlAsk "recv_into" a.1 [a.2.1,a.2.2]
def QlInto (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := QlAsk "recv_into" a.1 [a.2.1,a.2.2] w s y
theorem qlInto_iff {a w s y} : QlInto a w s y ↔ Gives (qlInto a) w s y := by
  unfold QlInto qlInto; exact qlAsk_iff
/-- sock_recvfrom(sock, bufsize) (:738-739) -/
def qlFrom (a : V × V × V) : L V := qlAsk "recvfrom" a.1 [a.2.1,a.2.2]
def QlFrom (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := QlAsk "recvfrom" a.1 [a.2.1,a.2.2] w s y
theorem qlFrom_iff {a w s y} : QlFrom a w s y ↔ Gives (qlFrom a) w s y := by
  unfold QlFrom qlFrom; exact qlAsk_iff
structure ProRoomBy where
  self : V
  sock : V
  buf : V
  nbytes : Option V
/-- `if not nbytes: nbytes = len(buf)` -/
def qlRoom (b n : V) : L V := do let t ← lift (truthM n); if t = true then return n else do let k ← lift (lenZ b); return .int k
def QlRoom (b n : V) (w : World) (s : S) (y : R V) : Prop := Truth n w s y fun t s => (t = true → y = (.ok (n), s)) ∧ (¬t = true → LenZ b w s y fun k s => y = (.ok (.int k), s))
theorem qlRoom_iff {b n w s y} : QlRoom b n w s y ↔ Gives (qlRoom b n) w s y := by
  unfold QlRoom qlRoom; exact step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => lenZ_iff h) fun _ _ => gives_pure)
/-- sock_recvfrom_into(sock, buf, nbytes=0) (:741-745) -/
def qlFromInto (a : ProRoomBy) : L V := do let n := dflt a.nbytes (.int 0); let n ← qlRoom a.buf n; qlAsk "recvfrom_into" a.self [a.sock,a.buf,n]
def QlFromInto (a : ProRoomBy) (w : World) (s : S) (y : R V) : Prop := ∀ n, Arg a.nbytes (.int 0) n → Behind (QlRoom a.buf n w s) y fun n s => QlAsk "recvfrom_into" a.self [a.sock,a.buf,n] w s y
theorem qlFromInto_iff {a w s y} : QlFromInto a w s y ↔ Gives (qlFromInto a) w s y := by
  unfold QlFromInto qlFromInto; exact (one_iff fun _ => arg_iff).trans (behind_iff (fun _ => qlRoom_iff) fun _ _ => qlAsk_iff)
/-- sock_sendall(sock, data) (:747-748) -/
def qlSend (a : V × V × V) : L V := qlAsk "send" a.1 [a.2.1,a.2.2]
def QlSend (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := QlAsk "send" a.1 [a.2.1,a.2.2] w s y
theorem qlSend_iff {a w s y} : QlSend a w s y ↔ Gives (qlSend a) w s y := by
  unfold QlSend qlSend; exact qlAsk_iff
/-- sock_sendto(sock, data, address) (:750-751) -/
def qlSendTo (a : V × V × V × V) : L V := qlAsk "sendto" a.1 [a.2.1,a.2.2.1,.int 0,a.2.2.2]
def QlSendTo (a : V × V × V × V) (w : World) (s : S) (y : R V) : Prop := QlAsk "sendto" a.1 [a.2.1,a.2.2.1,.int 0,a.2.2.2] w s y
theorem qlSendTo_iff {a w s y} : QlSendTo a w s y ↔ Gives (qlSendTo a) w s y := by
  unfold QlSendTo qlSendTo; exact qlAsk_iff
/-- `self._debug and sock.gettimeout() != 0` -/
def qlBlocks (o q : V) : L Bool := do let d ← flagL o "_debug"; if d = true then do let t ← me q "gettimeout" [] []; let b ← lift (neNum t 0); lift (truthM b) >>= fun b => return b else return false
def QlBlocks (o q : V) (w : World) (s : S) (y : R Bool) : Prop := Behind (FlagL o "_debug" w s) y fun d s => (d = true → MethK q "gettimeout" [] [] w s y fun t s => NeNum t 0 w s y fun b s => Truth b w s y fun b s => y = (.ok (b), s)) ∧ (¬d = true → y = (.ok (false), s))
theorem qlBlocks_iff {o q w s y} : QlBlocks o q w s y ↔ Gives (qlBlocks o q) w s y := by
  unfold QlBlocks qlBlocks; exact behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => neNum_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_pure) (gives_pure)
/-- sock_connect(sock, address) (:753-756) -/
def qlConnect (a : V × V × V) : L V := do let b ← qlBlocks a.1 a.2.1; if b = true then fail (valueE "the socket must be non-blocking") else qlAsk "connect" a.1 [a.2.1,a.2.2]
def QlConnect (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := Behind (QlBlocks a.1 a.2.1 w s) y fun b s => (b = true → y = (.error (valueE "the socket must be non-blocking"), s)) ∧ (¬b = true → QlAsk "connect" a.1 [a.2.1,a.2.2] w s y)
theorem qlConnect_iff {a w s y} : QlConnect a w s y ↔ Gives (qlConnect a) w s y := by
  unfold QlConnect qlConnect; exact behind_iff (fun _ => qlBlocks_iff) fun _ _ => gives_if (gives_raise) (qlAsk_iff)
/-- sock_accept(sock) (:758-759) -/
def qlAccept (a : V × V) : L V := qlAsk "accept" a.1 [a.2]
def QlAccept (a : V × V) (w : World) (s : S) (y : R V) : Prop := QlAsk "accept" a.1 [a.2] w s y
theorem qlAccept_iff {a w s y} : QlAccept a w s y ↔ Gives (qlAccept a) w s y := by
  unfold QlAccept qlAccept; exact qlAsk_iff
structure ProFileBy where
  self : V
  sock : V
  file : V
  offset : Int
  count : Option Int
/-- offset, total_sent and blocksize -/
structure ProAt where
  offset : Int
  sent : Int
  block : Int
/-- `await self._proactor.sendfile(sock, file, offset, blocksize)` -/
def qlPart (a : ProFileBy) (q : ProAt) : L Unit := do let p ← rd a.self "_proactor"; let r ← me p "sendfile" [a.sock,a.file,.int q.offset,.int q.block] []; let _ ← awaitL r; return ()
def QlPart (a : ProFileBy) (q : ProAt) (w : World) (s : S) (y : R Unit) : Prop := ReadP a.self "_proactor" w s y fun p s => MethK p "sendfile" [a.sock,a.file,.int q.offset,.int q.block] [] w s y fun r s => Awaited r w s y fun _ s => y = (.ok (()), s)
theorem qlPart_iff {a q w s y} : QlPart a q w s y ↔ Gives (qlPart a q) w s y := by
  unfold QlPart qlPart; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => awaited_iff fun _ _ => gives_pure
/-- The finally (:786-787) -/
def qlSeek (a : ProFileBy) (n : Int) (k : Names) : L V := do let _ ← me a.file "seek" [.int n] k; return .none
def QlSeek (a : ProFileBy) (n : Int) (k : Names) (w : World) (s : S) (y : R V) : Prop := MethK a.file "seek" [.int n] k w s y fun _ s => y = (.ok (.none), s)
theorem qlSeek_iff {a n k w s y} : QlSeek a n k w s y ↔ Gives (qlSeek a n k) w s y := by
  unfold QlSeek qlSeek; exact step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- One turn of `while True` with the finally behind the last one (:779-787); e is end_pos. -/
def qlTurn (a : ProFileBy) (e : Int) (q : ProAt) : L (ProAt ⊕ V) := do if min (e - q.offset) q.block ≤ 0 then do let _ ← qlSeek a q.offset []; return .inr (.int q.sent) else do match ← tryL (α := Unit) (do let _ ← qlPart a { q with block := min (e - q.offset) q.block }; return ()) ["BaseException"] with | .inl x => (do let _ ← qlSeek a q.offset (handling x); fail x) | .inr _v => (return .inl ⟨q.offset + min (e - q.offset) q.block, q.sent + min (e - q.offset) q.block, min (e - q.offset) q.block⟩)
def QlTurn (a : ProFileBy) (e : Int) (w : World) (q : ProAt) (s : S) (y : R (ProAt ⊕ V)) : Prop := (min (e - q.offset) q.block ≤ 0 → Behind (QlSeek a q.offset [] w s) y fun _ s => y = (.ok (.inr (.int q.sent)), s)) ∧ (¬(min (e - q.offset) q.block ≤ 0) → Caught (fun z' : R Unit => Behind (QlPart a { q with block := min (e - q.offset) q.block } w s) z' fun _ s => z' = (.ok (()), s)) ["BaseException"] y (fun x s => Behind (QlSeek a q.offset (handling x) w s) y fun _ s => y = (.error x, s)) (fun _v s => y = (.ok (.inl ⟨q.offset + min (e - q.offset) q.block, q.sent + min (e - q.offset) q.block, min (e - q.offset) q.block⟩), s)))
theorem qlTurn_iff {a e w q s y} : QlTurn a e w q s y ↔ Gives (qlTurn a e q) w s y := by
  unfold QlTurn qlTurn; exact gives_if (behind_iff (fun _ => qlSeek_iff) fun _ _ => gives_pure) (caught_iff (fun _ => behind_iff (fun _ => qlPart_iff) fun _ _ => gives_pure) (fun _ _ => behind_iff (fun _ => qlSeek_iff) fun _ _ => gives_raise) (fun _ _ => gives_pure))
/-- `v if v else w` for a count that is None or an int -/
def countOr (c : Option Int) (w : Int) : Int := match c with | some n => if n = 0 then w else n | none => w
/-- end_pos (:775): `min(offset + count, fsize) if count else fsize` -/
def proEndOf (c : Option Int) (o z : Int) : Int := match c with | some n => if n = 0 then z else min (o + n) z | none => z
/-- _sock_sendfile_native(sock, file, offset, count) (:761-787), for ints -/
def qlFile (a : ProFileBy) : L V := do let n ← ufNumber a.file; let z ← ufSize n; let z ← lift (intL z); if countOr a.count z = 0 then return .int 0 else loop (qlTurn a (proEndOf a.count a.offset z)) (⟨min a.offset z, 0, min (countOr a.count z) 4294967295⟩ : ProAt) >>= fun r => return r
def QlFile (a : ProFileBy) (w : World) (s : S) (y : R V) : Prop := Behind (UfNumber a.file w s) y fun n s => Behind (UfSize n w s) y fun z s => IntIs z s y fun z s => (countOr a.count z = 0 → y = (.ok (.int 0), s)) ∧ (¬(countOr a.count z = 0) → Behind (Runs (QlTurn a (proEndOf a.count a.offset z) w) (⟨min a.offset z, 0, min (countOr a.count z) 4294967295⟩ : ProAt) s) y fun r s => y = (.ok (r), s))
theorem qlFile_iff {a w s y} : QlFile a w s y ↔ Gives (qlFile a) w s y := by
  unfold QlFile qlFile; exact behind_iff (fun _ => ufNumber_iff) fun _ _ => behind_iff (fun _ => ufSize_iff) fun _ _ => step_iff (fun _ h => intL_iff h) fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => gives_loop (At := QlTurn _ _ w) (step := qlTurn _ _) fun _ _ _ => qlTurn_iff) fun _ _ => gives_pure)
structure ProNativeBy where
  self : V
  transp : V
  file : V
  offset : V
  count : V
/-- The finally of _sendfile_native() (:796-799); r says whether it was reading. -/
def qlBack (t r : V) (k : Names) : L V := do let _ ← me t "_reset_empty_waiter" [] k; let b ← lift (truthM r); let _ ← whenL b (do let _ ← me t "resume_reading" [] k; return ()); return .none
def QlBack (t r : V) (k : Names) (w : World) (s : S) (y : R V) : Prop := MethK t "_reset_empty_waiter" [] k w s y fun _ s => Truth r w s y fun b s => Behind (WhenL b (fun s z' => MethK t "resume_reading" [] k w s z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => y = (.ok (.none), s)
theorem qlBack_iff {t r k w s y} : QlBack t r k w s y ↔ Gives (qlBack t r k) w s y := by
  unfold QlBack qlBack; exact step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) fun _ _ => gives_pure
/-- `await self.sock_sendfile(transp._sock, file, offset, count, fallback=False)` -/
def qlFileSock (a : ProNativeBy) : L V := do let f ← rd a.self "sock_sendfile"; let q ← rd a.transp "_sock"; let r ← app f [q,a.file,a.offset,a.count] [(cs "fallback",.bool false)]; awaitL r >>= fun v => return v
def QlFileSock (a : ProNativeBy) (w : World) (s : S) (y : R V) : Prop := ReadP a.self "sock_sendfile" w s y fun f s => ReadP a.transp "_sock" w s y fun q s => Called f [q,a.file,a.offset,a.count] [(cs "fallback",.bool false)] w s y fun r s => Awaited r w s y fun v s => y = (.ok (v), s)
theorem qlFileSock_iff {a w s y} : QlFileSock a w s y ↔ Gives (qlFileSock a) w s y := by
  unfold QlFileSock qlFileSock; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => awaited_iff fun _ _ => gives_pure
/-- _sendfile_native(transp, file, offset, count) (:789-799) -/
def qlNative (a : ProNativeBy) : L V := do let r ← me a.transp "is_reading" [] []; let _ ← me a.transp "pause_reading" [] []; let w' ← me a.transp "_make_empty_waiter" [] []; let _ ← awaitL w'; match ← tryL (α := V) (qlFileSock a >>= fun v => return v) ["BaseException"] with | .inl e => (do let _ ← qlBack a.transp r (handling e); fail e) | .inr v => (do let _ ← qlBack a.transp r []; return v)
def QlNative (a : ProNativeBy) (w : World) (s : S) (y : R V) : Prop := MethK a.transp "is_reading" [] [] w s y fun r s => MethK a.transp "pause_reading" [] [] w s y fun _ s => MethK a.transp "_make_empty_waiter" [] [] w s y fun w' s => Awaited w' w s y fun _ s => Caught (fun z' : R V => Behind (QlFileSock a w s) z' fun v s => z' = (.ok (v), s)) ["BaseException"] y (fun e s => Behind (QlBack a.transp r (handling e) w s) y fun _ s => y = (.error e, s)) (fun v s => Behind (QlBack a.transp r [] w s) y fun _ s => y = (.ok (v), s))
theorem qlNative_iff {a w s y} : QlNative a w s y ↔ Gives (qlNative a) w s y := by
  unfold QlNative qlNative; exact step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => awaited_iff fun _ _ => caught_iff (fun _ => behind_iff (fun _ => qlFileSock_iff) fun _ _ => gives_pure) (fun _ _ => behind_iff (fun _ => qlBack_iff) fun _ _ => gives_raise) (fun _ _ => behind_iff (fun _ => qlBack_iff) fun _ _ => gives_pure)
/-! ### The server (:864-923) -/
structure ProServeBy where
  self : V
  factory : V
  sock : V
  ssl : Option V
  server : Option V
  backlog : Option V
  shake : Option V
  shut : Option V
  context : Option V
/-- What the function loop() of _start_serving() holds on to -/
structure ProLoopBy where
  self : V
  factory : V
  sock : V
  ssl : V
  server : V
  shake : V
  shut : V
/-- The function loop(), as it is known in the log -/
def serveF (a : ProLoopBy) : V := V.list [cls "loop", a.self, a.factory, a.sock, a.ssl, a.server, a.shake, a.shut]
/-- _start_serving(protocol_factory, sock, sslcontext=None, server=None, backlog=100, ssl_handshake_timeout=None, ssl_shutdown_timeout=None, context=None) (:864-907); backlog and context are not looked at. -/
def qlServe (a : ProServeBy) : L V := do let z := dflt a.ssl .none; let g := dflt a.server .none; let i := dflt a.shake .none; let j := dflt a.shut .none; let _ ← me a.self "call_soon" [serveF ⟨a.self, a.factory, a.sock, z, g, i, j⟩] []; return .none
def QlServe (a : ProServeBy) (w : World) (s : S) (y : R V) : Prop := ∀ z, Arg a.ssl .none z → ∀ g, Arg a.server .none g → ∀ i, Arg a.shake .none i → ∀ j, Arg a.shut .none j → MethK a.self "call_soon" [serveF ⟨a.self, a.factory, a.sock, z, g, i, j⟩] [] w s y fun _ s => y = (.ok (.none), s)
theorem qlServe_iff {a w s y} : QlServe a w s y ↔ Gives (qlServe a) w s y := by
  unfold QlServe qlServe; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure))))
/-- A connection is made (:872-886); f is the future of accept(). -/
def qlTaken (a : ProLoopBy) (f : V) : L Unit := do let p ← me f "result" [] []; let l ← lift (unpackS 2 p); let d ← flagL a.self "_debug"; let _ ← whenL d (do let _ ← fn "logger.debug" [st "%r got a new connection from %r: %r",a.server,nthV l 1,nthV l 0] []; return ()); let p ← app a.factory [] []; let m ← rd a.self (if a.ssl = .none then "_make_socket_transport" else "_make_ssl_transport"); let x ← lift (newM 0 (.dict (V.list [V.list [st "peername", nthV l 1]]))); if a.ssl = .none then do let _ ← app m [nthV l 0,p] [(cs "extra",x),(cs "server",a.server)]; return () else do let _ ← app m [nthV l 0,p,a.ssl] [(cs "server_side",.bool true),(cs "extra",x),(cs "server",a.server),(cs "ssl_handshake_timeout",a.shake),(cs "ssl_shutdown_timeout",a.shut)]; return ()
def QlTaken (a : ProLoopBy) (f : V) (w : World) (s : S) (y : R Unit) : Prop := MethK f "result" [] [] w s y fun p s => UnpackS 2 p w s y fun l s => Behind (FlagL a.self "_debug" w s) y fun d s => Behind (WhenL d (fun s z' => On (w.ask "logger.debug" [st "%r got a new connection from %r: %r",a.server,nthV l 1,nthV l 0] s []) z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => Called a.factory [] [] w s y fun p s => ReadP a.self (if a.ssl = .none then "_make_socket_transport" else "_make_ssl_transport") w s y fun m s => NewD (.dict (V.list [V.list [st "peername", nthV l 1]])) s y fun x s => (a.ssl = .none → Called m [nthV l 0,p] [(cs "extra",x),(cs "server",a.server)] w s y fun _ s => y = (.ok (()), s)) ∧ (¬a.ssl = .none → Called m [nthV l 0,p,a.ssl] [(cs "server_side",.bool true),(cs "extra",x),(cs "server",a.server),(cs "ssl_handshake_timeout",a.shake),(cs "ssl_shutdown_timeout",a.shut)] w s y fun _ s => y = (.ok (()), s))
theorem qlTaken_iff {a f w s y} : QlTaken a f w s y ↔ Gives (qlTaken a f) w s y := by
  unfold QlTaken qlTaken; exact step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => unpackS_iff h) fun _ _ => behind_iff (fun _ => flagL_iff) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => newD_iff h) fun _ _ => gives_if (step_iff (fun _ h => called_iff h) fun _ _ => gives_pure) (step_iff (fun _ h => called_iff h) fun _ _ => gives_pure)
/-- The body of the try (:871-889); none for its `return` -/
def qlHears (a : ProLoopBy) (f : V) : L (Option V) := do let _ ← whenL (decide (f ≠ .none)) (do let _ ← qlTaken a f; return ()); let c ← askB a.self "is_closed" [] []; if c = true then return none else do let p ← rd a.self "_proactor"; let r ← me p "accept" [a.sock] []; return some r
def QlHears (a : ProLoopBy) (f : V) (w : World) (s : S) (y : R (Option V)) : Prop := Behind (WhenL (decide (f ≠ .none)) (fun s z' => Behind (QlTaken a f w s) z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => Behind (AskB a.self "is_closed" [] [] w s) y fun c s => (c = true → y = (.ok (none), s)) ∧ (¬c = true → ReadP a.self "_proactor" w s y fun p s => MethK p "accept" [a.sock] [] w s y fun r s => y = (.ok (some r), s))
theorem qlHears_iff {a f w s y} : QlHears a f w s y ↔ Gives (qlHears a f) w s y := by
  unfold QlHears qlHears; exact behind_iff (fun _ => whenL_iff fun _ _ => behind_iff (fun _ => qlTaken_iff) fun _ _ => gives_pure) fun _ _ => behind_iff (fun _ => askB_iff) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)
/-- An OSError (:890-900) -/
def qlFailed (a : ProLoopBy) (e : X) : L V := do let i ← me a.sock "fileno" [] (handling e); let b ← lift (neNum i (-1)); let b ← lift (truthM b); if b = true then do let h ← rd a.self "call_exception_handler"; let t ← fn "trsock.TransportSocket" [a.sock] (handling e); let d ← lift (newM 0 (.dict (V.list [V.list [st "message", st "Accept failed on a socket"], V.list [st "exception", excObj e], V.list [st "socket", t]]))); let _ ← app h [d] (handling e); let _ ← me a.sock "close" [] (handling e); return .none else do let d ← flagL a.self "_debug"; let _ ← whenL d (do let _ ← fn "logger.debug" [st "Accept failed on socket %r",a.sock] ((cs "exc_info",.bool true)::handling e); return ()); return .none
def QlFailed (a : ProLoopBy) (e : X) (w : World) (s : S) (y : R V) : Prop := MethK a.sock "fileno" [] (handling e) w s y fun i s => NeNum i (-1) w s y fun b s => Truth b w s y fun b s => (b = true → ReadP a.self "call_exception_handler" w s y fun h s => On (w.ask "trsock.TransportSocket" [a.sock] s (handling e)) y fun t s => NewD (.dict (V.list [V.list [st "message", st "Accept failed on a socket"], V.list [st "exception", excObj e], V.list [st "socket", t]])) s y fun d s => Called h [d] (handling e) w s y fun _ s => MethK a.sock "close" [] (handling e) w s y fun _ s => y = (.ok (.none), s)) ∧ (¬b = true → Behind (FlagL a.self "_debug" w s) y fun d s => Behind (WhenL d (fun s z' => On (w.ask "logger.debug" [st "Accept failed on socket %r",a.sock] s ((cs "exc_info",.bool true)::handling e)) z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => y = (.ok (.none), s))
theorem qlFailed_iff {a e w s y} : QlFailed a e w s y ↔ Gives (qlFailed a e) w s y := by
  unfold QlFailed qlFailed; exact step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => neNum_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => newD_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (behind_iff (fun _ => flagL_iff) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) fun _ _ => gives_pure)
/-- loop(f=None), the function that _start_serving() makes (:869-905) -/
def qlLoop (a : ProLoopBy) (q : Option V) : L V := do let f := dflt q .none; match ← tryL (α := (Option V)) (qlHears a f >>= fun r => return r) ["OSError", "CancelledError"] with | .inl e => (do if e.is "OSError" = true then qlFailed a e else do let _ ← me a.sock "close" [] (handling e); return .none) | .inr r => (optL r (fun f => (do let d ← rd a.self "_accept_futures"; let i ← me a.sock "fileno" [] []; let _ ← lift (itemSet d i f); let _ ← me f "add_done_callback" [serveF a] []; return .none)) (return .none))
def QlLoop (a : ProLoopBy) (q : Option V) (w : World) (s : S) (y : R V) : Prop := ∀ f, Arg q .none f → Caught (fun z' : R (Option V) => Behind (QlHears a f w s) z' fun r s => z' = (.ok (r), s)) ["OSError", "CancelledError"] y (fun e s => (e.is "OSError" = true → QlFailed a e w s y) ∧ (¬(e.is "OSError" = true) → MethK a.sock "close" [] (handling e) w s y fun _ s => y = (.ok (.none), s))) (fun r s => (∀ f, r = some f → ReadP a.self "_accept_futures" w s y fun d s => MethK a.sock "fileno" [] [] w s y fun i s => ItemSet d i f w s y fun s => MethK f "add_done_callback" [serveF a] [] w s y fun _ s => y = (.ok (.none), s)) ∧ (r = none → y = (.ok (.none), s)))
theorem qlLoop_iff {a q w s y} : QlLoop a q w s y ↔ Gives (qlLoop a q) w s y := by
  unfold QlLoop qlLoop; exact (one_iff fun _ => arg_iff).trans (caught_iff (fun _ => behind_iff (fun _ => qlHears_iff) fun _ _ => gives_pure) (fun _ _ => gives_if (qlFailed_iff) (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)) (fun _ _ => optL_iff (fun _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => itemSet_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (gives_pure)))
/-- _stop_accept_futures() (:913-916) -/
def qlStopAll (o : V) : L V := do let d ← rd o "_accept_futures"; let l ← me d "values" [] []; let _ ← forL l () fun _ f => (do let _ ← me f "cancel" [] []; return () : L Unit); let d ← rd o "_accept_futures"; let _ ← me d "clear" [] []; return .none
def QlStopAll (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_accept_futures" w s y fun d s => MethK d "values" [] [] w s y fun l s => For l () (fun _ f s z' => MethK f "cancel" [] [] w s z' fun _ s => z' = (.ok (()), s)) w s y fun _ s => ReadP o "_accept_futures" w s y fun d s => MethK d "clear" [] [] w s y fun _ s => y = (.ok (.none), s)
theorem qlStopAll_iff {o w s y} : QlStopAll o w s y ↔ Gives (qlStopAll o) w s y := by
  unfold QlStopAll qlStopAll; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => for_iff (fun _ _ _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- _stop_serving(sock) (:918-923) -/
def qlStop (a : V × V) : L V := do let d ← rd a.1 "_accept_futures"; let g ← rd d "pop"; let i ← me a.2 "fileno" [] []; let f ← app g [i,.none] []; let b ← lift (truthM f); let _ ← whenL b (do let _ ← me f "cancel" [] []; return ()); let p ← rd a.1 "_proactor"; let _ ← me p "_stop_serving" [a.2] []; let _ ← me a.2 "close" [] []; return .none
def QlStop (a : V × V) (w : World) (s : S) (y : R V) : Prop := ReadP a.1 "_accept_futures" w s y fun d s => ReadP d "pop" w s y fun g s => MethK a.2 "fileno" [] [] w s y fun i s => Called g [i,.none] [] w s y fun f s => Truth f w s y fun b s => Behind (WhenL b (fun s z' => MethK f "cancel" [] [] w s z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => ReadP a.1 "_proactor" w s y fun p s => MethK p "_stop_serving" [a.2] [] w s y fun _ s => MethK a.2 "close" [] [] w s y fun _ s => y = (.ok (.none), s)
theorem qlStop_iff {a w s y} : QlStop a w s y ↔ Gives (qlStop a) w s y := by
  unfold QlStop qlStop; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

