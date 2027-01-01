import PyLean.TextLibs.Aio.SelTrans

/-! Lib/asyncio/selector_events.py, CPython 3.15.2: the transports that the event loop makes (:69-98) and the connections that it accepts (:160-265), with the laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr PyLean.Binary64
open PyLean.TextLibs.Bd (T)

/-- constants.SSL_HANDSHAKE_TIMEOUT, 60.0 -/
def shakeV : V := fltV (F64.ofInt 60)
/-- constants.SSL_SHUTDOWN_TIMEOUT, 30.0 -/
def shutV : V := fltV (F64.ofInt 30)
structure SvSockBy where
  self : V
  sock : V
  protocol : V
  waiter : Option V
  extra : Option V
  server : Option V
  context : Option V
/-- _make_socket_transport(sock, protocol, waiter=None, *, extra=None, server=None, context=None) (:69-73) -/
def svSock (a : SvSockBy) : L V := do let aw := dflt a.waiter .none; let x := dflt a.extra .none; let g := dflt a.server .none; let c := dflt a.context .none; let _ ← me a.self "_ensure_fd_no_transport" [a.sock] []; fn "_SelectorSocketTransport" [a.self,a.sock,a.protocol,aw,x,g] [(cs "context",c)] >>= fun t => return t
def SvSock (a : SvSockBy) (w : World) (s : S) (y : R V) : Prop := ∀ aw, Arg a.waiter .none aw → ∀ x, Arg a.extra .none x → ∀ g, Arg a.server .none g → ∀ c, Arg a.context .none c → MethK a.self "_ensure_fd_no_transport" [a.sock] [] w s y fun _ s => On (w.ask "_SelectorSocketTransport" [a.self,a.sock,a.protocol,aw,x,g] s [(cs "context",c)]) y fun t s => y = (.ok (t), s)
theorem svSock_iff {a w s y} : SvSock a w s y ↔ Gives (svSock a) w s y := by
  unfold SvSock svSock; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure))))
structure SvTlsBy where
  self : V
  sock : V
  protocol : V
  ssl : V
  waiter : Option V
  side : Option V
  host : Option V
  extra : Option V
  server : Option V
  shake : Option V
  shut : Option V
  context : Option V
/-- _make_ssl_transport(rawsock, protocol, sslcontext, waiter=None, *, server_side=False, server_hostname=None, extra=None, server=None, ssl_handshake_timeout=60.0, ssl_shutdown_timeout=30.0, context=None) (:75-92) -/
def svTls (a : SvTlsBy) : L V := do let aw := dflt a.waiter .none; let b := dflt a.side (.bool false); let h := dflt a.host .none; let x := dflt a.extra .none; let g := dflt a.server .none; let i := dflt a.shake shakeV; let j := dflt a.shut shutV; let c := dflt a.context .none; let _ ← me a.self "_ensure_fd_no_transport" [a.sock] []; let p ← fn "sslproto.SSLProtocol" [a.self,a.protocol,a.ssl,aw,b,h] [(cs "ssl_handshake_timeout",i),(cs "ssl_shutdown_timeout",j)]; let _ ← fn "_SelectorSocketTransport" [a.self,a.sock,p] [(cs "extra",x),(cs "server",g),(cs "context",c)]; rd p "_app_transport" >>= fun t => return t
def SvTls (a : SvTlsBy) (w : World) (s : S) (y : R V) : Prop := ∀ aw, Arg a.waiter .none aw → ∀ b, Arg a.side (.bool false) b → ∀ h, Arg a.host .none h → ∀ x, Arg a.extra .none x → ∀ g, Arg a.server .none g → ∀ i, Arg a.shake shakeV i → ∀ j, Arg a.shut shutV j → ∀ c, Arg a.context .none c → MethK a.self "_ensure_fd_no_transport" [a.sock] [] w s y fun _ s => On (w.ask "sslproto.SSLProtocol" [a.self,a.protocol,a.ssl,aw,b,h] s [(cs "ssl_handshake_timeout",i),(cs "ssl_shutdown_timeout",j)]) y fun p s => On (w.ask "_SelectorSocketTransport" [a.self,a.sock,p] s [(cs "extra",x),(cs "server",g),(cs "context",c)]) y fun _ s => ReadP p "_app_transport" w s y fun t s => y = (.ok (t), s)
theorem svTls_iff {a w s y} : SvTls a w s y ↔ Gives (svTls a) w s y := by
  unfold SvTls svTls; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure))))))))
structure SvGramBy where
  self : V
  sock : V
  protocol : V
  address : Option V
  waiter : Option V
  extra : Option V
/-- _make_datagram_transport(sock, protocol, address=None, waiter=None, extra=None) (:94-98) -/
def svGram (a : SvGramBy) : L V := do let t := dflt a.address .none; let aw := dflt a.waiter .none; let x := dflt a.extra .none; let _ ← me a.self "_ensure_fd_no_transport" [a.sock] []; fn "_SelectorDatagramTransport" [a.self,a.sock,a.protocol,t,aw,x] [] >>= fun r => return r
def SvGram (a : SvGramBy) (w : World) (s : S) (y : R V) : Prop := ∀ t, Arg a.address .none t → ∀ aw, Arg a.waiter .none aw → ∀ x, Arg a.extra .none x → MethK a.self "_ensure_fd_no_transport" [a.sock] [] w s y fun _ s => On (w.ask "_SelectorDatagramTransport" [a.self,a.sock,a.protocol,t,aw,x] s []) y fun r s => y = (.ok (r), s)
theorem svGram_iff {a w s y} : SvGram a w s y ↔ Gives (svGram a) w s y := by
  unfold SvGram svGram; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure)))
structure SvBy where
  self : V
  factory : V
  sock : V
  ssl : Option V
  server : Option V
  backlog : Option V
  shake : Option V
  shut : Option V
  context : Option V
/-- _start_serving(protocol_factory, sock, sslcontext=None, server=None, backlog=100, ssl_handshake_timeout=60.0, ssl_shutdown_timeout=30.0, context=None) (:160-166) -/
def svHear (a : SvBy) : L V := do let z := dflt a.ssl .none; let g := dflt a.server .none; let n := dflt a.backlog (.int 100); let i := dflt a.shake shakeV; let j := dflt a.shut shutV; let c := dflt a.context .none; let r ← rd a.self "_add_reader"; let k ← me a.sock "fileno" [] []; let f ← rd a.self "_accept_connection"; let _ ← app r [k,f,a.factory,a.sock,z,g,n,i,j,c] []; return .none
def SvHear (a : SvBy) (w : World) (s : S) (y : R V) : Prop := ∀ z, Arg a.ssl .none z → ∀ g, Arg a.server .none g → ∀ n, Arg a.backlog (.int 100) n → ∀ i, Arg a.shake shakeV i → ∀ j, Arg a.shut shutV j → ∀ c, Arg a.context .none c → ReadP a.self "_add_reader" w s y fun r s => MethK a.sock "fileno" [] [] w s y fun k s => ReadP a.self "_accept_connection" w s y fun f s => Called r [k,f,a.factory,a.sock,z,g,n,i,j,c] [] w s y fun _ s => y = (.ok (.none), s)
theorem svHear_iff {a w s y} : SvHear a w s y ↔ Gives (svHear a) w s y := by
  unfold SvHear svHear; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure))))))
/-- The arguments of _accept_connection() and _start_serving() behind self, with the defaults in their places -/
structure SvAll where
  self : V
  factory : V
  sock : V
  ssl : V
  server : V
  backlog : V
  shake : V
  shut : V
  context : V
/-- A connection is taken (:179-183). -/
def svTake (a : SvAll) : L (V × V) := do let p ← me a.sock "accept" [] []; let l ← lift (unpackS 2 p); let d ← flagL a.self "_debug"; let _ ← whenL d (do let _ ← fn "logger.debug" [st "%r got a new connection from %r: %r",a.server,nthV l 1,nthV l 0] []; return ()); let _ ← me (nthV l 0) "setblocking" [.bool false] []; return (nthV l 0, nthV l 1)
def SvTake (a : SvAll) (w : World) (s : S) (y : R (V × V)) : Prop := MethK a.sock "accept" [] [] w s y fun p s => UnpackS 2 p w s y fun l s => Behind (FlagL a.self "_debug" w s) y fun d s => Behind (WhenL d (fun s z' => On (w.ask "logger.debug" [st "%r got a new connection from %r: %r",a.server,nthV l 1,nthV l 0] s []) z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => MethK (nthV l 0) "setblocking" [.bool false] [] w s y fun _ s => y = (.ok ((nthV l 0, nthV l 1)), s)
theorem svTake_iff {a w s y} : SvTake a w s y ↔ Gives (svTake a) w s y := by
  unfold SvTake svTake; exact step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => unpackS_iff h) fun _ _ => behind_iff (fun _ => flagL_iff) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- There are no descriptors or no memory (:198-208): the handler of the loop is told, the reader goes, and _start_serving() is called again after 1 second (constants.ACCEPT_RETRY_DELAY). -/
def svFull (a : SvAll) (e : X) : L Unit := do let f ← rd a.self "call_exception_handler"; let t ← fn "trsock.TransportSocket" [a.sock] (handling e); let d ← lift (newM 0 (.dict (V.list [V.list [st "message", st "socket.accept() out of system resource"], V.list [st "exception", excObj e], V.list [st "socket", t]]))); let _ ← app f [d] (handling e); let r ← rd a.self "_remove_reader"; let i ← me a.sock "fileno" [] (handling e); let _ ← app r [i] (handling e); let c ← rd a.self "call_later"; let g ← rd a.self "_start_serving"; let _ ← app c [.int 1,g,a.factory,a.sock,a.ssl,a.server,a.backlog,a.shake,a.shut,a.context] (handling e); return ()
def SvFull (a : SvAll) (e : X) (w : World) (s : S) (y : R Unit) : Prop := ReadP a.self "call_exception_handler" w s y fun f s => On (w.ask "trsock.TransportSocket" [a.sock] s (handling e)) y fun t s => NewD (.dict (V.list [V.list [st "message", st "socket.accept() out of system resource"], V.list [st "exception", excObj e], V.list [st "socket", t]])) s y fun d s => Called f [d] (handling e) w s y fun _ s => ReadP a.self "_remove_reader" w s y fun r s => MethK a.sock "fileno" [] (handling e) w s y fun i s => Called r [i] (handling e) w s y fun _ s => ReadP a.self "call_later" w s y fun c s => ReadP a.self "_start_serving" w s y fun g s => Called c [.int 1,g,a.factory,a.sock,a.ssl,a.server,a.backlog,a.shake,a.shut,a.context] (handling e) w s y fun _ s => y = (.ok (()), s)
theorem svFull_iff {a e w s y} : SvFull a e w s y ↔ Gives (svFull a e) w s y := by
  unfold SvFull svFull; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => newD_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure
/-- Is the number one of errno.EMFILE, errno.ENFILE, errno.ENOBUFS and errno.ENOMEM, as they are on Linux? -/
def fullErr (i : Int) : Bool := decide (i ∈ [24, 23, 105, 12])
/-- `context.copy() if context is not None else None` -/
def svCopy (c : V) : L V := do if c = .none then return .none else me c "copy" [] [] >>= fun r => return r
def SvCopy (c : V) (w : World) (s : S) (y : R V) : Prop := (c = .none → y = (.ok (.none), s)) ∧ (¬c = .none → MethK c "copy" [] [] w s y fun r s => y = (.ok (r), s))
theorem svCopy_iff {c w s y} : SvCopy c w s y ↔ Gives (svCopy c) w s y := by
  unfold SvCopy svCopy; exact gives_if (gives_pure) (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)
/-- The connection p gets a task of its own (:212-217); each has a copy of the context. The dict of this connection is counted where it is first seen, at the call; it is new each time. -/
def svTask (a : SvAll) (p : V × V) : L Unit := do let c ← svCopy a.context; let f ← rd a.self "_accept_connection2"; let x ← lift (newM 0 (.dict (V.list [V.list [st "peername", p.2]]))); let r ← app f [a.factory,p.1,x,a.ssl,a.server,a.shake,a.shut] [(cs "context",c)]; let _ ← me a.self "create_task" [r] [(cs "context",c)]; return ()
def SvTask (a : SvAll) (p : V × V) (w : World) (s : S) (y : R Unit) : Prop := Behind (SvCopy a.context w s) y fun c s => ReadP a.self "_accept_connection2" w s y fun f s => NewD (.dict (V.list [V.list [st "peername", p.2]])) s y fun x s => Called f [a.factory,p.1,x,a.ssl,a.server,a.shake,a.shut] [(cs "context",c)] w s y fun r s => MethK a.self "create_task" [r] [(cs "context",c)] w s y fun _ s => y = (.ok (()), s)
theorem svTask_iff {a p w s y} : SvTask a p w s y ↔ Gives (svTask a p) w s y := by
  unfold SvTask svTask; exact behind_iff (fun _ => svCopy_iff) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => newD_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- One turn of the loop; n turns are left. -/
def svTurn (a : SvAll) (n : Nat) : L (Nat ⊕ V) := do if n = 0 then return .inr .none else do match ← tryL (α := (V × V)) (svTake a >>= fun p => return p) ["BaseException"] with | .inl e => (do if e.is "ConnectionAbortedError" = true then return .inl (n - 1) else do if blocksX e = true then return .inr .none else do if e.is "OSError" = true then do let i ← fn "errno" [excObj e] (handling e); if (numOf i).any fullErr = true then do let _ ← svFull a e; return .inl (n - 1) else fail e else fail e) | .inr p => (do let _ ← svTask a p; return .inl (n - 1))
def SvTurn (a : SvAll) (w : World) (n : Nat) (s : S) (y : R (Nat ⊕ V)) : Prop := (n = 0 → y = (.ok (.inr .none), s)) ∧ (¬n = 0 → Caught (fun z' : R (V × V) => Behind (SvTake a w s) z' fun p s => z' = (.ok (p), s)) ["BaseException"] y (fun e s => (e.is "ConnectionAbortedError" = true → y = (.ok (.inl (n - 1)), s)) ∧ (¬(e.is "ConnectionAbortedError" = true) → (blocksX e = true → y = (.ok (.inr .none), s)) ∧ (¬(blocksX e = true) → (e.is "OSError" = true → On (w.ask "errno" [excObj e] s (handling e)) y fun i s => ((numOf i).any fullErr = true → Behind (SvFull a e w s) y fun _ s => y = (.ok (.inl (n - 1)), s)) ∧ (¬((numOf i).any fullErr = true) → y = (.error e, s))) ∧ (¬(e.is "OSError" = true) → y = (.error e, s))))) (fun p s => Behind (SvTask a p w s) y fun _ s => y = (.ok (.inl (n - 1)), s)))
theorem svTurn_iff {a w n s y} : SvTurn a w n s y ↔ Gives (svTurn a n) w s y := by
  unfold SvTurn svTurn; exact gives_if (gives_pure) (caught_iff (fun _ => behind_iff (fun _ => svTake_iff) fun _ _ => gives_pure) (fun _ _ => gives_if (gives_pure) (gives_if (gives_pure) (gives_if (step_iff (fun _ h => on_iff h) fun _ _ => gives_if (behind_iff (fun _ => svFull_iff) fun _ _ => gives_pure) (gives_raise)) (gives_raise)))) (fun _ _ => behind_iff (fun _ => svTask_iff) fun _ _ => gives_pure))
/-- _accept_connection(protocol_factory, sock, sslcontext=None, server=None, backlog=100, ssl_handshake_timeout=60.0, ssl_shutdown_timeout=30.0, context=None) (:168-217): `for _ in range(backlog + 1)` -/
def svAccept (a : SvBy) : L V := do let z := dflt a.ssl .none; let g := dflt a.server .none; let n := dflt a.backlog (.int 100); let i := dflt a.shake shakeV; let j := dflt a.shut shutV; let c := dflt a.context .none; let m ← lift (plusM "+" n (.int 1)); let m ← lift (indexO m); loop (svTurn (⟨a.self, a.factory, a.sock, z, g, n, i, j, c⟩ : SvAll)) m.toNat >>= fun r => return r
def SvAccept (a : SvBy) (w : World) (s : S) (y : R V) : Prop := ∀ z, Arg a.ssl .none z → ∀ g, Arg a.server .none g → ∀ n, Arg a.backlog (.int 100) n → ∀ i, Arg a.shake shakeV i → ∀ j, Arg a.shut shutV j → ∀ c, Arg a.context .none c → PlusAt "+" n (.int 1) w s y fun m s => IndexO m w s y fun m s => Behind (Runs (SvTurn (⟨a.self, a.factory, a.sock, z, g, n, i, j, c⟩ : SvAll) w) m.toNat s) y fun r s => y = (.ok (r), s)
theorem svAccept_iff {a w s y} : SvAccept a w s y ↔ Gives (svAccept a) w s y := by
  unfold SvAccept svAccept; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (step_iff (fun _ h => plusAt_iff h) fun _ _ => step_iff (fun _ h => indexO_iff h) fun _ _ => behind_iff (fun _ => gives_loop (At := SvTurn _ w) (step := svTurn _) fun _ _ _ => svTurn_iff) fun _ _ => gives_pure))))))
structure SvTwoBy where
  self : V
  factory : V
  conn : V
  extra : V
  ssl : Option V
  server : Option V
  shake : Option V
  shut : Option V
  context : Option V
/-- The exception e of a connection (:249-265): p is the protocol and t the transport, or None. -/
def svTell (o p t : V) (e : X) : L V := do if exitsX e = true then fail e else do let d ← flagL o "_debug"; if d = true then do let f ← rd o "call_exception_handler"; let d ← lift (newM 0 (.dict (V.list ([V.list [st "message", st "Error on transport creation for incoming connection"], V.list [st "exception", excObj e]] ++ ((if p = .none then [] else [V.list [st "protocol", p]]) ++ (if t = .none then [] else [V.list [st "transport", t]])))))); let _ ← app f [d] (handling e); return .none else return .none
def SvTell (o p t : V) (e : X) (w : World) (s : S) (y : R V) : Prop := (exitsX e = true → y = (.error e, s)) ∧ (¬(exitsX e = true) → Behind (FlagL o "_debug" w s) y fun d s => (d = true → ReadP o "call_exception_handler" w s y fun f s => NewD (.dict (V.list ([V.list [st "message", st "Error on transport creation for incoming connection"], V.list [st "exception", excObj e]] ++ ((if p = .none then [] else [V.list [st "protocol", p]]) ++ (if t = .none then [] else [V.list [st "transport", t]]))))) s y fun d s => Called f [d] (handling e) w s y fun _ s => y = (.ok (.none), s)) ∧ (¬d = true → y = (.ok (.none), s)))
theorem svTell_iff {o p t e w s y} : SvTell o p t e w s y ↔ Gives (svTell o p t e) w s y := by
  unfold SvTell svTell; exact gives_if (gives_raise) (behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => newD_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure) (gives_pure))
/-- _accept_connection2(protocol_factory, conn, extra, sslcontext=None, server=None, ssl_handshake_timeout=60.0, ssl_shutdown_timeout=30.0, context=None) (:219-265) -/
def svTwo (a : SvTwoBy) : L V := do let z := dflt a.ssl .none; let g := dflt a.server .none; let i := dflt a.shake shakeV; let j := dflt a.shut shutV; let c := dflt a.context .none; match ← tryL (α := V) (app a.factory [] [] >>= fun p => return p) ["BaseException"] with | .inl e => (svTell a.self .none .none e) | .inr p => (do match ← tryL (α := (V × V)) (do let aw ← me a.self "create_future" [] []; let b ← lift (truthM z); if b = true then do let t ← me a.self "_make_ssl_transport" [a.conn,p,z] [(cs "waiter",aw),(cs "server_side",.bool true),(cs "extra",a.extra),(cs "server",g),(cs "ssl_handshake_timeout",i),(cs "ssl_shutdown_timeout",j),(cs "context",c)]; return (aw, t) else do let t ← me a.self "_make_socket_transport" [a.conn,p] [(cs "waiter",aw),(cs "extra",a.extra),(cs "server",g),(cs "context",c)]; return (aw, t)) ["BaseException"] with | .inl e => (svTell a.self p .none e) | .inr q => (do match ← tryL (α := V) (awaitL q.1 >>= fun v => return v) ["BaseException"] with | .inl e => (do match ← tryL (α := V) (me q.2 "close" [] (handling e) >>= fun r => return r) ["BaseException"] with | .inl e' => (svTell a.self p q.2 e') | .inr _v => (svTell a.self p q.2 e)) | .inr _v => (return .none)))
def SvTwo (a : SvTwoBy) (w : World) (s : S) (y : R V) : Prop := ∀ z, Arg a.ssl .none z → ∀ g, Arg a.server .none g → ∀ i, Arg a.shake shakeV i → ∀ j, Arg a.shut shutV j → ∀ c, Arg a.context .none c → Caught (fun z' : R V => Called a.factory [] [] w s z' fun p s => z' = (.ok (p), s)) ["BaseException"] y (fun e s => SvTell a.self .none .none e w s y) (fun p s => Caught (fun z' : R (V × V) => MethK a.self "create_future" [] [] w s z' fun aw s => Truth z w s z' fun b s => (b = true → MethK a.self "_make_ssl_transport" [a.conn,p,z] [(cs "waiter",aw),(cs "server_side",.bool true),(cs "extra",a.extra),(cs "server",g),(cs "ssl_handshake_timeout",i),(cs "ssl_shutdown_timeout",j),(cs "context",c)] w s z' fun t s => z' = (.ok ((aw, t)), s)) ∧ (¬b = true → MethK a.self "_make_socket_transport" [a.conn,p] [(cs "waiter",aw),(cs "extra",a.extra),(cs "server",g),(cs "context",c)] w s z' fun t s => z' = (.ok ((aw, t)), s))) ["BaseException"] y (fun e s => SvTell a.self p .none e w s y) (fun q s => Caught (fun z' : R V => Awaited q.1 w s z' fun v s => z' = (.ok (v), s)) ["BaseException"] y (fun e s => Caught (fun z' : R V => MethK q.2 "close" [] (handling e) w s z' fun r s => z' = (.ok (r), s)) ["BaseException"] y (fun e' s => SvTell a.self p q.2 e' w s y) (fun _v s => SvTell a.self p q.2 e w s y)) (fun _v s => y = (.ok (.none), s))))
theorem svTwo_iff {a w s y} : SvTwo a w s y ↔ Gives (svTwo a) w s y := by
  unfold SvTwo svTwo; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (caught_iff (fun _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure) (fun _ _ => svTell_iff) (fun _ _ => caught_iff (fun _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)) (fun _ _ => svTell_iff) (fun _ _ => caught_iff (fun _ => awaited_iff fun _ _ => gives_pure) (fun _ _ => caught_iff (fun _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (fun _ _ => svTell_iff) (fun _ _ => svTell_iff)) (fun _ _ => gives_pure))))))))
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

