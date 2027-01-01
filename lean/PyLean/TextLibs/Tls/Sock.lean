import PyLean.TextLibs.Tls.Obj

/-! Lib/ssl.py, CPython 3.15.2: SSLSocket (:1012-1484): its making, reading and writing, the handshake and the connection, with the laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-! ### SSLSocket: reading and writing -/
/-- An error with the text t and str(self.__class__) behind it -/
def xsRefuse (x : T → X) (t : String) (o : V) : L V := do let c ← rd o "__class__"; let c ← lift (strA c); fail (x (cs t ++ c))
def XsRefuse (x : T → X) (t : String) (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "__class__" w s y fun c s => StrA c w s y fun c s => y = (.error (x (cs t ++ c)), s)
theorem xsRefuse_iff {x t o w s y} : XsRefuse x t o w s y ↔ Gives (xsRefuse x t o) w s y := by
  unfold XsRefuse xsRefuse; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => strA_iff h) fun _ _ => gives_raise
/-- `if flags != 0: raise ValueError` -/
def xsFlagged (n : String) (o f : V) : L Unit := do let b ← lift (neNum f 0); let b ← lift (truthM b); let _ ← whenL b (do let _ ← xsRefuse valueX ("non-zero flags not allowed in calls to " ++ n ++ "() on ") o; return ()); return ()
def XsFlagged (n : String) (o f : V) (w : World) (s : S) (y : R Unit) : Prop := NeNum f 0 w s y fun b s => Truth b w s y fun b s => Behind (WhenL b (fun s z' => Behind (XsRefuse valueX ("non-zero flags not allowed in calls to " ++ n ++ "() on ") o w s) z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => y = (.ok (()), s)
theorem xsFlagged_iff {n o f w s y} : XsFlagged n o f w s y ↔ Gives (xsFlagged n o f) w s y := by
  unfold XsFlagged xsFlagged; exact step_iff (fun _ h => neNum_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => behind_iff (fun _ => xsRefuse_iff) fun _ _ => gives_pure) fun _ _ => gives_pure
/-- send(data, flags=0) (:1276-1285) -/
def xsSend (a : V × V × Option V) : L V := do let f := dflt a.2.2 (.int 0); let _ ← me a.1 "_checkClosed" [] []; let q ← rd a.1 "_sslobj"; if q = .none then fn "socket.send" [a.1,a.2.1,f] [] >>= fun v => return v else do let _ ← xsFlagged "send" a.1 f; xoWrite (a.1, a.2.1)
def XsSend (a : V × V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ f, Arg a.2.2 (.int 0) f → MethK a.1 "_checkClosed" [] [] w s y fun _ s => ReadP a.1 "_sslobj" w s y fun q s => (q = .none → On (w.ask "socket.send" [a.1,a.2.1,f] s []) y fun v s => y = (.ok (v), s)) ∧ (¬q = .none → Behind (XsFlagged "send" a.1 f w s) y fun _ s => XoWrite (a.1, a.2.1) w s y)
theorem xsSend_iff {a w s y} : XsSend a w s y ↔ Gives (xsSend a) w s y := by
  unfold XsSend xsSend; exact (one_iff fun _ => arg_iff).trans (step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (behind_iff (fun _ => xsFlagged_iff) fun _ _ => xoWrite_iff))
/-- sendto(data, flags_or_addr, addr=None) (:1287-1295) -/
def xsSendTo (a : V × V × V × Option V) : L V := do let t := dflt a.2.2.2 .none; let _ ← me a.1 "_checkClosed" [] []; let q ← rd a.1 "_sslobj"; if q = .none then fn "socket.sendto" (if t = .none then [a.1, a.2.1, a.2.2.1] else [a.1, a.2.1, a.2.2.1, t]) [] >>= fun v => return v else xsRefuse valueX "sendto not allowed on instances of " a.1
def XsSendTo (a : V × V × V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ t, Arg a.2.2.2 .none t → MethK a.1 "_checkClosed" [] [] w s y fun _ s => ReadP a.1 "_sslobj" w s y fun q s => (q = .none → On (w.ask "socket.sendto" (if t = .none then [a.1, a.2.1, a.2.2.1] else [a.1, a.2.1, a.2.2.1, t]) s []) y fun v s => y = (.ok (v), s)) ∧ (¬q = .none → XsRefuse valueX "sendto not allowed on instances of " a.1 w s y)
theorem xsSendTo_iff {a w s y} : XsSendTo a w s y ↔ Gives (xsSendTo a) w s y := by
  unfold XsSendTo xsSendTo; exact (one_iff fun _ => arg_iff).trans (step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (xsRefuse_iff))
/-- sendmsg(), recvmsg() and recvmsg_into() (:1297-1301, :1386-1392), which look at no argument -/
def xsNever (n : String) (o : V) : L V := xsRefuse (fun t => builtinX "NotImplementedError" ["RuntimeError"] t) (n ++ " not allowed on instances of ") o
def XsNever (n : String) (o : V) (w : World) (s : S) (y : R V) : Prop := XsRefuse (fun t => builtinX "NotImplementedError" ["RuntimeError"] t) (n ++ " not allowed on instances of ") o w s y
theorem xsNever_iff {n o w s y} : XsNever n o w s y ↔ Gives (xsNever n o) w s y := by
  unfold XsNever xsNever; exact xsRefuse_iff
/-- recv(buflen=1024, flags=0) (:1340-1349) -/
def xsRecv (a : V × Option V × Option V) : L V := do let n := dflt a.2.1 (.int 1024); let f := dflt a.2.2 (.int 0); let _ ← me a.1 "_checkClosed" [] []; let q ← rd a.1 "_sslobj"; if q = .none then fn "socket.recv" [a.1,n,f] [] >>= fun v => return v else do let _ ← xsFlagged "recv" a.1 f; me a.1 "read" [n] [] >>= fun v => return v
def XsRecv (a : V × Option V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ n, Arg a.2.1 (.int 1024) n → ∀ f, Arg a.2.2 (.int 0) f → MethK a.1 "_checkClosed" [] [] w s y fun _ s => ReadP a.1 "_sslobj" w s y fun q s => (q = .none → On (w.ask "socket.recv" [a.1,n,f] s []) y fun v s => y = (.ok (v), s)) ∧ (¬q = .none → Behind (XsFlagged "recv" a.1 f w s) y fun _ s => MethK a.1 "read" [n] [] w s y fun v s => y = (.ok (v), s))
theorem xsRecv_iff {a w s y} : XsRecv a w s y ↔ Gives (xsRecv a) w s y := by
  unfold XsRecv xsRecv; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (behind_iff (fun _ => xsFlagged_iff) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)))
/-- recvfrom(buflen=1024, flags=0) (:1370-1376) -/
def xsRecvFrom (a : V × Option V × Option V) : L V := do let n := dflt a.2.1 (.int 1024); let f := dflt a.2.2 (.int 0); let _ ← me a.1 "_checkClosed" [] []; let q ← rd a.1 "_sslobj"; if q = .none then fn "socket.recvfrom" [a.1,n,f] [] >>= fun v => return v else xsRefuse valueX "recvfrom not allowed on instances of " a.1
def XsRecvFrom (a : V × Option V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ n, Arg a.2.1 (.int 1024) n → ∀ f, Arg a.2.2 (.int 0) f → MethK a.1 "_checkClosed" [] [] w s y fun _ s => ReadP a.1 "_sslobj" w s y fun q s => (q = .none → On (w.ask "socket.recvfrom" [a.1,n,f] s []) y fun v s => y = (.ok (v), s)) ∧ (¬q = .none → XsRefuse valueX "recvfrom not allowed on instances of " a.1 w s y)
theorem xsRecvFrom_iff {a w s y} : XsRecvFrom a w s y ↔ Gives (xsRecvFrom a) w s y := by
  unfold XsRecvFrom xsRecvFrom; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (xsRefuse_iff)))
/-- recvfrom_into(buffer, nbytes=None, flags=0) (:1378-1384) -/
def xsRecvFromInto (a : V × V × Option V × Option V) : L V := do let n := dflt a.2.2.1 .none; let f := dflt a.2.2.2 (.int 0); let _ ← me a.1 "_checkClosed" [] []; let q ← rd a.1 "_sslobj"; if q = .none then fn "socket.recvfrom_into" [a.1,a.2.1,n,f] [] >>= fun v => return v else xsRefuse valueX "recvfrom_into not allowed on instances of " a.1
def XsRecvFromInto (a : V × V × Option V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ n, Arg a.2.2.1 .none n → ∀ f, Arg a.2.2.2 (.int 0) f → MethK a.1 "_checkClosed" [] [] w s y fun _ s => ReadP a.1 "_sslobj" w s y fun q s => (q = .none → On (w.ask "socket.recvfrom_into" [a.1,a.2.1,n,f] s []) y fun v s => y = (.ok (v), s)) ∧ (¬q = .none → XsRefuse valueX "recvfrom_into not allowed on instances of " a.1 w s y)
theorem xsRecvFromInto_iff {a w s y} : XsRecvFromInto a w s y ↔ Gives (xsRecvFromInto a) w s y := by
  unfold XsRecvFromInto xsRecvFromInto; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (xsRefuse_iff)))
/-! ### SSLSocket: the handshake and the connection -/
/-- The body of the try of do_handshake() (:1431-1434); t is the timeout and b is block. -/
def xsTry (o b t : V) : L V := do let z ← lift (eqZ t zeroF); let z ← lift (truthM z); let _ ← whenL z (do let k ← lift (truthM b); whenL k (do let _ ← me o "settimeout" [.none] []; return ())); xoShake o
def XsTry (o b t : V) (w : World) (s : S) (y : R V) : Prop := EqZ w y t zeroF s fun z s => Truth z w s y fun z s => Behind (WhenL z (fun s z' => Truth b w s z' fun k s => WhenL k (fun s z' => MethK o "settimeout" [.none] [] w s z' fun _ s => z' = (.ok (()), s)) s z') s) y fun _ s => XoShake o w s y
theorem xsTry_iff {o b t w s y} : XsTry o b t w s y ↔ Gives (xsTry o b t) w s y := by
  unfold XsTry xsTry; exact step_iff (fun _ h => eqZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => whenL_iff fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) fun _ _ => xoShake_iff
/-- do_handshake(block=False) (:1427-1436) -/
def xsShake (a : V × Option V) : L V := do let b := dflt a.2 (.bool false); let _ ← me a.1 "_check_connected" [] []; let t ← me a.1 "gettimeout" [] []; match ← tryL (α := V) (xsTry a.1 b t >>= fun r => return r) ["BaseException"] with | .inl e => (do let _ ← me a.1 "settimeout" [t] (handling e); fail e) | .inr _v => (do let _ ← me a.1 "settimeout" [t] []; return .none)
def XsShake (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ b, Arg a.2 (.bool false) b → MethK a.1 "_check_connected" [] [] w s y fun _ s => MethK a.1 "gettimeout" [] [] w s y fun t s => Caught (fun z' : R V => Behind (XsTry a.1 b t w s) z' fun r s => z' = (.ok (r), s)) ["BaseException"] y (fun e s => MethK a.1 "settimeout" [t] (handling e) w s y fun _ s => y = (.error e, s)) (fun _v s => MethK a.1 "settimeout" [t] [] w s y fun _ s => y = (.ok (.none), s))
theorem xsShake_iff {a w s y} : XsShake a w s y ↔ Gives (xsShake a) w s y := by
  unfold XsShake xsShake; exact (one_iff fun _ => arg_iff).trans (step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => caught_iff (fun _ => behind_iff (fun _ => xsTry_iff) fun _ _ => gives_pure) (fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_raise) (fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure))
/-- `if not rc: ...; return rc` (:1455-1459) -/
def xsDone (o rc : V) : L V := do let b ← lift (truthM rc); let _ ← whenL (!b) (do let _ ← sets o "_connected" (.bool true); let h ← flagL o "do_handshake_on_connect"; whenL h (do let _ ← me o "do_handshake" [] []; return ())); return rc
def XsDone (o rc : V) (w : World) (s : S) (y : R V) : Prop := Truth rc w s y fun b s => Behind (WhenL (!b) (fun s z' => Put o "_connected" (.bool true) w s z' fun s => Behind (FlagL o "do_handshake_on_connect" w s) z' fun h s => WhenL h (fun s z' => MethK o "do_handshake" [] [] w s z' fun _ s => z' = (.ok (()), s)) s z') s) y fun _ s => y = (.ok (rc), s)
theorem xsDone_iff {o rc w s y} : XsDone o rc w s y ↔ Gives (xsDone o rc) w s y := by
  unfold XsDone xsDone; exact step_iff (fun _ h => truth_iff h) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => behind_iff (fun _ => flagL_iff) fun _ _ => whenL_iff fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) fun _ _ => gives_pure
/-- The body of the try of _real_connect() (:1450-1459) -/
def xsDial (o t : V) (ex : Bool) : L V := do if ex = true then do let rc ← fn "socket.connect_ex" [o,t] []; xsDone o rc else do let _ ← fn "socket.connect" [o,t] []; xsDone o .none
def XsDial (o t : V) (ex : Bool) (w : World) (s : S) (y : R V) : Prop := (ex = true → On (w.ask "socket.connect_ex" [o,t] s []) y fun rc s => XsDone o rc w s y) ∧ (¬ex = true → On (w.ask "socket.connect" [o,t] s []) y fun _ s => XsDone o .none w s y)
theorem xsDial_iff {o t ex w s y} : XsDial o t ex w s y ↔ Gives (xsDial o t ex) w s y := by
  unfold XsDial xsDial; exact gives_if (step_iff (fun _ h => on_iff h) fun _ _ => xsDone_iff) (step_iff (fun _ h => on_iff h) fun _ _ => xsDone_iff)
/-- `self._connected or self._sslobj is not None` -/
def xsBusy (o : V) : L Bool := do let c ← flagL o "_connected"; if c = true then return true else do let q ← rd o "_sslobj"; return decide (q ≠ .none)
def XsBusy (o : V) (w : World) (s : S) (y : R Bool) : Prop := Behind (FlagL o "_connected" w s) y fun c s => (c = true → y = (.ok (true), s)) ∧ (¬c = true → ReadP o "_sslobj" w s y fun q s => y = (.ok (decide (q ≠ .none)), s))
theorem xsBusy_iff {o w s y} : XsBusy o w s y ↔ Gives (xsBusy o) w s y := by
  unfold XsBusy xsBusy; exact behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure)
structure TlsDialBy where
  self : V
  addr : V
  ex : V
/-- _real_connect(addr, connect_ex) (:1438-1462) -/
def xsReal (a : TlsDialBy) : L V := do let b ← flagL a.self "server_side"; if b = true then fail (valueE "can't connect in server-side mode") else do let b ← xsBusy a.self; if b = true then fail (valueE "attempt to connect already-connected SSLSocket!") else do let c ← rd a.self "context"; let f ← rd c "_wrap_socket"; let h ← rd a.self "server_hostname"; let s' ← rd a.self "_session"; let q ← app f [a.self,.bool false,h] [(cs "owner",a.self),(cs "session",s')]; let _ ← sets a.self "_sslobj" q; match ← tryL (α := V) (do let x ← lift (truthM a.ex); xsDial a.self a.addr x >>= fun r => return r) ["OSError", "ValueError"] with | .inl e => (do let _ ← sets a.self "_sslobj" .none; fail e) | .inr r => (return r)
def XsReal (a : TlsDialBy) (w : World) (s : S) (y : R V) : Prop := Behind (FlagL a.self "server_side" w s) y fun b s => (b = true → y = (.error (valueE "can't connect in server-side mode"), s)) ∧ (¬b = true → Behind (XsBusy a.self w s) y fun b s => (b = true → y = (.error (valueE "attempt to connect already-connected SSLSocket!"), s)) ∧ (¬b = true → ReadP a.self "context" w s y fun c s => ReadP c "_wrap_socket" w s y fun f s => ReadP a.self "server_hostname" w s y fun h s => ReadP a.self "_session" w s y fun s' s => Called f [a.self,.bool false,h] [(cs "owner",a.self),(cs "session",s')] w s y fun q s => Put a.self "_sslobj" q w s y fun s => Caught (fun z' : R V => Truth a.ex w s z' fun x s => Behind (XsDial a.self a.addr x w s) z' fun r s => z' = (.ok (r), s)) ["OSError", "ValueError"] y (fun e s => Put a.self "_sslobj" .none w s y fun s => y = (.error e, s)) (fun r s => y = (.ok (r), s))))
theorem xsReal_iff {a w s y} : XsReal a w s y ↔ Gives (xsReal a) w s y := by
  unfold XsReal xsReal; exact behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (gives_raise) (behind_iff (fun _ => xsBusy_iff) fun _ _ => gives_if (gives_raise) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => caught_iff (fun _ => step_iff (fun _ h => truth_iff h) fun _ _ => behind_iff (fun _ => xsDial_iff) fun _ _ => gives_pure) (fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_raise) (fun _ _ => gives_pure)))
/-- connect(addr) (:1464-1467) -/
def xsConnect (a : V × V) : L V := do let _ ← me a.1 "_real_connect" [a.2,.bool false] []; return .none
def XsConnect (a : V × V) (w : World) (s : S) (y : R V) : Prop := MethK a.1 "_real_connect" [a.2,.bool false] [] w s y fun _ s => y = (.ok (.none), s)
theorem xsConnect_iff {a w s y} : XsConnect a w s y ↔ Gives (xsConnect a) w s y := by
  unfold XsConnect xsConnect; exact step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- connect_ex(addr) (:1469-1472) -/
def xsConnectEx (a : V × V) : L V := me a.1 "_real_connect" [a.2,.bool true] [] >>= fun v => return v
def XsConnectEx (a : V × V) (w : World) (s : S) (y : R V) : Prop := MethK a.1 "_real_connect" [a.2,.bool true] [] w s y fun v s => y = (.ok (v), s)
theorem xsConnectEx_iff {a w s y} : XsConnectEx a w s y ↔ Gives (xsConnectEx a) w s y := by
  unfold XsConnectEx xsConnectEx; exact step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- accept() (:1474-1484) -/
def xsAccept (o : V) : L V := do let p ← fn "socket.accept" [o] []; let l ← lift (unpackS 2 p); let c ← rd o "context"; let f ← rd c "wrap_socket"; let h ← rd o "do_handshake_on_connect"; let e ← rd o "suppress_ragged_eofs"; let s' ← app f [nthV l 0] [(cs "do_handshake_on_connect",h),(cs "suppress_ragged_eofs",e),(cs "server_side",.bool true)]; return V.list [s', nthV l 1]
def XsAccept (o : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "socket.accept" [o] s []) y fun p s => UnpackS 2 p w s y fun l s => ReadP o "context" w s y fun c s => ReadP c "wrap_socket" w s y fun f s => ReadP o "do_handshake_on_connect" w s y fun h s => ReadP o "suppress_ragged_eofs" w s y fun e s => Called f [nthV l 0] [(cs "do_handshake_on_connect",h),(cs "suppress_ragged_eofs",e),(cs "server_side",.bool true)] w s y fun s' s => y = (.ok (V.list [s', nthV l 1]), s)
theorem xsAccept_iff {o w s y} : XsAccept o w s y ↔ Gives (xsAccept o) w s y := by
  unfold XsAccept xsAccept; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => unpackS_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure
/-! ### SSLSocket: read(), recv_into(), sendall() and sendfile() -/
/-- An SSLError of the read (:1168-1175); SSL_ERROR_EOF is 8. -/
def xsEnd (o b : V) (e : X) : L V := do let a ← fn "args[0]" [excObj e] (handling e); let z ← lift (eqNum a 8); let z ← lift (truthM z); if z = true then do let r ← flagL o "suppress_ragged_eofs"; if r = true then return if b = .none then bytesV [] else .int 0 else fail e else fail e
def XsEnd (o b : V) (e : X) (w : World) (s : S) (y : R V) : Prop := On (w.ask "args[0]" [excObj e] s (handling e)) y fun a s => EqNum a 8 w s y fun z s => Truth z w s y fun z s => (z = true → Behind (FlagL o "suppress_ragged_eofs" w s) y fun r s => (r = true → y = (.ok (if b = .none then bytesV [] else .int 0), s)) ∧ (¬r = true → y = (.error e, s))) ∧ (¬z = true → y = (.error e, s))
theorem xsEnd_iff {o b e w s y} : XsEnd o b e w s y ↔ Gives (xsEnd o b e) w s y := by
  unfold XsEnd xsEnd; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => eqNum_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (gives_pure) (gives_raise)) (gives_raise)
/-- read(len=1024, buffer=None) (:1156-1175) -/
def xsRead (a : V × Option V × Option V) : L V := do let n := dflt a.2.1 (.int 1024); let b := dflt a.2.2 .none; let _ ← me a.1 "_checkClosed" [] []; let q ← rd a.1 "_sslobj"; if q = .none then fail (valueE "Read on closed or unwrapped SSL socket.") else do match ← tryL (α := V) (xoRead (a.1, some n, some b) >>= fun v => return v) ["SSLError"] with | .inl e => (xsEnd a.1 b e) | .inr v => (return v)
def XsRead (a : V × Option V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ n, Arg a.2.1 (.int 1024) n → ∀ b, Arg a.2.2 .none b → MethK a.1 "_checkClosed" [] [] w s y fun _ s => ReadP a.1 "_sslobj" w s y fun q s => (q = .none → y = (.error (valueE "Read on closed or unwrapped SSL socket."), s)) ∧ (¬q = .none → Caught (fun z' : R V => Behind (XoRead (a.1, some n, some b) w s) z' fun v s => z' = (.ok (v), s)) ["SSLError"] y (fun e s => XsEnd a.1 b e w s y) (fun v s => y = (.ok (v), s)))
theorem xsRead_iff {a w s y} : XsRead a w s y ↔ Gives (xsRead a) w s y := by
  unfold XsRead xsRead; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (gives_raise) (caught_iff (fun _ => behind_iff (fun _ => xoRead_iff) fun _ _ => gives_pure) (fun _ _ => xsEnd_iff) (fun _ _ => gives_pure))))
/-- How many bytes recv_into() asks for (:1353-1361) -/
def xsCount (b n : V) : L V := do if n = .none then do if b = .none then return .int 1024 else do let f ← fn "memoryview" [b] []; let n ← Cs.withV f (fun g => (rd g "nbytes" >>= fun n => return n : L V)); let z ← lift (truthM n); return if z = true then n else .int 1024 else return n
def XsCount (b n : V) (w : World) (s : S) (y : R V) : Prop := (n = .none → (b = .none → y = (.ok (.int 1024), s)) ∧ (¬b = .none → On (w.ask "memoryview" [b] s []) y fun f s => Behind (fun z => Cs.WithV f (fun g s z' => ReadP g "nbytes" w s z' fun n s => z' = (.ok (n), s)) w s z) y fun n s => Truth n w s y fun z s => y = (.ok (if z = true then n else .int 1024), s))) ∧ (¬n = .none → y = (.ok (n), s))
theorem xsCount_iff {b n w s y} : XsCount b n w s y ↔ Gives (xsCount b n) w s y := by
  unfold XsCount xsCount; exact gives_if (gives_if (gives_pure) (step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => Cs.withV_iff fun _ _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_pure)) (gives_pure)
structure TlsIntoBy where
  self : V
  buffer : V
  nbytes : Option V
  flags : Option V
/-- recv_into(buffer, nbytes=None, flags=0) (:1351-1368) -/
def xsInto (a : TlsIntoBy) : L V := do let n := dflt a.nbytes .none; let f := dflt a.flags (.int 0); let _ ← me a.self "_checkClosed" [] []; let n ← xsCount a.buffer n; let q ← rd a.self "_sslobj"; if q = .none then fn "socket.recv_into" [a.self,a.buffer,n,f] [] >>= fun v => return v else do let _ ← xsFlagged "recv_into" a.self f; me a.self "read" [n,a.buffer] [] >>= fun v => return v
def XsInto (a : TlsIntoBy) (w : World) (s : S) (y : R V) : Prop := ∀ n, Arg a.nbytes .none n → ∀ f, Arg a.flags (.int 0) f → MethK a.self "_checkClosed" [] [] w s y fun _ s => Behind (XsCount a.buffer n w s) y fun n s => ReadP a.self "_sslobj" w s y fun q s => (q = .none → On (w.ask "socket.recv_into" [a.self,a.buffer,n,f] s []) y fun v s => y = (.ok (v), s)) ∧ (¬q = .none → Behind (XsFlagged "recv_into" a.self f w s) y fun _ s => MethK a.self "read" [n,a.buffer] [] w s y fun v s => y = (.ok (v), s))
theorem xsInto_iff {a w s y} : XsInto a w s y ↔ Gives (xsInto a) w s y := by
  unfold XsInto xsInto; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (step_iff (fun _ h => methK_iff' h) fun _ _ => behind_iff (fun _ => xsCount_iff) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (behind_iff (fun _ => xsFlagged_iff) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)))
/-- One turn of `while count < amount:` (:1313-1315); c is count, and the loop ends with None. -/
def xsPiece (o g : V) (n : Int) (c : V) : L (V ⊕ V) := do let b ← lift (ltZ c (.int n)); let b ← lift (truthM b); if b = true then do let f ← rd o "send"; let x ← lift (cutM g c); let v ← app f [x] []; let c' ← lift (plusM "+=" c v); return .inl c' else return .inr .none
def XsPiece (o g : V) (n : Int) (w : World) (c : V) (s : S) (y : R (V ⊕ V)) : Prop := LtZ c (.int n) w s y fun b s => Truth b w s y fun b s => (b = true → ReadP o "send" w s y fun f s => CutM g c w s y fun x s => Called f [x] [] w s y fun v s => PlusAt "+=" c v w s y fun c' s => y = (.ok (.inl c'), s)) ∧ (¬b = true → y = (.ok (.inr .none), s))
theorem xsPiece_iff {o g n w c s y} : XsPiece o g n w c s y ↔ Gives (xsPiece o g n c) w s y := by
  unfold XsPiece xsPiece; exact step_iff (fun _ h => ltZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => cutM_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => step_iff (fun _ h => plusAt_iff h) fun _ _ => gives_pure) (gives_pure)
/-- The loop over the bytes g -/
def xsPieces (o g : V) : L V := do let n ← lift (lenZ g); loop (xsPiece o g n) (V.int 0) >>= fun r => return r
def XsPieces (o g : V) (w : World) (s : S) (y : R V) : Prop := LenZ g w s y fun n s => Behind (Runs (XsPiece o g n w) (V.int 0) s) y fun r s => y = (.ok (r), s)
theorem xsPieces_iff {o g w s y} : XsPieces o g w s y ↔ Gives (xsPieces o g) w s y := by
  unfold XsPieces xsPieces; exact step_iff (fun _ h => lenZ_iff h) fun _ _ => behind_iff (fun _ => gives_loop (At := XsPiece _ _ _ w) (step := xsPiece _ _ _) fun _ _ _ => xsPiece_iff) fun _ _ => gives_pure
/-- sendall(data, flags=0) (:1303-1317) -/
def xsSendAll (a : V × V × Option V) : L V := do let f := dflt a.2.2 (.int 0); let _ ← me a.1 "_checkClosed" [] []; let q ← rd a.1 "_sslobj"; if q = .none then fn "socket.sendall" [a.1,a.2.1,f] [] >>= fun v => return v else do let _ ← xsFlagged "sendall" a.1 f; let m ← fn "memoryview" [a.2.1] []; Cs.withV m (fun g => (do let h ← me g "cast" [st "B"] []; Cs.withV h (fun i => (xsPieces a.1 i >>= fun r => return r : L V)) >>= fun r => return r : L V)) >>= fun r => return r
def XsSendAll (a : V × V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ f, Arg a.2.2 (.int 0) f → MethK a.1 "_checkClosed" [] [] w s y fun _ s => ReadP a.1 "_sslobj" w s y fun q s => (q = .none → On (w.ask "socket.sendall" [a.1,a.2.1,f] s []) y fun v s => y = (.ok (v), s)) ∧ (¬q = .none → Behind (XsFlagged "sendall" a.1 f w s) y fun _ s => On (w.ask "memoryview" [a.2.1] s []) y fun m s => Behind (fun z => Cs.WithV m (fun g s z' => MethK g "cast" [st "B"] [] w s z' fun h s => Behind (fun z => Cs.WithV h (fun i s z' => Behind (XsPieces a.1 i w s) z' fun r s => z' = (.ok (r), s)) w s z) z' fun r s => z' = (.ok (r), s)) w s z) y fun r s => y = (.ok (r), s))
theorem xsSendAll_iff {a w s y} : XsSendAll a w s y ↔ Gives (xsSendAll a) w s y := by
  unfold XsSendAll xsSendAll; exact (one_iff fun _ => arg_iff).trans (step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (behind_iff (fun _ => xsFlagged_iff) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => Cs.withV_iff fun _ _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => behind_iff (fun _ => Cs.withV_iff fun _ _ _ => behind_iff (fun _ => xsPieces_iff) fun _ _ => gives_pure) fun _ _ => gives_pure) fun _ _ => gives_pure))
/-- getattr(self._sslobj, "sendfile", None) -/
def xsOwn (q : V) : L V := do match ← tryL (α := V) (rd q "sendfile" >>= fun v => return v) ["AttributeError"] with | .inl _e => (return .none) | .inr v => (return v)
def XsOwn (q : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => ReadP q "sendfile" w s z' fun v s => z' = (.ok (v), s)) ["AttributeError"] y (fun _e s => y = (.ok (.none), s)) (fun v s => y = (.ok (v), s))
theorem xsOwn_iff {q w s y} : XsOwn q w s y ↔ Gives (xsOwn q) w s y := by
  unfold XsOwn xsOwn; exact caught_iff (fun _ => step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure) (fun _ _ => gives_pure) (fun _ _ => gives_pure)
structure TlsFileBy where
  self : V
  file : V
  offset : Option V
  count : Option V
/-- self._sendfile_use_send(file, offset, count); k tells of the exception that is handled at the call. -/
def xsByHand (o : V) (l : List V) (k : Names) : L V := me o "_sendfile_use_send" l k >>= fun v => return v
def XsByHand (o : V) (l : List V) (k : Names) (w : World) (s : S) (y : R V) : Prop := MethK o "_sendfile_use_send" l k w s y fun v s => y = (.ok (v), s)
theorem xsByHand_iff {o l k w s y} : XsByHand o l k w s y ↔ Gives (xsByHand o l k) w s y := by
  unfold XsByHand xsByHand; exact step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- The sending without a copy (:1333-1338); what comes after the giving up is done in the except clause. -/
def xsKernel (o g : V) (l : List V) : L V := do match ← tryL (α := V) (me o "_sendfile_zerocopy" (g :: cls "_GiveupOnSSLSendfile" :: l) [] >>= fun v => return v) ["_GiveupOnSSLSendfile"] with | .inl e => (xsByHand o l (handling e)) | .inr v => (return v)
def XsKernel (o g : V) (l : List V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => MethK o "_sendfile_zerocopy" (g :: cls "_GiveupOnSSLSendfile" :: l) [] w s z' fun v s => z' = (.ok (v), s)) ["_GiveupOnSSLSendfile"] y (fun e s => XsByHand o l (handling e) w s y) (fun v s => y = (.ok (v), s))
theorem xsKernel_iff {o g l w s y} : XsKernel o g l w s y ↔ Gives (xsKernel o g l) w s y := by
  unfold XsKernel xsKernel; exact caught_iff (fun _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (fun _ _ => xsByHand_iff) (fun _ _ => gives_pure)
/-- sendfile(file, offset=0, count=None) (:1319-1338) -/
def xsSendFile (a : TlsFileBy) : L V := do let k := dflt a.offset (.int 0); let n := dflt a.count .none; let q ← rd a.self "_sslobj"; if q = .none then fn "socket.sendfile" [a.self,a.file,k,n] [] >>= fun v => return v else do let q ← rd a.self "_sslobj"; let b ← askB q "uses_ktls_for_send" [] []; if b = true then do let q ← rd a.self "_sslobj"; let g ← xsOwn q; if g = .none then xsByHand a.self [a.file, k, n] [] else xsKernel a.self g [a.file, k, n] else xsByHand a.self [a.file, k, n] []
def XsSendFile (a : TlsFileBy) (w : World) (s : S) (y : R V) : Prop := ∀ k, Arg a.offset (.int 0) k → ∀ n, Arg a.count .none n → ReadP a.self "_sslobj" w s y fun q s => (q = .none → On (w.ask "socket.sendfile" [a.self,a.file,k,n] s []) y fun v s => y = (.ok (v), s)) ∧ (¬q = .none → ReadP a.self "_sslobj" w s y fun q s => Behind (AskB q "uses_ktls_for_send" [] [] w s) y fun b s => (b = true → ReadP a.self "_sslobj" w s y fun q s => Behind (XsOwn q w s) y fun g s => (g = .none → XsByHand a.self [a.file, k, n] [] w s y) ∧ (¬g = .none → XsKernel a.self g [a.file, k, n] w s y)) ∧ (¬b = true → XsByHand a.self [a.file, k, n] [] w s y))
theorem xsSendFile_iff {a w s y} : XsSendFile a w s y ↔ Gives (xsSendFile a) w s y := by
  unfold XsSendFile xsSendFile; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => askB_iff) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => xsOwn_iff) fun _ _ => gives_if (xsByHand_iff) (xsKernel_iff)) (xsByHand_iff))))
/-! ### SSLSocket._create() (:1024-1110). On Linux SOL_SOCKET is 1, SO_TYPE 3, SOCK_STREAM 1, ENOTCONN 107 and EINVAL 22. -/
structure TlsSockBy where
  cls : V
  sock : V
  side : Option V
  hello : Option V
  ragged : Option V
  host : Option V
  context : Option V
  session : Option V
/-- The arguments of _create(), with self as o -/
structure TlsNewBy where
  o : V
  side : V
  hello : V
  ragged : V
  host : V
  context : V
  session : V
  timeout : V
/-- What recv(1) of a socket without a peer gives (:1063-1072) -/
def xsEarly (o : V) (e : X) : L V := do match ← tryL (α := V) (me o "recv" [.int 1] (handling e) >>= fun d => return d) ["OSError"] with | .inl f => (do let n ← fn "errno" [excObj f] (handling f); let b ← lift (eqNum n 107); let b ← lift (truthM b); if b = true then return bytesV [] else do let b ← lift (eqNum n 22); let b ← lift (truthM b); if b = true then return bytesV [] else fail f) | .inr d => (return d)
def XsEarly (o : V) (e : X) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => MethK o "recv" [.int 1] (handling e) w s z' fun d s => z' = (.ok (d), s)) ["OSError"] y (fun f s => On (w.ask "errno" [excObj f] s (handling f)) y fun n s => EqNum n 107 w s y fun b s => Truth b w s y fun b s => (b = true → y = (.ok (bytesV []), s)) ∧ (¬b = true → EqNum n 22 w s y fun b s => Truth b w s y fun b s => (b = true → y = (.ok (bytesV []), s)) ∧ (¬b = true → y = (.error f, s)))) (fun d s => y = (.ok (d), s))
theorem xsEarly_iff {o e w s y} : XsEarly o e w s y ↔ Gives (xsEarly o e) w s y := by
  unfold XsEarly xsEarly; exact caught_iff (fun _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => eqNum_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => eqNum_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (gives_raise))) (fun _ _ => gives_pure)
/-- No peer, by the exception e: nothing may have come in (:1059-1088). -/
def xsProbe (o : V) (e : X) : L V := do let b ← me o "getblocking" [] (handling e); let _ ← me o "setblocking" [.bool false] (handling e); let d ← xsEarly o e; let _ ← me o "setblocking" [b] (handling e); let g ← lift (truthM d); if g = true then do let n ← fn "errno" [excObj e] (handling e); let x ← fn "SSLError" [n,st "Closed before TLS handshake with data in recv buffer."] (handling e); let _ ← fn "setattr" [x,st "reason",st "Closed before TLS handshake with data in recv buffer."] []; let _ ← fn "setattr" [x,st "library",.none] []; raiseE x else return .none
def XsProbe (o : V) (e : X) (w : World) (s : S) (y : R V) : Prop := MethK o "getblocking" [] (handling e) w s y fun b s => MethK o "setblocking" [.bool false] (handling e) w s y fun _ s => Behind (XsEarly o e w s) y fun d s => MethK o "setblocking" [b] (handling e) w s y fun _ s => Truth d w s y fun g s => (g = true → On (w.ask "errno" [excObj e] s (handling e)) y fun n s => On (w.ask "SSLError" [n,st "Closed before TLS handshake with data in recv buffer."] s (handling e)) y fun x s => On (w.ask "setattr" [x,st "reason",st "Closed before TLS handshake with data in recv buffer."] s []) y fun _ s => On (w.ask "setattr" [x,st "library",.none] s []) y fun _ s => RaiseE x s y) ∧ (¬g = true → y = (.ok (.none), s))
theorem xsProbe_iff {o e w s y} : XsProbe o e w s y ↔ Gives (xsProbe o e) w s y := by
  unfold XsProbe xsProbe; exact step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => behind_iff (fun _ => xsEarly_iff) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => raiseE_iff) (gives_pure)
/-- Is there a peer (:1053-1090)? -/
def xsPeer (o : V) : L Bool := do match ← tryL (α := V) (me o "getpeername" [] [] >>= fun v => return v) ["OSError"] with | .inl e => (do let n ← fn "errno" [excObj e] (handling e); let b ← lift (neNum n 107); let b ← lift (truthM b); if b = true then fail e else do let _ ← xsProbe o e; return false) | .inr _v => (return true)
def XsPeer (o : V) (w : World) (s : S) (y : R Bool) : Prop := Caught (fun z' : R V => MethK o "getpeername" [] [] w s z' fun v s => z' = (.ok (v), s)) ["OSError"] y (fun e s => On (w.ask "errno" [excObj e] s (handling e)) y fun n s => NeNum n 107 w s y fun b s => Truth b w s y fun b s => (b = true → y = (.error e, s)) ∧ (¬b = true → Behind (XsProbe o e w s) y fun _ s => y = (.ok (false), s))) (fun _v s => y = (.ok (true), s))
theorem xsPeer_iff {o w s y} : XsPeer o w s y ↔ Gives (xsPeer o) w s y := by
  unfold XsPeer xsPeer; exact caught_iff (fun _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => neNum_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_raise) (behind_iff (fun _ => xsProbe_iff) fun _ _ => gives_pure)) (fun _ _ => gives_pure)
/-- The TLS object of a connected socket (:1094-1105) -/
def xsNow (o side hello : V) : L V := do let c ← rd o "_context"; let f ← rd c "_wrap_socket"; let h ← rd o "server_hostname"; let s' ← rd o "_session"; let q ← app f [o,side,h] [(cs "owner",o),(cs "session",s')]; let _ ← sets o "_sslobj" q; let b ← lift (truthM hello); if b = true then do let t ← me o "gettimeout" [] []; let z ← lift (eqZ t zeroF); let z ← lift (truthM z); if z = true then fail (valueE "do_handshake_on_connect should not be specified for non-blocking sockets") else do let _ ← me o "do_handshake" [] []; return .none else return .none
def XsNow (o side hello : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_context" w s y fun c s => ReadP c "_wrap_socket" w s y fun f s => ReadP o "server_hostname" w s y fun h s => ReadP o "_session" w s y fun s' s => Called f [o,side,h] [(cs "owner",o),(cs "session",s')] w s y fun q s => Put o "_sslobj" q w s y fun s => Truth hello w s y fun b s => (b = true → MethK o "gettimeout" [] [] w s y fun t s => EqZ w y t zeroF s fun z s => Truth z w s y fun z s => (z = true → y = (.error (valueE "do_handshake_on_connect should not be specified for non-blocking sockets"), s)) ∧ (¬z = true → MethK o "do_handshake" [] [] w s y fun _ s => y = (.ok (.none), s))) ∧ (¬b = true → y = (.ok (.none), s))
theorem xsNow_iff {o side hello w s y} : XsNow o side hello w s y ↔ Gives (xsNow o side hello) w s y := by
  unfold XsNow xsNow; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => eqZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_raise) (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)) (gives_pure)
/-- The body of the try (:1041-1103) -/
def xsSetUp (a : TlsNewBy) : L V := do let _ ← sets a.o "_context" a.context; let _ ← sets a.o "_session" a.session; let _ ← sets a.o "_closed" (.bool false); let _ ← sets a.o "_sslobj" .none; let _ ← sets a.o "server_side" a.side; let h ← me a.context "_encode_hostname" [a.host] []; let _ ← sets a.o "server_hostname" h; let _ ← sets a.o "do_handshake_on_connect" a.hello; let _ ← sets a.o "suppress_ragged_eofs" a.ragged; let k ← xsPeer a.o; let _ ← me a.o "settimeout" [a.timeout] []; let _ ← sets a.o "_connected" (.bool k); if k = true then xsNow a.o a.side a.hello else return .none
def XsSetUp (a : TlsNewBy) (w : World) (s : S) (y : R V) : Prop := Put a.o "_context" a.context w s y fun s => Put a.o "_session" a.session w s y fun s => Put a.o "_closed" (.bool false) w s y fun s => Put a.o "_sslobj" .none w s y fun s => Put a.o "server_side" a.side w s y fun s => MethK a.context "_encode_hostname" [a.host] [] w s y fun h s => Put a.o "server_hostname" h w s y fun s => Put a.o "do_handshake_on_connect" a.hello w s y fun s => Put a.o "suppress_ragged_eofs" a.ragged w s y fun s => Behind (XsPeer a.o w s) y fun k s => MethK a.o "settimeout" [a.timeout] [] w s y fun _ s => Put a.o "_connected" (.bool k) w s y fun s => (k = true → XsNow a.o a.side a.hello w s y) ∧ (¬k = true → y = (.ok (.none), s))
theorem xsSetUp_iff {a w s y} : XsSetUp a w s y ↔ Gives (xsSetUp a) w s y := by
  unfold XsSetUp xsSetUp; exact step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => behind_iff (fun _ => xsPeer_iff) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_if (xsNow_iff) (gives_pure)
/-- `try: self.close() except OSError: pass`, and then e again (:1104-1109) -/
def xsDrop (o : V) (e : X) : L V := do match ← tryL (α := V) (me o "close" [] (handling e) >>= fun v => return v) ["OSError"] with | .inl _f => (fail e) | .inr _v => (fail e)
def XsDrop (o : V) (e : X) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => MethK o "close" [] (handling e) w s z' fun v s => z' = (.ok (v), s)) ["OSError"] y (fun _f s => y = (.error e, s)) (fun _v s => y = (.error e, s))
theorem xsDrop_iff {o e w s y} : XsDrop o e w s y ↔ Gives (xsDrop o e) w s y := by
  unfold XsDrop xsDrop; exact caught_iff (fun _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (fun _ _ => gives_raise) (fun _ _ => gives_raise)
/-- _create(sock, server_side=False, do_handshake_on_connect=True, suppress_ragged_eofs=True, server_hostname=None, context=None, session=None) (:1024-1110) -/
def xsCreate (a : TlsSockBy) : L V := do let b := dflt a.side (.bool false); let d := dflt a.hello (.bool true); let r := dflt a.ragged (.bool true); let h := dflt a.host .none; let c := dflt a.context .none; let s' := dflt a.session .none; let t ← me a.sock "getsockopt" [.int 1,.int 3] []; let z ← lift (neNum t 1); let z ← lift (truthM z); if z = true then fail (builtinX "NotImplementedError" ["RuntimeError"] (cs "only stream sockets are supported")) else do let _ ← xoCheck ⟨b, some c, some h, some s'⟩; let t ← me a.sock "gettimeout" [] []; let f ← rd a.sock "family"; let y' ← rd a.sock "type"; let p ← rd a.sock "proto"; let n ← me a.sock "fileno" [] []; let o ← me a.cls "__new__" [a.cls] [(cs "family",f),(cs "type",y'),(cs "proto",p),(cs "fileno",n)]; let _ ← fn "socket.__init__" [o] [(cs "family",f),(cs "type",y'),(cs "proto",p),(cs "fileno",n)]; let _ ← me a.sock "detach" [] []; match ← tryL (α := V) (xsSetUp ⟨o, b, d, r, h, c, s', t⟩ >>= fun v => return v) ["BaseException"] with | .inl e => (xsDrop o e) | .inr _v => (return o)
def XsCreate (a : TlsSockBy) (w : World) (s : S) (y : R V) : Prop := ∀ b, Arg a.side (.bool false) b → ∀ d, Arg a.hello (.bool true) d → ∀ r, Arg a.ragged (.bool true) r → ∀ h, Arg a.host .none h → ∀ c, Arg a.context .none c → ∀ s', Arg a.session .none s' → MethK a.sock "getsockopt" [.int 1,.int 3] [] w s y fun t s => NeNum t 1 w s y fun z s => Truth z w s y fun z s => (z = true → y = (.error (builtinX "NotImplementedError" ["RuntimeError"] (cs "only stream sockets are supported")), s)) ∧ (¬z = true → Behind (XoCheck ⟨b, some c, some h, some s'⟩ w s) y fun _ s => MethK a.sock "gettimeout" [] [] w s y fun t s => ReadP a.sock "family" w s y fun f s => ReadP a.sock "type" w s y fun y' s => ReadP a.sock "proto" w s y fun p s => MethK a.sock "fileno" [] [] w s y fun n s => MethK a.cls "__new__" [a.cls] [(cs "family",f),(cs "type",y'),(cs "proto",p),(cs "fileno",n)] w s y fun o s => On (w.ask "socket.__init__" [o] s [(cs "family",f),(cs "type",y'),(cs "proto",p),(cs "fileno",n)]) y fun _ s => MethK a.sock "detach" [] [] w s y fun _ s => Caught (fun z' : R V => Behind (XsSetUp ⟨o, b, d, r, h, c, s', t⟩ w s) z' fun v s => z' = (.ok (v), s)) ["BaseException"] y (fun e s => XsDrop o e w s y) (fun _v s => y = (.ok (o), s)))
theorem xsCreate_iff {a w s y} : XsCreate a w s y ↔ Gives (xsCreate a) w s y := by
  unfold XsCreate xsCreate; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => neNum_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_raise) (behind_iff (fun _ => xoCheck_iff) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => caught_iff (fun _ => behind_iff (fun _ => xsSetUp_iff) fun _ _ => gives_pure) (fun _ _ => xsDrop_iff) (fun _ _ => gives_pure))))))))
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

