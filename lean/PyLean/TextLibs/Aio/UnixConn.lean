import PyLean.TextLibs.Aio.UnixSig

/-! Lib/asyncio/unix_events.py, CPython 3.15.2: create_unix_connection(), create_unix_server() and _stop_serving() (:223-353, 463-482), with the laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- isinstance(v, k) for a class k whose instances are values here: an object is asked, for it may be of a subclass. -/
def isKindL (k : String) (v : V) : L Bool := if isObj v = true then askF "isinstance" [v, cls k] [] else return decide (kindName v = cs k)
def IsKindL (k : String) (v : V) (w : World) (s : S) (y : R Bool) : Prop := (isObj v = true → AskF "isinstance" [v, cls k] [] w s y) ∧ (¬isObj v = true → y = (.ok (decide (kindName v = cs k)), s))
theorem isKindL_iff {k v w s y} : IsKindL k v w s y ↔ Gives (isKindL k v) w s y := gives_if askF_iff gives_pure
/-- What is in a path: a text, or the bytes of a bytes object -/
def pathIn : V → Option T | .str t => some t | v => bytesIn v
def noHeadX (v : V) : X := builtinX "IndexError" ["LookupError"] (if (bytesIn v).isSome = true then cs "index out of range" else cs "string index out of range")
/-- `path[0] in (0, '\x00')`: is the name abstract? os.fspath(), and getsockname() of a socket of AF_UNIX, give a text or bytes. -/
def ucAbs (v : V) : M Bool := match pathIn v with | some (c :: _) => return decide (c = 0) | some [] => raise (noHeadX v) | none => raise badShape
def UcAbs {β : Type} (v : V) (_w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := (∀ c l, pathIn v = some (c :: l) → K (decide (c = 0)) s) ∧ (pathIn v = some [] → y = (.error (noHeadX v), s)) ∧ (pathIn v = none → y = (.error badShape, s))
theorem ucAbs_iff {β : Type} {v w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ b s, K b s ↔ y = k b s) : UcAbs v w s y K ↔ y = Then (ucAbs v w s) k := by
  unfold UcAbs ucAbs; rcases pathIn v with _ | _ | ⟨c, l⟩
  · exact ⟨fun g => g.2.2 rfl, fun g => ⟨fun _ _ e => (nomatch e), fun e => (nomatch e), fun _ => g⟩⟩
  · exact ⟨fun g => g.2.1 rfl, fun g => ⟨fun _ _ e => (nomatch e), fun _ => g, fun e => (nomatch e)⟩⟩
  · exact Iff.trans ⟨fun g => g.1 c l rfl, fun g => ⟨fun _ _ e => by cases e; exact g, fun e => (nomatch e), fun e => (nomatch e)⟩⟩ (h _ _)

structure UxDialBy where
  self : V
  factory : V
  path : Option V
  ssl : Option V
  sock : Option V
  host : Option V
  shake : Option V
  shut : Option V
/-- `server_hostname is None or isinstance(server_hostname, str)` (:229) -/
def ucHost (h : V) : L Bool := do if h = .none then return true else isKindL "str" h >>= fun b => return b
def UcHost (h : V) (w : World) (s : S) (y : R Bool) : Prop := (h = .none → y = (.ok (true), s)) ∧ (¬h = .none → Behind (IsKindL "str" h w s) y fun b s => y = (.ok (b), s))
theorem ucHost_iff {h w s y} : UcHost h w s y ↔ Gives (ucHost h) w s y := by
  unfold UcHost ucHost; exact gives_if (gives_pure) (behind_iff (fun _ => isKindL_iff) fun _ _ => gives_pure)
/-- An argument that has a meaning with ssl only -/
def ucOnly (t : String) (v : V) : L Unit := do if v = .none then return () else fail (valueE (t ++ " is only meaningful with ssl"))
def UcOnly (t : String) (v : V) (_ : World) (s : S) (y : R Unit) : Prop := (v = .none → y = (.ok (()), s)) ∧ (¬v = .none → y = (.error (valueE (t ++ " is only meaningful with ssl")), s))
theorem ucOnly_iff {t v w s y} : UcOnly t v w s y ↔ Gives (ucOnly t v) w s y := by
  unfold UcOnly ucOnly; exact gives_if (gives_pure) (gives_raise)
/-- The checks before a connection (:229-243): z is ssl, h server_hostname, i and j are the two timeouts. -/
def ucTls (z h i j : V) : L Unit := do let b ← ucHost h; if b = true then do let b ← lift (truthM z); if b = true then do if h = .none then fail (valueE "you have to pass server_hostname when using ssl") else return () else do let _ ← ucOnly "server_hostname" h; let _ ← ucOnly "ssl_handshake_timeout" i; ucOnly "ssl_shutdown_timeout" j else fail (assertX "")
def UcTls (z h i j : V) (w : World) (s : S) (y : R Unit) : Prop := Behind (UcHost h w s) y fun b s => (b = true → Truth z w s y fun b s => (b = true → (h = .none → y = (.error (valueE "you have to pass server_hostname when using ssl"), s)) ∧ (¬h = .none → y = (.ok (()), s))) ∧ (¬b = true → Behind (UcOnly "server_hostname" h w s) y fun _ s => Behind (UcOnly "ssl_handshake_timeout" i w s) y fun _ s => UcOnly "ssl_shutdown_timeout" j w s y)) ∧ (¬b = true → y = (.error (assertX ""), s))
theorem ucTls_iff {z h i j w s y} : UcTls z h i j w s y ↔ Gives (ucTls z h i j) w s y := by
  unfold UcTls ucTls; exact behind_iff (fun _ => ucHost_iff) fun _ _ => gives_if (step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_if (gives_raise) (gives_pure)) (behind_iff (fun _ => ucOnly_iff) fun _ _ => behind_iff (fun _ => ucOnly_iff) fun _ _ => ucOnly_iff)) (gives_raise)
/-- A socket that is given must be one of AF_UNIX (1) and SOCK_STREAM (1) (:261-264, :329-332). -/
def ucUnix (q : V) : L Unit := do let f ← rd q "family"; let b ← lift (neNum f 1); let b ← lift (truthM b); if b = true then do let r ← lift (repA q); fail (builtinX "ValueError" [] (cs "A UNIX Domain Stream Socket was expected, got " ++ r)) else do let t ← rd q "type"; let b ← lift (neNum t 1); let b ← lift (truthM b); if b = true then do let r ← lift (repA q); fail (builtinX "ValueError" [] (cs "A UNIX Domain Stream Socket was expected, got " ++ r)) else return ()
def UcUnix (q : V) (w : World) (s : S) (y : R Unit) : Prop := ReadP q "family" w s y fun f s => NeNum f 1 w s y fun b s => Truth b w s y fun b s => (b = true → RepW w y .whole q s fun r s => y = (.error (builtinX "ValueError" [] (cs "A UNIX Domain Stream Socket was expected, got " ++ r)), s)) ∧ (¬b = true → ReadP q "type" w s y fun t s => NeNum t 1 w s y fun b s => Truth b w s y fun b s => (b = true → RepW w y .whole q s fun r s => y = (.error (builtinX "ValueError" [] (cs "A UNIX Domain Stream Socket was expected, got " ++ r)), s)) ∧ (¬b = true → y = (.ok (()), s)))
theorem ucUnix_iff {q w s y} : UcUnix q w s y ↔ Gives (ucUnix q) w s y := by
  unfold UcUnix ucUnix; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => neNum_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => repW_iff h) fun _ _ => gives_raise) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => neNum_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => repW_iff h) fun _ _ => gives_raise) (gives_pure))
/-- A new socket is connected to the path p, or closed (:249-256). -/
def ucReach (o p : V) : L V := do let p ← fn "os.fspath" [p] []; let q ← fn "socket.socket" [.int 1,.int 1,.int 0] []; match ← tryL (α := V) (do let _ ← me q "setblocking" [.bool false] []; let c ← me o "sock_connect" [q,p] []; awaitL c >>= fun v => return v) ["BaseException"] with | .inl e => (do let _ ← me q "close" [] (handling e); fail e) | .inr _v => (return q)
def UcReach (o p : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "os.fspath" [p] s []) y fun p s => On (w.ask "socket.socket" [.int 1,.int 1,.int 0] s []) y fun q s => Caught (fun z' : R V => MethK q "setblocking" [.bool false] [] w s z' fun _ s => MethK o "sock_connect" [q,p] [] w s z' fun c s => Awaited c w s z' fun v s => z' = (.ok (v), s)) ["BaseException"] y (fun e s => MethK q "close" [] (handling e) w s y fun _ s => y = (.error e, s)) (fun _v s => y = (.ok (q), s))
theorem ucReach_iff {o p w s y} : UcReach o p w s y ↔ Gives (ucReach o p) w s y := by
  unfold UcReach ucReach; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => caught_iff (fun _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => awaited_iff fun _ _ => gives_pure) (fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_raise) (fun _ _ => gives_pure)
/-- The socket of the connection (:244-265): p is path and k is sock. -/
def ucSock (o p k : V) : L V := do if p = .none then do if k = .none then fail (valueE "no path and sock were specified") else do let _ ← ucUnix k; let _ ← me k "setblocking" [.bool false] []; return k else do if k = .none then ucReach o p else fail (valueE "path and sock can not be specified at the same time")
def UcSock (o p k : V) (w : World) (s : S) (y : R V) : Prop := (p = .none → (k = .none → y = (.error (valueE "no path and sock were specified"), s)) ∧ (¬k = .none → Behind (UcUnix k w s) y fun _ s => MethK k "setblocking" [.bool false] [] w s y fun _ s => y = (.ok (k), s))) ∧ (¬p = .none → (k = .none → UcReach o p w s y) ∧ (¬k = .none → y = (.error (valueE "path and sock can not be specified at the same time"), s)))
theorem ucSock_iff {o p k w s y} : UcSock o p k w s y ↔ Gives (ucSock o p k) w s y := by
  unfold UcSock ucSock; exact gives_if (gives_if (gives_raise) (behind_iff (fun _ => ucUnix_iff) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)) (gives_if (ucReach_iff) (gives_raise))
/-- create_unix_connection(protocol_factory, path=None, *, ssl=None, sock=None, server_hostname=None, ssl_handshake_timeout=None, ssl_shutdown_timeout=None) (:223-271) -/
def ucDial (a : UxDialBy) : L V := do let p := dflt a.path .none; let z := dflt a.ssl .none; let k := dflt a.sock .none; let h := dflt a.host .none; let i := dflt a.shake .none; let j := dflt a.shut .none; let _ ← ucTls z h i j; let q ← ucSock a.self p k; let c ← me a.self "_create_connection_transport" [q,a.factory,z,h] [(cs "ssl_handshake_timeout",i),(cs "ssl_shutdown_timeout",j)]; let r ← awaitL c; let r ← lift (unpackS 2 r); return V.list [nthV r 0, nthV r 1]
def UcDial (a : UxDialBy) (w : World) (s : S) (y : R V) : Prop := ∀ p, Arg a.path .none p → ∀ z, Arg a.ssl .none z → ∀ k, Arg a.sock .none k → ∀ h, Arg a.host .none h → ∀ i, Arg a.shake .none i → ∀ j, Arg a.shut .none j → Behind (UcTls z h i j w s) y fun _ s => Behind (UcSock a.self p k w s) y fun q s => MethK a.self "_create_connection_transport" [q,a.factory,z,h] [(cs "ssl_handshake_timeout",i),(cs "ssl_shutdown_timeout",j)] w s y fun c s => Awaited c w s y fun r s => UnpackS 2 r w s y fun r s => y = (.ok (V.list [nthV r 0, nthV r 1]), s)
theorem ucDial_iff {a w s y} : UcDial a w s y ↔ Gives (ucDial a) w s y := by
  unfold UcDial ucDial; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (behind_iff (fun _ => ucTls_iff) fun _ _ => behind_iff (fun _ => ucSock_iff) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => awaited_iff fun _ _ => step_iff (fun _ h => unpackS_iff h) fun _ _ => gives_pure))))))
structure UxHostBy where
  self : V
  factory : V
  path : Option V
  sock : Option V
  backlog : Option V
  ssl : Option V
  shake : Option V
  shut : Option V
  start : Option V
  clean : Option V
/-- `if v is not None and not ssl` (:282-288) -/
def ucNeeds (t : String) (z v : V) : L Unit := do if v = .none then return () else do let b ← lift (truthM z); if b = true then return () else fail (valueE (t ++ " is only meaningful with ssl"))
def UcNeeds (t : String) (z v : V) (w : World) (s : S) (y : R Unit) : Prop := (v = .none → y = (.ok (()), s)) ∧ (¬v = .none → Truth z w s y fun b s => (b = true → y = (.ok (()), s)) ∧ (¬b = true → y = (.error (valueE (t ++ " is only meaningful with ssl")), s)))
theorem ucNeeds_iff {t z v w s y} : UcNeeds t z v w s y ↔ Gives (ucNeeds t z v) w s y := by
  unfold UcNeeds ucNeeds; exact gives_if (gives_pure) (step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (gives_raise))
/-- A socket file that an earlier server left is removed (:299-308). -/
def ucStale (p : V) : L Unit := do match ← tryL (α := V) (do let i ← fn "os.stat" [p] []; let m ← rd i "st_mode"; let b ← askF "stat.S_ISSOCK" [m] []; let _ ← whenL b (do let _ ← fn "os.remove" [p] []; return ()); return .none) ["FileNotFoundError", "OSError"] with | .inl e => (whenL (!(e.is "FileNotFoundError")) (do let _ ← fn "logger.error" [st "Unable to check or remove stale UNIX socket %r: %r",p,excObj e] (handling e); return ())) | .inr _v => (return ())
def UcStale (p : V) (w : World) (s : S) (y : R Unit) : Prop := Caught (fun z' : R V => On (w.ask "os.stat" [p] s []) z' fun i s => ReadP i "st_mode" w s z' fun m s => Behind (AskF "stat.S_ISSOCK" [m] [] w s) z' fun b s => Behind (WhenL b (fun s z' => On (w.ask "os.remove" [p] s []) z' fun _ s => z' = (.ok (()), s)) s) z' fun _ s => z' = (.ok (.none), s)) ["FileNotFoundError", "OSError"] y (fun e s => WhenL (!(e.is "FileNotFoundError")) (fun s z' => On (w.ask "logger.error" [st "Unable to check or remove stale UNIX socket %r: %r",p,excObj e] s (handling e)) z' fun _ s => z' = (.ok (()), s)) s y) (fun _v s => y = (.ok (()), s))
theorem ucStale_iff {p w s y} : UcStale p w s y ↔ Gives (ucStale p) w s y := by
  unfold UcStale ucStale; exact caught_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => askF_iff) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) fun _ _ => gives_pure) (fun _ _ => whenL_iff fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (fun _ _ => gives_pure)
/-- The socket q gets the path p, or is closed (:310-323); EADDRINUSE is 98 on Linux. `raise x from None` is the setting of x.__suppress_context__ here. -/
def ucBind (q p : V) : L V := do match ← tryL (α := V) (do let _ ← me q "bind" [p] []; return .none) ["BaseException"] with | .inl e => (do let _ ← me q "close" [] (handling e); if e.is "OSError" = true then do let i ← fn "errno" [excObj e] (handling e); if numOf i = some 98 then do let r ← lift (repA p); let x := errNoX 98 (cs "Address " ++ (r ++ cs " is already in use")); let _ ← sets (excObj x) "__suppress_context__" (.bool true); fail x else fail e else fail e) | .inr _v => (return .none)
def UcBind (q p : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => MethK q "bind" [p] [] w s z' fun _ s => z' = (.ok (.none), s)) ["BaseException"] y (fun e s => MethK q "close" [] (handling e) w s y fun _ s => (e.is "OSError" = true → On (w.ask "errno" [excObj e] s (handling e)) y fun i s => (numOf i = some 98 → RepW w y .whole p s fun r s => (let x := errNoX 98 (cs "Address " ++ (r ++ cs " is already in use")); Put (excObj x) "__suppress_context__" (.bool true) w s y fun s => y = (.error x, s))) ∧ (¬(numOf i = some 98) → y = (.error e, s))) ∧ (¬(e.is "OSError" = true) → y = (.error e, s))) (fun _v s => y = (.ok (.none), s))
theorem ucBind_iff {q p w s y} : UcBind q p w s y ↔ Gives (ucBind q p) w s y := by
  unfold UcBind ucBind; exact caught_iff (fun _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_if (step_iff (fun _ h => on_iff h) fun _ _ => gives_if (step_iff (fun _ h => repW_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_raise) (gives_raise)) (gives_raise)) (fun _ _ => gives_pure)
/-- A new socket for the path p (:295-323) -/
def ucOwn (p : V) : L V := do let p ← fn "os.fspath" [p] []; let q ← fn "socket.socket" [.int 1,.int 1] []; let b ← lift (ucAbs p); let _ ← whenL (!b) (do let _ ← ucStale p; return ()); let _ ← ucBind q p; return q
def UcOwn (p : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "os.fspath" [p] s []) y fun p s => On (w.ask "socket.socket" [.int 1,.int 1] s []) y fun q s => UcAbs p w s y fun b s => Behind (WhenL (!b) (fun s z' => Behind (UcStale p w s) z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => Behind (UcBind q p w s) y fun _ s => y = (.ok (q), s)
theorem ucOwn_iff {p w s y} : UcOwn p w s y ↔ Gives (ucOwn p) w s y := by
  unfold UcOwn ucOwn; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => ucAbs_iff h) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => behind_iff (fun _ => ucStale_iff) fun _ _ => gives_pure) fun _ _ => behind_iff (fun _ => ucBind_iff) fun _ _ => gives_pure
/-- The socket of the server (:290-332): p is path and k is sock. -/
def ucPlace (p k : V) : L V := do if p = .none then do if k = .none then fail (valueE "path was not specified, and no sock specified") else do let _ ← ucUnix k; return k else do if k = .none then ucOwn p else fail (valueE "path and sock can not be specified at the same time")
def UcPlace (p k : V) (w : World) (s : S) (y : R V) : Prop := (p = .none → (k = .none → y = (.error (valueE "path was not specified, and no sock specified"), s)) ∧ (¬k = .none → Behind (UcUnix k w s) y fun _ s => y = (.ok (k), s))) ∧ (¬p = .none → (k = .none → UcOwn p w s y) ∧ (¬k = .none → y = (.error (valueE "path and sock can not be specified at the same time"), s)))
theorem ucPlace_iff {p k w s y} : UcPlace p k w s y ↔ Gives (ucPlace p k) w s y := by
  unfold UcPlace ucPlace; exact gives_if (gives_if (gives_raise) (behind_iff (fun _ => ucUnix_iff) fun _ _ => gives_pure)) (gives_if (ucOwn_iff) (gives_raise))
/-- The number of the file is kept, for _stop_serving() (:335-341). -/
def ucKeep (o q : V) : L Unit := do let p ← me q "getsockname" [] []; let b ← lift (ucAbs p); whenL (!b) (do match ← tryL (α := Unit) (do let i ← fn "os.stat" [p] []; let n ← rd i "st_ino"; let d ← rd o "_unix_server_sockets"; let _ ← lift (itemSet d q n); return ()) ["FileNotFoundError"] with | .inl _e => (return ()) | .inr _v => (return ()))
def UcKeep (o q : V) (w : World) (s : S) (y : R Unit) : Prop := MethK q "getsockname" [] [] w s y fun p s => UcAbs p w s y fun b s => WhenL (!b) (fun s z' => Caught (fun z' : R Unit => On (w.ask "os.stat" [p] s []) z' fun i s => ReadP i "st_ino" w s z' fun n s => ReadP o "_unix_server_sockets" w s z' fun d s => ItemSet d q n w s z' fun s => z' = (.ok (()), s)) ["FileNotFoundError"] z' (fun _e s => z' = (.ok (()), s)) (fun _v s => z' = (.ok (()), s))) s y
theorem ucKeep_iff {o q w s y} : UcKeep o q w s y ↔ Gives (ucKeep o q) w s y := by
  unfold UcKeep ucKeep; exact step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => ucAbs_iff h) fun _ _ => whenL_iff fun _ _ => caught_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => itemSet_iff h) fun _ _ => gives_pure) (fun _ _ => gives_pure) (fun _ _ => gives_pure)
/-- create_unix_server(protocol_factory, path=None, *, sock=None, backlog=100, ssl=None, ssl_handshake_timeout=None, ssl_shutdown_timeout=None, start_serving=True, cleanup_socket=True) (:273-353) -/
def ucHear (a : UxHostBy) : L V := do let p := dflt a.path .none; let k := dflt a.sock .none; let n := dflt a.backlog (.int 100); let z := dflt a.ssl .none; let i := dflt a.shake .none; let j := dflt a.shut .none; let r := dflt a.start (.bool true); let u := dflt a.clean (.bool true); let b ← isKindL "bool" z; if b = true then fail (typeX (cs "ssl argument must be an SSLContext or None")) else do let _ ← ucNeeds "ssl_handshake_timeout" z i; let _ ← ucNeeds "ssl_shutdown_timeout" z j; let q ← ucPlace p k; let b ← lift (truthM u); let _ ← whenL b (do let _ ← ucKeep a.self q; return ()); let _ ← me q "setblocking" [.bool false] []; let l ← lift (newOf [q]); let g ← fn "base_events.Server" [a.self,l,a.factory,z,n,i,j] []; let b ← lift (truthM r); let _ ← whenL b (do let _ ← me g "_start_serving" [] []; let c ← fn "tasks.sleep" [.int 0] []; let _ ← awaitL c; return ()); return g
def UcHear (a : UxHostBy) (w : World) (s : S) (y : R V) : Prop := ∀ p, Arg a.path .none p → ∀ k, Arg a.sock .none k → ∀ n, Arg a.backlog (.int 100) n → ∀ z, Arg a.ssl .none z → ∀ i, Arg a.shake .none i → ∀ j, Arg a.shut .none j → ∀ r, Arg a.start (.bool true) r → ∀ u, Arg a.clean (.bool true) u → Behind (IsKindL "bool" z w s) y fun b s => (b = true → y = (.error (typeX (cs "ssl argument must be an SSLContext or None")), s)) ∧ (¬b = true → Behind (UcNeeds "ssl_handshake_timeout" z i w s) y fun _ s => Behind (UcNeeds "ssl_shutdown_timeout" z j w s) y fun _ s => Behind (UcPlace p k w s) y fun q s => Truth u w s y fun b s => Behind (WhenL b (fun s z' => Behind (UcKeep a.self q w s) z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => MethK q "setblocking" [.bool false] [] w s y fun _ s => NewOf [q] s y fun l s => On (w.ask "base_events.Server" [a.self,l,a.factory,z,n,i,j] s []) y fun g s => Truth r w s y fun b s => Behind (WhenL b (fun s z' => MethK g "_start_serving" [] [] w s z' fun _ s => On (w.ask "tasks.sleep" [.int 0] s []) z' fun c s => Awaited c w s z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => y = (.ok (g), s))
theorem ucHear_iff {a w s y} : UcHear a w s y ↔ Gives (ucHear a) w s y := by
  unfold UcHear ucHear; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (behind_iff (fun _ => isKindL_iff) fun _ _ => gives_if (gives_raise) (behind_iff (fun _ => ucNeeds_iff) fun _ _ => behind_iff (fun _ => ucNeeds_iff) fun _ _ => behind_iff (fun _ => ucPlace_iff) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => behind_iff (fun _ => ucKeep_iff) fun _ _ => gives_pure) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => newOf_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => awaited_iff fun _ _ => gives_pure) fun _ _ => gives_pure)))))))))
/-- The path of a socket whose file is to be removed, or None (:465-468) -/
def ucName (o q : V) : L V := do let d ← rd o "_unix_server_sockets"; let b ← lift (inM q d); if b = true then me q "getsockname" [] [] >>= fun p => return p else return .none
def UcName (o q : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_unix_server_sockets" w s y fun d s => InAt q d w s y fun b s => (b = true → MethK q "getsockname" [] [] w s y fun p s => y = (.ok (p), s)) ∧ (¬b = true → y = (.ok (.none), s))
theorem ucName_iff {o q w s y} : UcName o q w s y ↔ Gives (ucName o q) w s y := by
  unfold UcName ucName; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => in_iff h) fun _ _ => gives_if (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (gives_pure)
/-- The file is removed when it is still the one of this server (:475-482); n is the number that was kept. -/
def ucSweep (p n : V) : L V := do match ← tryL (α := V) (do let i ← fn "os.stat" [p] []; let m ← rd i "st_ino"; let b ← lift (eqM m n); let b ← lift (truthM b); let _ ← whenL b (do let _ ← fn "os.unlink" [p] []; return ()); return .none) ["FileNotFoundError", "OSError"] with | .inl e => (do let _ ← whenL (!(e.is "FileNotFoundError")) (do let _ ← fn "logger.error" [st "Unable to clean up listening UNIX socket %r: %r",p,excObj e] (handling e); return ()); return .none) | .inr _v => (return .none)
def UcSweep (p n : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => On (w.ask "os.stat" [p] s []) z' fun i s => ReadP i "st_ino" w s z' fun m s => Compared m n w s z' fun b s => Truth b w s z' fun b s => Behind (WhenL b (fun s z' => On (w.ask "os.unlink" [p] s []) z' fun _ s => z' = (.ok (()), s)) s) z' fun _ s => z' = (.ok (.none), s)) ["FileNotFoundError", "OSError"] y (fun e s => Behind (WhenL (!(e.is "FileNotFoundError")) (fun s z' => On (w.ask "logger.error" [st "Unable to clean up listening UNIX socket %r: %r",p,excObj e] s (handling e)) z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => y = (.ok (.none), s)) (fun _v s => y = (.ok (.none), s))
theorem ucSweep_iff {p n w s y} : UcSweep p n w s y ↔ Gives (ucSweep p n) w s y := by
  unfold UcSweep ucSweep; exact caught_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => compared_iff' h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) fun _ _ => gives_pure) (fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) fun _ _ => gives_pure) (fun _ _ => gives_pure)
/-- _stop_serving(sock) (:463-482); super()._stop_serving() is that of BaseSelectorEventLoop. -/
def ucStop (a : V × V) : L V := do let p ← ucName a.1 a.2; let _ ← slStop a; if p = .none then return .none else do let d ← rd a.1 "_unix_server_sockets"; let n ← lift (itemGet d a.2); let d ← rd a.1 "_unix_server_sockets"; let _ ← lift (itemDel d a.2); ucSweep p n
def UcStop (a : V × V) (w : World) (s : S) (y : R V) : Prop := Behind (UcName a.1 a.2 w s) y fun p s => Behind (SlStop a w s) y fun _ s => (p = .none → y = (.ok (.none), s)) ∧ (¬p = .none → ReadP a.1 "_unix_server_sockets" w s y fun d s => ItemGet d a.2 w s y fun n s => ReadP a.1 "_unix_server_sockets" w s y fun d s => ItemDel d a.2 w s y fun _ s => UcSweep p n w s y)
theorem ucStop_iff {a w s y} : UcStop a w s y ↔ Gives (ucStop a) w s y := by
  unfold UcStop ucStop; exact behind_iff (fun _ => ucName_iff) fun _ _ => behind_iff (fun _ => slStop_iff) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => itemGet_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => itemDel_iff h) fun _ _ => ucSweep_iff)
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

