import PyLean.TextLibs.Aio.BeDial

/-! Lib/asyncio/base_events.py, CPython 3.15.2: create_server(), create_datagram_endpoint() and the two loops that read a file, with the laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-! ### create_server() (:1540-1683) -/
structure ListenBy where
  o : V
  factory : V
  host : Option V
  port : Option V
  family : Option V
  flags : Option V
  sock : Option V
  backlog : Option V
  ssl : Option V
  address : Option V
  reuse : Option V
  keep : Option V
  hand : Option V
  shut : Option V
  start : Option V
  six : Bool
  posix : Bool
/-- The hosts that are gone through -/
def cbHosts (h : V) : L V := do let e ← lift (eqZ h (.str [])); let b ← lift (truthM e); if b = true then return V.list [.none] else do let i ← askF "isinstance" [h,cls "str"] []; if i = true then return V.list [h] else do let i ← askF "isinstance" [h,cls "collections.abc.Iterable"] []; if i = true then return h else return V.list [h]
def CbHosts (h : V) (w : World) (s : S) (y : R V) : Prop := EqZ w y h (.str []) s fun e s => Truth e w s y fun b s => (b = true → y = (.ok (V.list [.none]), s)) ∧ (¬b = true → Behind (AskF "isinstance" [h,cls "str"] [] w s) y fun i s => (i = true → y = (.ok (V.list [h]), s)) ∧ (¬i = true → Behind (AskF "isinstance" [h,cls "collections.abc.Iterable"] [] w s) y fun i s => (i = true → y = (.ok (h), s)) ∧ (¬i = true → y = (.ok (V.list [h]), s))))
theorem cbHosts_iff {h w s y} : CbHosts h w s y ↔ Gives (cbHosts h) w s y := by
  unfold CbHosts cbHosts; exact step_iff (fun _ h => eqZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => askF_iff) fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => askF_iff) fun _ _ => gives_if (gives_pure) (gives_pure)))
/-- The set of the addresses of all hosts -/
def cbInfos (o h p f g : V) : L V := do let t ← cbHosts h; let l ← forL t [] fun l x => (do let c ← me o "_create_server_getaddrinfo" [x,p] [(cs "family",f),(cs "flags",g)]; return l ++ [c]); let c ← fn "tasks.gather" l []; let r ← awaitL c; let c ← fn "itertools.chain.from_iterable" [r] []; fn "set" [c] [] >>= fun z => return z
def CbInfos (o h p f g : V) (w : World) (s : S) (y : R V) : Prop := Behind (CbHosts h w s) y fun t s => For t [] (fun l x s z' => MethK o "_create_server_getaddrinfo" [x,p] [(cs "family",f),(cs "flags",g)] w s z' fun c s => z' = (.ok (l ++ [c]), s)) w s y fun l s => On (w.ask "tasks.gather" l s []) y fun c s => Awaited c w s y fun r s => On (w.ask "itertools.chain.from_iterable" [r] s []) y fun c s => On (w.ask "set" [c] s []) y fun z s => y = (.ok (z), s)
theorem cbInfos_iff {o h p f g w s y} : CbInfos o h p f g w s y ↔ Gives (cbInfos o h p f g) w s y := by
  unfold CbInfos cbInfos; exact behind_iff (fun _ => cbHosts_iff) fun _ _ => for_iff (fun _ _ _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => awaited_iff fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure
structure BindBy where
  o : V
  address : V
  reuse : V
  keep : V
  six : Bool
/-- `f in (AF_INET, AF_INET6)` -/
def cbInet (f : V) : L Bool := do let e ← lift (eqZ (.int 2) f); let b ← lift (truthM e); if b = true then return true else do let e ← lift (eqZ (.int 10) f); lift (truthM e) >>= fun b => return b
def CbInet (f : V) (w : World) (s : S) (y : R Bool) : Prop := EqZ w y (.int 2) f s fun e s => Truth e w s y fun b s => (b = true → y = (.ok (true), s)) ∧ (¬b = true → EqZ w y (.int 10) f s fun e s => Truth e w s y fun b s => y = (.ok (b), s))
theorem cbInet_iff {f w s y} : CbInet f w s y ↔ Gives (cbInet f) w s y := by
  unfold CbInet cbInet; exact step_iff (fun _ h => eqZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => eqZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_pure)
def cbReuse (r f k : V) : L V := do let b ← lift (truthM r); if b = true then do let b ← cbInet f; if b = true then do let _ ← fn "_set_reuseport" [k] []; return .none else return .none else return .none
def CbReuse (r f k : V) (w : World) (s : S) (y : R V) : Prop := Truth r w s y fun b s => (b = true → Behind (CbInet f w s) y fun b s => (b = true → On (w.ask "_set_reuseport" [k] s []) y fun _ s => y = (.ok (.none), s)) ∧ (¬b = true → y = (.ok (.none), s))) ∧ (¬b = true → y = (.ok (.none), s))
theorem cbReuse_iff {r f k w s y} : CbReuse r f k w s y ↔ Gives (cbReuse r f k) w s y := by
  unfold CbReuse cbReuse; exact step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (behind_iff (fun _ => cbInet_iff) fun _ _ => gives_if (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (gives_pure)) (gives_pure)
/-- `if v: k.setsockopt(*l)` -/
def cbFlag (v k : V) (l : List V) : L V := do let b ← lift (truthM v); if b = true then do let _ ← me k "setsockopt" l []; return .none else return .none
def CbFlag (v k : V) (l : List V) (w : World) (s : S) (y : R V) : Prop := Truth v w s y fun b s => (b = true → MethK k "setsockopt" l [] w s y fun _ s => y = (.ok (.none), s)) ∧ (¬b = true → y = (.ok (.none), s))
theorem cbFlag_iff {v k l w s y} : CbFlag v k l w s y ↔ Gives (cbFlag v k l) w s y := by
  unfold CbFlag cbFlag; exact step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (gives_pure)
def cbOnly6 (six : Bool) (f k : V) : L V := do if six = true then do let e ← lift (eqZ f (.int 10)); let b ← lift (truthM e); if b = true then do let h ← askF "hasattr" [cls "socket",st "IPPROTO_IPV6"] []; if h = true then do let _ ← me k "setsockopt" [.int 41,.int 26,.bool true] []; return .none else return .none else return .none else return .none
def CbOnly6 (six : Bool) (f k : V) (w : World) (s : S) (y : R V) : Prop := (six = true → EqZ w y f (.int 10) s fun e s => Truth e w s y fun b s => (b = true → Behind (AskF "hasattr" [cls "socket",st "IPPROTO_IPV6"] [] w s) y fun h s => (h = true → MethK k "setsockopt" [.int 41,.int 26,.bool true] [] w s y fun _ s => y = (.ok (.none), s)) ∧ (¬h = true → y = (.ok (.none), s))) ∧ (¬b = true → y = (.ok (.none), s))) ∧ (¬six = true → y = (.ok (.none), s))
theorem cbOnly6_iff {six f k w s y} : CbOnly6 six f k w s y ↔ Gives (cbOnly6 six f k) w s y := by
  unfold CbOnly6 cbOnly6; exact gives_if (step_iff (fun _ h => eqZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (behind_iff (fun _ => askF_iff) fun _ _ => gives_if (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (gives_pure)) (gives_pure)) (gives_pure)
def cbTell (d : Bool) (m : V) (e : X) : L V := do if d = true then do let _ ← fn "logger.warning" [m] (handling e); return .none else return .none
def CbTell (d : Bool) (m : V) (e : X) (w : World) (s : S) (y : R V) : Prop := (d = true → On (w.ask "logger.warning" [m] s (handling e)) y fun _ s => y = (.ok (.none), s)) ∧ (¬d = true → y = (.ok (.none), s))
theorem cbTell_iff {d m e w s y} : CbTell d m e w s y ↔ Gives (cbTell d m e) w s y := by
  unfold CbTell cbTell; exact gives_if (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (gives_pure)
/-- bind() has raised the OSError e. -/
def cbNoBind (o k a : V) (e : X) : L V := do let r ← lift (repA a); let m := V.str (cs "error while attempting to bind on address " ++ (r ++ (cs ": " ++ lowText e))); let n ← fn "errno" [excObj e] (handling e); let q ← lift (eqZ n (.int 99)); let b ← lift (truthM q); if b = true then do let l ← lift (cellIs "sockets"); let _ ← lift (putCell "sockets" l.dropLast); let _ ← me k "close" [] (handling e); let d ← flagL o "_debug"; cbTell d m e else do let n ← fn "errno" [excObj e] (handling e); let x ← fn "OSError" [n,m] (handling e); raiseE x
def CbNoBind (o k a : V) (e : X) (w : World) (s : S) (y : R V) : Prop := RepW w y .whole a s fun r s => (let m := V.str (cs "error while attempting to bind on address " ++ (r ++ (cs ": " ++ lowText e))); On (w.ask "errno" [excObj e] s (handling e)) y fun n s => EqZ w y n (.int 99) s fun q s => Truth q w s y fun b s => (b = true → CellIs "sockets" w s y fun l s => PutCell "sockets" l.dropLast w s y fun _ s => MethK k "close" [] (handling e) w s y fun _ s => Behind (FlagL o "_debug" w s) y fun d s => CbTell d m e w s y) ∧ (¬b = true → On (w.ask "errno" [excObj e] s (handling e)) y fun n s => On (w.ask "OSError" [n,m] s (handling e)) y fun x s => RaiseE x s y))
theorem cbNoBind_iff {o k a e w s y} : CbNoBind o k a e w s y ↔ Gives (cbNoBind o k a e) w s y := by
  unfold CbNoBind cbNoBind; exact step_iff (fun _ h => repW_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => eqZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => cellIs_iff h) fun _ _ => step_iff (fun _ h => putCell_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => behind_iff (fun _ => flagL_iff) fun _ _ => cbTell_iff) (step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => raiseE_iff)
/-- The new socket, or none after an OSError -/
def cbNew (o f t p : V) : L (Option V) := do match ← tryL (α := V) (fn "socket.socket" [f,t,p] [] >>= fun k => return k) ["OSError"] with | .inl e => (do let d ← flagL o "_debug"; if d = true then do let _ ← fn "logger.warning" [st "create_server() failed to create socket.socket(%r, %r, %r)",f,t,p] ((cs "exc_info",.bool true)::handling e); return none else return none) | .inr k => (return some k)
def CbNew (o f t p : V) (w : World) (s : S) (y : R (Option V)) : Prop := Caught (fun z' : R V => On (w.ask "socket.socket" [f,t,p] s []) z' fun k s => z' = (.ok (k), s)) ["OSError"] y (fun e s => Behind (FlagL o "_debug" w s) y fun d s => (d = true → On (w.ask "logger.warning" [st "create_server() failed to create socket.socket(%r, %r, %r)",f,t,p] s ((cs "exc_info",.bool true)::handling e)) y fun _ s => y = (.ok (none), s)) ∧ (¬d = true → y = (.ok (none), s))) (fun k s => y = (.ok (some k), s))
theorem cbNew_iff {o f t p w s y} : CbNew o f t p w s y ↔ Gives (cbNew o f t p) w s y := by
  unfold CbNew cbNew; exact caught_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (fun _ _ => behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (gives_pure)) (fun _ _ => gives_pure)
/-- The options of the new socket k, and its address -/
def cbSet (a : BindBy) (k : V) (u : List V) : L V := do let _ ← cbFlag a.address k [.int 1,.int 2,.bool true]; let _ ← cbReuse a.reuse (nthV u 0) k; let _ ← cbFlag a.keep k [.int 1,.int 9,.bool true]; let _ ← cbOnly6 a.six (nthV u 0) k; match ← tryL (α := V) (me k "bind" [nthV u 4] [] >>= fun r => return r) ["OSError"] with | .inl e => (cbNoBind a.o k (nthV u 4) e) | .inr _ => (return .none)
def CbSet (a : BindBy) (k : V) (u : List V) (w : World) (s : S) (y : R V) : Prop := Behind (CbFlag a.address k [.int 1,.int 2,.bool true] w s) y fun _ s => Behind (CbReuse a.reuse (nthV u 0) k w s) y fun _ s => Behind (CbFlag a.keep k [.int 1,.int 9,.bool true] w s) y fun _ s => Behind (CbOnly6 a.six (nthV u 0) k w s) y fun _ s => Caught (fun z' : R V => MethK k "bind" [nthV u 4] [] w s z' fun r s => z' = (.ok (r), s)) ["OSError"] y (fun e s => CbNoBind a.o k (nthV u 4) e w s y) (fun _ s => y = (.ok (.none), s))
theorem cbSet_iff {a k u w s y} : CbSet a k u w s y ↔ Gives (cbSet a k u) w s y := by
  unfold CbSet cbSet; exact behind_iff (fun _ => cbFlag_iff) fun _ _ => behind_iff (fun _ => cbReuse_iff) fun _ _ => behind_iff (fun _ => cbFlag_iff) fun _ _ => behind_iff (fun _ => cbOnly6_iff) fun _ _ => caught_iff (fun _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (fun _ _ => cbNoBind_iff) (fun _ _ => gives_pure)
/-- One address -/
def cbOne (a : BindBy) (x : V) : L V := do let u ← lift (unpackS 5 x); let k ← cbNew a.o (nthV u 0) (nthV u 1) (nthV u 2); optL k (fun q => (do let _ ← pushCell "sockets" q; cbSet a q u)) (return .none)
def CbOne (a : BindBy) (x : V) (w : World) (s : S) (y : R V) : Prop := UnpackS 5 x w s y fun u s => Behind (CbNew a.o (nthV u 0) (nthV u 1) (nthV u 2) w s) y fun k s => (∀ q, k = some q → Behind (PushCell "sockets" q w s) y fun _ s => CbSet a q u w s y) ∧ (k = none → y = (.ok (.none), s))
theorem cbOne_iff {a x w s y} : CbOne a x w s y ↔ Gives (cbOne a x) w s y := by
  unfold CbOne cbOne; exact step_iff (fun _ h => unpackS_iff h) fun _ _ => behind_iff (fun _ => cbNew_iff) fun _ _ => optL_iff (fun _ => behind_iff (fun _ => pushCell_iff) fun _ _ => cbSet_iff) (gives_pure)
def cbAll (a : BindBy) (i : V) : L V := do let _u ← forL i () fun _u x => (do let _ ← cbOne a x; return ()); let l ← lift (cellIs "sockets"); if l = [] then do let n ← forL i [] fun n x => (do let z ← lift (itemAt x 4); return n ++ [z]); let v ← lift (newOf n); let r ← lift (repA v); fail (osErr (cs "could not bind on any address out of " ++ r)) else return .none
def CbAll (a : BindBy) (i : V) (w : World) (s : S) (y : R V) : Prop := For i () (fun _u x s z' => Behind (CbOne a x w s) z' fun _ s => z' = (.ok (()), s)) w s y fun _u s => CellIs "sockets" w s y fun l s => (l = [] → For i [] (fun n x s z' => ItemAt x 4 w s z' fun z s => z' = (.ok (n ++ [z]), s)) w s y fun n s => NewOf n s y fun v s => RepW w y .whole v s fun r s => y = (.error (osErr (cs "could not bind on any address out of " ++ r)), s)) ∧ (¬(l = []) → y = (.ok (.none), s))
theorem cbAll_iff {a i w s y} : CbAll a i w s y ↔ Gives (cbAll a i) w s y := by
  unfold CbAll cbAll; exact for_iff (fun _ _ _ _ => behind_iff (fun _ => cbOne_iff) fun _ _ => gives_pure) fun _ _ => step_iff (fun _ h => cellIs_iff h) fun _ _ => gives_if (for_iff (fun _ _ _ _ => step_iff (fun _ h => itemAt_iff h) fun _ _ => gives_pure) fun _ _ => step_iff (fun _ h => newOf_iff h) fun _ _ => step_iff (fun _ h => repW_iff h) fun _ _ => gives_raise) (gives_pure)
/-- After any exception all sockets that were made are closed. -/
def cbBound (a : BindBy) (i : V) : L V := do match ← tryL (α := V) (cbAll a i >>= fun r => return r) ["BaseException"] with | .inl e => (do let l ← lift (cellIs "sockets"); let _ ← forL (V.list l) () fun _ k => (do let _ ← me k "close" [] (handling e); return () : L Unit); fail e) | .inr _ => (return .none)
def CbBound (a : BindBy) (i : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => Behind (CbAll a i w s) z' fun r s => z' = (.ok (r), s)) ["BaseException"] y (fun e s => CellIs "sockets" w s y fun l s => For (V.list l) () (fun _ k s z' => MethK k "close" [] (handling e) w s z' fun _ s => z' = (.ok (()), s)) w s y fun _ s => y = (.error e, s)) (fun _ s => y = (.ok (.none), s))
theorem cbBound_iff {a i w s y} : CbBound a i w s y ↔ Gives (cbBound a i) w s y := by
  unfold CbBound cbBound; exact caught_iff (fun _ => behind_iff (fun _ => cbAll_iff) fun _ _ => gives_pure) (fun _ _ => step_iff (fun _ h => cellIs_iff h) fun _ _ => for_iff (fun _ _ _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) fun _ _ => gives_raise) (fun _ _ => gives_pure)
def cbGiven (k : V) : L V := do if k = .none then fail (valueE "Neither host/port nor sock were specified") else do let t ← rd k "type"; let t ← lift (neNum t 1); let b ← lift (truthM t); if b = true then do let r ← lift (repA k); fail (valueX (cs "A Stream Socket was expected, got " ++ r)) else do let _ ← lift (newCell "sockets"); let _ ← lift (putCell "sockets" [k]); return .none
def CbGiven (k : V) (w : World) (s : S) (y : R V) : Prop := (k = .none → y = (.error (valueE "Neither host/port nor sock were specified"), s)) ∧ (¬k = .none → ReadP k "type" w s y fun t s => NeNum t 1 w s y fun t s => Truth t w s y fun b s => (b = true → RepW w y .whole k s fun r s => y = (.error (valueX (cs "A Stream Socket was expected, got " ++ r)), s)) ∧ (¬b = true → NewCell "sockets" w s y fun _ s => PutCell "sockets" [k] w s y fun _ s => y = (.ok (.none), s)))
theorem cbGiven_iff {k w s y} : CbGiven k w s y ↔ Gives (cbGiven k) w s y := by
  unfold CbGiven cbGiven; exact gives_if (gives_raise) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => neNum_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => repW_iff h) fun _ _ => gives_raise) (step_iff (fun _ h => newCell_iff h) fun _ _ => step_iff (fun _ h => putCell_iff h) fun _ _ => gives_pure))
def cbStart (v t : V) : L V := do let b ← lift (truthM t); if b = true then do let _ ← me v "_start_serving" [] []; let c ← fn "tasks.sleep" [.int 0] []; let _ ← awaitL c; return .none else return .none
def CbStart (v t : V) (w : World) (s : S) (y : R V) : Prop := Truth t w s y fun b s => (b = true → MethK v "_start_serving" [] [] w s y fun _ s => On (w.ask "tasks.sleep" [.int 0] s []) y fun c s => Awaited c w s y fun _ s => y = (.ok (.none), s)) ∧ (¬b = true → y = (.ok (.none), s))
theorem cbStart_iff {v t w s y} : CbStart v t w s y ↔ Gives (cbStart v t) w s y := by
  unfold CbStart cbStart; exact step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => awaited_iff fun _ _ => gives_pure) (gives_pure)
/-- The list sockets -/
def cbSocks (o h p f g k : V) (a : BindBy) : L V := do if h = .none ∧ p = .none then cbGiven k else do if k = .none then do let _ ← lift (newCell "sockets"); let i ← cbInfos o h p f g; cbBound a i else fail (valueE "host/port and sock can not be specified at the same time")
def CbSocks (o h p f g k : V) (a : BindBy) (w : World) (s : S) (y : R V) : Prop := (h = .none ∧ p = .none → CbGiven k w s y) ∧ (¬(h = .none ∧ p = .none) → (k = .none → NewCell "sockets" w s y fun _ s => Behind (CbInfos o h p f g w s) y fun i s => CbBound a i w s y) ∧ (¬k = .none → y = (.error (valueE "host/port and sock can not be specified at the same time"), s)))
theorem cbSocks_iff {o h p f g k a w s y} : CbSocks o h p f g k a w s y ↔ Gives (cbSocks o h p f g k a) w s y := by
  unfold CbSocks cbSocks; exact gives_if (cbGiven_iff) (gives_if (step_iff (fun _ h => newCell_iff h) fun _ _ => behind_iff (fun _ => cbInfos_iff) fun _ _ => cbBound_iff) (gives_raise))
/-- `if v is not None and ssl is None: raise ValueError(...)` -/
def cbOnlySsl (n : String) (v c : V) : L V := do if v ≠ .none ∧ c = .none then fail (valueX (cs n ++ cs " is only meaningful with ssl")) else return .none
def CbOnlySsl (n : String) (v c : V) (_ : World) (s : S) (y : R V) : Prop := (v ≠ .none ∧ c = .none → y = (.error (valueX (cs n ++ cs " is only meaningful with ssl")), s)) ∧ (¬(v ≠ .none ∧ c = .none) → y = (.ok (.none), s))
theorem cbOnlySsl_iff {n v c w s y} : CbOnlySsl n v c w s y ↔ Gives (cbOnlySsl n v c) w s y := by
  unfold CbOnlySsl cbOnlySsl; exact gives_if (gives_raise) (gives_pure)
/-- create_server(protocol_factory, host=None, port=None, *, family=AF_UNSPEC, flags=AI_PASSIVE, sock=None, backlog=100, ssl=None, reuse_address=None, reuse_port=None, keep_alive=None, ssl_handshake_timeout=None, ssl_shutdown_timeout=None, start_serving=True); six tells whether there is IPv6, and posix whether this is a POSIX platform that is no Cygwin. -/
def cbServe (a : ListenBy) : L V := do let h := dflt a.host .none; let p := dflt a.port .none; let f := dflt a.family (.int 0); let g := dflt a.flags (.int 1); let k := dflt a.sock .none; let n := dflt a.backlog (.int 100); let c := dflt a.ssl .none; let ra := dflt a.address .none; let rp := dflt a.reuse .none; let ka := dflt a.keep .none; let hs := dflt a.hand .none; let sh := dflt a.shut .none; let t := dflt a.start (.bool true); let i ← askF "isinstance" [c,cls "bool"] []; if i = true then fail (typeX (cs "ssl argument must be an SSLContext or None")) else do let _ ← cbOnlySsl "ssl_handshake_timeout" hs c; let _ ← cbOnlySsl "ssl_shutdown_timeout" sh c; let _ ← cdCheckSsl k; let _ ← cbSocks a.o h p f g k ⟨a.o, if ra = .none then .bool a.posix else ra, rp, ka, a.six⟩; let l ← lift (cellIs "sockets"); let _ ← forL (V.list l) () fun _ q => (do let _ ← me q "setblocking" [.bool false] []; return () : L Unit); let q ← lift (cellV "sockets"); let v ← fn "Server" [a.o,q,a.factory,c,n,hs,sh] []; let _ ← cbStart v t; let d ← flagL a.o "_debug"; if d = true then do let _ ← fn "logger.info" [st "%r is serving",v] []; return v else return v
def CbServe (a : ListenBy) (w : World) (s : S) (y : R V) : Prop := ∀ h, Arg a.host .none h → ∀ p, Arg a.port .none p → ∀ f, Arg a.family (.int 0) f → ∀ g, Arg a.flags (.int 1) g → ∀ k, Arg a.sock .none k → ∀ n, Arg a.backlog (.int 100) n → ∀ c, Arg a.ssl .none c → ∀ ra, Arg a.address .none ra → ∀ rp, Arg a.reuse .none rp → ∀ ka, Arg a.keep .none ka → ∀ hs, Arg a.hand .none hs → ∀ sh, Arg a.shut .none sh → ∀ t, Arg a.start (.bool true) t → Behind (AskF "isinstance" [c,cls "bool"] [] w s) y fun i s => (i = true → y = (.error (typeX (cs "ssl argument must be an SSLContext or None")), s)) ∧ (¬i = true → Behind (CbOnlySsl "ssl_handshake_timeout" hs c w s) y fun _ s => Behind (CbOnlySsl "ssl_shutdown_timeout" sh c w s) y fun _ s => Behind (CdCheckSsl k w s) y fun _ s => Behind (CbSocks a.o h p f g k ⟨a.o, if ra = .none then .bool a.posix else ra, rp, ka, a.six⟩ w s) y fun _ s => CellIs "sockets" w s y fun l s => For (V.list l) () (fun _ q s z' => MethK q "setblocking" [.bool false] [] w s z' fun _ s => z' = (.ok (()), s)) w s y fun _ s => CellV "sockets" w s y fun q s => On (w.ask "Server" [a.o,q,a.factory,c,n,hs,sh] s []) y fun v s => Behind (CbStart v t w s) y fun _ s => Behind (FlagL a.o "_debug" w s) y fun d s => (d = true → On (w.ask "logger.info" [st "%r is serving",v] s []) y fun _ s => y = (.ok (v), s)) ∧ (¬d = true → y = (.ok (v), s)))
theorem cbServe_iff {a w s y} : CbServe a w s y ↔ Gives (cbServe a) w s y := by
  unfold CbServe cbServe; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (behind_iff (fun _ => askF_iff) fun _ _ => gives_if (gives_raise) (behind_iff (fun _ => cbOnlySsl_iff) fun _ _ => behind_iff (fun _ => cbOnlySsl_iff) fun _ _ => behind_iff (fun _ => cdCheckSsl_iff) fun _ _ => behind_iff (fun _ => cbSocks_iff) fun _ _ => step_iff (fun _ h => cellIs_iff h) fun _ _ => for_iff (fun _ _ _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) fun _ _ => step_iff (fun _ h => cellV_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => cbStart_iff) fun _ _ => behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (gives_pure)))))))))))))))

/-! ### create_datagram_endpoint() (:1386-1518) -/
def cgAny : List V → L Bool
  | [] => return false
  | v :: l => do let b ← lift (truthM v); if b = true then return true else cgAny l
def CgAny (w : World) : List V → S → R Bool → Prop
  | [], s, y => y = (.ok false, s)
  | v :: l, s, y => Truth v w s y fun b s => (b = true → y = (.ok true, s)) ∧ (¬b = true → CgAny w l s y)
theorem cgAny_iff {w} : ∀ {l s y}, CgAny w l s y ↔ Gives (cgAny l) w s y
  | [], _, _ => gives_pure
  | _ :: _, _, _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if gives_pure cgAny_iff
def anyOf (l : List V) : L Bool := cgAny l
def AnyOf (l : List V) (w : World) (s : S) (y : R Bool) : Prop := CgAny w l s y
theorem anyOf_iff {l w s y} : AnyOf l w s y ↔ Gives (anyOf l) w s y := cgAny_iff
/-- `f'{k}={v}' for k, v in l if v` -/
def cgShown : List (String × V) → L (List T)
  | [] => return []
  | p :: l => do let b ← lift (truthM p.2); if b = true then (do let t ← lift (fmtA p.2); let r ← cgShown l; return (cs p.1 ++ (cs "=" ++ t)) :: r) else cgShown l
def CgShown (w : World) : List (String × V) → S → R (List T) → Prop
  | [], s, y => y = (.ok [], s)
  | p :: l, s, y => Truth p.2 w s y fun b s => (b = true → FmtA p.2 w s y fun t s => Behind (CgShown w l s) y fun r s => y = (.ok ((cs p.1 ++ (cs "=" ++ t)) :: r), s)) ∧ (¬b = true → CgShown w l s y)
theorem cgShown_iff {w} : ∀ {l s y}, CgShown w l s y ↔ Gives (cgShown l) w s y
  | [], _, _ => gives_pure
  | _ :: _, _, _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => fmtA_iff h) fun _ _ => behind_iff (fun _ => cgShown_iff) fun _ _ => gives_pure) cgShown_iff
def shownIn (l : List (String × V)) : L (List T) := inGen (cgShown l)
def ShownIn (l : List (String × V)) (w : World) (s : S) (y : R (List T)) : Prop := InGen (fun q => CgShown w l s q) y
theorem shownIn_iff {l w s y} : ShownIn l w s y ↔ Gives (shownIn l) w s y := inGen_iff fun _ => cgShown_iff
structure DgramBy where
  o : V
  factory : V
  local_ : Option V
  remote : Option V
  family : Option V
  proto : Option V
  flags : Option V
  reuse : Option V
  broad : Option V
  sock : Option V
structure PairBy where
  o : V
  local_ : V
  remote : V
  family : V
  proto : V
  flags : V
  reuse : V
  broad : V
def PairBy.named (a : PairBy) : List (String × V) := [("local_addr", a.local_), ("remote_addr", a.remote), ("family", a.family), ("proto", a.proto), ("flags", a.flags), ("reuse_port", a.reuse), ("allow_broadcast", a.broad)]
/-- The socket of the caller, to which nothing else may be said -/
def cgGiven (k : V) (a : PairBy) : L V := do let t ← rd k "type"; let t ← lift (eqZ t (.int 1)); let b ← lift (truthM t); if b = true then do let r ← lift (repA k); fail (valueX (cs "A datagram socket was expected, got " ++ r)) else do let b ← anyOf (a.named.map (·.2)); if b = true then do let l ← shownIn a.named; fail (valueX (cs "socket modifier keyword arguments can not be used when sock is specified. (" ++ (Ut.joinT (cs ", ") l ++ cs ")"))) else do let _ ← me k "setblocking" [.bool false] []; return .none
def CgGiven (k : V) (a : PairBy) (w : World) (s : S) (y : R V) : Prop := ReadP k "type" w s y fun t s => EqZ w y t (.int 1) s fun t s => Truth t w s y fun b s => (b = true → RepW w y .whole k s fun r s => y = (.error (valueX (cs "A datagram socket was expected, got " ++ r)), s)) ∧ (¬b = true → Behind (AnyOf (a.named.map (·.2)) w s) y fun b s => (b = true → Behind (ShownIn a.named w s) y fun l s => y = (.error (valueX (cs "socket modifier keyword arguments can not be used when sock is specified. (" ++ (Ut.joinT (cs ", ") l ++ cs ")"))), s)) ∧ (¬b = true → MethK k "setblocking" [.bool false] [] w s y fun _ s => y = (.ok (.none), s)))
theorem cgGiven_iff {k a w s y} : CgGiven k a w s y ↔ Gives (cgGiven k a) w s y := by
  unfold CgGiven cgGiven; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => eqZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => repW_iff h) fun _ _ => gives_raise) (behind_iff (fun _ => anyOf_iff) fun _ _ => gives_if (behind_iff (fun _ => shownIn_iff) fun _ _ => gives_raise) (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure))
/-- An address of a Unix socket is a text or None. -/
def cgText (v : V) : L V := do if v = .none then return .none else do let i ← askF "isinstance" [v,cls "str"] []; if i = true then return .none else fail (typeX (cs "string is expected"))
def CgText (v : V) (w : World) (s : S) (y : R V) : Prop := (v = .none → y = (.ok (.none), s)) ∧ (¬v = .none → Behind (AskF "isinstance" [v,cls "str"] [] w s) y fun i s => (i = true → y = (.ok (.none), s)) ∧ (¬i = true → y = (.error (typeX (cs "string is expected")), s)))
theorem cgText_iff {v w s y} : CgText v w s y ↔ Gives (cgText v) w s y := by
  unfold CgText cgText; exact gives_if (gives_pure) (behind_iff (fun _ => askF_iff) fun _ _ => gives_if (gives_pure) (gives_raise))
/-- `v[0] in (0, '\\x00')` -/
def cgAbstract (v : V) : L Bool := do let x ← lift (itemAt v 0); let e ← lift (eqZ (.int 0) x); let b ← lift (truthM e); if b = true then return true else do let e ← lift (eqZ (.str [0]) x); lift (truthM e) >>= fun b => return b
def CgAbstract (v : V) (w : World) (s : S) (y : R Bool) : Prop := ItemAt v 0 w s y fun x s => EqZ w y (.int 0) x s fun e s => Truth e w s y fun b s => (b = true → y = (.ok (true), s)) ∧ (¬b = true → EqZ w y (.str [0]) x s fun e s => Truth e w s y fun b s => y = (.ok (b), s))
theorem cgAbstract_iff {v w s y} : CgAbstract v w s y ↔ Gives (cgAbstract v) w s y := by
  unfold CgAbstract cgAbstract; exact step_iff (fun _ h => itemAt_iff h) fun _ _ => step_iff (fun _ h => eqZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => eqZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_pure)
/-- A socket file that was left behind is removed. -/
def cgStale (v : V) : L V := do match ← tryL (α := V) (do let z ← fn "os.stat" [v] []; let m ← rd z "st_mode"; let i ← askF "stat.S_ISSOCK" [m] []; if i = true then do let _ ← fn "os.remove" [v] []; return .none else return .none) ["OSError"] with | .inl e => (do if e.is "FileNotFoundError" = true then return .none else do let _ ← fn "logger.error" [st "Unable to check or remove stale UNIX socket %r: %r",v,excObj e] (handling e); return .none) | .inr _ => (return .none)
def CgStale (v : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => On (w.ask "os.stat" [v] s []) z' fun z s => ReadP z "st_mode" w s z' fun m s => Behind (AskF "stat.S_ISSOCK" [m] [] w s) z' fun i s => (i = true → On (w.ask "os.remove" [v] s []) z' fun _ s => z' = (.ok (.none), s)) ∧ (¬i = true → z' = (.ok (.none), s))) ["OSError"] y (fun e s => (e.is "FileNotFoundError" = true → y = (.ok (.none), s)) ∧ (¬(e.is "FileNotFoundError" = true) → On (w.ask "logger.error" [st "Unable to check or remove stale UNIX socket %r: %r",v,excObj e] s (handling e)) y fun _ s => y = (.ok (.none), s))) (fun _ s => y = (.ok (.none), s))
theorem cgStale_iff {v w s y} : CgStale v w s y ↔ Gives (cgStale v) w s y := by
  unfold CgStale cgStale; exact caught_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => askF_iff) fun _ _ => gives_if (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (gives_pure)) (fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure)) (fun _ _ => gives_pure)
def onePair (f p l r : V) : List V := [V.list [V.list [f, p], V.list [l, r]]]
def cgUnix (a : PairBy) : L (List V) := do let _ ← cgText a.local_; let _ ← cgText a.remote; let b ← lift (truthM a.local_); if b = true then do let b ← cgAbstract a.local_; if b = true then return onePair a.family a.proto a.local_ a.remote else do let _ ← cgStale a.local_; return onePair a.family a.proto a.local_ a.remote else return onePair a.family a.proto a.local_ a.remote
def CgUnix (a : PairBy) (w : World) (s : S) (y : R (List V)) : Prop := Behind (CgText a.local_ w s) y fun _ s => Behind (CgText a.remote w s) y fun _ s => Truth a.local_ w s y fun b s => (b = true → Behind (CgAbstract a.local_ w s) y fun b s => (b = true → y = (.ok (onePair a.family a.proto a.local_ a.remote), s)) ∧ (¬b = true → Behind (CgStale a.local_ w s) y fun _ s => y = (.ok (onePair a.family a.proto a.local_ a.remote), s))) ∧ (¬b = true → y = (.ok (onePair a.family a.proto a.local_ a.remote), s))
theorem cgUnix_iff {a w s y} : CgUnix a w s y ↔ Gives (cgUnix a) w s y := by
  unfold CgUnix cgUnix; exact behind_iff (fun _ => cgText_iff) fun _ _ => behind_iff (fun _ => cgText_iff) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (behind_iff (fun _ => cgAbstract_iff) fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => cgStale_iff) fun _ _ => gives_pure)) (gives_pure)
/-- The address x goes to the place i of the pair under the key k; a new key comes behind the others with [None, None]. -/
def putAt (k x : V) (i : Nat) : List V → List V
  | [] => [V.list [k, if i = 0 then V.list [x, .none] else V.list [.none, x]]]
  | p :: l => let m := p.members.getD []; let q := (nthV m 1).members.getD []
    if keyEq (nthV m 0) k = true then V.list [nthV m 0, if i = 0 then V.list [x, nthV q 1] else V.list [nthV q 0, x]] :: l else p :: putAt k x i l
/-- The addresses of v, the local one for i = 0 and the remote one for i = 1 -/
def cgJoin (a : PairBy) (v : V) (i : Nat) (t : List V) : L (List V) := do if v = .none then return t else do let z ← askF "isinstance" [v,cls "tuple"] []; if z = true then do let n ← lift (lenZ v); if n = 2 then do let r ← cdLook 2 a.o v a.family a.proto a.flags; (forL r t fun t x => (do let u ← lift (unpackS 5 x); let _ ← lift (asKey (V.list [nthV u 0, nthV u 2])); return putAt (V.list [nthV u 0, nthV u 2]) (nthV u 4) i t)) >>= fun t => return t else fail (typeX (cs "2-tuple is expected")) else fail (typeX (cs "2-tuple is expected"))
def CgJoin (a : PairBy) (v : V) (i : Nat) (t : List V) (w : World) (s : S) (y : R (List V)) : Prop := (v = .none → y = (.ok (t), s)) ∧ (¬v = .none → Behind (AskF "isinstance" [v,cls "tuple"] [] w s) y fun z s => (z = true → LenZ v w s y fun n s => (n = 2 → Behind (CdLook 2 a.o v a.family a.proto a.flags w s) y fun r s => For r t (fun t x s z' => UnpackS 5 x w s z' fun u s => AsKey (V.list [nthV u 0, nthV u 2]) w s z' fun _ s => z' = (.ok (putAt (V.list [nthV u 0, nthV u 2]) (nthV u 4) i t), s)) w s y fun t s => y = (.ok (t), s)) ∧ (¬n = 2 → y = (.error (typeX (cs "2-tuple is expected")), s))) ∧ (¬z = true → y = (.error (typeX (cs "2-tuple is expected")), s)))
theorem cgJoin_iff {a v i t w s y} : CgJoin a v i t w s y ↔ Gives (cgJoin a v i t) w s y := by
  unfold CgJoin cgJoin; exact gives_if (gives_pure) (behind_iff (fun _ => askF_iff) fun _ _ => gives_if (step_iff (fun _ h => lenZ_iff h) fun _ _ => gives_if (behind_iff (fun _ => cdLook_iff) fun _ _ => for_iff (fun _ _ _ _ => step_iff (fun _ h => unpackS_iff h) fun _ _ => step_iff (fun _ h => asKey_iff h) fun _ _ => gives_pure) fun _ _ => gives_pure) (gives_raise)) (gives_raise))
/-- `v and x is None` -/
def cgLacks (v x : V) : L Bool := do let b ← lift (truthM v); return b && decide (x = .none)
def CgLacks (v x : V) (w : World) (s : S) (y : R Bool) : Prop := Truth v w s y fun b s => y = (.ok (b && decide (x = .none)), s)
theorem cgLacks_iff {v x w s y} : CgLacks v x w s y ↔ Gives (cgLacks v x) w s y := by
  unfold CgLacks cgLacks; exact step_iff (fun _ h => truth_iff h) fun _ _ => gives_pure
/-- Whether the pair p has all addresses that are asked for -/
def cgFull (a : PairBy) (p : V) : L Bool := do let q := (nthV (p.members.getD []) 1).members.getD []; let b ← cgLacks a.local_ (nthV q 0); if b = true then return false else do let b ← cgLacks a.remote (nthV q 1); return !b
def CgFull (a : PairBy) (p : V) (w : World) (s : S) (y : R Bool) : Prop := (let q := (nthV (p.members.getD []) 1).members.getD []; Behind (CgLacks a.local_ (nthV q 0) w s) y fun b s => (b = true → y = (.ok (false), s)) ∧ (¬b = true → Behind (CgLacks a.remote (nthV q 1) w s) y fun b s => y = (.ok (!b), s)))
theorem cgFull_iff {a p w s y} : CgFull a p w s y ↔ Gives (cgFull a p) w s y := by
  unfold CgFull cgFull; exact behind_iff (fun _ => cgLacks_iff) fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => cgLacks_iff) fun _ _ => gives_pure)
def cgKeep (a : PairBy) : List V → L (List V)
  | [] => return []
  | p :: l => do let b ← cgFull a p; let r ← cgKeep a l; return if b = true then p :: r else r
def CgKeep (a : PairBy) (w : World) : List V → S → R (List V) → Prop
  | [], s, y => y = (.ok [], s)
  | p :: l, s, y => Behind (CgFull a p w s) y fun b s => Behind (CgKeep a w l s) y fun r s => y = (.ok (if b = true then p :: r else r), s)
theorem cgKeep_iff {a w} : ∀ {l s y}, CgKeep a w l s y ↔ Gives (cgKeep a l) w s y
  | [], _, _ => gives_pure
  | _ :: _, _, _ => behind_iff (fun _ => cgFull_iff) fun _ _ => behind_iff (fun _ => cgKeep_iff) fun _ _ => gives_pure
def keptIn (a : PairBy) (l : List V) : L (List V) := cgKeep a l
def KeptIn (a : PairBy) (l : List V) (w : World) (s : S) (y : R (List V)) : Prop := CgKeep a w l s y
theorem keptIn_iff {a l w s y} : KeptIn a l w s y ↔ Gives (keptIn a l) w s y := cgKeep_iff
def cgAll (a : PairBy) : L (List V) := do let t ← cgJoin a a.local_ 0 []; let t ← cgJoin a a.remote 1 t; let t ← keptIn a t; if t = [] then fail (valueE "can not get address information") else return t
def CgAll (a : PairBy) (w : World) (s : S) (y : R (List V)) : Prop := Behind (CgJoin a a.local_ 0 [] w s) y fun t s => Behind (CgJoin a a.remote 1 t w s) y fun t s => Behind (KeptIn a t w s) y fun t s => (t = [] → y = (.error (valueE "can not get address information"), s)) ∧ (¬(t = []) → y = (.ok (t), s))
theorem cgAll_iff {a w s y} : CgAll a w s y ↔ Gives (cgAll a) w s y := by
  unfold CgAll cgAll; exact behind_iff (fun _ => cgJoin_iff) fun _ _ => behind_iff (fun _ => cgJoin_iff) fun _ _ => behind_iff (fun _ => keptIn_iff) fun _ _ => gives_if (gives_raise) (gives_pure)
/-- `hasattr(socket, 'AF_UNIX') and f == socket.AF_UNIX` -/
def cgIsUnix (f : V) : L Bool := do let h ← askF "hasattr" [cls "socket",st "AF_UNIX"] []; if h = true then do let e ← lift (eqZ f (.int 1)); lift (truthM e) >>= fun b => return b else return false
def CgIsUnix (f : V) (w : World) (s : S) (y : R Bool) : Prop := Behind (AskF "hasattr" [cls "socket",st "AF_UNIX"] [] w s) y fun h s => (h = true → EqZ w y f (.int 1) s fun e s => Truth e w s y fun b s => y = (.ok (b), s)) ∧ (¬h = true → y = (.ok (false), s))
theorem cgIsUnix_iff {f w s y} : CgIsUnix f w s y ↔ Gives (cgIsUnix f) w s y := by
  unfold CgIsUnix cgIsUnix; exact behind_iff (fun _ => askF_iff) fun _ _ => gives_if (step_iff (fun _ h => eqZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_pure) (gives_pure)
/-- What is tried: ((family, proto), (local address, remote address)) -/
def cgPairs (a : PairBy) : L (List V) := do let b ← anyOf [a.local_, a.remote]; if b = true then do let b ← cgIsUnix a.family; if b = true then cgUnix a else cgAll a else do let e ← lift (eqZ a.family (.int 0)); let b ← lift (truthM e); if b = true then fail (valueE "unexpected address family") else return onePair a.family a.proto .none .none
def CgPairs (a : PairBy) (w : World) (s : S) (y : R (List V)) : Prop := Behind (AnyOf [a.local_, a.remote] w s) y fun b s => (b = true → Behind (CgIsUnix a.family w s) y fun b s => (b = true → CgUnix a w s y) ∧ (¬b = true → CgAll a w s y)) ∧ (¬b = true → EqZ w y a.family (.int 0) s fun e s => Truth e w s y fun b s => (b = true → y = (.error (valueE "unexpected address family"), s)) ∧ (¬b = true → y = (.ok (onePair a.family a.proto .none .none), s)))
theorem cgPairs_iff {a w s y} : CgPairs a w s y ↔ Gives (cgPairs a) w s y := by
  unfold CgPairs cgPairs; exact behind_iff (fun _ => anyOf_iff) fun _ _ => gives_if (behind_iff (fun _ => cgIsUnix_iff) fun _ _ => gives_if (cgUnix_iff) (cgAll_iff)) (step_iff (fun _ h => eqZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_raise) (gives_pure))
/-- The remote address r; without allow_broadcast the socket is connected to it. -/
def cgAim (a : PairBy) (k r : V) : L V := do let b ← lift (truthM a.remote); if b = true then do let b ← lift (truthM a.broad); if b = true then return r else do let c ← me a.o "sock_connect" [k,r] []; let _ ← awaitL c; return r else return .none
def CgAim (a : PairBy) (k r : V) (w : World) (s : S) (y : R V) : Prop := Truth a.remote w s y fun b s => (b = true → Truth a.broad w s y fun b s => (b = true → y = (.ok (r), s)) ∧ (¬b = true → MethK a.o "sock_connect" [k,r] [] w s y fun c s => Awaited c w s y fun _ s => y = (.ok (r), s))) ∧ (¬b = true → y = (.ok (.none), s))
theorem cgAim_iff {a k r w s y} : CgAim a k r w s y ↔ Gives (cgAim a k r) w s y := by
  unfold CgAim cgAim; exact step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => methK_iff' h) fun _ _ => awaited_iff fun _ _ => gives_pure)) (gives_pure)
def cgSet (a : PairBy) (k l r : V) : L V := do let b ← lift (truthM a.reuse); let _ ← whenL b (do let _ ← fn "_set_reuseport" [k] []; return ()); let _ ← cbFlag a.broad k [.int 1,.int 6,.int 1]; let _ ← me k "setblocking" [.bool false] []; let b ← lift (truthM a.local_); let _ ← whenL b (do let _ ← me k "bind" [l] []; return ()); cgAim a k r
def CgSet (a : PairBy) (k l r : V) (w : World) (s : S) (y : R V) : Prop := Truth a.reuse w s y fun b s => Behind (WhenL b (fun s z' => On (w.ask "_set_reuseport" [k] s []) z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => Behind (CbFlag a.broad k [.int 1,.int 6,.int 1] w s) y fun _ s => MethK k "setblocking" [.bool false] [] w s y fun _ s => Truth a.local_ w s y fun b s => Behind (WhenL b (fun s z' => MethK k "bind" [l] [] w s z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => CgAim a k r w s y
theorem cgSet_iff {a k l r w s y} : CgSet a k l r w s y ↔ Gives (cgSet a k l r) w s y := by
  unfold CgSet cgSet; exact step_iff (fun _ h => truth_iff h) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) fun _ _ => behind_iff (fun _ => cbFlag_iff) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) fun _ _ => cgAim_iff
/-- The socket k is closed; an OSError is kept, and the next address is tried. -/
def cgFell (k : V) (e : X) : L (X ⊕ V × V) := do let _ ← whenL (decide (k ≠ .none)) (do let _ ← me k "close" [] (handling e); return ()); if isOs e = true then return .inl e else fail e
def CgFell (k : V) (e : X) (w : World) (s : S) (y : R (X ⊕ V × V)) : Prop := Behind (WhenL (decide (k ≠ .none)) (fun s z' => MethK k "close" [] (handling e) w s z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => (isOs e = true → y = (.ok (.inl e), s)) ∧ (¬(isOs e = true) → y = (.error e, s))
theorem cgFell_iff {k e w s y} : CgFell k e w s y ↔ Gives (cgFell k e) w s y := by
  unfold CgFell cgFell; exact behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) fun _ _ => gives_if (gives_pure) (gives_raise)
/-- The socket and r_addr, or an OSError -/
def cgOne (a : PairBy) (p : V) : L (X ⊕ V × V) := do let m := p.members.getD []; let u := (nthV m 0).members.getD []; let q := (nthV m 1).members.getD []; match ← tryL (α := V) (fn "socket.socket" [] [(cs "family",nthV u 0),(cs "type",.int 2),(cs "proto",nthV u 1)] >>= fun k => return k) ["BaseException"] with | .inl e => (cgFell .none e) | .inr k => (do match ← tryL (α := V) (cgSet a k (nthV q 0) (nthV q 1) >>= fun r => return r) ["BaseException"] with | .inl e => (cgFell k e) | .inr r => (return .inr (k, r)))
def CgOne (a : PairBy) (p : V) (w : World) (s : S) (y : R (X ⊕ V × V)) : Prop := (let m := p.members.getD []; (let u := (nthV m 0).members.getD []; (let q := (nthV m 1).members.getD []; Caught (fun z' : R V => On (w.ask "socket.socket" [] s [(cs "family",nthV u 0),(cs "type",.int 2),(cs "proto",nthV u 1)]) z' fun k s => z' = (.ok (k), s)) ["BaseException"] y (fun e s => CgFell .none e w s y) (fun k s => Caught (fun z' : R V => Behind (CgSet a k (nthV q 0) (nthV q 1) w s) z' fun r s => z' = (.ok (r), s)) ["BaseException"] y (fun e s => CgFell k e w s y) (fun r s => y = (.ok (.inr (k, r)), s))))))
theorem cgOne_iff {a p w s y} : CgOne a p w s y ↔ Gives (cgOne a p) w s y := by
  unfold CgOne cgOne; exact caught_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (fun _ _ => cgFell_iff) (fun _ _ => caught_iff (fun _ => behind_iff (fun _ => cgSet_iff) fun _ _ => gives_pure) (fun _ _ => cgFell_iff) (fun _ _ => gives_pure))
/-- The pairs one after the other, until one gives a socket; behind the last one the first exception goes on. -/
def cgTry (a : PairBy) : Option X → List V → L (V × V)
  | some e, [] => fail e
  | none, [] => fail (builtinX "IndexError" ["LookupError"] (cs "list index out of range"))
  | f, p :: l => do match ← cgOne a p with | .inl e => cgTry a (some (f.getD e)) l | .inr z => return z
def CgTry (a : PairBy) (w : World) : Option X → List V → S → R (V × V) → Prop
  | some e, [], s, y => y = (.error e, s)
  | none, [], s, y => y = (.error (builtinX "IndexError" ["LookupError"] (cs "list index out of range")), s)
  | f, p :: l, s, y => Behind (CgOne a p w s) y fun z s => match z with | .inl e => CgTry a w (some (f.getD e)) l s y | .inr z => y = (.ok z, s)
theorem cgTry_iff {a w} : ∀ {l f s y}, CgTry a w f l s y ↔ Gives (cgTry a f l) w s y
  | [], some _, _, _ => gives_raise
  | [], none, _, _ => gives_raise
  | p :: l, f, s, y => by
    cases f <;> unfold CgTry cgTry <;> refine behind_iff (fun _ => cgOne_iff) fun z _ => ?_
    all_goals rcases z with e | z
    all_goals first | exact cgTry_iff | exact gives_pure
def tryAll (a : PairBy) (l : List V) : L (V × V) := cgTry a none l
def TryAll (a : PairBy) (l : List V) (w : World) (s : S) (y : R (V × V)) : Prop := CgTry a w none l s y
theorem tryAll_iff {a l w s y} : TryAll a l w s y ↔ Gives (tryAll a l) w s y := cgTry_iff
/-- The socket and r_addr -/
def cgSock (k : V) (a : PairBy) : L (V × V) := do if k = .none then do let l ← cgPairs a; tryAll a l else do let _ ← cgGiven k a; return (k, .none)
def CgSock (k : V) (a : PairBy) (w : World) (s : S) (y : R (V × V)) : Prop := (k = .none → Behind (CgPairs a w s) y fun l s => TryAll a l w s y) ∧ (¬k = .none → Behind (CgGiven k a w s) y fun _ s => y = (.ok ((k, .none)), s))
theorem cgSock_iff {k a w s y} : CgSock k a w s y ↔ Gives (cgSock k a) w s y := by
  unfold CgSock cgSock; exact gives_if (behind_iff (fun _ => cgPairs_iff) fun _ _ => tryAll_iff) (behind_iff (fun _ => cgGiven_iff) fun _ _ => gives_pure)
def cgTell (l r t p : V) : L V := do let b ← lift (truthM l); if b = true then do let _ ← fn "logger.info" [st "Datagram endpoint local_addr=%r remote_addr=%r created: (%r, %r)",l,r,t,p] []; return .none else do let _ ← fn "logger.debug" [st "Datagram endpoint remote_addr=%r created: (%r, %r)",r,t,p] []; return .none
def CgTell (l r t p : V) (w : World) (s : S) (y : R V) : Prop := Truth l w s y fun b s => (b = true → On (w.ask "logger.info" [st "Datagram endpoint local_addr=%r remote_addr=%r created: (%r, %r)",l,r,t,p] s []) y fun _ s => y = (.ok (.none), s)) ∧ (¬b = true → On (w.ask "logger.debug" [st "Datagram endpoint remote_addr=%r created: (%r, %r)",r,t,p] s []) y fun _ s => y = (.ok (.none), s))
theorem cgTell_iff {l r t p w s y} : CgTell l r t p w s y ↔ Gives (cgTell l r t p) w s y := by
  unfold CgTell cgTell; exact step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure)
/-- create_datagram_endpoint(protocol_factory, local_addr=None, remote_addr=None, *, family=0, proto=0, flags=0, reuse_port=None, allow_broadcast=None, sock=None) -/
def cgOpen (a : DgramBy) : L V := do let l := dflt a.local_ .none; let r := dflt a.remote .none; let f := dflt a.family (.int 0); let q := dflt a.proto (.int 0); let g := dflt a.flags (.int 0); let u := dflt a.reuse .none; let b := dflt a.broad .none; let k := dflt a.sock .none; let z ← cgSock k ⟨a.o, l, r, f, q, g, u, b⟩; let p ← app a.factory [] []; let c ← me a.o "create_future" [] []; let t ← me a.o "_make_datagram_transport" [z.1,p,z.2,c] []; let d ← flagL a.o "_debug"; let _ ← whenL d (do let _ ← cgTell l r t p; return ()); let _ ← waitOr t c; return V.list [t, p]
def CgOpen (a : DgramBy) (w : World) (s : S) (y : R V) : Prop := ∀ l, Arg a.local_ .none l → ∀ r, Arg a.remote .none r → ∀ f, Arg a.family (.int 0) f → ∀ q, Arg a.proto (.int 0) q → ∀ g, Arg a.flags (.int 0) g → ∀ u, Arg a.reuse .none u → ∀ b, Arg a.broad .none b → ∀ k, Arg a.sock .none k → Behind (CgSock k ⟨a.o, l, r, f, q, g, u, b⟩ w s) y fun z s => Called a.factory [] [] w s y fun p s => MethK a.o "create_future" [] [] w s y fun c s => MethK a.o "_make_datagram_transport" [z.1,p,z.2,c] [] w s y fun t s => Behind (FlagL a.o "_debug" w s) y fun d s => Behind (WhenL d (fun s z' => Behind (CgTell l r t p w s) z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => Behind (WaitOr t c w s) y fun _ s => y = (.ok (V.list [t, p]), s)
theorem cgOpen_iff {a w s y} : CgOpen a w s y ↔ Gives (cgOpen a) w s y := by
  unfold CgOpen cgOpen; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (behind_iff (fun _ => cgSock_iff) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => behind_iff (fun _ => flagL_iff) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => behind_iff (fun _ => cgTell_iff) fun _ _ => gives_pure) fun _ _ => behind_iff (fun _ => waitOr_iff) fun _ _ => gives_pure))))))))

/-! ### The loops that read a file (:970-991, 1301-1324) -/
structure ReadBy where
  o : V
  to_ : V
  file : V
  offset : V
  count : V
/-- `min(a, b)` -/
def ckMin (a b : V) : L V := do let l ← lift (ltZ b a); let l ← lift (truthM l); if l = true then return b else return a
def CkMin (a b : V) (w : World) (s : S) (y : R V) : Prop := LtZ b a w s y fun l s => Truth l w s y fun l s => (l = true → y = (.ok (b), s)) ∧ (¬l = true → y = (.ok (a), s))
theorem ckMin_iff {a b w s y} : CkMin a b w s y ↔ Gives (ckMin a b) w s y := by
  unfold CkMin ckMin; exact step_iff (fun _ h => ltZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (gives_pure)
def partV (n : V) : V := V.list [cls "slice", .none, n, .none]
/-- The file is set to its place; the size of a block and the buffer. -/
def ckStart (a : ReadBy) (m : Int) : L (V × V) := do let z ← tryA a.file "seek"; let _ ← whenL z.isSome (do let _ ← me a.file "seek" [a.offset] []; return ()); let b ← lift (truthM a.count); if b = true then do let n ← ckMin a.count (.int m); let f ← fn "bytearray" [n] []; return (n, f) else do let f ← fn "bytearray" [.int m] []; return (.int m, f)
def CkStart (a : ReadBy) (m : Int) (w : World) (s : S) (y : R (V × V)) : Prop := Behind (TryA a.file "seek" w s) y fun z s => Behind (WhenL z.isSome (fun s z' => MethK a.file "seek" [a.offset] [] w s z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => Truth a.count w s y fun b s => (b = true → Behind (CkMin a.count (.int m) w s) y fun n s => On (w.ask "bytearray" [n] s []) y fun f s => y = (.ok ((n, f)), s)) ∧ (¬b = true → On (w.ask "bytearray" [.int m] s []) y fun f s => y = (.ok ((.int m, f)), s))
theorem ckStart_iff {a m w s y} : CkStart a m w s y ↔ Gives (ckStart a m) w s y := by
  unfold CkStart ckStart; exact behind_iff (fun _ => tryA_iff) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (behind_iff (fun _ => ckMin_iff) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure)
/-- The size of the next block, and whether there is none -/
def ckSize (c n t : V) : L (V × Bool) := do let b ← lift (truthM c); if b = true then do let d ← lift (subM c t); let n ← ckMin d n; let l ← lift (loM n (.int 0)); let b ← lift (truthM l); return (n, b) else return (n, false)
def CkSize (c n t : V) (w : World) (s : S) (y : R (V × Bool)) : Prop := Truth c w s y fun b s => (b = true → SubAt c t w s y fun d s => Behind (CkMin d n w s) y fun n s => LoM n (.int 0) w s y fun l s => Truth l w s y fun b s => y = (.ok ((n, b)), s)) ∧ (¬b = true → y = (.ok ((n, false)), s))
theorem ckSize_iff {c n t w s y} : CkSize c n t w s y ↔ Gives (ckSize c n t) w s y := by
  unfold CkSize ckSize; exact step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => subAt_iff h) fun _ _ => behind_iff (fun _ => ckMin_iff) fun _ _ => step_iff (fun _ h => loM_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_pure) (gives_pure)
/-- The part of the buffer that was read into, and how much -/
def ckRead (a : ReadBy) (f n : V) : L (V × V) := do let v ← fn "memoryview" [f] []; let v ← fn "[]" [v,partV n] []; let g ← rd a.o "run_in_executor"; let r ← rd a.file "readinto"; let c ← app g [.none,r,v] []; let r ← awaitL c; return (v, r)
def CkRead (a : ReadBy) (f n : V) (w : World) (s : S) (y : R (V × V)) : Prop := On (w.ask "memoryview" [f] s []) y fun v s => On (w.ask "[]" [v,partV n] s []) y fun v s => ReadP a.o "run_in_executor" w s y fun g s => ReadP a.file "readinto" w s y fun r s => Called g [.none,r,v] [] w s y fun c s => Awaited c w s y fun r s => y = (.ok ((v, r)), s)
theorem ckRead_iff {a f n w s y} : CkRead a f n w s y ↔ Gives (ckRead a f n) w s y := by
  unfold CkRead ckRead; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => awaited_iff fun _ _ => gives_pure
/-- `await self.sock_sendall(sock, view[:read])` -/
def ckSockSend (a : ReadBy) (v r : V) : L V := do let f ← rd a.o "sock_sendall"; let x ← fn "[]" [v,partV r] []; let c ← app f [a.to_,x] []; let _ ← awaitL c; return .none
def CkSockSend (a : ReadBy) (v r : V) (w : World) (s : S) (y : R V) : Prop := ReadP a.o "sock_sendall" w s y fun f s => On (w.ask "[]" [v,partV r] s []) y fun x s => Called f [a.to_,x] [] w s y fun c s => Awaited c w s y fun _ s => y = (.ok (.none), s)
theorem ckSockSend_iff {a v r w s y} : CkSockSend a v r w s y ↔ Gives (ckSockSend a v r) w s y := by
  unfold CkSockSend ckSockSend; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => awaited_iff fun _ _ => gives_pure
/-- `transp.write(view[:read])` and `await proto.drain()`; q is proto. -/
def ckWireSend (q : V) (a : ReadBy) (v r : V) : L V := do let f ← rd a.to_ "write"; let x ← fn "[]" [v,partV r] []; let _ ← app f [x] []; let c ← me q "drain" [] []; let _ ← awaitL c; return .none
def CkWireSend (q : V) (a : ReadBy) (v r : V) (w : World) (s : S) (y : R V) : Prop := ReadP a.to_ "write" w s y fun f s => On (w.ask "[]" [v,partV r] s []) y fun x s => Called f [x] [] w s y fun _ s => MethK q "drain" [] [] w s y fun c s => Awaited c w s y fun _ s => y = (.ok (.none), s)
theorem ckWireSend_iff {q a v r w s y} : CkWireSend q a v r w s y ↔ Gives (ckWireSend q a v r) w s y := by
  unfold CkWireSend ckWireSend; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => awaited_iff fun _ _ => gives_pure
/-- One block, for the size z.1 and the sum z.2; q is the protocol of a transport, and none for a socket. -/
def ckOne (q : Option V) (a : ReadBy) (f : V) (z : V × V) : L (V × V ⊕ V) := do let n ← ckSize a.count z.1 z.2; if n.2 = true then return .inr z.2 else do let v ← ckRead a f n.1; let b ← lift (truthM v.2); if b = true then optL q (fun p => (do let _ ← ckWireSend p a v.1 v.2; let t ← lift (plusM "+=" z.2 v.2); return .inl (n.1, t))) (do let _ ← ckSockSend a v.1 v.2; let t ← lift (plusM "+=" z.2 v.2); return .inl (n.1, t)) else return .inr z.2
def CkOne (q : Option V) (a : ReadBy) (f : V) (z : V × V) (w : World) (s : S) (y : R (V × V ⊕ V)) : Prop := Behind (CkSize a.count z.1 z.2 w s) y fun n s => (n.2 = true → y = (.ok (.inr z.2), s)) ∧ (¬n.2 = true → Behind (CkRead a f n.1 w s) y fun v s => Truth v.2 w s y fun b s => (b = true → (∀ p, q = some p → Behind (CkWireSend p a v.1 v.2 w s) y fun _ s => PlusAt "+=" z.2 v.2 w s y fun t s => y = (.ok (.inl (n.1, t)), s)) ∧ (q = none → Behind (CkSockSend a v.1 v.2 w s) y fun _ s => PlusAt "+=" z.2 v.2 w s y fun t s => y = (.ok (.inl (n.1, t)), s))) ∧ (¬b = true → y = (.ok (.inr z.2), s)))
theorem ckOne_iff {q a f z w s y} : CkOne q a f z w s y ↔ Gives (ckOne q a f z) w s y := by
  unfold CkOne ckOne; exact behind_iff (fun _ => ckSize_iff) fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => ckRead_iff) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (optL_iff (fun _ => behind_iff (fun _ => ckWireSend_iff) fun _ _ => step_iff (fun _ h => plusAt_iff h) fun _ _ => gives_pure) (behind_iff (fun _ => ckSockSend_iff) fun _ _ => step_iff (fun _ h => plusAt_iff h) fun _ _ => gives_pure)) (gives_pure))
/-- One turn of the loop. An exception ends it, with the sum of the turns before. -/
def ckTurn (c : Option V × ReadBy × V) (z : V × V) : L ((V × V) ⊕ (Option X × V)) := do match ← tryL (α := ((V × V) ⊕ V)) (ckOne c.1 c.2.1 c.2.2 z >>= fun r => return r) ["BaseException"] with | .inl e => (return .inr (some e, z.2)) | .inr r => (return (match r with | .inl z => .inl z | .inr t => .inr (none, t)))
def CkTurn (c : Option V × ReadBy × V) (w : World) (z : V × V) (s : S) (y : R ((V × V) ⊕ (Option X × V))) : Prop := Caught (fun z' : R ((V × V) ⊕ V) => Behind (CkOne c.1 c.2.1 c.2.2 z w s) z' fun r s => z' = (.ok (r), s)) ["BaseException"] y (fun e s => y = (.ok (.inr (some e, z.2)), s)) (fun r s => y = (.ok ((match r with | .inl z => .inl z | .inr t => .inr (none, t))), s))
theorem ckTurn_iff {c w z s y} : CkTurn c w z s y ↔ Gives (ckTurn c z) w s y := by
  unfold CkTurn ckTurn; exact caught_iff (fun _ => behind_iff (fun _ => ckOne_iff) fun _ _ => gives_pure) (fun _ _ => gives_pure) (fun _ _ => gives_pure)
/-- `if total_sent > 0 and hasattr(file, 'seek'): file.seek(offset + total_sent)` -/
def ckBack (a : ReadBy) (t : V) (h : List (T × V)) : L V := do let g ← lift (gtZ t (.int 0)); let b ← lift (truthM g); if b = true then do let z ← tryA a.file "seek"; if z.isSome = true then do let f ← rd a.file "seek"; let p ← lift (plusM "+" a.offset t); let _ ← app f [p] h; return .none else return .none else return .none
def CkBack (a : ReadBy) (t : V) (h : List (T × V)) (w : World) (s : S) (y : R V) : Prop := GtZ t (.int 0) w s y fun g s => Truth g w s y fun b s => (b = true → Behind (TryA a.file "seek" w s) y fun z s => (z.isSome = true → ReadP a.file "seek" w s y fun f s => PlusAt "+" a.offset t w s y fun p s => Called f [p] h w s y fun _ s => y = (.ok (.none), s)) ∧ (¬z.isSome = true → y = (.ok (.none), s))) ∧ (¬b = true → y = (.ok (.none), s))
theorem ckBack_iff {a t h w s y} : CkBack a t h w s y ↔ Gives (ckBack a t h) w s y := by
  unfold CkBack ckBack; exact step_iff (fun _ h => gtZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (behind_iff (fun _ => tryA_iff) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => plusAt_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure) (gives_pure)) (gives_pure)
/-- _sock_sendfile_fallback(sock, file, offset, count) -/
def ckSock (a : ReadBy) : L V := do let n ← ckStart a 262144; let r ← loop (ckTurn (none, a, n.2)) (n.1, .int 0); optL r.1 (fun e => (do let _ ← ckBack a r.2 (handling e); fail e)) (do let _ ← ckBack a r.2 []; return r.2)
def CkSock (a : ReadBy) (w : World) (s : S) (y : R V) : Prop := Behind (CkStart a 262144 w s) y fun n s => Behind (Runs (CkTurn (none, a, n.2) w) (n.1, .int 0) s) y fun r s => (∀ e, r.1 = some e → Behind (CkBack a r.2 (handling e) w s) y fun _ s => y = (.error e, s)) ∧ (r.1 = none → Behind (CkBack a r.2 [] w s) y fun _ s => y = (.ok (r.2), s))
theorem ckSock_iff {a w s y} : CkSock a w s y ↔ Gives (ckSock a) w s y := by
  unfold CkSock ckSock; exact behind_iff (fun _ => ckStart_iff) fun _ _ => behind_iff (fun _ => gives_loop (At := CkTurn _ w) (step := ckTurn _) fun _ _ _ => ckTurn_iff) fun _ _ => optL_iff (fun _ => behind_iff (fun _ => ckBack_iff) fun _ _ => gives_raise) (behind_iff (fun _ => ckBack_iff) fun _ _ => gives_pure)
/-- _sendfile_fallback(transp, file, offset, count) -/
def ckWire (a : ReadBy) : L V := do let n ← ckStart a 16384; let q ← fn "_SendfileFallbackProtocol" [a.to_] []; let r ← loop (ckTurn (some q, a, n.2)) (n.1, .int 0); optL r.1 (fun e => (do let _ ← ckBack a r.2 (handling e); let c ← me q "restore" [] (handling e); let _ ← awaitIn c e; fail e)) (do let _ ← ckBack a r.2 []; let c ← me q "restore" [] []; let _ ← awaitL c; return r.2)
def CkWire (a : ReadBy) (w : World) (s : S) (y : R V) : Prop := Behind (CkStart a 16384 w s) y fun n s => On (w.ask "_SendfileFallbackProtocol" [a.to_] s []) y fun q s => Behind (Runs (CkTurn (some q, a, n.2) w) (n.1, .int 0) s) y fun r s => (∀ e, r.1 = some e → Behind (CkBack a r.2 (handling e) w s) y fun _ s => MethK q "restore" [] (handling e) w s y fun c s => Behind (AwaitIn c e w s) y fun _ s => y = (.error e, s)) ∧ (r.1 = none → Behind (CkBack a r.2 [] w s) y fun _ s => MethK q "restore" [] [] w s y fun c s => Awaited c w s y fun _ s => y = (.ok (r.2), s))
theorem ckWire_iff {a w s y} : CkWire a w s y ↔ Gives (ckWire a) w s y := by
  unfold CkWire ckWire; exact behind_iff (fun _ => ckStart_iff) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => gives_loop (At := CkTurn _ w) (step := ckTurn _) fun _ _ _ => ckTurn_iff) fun _ _ => optL_iff (fun _ => behind_iff (fun _ => ckBack_iff) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => behind_iff (fun _ => awaitIn_iff) fun _ _ => gives_raise) (behind_iff (fun _ => ckBack_iff) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => awaited_iff fun _ _ => gives_pure)
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

