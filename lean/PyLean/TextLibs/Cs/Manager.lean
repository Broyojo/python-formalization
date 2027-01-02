import PyLean.TextLibs.Cs.Server

/-! Lib/multiprocessing/managers.py:476-749: BaseManager and ProcessLocalSet. State.INITIAL is 0, State.STARTED is 1 and State.SHUTDOWN is 2 (:476-480). -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs

open PyLean PyLean.CoreLibs.Cli Cn
open PyLean.TextLibs.Bd (T)
open PyLean.Binary64 (F64)


structure MgrInit where
  self : V
  address : Option V := none
  authkey : Option V := none
  serializer : Option V := none
  ctx : Option V := none
  timeout : Option V := none

/-- What follows the key k (:506-513) -/
def mgrRest (o ad k se c t : V) : L V := do let _ ← sets o "_address" ad; let k ← fn "process.AuthenticationString" [k] []; let _ ← sets o "_authkey" k; let u ← fn "State" [] []; let _ ← sets o "_state" u; let u ← rd o "_state"; let _ ← sets u "value" (.int 0); let _ ← sets o "_serializer" se; let p ← lift (itemGet (cls "listener_client") se); let l ← unpackL 2 p; let _ ← sets o "_Listener" (l.getD 0 .none); let _ ← sets o "_Client" (l.getD 1 .none); do if (← is c) = true then do let _ ← sets o "_ctx" c; let _ ← sets o "_shutdown_timeout" t; return V.none else do let c ← fn "get_context" [] []; let _ ← sets o "_ctx" c; let _ ← sets o "_shutdown_timeout" t; return V.none
def MgrRestAt (o ad k se c t : V) (w : World) (s : S) (y : R V) : Prop := Put o "_address" ad w s y fun s => On (w.ask "process.AuthenticationString" [k] s []) y fun k s => Put o "_authkey" k w s y fun s => On (w.ask "State" [] s []) y fun u s => Put o "_state" u w s y fun s => ReadP o "_state" w s y fun u s => Put u "value" (.int 0) w s y fun s => Put o "_serializer" se w s y fun s => ItemGet (cls "listener_client") se w s y fun p s => Unpacks 2 p w s y fun l s => Put o "_Listener" (l.getD 0 .none) w s y fun s => Put o "_Client" (l.getD 1 .none) w s y fun s => Truth c w s y fun b0 s => (b0 = true → Put o "_ctx" c w s y fun s => Put o "_shutdown_timeout" t w s y fun s => y = (.ok V.none, s)) ∧ (¬b0 = true → On (w.ask "get_context" [] s []) y fun c s => Put o "_ctx" c w s y fun s => Put o "_shutdown_timeout" t w s y fun s => y = (.ok V.none, s))
theorem mgrRest_iff {o ad k se c t w s y} : MgrRestAt o ad k se c t w s y ↔ Gives (mgrRest o ad k se c t) w s y := by unfold MgrRestAt mgrRest; cz

/-- BaseManager.__init__ (:502-513) -/
def mgrInit (a : MgrInit) : L V := do let ad := dflt a.address .none; let k := dflt a.authkey .none; let se := dflt a.serializer (.str (cs "pickle")); let c := dflt a.ctx .none; let t := dflt a.timeout (fltV (F64.ofInt 1)); if k = .none then do let p ← fn "process.current_process" [] []; let k ← rd p "authkey"; mgrRest a.self ad k se c t else mgrRest a.self ad k se c t
def MgrInitAt (a : MgrInit) (w : World) (s : S) (y : R V) : Prop := ∀ ad, Arg a.address .none ad → ∀ k, Arg a.authkey .none k → ∀ se, Arg a.serializer (.str (cs "pickle")) se → ∀ c, Arg a.ctx .none c → ∀ t, Arg a.timeout (fltV (F64.ofInt 1)) t → (k = .none → On (w.ask "process.current_process" [] s []) y fun p s => ReadP p "authkey" w s y fun k s => MgrRestAt a.self ad k se c t w s y) ∧ (¬(k = .none) → MgrRestAt a.self ad k se c t w s y)
theorem mgrInit_iff {a w s y} : MgrInitAt a w s y ↔ Gives (mgrInit a) w s y := by unfold MgrInitAt mgrInit; rw [one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff]; repeat' (first | cz1 | exact mgrRest_iff | refine behind_iff (fun _ => mgrRest_iff) fun _ _ => ?_)

/-- The refusal of get_server() and start() when the state is not INITIAL (:520-526 and :544-550): _state.value is read again for each comparison and for the text. -/
def stateX (o : V) : L V := do let v ← rd o "_state"; let v ← rd v "value"; let e ← lift (eqM v (.int 1)); do if (← is e) = true then fail (builtinX "ProcessError" [] (cs "Already started server")) else do let v ← rd o "_state"; let v ← rd v "value"; let e ← lift (eqM v (.int 2)); do if (← is e) = true then fail (builtinX "ProcessError" [] (cs "Manager has shut down")) else do let v ← rd o "_state"; let v ← rd v "value"; let r ← lift (repA v); fail (builtinX "ProcessError" [] (cs "Unknown state " ++ (r)))
def StateXAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_state" w s y fun v s => ReadP v "value" w s y fun v s => Compared v (.int 1) w s y fun e s => Truth e w s y fun b2 s => (b2 = true → y = (.error (builtinX "ProcessError" [] (cs "Already started server")), s)) ∧ (¬b2 = true → ReadP o "_state" w s y fun v s => ReadP v "value" w s y fun v s => Compared v (.int 2) w s y fun e s => Truth e w s y fun b1 s => (b1 = true → y = (.error (builtinX "ProcessError" [] (cs "Manager has shut down")), s)) ∧ (¬b1 = true → ReadP o "_state" w s y fun v s => ReadP v "value" w s y fun v s => RepW w y .whole v s fun r s => y = (.error (builtinX "ProcessError" [] (cs "Unknown state " ++ (r))), s)))
theorem stateX_iff {o w s y} : StateXAt o w s y ↔ Gives (stateX o) w s y := by unfold StateXAt stateX; cz

/-- get_server (:515-528) -/
def getServer (o : V) : L V := do let v ← rd o "_state"; let v ← rd v "value"; let e ← lift (Ut.neM v (.int 0)); do if (← is e) = true then stateX o else do let r ← rd o "_registry"; let a ← rd o "_address"; let k ← rd o "_authkey"; let z ← rd o "_serializer"; let v ← fn "Server" [r, a, k, z] []; return v
def GetServerAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_state" w s y fun v s => ReadP v "value" w s y fun v s => NotSame v (.int 0) w s y fun e s => Truth e w s y fun b3 s => (b3 = true → StateXAt o w s y) ∧ (¬b3 = true → ReadP o "_registry" w s y fun r s => ReadP o "_address" w s y fun a s => ReadP o "_authkey" w s y fun k s => ReadP o "_serializer" w s y fun z s => On (w.ask "Server" [r, a, k, z] s []) y fun v s => y = (.ok v, s))
theorem getServer_iff {o w s y} : GetServerAt o w s y ↔ Gives (getServer o) w s y := by unfold GetServerAt getServer; repeat' (first | cz1 | exact stateX_iff | refine behind_iff (fun _ => stateX_iff) fun _ _ => ?_)

/-- connect (:530-537): the connection is not closed. -/
def connectM (o : V) : L V := do let z ← rd o "_serializer"; let p ← lift (itemGet (cls "listener_client") z); let l ← unpackL 2 p; let a ← rd o "_address"; let k ← rd o "_authkey"; let c ← app (l.getD 1 .none) [a] [(cs "authkey", k)]; let _ ← fn "dispatch" [c, .none, (.str (cs "dummy"))] []; let u ← rd o "_state"; let _ ← sets u "value" (.int 1); return V.none
def ConnectMAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_serializer" w s y fun z s => ItemGet (cls "listener_client") z w s y fun p s => Unpacks 2 p w s y fun l s => ReadP o "_address" w s y fun a s => ReadP o "_authkey" w s y fun k s => Called (l.getD 1 .none) [a] [(cs "authkey", k)] w s y fun c s => On (w.ask "dispatch" [c, .none, (.str (cs "dummy"))] s []) y fun _ s => ReadP o "_state" w s y fun u s => Put u "value" (.int 1) w s y fun s => y = (.ok V.none, s)
theorem connectM_iff {o w s y} : ConnectMAt o w s y ↔ Gives (connectM o) w s y := by unfold ConnectMAt connectM; cz

/-- `callable(v)`: an object is asked, and no other value can be called. -/
def canCall (v : V) : M Bool := if isObj v = true then do truthM (← call "callable" [v]) else return false
def CanCall {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := (isObj v = true → On (w.ask "callable" [v] s) y fun b s => Truth b w s y K) ∧ (¬isObj v = true → K false s)
theorem canCall_iff {β : Type} {v w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : CanCall v w s y K ↔ y = Then (canCall v w s) k := by
  unfold CanCall canCall; rw [ite_run, then_ite, bind_run, then_then]; exact if_iff (on_iff fun _ _ => truth_iff h) (h _ _)
theorem hasT_step {β : Type} {o : V} {t : T} {w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Ut.HasT o t w s y K ↔ y = Then (Ut.hasT o t w s) k := Ut.hasT_iff h
macro_rules | `(tactic| cz1) => `(tactic| first
  | with_reducible refine step_iff (fun _ h => canCall_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => hasT_step h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => getOr_iff h) fun _ _ => ?_)

/-- One text of `str(i) for i in ...`: a StopIteration of str() leaves the generator as RuntimeError. -/
def oneName (l : List T) (i : V) : L (List T) := do match ← tryL (do let t ← lift (strA i); return t) ["StopIteration"] with | .inl _e => (fail (builtinX "RuntimeError" [] (cs "generator raised StopIteration"))) | .inr t => (return (l ++ [t]))
def OneNameAt (l : List T) (i : V) (w : World) (s : S) (y : R (List T)) : Prop := Caught (fun z4 : R T => StrA i w s z4 fun t s => z4 = (.ok t, s)) ["StopIteration"] y (fun _e s => y = (.error (builtinX "RuntimeError" [] (cs "generator raised StopIteration")), s)) fun t s => y = (.ok (l ++ [t]), s)
theorem oneName_iff {l i w s y} : OneNameAt l i w s y ↔ Gives (oneName l i) w s y := by unfold OneNameAt oneName; cz

/-- The new process (:555-580); i is initializer and g initargs. -/
def startWith (o i g : V) : L V := do let p ← fn "connection.Pipe" [] [(cs "duplex", (.bool false))]; let p ← unpackL 2 p; let c ← rd o "_ctx"; let f ← rd c "Process"; let t ← fn "type" [o] []; let t ← rd t "_run_server"; let r ← rd o "_registry"; let a ← rd o "_address"; let k ← rd o "_authkey"; let z ← rd o "_serializer"; let q ← app f [] [(cs "target", t), (cs "args", V.list [r, a, k, z, p.getD 1 .none, i, g])]; let _ ← sets o "_process" q; let q ← rd o "_process"; let n ← rd q "_identity"; let l ← forL n [] (fun l i => oneName l i); let t ← fn "type" [o] []; let t ← rd t "__name__"; let t ← lift (plusM "+" t (.str (cs "-"))); let t ← lift (plusM "+" t (.str (joinT (cs ":") l))); let q ← rd o "_process"; let _ ← sets q "name" t; let q ← rd o "_process"; let _ ← me q "start" [] []; let _ ← me (p.getD 1 .none) "close" [] []; let a ← me (p.getD 0 .none) "recv" [] []; let _ ← sets o "_address" a; let _ ← me (p.getD 0 .none) "close" [] []; let u ← rd o "_state"; let _ ← sets u "value" (.int 1); let t ← fn "type" [o] []; let f ← rd t "_finalize_manager"; let q ← rd o "_process"; let a ← rd o "_address"; let k ← rd o "_authkey"; let u ← rd o "_state"; let c ← rd o "_Client"; let m ← rd o "_shutdown_timeout"; let f ← fn "util.Finalize" [o, f] [(cs "args", V.list [q, a, k, u, c, m]), (cs "exitpriority", .int 0)]; let _ ← sets o "shutdown" f; return V.none
def StartWithAt (o i g : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "connection.Pipe" [] s [(cs "duplex", (.bool false))]) y fun p s => Unpacks 2 p w s y fun p s => ReadP o "_ctx" w s y fun c s => ReadP c "Process" w s y fun f s => On (w.ask "type" [o] s []) y fun t s => ReadP t "_run_server" w s y fun t s => ReadP o "_registry" w s y fun r s => ReadP o "_address" w s y fun a s => ReadP o "_authkey" w s y fun k s => ReadP o "_serializer" w s y fun z s => Called f [] [(cs "target", t), (cs "args", V.list [r, a, k, z, p.getD 1 .none, i, g])] w s y fun q s => Put o "_process" q w s y fun s => ReadP o "_process" w s y fun q s => ReadP q "_identity" w s y fun n s => For n [] (fun l i s (z5 : R (List T)) => OneNameAt l i w s z5) w s y fun l s => On (w.ask "type" [o] s []) y fun t s => ReadP t "__name__" w s y fun t s => PlusAt "+" t (.str (cs "-")) w s y fun t s => PlusAt "+" t (.str (joinT (cs ":") l)) w s y fun t s => ReadP o "_process" w s y fun q s => Put q "name" t w s y fun s => ReadP o "_process" w s y fun q s => MethK q "start" [] [] w s y fun _ s => MethK (p.getD 1 .none) "close" [] [] w s y fun _ s => MethK (p.getD 0 .none) "recv" [] [] w s y fun a s => Put o "_address" a w s y fun s => MethK (p.getD 0 .none) "close" [] [] w s y fun _ s => ReadP o "_state" w s y fun u s => Put u "value" (.int 1) w s y fun s => On (w.ask "type" [o] s []) y fun t s => ReadP t "_finalize_manager" w s y fun f s => ReadP o "_process" w s y fun q s => ReadP o "_address" w s y fun a s => ReadP o "_authkey" w s y fun k s => ReadP o "_state" w s y fun u s => ReadP o "_Client" w s y fun c s => ReadP o "_shutdown_timeout" w s y fun m s => On (w.ask "util.Finalize" [o, f] s [(cs "args", V.list [q, a, k, u, c, m]), (cs "exitpriority", .int 0)]) y fun f s => Put o "shutdown" f w s y fun s => y = (.ok V.none, s)
theorem startWith_iff {o i g w s y} : StartWithAt o i g w s y ↔ Gives (startWith o i g) w s y := by unfold StartWithAt startWith; repeat' (first | cz1 | exact oneName_iff | refine behind_iff (fun _ => oneName_iff) fun _ _ => ?_)

/-- start (:539-580) -/
def startM (a : V × Option V × Option V) : L V := do let i := dflt a.2.1 .none; let g := dflt a.2.2 (V.list []); let v ← rd a.1 "_state"; let v ← rd v "value"; let e ← lift (Ut.neM v (.int 0)); do if (← is e) = true then stateX a.1 else if i = .none then startWith a.1 i g else do let c ← lift (canCall i); if c = true then startWith a.1 i g else fail (builtinX "TypeError" [] (cs "initializer must be a callable"))
def StartMAt (a : V × Option V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ i, Arg a.2.1 .none i → ∀ g, Arg a.2.2 (V.list []) g → ReadP a.1 "_state" w s y fun v s => ReadP v "value" w s y fun v s => NotSame v (.int 0) w s y fun e s => Truth e w s y fun b6 s => (b6 = true → StateXAt a.1 w s y) ∧ (¬b6 = true → (i = .none → StartWithAt a.1 i g w s y) ∧ (¬(i = .none) → CanCall i w s y fun c s => (c = true → StartWithAt a.1 i g w s y) ∧ (¬(c = true) → y = (.error (builtinX "TypeError" [] (cs "initializer must be a callable")), s))))
theorem startM_iff {a w s y} : StartMAt a w s y ↔ Gives (startM a) w s y := by unfold StartMAt startM; rw [one_iff fun _ => arg_iff, one_iff fun _ => arg_iff]; repeat' (first | cz1 | exact stateX_iff | exact startWith_iff | refine behind_iff (fun _ => stateX_iff) fun _ _ => ?_ | refine behind_iff (fun _ => startWith_iff) fun _ _ => ?_)

structure RunServer where
  cls : V
  registry : V
  address : V
  authkey : V
  serializer : V
  writer : V
  initializer : Option V := none
  initargs : Option V := none

/-- _run_server (:583-603) -/
def runServer (a : RunServer) : L V := do let i := dflt a.initializer .none; let g := dflt a.initargs (V.list []); let _ ← fn "signal.signal" [cls "signal.SIGINT", cls "signal.SIG_IGN"] []; if i = .none then do let c ← rd a.cls "_Server"; let v ← app c [a.registry, a.address, a.authkey, a.serializer] []; let f ← rd a.writer "send"; let d ← rd v "address"; let _ ← app f [d] []; let _ ← me a.writer "close" [] []; let d ← rd v "address"; let _ ← fn "util.info" [st "manager serving at %r", d] []; let _ ← me v "serve_forever" [] []; return V.none else do let l ← spread g; let _ ← app i l []; let c ← rd a.cls "_Server"; let v ← app c [a.registry, a.address, a.authkey, a.serializer] []; let f ← rd a.writer "send"; let d ← rd v "address"; let _ ← app f [d] []; let _ ← me a.writer "close" [] []; let d ← rd v "address"; let _ ← fn "util.info" [st "manager serving at %r", d] []; let _ ← me v "serve_forever" [] []; return V.none
def RunServerAt (a : RunServer) (w : World) (s : S) (y : R V) : Prop := ∀ i, Arg a.initializer .none i → ∀ g, Arg a.initargs (V.list []) g → On (w.ask "signal.signal" [cls "signal.SIGINT", cls "signal.SIG_IGN"] s []) y fun _ s => (i = .none → ReadP a.cls "_Server" w s y fun c s => Called c [a.registry, a.address, a.authkey, a.serializer] [] w s y fun v s => ReadP a.writer "send" w s y fun f s => ReadP v "address" w s y fun d s => Called f [d] [] w s y fun _ s => MethK a.writer "close" [] [] w s y fun _ s => ReadP v "address" w s y fun d s => On (w.ask "util.info" [st "manager serving at %r", d] s []) y fun _ s => MethK v "serve_forever" [] [] w s y fun _ s => y = (.ok V.none, s)) ∧ (¬(i = .none) → Behind (SpreadAt g w s) y fun l s => Called i l [] w s y fun _ s => ReadP a.cls "_Server" w s y fun c s => Called c [a.registry, a.address, a.authkey, a.serializer] [] w s y fun v s => ReadP a.writer "send" w s y fun f s => ReadP v "address" w s y fun d s => Called f [d] [] w s y fun _ s => MethK a.writer "close" [] [] w s y fun _ s => ReadP v "address" w s y fun d s => On (w.ask "util.info" [st "manager serving at %r", d] s []) y fun _ s => MethK v "serve_forever" [] [] w s y fun _ s => y = (.ok V.none, s))
theorem runServer_iff {a w s y} : RunServerAt a w s y ↔ Gives (runServer a) w s y := by unfold RunServerAt runServer; rw [one_iff fun _ => arg_iff, one_iff fun _ => arg_iff]; repeat' (first | cz1 | exact spread_iff | refine behind_iff (fun _ => spread_iff) fun _ _ => ?_)

structure MakeArgs where
  self : V
  typeid : V
  args : List V := []
  kwds : Names := []

/-- _create (:605-615) -/
def createM (q : MakeArgs) : L V := do let v ← rd q.self "_state"; let v ← rd v "value"; let e ← lift (eqM v (.int 1)); do if (← is e) = true then do let c ← rd  q.self "_Client"; let a ← rd  q.self "_address"; let k ← rd  q.self "_authkey"; let c ← app c [a] [(cs "authkey", k)]; do match ← tryL (do let d ← lift (newM 0 (.dict (V.list (q.kwds.map fun p => V.list [.str p.1, p.2])))); let r ← fn "dispatch" [c, .none, (.str (cs "create")), V.list (q.typeid :: q.args), d] []; let l ← unpackL 2 r; return l) ["BaseException"] with | .inl e => (do let _ ← me c "close" [] (handling e); fail (e)) | .inr l => (do let _ ← me c "close" [] []; let a ← rd q.self "_address"; let t ← fn "Token" [q.typeid, a, l.getD 0 .none] []; return (V.list [t, l.getD 1 V.none])) else fail (builtinX "AssertionError" [] (cs "server not yet started"))
def CreateMAt (q : MakeArgs) (w : World) (s : S) (y : R V) : Prop := ReadP q.self "_state" w s y fun v s => ReadP v "value" w s y fun v s => Compared v (.int 1) w s y fun e s => Truth e w s y fun b8 s => (b8 = true → ReadP q.self "_Client" w s y fun c s => ReadP q.self "_address" w s y fun a s => ReadP q.self "_authkey" w s y fun k s => Called c [a] [(cs "authkey", k)] w s y fun c s => Caught (fun z7 : R (List V) => NewIs (.dict (V.list (q.kwds.map fun p => V.list [.str p.1, p.2]))) s z7 fun d s => On (w.ask "dispatch" [c, .none, (.str (cs "create")), V.list (q.typeid :: q.args), d] s []) z7 fun r s => Unpacks 2 r w s z7 fun l s => z7 = (.ok l, s)) ["BaseException"] y (fun e s => MethK c "close" [] (handling e) w s y fun _ s => y = (.error (e), s)) fun l s => MethK c "close" [] [] w s y fun _ s => ReadP q.self "_address" w s y fun a s => On (w.ask "Token" [q.typeid, a, l.getD 0 .none] s []) y fun t s => y = (.ok (V.list [t, l.getD 1 V.none]), s)) ∧ (¬b8 = true → y = (.error (builtinX "AssertionError" [] (cs "server not yet started")), s))
theorem createM_iff {q w s y} : CreateMAt q w s y ↔ Gives (createM q) w s y := by unfold CreateMAt createM; cz

/-- join (:617-624) -/
def joinMgr (a : V × Option V) : L V := do let t := dflt a.2 .none; let p ← rd a.1 "_process"; if p = .none then return V.none else do let p ← rd a.1 "_process"; let _ ← me p "join" [t] []; let p ← rd a.1 "_process"; let b ← me p "is_alive" [] []; do if (← is b) = true then return V.none else do let _ ← sets a.1 "_process" .none; return V.none
def JoinMgrAt (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ t, Arg a.2 .none t → ReadP a.1 "_process" w s y fun p s => (p = .none → y = (.ok V.none, s)) ∧ (¬(p = .none) → ReadP a.1 "_process" w s y fun p s => MethK p "join" [t] [] w s y fun _ s => ReadP a.1 "_process" w s y fun p s => MethK p "is_alive" [] [] w s y fun b s => Truth b w s y fun b9 s => (b9 = true → y = (.ok V.none, s)) ∧ (¬b9 = true → Put a.1 "_process" .none w s y fun s => y = (.ok V.none, s)))
theorem joinMgr_iff {a w s y} : JoinMgrAt a w s y ↔ Gives (joinMgr a) w s y := by unfold JoinMgrAt joinMgr; rw [one_iff fun _ => arg_iff]; cz

/-- _debug_info (:626-634) with m = 'debug_info' and _number_of_objects (:636-644) with m = 'number_of_objects' -/
def askServer (m : String) (o : V) : L V := do let c ← rd o "_Client"; let a ← rd o "_address"; let k ← rd o "_authkey"; let c ← app c [a] [(cs "authkey", k)]; do match ← tryL (do let v ← fn "dispatch" [c, .none, .str (cs m)] []; return v) ["BaseException"] with | .inl e => (do let _ ← me c "close" [] (handling e); fail (e)) | .inr v => (do let _ ← me c "close" [] []; return v)
def AskServerAt (m : String) (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_Client" w s y fun c s => ReadP o "_address" w s y fun a s => ReadP o "_authkey" w s y fun k s => Called c [a] [(cs "authkey", k)] w s y fun c s => Caught (fun z10 : R V => On (w.ask "dispatch" [c, .none, .str (cs m)] s []) z10 fun v s => z10 = (.ok v, s)) ["BaseException"] y (fun e s => MethK c "close" [] (handling e) w s y fun _ s => y = (.error (e), s)) fun v s => MethK c "close" [] [] w s y fun _ s => y = (.ok v, s)
theorem askServer_iff {m o w s y} : AskServerAt m o w s y ↔ Gives (askServer m o) w s y := by unfold AskServerAt askServer; cz

/-- What follows start() (:649-657) -/
def enterRest (o : V) : L V := do let v ← rd o "_state"; let v ← rd v "value"; let e ← lift (Ut.neM v (.int 1)); do if (← is e) = true then do let v ← rd o "_state"; let v ← rd v "value"; let e ← lift (eqM v (.int 0)); do if (← is e) = true then fail (builtinX "ProcessError" [] (cs "Unable to start server")) else do let v ← rd o "_state"; let v ← rd v "value"; let e ← lift (eqM v (.int 2)); do if (← is e) = true then fail (builtinX "ProcessError" [] (cs "Manager has shut down")) else do let v ← rd o "_state"; let v ← rd v "value"; let r ← lift (repA v); fail (builtinX "ProcessError" [] (cs "Unknown state " ++ (r))) else return o
def EnterRestAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_state" w s y fun v s => ReadP v "value" w s y fun v s => NotSame v (.int 1) w s y fun e s => Truth e w s y fun b14 s => (b14 = true → ReadP o "_state" w s y fun v s => ReadP v "value" w s y fun v s => Compared v (.int 0) w s y fun e s => Truth e w s y fun b13 s => (b13 = true → y = (.error (builtinX "ProcessError" [] (cs "Unable to start server")), s)) ∧ (¬b13 = true → ReadP o "_state" w s y fun v s => ReadP v "value" w s y fun v s => Compared v (.int 2) w s y fun e s => Truth e w s y fun b12 s => (b12 = true → y = (.error (builtinX "ProcessError" [] (cs "Manager has shut down")), s)) ∧ (¬b12 = true → ReadP o "_state" w s y fun v s => ReadP v "value" w s y fun v s => RepW w y .whole v s fun r s => y = (.error (builtinX "ProcessError" [] (cs "Unknown state " ++ (r))), s)))) ∧ (¬b14 = true → y = (.ok o, s))
theorem enterRest_iff {o w s y} : EnterRestAt o w s y ↔ Gives (enterRest o) w s y := by unfold EnterRestAt enterRest; cz

/-- __enter__ (:646-657) -/
def enterMgr (o : V) : L V := do let v ← rd o "_state"; let v ← rd v "value"; let e ← lift (eqM v (.int 0)); do if (← is e) = true then do let _ ← me o "start" [] []; enterRest o else enterRest o
def EnterMgrAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_state" w s y fun v s => ReadP v "value" w s y fun v s => Compared v (.int 0) w s y fun e s => Truth e w s y fun b11 s => (b11 = true → MethK o "start" [] [] w s y fun _ s => EnterRestAt o w s y) ∧ (¬b11 = true → EnterRestAt o w s y)
theorem enterMgr_iff {o w s y} : EnterMgrAt o w s y ↔ Gives (enterMgr o) w s y := by unfold EnterMgrAt enterMgr; repeat' (first | cz1 | exact enterRest_iff | refine behind_iff (fun _ => enterRest_iff) fun _ _ => ?_)

/-- __exit__ (:659-660) -/
def exitMgr (a : V × V × V × V) : L V := do let _ ← me a.1 "shutdown" [] []; return V.none
def ExitMgrAt (a : V × V × V × V) (w : World) (s : S) (y : R V) : Prop := MethK a.1 "shutdown" [] [] w s y fun _ s => y = (.ok V.none, s)
theorem exitMgr_iff {a w s y} : ExitMgrAt a w s y ↔ Gives (exitMgr a) w s y := by unfold ExitMgrAt exitMgr; cz

structure FinArgs where
  process : V
  address : V
  authkey : V
  state : V
  client : V
  timeout : V

/-- The message to the server, whose failure is kept quiet (:671-678) -/
def tellEnd (a : FinArgs) : L V := do match ← tryL (do let c ← app a.client [a.address] [(cs "authkey", a.authkey)]; do match ← tryL (do let v ← fn "dispatch" [c, .none, (.str (cs "shutdown"))] []; return v) ["BaseException"] with | .inl e => (do let _ ← me c "close" [] (handling e); fail (e)) | .inr v => (do let _ ← me c "close" [] []; return V.none)) ["Exception"] with | .inl _e => (return V.none) | .inr v => (return v)
def TellEndAt (a : FinArgs) (w : World) (s : S) (y : R V) : Prop := Caught (fun z16 : R V => Called a.client [a.address] [(cs "authkey", a.authkey)] w s z16 fun c s => Caught (fun z15 : R V => On (w.ask "dispatch" [c, .none, (.str (cs "shutdown"))] s []) z15 fun v s => z15 = (.ok v, s)) ["BaseException"] z16 (fun e s => MethK c "close" [] (handling e) w s z16 fun _ s => z16 = (.error (e), s)) fun v s => MethK c "close" [] [] w s z16 fun _ s => z16 = (.ok V.none, s)) ["Exception"] y (fun _e s => y = (.ok V.none, s)) fun v s => y = (.ok v, s)
theorem tellEnd_iff {a w s y} : TellEndAt a w s y ↔ Gives (tellEnd a) w s y := by unfold TellEndAt tellEnd; cz

/-- The end of the process (:668-689) -/
def endProcess (a : FinArgs) : L V := do let b ← me a.process "is_alive" [] []; do if (← is b) = true then do let _ ← fn "util.info" [st "sending shutdown message to manager"] []; let _ ← tellEnd a; let _ ← me a.process "join" [] [(cs "timeout", a.timeout)]; let b ← me a.process "is_alive" [] []; do if (← is b) = true then do let _ ← fn "util.info" [st "manager still alive"] []; let b ← lift (Ut.hasT a.process (cs "terminate")); if b = true then do let _ ← fn "util.info" [st "trying to `terminate()` manager process"] []; let _ ← me a.process "terminate" [] []; let _ ← me a.process "join" [] [(cs "timeout", a.timeout)]; let b ← me a.process "is_alive" [] []; do if (← is b) = true then do let _ ← fn "util.info" [st "manager still alive after terminate"] []; let _ ← me a.process "kill" [] []; let _ ← me a.process "join" [] []; return V.none else return V.none else return V.none else return V.none else return V.none
def EndProcessAt (a : FinArgs) (w : World) (s : S) (y : R V) : Prop := MethK a.process "is_alive" [] [] w s y fun b s => Truth b w s y fun b19 s => (b19 = true → On (w.ask "util.info" [st "sending shutdown message to manager"] s []) y fun _ s => Behind (TellEndAt a w s) y fun _ s => MethK a.process "join" [] [(cs "timeout", a.timeout)] w s y fun _ s => MethK a.process "is_alive" [] [] w s y fun b s => Truth b w s y fun b18 s => (b18 = true → On (w.ask "util.info" [st "manager still alive"] s []) y fun _ s => Ut.HasT a.process (cs "terminate") w s y fun b s => (b = true → On (w.ask "util.info" [st "trying to `terminate()` manager process"] s []) y fun _ s => MethK a.process "terminate" [] [] w s y fun _ s => MethK a.process "join" [] [(cs "timeout", a.timeout)] w s y fun _ s => MethK a.process "is_alive" [] [] w s y fun b s => Truth b w s y fun b17 s => (b17 = true → On (w.ask "util.info" [st "manager still alive after terminate"] s []) y fun _ s => MethK a.process "kill" [] [] w s y fun _ s => MethK a.process "join" [] [] w s y fun _ s => y = (.ok V.none, s)) ∧ (¬b17 = true → y = (.ok V.none, s))) ∧ (¬(b = true) → y = (.ok V.none, s))) ∧ (¬b18 = true → y = (.ok V.none, s))) ∧ (¬b19 = true → y = (.ok V.none, s))
theorem endProcess_iff {a w s y} : EndProcessAt a w s y ↔ Gives (endProcess a) w s y := by unfold EndProcessAt endProcess; repeat' (first | cz1 | exact tellEnd_iff | refine behind_iff (fun _ => tellEnd_iff) fun _ _ => ?_)

/-- _finalize_manager (:663-695) -/
def finalizeM (a : FinArgs) : L V := do let _ ← endProcess a; let _ ← sets a.state "value" (.int 2); do match ← tryL (do let d ← rd (cls "BaseProxy") "_address_to_local"; let _ ← lift (itemDel d a.address); return V.none) ["KeyError"] with | .inl _e => (return V.none) | .inr v => (return v)
def FinalizeMAt (a : FinArgs) (w : World) (s : S) (y : R V) : Prop := Behind (EndProcessAt a w s) y fun _ s => Put a.state "value" (.int 2) w s y fun s => Caught (fun z20 : R V => ReadP (cls "BaseProxy") "_address_to_local" w s z20 fun d s => ItemDel d a.address w s z20 fun _ s => z20 = (.ok V.none, s)) ["KeyError"] y (fun _e s => y = (.ok V.none, s)) fun v s => y = (.ok v, s)
theorem finalizeM_iff {a w s y} : FinalizeMAt a w s y ↔ Gives (finalizeM a) w s y := by unfold FinalizeMAt finalizeM; repeat' (first | cz1 | exact endProcess_iff | refine behind_iff (fun _ => endProcess_iff) fun _ _ => ?_)

/-- address (:698-699) -/
def addressP (o : V) : L V := do let v ← rd o "_address"; return v
def AddressPAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_address" w s y fun v s => y = (.ok v, s)
theorem addressP_iff {o w s y} : AddressPAt o w s y ↔ Gives (addressP o) w s y := by unfold AddressPAt addressP; cz

/-- `v.items()`: of a dict the pairs, and another thing is asked for its items, which are gone through by list(). -/
def itemsL (v : V) : L (List V) := match pairsIn v with | some l => return l.map fun p => V.list [p.1, p.2] | none => do let i ← me v "items"; listH i
def ItemsL (v : V) (w : World) (s : S) (y : R (List V)) : Prop := (∀ l, pairsIn v = some l → y = (.ok (l.map fun p => V.list [p.1, p.2]), s)) ∧ (pairsIn v = none → MethK v "items" [] [] w s y fun i s => ListH i w s y fun l s => y = (.ok l, s))
theorem itemsL_iff {v w s y} : ItemsL v w s y ↔ Gives (itemsL v) w s y := by
  unfold ItemsL itemsL; cases pairsIn v with
  | some l => exact Iff.trans ⟨fun g => g.1 l rfl, fun g => ⟨fun _ e => (by cases e; exact g), fun e => by cases e⟩⟩ gives_pure
  | none => exact Iff.trans ⟨fun g => g.2 rfl, fun g => ⟨fun _ e => (by cases e), fun _ => g⟩⟩ (by cz)

/-- `n in d` for a text n: a dict is looked at, and another thing is asked. -/
def nameIn (n : T) (d : V) : M Bool := match pairsIn d with | some l => return l.any fun p => decide (p.1 = .str n) | none => inN (.str n) d
def NameIn {β : Type} (n : T) (d : V) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := (∀ l, pairsIn d = some l → ((∃ v, (.str n, v) ∈ l) → K true s) ∧ (¬(∃ v, (.str n, v) ∈ l) → K false s)) ∧ (pairsIn d = none → InN (.str n) d w s y K)
theorem nameIn_iff {β : Type} {n d w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : NameIn n d w s y K ↔ y = Then (nameIn n d w s) k := by
  unfold NameIn nameIn; cases pairsIn d with
  | none => exact Iff.trans ⟨fun g => g.2 rfl, fun g => ⟨fun _ e => (by cases e), fun _ => g⟩⟩ (inN_iff h)
  | some l =>
    refine Iff.trans ⟨fun g => g.1 l rfl, fun g => ⟨fun _ e => (by cases e; exact g), fun e => by cases e⟩⟩ ?_
    have e : (l.any fun p => decide (p.1 = V.str n)) = true ↔ ∃ v, (V.str n, v) ∈ l := by
      rw [List.any_eq_true]; exact ⟨fun ⟨⟨a, b⟩, m, q⟩ => ⟨b, by have q := of_decide_eq_true q; dsimp only at q; exact q ▸ m⟩, fun ⟨v, m⟩ => ⟨_, m, decide_eq_true rfl⟩⟩
    rw [← e]; dsimp only; rw [pure_run, then_ok]; cases l.any fun p => decide (p.1 = V.str n) with
    | true => exact Iff.trans ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, fun n => absurd rfl n⟩⟩ (h _ _)
    | false => exact Iff.trans ⟨fun g => g.2 (by simp), fun g => ⟨fun e => (by cases e), fun _ => g⟩⟩ (h _ _)
macro_rules | `(tactic| cz1) => `(tactic| with_reducible refine step_iff (fun _ h => nameIn_iff h) fun _ _ => ?_)

/-- `assert type(v) is str, '%r is not a string' % v` -/
def mustText (v : V) : L V := do let _t ← lift (typeVal v); if isText v = true then return V.none else do let t ← lift (pctA v); fail (builtinX "AssertionError" [] (t ++ (cs " is not a string")))
def MustTextAt (v : V) (w : World) (s : S) (y : R V) : Prop := TypeVal v w s y fun _t s => (isText v = true → y = (.ok V.none, s)) ∧ (¬(isText v = true) → PctA v w s y fun t s => y = (.error (builtinX "AssertionError" [] (t ++ (cs " is not a string"))), s))
theorem mustText_iff {v w s y} : MustTextAt v w s y ↔ Gives (mustText v) w s y := by unfold MustTextAt mustText; cz

/-- One pair of method_to_typeid (:719-721) -/
def checkPair (_u p : V) : L V := do let l ← unpackL 2 p; let _ ← mustText (l.getD 0 .none); let _ ← mustText (l.getD 1 .none); return V.none
def CheckPairAt (_u p : V) (w : World) (s : S) (y : R V) : Prop := Unpacks 2 p w s y fun l s => Behind (MustTextAt (l.getD 0 .none) w s) y fun _ s => Behind (MustTextAt (l.getD 1 .none) w s) y fun _ s => y = (.ok V.none, s)
theorem checkPair_iff {_u p w s y} : CheckPairAt _u p w s y ↔ Gives (checkPair _u p) w s y := by unfold CheckPairAt checkPair; repeat' (first | cz1 | exact mustText_iff | refine behind_iff (fun _ => mustText_iff) fun _ _ => ?_)

structure Register where
  cls : V
  typeid : V
  callable : Option V := none
  proxytype : Option V := none
  exposed : Option V := none
  types : Option V := none
  make : Option V := none

/-- The function temp of register(), which has typeid and proxytype in its closure (:728-737) -/
def tempV (typeid proxytype : V) : V := V.list [cls "temp", typeid, proxytype]

/-- The entry and the method (:723-739); f is callable, p proxytype, x exposed, t method_to_typeid and b create_method. -/
def storeType (a : Register) (f p x t b : V) : L V := do let d ← rd a.cls "_registry"; let _ ← lift (itemSet d a.typeid (V.list [f, x, t, p])); do if (← is b) = true then if isText a.typeid = true then do let _ ← lift (call "setattr" [a.cls, a.typeid, tempV a.typeid p]); return V.none else fail (builtinX "TypeError" [] (cs "__name__ must be set to a string object")) else return V.none
def StoreTypeAt (a : Register) (f p x t b : V) (w : World) (s : S) (y : R V) : Prop := ReadP a.cls "_registry" w s y fun d s => ItemSet d a.typeid (V.list [f, x, t, p]) w s y fun s => Truth b w s y fun b21 s => (b21 = true → (isText a.typeid = true → On (w.ask "setattr" [a.cls, a.typeid, tempV a.typeid p] s) y fun _ s => y = (.ok V.none, s)) ∧ (¬(isText a.typeid = true) → y = (.error (builtinX "TypeError" [] (cs "__name__ must be set to a string object")), s))) ∧ (¬b21 = true → y = (.ok V.none, s))
theorem storeType_iff {a f p x t b w s y} : StoreTypeAt a f p x t b w s y ↔ Gives (storeType a f p x t b) w s y := by unfold StoreTypeAt storeType; cz

/-- The names in method_to_typeid (:718-721), and what follows -/
def checkTypes (a : Register) (f p x t b : V) : L V := do if (← is t) = true then do let l ← itemsL t; let u ← forL (V.list l) .none (fun u i => checkPair u i); storeType a f p x t b else storeType a f p x t b
def CheckTypesAt (a : Register) (f p x t b : V) (w : World) (s : S) (y : R V) : Prop := Truth t w s y fun b23 s => (b23 = true → Behind (ItemsL t w s) y fun l s => For (V.list l) .none (fun u i s (z22 : R V) => CheckPairAt u i w s z22) w s y fun u s => StoreTypeAt a f p x t b w s y) ∧ (¬b23 = true → StoreTypeAt a f p x t b w s y)
theorem checkTypes_iff {a f p x t b w s y} : CheckTypesAt a f p x t b w s y ↔ Gives (checkTypes a f p x t b) w s y := by unfold CheckTypesAt checkTypes; repeat' (first | cz1 | exact itemsL_iff | exact checkPair_iff | exact storeType_iff | refine behind_iff (fun _ => itemsL_iff) fun _ _ => ?_ | refine behind_iff (fun _ => checkPair_iff) fun _ _ => ?_ | refine behind_iff (fun _ => storeType_iff) fun _ _ => ?_)

/-- `method_to_typeid or getattr(proxytype, '_method_to_typeid_', None)` (:715-716) -/
def findTypes (a : Register) (f p x t b : V) : L V := do if (← is t) = true then checkTypes a f p x t b else do let t ← lift (getOr p "_method_to_typeid_" .none); checkTypes a f p x t b
def FindTypesAt (a : Register) (f p x t b : V) (w : World) (s : S) (y : R V) : Prop := Truth t w s y fun b24 s => (b24 = true → CheckTypesAt a f p x t b w s y) ∧ (¬b24 = true → GetOr p "_method_to_typeid_" .none w s y fun t s => CheckTypesAt a f p x t b w s y)
theorem findTypes_iff {a f p x t b w s y} : FindTypesAt a f p x t b w s y ↔ Gives (findTypes a f p x t b) w s y := by unfold FindTypesAt findTypes; repeat' (first | cz1 | exact checkTypes_iff | refine behind_iff (fun _ => checkTypes_iff) fun _ _ => ?_)

/-- `exposed or getattr(proxytype, '_exposed_', None)` (:713) -/
def findNames (a : Register) (f p x t b : V) : L V := do if (← is x) = true then findTypes a f p x t b else do let x ← lift (getOr p "_exposed_" .none); findTypes a f p x t b
def FindNamesAt (a : Register) (f p x t b : V) (w : World) (s : S) (y : R V) : Prop := Truth x w s y fun b25 s => (b25 = true → FindTypesAt a f p x t b w s y) ∧ (¬b25 = true → GetOr p "_exposed_" .none w s y fun x s => FindTypesAt a f p x t b w s y)
theorem findNames_iff {a f p x t b w s y} : FindNamesAt a f p x t b w s y ↔ Gives (findNames a f p x t b) w s y := by unfold FindNamesAt findNames; repeat' (first | cz1 | exact findTypes_iff | refine behind_iff (fun _ => findTypes_iff) fun _ _ => ?_)

/-- The type of the proxy (:710-711) -/
def withProxy (a : Register) (f p x t b : V) : L V := do if p = .none then findNames a f (cls "AutoProxy") x t b else findNames a f p x t b
def WithProxyAt (a : Register) (f p x t b : V) (w : World) (s : S) (y : R V) : Prop := (p = .none → FindNamesAt a f (cls "AutoProxy") x t b w s y) ∧ (¬(p = .none) → FindNamesAt a f p x t b w s y)
theorem withProxy_iff {a f p x t b w s y} : WithProxyAt a f p x t b w s y ↔ Gives (withProxy a f p x t b) w s y := by unfold WithProxyAt withProxy; repeat' (first | cz1 | exact findNames_iff | refine behind_iff (fun _ => findNames_iff) fun _ _ => ?_)

/-- register (:702-739) -/
def registerM (a : Register) : L V := do let f := dflt a.callable .none; let p := dflt a.proxytype .none; let x := dflt a.exposed .none; let t := dflt a.types .none; let b := dflt a.make (.bool true); let d ← rd a.cls "__dict__"; let h ← lift (nameIn (cs "_registry") d); if h = true then withProxy a f p x t b else do let r ← rd a.cls "_registry"; let r ← me r "copy" [] []; let _ ← sets a.cls "_registry" r; withProxy a f p x t b
def RegisterMAt (a : Register) (w : World) (s : S) (y : R V) : Prop := ∀ f, Arg a.callable .none f → ∀ p, Arg a.proxytype .none p → ∀ x, Arg a.exposed .none x → ∀ t, Arg a.types .none t → ∀ b, Arg a.make (.bool true) b → ReadP a.cls "__dict__" w s y fun d s => NameIn (cs "_registry") d w s y fun h s => (h = true → WithProxyAt a f p x t b w s y) ∧ (¬(h = true) → ReadP a.cls "_registry" w s y fun r s => MethK r "copy" [] [] w s y fun r s => Put a.cls "_registry" r w s y fun s => WithProxyAt a f p x t b w s y)
theorem registerM_iff {a w s y} : RegisterMAt a w s y ↔ Gives (registerM a) w s y := by unfold RegisterMAt registerM; rw [one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff]; repeat' (first | cz1 | exact withProxy_iff | refine behind_iff (fun _ => withProxy_iff) fun _ _ => ?_)

/-- A call of temp, the method that register() makes (:728-737); typeid and proxytype are those of register(). -/
def tempF (typeid proxytype : V) (q : MakeArgs) : L V := do let _ ← fn "util.debug" [st "requesting creation of a shared %r object", typeid] []; let r ← me q.self "_create" (typeid :: q.args) q.kwds; let l ← unpackL 2 r; let z ← rd q.self "_serializer"; let k ← rd q.self "_authkey"; let p ← app proxytype [l.getD 0 .none, z] [(cs "manager", q.self), (cs "authkey", k), (cs "exposed", l.getD 1 .none)]; let c ← rd q.self "_Client"; let d ← rd (l.getD 0 .none) "address"; let k ← rd q.self "_authkey"; let c ← app c [d] [(cs "authkey", k)]; let i ← rd (l.getD 0 .none) "id"; let _ ← fn "dispatch" [c, .none, (.str (cs "decref")), V.list [i]] []; return p
def TempFAt (typeid proxytype : V) (q : MakeArgs) (w : World) (s : S) (y : R V) : Prop := On (w.ask "util.debug" [st "requesting creation of a shared %r object", typeid] s []) y fun _ s => MethK q.self "_create" (typeid :: q.args) q.kwds w s y fun r s => Unpacks 2 r w s y fun l s => ReadP q.self "_serializer" w s y fun z s => ReadP q.self "_authkey" w s y fun k s => Called proxytype [l.getD 0 .none, z] [(cs "manager", q.self), (cs "authkey", k), (cs "exposed", l.getD 1 .none)] w s y fun p s => ReadP q.self "_Client" w s y fun c s => ReadP (l.getD 0 .none) "address" w s y fun d s => ReadP q.self "_authkey" w s y fun k s => Called c [d] [(cs "authkey", k)] w s y fun c s => ReadP (l.getD 0 .none) "id" w s y fun i s => On (w.ask "dispatch" [c, .none, (.str (cs "decref")), V.list [i]] s []) y fun _ s => y = (.ok p, s)
theorem tempF_iff {typeid proxytype q w s y} : TempFAt typeid proxytype q w s y ↔ Gives (tempF typeid proxytype q) w s y := by unfold TempFAt tempF; cz

/-- `lambda obj: obj.clear()` -/
abbrev clearV : V := .meth (cs "lambda obj: obj.clear()")

/-- ProcessLocalSet.__init__ (:746-747) -/
def localSetInit (o : V) : L V := do let _ ← fn "util.register_after_fork" [o, clearV] []; return V.none
def LocalSetInitAt (o : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "util.register_after_fork" [o, clearV] s []) y fun _ s => y = (.ok V.none, s)
theorem localSetInit_iff {o w s y} : LocalSetInitAt o w s y ↔ Gives (localSetInit o) w s y := by unfold LocalSetInitAt localSetInit; cz

/-- A call of the lambda that ProcessLocalSet.__init__ registers (:747) -/
def clearL (obj : V) : L V := do let v ← me obj "clear" [] []; return v
def ClearLAt (obj : V) (w : World) (s : S) (y : R V) : Prop := MethK obj "clear" [] [] w s y fun v s => y = (.ok v, s)
theorem clearL_iff {obj w s y} : ClearLAt obj w s y ↔ Gives (clearL obj) w s y := by unfold ClearLAt clearL; cz

/-- ProcessLocalSet.__reduce__ (:748-749) -/
def localSetReduce (o : V) : L V := do let t ← fn "type" [o] []; return (V.list [t, V.list []])
def LocalSetReduceAt (o : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "type" [o] s []) y fun t s => y = (.ok (V.list [t, V.list []]), s)
theorem localSetReduce_iff {o w s y} : LocalSetReduceAt o w s y ↔ Gives (localSetReduce o) w s y := by unfold LocalSetReduceAt localSetReduce; cz

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs
