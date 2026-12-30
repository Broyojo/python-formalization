import PyLean.TextLibs.Aio.Trans

/-! Lib/asyncio/events.py, CPython 3.15.2: the abstract server, loop and policy, with their laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-! ### The bodies that are `raise NotImplementedError` (:203-687) -/
/-- A function of the file with this body. pos are its parameters by place, req of them have no default; star and kws say whether there are `*args` and `**kwargs`; only are those by name alone, each of which has a default. -/
structure Stub where
  name : String
  isAsync : Bool
  pos : List String
  req : Nat
  star : Bool
  only : List String
  kws : Bool
/-- The function takes the arguments a by place and k by name: not too many, none twice, none that has no parameter, and each that has no default. -/
def Stub.takes (f : Stub) (a : List V) (k : Names) : Bool :=
  (decide (a.length ≤ f.pos.length) || f.star) && (k.map (·.1)).Nodup && (k.all fun x => ((f.pos.drop a.length ++ f.only).any fun n => cs n = x.1) || (f.kws && !(f.pos.any fun n => cs n = x.1))) &&
    ((f.pos.take f.req).drop a.length).all fun n => k.any fun x => cs n = x.1
/-- A call with arguments that the function takes. awaited: what an `async def` gives is awaited as well. -/
structure Stub.Args (f : Stub) where
  args : List V
  kw : Names
  awaited : Bool
  fits : f.takes args kw = true
/-- The coroutine of a call of an `async def`, known by the function: nothing has been run. -/
def coroOf (n : String) : V := .meth (cs ("coroutine " ++ n))
def stub (f : Stub) (a : f.Args) : L V := if f.isAsync = true ∧ a.awaited = false then return coroOf f.name else fail notImplX
def StubAt (f : Stub) (a : f.Args) (_ : World) (s : S) (y : R V) : Prop := (f.isAsync = true ∧ a.awaited = false → y = (.ok (.meth (cs ("coroutine " ++ f.name))), s)) ∧
  (¬(f.isAsync = true ∧ a.awaited = false) → y = (.error (builtinX "NotImplementedError" ["RuntimeError"] []), s))
theorem stub_iff {f a w s y} : StubAt f a w s y ↔ Gives (stub f a) w s y := gives_if gives_pure gives_raise
def stubTable : List Stub := [
  ⟨"AbstractServer.close", false, ["self"], 1, false, [], false⟩,
  ⟨"AbstractServer.close_clients", false, ["self"], 1, false, [], false⟩,
  ⟨"AbstractServer.abort_clients", false, ["self"], 1, false, [], false⟩,
  ⟨"AbstractServer.get_loop", false, ["self"], 1, false, [], false⟩,
  ⟨"AbstractServer.is_serving", false, ["self"], 1, false, [], false⟩,
  ⟨"AbstractServer.start_serving", true, ["self"], 1, false, [], false⟩,
  ⟨"AbstractServer.serve_forever", true, ["self"], 1, false, [], false⟩,
  ⟨"AbstractServer.wait_closed", true, ["self"], 1, false, [], false⟩,
  ⟨"AbstractEventLoop.run_forever", false, ["self"], 1, false, [], false⟩,
  ⟨"AbstractEventLoop.run_until_complete", false, ["self", "future"], 2, false, [], false⟩,
  ⟨"AbstractEventLoop.stop", false, ["self"], 1, false, [], false⟩,
  ⟨"AbstractEventLoop.is_running", false, ["self"], 1, false, [], false⟩,
  ⟨"AbstractEventLoop.is_closed", false, ["self"], 1, false, [], false⟩,
  ⟨"AbstractEventLoop.close", false, ["self"], 1, false, [], false⟩,
  ⟨"AbstractEventLoop.shutdown_asyncgens", true, ["self"], 1, false, [], false⟩,
  ⟨"AbstractEventLoop.shutdown_default_executor", true, ["self"], 1, false, [], false⟩,
  ⟨"AbstractEventLoop._timer_handle_cancelled", false, ["self", "handle"], 2, false, [], false⟩,
  ⟨"AbstractEventLoop.call_later", false, ["self", "delay", "callback"], 3, true, ["context"], false⟩,
  ⟨"AbstractEventLoop.call_at", false, ["self", "when", "callback"], 3, true, ["context"], false⟩,
  ⟨"AbstractEventLoop.time", false, ["self"], 1, false, [], false⟩,
  ⟨"AbstractEventLoop.create_future", false, ["self"], 1, false, [], false⟩,
  ⟨"AbstractEventLoop.create_task", false, ["self", "coro"], 2, false, [], true⟩,
  ⟨"AbstractEventLoop.call_soon_threadsafe", false, ["self", "callback"], 2, true, ["context"], false⟩,
  ⟨"AbstractEventLoop.run_in_executor", false, ["self", "executor", "func"], 3, true, [], false⟩,
  ⟨"AbstractEventLoop.set_default_executor", false, ["self", "executor"], 2, false, [], false⟩,
  ⟨"AbstractEventLoop.getaddrinfo", true, ["self", "host", "port"], 3, false, ["family", "type", "proto", "flags"], false⟩,
  ⟨"AbstractEventLoop.getnameinfo", true, ["self", "sockaddr", "flags"], 2, false, [], false⟩,
  ⟨"AbstractEventLoop.create_connection", true, ["self", "protocol_factory", "host", "port"], 2, false, ["ssl", "family", "proto", "flags", "sock", "local_addr", "server_hostname", "ssl_handshake_timeout", "ssl_shutdown_timeout", "happy_eyeballs_delay", "interleave"], false⟩,
  ⟨"AbstractEventLoop.create_server", true, ["self", "protocol_factory", "host", "port"], 2, false, ["family", "flags", "sock", "backlog", "ssl", "reuse_address", "reuse_port", "keep_alive", "ssl_handshake_timeout", "ssl_shutdown_timeout", "start_serving"], false⟩,
  ⟨"AbstractEventLoop.sendfile", true, ["self", "transport", "file", "offset", "count"], 3, false, ["fallback"], false⟩,
  ⟨"AbstractEventLoop.start_tls", true, ["self", "transport", "protocol", "sslcontext"], 4, false, ["server_side", "server_hostname", "ssl_handshake_timeout", "ssl_shutdown_timeout"], false⟩,
  ⟨"AbstractEventLoop.create_unix_connection", true, ["self", "protocol_factory", "path"], 2, false, ["ssl", "sock", "server_hostname", "ssl_handshake_timeout", "ssl_shutdown_timeout"], false⟩,
  ⟨"AbstractEventLoop.create_unix_server", true, ["self", "protocol_factory", "path"], 2, false, ["sock", "backlog", "ssl", "ssl_handshake_timeout", "ssl_shutdown_timeout", "start_serving"], false⟩,
  ⟨"AbstractEventLoop.connect_accepted_socket", true, ["self", "protocol_factory", "sock"], 3, false, ["ssl", "ssl_handshake_timeout", "ssl_shutdown_timeout"], false⟩,
  ⟨"AbstractEventLoop.create_datagram_endpoint", true, ["self", "protocol_factory", "local_addr", "remote_addr"], 2, false, ["family", "proto", "flags", "reuse_address", "reuse_port", "allow_broadcast", "sock"], false⟩,
  ⟨"AbstractEventLoop.connect_read_pipe", true, ["self", "protocol_factory", "pipe"], 3, false, [], false⟩,
  ⟨"AbstractEventLoop.connect_write_pipe", true, ["self", "protocol_factory", "pipe"], 3, false, [], false⟩,
  ⟨"AbstractEventLoop.subprocess_shell", true, ["self", "protocol_factory", "cmd"], 3, false, ["stdin", "stdout", "stderr"], true⟩,
  ⟨"AbstractEventLoop.subprocess_exec", true, ["self", "protocol_factory"], 2, true, ["stdin", "stdout", "stderr"], true⟩,
  ⟨"AbstractEventLoop.add_reader", false, ["self", "fd", "callback"], 3, true, [], false⟩,
  ⟨"AbstractEventLoop.remove_reader", false, ["self", "fd"], 2, false, [], false⟩,
  ⟨"AbstractEventLoop.add_writer", false, ["self", "fd", "callback"], 3, true, [], false⟩,
  ⟨"AbstractEventLoop.remove_writer", false, ["self", "fd"], 2, false, [], false⟩,
  ⟨"AbstractEventLoop.sock_recv", true, ["self", "sock", "nbytes"], 3, false, [], false⟩,
  ⟨"AbstractEventLoop.sock_recv_into", true, ["self", "sock", "buf"], 3, false, [], false⟩,
  ⟨"AbstractEventLoop.sock_recvfrom", true, ["self", "sock", "bufsize"], 3, false, [], false⟩,
  ⟨"AbstractEventLoop.sock_recvfrom_into", true, ["self", "sock", "buf", "nbytes"], 3, false, [], false⟩,
  ⟨"AbstractEventLoop.sock_sendall", true, ["self", "sock", "data"], 3, false, [], false⟩,
  ⟨"AbstractEventLoop.sock_sendto", true, ["self", "sock", "data", "address"], 4, false, [], false⟩,
  ⟨"AbstractEventLoop.sock_connect", true, ["self", "sock", "address"], 3, false, [], false⟩,
  ⟨"AbstractEventLoop.sock_accept", true, ["self", "sock"], 2, false, [], false⟩,
  ⟨"AbstractEventLoop.sock_sendfile", true, ["self", "sock", "file", "offset", "count"], 3, false, ["fallback"], false⟩,
  ⟨"AbstractEventLoop.add_signal_handler", false, ["self", "sig", "callback"], 3, true, [], false⟩,
  ⟨"AbstractEventLoop.remove_signal_handler", false, ["self", "sig"], 2, false, [], false⟩,
  ⟨"AbstractEventLoop.set_task_factory", false, ["self", "factory"], 2, false, [], false⟩,
  ⟨"AbstractEventLoop.get_task_factory", false, ["self"], 1, false, [], false⟩,
  ⟨"AbstractEventLoop.get_exception_handler", false, ["self"], 1, false, [], false⟩,
  ⟨"AbstractEventLoop.set_exception_handler", false, ["self", "handler"], 2, false, [], false⟩,
  ⟨"AbstractEventLoop.default_exception_handler", false, ["self", "context"], 2, false, [], false⟩,
  ⟨"AbstractEventLoop.call_exception_handler", false, ["self", "context"], 2, false, [], false⟩,
  ⟨"AbstractEventLoop.get_debug", false, ["self"], 1, false, [], false⟩,
  ⟨"AbstractEventLoop.set_debug", false, ["self", "enabled"], 2, false, [], false⟩,
  ⟨"_AbstractEventLoopPolicy.get_event_loop", false, ["self"], 1, false, [], false⟩,
  ⟨"_AbstractEventLoopPolicy.set_event_loop", false, ["self", "loop"], 2, false, [], false⟩,
  ⟨"_AbstractEventLoopPolicy.new_event_loop", false, ["self"], 1, false, [], false⟩]

/-! ### AbstractServer.__aenter__, __aexit__ and AbstractEventLoop.call_soon (:246-251, 311-312) -/
/-- a is self, and whether the coroutine is awaited. -/
def enterS (a : V × Bool) : L V := if a.2 = true then return a.1 else return coroOf "AbstractServer.__aenter__"
def EnterSAt (a : V × Bool) (_ : World) (s : S) (y : R V) : Prop := (a.2 = true → y = (.ok a.1, s)) ∧ (¬a.2 = true → y = (.ok (.meth (cs "coroutine AbstractServer.__aenter__")), s))
theorem enterS_iff {a w s y} : EnterSAt a w s y ↔ Gives (enterS a) w s y := gives_if gives_pure gives_pure
/-- `await v`: an object is awaited by one call of the outside; no other value can be. -/
def awaitL (v : V) : L V := if isObj v = true then fn "await" [v] else fail (typeX (cs "'" ++ (kindName v ++ cs "' object can't be awaited")))
def Awaited {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (isObj v = true → On (w.ask "await" [v] s) y K) ∧ (¬isObj v = true → y = (.error (typeX (cs "'" ++ (kindName v ++ cs "' object can't be awaited"))), s))
theorem awaited_iff {β : Type} {v w s} {y : R β} {K} {k : V → L β} (h : ∀ v s, K v s ↔ Gives (k v) w s y) : Awaited v w s y K ↔ Gives (awaitL v >>= k) w s y := by
  unfold Awaited awaitL; rw [gives_ite]; exact gives_if (step_iff (fun _ h => on_iff h) h) raise_bind
/-- The body p of a coroutine that is run: a StopIteration that leaves it becomes a RuntimeError. -/
def inCoro (p : L V) : L V := do match ← tryL p ["StopIteration"] with | .inl _ => fail (builtinX "RuntimeError" [] (cs "coroutine raised StopIteration")) | .inr v => return v
def InCoro (A : R V → Prop) (y : R V) : Prop := Caught A ["StopIteration"] y (fun _ s => y = (.error (builtinX "RuntimeError" [] (cs "coroutine raised StopIteration")), s)) fun v s => y = (.ok v, s)
theorem inCoro_iff {A p w s y} (h : ∀ r, A r ↔ Gives p w s r) : InCoro A y ↔ Gives (inCoro p) w s y := by unfold InCoro inCoro; exact caught_iff h (fun _ _ => gives_raise) fun _ _ => gives_pure
/-- a is self, exc and whether the coroutine is awaited. `await v` is one call of the outside: it ends with a value or an exception, the CancelledError of a task that is cancelled there among them. -/
def exitS (a : V × List V × Bool) : L V := do
  if a.2.2 = true then inCoro do let _ ← me a.1 "close"; let c ← me a.1 "wait_closed"; let _ ← awaitL c; return .none
  else return coroOf "AbstractServer.__aexit__"
def ExitSAt (a : V × List V × Bool) (w : World) (s : S) (y : R V) : Prop := (a.2.2 = true → InCoro (fun r => MethK a.1 "close" [] [] w s r fun _ s => MethK a.1 "wait_closed" [] [] w s r fun c s => Awaited c w s r fun _ s => r = (.ok .none, s)) y) ∧
  (¬a.2.2 = true → y = (.ok (.meth (cs "coroutine AbstractServer.__aexit__")), s))
theorem exitS_iff {a w s y} : ExitSAt a w s y ↔ Gives (exitS a) w s y := by unfold ExitSAt exitS; exact gives_if (inCoro_iff fun _ => by pk; exact awaited_iff fun _ _ => gives_pure) gives_pure
structure SoonArgs where
  self : V
  callback : V
  args : List V
  context : Option V
def callSoon (a : SoonArgs) : L V := do let v ← me a.self "call_later" (.int 0 :: a.callback :: a.args) [(cs "context", dflt a.context .none)]; return v
def CallSoonAt (a : SoonArgs) (w : World) (s : S) (y : R V) : Prop := ∀ c, Arg a.context .none c → MethK a.self "call_later" (.int 0 :: a.callback :: a.args) [(cs "context", c)] w s y fun v s => y = (.ok v, s)
theorem callSoon_iff {a w s y} : CallSoonAt a w s y ↔ Gives (callSoon a) w s y := by unfold CallSoonAt callSoon; rw [one_iff fun _ => arg_iff]; pk

/-! ### The policy (:709-735) and the functions of the module (:756-880) -/
def policyInit (o : V) : L V := do let l ← me o "_Local"; let _ ← sets o "_local" l; return .none
def PolicyInitAt (o : V) (w : World) (s : S) (y : R V) : Prop := MethK o "_Local" [] [] w s y fun l s => Put o "_local" l w s y fun s => y = (.ok .none, s)
theorem policyInit_iff {o w s y} : PolicyInitAt o w s y ↔ Gives (policyInit o) w s y := by unfold PolicyInitAt policyInit; pk
def policyGet (o : V) : L V := do
  if (← rd (← rd o "_local") "_loop") = .none then do let t ← fn "threading.current_thread"; let n ← rd t "name"; let u ← lift (pctRep n); fail (builtinX "RuntimeError" [] (cs "There is no current event loop in thread " ++ (u ++ cs ".")))
  else do let l ← rd o "_local"; let v ← rd l "_loop"; return v
def PolicyGetAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_local" w s y fun l s => ReadP l "_loop" w s y fun v s =>
  (v = .none → On (w.ask "threading.current_thread" [] s) y fun t s => ReadP t "name" w s y fun n s => PctRep n w s y fun u s => y = (.error (builtinX "RuntimeError" [] (cs "There is no current event loop in thread " ++ (u ++ cs "."))), s)) ∧
  (¬v = .none → ReadP o "_local" w s y fun l s => ReadP l "_loop" w s y fun v s => y = (.ok v, s))
theorem policyGet_iff {o w s y} : PolicyGetAt o w s y ↔ Gives (policyGet o) w s y := by unfold PolicyGetAt policyGet; pk; refine step_iff (fun _ h => pctRep_iff h) fun _ _ => ?_; pk
/-- `v is not None and not isinstance(v, c)`; then the TypeError with the text t and the name of the class of v, and else p -/
def onlyA (c t : String) (v : V) (p : L V) : L V := do
  if v = .none then p else do
    if (← is (← fn "isinstance" [v, cls c])) = true then p else do let k ← fn "type" [v]; let n ← rd k "__name__"; let u ← lift (fmtA n); fail (typeX (cs t ++ (u ++ cs "'")))
def OnlyA (c t : String) (v : V) (w : World) (s : S) (y : R V) (K : S → Prop) : Prop := (v = .none → K s) ∧ (¬v = .none → On (w.ask "isinstance" [v, .meth (cs c)] s) y fun i s => Truth i w s y fun b s => (b = true → K s) ∧
  (¬b = true → On (w.ask "type" [v] s) y fun k s => ReadP k "__name__" w s y fun n s => FmtA n w s y fun u s => y = (.error (builtinX "TypeError" [] (cs t ++ (u ++ cs "'"))), s)))
theorem onlyA_iff {c t v p w s y K} (h : ∀ s, K s ↔ Gives p w s y) : OnlyA c t v w s y K ↔ Gives (onlyA c t v p) w s y := by
  unfold OnlyA onlyA; refine gives_if (h _) ?_; refine step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (h _) ?_
  refine step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => fmtA_iff h) fun _ _ => gives_raise
/-- a is self and loop. -/
def policySet (a : V × V) : L V := onlyA "AbstractEventLoop" "loop must be an instance of AbstractEventLoop or None, not '" a.2 do let l ← rd a.1 "_local"; let _ ← sets l "_loop" a.2; return .none
def PolicySetAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := OnlyA "AbstractEventLoop" "loop must be an instance of AbstractEventLoop or None, not '" a.2 w s y fun s => ReadP a.1 "_local" w s y fun l s => Put l "_loop" a.2 w s y fun s => y = (.ok .none, s)
theorem policySet_iff {a w s y} : PolicySetAt a w s y ↔ Gives (policySet a) w s y := onlyA_iff fun _ => by pk
def policyNew (o : V) : L V := do let v ← me o "_loop_factory"; return v
def PolicyNewAt (o : V) (w : World) (s : S) (y : R V) : Prop := MethK o "_loop_factory" [] [] w s y fun v s => y = (.ok v, s)
theorem policyNew_iff {o w s y} : PolicyNewAt o w s y ↔ Gives (policyNew o) w s y := by unfold PolicyNewAt policyNew; pk
/-- The global _event_loop_policy -/
def gE : M V := heldM "events._event_loop_policy" (noGlobalX "_event_loop_policy")
def GEAt {β : Type} (s : S) (y : R β) (K : V → S → Prop) : Prop := Held s "events._event_loop_policy" (builtinX "NameError" [] (cs "name '_event_loop_policy' is not defined")) y fun v => K v s
theorem gE_iff {β : Type} {w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : GEAt s y K ↔ y = Then (gE w s) k := held_iff fun _ => h _ _
def nowE (v : V) (s : S) : S := s.put [(cs "events._event_loop_policy", v)]
def setE (v : V) : M V := fun _ s => (.ok .none, nowE v s)
/-- The global is v now. -/
def PutE (v : V) (s : S) (K : S → Prop) : Prop := K (nowE v s)
theorem putE_iff {β : Type} {v} {w : World} {s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K s ↔ y = k v s) : PutE v s K ↔ y = Then (setE v w s) k := h .none _
macro "ek" : tactic => `(tactic| repeat' first
  | with_reducible refine step_iff (fun _ h => gE_iff h) fun _ _ => ?_
  | with_reducible exact last_iff (gE_iff fun _ _ => Iff.rfl)
  | with_reducible refine step_iff (fun _ h => putE_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => unpackZ_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => compared_iff' h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => newOf_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => newD_iff h) fun _ _ => ?_
  | cp1)
/-- get_running_loop() in Python; the name _get_running_loop is that of C when it is there. -/
def runningLoop (_ : Unit) : L V := do let l ← fn "_get_running_loop"; if l = .none then fail (builtinX "RuntimeError" [] (cs "no running event loop")) else return l
def RunningLoopAt (_ : Unit) (w : World) (s : S) (y : R V) : Prop := On (w.ask "_get_running_loop" [] s) y fun l s => (l = .none → y = (.error (builtinX "RuntimeError" [] (cs "no running event loop")), s)) ∧ (¬l = .none → y = (.ok l, s))
theorem runningLoop_iff {a w s y} : RunningLoopAt a w s y ↔ Gives (runningLoop a) w s y := by unfold RunningLoopAt runningLoop; pk
/-- _set_running_loop() in Python -/
def setRunning (l : V) : L V := do let g ← fn "os.getpid"; let _ ← sets (cls "_running_loop") "loop_pid" (V.list [l, g]); return .none
def SetRunningAt (l : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "os.getpid" [] s) y fun g s => Put (.meth (cs "_running_loop")) "loop_pid" (V.list [l, g]) w s y fun s => y = (.ok .none, s)
theorem setRunning_iff {a w s y} : SetRunningAt a w s y ↔ Gives (setRunning a) w s y := by unfold SetRunningAt setRunning; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure
/-- `from .m import _DefaultEventLoopPolicy` and `_event_loop_policy = _DefaultEventLoopPolicy()` -/
def policyFrom (m : String) : L V := do let c ← fn "import" [.str (cs m), V.list [.str (cs "_DefaultEventLoopPolicy")]]; let p ← app c []; let _ ← lift (setE p); return .none
def PolicyFrom (m : String) (w : World) (s : S) (y : R V) : Prop := On (w.ask "import" [.str (cs m), V.list [.str (cs "_DefaultEventLoopPolicy")]] s) y fun c s => Called c [] [] w s y fun p s => PutE p s fun s => y = (.ok .none, s)
theorem policyFrom_iff {m w s y} : PolicyFrom m w s y ↔ Gives (policyFrom m) w s y := by unfold PolicyFrom policyFrom; ek
def policyMake (_ : Unit) : L V := do
  let p ← lift gE
  if p = .none then do let n ← rd (cls "sys") "platform"; let e ← lift (eqM n (.str (cs "win32"))); if (← is e) = true then policyFrom "windows_events" else policyFrom "unix_events"
  else return .none
def PolicyMake (w : World) (s : S) (y : R V) : Prop := GEAt s y fun p s => (p = .none → ReadP (.meth (cs "sys")) "platform" w s y fun n s => Compared n (.str (cs "win32")) w s y fun e s => Truth e w s y fun b s =>
  (b = true → PolicyFrom "windows_events" w s y) ∧ (¬b = true → PolicyFrom "unix_events" w s y)) ∧ (¬p = .none → y = (.ok .none, s))
theorem policyMake_iff {w s y} : PolicyMake w s y ↔ Gives (policyMake ()) w s y := by unfold PolicyMake policyMake; ek <;> exact policyFrom_iff
theorem gives_ret {α : Type} {m : L α} {w s y} : Gives (m >>= fun v => pure v) w s y ↔ Gives m w s y := by
  rw [gives_bind]; constructor
  · rintro ⟨⟨r, t⟩, h, g⟩; cases r with
    | error e => cases g; exact h
    | ok v => have g := gives_pure.2 g; subst g; exact h
  · intro h; refine ⟨y, h, ?_⟩; rcases y with ⟨e | v, t⟩
    · rfl
    · exact gives_pure.1 rfl
/-- _init_event_loop_policy() -/
def initPolicy (_ : Unit) : L V := do let v ← withL (cls "_lock") (policyMake ()); return v
def InitPolicyAt (_ : Unit) (w : World) (s : S) (y : R V) : Prop := WithL (.meth (cs "_lock")) (fun s r => PolicyMake w s r) w s y fun v s => y = (.ok v, s)
theorem initPolicy_iff {a w s y} : InitPolicyAt a w s y ↔ Gives (initPolicy a) w s y := by unfold InitPolicyAt initPolicy; rw [← gives_ret]; exact withL_iff (fun _ _ => policyMake_iff) fun _ _ => gives_pure
/-- _get_event_loop_policy() -/
def getPolicy (_ : Unit) : L V := do let p ← lift gE; if p = .none then do let _ ← fn "_init_event_loop_policy"; let v ← lift gE; return v else do let v ← lift gE; return v
def GetPolicyAt (_ : Unit) (w : World) (s : S) (y : R V) : Prop := GEAt s y fun p s => (p = .none → On (w.ask "_init_event_loop_policy" [] s) y fun _ s => GEAt s y fun v s => y = (.ok v, s)) ∧ (¬p = .none → GEAt s y fun v s => y = (.ok v, s))
theorem getPolicy_iff {a w s y} : GetPolicyAt a w s y ↔ Gives (getPolicy a) w s y := by unfold GetPolicyAt getPolicy; ek
/-- `warnings._deprecated(n, remove=(3, 16))` -/
def oldName (n : String) : L V := fn "warnings._deprecated" [.str (cs n)] [(cs "remove", V.list [.int 3, .int 16])]
/-- get_event_loop_policy() -/
def getPolicyOld (_ : Unit) : L V := do let _ ← oldName "asyncio.get_event_loop_policy"; let v ← fn "_get_event_loop_policy"; return v
def GetPolicyOldAt (_ : Unit) (w : World) (s : S) (y : R V) : Prop := On (w.ask "warnings._deprecated" [.str (cs "asyncio.get_event_loop_policy")] s [(cs "remove", V.list [.int 3, .int 16])]) y fun _ s => On (w.ask "_get_event_loop_policy" [] s) y fun v s => y = (.ok v, s)
theorem getPolicyOld_iff {a w s y} : GetPolicyOldAt a w s y ↔ Gives (getPolicyOld a) w s y := by unfold GetPolicyOldAt getPolicyOld oldName; pk
/-- _set_event_loop_policy() -/
def setPolicy (p : V) : L V := onlyA "_AbstractEventLoopPolicy" "policy must be an instance of AbstractEventLoopPolicy or None, not '" p do let _ ← lift (setE p); return .none
def SetPolicyAt (p : V) (w : World) (s : S) (y : R V) : Prop := OnlyA "_AbstractEventLoopPolicy" "policy must be an instance of AbstractEventLoopPolicy or None, not '" p w s y fun s => PutE p s fun s => y = (.ok .none, s)
theorem setPolicy_iff {a w s y} : SetPolicyAt a w s y ↔ Gives (setPolicy a) w s y := onlyA_iff fun _ => by ek
/-- set_event_loop_policy() -/
def setPolicyOld (p : V) : L V := do let _ ← oldName "asyncio.set_event_loop_policy"; let _ ← fn "_set_event_loop_policy" [p]; return .none
def SetPolicyOldAt (p : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "warnings._deprecated" [.str (cs "asyncio.set_event_loop_policy")] s [(cs "remove", V.list [.int 3, .int 16])]) y fun _ s => On (w.ask "_set_event_loop_policy" [p] s) y fun _ s => y = (.ok .none, s)
theorem setPolicyOld_iff {a w s y} : SetPolicyOldAt a w s y ↔ Gives (setPolicyOld a) w s y := by unfold SetPolicyOldAt setPolicyOld oldName; pk
/-- get_event_loop() in Python -/
def getLoop (_ : Unit) : L V := do let l ← fn "_get_running_loop"; if l = .none then do let p ← fn "_get_event_loop_policy"; let v ← me p "get_event_loop"; return v else return l
def GetLoopAt (_ : Unit) (w : World) (s : S) (y : R V) : Prop := On (w.ask "_get_running_loop" [] s) y fun l s => (l = .none → On (w.ask "_get_event_loop_policy" [] s) y fun p s => MethK p "get_event_loop" [] [] w s y fun v s => y = (.ok v, s)) ∧ (¬l = .none → y = (.ok l, s))
theorem getLoop_iff {a w s y} : GetLoopAt a w s y ↔ Gives (getLoop a) w s y := by unfold GetLoopAt getLoop; pk
def setLoop (l : V) : L V := do let p ← fn "_get_event_loop_policy"; let _ ← me p "set_event_loop" [l]; return .none
def SetLoopAt (l : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "_get_event_loop_policy" [] s) y fun p s => MethK p "set_event_loop" [l] [] w s y fun _ s => y = (.ok .none, s)
theorem setLoop_iff {a w s y} : SetLoopAt a w s y ↔ Gives (setLoop a) w s y := by unfold SetLoopAt setLoop; pk
def newLoop (_ : Unit) : L V := do let p ← fn "_get_event_loop_policy"; let v ← me p "new_event_loop"; return v
def NewLoopAt (_ : Unit) (w : World) (s : S) (y : R V) : Prop := On (w.ask "_get_event_loop_policy" [] s) y fun p s => MethK p "new_event_loop" [] [] w s y fun v s => y = (.ok v, s)
theorem newLoop_iff {a w s y} : NewLoopAt a w s y ↔ Gives (newLoop a) w s y := by unfold NewLoopAt newLoop; pk
def forkEnd : L V := do let _ ← fn "_set_running_loop" [.none]; let _ ← fn "signal.set_wakeup_fd" [.int (-1)]; return .none
def ForkEnd (w : World) (s : S) (y : R V) : Prop := On (w.ask "_set_running_loop" [.none] s) y fun _ s => On (w.ask "signal.set_wakeup_fd" [.int (-1)] s) y fun _ s => y = (.ok .none, s)
theorem forkEnd_iff {w s y} : ForkEnd w s y ↔ Gives forkEnd w s y := by unfold ForkEnd forkEnd; pk
/-- on_fork() -/
def onFork (_ : Unit) : L V := do
  let p ← lift gE
  if p = .none then forkEnd else do let l ← fn "_BaseDefaultEventLoopPolicy._Local"; let p ← lift gE; let _ ← sets p "_local" l; forkEnd
def OnForkAt (_ : Unit) (w : World) (s : S) (y : R V) : Prop := GEAt s y fun p s => (p = .none → ForkEnd w s y) ∧ (¬p = .none → On (w.ask "_BaseDefaultEventLoopPolicy._Local" [] s) y fun l s => GEAt s y fun p s => Put p "_local" l w s y fun s => ForkEnd w s y)
theorem onFork_iff {a w s y} : OnForkAt a w s y ↔ Gives (onFork a) w s y := by unfold OnForkAt onFork; ek <;> exact forkEnd_iff
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
