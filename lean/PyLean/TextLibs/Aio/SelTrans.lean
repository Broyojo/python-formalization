import PyLean.TextLibs.Aio.SelSock

/-! Lib/asyncio/selector_events.py, CPython 3.15.2: _SelectorTransport (:766-937), with the laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

structure SelWireBy where
  self : V
  loop : V
  sock : V
  protocol : V
  extra : Option V
  server : Option V
  context : Option V
/-- `self._extra[k] = v` -/
def stExtra (k : String) (o v : V) : L Unit := do let x ← rd o "_extra"; let _ ← lift (itemSet x (st k) v); return ()
def StExtra (k : String) (o v : V) (w : World) (s : S) (y : R Unit) : Prop := ReadP o "_extra" w s y fun x s => ItemSet x (st k) v w s y fun s => y = (.ok (()), s)
theorem stExtra_iff {k o v w s y} : StExtra k o v w s y ↔ Gives (stExtra k o v) w s y := by
  unfold StExtra stExtra; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => itemSet_iff h) fun _ _ => gives_pure
/-- `self._extra[k] = q.n()`, and `self._extra[k] = None` after an OSError of this statement, be it of q.n() or of the storing -/
def stAddr (k n : String) (o q : V) : L Unit := do match ← tryL (α := Unit) (do let v ← me q n [] []; let _ ← stExtra k o v; return ()) ["OSError"] with | .inl _e => (stExtra k o .none) | .inr _v => (return ())
def StAddr (k n : String) (o q : V) (w : World) (s : S) (y : R Unit) : Prop := Caught (fun z' : R Unit => MethK q n [] [] w s z' fun v s => Behind (StExtra k o v w s) z' fun _ s => z' = (.ok (()), s)) ["OSError"] y (fun _e s => StExtra k o .none w s y) (fun _v s => y = (.ok (()), s))
theorem stAddr_iff {k n o q w s y} : StAddr k n o q w s y ↔ Gives (stAddr k n o q) w s y := by
  unfold StAddr stAddr; exact caught_iff (fun _ => step_iff (fun _ h => methK_iff' h) fun _ _ => behind_iff (fun _ => stExtra_iff) fun _ _ => gives_pure) (fun _ _ => stExtra_iff) (fun _ _ => gives_pure)
/-- __init__(loop, sock, protocol, extra=None, server=None, context=None) (:778-805); super().__init__(extra, loop) is that of transports._FlowControlMixin. -/
def stInit (a : SelWireBy) : L V := do let x := dflt a.extra .none; let g := dflt a.server .none; let c := dflt a.context .none; let _ ← flowInit (a.self, some x, some a.loop); let t ← fn "trsock.TransportSocket" [a.sock] []; let _ ← stExtra "socket" a.self t; let _ ← stAddr "sockname" "getsockname" a.self a.sock; let x ← rd a.self "_extra"; let b ← lift (inM (st "peername") x); let _ ← whenL (!b) (do let _ ← stAddr "peername" "getpeername" a.self a.sock; return ()); let _ ← sets a.self "_sock" a.sock; let i ← me a.sock "fileno" [] []; let _ ← sets a.self "_sock_fd" i; let _ ← sets a.self "_context" c; let _ ← sets a.self "_protocol_connected" (.bool false); let _ ← me a.self "set_protocol" [a.protocol] []; let _ ← sets a.self "_server" g; let q ← fn "collections.deque" [] []; let _ ← sets a.self "_buffer" q; let _ ← sets a.self "_buffer_size" (.int 0); let _ ← sets a.self "_conn_lost" (.int 0); let _ ← sets a.self "_closing" (.bool false); let _ ← sets a.self "_paused" (.bool false); let s' ← rd a.self "_server"; let _ ← whenL (decide (s' ≠ .none)) (do let s' ← rd a.self "_server"; let _ ← me s' "_attach" [a.self] []; return ()); let d ← rd a.loop "_transports"; let i ← rd a.self "_sock_fd"; let _ ← lift (itemSet d i a.self); return .none
def StInit (a : SelWireBy) (w : World) (s : S) (y : R V) : Prop := ∀ x, Arg a.extra .none x → ∀ g, Arg a.server .none g → ∀ c, Arg a.context .none c → Behind (FlowInitAt (a.self, some x, some a.loop) w s) y fun _ s => On (w.ask "trsock.TransportSocket" [a.sock] s []) y fun t s => Behind (StExtra "socket" a.self t w s) y fun _ s => Behind (StAddr "sockname" "getsockname" a.self a.sock w s) y fun _ s => ReadP a.self "_extra" w s y fun x s => InAt (st "peername") x w s y fun b s => Behind (WhenL (!b) (fun s z' => Behind (StAddr "peername" "getpeername" a.self a.sock w s) z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => Put a.self "_sock" a.sock w s y fun s => MethK a.sock "fileno" [] [] w s y fun i s => Put a.self "_sock_fd" i w s y fun s => Put a.self "_context" c w s y fun s => Put a.self "_protocol_connected" (.bool false) w s y fun s => MethK a.self "set_protocol" [a.protocol] [] w s y fun _ s => Put a.self "_server" g w s y fun s => On (w.ask "collections.deque" [] s []) y fun q s => Put a.self "_buffer" q w s y fun s => Put a.self "_buffer_size" (.int 0) w s y fun s => Put a.self "_conn_lost" (.int 0) w s y fun s => Put a.self "_closing" (.bool false) w s y fun s => Put a.self "_paused" (.bool false) w s y fun s => ReadP a.self "_server" w s y fun s' s => Behind (WhenL (decide (s' ≠ .none)) (fun s z' => ReadP a.self "_server" w s z' fun s' s => MethK s' "_attach" [a.self] [] w s z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => ReadP a.loop "_transports" w s y fun d s => ReadP a.self "_sock_fd" w s y fun i s => ItemSet d i a.self w s y fun s => y = (.ok (.none), s)
theorem stInit_iff {a w s y} : StInit a w s y ↔ Gives (stInit a) w s y := by
  unfold StInit stInit; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (behind_iff (fun _ => flowInit_iff) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => stExtra_iff) fun _ _ => behind_iff (fun _ => stAddr_iff) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => in_iff h) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => behind_iff (fun _ => stAddr_iff) fun _ _ => gives_pure) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => itemSet_iff h) fun _ _ => gives_pure)))
/-- 'closed' or 'closing' in the repr -/
def stState (o : V) : L (List V) := do let q ← rd o "_sock"; if q = .none then return [st "closed"] else do let b ← flagL o "_closing"; if b = true then return [st "closing"] else return []
def StState (o : V) (w : World) (s : S) (y : R (List V)) : Prop := ReadP o "_sock" w s y fun q s => (q = .none → y = (.ok ([st "closed"]), s)) ∧ (¬q = .none → Behind (FlagL o "_closing" w s) y fun b s => (b = true → y = (.ok ([st "closing"]), s)) ∧ (¬b = true → y = (.ok ([]), s)))
theorem stState_iff {o w s y} : StState o w s y ↔ Gives (stState o) w s y := by
  unfold StState stState; exact step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (gives_pure) (gives_pure))
/-- Is the selector asked for the event k of this transport? -/
def stPolls (k : Int) (o : V) : L Bool := do let l ← rd o "_loop"; let p ← rd l "_selector"; let i ← rd o "_sock_fd"; let v ← slTest (p, i, .int k); lift (truthM v) >>= fun b => return b
def StPolls (k : Int) (o : V) (w : World) (s : S) (y : R Bool) : Prop := ReadP o "_loop" w s y fun l s => ReadP l "_selector" w s y fun p s => ReadP o "_sock_fd" w s y fun i s => Behind (SlTest (p, i, .int k) w s) y fun v s => Truth v w s y fun b s => y = (.ok (b), s)
theorem stPolls_iff {k o w s y} : StPolls k o w s y ↔ Gives (stPolls k o) w s y := by
  unfold StPolls stPolls; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => slTest_iff) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_pure
/-- What the repr says while there is a loop that is open -/
def stLive (o : V) : L (List V) := do let l ← rd o "_loop"; if l = .none then return [] else do let l ← rd o "_loop"; let c ← askB l "is_closed" [] []; if c = true then return [] else do let r ← stPolls 1 o; let w' ← stPolls 2 o; let z ← me o "get_write_buffer_size" [] []; let z ← lift (fmtA z); return [st (if r = true then "read=polling" else "read=idle"), .str (cs (if w' = true then "write=<polling, bufsize=" else "write=<idle, bufsize=") ++ (z ++ cs ">"))]
def StLive (o : V) (w : World) (s : S) (y : R (List V)) : Prop := ReadP o "_loop" w s y fun l s => (l = .none → y = (.ok ([]), s)) ∧ (¬l = .none → ReadP o "_loop" w s y fun l s => Behind (AskB l "is_closed" [] [] w s) y fun c s => (c = true → y = (.ok ([]), s)) ∧ (¬c = true → Behind (StPolls 1 o w s) y fun r s => Behind (StPolls 2 o w s) y fun w' s => MethK o "get_write_buffer_size" [] [] w s y fun z s => FmtA z w s y fun z s => y = (.ok ([st (if r = true then "read=polling" else "read=idle"), .str (cs (if w' = true then "write=<polling, bufsize=" else "write=<idle, bufsize=") ++ (z ++ cs ">"))]), s)))
theorem stLive_iff {o w s y} : StLive o w s y ↔ Gives (stLive o) w s y := by
  unfold StLive stLive; exact step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => askB_iff) fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => stPolls_iff) fun _ _ => behind_iff (fun _ => stPolls_iff) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => fmtA_iff h) fun _ _ => gives_pure))
/-- __repr__() (:807-833) -/
def stRepr (o : V) : L V := do let c ← rd o "__class__"; let n ← rd c "__name__"; let p ← stState o; let i ← rd o "_sock_fd"; let i ← lift (fmtA i); let q ← stLive o; let t ← joinedL (n :: (p ++ (.str (cs "fd=" ++ i) :: q))); return .str (cs "<" ++ (t ++ cs ">"))
def StRepr (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "__class__" w s y fun c s => ReadP c "__name__" w s y fun n s => Behind (StState o w s) y fun p s => ReadP o "_sock_fd" w s y fun i s => FmtA i w s y fun i s => Behind (StLive o w s) y fun q s => Behind (JoinedL (n :: (p ++ (.str (cs "fd=" ++ i) :: q))) w s) y fun t s => y = (.ok (.str (cs "<" ++ (t ++ cs ">"))), s)
theorem stRepr_iff {o w s y} : StRepr o w s y ↔ Gives (stRepr o) w s y := by
  unfold StRepr stRepr; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => stState_iff) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => fmtA_iff h) fun _ _ => behind_iff (fun _ => stLive_iff) fun _ _ => behind_iff (fun _ => joinedL_iff) fun _ _ => gives_pure
/-- abort() (:835-836) -/
def stAbort (o : V) : L V := do let _ ← me o "_force_close" [.none] []; return .none
def StAbort (o : V) (w : World) (s : S) (y : R V) : Prop := MethK o "_force_close" [.none] [] w s y fun _ s => y = (.ok (.none), s)
theorem stAbort_iff {o w s y} : StAbort o w s y ↔ Gives (stAbort o) w s y := by
  unfold StAbort stAbort; exact step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- set_protocol(protocol) (:838-840) -/
def stSetProto (a : V × V) : L V := do let _ ← sets a.1 "_protocol" a.2; let _ ← sets a.1 "_protocol_connected" (.bool true); return .none
def StSetProto (a : V × V) (w : World) (s : S) (y : R V) : Prop := Put a.1 "_protocol" a.2 w s y fun s => Put a.1 "_protocol_connected" (.bool true) w s y fun s => y = (.ok (.none), s)
theorem stSetProto_iff {a w s y} : StSetProto a w s y ↔ Gives (stSetProto a) w s y := by
  unfold StSetProto stSetProto; exact step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure
/-- is_reading() (:848-849) -/
def stReading (o : V) : L V := do let c ← askB o "is_closing" [] []; if c = true then return .bool false else do let b ← flagL o "_paused"; return .bool !b
def StReading (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (AskB o "is_closing" [] [] w s) y fun c s => (c = true → y = (.ok (.bool false), s)) ∧ (¬c = true → Behind (FlagL o "_paused" w s) y fun b s => y = (.ok (.bool !b), s))
theorem stReading_iff {o w s y} : StReading o w s y ↔ Gives (stReading o) w s y := by
  unfold StReading stReading; exact behind_iff (fun _ => askB_iff) fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => flagL_iff) fun _ _ => gives_pure)
/-- A line of the log in debug mode -/
def stTell (t : String) (o : V) : L Unit := do let l ← rd o "_loop"; let d ← askB l "get_debug" [] []; whenL d (do let _ ← fn "logger.debug" [st t,o] []; return ())
def StTell (t : String) (o : V) (w : World) (s : S) (y : R Unit) : Prop := ReadP o "_loop" w s y fun l s => Behind (AskB l "get_debug" [] [] w s) y fun d s => WhenL d (fun s z' => On (w.ask "logger.debug" [st t,o] s []) z' fun _ s => z' = (.ok (()), s)) s y
theorem stTell_iff {t o w s y} : StTell t o w s y ↔ Gives (stTell t o) w s y := by
  unfold StTell stTell; exact step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => askB_iff) fun _ _ => whenL_iff fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure
/-- pause_reading() (:851-857) -/
def stPause (o : V) : L V := do let r ← askB o "is_reading" [] []; if r = true then do let _ ← sets o "_paused" (.bool true); let l ← rd o "_loop"; let f ← rd l "_remove_reader"; let i ← rd o "_sock_fd"; let _ ← app f [i] []; let _ ← stTell "%r pauses reading" o; return .none else return .none
def StPause (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (AskB o "is_reading" [] [] w s) y fun r s => (r = true → Put o "_paused" (.bool true) w s y fun s => ReadP o "_loop" w s y fun l s => ReadP l "_remove_reader" w s y fun f s => ReadP o "_sock_fd" w s y fun i s => Called f [i] [] w s y fun _ s => Behind (StTell "%r pauses reading" o w s) y fun _ s => y = (.ok (.none), s)) ∧ (¬r = true → y = (.ok (.none), s))
theorem stPause_iff {o w s y} : StPause o w s y ↔ Gives (stPause o) w s y := by
  unfold StPause stPause; exact behind_iff (fun _ => askB_iff) fun _ _ => gives_if (step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => behind_iff (fun _ => stTell_iff) fun _ _ => gives_pure) (gives_pure)
/-- `self._closing or not self._paused` -/
def stStays (o : V) : L Bool := do let c ← flagL o "_closing"; if c = true then return true else do let p ← flagL o "_paused"; return !p
def StStays (o : V) (w : World) (s : S) (y : R Bool) : Prop := Behind (FlagL o "_closing" w s) y fun c s => (c = true → y = (.ok (true), s)) ∧ (¬c = true → Behind (FlagL o "_paused" w s) y fun p s => y = (.ok (!p), s))
theorem stStays_iff {o w s y} : StStays o w s y ↔ Gives (stStays o) w s y := by
  unfold StStays stStays; exact behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => flagL_iff) fun _ _ => gives_pure)
/-- resume_reading() (:859-865) -/
def stResume (o : V) : L V := do let b ← stStays o; if b = true then return .none else do let _ ← sets o "_paused" (.bool false); let f ← rd o "_add_reader"; let i ← rd o "_sock_fd"; let r ← rd o "_read_ready"; let _ ← app f [i,r] []; let _ ← stTell "%r resumes reading" o; return .none
def StResume (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (StStays o w s) y fun b s => (b = true → y = (.ok (.none), s)) ∧ (¬b = true → Put o "_paused" (.bool false) w s y fun s => ReadP o "_add_reader" w s y fun f s => ReadP o "_sock_fd" w s y fun i s => ReadP o "_read_ready" w s y fun r s => Called f [i,r] [] w s y fun _ s => Behind (StTell "%r resumes reading" o w s) y fun _ s => y = (.ok (.none), s))
theorem stResume_iff {o w s y} : StResume o w s y ↔ Gives (stResume o) w s y := by
  unfold StResume stResume; exact behind_iff (fun _ => stStays_iff) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => behind_iff (fun _ => stTell_iff) fun _ _ => gives_pure)
/-- The end of a transport is planned: _conn_lost goes up by 1 and _call_connection_lost(x) is given to the loop. -/
def stLeave (x o : V) : L V := do let f ← rd o "_call_soon"; let g ← rd o "_call_connection_lost"; let _ ← app f [g,x] []; return .none
def StLeave (x o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_call_soon" w s y fun f s => ReadP o "_call_connection_lost" w s y fun g s => Called f [g,x] [] w s y fun _ s => y = (.ok (.none), s)
theorem stLeave_iff {x o w s y} : StLeave x o w s y ↔ Gives (stLeave x o) w s y := by
  unfold StLeave stLeave; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure
/-- `self._conn_lost += 1` -/
def stUp (o : V) : L Unit := do let n ← rd o "_conn_lost"; let n ← lift (plusM "+=" n (.int 1)); let _ ← sets o "_conn_lost" n; return ()
def StUp (o : V) (w : World) (s : S) (y : R Unit) : Prop := ReadP o "_conn_lost" w s y fun n s => PlusAt "+=" n (.int 1) w s y fun n s => Put o "_conn_lost" n w s y fun s => y = (.ok (()), s)
theorem stUp_iff {o w s y} : StUp o w s y ↔ Gives (stUp o) w s y := by
  unfold StUp stUp; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => plusAt_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure
/-- `self._loop.n(self._sock_fd)` -/
def stQuiet (n : String) (o : V) : L Unit := do let l ← rd o "_loop"; let f ← rd l n; let i ← rd o "_sock_fd"; let _ ← app f [i] []; return ()
def StQuiet (n : String) (o : V) (w : World) (s : S) (y : R Unit) : Prop := ReadP o "_loop" w s y fun l s => ReadP l n w s y fun f s => ReadP o "_sock_fd" w s y fun i s => Called f [i] [] w s y fun _ s => y = (.ok (()), s)
theorem stQuiet_iff {n o w s y} : StQuiet n o w s y ↔ Gives (stQuiet n o) w s y := by
  unfold StQuiet stQuiet; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure
/-- close() (:867-875) -/
def stClose (o : V) : L V := do let c ← flagL o "_closing"; if c = true then return .none else do let _ ← sets o "_closing" (.bool true); let _ ← stQuiet "_remove_reader" o; let b ← flagL o "_buffer"; if b = true then return .none else do let _ ← stUp o; let _ ← stQuiet "_remove_writer" o; stLeave .none o
def StClose (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (FlagL o "_closing" w s) y fun c s => (c = true → y = (.ok (.none), s)) ∧ (¬c = true → Put o "_closing" (.bool true) w s y fun s => Behind (StQuiet "_remove_reader" o w s) y fun _ s => Behind (FlagL o "_buffer" w s) y fun b s => (b = true → y = (.ok (.none), s)) ∧ (¬b = true → Behind (StUp o w s) y fun _ s => Behind (StQuiet "_remove_writer" o w s) y fun _ s => StLeave .none o w s y))
theorem stClose_iff {o w s y} : StClose o w s y ↔ Gives (stClose o) w s y := by
  unfold StClose stClose; exact behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => put_iff h) fun _ _ => behind_iff (fun _ => stQuiet_iff) fun _ _ => behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => stUp_iff) fun _ _ => behind_iff (fun _ => stQuiet_iff) fun _ _ => stLeave_iff))
/-- __del__(_warn=warnings.warn) (:877-882) -/
def stDel (a : V × Option V) : L V := do let q ← rd a.1 "_sock"; if q = .none then return .none else do let r ← lift (repA a.1); let _ ← warnBy a.2 [.str (cs "unclosed transport " ++ r),cls "ResourceWarning"] [(cs "source",a.1)]; let q ← rd a.1 "_sock"; let _ ← me q "close" [] []; let g ← rd a.1 "_server"; if g = .none then return .none else do let g ← rd a.1 "_server"; let _ ← me g "_detach" [a.1] []; return .none
def StDel (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ReadP a.1 "_sock" w s y fun q s => (q = .none → y = (.ok (.none), s)) ∧ (¬q = .none → RepW w y .whole a.1 s fun r s => Behind (WarnBy a.2 [.str (cs "unclosed transport " ++ r),cls "ResourceWarning"] [(cs "source",a.1)] w s) y fun _ s => ReadP a.1 "_sock" w s y fun q s => MethK q "close" [] [] w s y fun _ s => ReadP a.1 "_server" w s y fun g s => (g = .none → y = (.ok (.none), s)) ∧ (¬g = .none → ReadP a.1 "_server" w s y fun g s => MethK g "_detach" [a.1] [] w s y fun _ s => y = (.ok (.none), s)))
theorem stDel_iff {a w s y} : StDel a w s y ↔ Gives (stDel a) w s y := by
  unfold StDel stDel; exact step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => repW_iff h) fun _ _ => behind_iff (fun _ => warnBy_iff) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure))
/-- _fatal_error(exc, message='Fatal error on transport') (:884-896), for an exception -/
def stFatal (a : V × X × Option V) : L V := do let m := dflt a.2.2 (st "Fatal error on transport"); if a.2.1.is "OSError" = true then do let l ← rd a.1 "_loop"; let d ← askB l "get_debug" [] []; let _ ← whenL d (do let _ ← fn "logger.debug" [st "%r: %s",a.1,m] [(cs "exc_info",.bool true)]; return ()); let _ ← me a.1 "_force_close" [excObj a.2.1] []; return .none else do let l ← rd a.1 "_loop"; let f ← rd l "call_exception_handler"; let p ← rd a.1 "_protocol"; let d ← lift (newM 0 (.dict (V.list [V.list [st "message", m], V.list [st "exception", excObj a.2.1], V.list [st "transport", a.1], V.list [st "protocol", p]]))); let _ ← app f [d] []; let _ ← me a.1 "_force_close" [excObj a.2.1] []; return .none
def StFatal (a : V × X × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ m, Arg a.2.2 (st "Fatal error on transport") m → (a.2.1.is "OSError" = true → ReadP a.1 "_loop" w s y fun l s => Behind (AskB l "get_debug" [] [] w s) y fun d s => Behind (WhenL d (fun s z' => On (w.ask "logger.debug" [st "%r: %s",a.1,m] s [(cs "exc_info",.bool true)]) z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => MethK a.1 "_force_close" [excObj a.2.1] [] w s y fun _ s => y = (.ok (.none), s)) ∧ (¬(a.2.1.is "OSError" = true) → ReadP a.1 "_loop" w s y fun l s => ReadP l "call_exception_handler" w s y fun f s => ReadP a.1 "_protocol" w s y fun p s => NewD (.dict (V.list [V.list [st "message", m], V.list [st "exception", excObj a.2.1], V.list [st "transport", a.1], V.list [st "protocol", p]])) s y fun d s => Called f [d] [] w s y fun _ s => MethK a.1 "_force_close" [excObj a.2.1] [] w s y fun _ s => y = (.ok (.none), s))
theorem stFatal_iff {a w s y} : StFatal a w s y ↔ Gives (stFatal a) w s y := by
  unfold StFatal stFatal; exact (one_iff fun _ => arg_iff).trans (gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => askB_iff) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => newD_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure))
/-- _force_close(exc) (:898-909) -/
def stForce (a : V × V) : L V := do let c ← flagL a.1 "_conn_lost"; if c = true then return .none else do let b ← flagL a.1 "_buffer"; let _ ← whenL b (do let q ← rd a.1 "_buffer"; let _ ← me q "clear" [] []; let _ ← sets a.1 "_buffer_size" (.int 0); let _ ← stQuiet "_remove_writer" a.1; return ()); let c ← flagL a.1 "_closing"; let _ ← whenL (!c) (do let _ ← sets a.1 "_closing" (.bool true); let _ ← stQuiet "_remove_reader" a.1; return ()); let _ ← stUp a.1; stLeave a.2 a.1
def StForce (a : V × V) (w : World) (s : S) (y : R V) : Prop := Behind (FlagL a.1 "_conn_lost" w s) y fun c s => (c = true → y = (.ok (.none), s)) ∧ (¬c = true → Behind (FlagL a.1 "_buffer" w s) y fun b s => Behind (WhenL b (fun s z' => ReadP a.1 "_buffer" w s z' fun q s => MethK q "clear" [] [] w s z' fun _ s => Put a.1 "_buffer_size" (.int 0) w s z' fun s => Behind (StQuiet "_remove_writer" a.1 w s) z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => Behind (FlagL a.1 "_closing" w s) y fun c s => Behind (WhenL (!c) (fun s z' => Put a.1 "_closing" (.bool true) w s z' fun s => Behind (StQuiet "_remove_reader" a.1 w s) z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => Behind (StUp a.1 w s) y fun _ s => StLeave a.2 a.1 w s y)
theorem stForce_iff {a w s y} : StForce a w s y ↔ Gives (stForce a) w s y := by
  unfold StForce stForce; exact behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => flagL_iff) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => behind_iff (fun _ => stQuiet_iff) fun _ _ => gives_pure) fun _ _ => behind_iff (fun _ => flagL_iff) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => behind_iff (fun _ => stQuiet_iff) fun _ _ => gives_pure) fun _ _ => behind_iff (fun _ => stUp_iff) fun _ _ => stLeave_iff)
/-- The finally of _call_connection_lost() (:915-923) -/
def stForget (o : V) (k : Names) : L V := do let q ← rd o "_sock"; let _ ← me q "close" [] k; let _ ← sets o "_sock" .none; let _ ← sets o "_protocol" .none; let _ ← sets o "_loop" .none; let g ← rd o "_server"; if g = .none then return .none else do let _ ← me g "_detach" [o] k; let _ ← sets o "_server" .none; return .none
def StForget (o : V) (k : Names) (w : World) (s : S) (y : R V) : Prop := ReadP o "_sock" w s y fun q s => MethK q "close" [] k w s y fun _ s => Put o "_sock" .none w s y fun s => Put o "_protocol" .none w s y fun s => Put o "_loop" .none w s y fun s => ReadP o "_server" w s y fun g s => (g = .none → y = (.ok (.none), s)) ∧ (¬g = .none → MethK g "_detach" [o] k w s y fun _ s => Put o "_server" .none w s y fun s => y = (.ok (.none), s))
theorem stForget_iff {o k w s y} : StForget o k w s y ↔ Gives (stForget o k) w s y := by
  unfold StForget stForget; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure)
/-- _call_connection_lost(exc) (:911-923) -/
def stGone (a : V × V) : L V := do match ← tryL (α := V) (do let b ← flagL a.1 "_protocol_connected"; let _ ← whenL b (do let p ← rd a.1 "_protocol"; let _ ← me p "connection_lost" [a.2] []; return ()); return .none) ["BaseException"] with | .inl e => (do let _ ← stForget a.1 (handling e); fail e) | .inr _v => (stForget a.1 [])
def StGone (a : V × V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => Behind (FlagL a.1 "_protocol_connected" w s) z' fun b s => Behind (WhenL b (fun s z' => ReadP a.1 "_protocol" w s z' fun p s => MethK p "connection_lost" [a.2] [] w s z' fun _ s => z' = (.ok (()), s)) s) z' fun _ s => z' = (.ok (.none), s)) ["BaseException"] y (fun e s => Behind (StForget a.1 (handling e) w s) y fun _ s => y = (.error e, s)) (fun _v s => StForget a.1 [] w s y)
theorem stGone_iff {a w s y} : StGone a w s y ↔ Gives (stGone a) w s y := by
  unfold StGone stGone; exact caught_iff (fun _ => behind_iff (fun _ => flagL_iff) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) fun _ _ => gives_pure) (fun _ _ => behind_iff (fun _ => stForget_iff) fun _ _ => gives_raise) (fun _ _ => stForget_iff)
/-- get_protocol(), is_closing() and get_write_buffer_size() (:842-846, 925-926): `return self.n` -/
def stField (n : String) (o : V) : L V := rd o n >>= fun v => return v
def StField (n : String) (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o n w s y fun v s => y = (.ok (v), s)
theorem stField_iff {n o w s y} : StField n o w s y ↔ Gives (stField n o) w s y := by
  unfold StField stField; exact step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure
structure SelSoonBy where
  self : V
  fd : V
  callback : V
  args : List V
/-- _add_reader(fd, callback, *args) for r = true and _add_writer() for false (:928-934) -/
def stWatch (r : Bool) (a : SelSoonBy) : L V := do let l ← rd a.self "_loop"; let f ← rd l (if r = true then "_add_reader" else "_add_writer"); let c ← rd a.self "_context"; let _ ← app f (a.fd::a.callback::a.args) [(cs "context",c)]; return .none
def StWatch (r : Bool) (a : SelSoonBy) (w : World) (s : S) (y : R V) : Prop := ReadP a.self "_loop" w s y fun l s => ReadP l (if r = true then "_add_reader" else "_add_writer") w s y fun f s => ReadP a.self "_context" w s y fun c s => Called f (a.fd::a.callback::a.args) [(cs "context",c)] w s y fun _ s => y = (.ok (.none), s)
theorem stWatch_iff {r a w s y} : StWatch r a w s y ↔ Gives (stWatch r a) w s y := by
  unfold StWatch stWatch; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure
/-- _add_reader(fd, callback, *args) (:928-931) -/
def stAddRead (a : SelSoonBy) : L V := do let b ← askB a.self "is_reading" [] []; if b = true then stWatch true a else return .none
def StAddRead (a : SelSoonBy) (w : World) (s : S) (y : R V) : Prop := Behind (AskB a.self "is_reading" [] [] w s) y fun b s => (b = true → StWatch true a w s y) ∧ (¬b = true → y = (.ok (.none), s))
theorem stAddRead_iff {a w s y} : StAddRead a w s y ↔ Gives (stAddRead a) w s y := by
  unfold StAddRead stAddRead; exact behind_iff (fun _ => askB_iff) fun _ _ => gives_if (stWatch_iff) (gives_pure)
/-- _add_writer(fd, callback, *args) (:933-934) -/
def stAddWrite (a : SelSoonBy) : L V := stWatch false a
def StAddWrite (a : SelSoonBy) (w : World) (s : S) (y : R V) : Prop := StWatch false a w s y
theorem stAddWrite_iff {a w s y} : StAddWrite a w s y ↔ Gives (stAddWrite a) w s y := by
  unfold StAddWrite stAddWrite; exact stWatch_iff
/-- _call_soon(callback, *args) (:936-937) -/
def stSoon (a : V × V × List V) : L V := do let l ← rd a.1 "_loop"; let f ← rd l "call_soon"; let c ← rd a.1 "_context"; let _ ← app f (a.2.1::a.2.2) [(cs "context",c)]; return .none
def StSoon (a : V × V × List V) (w : World) (s : S) (y : R V) : Prop := ReadP a.1 "_loop" w s y fun l s => ReadP l "call_soon" w s y fun f s => ReadP a.1 "_context" w s y fun c s => Called f (a.2.1::a.2.2) [(cs "context",c)] w s y fun _ s => y = (.ok (.none), s)
theorem stSoon_iff {a w s y} : StSoon a w s y ↔ Gives (stSoon a) w s y := by
  unfold StSoon stSoon; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

