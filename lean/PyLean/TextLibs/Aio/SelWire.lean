import PyLean.TextLibs.Aio.SelTrans

/-! Lib/asyncio/selector_events.py, CPython 3.15.2: _SelectorSocketTransport (:939-1243), with the laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

def wireX (t : String) : X := builtinX "RuntimeError" [] (cs t)
/-- `self._call_soon(*l)` -/
def swSoon (o : V) (l : List V) : L Unit := do let f ← rd o "_call_soon"; let _ ← app f l []; return ()
def SwSoon (o : V) (l : List V) (w : World) (s : S) (y : R Unit) : Prop := ReadP o "_call_soon" w s y fun f s => Called f l [] w s y fun _ s => y = (.ok (()), s)
theorem swSoon_iff {o l w s y} : SwSoon o l w s y ↔ Gives (swSoon o l) w s y := by
  unfold SwSoon swSoon; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure
/-- The waiter gets its result behind the calls that were planned before (:961-964). -/
def swWake (o aw : V) : L V := do if aw = .none then return .none else do let _ ← swSoon o [cls "futures._set_result_unless_cancelled", aw, .none]; return .none
def SwWake (o aw : V) (w : World) (s : S) (y : R V) : Prop := (aw = .none → y = (.ok (.none), s)) ∧ (¬aw = .none → Behind (SwSoon o [cls "futures._set_result_unless_cancelled", aw, .none] w s) y fun _ s => y = (.ok (.none), s))
theorem swWake_iff {o aw w s y} : SwWake o aw w s y ↔ Gives (swWake o aw) w s y := by
  unfold SwWake swWake; exact gives_if (gives_pure) (behind_iff (fun _ => swSoon_iff) fun _ _ => gives_pure)
/-- connection_made(self), then the reader, then the waiter are planned (:957-964, :1255-1261). -/
def swBegin (o aw : V) : L V := do let f ← rd o "_call_soon"; let p ← rd o "_protocol"; let g ← rd p "connection_made"; let _ ← app f [g,o] []; let f ← rd o "_call_soon"; let r ← rd o "_add_reader"; let i ← rd o "_sock_fd"; let q ← rd o "_read_ready"; let _ ← app f [r,i,q] []; swWake o aw
def SwBegin (o aw : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_call_soon" w s y fun f s => ReadP o "_protocol" w s y fun p s => ReadP p "connection_made" w s y fun g s => Called f [g,o] [] w s y fun _ s => ReadP o "_call_soon" w s y fun f s => ReadP o "_add_reader" w s y fun r s => ReadP o "_sock_fd" w s y fun i s => ReadP o "_read_ready" w s y fun q s => Called f [r,i,q] [] w s y fun _ s => SwWake o aw w s y
theorem swBegin_iff {o aw w s y} : SwBegin o aw w s y ↔ Gives (swBegin o aw) w s y := by
  unfold SwBegin swBegin; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => swWake_iff
structure SwInitBy where
  self : V
  loop : V
  sock : V
  protocol : V
  waiter : Option V
  extra : Option V
  server : Option V
  context : Option V
/-- __init__(loop, sock, protocol, waiter=None, extra=None, server=None, context=None) (:944-964), where socket.socket has sendmsg(); super().__init__() is that of _SelectorTransport. -/
def swInit (a : SwInitBy) : L V := do let aw := dflt a.waiter .none; let x := dflt a.extra .none; let g := dflt a.server .none; let c := dflt a.context .none; let _ ← sets a.self "_read_ready_cb" .none; let _ ← stInit (⟨a.self, a.loop, a.sock, a.protocol, some x, some g, some c⟩ : SelWireBy); let _ ← sets a.self "_eof" (.bool false); let _ ← sets a.self "_empty_waiter" .none; let r ← rd a.self "_write_sendmsg"; let _ ← sets a.self "_write_ready" r; let q ← rd a.self "_sock"; let _ ← fn "base_events._set_nodelay" [q] []; swBegin a.self aw
def SwInit (a : SwInitBy) (w : World) (s : S) (y : R V) : Prop := ∀ aw, Arg a.waiter .none aw → ∀ x, Arg a.extra .none x → ∀ g, Arg a.server .none g → ∀ c, Arg a.context .none c → Put a.self "_read_ready_cb" .none w s y fun s => Behind (StInit (⟨a.self, a.loop, a.sock, a.protocol, some x, some g, some c⟩ : SelWireBy) w s) y fun _ s => Put a.self "_eof" (.bool false) w s y fun s => Put a.self "_empty_waiter" .none w s y fun s => ReadP a.self "_write_sendmsg" w s y fun r s => Put a.self "_write_ready" r w s y fun s => ReadP a.self "_sock" w s y fun q s => On (w.ask "base_events._set_nodelay" [q] s []) y fun _ s => SwBegin a.self aw w s y
theorem swInit_iff {a w s y} : SwInit a w s y ↔ Gives (swInit a) w s y := by
  unfold SwInit swInit; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (step_iff (fun _ h => put_iff h) fun _ _ => behind_iff (fun _ => stInit_iff) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => swBegin_iff))))
/-- set_protocol(protocol) (:966-972); super().set_protocol() is that of _SelectorTransport. -/
def swSetProto (a : V × V) : L V := do let b ← askF "isinstance" [a.2,cls "protocols.BufferedProtocol"] []; let r ← rd a.1 (if b = true then "_read_ready__get_buffer" else "_read_ready__data_received"); let _ ← sets a.1 "_read_ready_cb" r; stSetProto a
def SwSetProto (a : V × V) (w : World) (s : S) (y : R V) : Prop := Behind (AskF "isinstance" [a.2,cls "protocols.BufferedProtocol"] [] w s) y fun b s => ReadP a.1 (if b = true then "_read_ready__get_buffer" else "_read_ready__data_received") w s y fun r s => Put a.1 "_read_ready_cb" r w s y fun s => StSetProto a w s y
theorem swSetProto_iff {a w s y} : SwSetProto a w s y ↔ Gives (swSetProto a) w s y := by
  unfold SwSetProto swSetProto; exact behind_iff (fun _ => askF_iff) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => stSetProto_iff
/-- _read_ready() (:974-975) -/
def swReady (o : V) : L V := do let _ ← me o "_read_ready_cb" [] []; return .none
def SwReady (o : V) (w : World) (s : S) (y : R V) : Prop := MethK o "_read_ready_cb" [] [] w s y fun _ s => y = (.ok (.none), s)
theorem swReady_iff {o w s y} : SwReady o w s y ↔ Gives (swReady o) w s y := by
  unfold SwReady swReady; exact step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- SystemExit and KeyboardInterrupt go on; another exception goes to self._fatal_error() with the text t. -/
def swFatal (t : String) (o : V) (e : X) : L V := do if exitsX e = true then fail e else do let _ ← me o "_fatal_error" [excObj e,st t] (handling e); return .none
def SwFatal (t : String) (o : V) (e : X) (w : World) (s : S) (y : R V) : Prop := (exitsX e = true → y = (.error e, s)) ∧ (¬(exitsX e = true) → MethK o "_fatal_error" [excObj e,st t] (handling e) w s y fun _ s => y = (.ok (.none), s))
theorem swFatal_iff {t o e w s y} : SwFatal t o e w s y ↔ Gives (swFatal t o e) w s y := by
  unfold SwFatal swFatal; exact gives_if (gives_raise) (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)
/-- `self._protocol.n(*l)`, where an exception is a fatal error with the text t -/
def swHand (n t : String) (o : V) (l : List V) : L V := do match ← tryL (α := V) (do let p ← rd o "_protocol"; let _ ← me p n l []; return .none) ["BaseException"] with | .inl e => (swFatal t o e) | .inr _v => (return .none)
def SwHand (n t : String) (o : V) (l : List V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => ReadP o "_protocol" w s z' fun p s => MethK p n l [] w s z' fun _ s => z' = (.ok (.none), s)) ["BaseException"] y (fun e s => SwFatal t o e w s y) (fun _v s => y = (.ok (.none), s))
theorem swHand_iff {n t o l w s y} : SwHand n t o l w s y ↔ Gives (swHand n t o l) w s y := by
  unfold SwHand swHand; exact caught_iff (fun _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (fun _ _ => swFatal_iff) (fun _ _ => gives_pure)
/-- The buffer of the protocol (:981-984) -/
def swGet (o : V) : L V := do let p ← rd o "_protocol"; let b ← me p "get_buffer" [.int (-1)] []; let k ← lift (lenZ b); if k = 0 then fail (wireX "get_buffer() returned an empty buffer") else return b
def SwGet (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_protocol" w s y fun p s => MethK p "get_buffer" [.int (-1)] [] w s y fun b s => LenZ b w s y fun k s => (k = 0 → y = (.error (wireX "get_buffer() returned an empty buffer"), s)) ∧ (¬k = 0 → y = (.ok (b), s))
theorem swGet_iff {o w s y} : SwGet o w s y ↔ Gives (swGet o) w s y := by
  unfold SwGet swGet; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => lenZ_iff h) fun _ _ => gives_if (gives_raise) (gives_pure)
/-- The exception e of recv() or recv_into(): nothing when it would block -/
def swTook (e : X) (o : V) : L V := do if blocksX e = true then return .none else swFatal "Fatal read error on socket transport" o e
def SwTook (e : X) (o : V) (w : World) (s : S) (y : R V) : Prop := (blocksX e = true → y = (.ok (.none), s)) ∧ (¬(blocksX e = true) → SwFatal "Fatal read error on socket transport" o e w s y)
theorem swTook_iff {e o w s y} : SwTook e o w s y ↔ Gives (swTook e o) w s y := by
  unfold SwTook swTook; exact gives_if (gives_pure) (swFatal_iff)
/-- _read_ready__get_buffer() (:977-1012) -/
def swInto (o : V) : L V := do let c ← flagL o "_conn_lost"; if c = true then return .none else do match ← tryL (α := V) (swGet o >>= fun b => return b) ["BaseException"] with | .inl e => (swFatal "Fatal error: protocol.get_buffer() call failed." o e) | .inr b => (do match ← tryL (α := V) (do let q ← rd o "_sock"; me q "recv_into" [b] [] >>= fun n => return n) ["BaseException"] with | .inl e => (swTook e o) | .inr n => (do let t ← lift (truthM n); if t = true then swHand "buffer_updated" "Fatal error: protocol.buffer_updated() call failed." o [n] else do let _ ← me o "_read_ready__on_eof" [] []; return .none))
def SwInto (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (FlagL o "_conn_lost" w s) y fun c s => (c = true → y = (.ok (.none), s)) ∧ (¬c = true → Caught (fun z' : R V => Behind (SwGet o w s) z' fun b s => z' = (.ok (b), s)) ["BaseException"] y (fun e s => SwFatal "Fatal error: protocol.get_buffer() call failed." o e w s y) (fun b s => Caught (fun z' : R V => ReadP o "_sock" w s z' fun q s => MethK q "recv_into" [b] [] w s z' fun n s => z' = (.ok (n), s)) ["BaseException"] y (fun e s => SwTook e o w s y) (fun n s => Truth n w s y fun t s => (t = true → SwHand "buffer_updated" "Fatal error: protocol.buffer_updated() call failed." o [n] w s y) ∧ (¬t = true → MethK o "_read_ready__on_eof" [] [] w s y fun _ s => y = (.ok (.none), s)))))
theorem swInto_iff {o w s y} : SwInto o w s y ↔ Gives (swInto o) w s y := by
  unfold SwInto swInto; exact behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (gives_pure) (caught_iff (fun _ => behind_iff (fun _ => swGet_iff) fun _ _ => gives_pure) (fun _ _ => swFatal_iff) (fun _ _ => caught_iff (fun _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (fun _ _ => swTook_iff) (fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (swHand_iff) (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure))))
/-- _read_ready__data_received() (:1014-1037) -/
def swRead (o : V) : L V := do let c ← flagL o "_conn_lost"; if c = true then return .none else do match ← tryL (α := V) (do let q ← rd o "_sock"; let f ← rd q "recv"; let m ← rd o "max_size"; app f [m] [] >>= fun d => return d) ["BaseException"] with | .inl e => (swTook e o) | .inr d => (do let t ← lift (truthM d); if t = true then swHand "data_received" "Fatal error: protocol.data_received() call failed." o [d] else do let _ ← me o "_read_ready__on_eof" [] []; return .none)
def SwRead (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (FlagL o "_conn_lost" w s) y fun c s => (c = true → y = (.ok (.none), s)) ∧ (¬c = true → Caught (fun z' : R V => ReadP o "_sock" w s z' fun q s => ReadP q "recv" w s z' fun f s => ReadP o "max_size" w s z' fun m s => Called f [m] [] w s z' fun d s => z' = (.ok (d), s)) ["BaseException"] y (fun e s => SwTook e o w s y) (fun d s => Truth d w s y fun t s => (t = true → SwHand "data_received" "Fatal error: protocol.data_received() call failed." o [d] w s y) ∧ (¬t = true → MethK o "_read_ready__on_eof" [] [] w s y fun _ s => y = (.ok (.none), s))))
theorem swRead_iff {o w s y} : SwRead o w s y ↔ Gives (swRead o) w s y := by
  unfold SwRead swRead; exact behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (gives_pure) (caught_iff (fun _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure) (fun _ _ => swTook_iff) (fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (swHand_iff) (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)))
/-- _read_ready__on_eof() (:1039-1058) -/
def swEof (o : V) : L V := do let _ ← stTell "%r received EOF" o; match ← tryL (α := V) (do let p ← rd o "_protocol"; me p "eof_received" [] [] >>= fun k => return k) ["BaseException"] with | .inl e => (swFatal "Fatal error: protocol.eof_received() call failed." o e) | .inr k => (do let t ← lift (truthM k); if t = true then do let _ ← stQuiet "_remove_reader" o; return .none else do let _ ← me o "close" [] []; return .none)
def SwEof (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (StTell "%r received EOF" o w s) y fun _ s => Caught (fun z' : R V => ReadP o "_protocol" w s z' fun p s => MethK p "eof_received" [] [] w s z' fun k s => z' = (.ok (k), s)) ["BaseException"] y (fun e s => SwFatal "Fatal error: protocol.eof_received() call failed." o e w s y) (fun k s => Truth k w s y fun t s => (t = true → Behind (StQuiet "_remove_reader" o w s) y fun _ s => y = (.ok (.none), s)) ∧ (¬t = true → MethK o "close" [] [] w s y fun _ s => y = (.ok (.none), s)))
theorem swEof_iff {o w s y} : SwEof o w s y ↔ Gives (swEof o) w s y := by
  unfold SwEof swEof; exact behind_iff (fun _ => stTell_iff) fun _ _ => caught_iff (fun _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (fun _ _ => swFatal_iff) (fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (behind_iff (fun _ => stQuiet_iff) fun _ _ => gives_pure) (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure))
/-- A write after the connection is lost (:1071-1075, :1197-1201, :1293-1297): the sixth and each later one is told in the log (constants.LOG_THRESHOLD_FOR_CONNLOST_WRITES is 5). -/
def swLate (o : V) : L V := do let n ← rd o "_conn_lost"; let b ← lift (geM n (.int 5)); let b ← lift (truthM b); let _ ← whenL b (do let _ ← fn "logger.warning" [st "socket.send() raised exception."] []; return ()); let _ ← stUp o; return .none
def SwLate (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_conn_lost" w s y fun n s => GeM n (.int 5) w s y fun b s => Truth b w s y fun b s => Behind (WhenL b (fun s z' => On (w.ask "logger.warning" [st "socket.send() raised exception."] s []) z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => Behind (StUp o w s) y fun _ s => y = (.ok (.none), s)
theorem swLate_iff {o w s y} : SwLate o w s y ↔ Gives (swLate o) w s y := by
  unfold SwLate swLate; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => geM_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) fun _ _ => behind_iff (fun _ => stUp_iff) fun _ _ => gives_pure
/-- `self._buffer_size += len(d)` -/
def swTake (o d : V) : L Unit := do let z ← rd o "_buffer_size"; let k ← lift (lenZ d); let z ← lift (plusM "+=" z (.int k)); let _ ← sets o "_buffer_size" z; return ()
def SwTake (o d : V) (w : World) (s : S) (y : R Unit) : Prop := ReadP o "_buffer_size" w s y fun z s => LenZ d w s y fun k s => PlusAt "+=" z (.int k) w s y fun z s => Put o "_buffer_size" z w s y fun s => y = (.ok (()), s)
theorem swTake_iff {o d w s y} : SwTake o d w s y ↔ Gives (swTake o d) w s y := by
  unfold SwTake swTake; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => lenZ_iff h) fun _ _ => step_iff (fun _ h => plusAt_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure
/-- What is not sent goes to the end of the buffer (:1095-1098). -/
def swKeep (o d : V) : L V := do let q ← rd o "_buffer"; let _ ← me q "append" [d] []; let _ ← swTake o d; let _ ← me o "_maybe_pause_protocol" [] []; return .none
def SwKeep (o d : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_buffer" w s y fun q s => MethK q "append" [d] [] w s y fun _ s => Behind (SwTake o d w s) y fun _ s => MethK o "_maybe_pause_protocol" [] [] w s y fun _ s => y = (.ok (.none), s)
theorem swKeep_iff {o d w s y} : SwKeep o d w s y ↔ Gives (swKeep o d) w s y := by
  unfold SwKeep swKeep; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => behind_iff (fun _ => swTake_iff) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- `self._add_writer(self._sock_fd, self._write_ready)` -/
def swAsk (o : V) : L Unit := do let f ← rd o "_add_writer"; let i ← rd o "_sock_fd"; let r ← rd o "_write_ready"; let _ ← app f [i,r] []; return ()
def SwAsk (o : V) (w : World) (s : S) (y : R Unit) : Prop := ReadP o "_add_writer" w s y fun f s => ReadP o "_sock_fd" w s y fun i s => ReadP o "_write_ready" w s y fun r s => Called f [i,r] [] w s y fun _ s => y = (.ok (()), s)
theorem swAsk_iff {o w s y} : SwAsk o w s y ↔ Gives (swAsk o) w s y := by
  unfold SwAsk swAsk; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure
/-- The buffer is empty: d is sent at once, and only the rest is kept (:1078-1098). -/
def swNow (o d : V) : L V := do match ← tryL (α := V) (do let q ← rd o "_sock"; me q "send" [d] [] >>= fun n => return n) ["BaseException"] with | .inl e => (do if blocksX e = true then do let _ ← swAsk o; swKeep o d else swFatal "Fatal write error on socket transport" o e) | .inr n => (do let m ← fn "memoryview" [d] []; let d ← lift (cutM m n); let t ← lift (truthM d); if t = true then do let _ ← swAsk o; swKeep o d else return .none)
def SwNow (o d : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => ReadP o "_sock" w s z' fun q s => MethK q "send" [d] [] w s z' fun n s => z' = (.ok (n), s)) ["BaseException"] y (fun e s => (blocksX e = true → Behind (SwAsk o w s) y fun _ s => SwKeep o d w s y) ∧ (¬(blocksX e = true) → SwFatal "Fatal write error on socket transport" o e w s y)) (fun n s => On (w.ask "memoryview" [d] s []) y fun m s => CutM m n w s y fun d s => Truth d w s y fun t s => (t = true → Behind (SwAsk o w s) y fun _ s => SwKeep o d w s y) ∧ (¬t = true → y = (.ok (.none), s)))
theorem swNow_iff {o d w s y} : SwNow o d w s y ↔ Gives (swNow o d) w s y := by
  unfold SwNow swNow; exact caught_iff (fun _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (fun _ _ => gives_if (behind_iff (fun _ => swAsk_iff) fun _ _ => swKeep_iff) (swFatal_iff)) (fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => cutM_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (behind_iff (fun _ => swAsk_iff) fun _ _ => swKeep_iff) (gives_pure))
/-- After write_eof() and during sendfile() nothing can be written: t is the name of the method with what follows it. -/
def swOpen (t : String) (o : V) : L Unit := do let b ← flagL o "_eof"; if b = true then fail (wireX ("Cannot call " ++ (if t = "write" then "write()" else "writelines()") ++ " after write_eof()")) else do let aw ← rd o "_empty_waiter"; if aw = .none then return () else fail (wireX ("unable to " ++ (t ++ "; sendfile is in progress")))
def SwOpen (t : String) (o : V) (w : World) (s : S) (y : R Unit) : Prop := Behind (FlagL o "_eof" w s) y fun b s => (b = true → y = (.error (wireX ("Cannot call " ++ (if t = "write" then "write()" else "writelines()") ++ " after write_eof()")), s)) ∧ (¬b = true → ReadP o "_empty_waiter" w s y fun aw s => (aw = .none → y = (.ok (()), s)) ∧ (¬aw = .none → y = (.error (wireX ("unable to " ++ (t ++ "; sendfile is in progress"))), s)))
theorem swOpen_iff {t o w s y} : SwOpen t o w s y ↔ Gives (swOpen t o) w s y := by
  unfold SwOpen swOpen; exact behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (gives_raise) (step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (gives_pure) (gives_raise))
def bytesLike : V := V.list [cls "bytes", cls "bytearray", cls "memoryview"]
/-- The name of the type of v: c for an object -/
def nameBy (c : T) (v : V) : V := .str (typeBy (fun _ => c) v)
/-- data is bytes, a bytearray or a memoryview, else a TypeError with the text t and the name of its type, which is c for an object. -/
def swData (t : String) (c : T) (d : V) : L Unit := do let b ← askF "isinstance" [d,bytesLike] []; if b = true then return () else do let r ← lift (repA (nameBy c d)); fail (typeX (cs t ++ r))
def SwData (t : String) (c : T) (d : V) (w : World) (s : S) (y : R Unit) : Prop := Behind (AskF "isinstance" [d,bytesLike] [] w s) y fun b s => (b = true → y = (.ok (()), s)) ∧ (¬b = true → RepW w y .whole (nameBy c d) s fun r s => y = (.error (typeX (cs t ++ r)), s))
theorem swData_iff {t c d w s y} : SwData t c d w s y ↔ Gives (swData t c d) w s y := by
  unfold SwData swData; exact behind_iff (fun _ => askF_iff) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => repW_iff h) fun _ _ => gives_raise)
/-- write(data) (:1060-1098) -/
def swWrite (c : T) (a : V × V) : L V := do let _ ← swData "data argument must be a bytes, bytearray, or memoryview object, not " c a.2; let _ ← swOpen "write" a.1; let t ← lift (truthM a.2); if t = true then do let l ← flagL a.1 "_conn_lost"; if l = true then swLate a.1 else do let b ← flagL a.1 "_buffer"; if b = true then swKeep a.1 a.2 else swNow a.1 a.2 else return .none
def SwWrite (c : T) (a : V × V) (w : World) (s : S) (y : R V) : Prop := Behind (SwData "data argument must be a bytes, bytearray, or memoryview object, not " c a.2 w s) y fun _ s => Behind (SwOpen "write" a.1 w s) y fun _ s => Truth a.2 w s y fun t s => (t = true → Behind (FlagL a.1 "_conn_lost" w s) y fun l s => (l = true → SwLate a.1 w s y) ∧ (¬l = true → Behind (FlagL a.1 "_buffer" w s) y fun b s => (b = true → SwKeep a.1 a.2 w s y) ∧ (¬b = true → SwNow a.1 a.2 w s y))) ∧ (¬t = true → y = (.ok (.none), s))
theorem swWrite_iff {c a w s y} : SwWrite c a w s y ↔ Gives (swWrite c a) w s y := by
  unfold SwWrite swWrite; exact behind_iff (fun _ => swData_iff) fun _ _ => behind_iff (fun _ => swOpen_iff) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (swLate_iff) (behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (swKeep_iff) (swNow_iff))) (gives_pure)
/-- _get_sendmsg_buffer() (:1100-1101); SC_IOV_MAX is 1024 on Linux. -/
def swParts (o : V) : L V := do let q ← rd o "_buffer"; fn "itertools.islice" [q,.int 1024] [] >>= fun r => return r
def SwParts (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_buffer" w s y fun q s => On (w.ask "itertools.islice" [q,.int 1024] s []) y fun r s => y = (.ok (r), s)
theorem swParts_iff {o w s y} : SwParts o w s y ↔ Gives (swParts o) w s y := by
  unfold SwParts swParts; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure
/-- A fatal error while the buffer is sent (:1114-1120) -/
def swBroken (o : V) (e : X) : L V := do if exitsX e = true then fail e else do let l ← rd o "_loop"; let f ← rd l "_remove_writer"; let i ← rd o "_sock_fd"; let _ ← app f [i] (handling e); let q ← rd o "_buffer"; let _ ← me q "clear" [] (handling e); let _ ← sets o "_buffer_size" (.int 0); let _ ← me o "_fatal_error" [excObj e,st "Fatal write error on socket transport"] (handling e); let aw ← rd o "_empty_waiter"; if aw = .none then return .none else do let aw ← rd o "_empty_waiter"; let _ ← me aw "set_exception" [excObj e] (handling e); return .none
def SwBroken (o : V) (e : X) (w : World) (s : S) (y : R V) : Prop := (exitsX e = true → y = (.error e, s)) ∧ (¬(exitsX e = true) → ReadP o "_loop" w s y fun l s => ReadP l "_remove_writer" w s y fun f s => ReadP o "_sock_fd" w s y fun i s => Called f [i] (handling e) w s y fun _ s => ReadP o "_buffer" w s y fun q s => MethK q "clear" [] (handling e) w s y fun _ s => Put o "_buffer_size" (.int 0) w s y fun s => MethK o "_fatal_error" [excObj e,st "Fatal write error on socket transport"] (handling e) w s y fun _ s => ReadP o "_empty_waiter" w s y fun aw s => (aw = .none → y = (.ok (.none), s)) ∧ (¬aw = .none → ReadP o "_empty_waiter" w s y fun aw s => MethK aw "set_exception" [excObj e] (handling e) w s y fun _ s => y = (.ok (.none), s)))
theorem swBroken_iff {o e w s y} : SwBroken o e w s y ↔ Gives (swBroken o e) w s y := by
  unfold SwBroken swBroken; exact gives_if (gives_raise) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure))
/-- `self._closing and not self._conn_lost` -/
def swLeaves (o : V) : L Bool := do let c ← flagL o "_closing"; if c = true then do let l ← flagL o "_conn_lost"; return !l else return false
def SwLeaves (o : V) (w : World) (s : S) (y : R Bool) : Prop := Behind (FlagL o "_closing" w s) y fun c s => (c = true → Behind (FlagL o "_conn_lost" w s) y fun l s => y = (.ok (!l), s)) ∧ (¬c = true → y = (.ok (false), s))
theorem swLeaves_iff {o w s y} : SwLeaves o w s y ↔ Gives (swLeaves o) w s y := by
  unfold SwLeaves swLeaves; exact behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (behind_iff (fun _ => flagL_iff) fun _ _ => gives_pure) (gives_pure)
/-- `self._sock.shutdown(socket.SHUT_WR)`; SHUT_WR is 1. -/
def swShut (o : V) : L V := do let q ← rd o "_sock"; let _ ← me q "shutdown" [.int 1] []; return .none
def SwShut (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_sock" w s y fun q s => MethK q "shutdown" [.int 1] [] w s y fun _ s => y = (.ok (.none), s)
theorem swShut_iff {o w s y} : SwShut o w s y ↔ Gives (swShut o) w s y := by
  unfold SwShut swShut; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- What follows when something was sent (:1121-1132) -/
def swSent (o : V) : L V := do let _ ← me o "_maybe_resume_protocol" [] []; let b ← flagL o "_buffer"; if b = true then return .none else do let _ ← stQuiet "_remove_writer" o; let aw ← rd o "_empty_waiter"; let _ ← whenL (decide (aw ≠ .none)) (do let aw ← rd o "_empty_waiter"; let _ ← me aw "set_result" [.none] []; return ()); let c ← swLeaves o; if c = true then do let _ ← stUp o; let _ ← me o "_call_connection_lost" [.none] []; return .none else do let b ← flagL o "_eof"; if b = true then swShut o else return .none
def SwSent (o : V) (w : World) (s : S) (y : R V) : Prop := MethK o "_maybe_resume_protocol" [] [] w s y fun _ s => Behind (FlagL o "_buffer" w s) y fun b s => (b = true → y = (.ok (.none), s)) ∧ (¬b = true → Behind (StQuiet "_remove_writer" o w s) y fun _ s => ReadP o "_empty_waiter" w s y fun aw s => Behind (WhenL (decide (aw ≠ .none)) (fun s z' => ReadP o "_empty_waiter" w s z' fun aw s => MethK aw "set_result" [.none] [] w s z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => Behind (SwLeaves o w s) y fun c s => (c = true → Behind (StUp o w s) y fun _ s => MethK o "_call_connection_lost" [.none] [] w s y fun _ s => y = (.ok (.none), s)) ∧ (¬c = true → Behind (FlagL o "_eof" w s) y fun b s => (b = true → SwShut o w s y) ∧ (¬b = true → y = (.ok (.none), s))))
theorem swSent_iff {o w s y} : SwSent o w s y ↔ Gives (swSent o) w s y := by
  unfold SwSent swSent; exact step_iff (fun _ h => methK_iff' h) fun _ _ => behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => stQuiet_iff) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) fun _ _ => behind_iff (fun _ => swLeaves_iff) fun _ _ => gives_if (behind_iff (fun _ => stUp_iff) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (swShut_iff) (gives_pure)))
/-- _write_sendmsg() (:1103-1132) -/
def swSendMsg (o : V) : L V := do let b ← flagL o "_buffer"; if b = true then do let c ← flagL o "_conn_lost"; if c = true then return .none else do match ← tryL (α := V) (do let q ← rd o "_sock"; let f ← rd q "sendmsg"; let l ← me o "_get_sendmsg_buffer" [] []; let n ← app f [l] []; let _ ← me o "_adjust_leftover_buffer" [n] []; return .none) ["BaseException"] with | .inl e => (do if blocksX e = true then return .none else swBroken o e) | .inr _v => (swSent o) else fail (assertX "Data should not be empty")
def SwSendMsg (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (FlagL o "_buffer" w s) y fun b s => (b = true → Behind (FlagL o "_conn_lost" w s) y fun c s => (c = true → y = (.ok (.none), s)) ∧ (¬c = true → Caught (fun z' : R V => ReadP o "_sock" w s z' fun q s => ReadP q "sendmsg" w s z' fun f s => MethK o "_get_sendmsg_buffer" [] [] w s z' fun l s => Called f [l] [] w s z' fun n s => MethK o "_adjust_leftover_buffer" [n] [] w s z' fun _ s => z' = (.ok (.none), s)) ["BaseException"] y (fun e s => (blocksX e = true → y = (.ok (.none), s)) ∧ (¬(blocksX e = true) → SwBroken o e w s y)) (fun _v s => SwSent o w s y))) ∧ (¬b = true → y = (.error (assertX "Data should not be empty"), s))
theorem swSendMsg_iff {o w s y} : SwSendMsg o w s y ↔ Gives (swSendMsg o) w s y := by
  unfold SwSendMsg swSendMsg; exact behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (gives_pure) (caught_iff (fun _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (fun _ _ => gives_if (gives_pure) (swBroken_iff)) (fun _ _ => swSent_iff))) (gives_raise)
/-- `t[n:]` -/
def fromT (t : T) (n : Int) : T := t.drop (if n < 0 then (t.length + n).toNat else n.toNat)
/-- `v[i:]`, where n is the number of i (True is 1): asked of an object (a memoryview), computed for bytes and a bytearray -/
def tailM (v i : V) (n : Int) : M V := if isObj v = true then call "[]" [v, restOf i] else match v with
  | .dict (.cons (.meth m) (.cons (.str t) .nil)) => return .dict (.cons (.meth m) (.cons (.str (fromT t n)) .nil))
  | _ => raise badShape
def TailM {β : Type} (v i : V) (n : Int) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (isObj v = true → On (w.ask "[]" [v, restOf i] s) y K) ∧ (¬isObj v = true → match v with
  | .dict (.cons (.meth m) (.cons (.str t) .nil)) => K (.dict (.cons (.meth m) (.cons (.str (fromT t n)) .nil))) s
  | _ => y = (.error badShape, s))
theorem tailM_iff {β : Type} {v i n w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : TailM v i n w s y K ↔ y = Then (tailM v i n w s) k := by
  unfold TailM tailM; rw [ite_run, then_ite]; refine if_iff (on_iff h) ?_
  split
  · exact h _ _
  · exact Iff.rfl
/-- One turn of `while nbytes` (:1137-1144): q is the buffer and v what was sent and is not taken off yet. -/
def swTurn (q : V) (v : V) : L (V ⊕ V) := do let n ← lift (intL v); if n = 0 then return .inr .none else do let b ← me q "popleft" [] []; let k ← lift (lenZ b); if decide (k ≤ n) = true then return .inl (.int (n - k)) else do let f ← rd q "appendleft"; let r ← lift (tailM b v n); let _ ← app f [r] []; return .inr .none
def SwTurn (q : V) (w : World) (v : V) (s : S) (y : R (V ⊕ V)) : Prop := IntIs v s y fun n s => (n = 0 → y = (.ok (.inr .none), s)) ∧ (¬n = 0 → MethK q "popleft" [] [] w s y fun b s => LenZ b w s y fun k s => (decide (k ≤ n) = true → y = (.ok (.inl (.int (n - k))), s)) ∧ (¬(decide (k ≤ n) = true) → ReadP q "appendleft" w s y fun f s => TailM b v n w s y fun r s => Called f [r] [] w s y fun _ s => y = (.ok (.inr .none), s)))
theorem swTurn_iff {q w v s y} : SwTurn q w v s y ↔ Gives (swTurn q v) w s y := by
  unfold SwTurn swTurn; exact step_iff (fun _ h => intL_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => lenZ_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => tailM_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure))
/-- `z -= v` for an int v; an object z gets v as it is, True too -/
def swLess (z v : V) : L V := do if isObj z = true then fn "-=" [z, v] [] >>= fun r => return r else do let n ← lift (intL v); lift (lessM z n) >>= fun r => return r
def SwLess (z v : V) (w : World) (s : S) (y : R V) : Prop := (isObj z = true → On (w.ask "-=" [z, v] s []) y fun r s => y = (.ok (r), s)) ∧ (¬(isObj z = true) → IntIs v s y fun n s => LessM z n w s y fun r s => y = (.ok (r), s))
theorem swLess_iff {z v w s y} : SwLess z v w s y ↔ Gives (swLess z v) w s y := by
  unfold SwLess swLess; exact gives_if (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (step_iff (fun _ h => intL_iff h) fun _ _ => step_iff (fun _ h => lessM_iff h) fun _ _ => gives_pure)
/-- _adjust_leftover_buffer(nbytes) (:1134-1144), for an int nbytes -/
def swTrim (a : V × V) : L V := do let z ← rd a.1 "_buffer_size"; let z ← swLess z a.2; let _ ← sets a.1 "_buffer_size" z; let q ← rd a.1 "_buffer"; loop (swTurn q) a.2 >>= fun r => return r
def SwTrim (a : V × V) (w : World) (s : S) (y : R V) : Prop := ReadP a.1 "_buffer_size" w s y fun z s => Behind (SwLess z a.2 w s) y fun z s => Put a.1 "_buffer_size" z w s y fun s => ReadP a.1 "_buffer" w s y fun q s => Behind (Runs (SwTurn q w) a.2 s) y fun r s => y = (.ok (r), s)
theorem swTrim_iff {a w s y} : SwTrim a w s y ↔ Gives (swTrim a) w s y := by
  unfold SwTrim swTrim; exact step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => swLess_iff) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => gives_loop (At := SwTurn _ w) (step := swTurn _) fun _ _ _ => swTurn_iff) fun _ _ => gives_pure
def noPartX : X := builtinX "UnboundLocalError" ["NameError"] (cs "cannot access local variable 'buffer' where it is not associated with a value")
/-- The first member b of the buffer is sent (:1151-1155); send() gives an int. -/
def swOut (o b : V) : L V := do let q ← rd o "_sock"; let n ← me q "send" [b] []; let n ← lift (intL n); let k ← lift (lenZ b); let _ ← whenL (decide (n ≠ k)) (do let q ← rd o "_buffer"; let f ← rd q "appendleft"; let r ← lift (tailM b (.int n) n); let _ ← app f [r] []; return ()); let z ← rd o "_buffer_size"; let z ← lift (lessM z n); let _ ← sets o "_buffer_size" z; return .none
def SwOut (o b : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_sock" w s y fun q s => MethK q "send" [b] [] w s y fun n s => IntIs n s y fun n s => LenZ b w s y fun k s => Behind (WhenL (decide (n ≠ k)) (fun s z' => ReadP o "_buffer" w s z' fun q s => ReadP q "appendleft" w s z' fun f s => TailM b (.int n) n w s z' fun r s => Called f [r] [] w s z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => ReadP o "_buffer_size" w s y fun z s => LessM z n w s y fun z s => Put o "_buffer_size" z w s y fun s => y = (.ok (.none), s)
theorem swOut_iff {o b w s y} : SwOut o b w s y ↔ Gives (swOut o b) w s y := by
  unfold SwOut swOut; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => intL_iff h) fun _ _ => step_iff (fun _ h => lenZ_iff h) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => tailM_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => lessM_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure
/-- _write_send() (:1146-1180) -/
def swSend (o : V) : L V := do let b ← flagL o "_buffer"; if b = true then do let c ← flagL o "_conn_lost"; if c = true then return .none else do match ← tryL (α := V) (do let q ← rd o "_buffer"; me q "popleft" [] [] >>= fun b => return b) ["BaseException"] with | .inl e => (do if blocksX e = true then do let q ← rd o "_buffer"; let _ ← rd q "appendleft"; fail noPartX else swBroken o e) | .inr b => (do match ← tryL (α := V) (swOut o b >>= fun r => return r) ["BaseException"] with | .inl e => (do if blocksX e = true then do let q ← rd o "_buffer"; let _ ← me q "appendleft" [b] (handling e); return .none else swBroken o e) | .inr _v => (swSent o)) else fail (assertX "Data should not be empty")
def SwSend (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (FlagL o "_buffer" w s) y fun b s => (b = true → Behind (FlagL o "_conn_lost" w s) y fun c s => (c = true → y = (.ok (.none), s)) ∧ (¬c = true → Caught (fun z' : R V => ReadP o "_buffer" w s z' fun q s => MethK q "popleft" [] [] w s z' fun b s => z' = (.ok (b), s)) ["BaseException"] y (fun e s => (blocksX e = true → ReadP o "_buffer" w s y fun q s => ReadP q "appendleft" w s y fun _ s => y = (.error noPartX, s)) ∧ (¬(blocksX e = true) → SwBroken o e w s y)) (fun b s => Caught (fun z' : R V => Behind (SwOut o b w s) z' fun r s => z' = (.ok (r), s)) ["BaseException"] y (fun e s => (blocksX e = true → ReadP o "_buffer" w s y fun q s => MethK q "appendleft" [b] (handling e) w s y fun _ s => y = (.ok (.none), s)) ∧ (¬(blocksX e = true) → SwBroken o e w s y)) (fun _v s => SwSent o w s y)))) ∧ (¬b = true → y = (.error (assertX "Data should not be empty"), s))
theorem swSend_iff {o w s y} : SwSend o w s y ↔ Gives (swSend o) w s y := by
  unfold SwSend swSend; exact behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (gives_pure) (caught_iff (fun _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => gives_raise) (swBroken_iff)) (fun _ _ => caught_iff (fun _ => behind_iff (fun _ => swOut_iff) fun _ _ => gives_pure) (fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (swBroken_iff)) (fun _ _ => swSent_iff)))) (gives_raise)
/-- `self._closing or self._eof` -/
def swDone (o : V) : L Bool := do let c ← flagL o "_closing"; if c = true then return true else flagL o "_eof" >>= fun b => return b
def SwDone (o : V) (w : World) (s : S) (y : R Bool) : Prop := Behind (FlagL o "_closing" w s) y fun c s => (c = true → y = (.ok (true), s)) ∧ (¬c = true → Behind (FlagL o "_eof" w s) y fun b s => y = (.ok (b), s))
theorem swDone_iff {o w s y} : SwDone o w s y ↔ Gives (swDone o) w s y := by
  unfold SwDone swDone; exact behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => flagL_iff) fun _ _ => gives_pure)
/-- write_eof() (:1182-1187) -/
def swWriteEof (o : V) : L V := do let d ← swDone o; if d = true then return .none else do let _ ← sets o "_eof" (.bool true); let b ← flagL o "_buffer"; if b = true then return .none else swShut o
def SwWriteEof (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (SwDone o w s) y fun d s => (d = true → y = (.ok (.none), s)) ∧ (¬d = true → Put o "_eof" (.bool true) w s y fun s => Behind (FlagL o "_buffer" w s) y fun b s => (b = true → y = (.ok (.none), s)) ∧ (¬b = true → SwShut o w s y))
theorem swWriteEof_iff {o w s y} : SwWriteEof o w s y ↔ Gives (swWriteEof o) w s y := by
  unfold SwWriteEof swWriteEof; exact behind_iff (fun _ => swDone_iff) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => put_iff h) fun _ _ => behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (gives_pure) (swShut_iff))
/-- The parts of l go into the buffer, and it is sent (:1202-1215). -/
def swAll (o l : V) : L V := do let _ ← forL l () fun _ d => (do let t ← lift (truthM d); whenL t (do let q ← rd o "_buffer"; let f ← rd q "append"; let m ← fn "memoryview" [d] []; let _ ← app f [m] []; let _ ← swTake o d; return ()) : L Unit); let b ← flagL o "_buffer"; if b = true then do let _ ← me o "_write_ready" [] []; let b ← flagL o "_buffer"; if b = true then do let _ ← swAsk o; let _ ← me o "_maybe_pause_protocol" [] []; return .none else return .none else return .none
def SwAll (o l : V) (w : World) (s : S) (y : R V) : Prop := For l () (fun _ d s z' => Truth d w s z' fun t s => WhenL t (fun s z' => ReadP o "_buffer" w s z' fun q s => ReadP q "append" w s z' fun f s => On (w.ask "memoryview" [d] s []) z' fun m s => Called f [m] [] w s z' fun _ s => Behind (SwTake o d w s) z' fun _ s => z' = (.ok (()), s)) s z') w s y fun _ s => Behind (FlagL o "_buffer" w s) y fun b s => (b = true → MethK o "_write_ready" [] [] w s y fun _ s => Behind (FlagL o "_buffer" w s) y fun b s => (b = true → Behind (SwAsk o w s) y fun _ s => MethK o "_maybe_pause_protocol" [] [] w s y fun _ s => y = (.ok (.none), s)) ∧ (¬b = true → y = (.ok (.none), s))) ∧ (¬b = true → y = (.ok (.none), s))
theorem swAll_iff {o l w s y} : SwAll o l w s y ↔ Gives (swAll o l) w s y := by
  unfold SwAll swAll; exact for_iff (fun _ _ _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => whenL_iff fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => behind_iff (fun _ => swTake_iff) fun _ _ => gives_pure) fun _ _ => behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (step_iff (fun _ h => methK_iff' h) fun _ _ => behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (behind_iff (fun _ => swAsk_iff) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (gives_pure)) (gives_pure)
/-- writelines(list_of_data) (:1189-1215) -/
def swLines (a : V × V) : L V := do let _ ← swOpen "writelines" a.1; let t ← lift (truthM a.2); if t = true then do let l ← flagL a.1 "_conn_lost"; if l = true then swLate a.1 else swAll a.1 a.2 else return .none
def SwLines (a : V × V) (w : World) (s : S) (y : R V) : Prop := Behind (SwOpen "writelines" a.1 w s) y fun _ s => Truth a.2 w s y fun t s => (t = true → Behind (FlagL a.1 "_conn_lost" w s) y fun l s => (l = true → SwLate a.1 w s y) ∧ (¬l = true → SwAll a.1 a.2 w s y)) ∧ (¬t = true → y = (.ok (.none), s))
theorem swLines_iff {a w s y} : SwLines a w s y ↔ Gives (swLines a) w s y := by
  unfold SwLines swLines; exact behind_iff (fun _ => swOpen_iff) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (swLate_iff) (swAll_iff)) (gives_pure)
/-- can_write_eof() (:1217-1218), a constant -/
def swCan (_o : V) : L V := return .bool true
def SwCan (_o : V) (_ : World) (s : S) (y : R V) : Prop := y = (.ok (.bool true), s)
theorem swCan_iff {_o w s y} : SwCan _o w s y ↔ Gives (swCan _o) w s y := by
  unfold SwCan swCan; exact gives_pure
/-- ConnectionError('Connection is closed by peer') -/
def peerX : X := builtinX "ConnectionError" ["OSError"] (cs "Connection is closed by peer")
/-- The finally of _call_connection_lost() (:1224-1228) -/
def swDrop (o : V) (k : Names) : L V := do let _ ← sets o "_write_ready" .none; let _ ← sets o "_read_ready_cb" .none; let aw ← rd o "_empty_waiter"; if aw = .none then return .none else do let aw ← rd o "_empty_waiter"; let _ ← me aw "set_exception" [excObj peerX] k; return .none
def SwDrop (o : V) (k : Names) (w : World) (s : S) (y : R V) : Prop := Put o "_write_ready" .none w s y fun s => Put o "_read_ready_cb" .none w s y fun s => ReadP o "_empty_waiter" w s y fun aw s => (aw = .none → y = (.ok (.none), s)) ∧ (¬aw = .none → ReadP o "_empty_waiter" w s y fun aw s => MethK aw "set_exception" [excObj peerX] k w s y fun _ s => y = (.ok (.none), s))
theorem swDrop_iff {o k w s y} : SwDrop o k w s y ↔ Gives (swDrop o k) w s y := by
  unfold SwDrop swDrop; exact step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)
/-- _call_connection_lost(exc) (:1220-1228); super()._call_connection_lost() is that of _SelectorTransport. -/
def swGone (a : V × V) : L V := do match ← tryL (α := V) (stGone a >>= fun r => return r) ["BaseException"] with | .inl e => (do let _ ← swDrop a.1 (handling e); fail e) | .inr _v => (swDrop a.1 [])
def SwGone (a : V × V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => Behind (StGone a w s) z' fun r s => z' = (.ok (r), s)) ["BaseException"] y (fun e s => Behind (SwDrop a.1 (handling e) w s) y fun _ s => y = (.error e, s)) (fun _v s => SwDrop a.1 [] w s y)
theorem swGone_iff {a w s y} : SwGone a w s y ↔ Gives (swGone a) w s y := by
  unfold SwGone swGone; exact caught_iff (fun _ => behind_iff (fun _ => stGone_iff) fun _ _ => gives_pure) (fun _ _ => behind_iff (fun _ => swDrop_iff) fun _ _ => gives_raise) (fun _ _ => swDrop_iff)
/-- _make_empty_waiter() (:1230-1236) -/
def swMakeWaiter (o : V) : L V := do let aw ← rd o "_empty_waiter"; if aw = .none then do let l ← rd o "_loop"; let f ← me l "create_future" [] []; let _ ← sets o "_empty_waiter" f; let b ← flagL o "_buffer"; let _ ← whenL (!b) (do let aw ← rd o "_empty_waiter"; let _ ← me aw "set_result" [.none] []; return ()); rd o "_empty_waiter" >>= fun aw => return aw else fail (wireX "Empty waiter is already set")
def SwMakeWaiter (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_empty_waiter" w s y fun aw s => (aw = .none → ReadP o "_loop" w s y fun l s => MethK l "create_future" [] [] w s y fun f s => Put o "_empty_waiter" f w s y fun s => Behind (FlagL o "_buffer" w s) y fun b s => Behind (WhenL (!b) (fun s z' => ReadP o "_empty_waiter" w s z' fun aw s => MethK aw "set_result" [.none] [] w s z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => ReadP o "_empty_waiter" w s y fun aw s => y = (.ok (aw), s)) ∧ (¬aw = .none → y = (.error (wireX "Empty waiter is already set"), s))
theorem swMakeWaiter_iff {o w s y} : SwMakeWaiter o w s y ↔ Gives (swMakeWaiter o) w s y := by
  unfold SwMakeWaiter swMakeWaiter; exact step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => behind_iff (fun _ => flagL_iff) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure) (gives_raise)
/-- _reset_empty_waiter() (:1238-1239) -/
def swReset (o : V) : L V := do let _ ← sets o "_empty_waiter" .none; return .none
def SwReset (o : V) (w : World) (s : S) (y : R V) : Prop := Put o "_empty_waiter" .none w s y fun s => y = (.ok (.none), s)
theorem swReset_iff {o w s y} : SwReset o w s y ↔ Gives (swReset o) w s y := by
  unfold SwReset swReset; exact step_iff (fun _ h => put_iff h) fun _ _ => gives_pure
/-- close() (:1241-1243); super().close() is that of _SelectorTransport. -/
def swClose (o : V) : L V := do let _ ← sets o "_read_ready_cb" .none; stClose o
def SwClose (o : V) (w : World) (s : S) (y : R V) : Prop := Put o "_read_ready_cb" .none w s y fun s => StClose o w s y
theorem swClose_iff {o w s y} : SwClose o w s y ↔ Gives (swClose o) w s y := by
  unfold SwClose swClose; exact step_iff (fun _ h => put_iff h) fun _ _ => stClose_iff
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

