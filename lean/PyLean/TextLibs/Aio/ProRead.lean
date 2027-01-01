import PyLean.TextLibs.Aio.ProBase

/-! Lib/asyncio/proactor_events.py, CPython 3.15.2: _ProactorReadPipeTransport (:183-327), with the laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

structure ProReadBy extends ProInitBy where
  room : Option V
/-- `self._loop.call_soon(self._loop_reading, *l)` -/
def qrPlan (o : V) (l : List V) : L V := do let p ← rd o "_loop"; let f ← rd p "call_soon"; let g ← rd o "_loop_reading"; let _ ← app f (g::l) []; return .none
def QrPlan (o : V) (l : List V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_loop" w s y fun p s => ReadP p "call_soon" w s y fun f s => ReadP o "_loop_reading" w s y fun g s => Called f (g::l) [] w s y fun _ s => y = (.ok (.none), s)
theorem qrPlan_iff {o l w s y} : QrPlan o l w s y ↔ Gives (qrPlan o l) w s y := by
  unfold QrPlan qrPlan; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure
/-- __init__(loop, sock, protocol, waiter=None, extra=None, server=None, buffer_size=65536) (:187-195); super().__init__() is that of _ProactorBasePipeTransport. -/
def qrInit (a : ProReadBy) : L V := do let aw := dflt a.waiter .none; let x := dflt a.extra .none; let g := dflt a.server .none; let n := dflt a.room (.int 65536); let _ ← sets a.self "_pending_data_length" (.int (-1)); let _ ← sets a.self "_paused" (.bool true); let _ ← qbInit (⟨a.self, a.loop, a.sock, a.protocol, some aw, some x, some g⟩ : ProInitBy); let d ← fn "bytearray" [n] []; let _ ← sets a.self "_data" d; let _ ← qrPlan a.self []; let _ ← sets a.self "_paused" (.bool false); return .none
def QrInit (a : ProReadBy) (w : World) (s : S) (y : R V) : Prop := ∀ aw, Arg a.waiter .none aw → ∀ x, Arg a.extra .none x → ∀ g, Arg a.server .none g → ∀ n, Arg a.room (.int 65536) n → Put a.self "_pending_data_length" (.int (-1)) w s y fun s => Put a.self "_paused" (.bool true) w s y fun s => Behind (QbInit (⟨a.self, a.loop, a.sock, a.protocol, some aw, some x, some g⟩ : ProInitBy) w s) y fun _ s => On (w.ask "bytearray" [n] s []) y fun d s => Put a.self "_data" d w s y fun s => Behind (QrPlan a.self [] w s) y fun _ s => Put a.self "_paused" (.bool false) w s y fun s => y = (.ok (.none), s)
theorem qrInit_iff {a w s y} : QrInit a w s y ↔ Gives (qrInit a) w s y := by
  unfold QrInit qrInit; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => behind_iff (fun _ => qbInit_iff) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => behind_iff (fun _ => qrPlan_iff) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure))))
/-- is_reading() (:197-198) -/
def qrReading (o : V) : L V := do let p ← flagL o "_paused"; if p = true then return .bool false else do let c ← flagL o "_closing"; return .bool !c
def QrReading (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (FlagL o "_paused" w s) y fun p s => (p = true → y = (.ok (.bool false), s)) ∧ (¬p = true → Behind (FlagL o "_closing" w s) y fun c s => y = (.ok (.bool !c), s))
theorem qrReading_iff {o w s y} : QrReading o w s y ↔ Gives (qrReading o) w s y := by
  unfold QrReading qrReading; exact behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => flagL_iff) fun _ _ => gives_pure)
/-- `self._closing or self._paused` -/
def qrRests (o : V) : L Bool := do let c ← flagL o "_closing"; if c = true then return true else flagL o "_paused" >>= fun p => return p
def QrRests (o : V) (w : World) (s : S) (y : R Bool) : Prop := Behind (FlagL o "_closing" w s) y fun c s => (c = true → y = (.ok (true), s)) ∧ (¬c = true → Behind (FlagL o "_paused" w s) y fun p s => y = (.ok (p), s))
theorem qrRests_iff {o w s y} : QrRests o w s y ↔ Gives (qrRests o) w s y := by
  unfold QrRests qrRests; exact behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => flagL_iff) fun _ _ => gives_pure)
/-- pause_reading() (:200-217) -/
def qrPause (o : V) : L V := do let b ← qrRests o; if b = true then return .none else do let _ ← sets o "_paused" (.bool true); let _ ← stTell "%r pauses reading" o; return .none
def QrPause (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (QrRests o w s) y fun b s => (b = true → y = (.ok (.none), s)) ∧ (¬b = true → Put o "_paused" (.bool true) w s y fun s => Behind (StTell "%r pauses reading" o w s) y fun _ s => y = (.ok (.none), s))
theorem qrPause_iff {o w s y} : QrPause o w s y ↔ Gives (qrPause o) w s y := by
  unfold QrPause qrPause; exact behind_iff (fun _ => qrRests_iff) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => put_iff h) fun _ _ => behind_iff (fun _ => stTell_iff) fun _ _ => gives_pure)
/-- What came while reading was paused is given to the protocol behind the next read (:227-232); n is its length. -/
def qrHeld (o n : V) : L V := do let b ← lift (gtZ n (.int (-1))); let b ← lift (truthM b); if b = true then do let p ← rd o "_loop"; let f ← rd p "call_soon"; let g ← rd o "_data_received"; let d ← rd o "_data"; let d ← lift (itemGet d (upToOf n)); let _ ← app f [g,d,n] []; return .none else return .none
def QrHeld (o n : V) (w : World) (s : S) (y : R V) : Prop := GtZ n (.int (-1)) w s y fun b s => Truth b w s y fun b s => (b = true → ReadP o "_loop" w s y fun p s => ReadP p "call_soon" w s y fun f s => ReadP o "_data_received" w s y fun g s => ReadP o "_data" w s y fun d s => ItemGet d (upToOf n) w s y fun d s => Called f [g,d,n] [] w s y fun _ s => y = (.ok (.none), s)) ∧ (¬b = true → y = (.ok (.none), s))
theorem qrHeld_iff {o n w s y} : QrHeld o n w s y ↔ Gives (qrHeld o n) w s y := by
  unfold QrHeld qrHeld; exact step_iff (fun _ h => gtZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => itemGet_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure) (gives_pure)
/-- resume_reading() (:219-235) -/
def qrResume (o : V) : L V := do let b ← stStays o; if b = true then return .none else do let _ ← sets o "_paused" (.bool false); let q ← rd o "_read_fut"; let _ ← whenL (decide (q = .none)) (do let _ ← qrPlan o [.none]; return ()); let n ← rd o "_pending_data_length"; let _ ← sets o "_pending_data_length" (.int (-1)); let _ ← qrHeld o n; let _ ← stTell "%r resumes reading" o; return .none
def QrResume (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (StStays o w s) y fun b s => (b = true → y = (.ok (.none), s)) ∧ (¬b = true → Put o "_paused" (.bool false) w s y fun s => ReadP o "_read_fut" w s y fun q s => Behind (WhenL (decide (q = .none)) (fun s z' => Behind (QrPlan o [.none] w s) z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => ReadP o "_pending_data_length" w s y fun n s => Put o "_pending_data_length" (.int (-1)) w s y fun s => Behind (QrHeld o n w s) y fun _ s => Behind (StTell "%r resumes reading" o w s) y fun _ s => y = (.ok (.none), s))
theorem qrResume_iff {o w s y} : QrResume o w s y ↔ Gives (qrResume o) w s y := by
  unfold QrResume qrResume; exact behind_iff (fun _ => stStays_iff) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => behind_iff (fun _ => qrPlan_iff) fun _ _ => gives_pure) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => behind_iff (fun _ => qrHeld_iff) fun _ _ => behind_iff (fun _ => stTell_iff) fun _ _ => gives_pure)
/-- _eof_received() (:237-251) -/
def qrEof (o : V) : L V := do let _ ← stTell "%r received EOF" o; match ← tryL (α := V) (do let p ← rd o "_protocol"; me p "eof_received" [] [] >>= fun k => return k) ["BaseException"] with | .inl e => (swFatal "Fatal error: protocol.eof_received() call failed." o e) | .inr k => (do let t ← lift (truthM k); if t = true then return .none else do let _ ← me o "close" [] []; return .none)
def QrEof (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (StTell "%r received EOF" o w s) y fun _ s => Caught (fun z' : R V => ReadP o "_protocol" w s z' fun p s => MethK p "eof_received" [] [] w s z' fun k s => z' = (.ok (k), s)) ["BaseException"] y (fun e s => SwFatal "Fatal error: protocol.eof_received() call failed." o e w s y) (fun k s => Truth k w s y fun t s => (t = true → y = (.ok (.none), s)) ∧ (¬t = true → MethK o "close" [] [] w s y fun _ s => y = (.ok (.none), s)))
theorem qrEof_iff {o w s y} : QrEof o w s y ↔ Gives (qrEof o) w s y := by
  unfold QrEof qrEof; exact behind_iff (fun _ => stTell_iff) fun _ _ => caught_iff (fun _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (fun _ _ => swFatal_iff) (fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure))
structure ProDataBy where
  self : V
  data : V
  length : V
/-- Reading is paused: the length is kept for resume_reading() (:254-259). -/
def qrKeep (o n : V) : L V := do let q ← rd o "_pending_data_length"; let b ← lift (eqNum q (-1)); let b ← lift (truthM b); if b = true then do let _ ← sets o "_pending_data_length" n; return .none else fail (assertX "")
def QrKeep (o n : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_pending_data_length" w s y fun q s => EqNum q (-1) w s y fun b s => Truth b w s y fun b s => (b = true → Put o "_pending_data_length" n w s y fun s => y = (.ok (.none), s)) ∧ (¬b = true → y = (.error (assertX ""), s))
theorem qrKeep_iff {o n w s y} : QrKeep o n w s y ↔ Gives (qrKeep o n) w s y := by
  unfold QrKeep qrKeep; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => eqNum_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => put_iff h) fun _ _ => gives_pure) (gives_raise)
/-- A BufferedProtocol gets the data through its own buffer (:266-274). -/
def qrFeed (o d : V) : L V := do match ← tryL (α := V) (do let p ← rd o "_protocol"; fn "protocols._feed_data_to_buffered_proto" [p,d] [] >>= fun r => return r) ["BaseException"] with | .inl e => (swFatal "Fatal error: protocol.buffer_updated() call failed." o e) | .inr _v => (return .none)
def QrFeed (o d : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => ReadP o "_protocol" w s z' fun p s => On (w.ask "protocols._feed_data_to_buffered_proto" [p,d] s []) z' fun r s => z' = (.ok (r), s)) ["BaseException"] y (fun e s => SwFatal "Fatal error: protocol.buffer_updated() call failed." o e w s y) (fun _v s => y = (.ok (.none), s))
theorem qrFeed_iff {o d w s y} : QrFeed o d w s y ↔ Gives (qrFeed o d) w s y := by
  unfold QrFeed qrFeed; exact caught_iff (fun _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (fun _ _ => swFatal_iff) (fun _ _ => gives_pure)
/-- _data_received(data, length) (:253-276) -/
def qrData (a : ProDataBy) : L V := do let p ← flagL a.self "_paused"; if p = true then qrKeep a.self a.length else do let b ← lift (eqNum a.length 0); let b ← lift (truthM b); if b = true then do let _ ← me a.self "_eof_received" [] []; return .none else do let p ← rd a.self "_protocol"; let b ← askF "isinstance" [p,cls "protocols.BufferedProtocol"] []; if b = true then qrFeed a.self a.data else do let p ← rd a.self "_protocol"; let _ ← me p "data_received" [a.data] []; return .none
def QrData (a : ProDataBy) (w : World) (s : S) (y : R V) : Prop := Behind (FlagL a.self "_paused" w s) y fun p s => (p = true → QrKeep a.self a.length w s y) ∧ (¬p = true → EqNum a.length 0 w s y fun b s => Truth b w s y fun b s => (b = true → MethK a.self "_eof_received" [] [] w s y fun _ s => y = (.ok (.none), s)) ∧ (¬b = true → ReadP a.self "_protocol" w s y fun p s => Behind (AskF "isinstance" [p,cls "protocols.BufferedProtocol"] [] w s) y fun b s => (b = true → QrFeed a.self a.data w s y) ∧ (¬b = true → ReadP a.self "_protocol" w s y fun p s => MethK p "data_received" [a.data] [] w s y fun _ s => y = (.ok (.none), s))))
theorem qrData_iff {a w s y} : QrData a w s y ↔ Gives (qrData a) w s y := by
  unfold QrData qrData; exact behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (qrKeep_iff) (step_iff (fun _ h => eqNum_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => askF_iff) fun _ _ => gives_if (qrFeed_iff) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)))
/-- The finally of _loop_reading() (:325-327); n is length and d is data. -/
def qrLast (o n d : V) (k : Names) : L V := do let b ← lift (gtZ n (.int (-1))); let b ← lift (truthM b); if b = true then do let _ ← me o "_data_received" [d,n] k; return .none else return .none
def QrLast (o n d : V) (k : Names) (w : World) (s : S) (y : R V) : Prop := GtZ n (.int (-1)) w s y fun b s => Truth b w s y fun b s => (b = true → MethK o "_data_received" [d,n] k w s y fun _ s => y = (.ok (.none), s)) ∧ (¬b = true → y = (.ok (.none), s))
theorem qrLast_iff {o n d k w s y} : QrLast o n d k w s y ↔ Gives (qrLast o n d k) w s y := by
  unfold QrLast qrLast; exact step_iff (fun _ h => gtZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (gives_pure)
/-- `self._fatal_error(exc, 'Fatal read error on pipe transport')` -/
def qrBad (o : V) (e : X) : L V := do let _ ← me o "_fatal_error" [excObj e,st "Fatal read error on pipe transport"] (handling e); return .none
def QrBad (o : V) (e : X) (w : World) (s : S) (y : R V) : Prop := MethK o "_fatal_error" [excObj e,st "Fatal read error on pipe transport"] (handling e) w s y fun _ s => y = (.ok (.none), s)
theorem qrBad_iff {o e w s y} : QrBad o e w s y ↔ Gives (qrBad o e) w s y := by
  unfold QrBad qrBad; exact step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- A ConnectionAbortedError after close() is told in debug mode only (:312-314). -/
def qrQuiet (o : V) (e : X) : L V := do let p ← rd o "_loop"; let d ← askB p "get_debug" [] (handling e); let _ ← whenL d (do let _ ← fn "logger.debug" [st "Read error on pipe transport while closing"] ((cs "exc_info",.bool true)::handling e); return ()); return .none
def QrQuiet (o : V) (e : X) (w : World) (s : S) (y : R V) : Prop := ReadP o "_loop" w s y fun p s => Behind (AskB p "get_debug" [] (handling e) w s) y fun d s => Behind (WhenL d (fun s z' => On (w.ask "logger.debug" [st "Read error on pipe transport while closing"] s ((cs "exc_info",.bool true)::handling e)) z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => y = (.ok (.none), s)
theorem qrQuiet_iff {o e w s y} : QrQuiet o e w s y ↔ Gives (qrQuiet o e) w s y := by
  unfold QrQuiet qrQuiet; exact step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => askB_iff) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) fun _ _ => gives_pure
/-- The four except clauses of _loop_reading() (:309-321) -/
def qrHurt (o : V) (e : X) : L V := do if e.is "ConnectionAbortedError" = true then do let c ← flagL o "_closing"; if c = true then qrQuiet o e else qrBad o e else do if e.is "ConnectionResetError" = true then do let _ ← me o "_force_close" [excObj e] (handling e); return .none else do if e.is "OSError" = true then qrBad o e else do if e.is "CancelledError" = true then do let c ← flagL o "_closing"; if c = true then return .none else fail e else fail e
def QrHurt (o : V) (e : X) (w : World) (s : S) (y : R V) : Prop := (e.is "ConnectionAbortedError" = true → Behind (FlagL o "_closing" w s) y fun c s => (c = true → QrQuiet o e w s y) ∧ (¬c = true → QrBad o e w s y)) ∧ (¬(e.is "ConnectionAbortedError" = true) → (e.is "ConnectionResetError" = true → MethK o "_force_close" [excObj e] (handling e) w s y fun _ s => y = (.ok (.none), s)) ∧ (¬(e.is "ConnectionResetError" = true) → (e.is "OSError" = true → QrBad o e w s y) ∧ (¬(e.is "OSError" = true) → (e.is "CancelledError" = true → Behind (FlagL o "_closing" w s) y fun c s => (c = true → y = (.ok (.none), s)) ∧ (¬c = true → y = (.error e, s))) ∧ (¬(e.is "CancelledError" = true) → y = (.error e, s)))))
theorem qrHurt_iff {o e w s y} : QrHurt o e w s y ↔ Gives (qrHurt o e) w s y := by
  unfold QrHurt qrHurt; exact gives_if (behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (qrQuiet_iff) (qrBad_iff)) (gives_if (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (gives_if (qrBad_iff) (gives_if (behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (gives_pure) (gives_raise)) (gives_raise))))
/-- e was raised in the try: the except clauses, and then the finally -/
def qrCaught (o n d : V) (e : X) : L V := do match ← tryL (α := V) (qrHurt o e >>= fun r => return r) ["BaseException"] with | .inl e' => (do let _ ← qrLast o n d (handling e'); fail e') | .inr _v => (qrLast o n d [])
def QrCaught (o n d : V) (e : X) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => Behind (QrHurt o e w s) z' fun r s => z' = (.ok (r), s)) ["BaseException"] y (fun e' s => Behind (QrLast o n d (handling e') w s) y fun _ s => y = (.error e', s)) (fun _v s => QrLast o n d [] w s y)
theorem qrCaught_iff {o n d e w s y} : QrCaught o n d e w s y ↔ Gives (qrCaught o n d e) w s y := by
  unfold QrCaught qrCaught; exact caught_iff (fun _ => behind_iff (fun _ => qrHurt_iff) fun _ _ => gives_pure) (fun _ _ => behind_iff (fun _ => qrLast_iff) fun _ _ => gives_raise) (fun _ _ => qrLast_iff)
/-- The else clause (:323-324) -/
def qrHook (o : V) : L V := do let p ← flagL o "_paused"; if p = true then return .none else do let q ← rd o "_read_fut"; let f ← rd q "add_done_callback"; let g ← rd o "_loop_reading"; let _ ← app f [g] []; return .none
def QrHook (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (FlagL o "_paused" w s) y fun p s => (p = true → y = (.ok (.none), s)) ∧ (¬p = true → ReadP o "_read_fut" w s y fun q s => ReadP q "add_done_callback" w s y fun f s => ReadP o "_loop_reading" w s y fun g s => Called f [g] [] w s y fun _ s => y = (.ok (.none), s))
theorem qrHook_iff {o w s y} : QrHook o w s y ↔ Gives (qrHook o) w s y := by
  unfold QrHook qrHook; exact behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure)
/-- The next read is begun, unless reading is paused (:299-308); false for the `return` of a transport that is closed. -/
def qrMore (o : V) : L Bool := do let c ← flagL o "_closing"; if c = true then return false else do let p ← flagL o "_paused"; let _ ← whenL (!p) (do let l ← rd o "_loop"; let p ← rd l "_proactor"; let f ← rd p "recv_into"; let q ← rd o "_sock"; let b ← rd o "_data"; let r ← app f [q,b] []; let _ ← sets o "_read_fut" r; return ()); return true
def QrMore (o : V) (w : World) (s : S) (y : R Bool) : Prop := Behind (FlagL o "_closing" w s) y fun c s => (c = true → y = (.ok (false), s)) ∧ (¬c = true → Behind (FlagL o "_paused" w s) y fun p s => Behind (WhenL (!p) (fun s z' => ReadP o "_loop" w s z' fun l s => ReadP l "_proactor" w s z' fun p s => ReadP p "recv_into" w s z' fun f s => ReadP o "_sock" w s z' fun q s => ReadP o "_data" w s z' fun b s => Called f [q,b] [] w s z' fun r s => Put o "_read_fut" r w s z' fun s => z' = (.ok (()), s)) s) y fun _ s => y = (.ok (true), s))
theorem qrMore_iff {o w s y} : QrMore o w s y ↔ Gives (qrMore o) w s y := by
  unfold QrMore qrMore; exact behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => flagL_iff) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure) fun _ _ => gives_pure)
/-- The else clause, and then the finally -/
def qrHooked (o n d : V) : L V := do match ← tryL (α := V) (qrHook o >>= fun r => return r) ["BaseException"] with | .inl e => (do let _ ← qrLast o n d (handling e); fail e) | .inr _v => (qrLast o n d [])
def QrHooked (o n d : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => Behind (QrHook o w s) z' fun r s => z' = (.ok (r), s)) ["BaseException"] y (fun e s => Behind (QrLast o n d (handling e) w s) y fun _ s => y = (.error e, s)) (fun _v s => QrLast o n d [] w s y)
theorem qrHooked_iff {o n d w s y} : QrHooked o n d w s y ↔ Gives (qrHooked o n d) w s y := by
  unfold QrHooked qrHooked; exact caught_iff (fun _ => behind_iff (fun _ => qrHook_iff) fun _ _ => gives_pure) (fun _ _ => behind_iff (fun _ => qrLast_iff) fun _ _ => gives_raise) (fun _ _ => qrLast_iff)
/-- From :299 to the end, where length is n and data is d -/
def qrGo (o n d : V) : L V := do match ← tryL (α := Bool) (qrMore o >>= fun b => return b) ["BaseException"] with | .inl e => (qrCaught o n d e) | .inr b => (do if b = true then qrHooked o n d else qrLast o n d [])
def QrGo (o n d : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R Bool => Behind (QrMore o w s) z' fun b s => z' = (.ok (b), s)) ["BaseException"] y (fun e s => QrCaught o n d e w s y) (fun b s => (b = true → QrHooked o n d w s y) ∧ (¬b = true → QrLast o n d [] w s y))
theorem qrGo_iff {o n d w s y} : QrGo o n d w s y ↔ Gives (qrGo o n d) w s y := by
  unfold QrGo qrGo; exact caught_iff (fun _ => behind_iff (fun _ => qrMore_iff) fun _ _ => gives_pure) (fun _ _ => qrCaught_iff) (fun _ _ => gives_if (qrHooked_iff) (qrLast_iff))
/-- The bytes that came, a new object; none for the end of the file (:289-294) -/
def qrCopy (o n : V) : L (Option V) := do let b ← lift (eqNum n 0); let b ← lift (truthM b); if b = true then return .none else do let q ← rd o "_data"; let m ← fn "memoryview" [q] []; let c ← lift (itemGet m (upToOf n)); let t ← lift (bytesM c); return some t
def QrCopy (o n : V) (w : World) (s : S) (y : R (Option V)) : Prop := EqNum n 0 w s y fun b s => Truth b w s y fun b s => (b = true → y = (.ok (.none), s)) ∧ (¬b = true → ReadP o "_data" w s y fun q s => On (w.ask "memoryview" [q] s []) y fun m s => ItemGet m (upToOf n) w s y fun c s => BytesM c w s y fun t s => y = (.ok (some t), s))
theorem qrCopy_iff {o n w s y} : QrCopy o n w s y ↔ Gives (qrCopy o n) w s y := by
  unfold QrCopy qrCopy; exact step_iff (fun _ h => eqNum_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => itemGet_iff h) fun _ _ => step_iff (fun _ h => bytesM_iff h) fun _ _ => gives_pure)
/-- From :289 to the end: the read has given n. -/
def qrCame (o n : V) : L V := do match ← tryL (α := (Option V)) (qrCopy o n >>= fun r => return r) ["BaseException"] with | .inl e => (qrCaught o n .none e) | .inr r => (optL r (fun d => (qrGo o n d)) (qrLast o n .none []))
def QrCame (o n : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R (Option V) => Behind (QrCopy o n w s) z' fun r s => z' = (.ok (r), s)) ["BaseException"] y (fun e s => QrCaught o n .none e w s y) (fun r s => (∀ d, r = some d → QrGo o n d w s y) ∧ (r = none → QrLast o n .none [] w s y))
theorem qrCame_iff {o n w s y} : QrCame o n w s y ↔ Gives (qrCame o n) w s y := by
  unfold QrCame qrCame; exact caught_iff (fun _ => behind_iff (fun _ => qrCopy_iff) fun _ _ => gives_pure) (fun _ _ => qrCaught_iff) (fun _ _ => optL_iff (fun _ => qrGo_iff) (qrLast_iff))
/-- `self._read_fut is fut or (self._read_fut is None and self._closing)`, for an object fut -/
def qrMine (o f : V) : L Bool := do let q ← rd o "_read_fut"; if sameThing q f = true then return true else do let q ← rd o "_read_fut"; if q = .none then flagL o "_closing" >>= fun c => return c else return false
def QrMine (o f : V) (w : World) (s : S) (y : R Bool) : Prop := ReadP o "_read_fut" w s y fun q s => (sameThing q f = true → y = (.ok (true), s)) ∧ (¬(sameThing q f = true) → ReadP o "_read_fut" w s y fun q s => (q = .none → Behind (FlagL o "_closing" w s) y fun c s => y = (.ok (c), s)) ∧ (¬q = .none → y = (.ok (false), s)))
theorem qrMine_iff {o f w s y} : QrMine o f w s y ↔ Gives (qrMine o f) w s y := by
  unfold QrMine qrMine; exact step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (behind_iff (fun _ => flagL_iff) fun _ _ => gives_pure) (gives_pure))
/-- What the future f of the last read has given (:283-288), or none when it is not done and is cancelled (:297) -/
def qrTake (o f : V) : L (Option V) := do let b ← qrMine o f; if b = true then do let _ ← sets o "_read_fut" .none; let d ← askB f "done" [] []; if d = true then do let n ← me f "result" [] []; return some n else do let _ ← me f "cancel" [] []; return .none else fail (assertX "")
def QrTake (o f : V) (w : World) (s : S) (y : R (Option V)) : Prop := Behind (QrMine o f w s) y fun b s => (b = true → Put o "_read_fut" .none w s y fun s => Behind (AskB f "done" [] [] w s) y fun d s => (d = true → MethK f "result" [] [] w s y fun n s => y = (.ok (some n), s)) ∧ (¬d = true → MethK f "cancel" [] [] w s y fun _ s => y = (.ok (.none), s))) ∧ (¬b = true → y = (.error (assertX ""), s))
theorem qrTake_iff {o f w s y} : QrTake o f w s y ↔ Gives (qrTake o f) w s y := by
  unfold QrTake qrTake; exact behind_iff (fun _ => qrMine_iff) fun _ _ => gives_if (step_iff (fun _ h => put_iff h) fun _ _ => behind_iff (fun _ => askB_iff) fun _ _ => gives_if (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)) (gives_raise)
/-- _loop_reading(fut=None) (:278-327) -/
def qrLoop (a : V × Option V) : L V := do let f := dflt a.2 .none; if f = .none then qrGo a.1 (.int (-1)) .none else do match ← tryL (α := (Option V)) (qrTake a.1 f >>= fun r => return r) ["BaseException"] with | .inl e => (qrCaught a.1 (.int (-1)) .none e) | .inr r => (optL r (fun n => (qrCame a.1 n)) (qrGo a.1 (.int (-1)) .none))
def QrLoop (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ f, Arg a.2 .none f → (f = .none → QrGo a.1 (.int (-1)) .none w s y) ∧ (¬f = .none → Caught (fun z' : R (Option V) => Behind (QrTake a.1 f w s) z' fun r s => z' = (.ok (r), s)) ["BaseException"] y (fun e s => QrCaught a.1 (.int (-1)) .none e w s y) (fun r s => (∀ n, r = some n → QrCame a.1 n w s y) ∧ (r = none → QrGo a.1 (.int (-1)) .none w s y)))
theorem qrLoop_iff {a w s y} : QrLoop a w s y ↔ Gives (qrLoop a) w s y := by
  unfold QrLoop qrLoop; exact (one_iff fun _ => arg_iff).trans (gives_if (qrGo_iff) (caught_iff (fun _ => behind_iff (fun _ => qrTake_iff) fun _ _ => gives_pure) (fun _ _ => qrCaught_iff) (fun _ _ => optL_iff (fun _ => qrCame_iff) (qrGo_iff))))
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

