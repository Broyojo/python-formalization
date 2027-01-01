import PyLean.TextLibs.Aio.ProWrite

/-! Lib/asyncio/proactor_events.py, CPython 3.15.2: _ProactorDatagramTransport (:459-616), with the laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

structure ProGramBy where
  self : V
  loop : V
  sock : V
  protocol : V
  address : Option V
  waiter : Option V
  extra : Option V
/-- __init__(loop, sock, protocol, address=None, waiter=None, extra=None) (:464-474); super().__init__() is that of _ProactorBasePipeTransport. -/
def qgInit (a : ProGramBy) : L V := do let t := dflt a.address .none; let aw := dflt a.waiter .none; let x := dflt a.extra .none; let _ ← sets a.self "_address" t; let _ ← sets a.self "_buffer_size" (.int 0); let _ ← qbInit (⟨a.self, a.loop, a.sock, a.protocol, some aw, some x, none⟩ : ProInitBy); let q ← fn "collections.deque" [] []; let _ ← sets a.self "_buffer" q; qrPlan a.self []
def QgInit (a : ProGramBy) (w : World) (s : S) (y : R V) : Prop := ∀ t, Arg a.address .none t → ∀ aw, Arg a.waiter .none aw → ∀ x, Arg a.extra .none x → Put a.self "_address" t w s y fun s => Put a.self "_buffer_size" (.int 0) w s y fun s => Behind (QbInit (⟨a.self, a.loop, a.sock, a.protocol, some aw, some x, none⟩ : ProInitBy) w s) y fun _ s => On (w.ask "collections.deque" [] s []) y fun q s => Put a.self "_buffer" q w s y fun s => QrPlan a.self [] w s y
theorem qgInit_iff {a w s y} : QgInit a w s y ↔ Gives (qgInit a) w s y := by
  unfold QgInit qgInit; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => behind_iff (fun _ => qbInit_iff) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => qrPlan_iff)))
/-- _force_close(exc) (:485-488); super()._force_close() is that of _ProactorBasePipeTransport. -/
def qgForce (a : V × V) : L V := do let _ ← sets a.1 "_buffer_size" (.int 0); let _ ← qbForce a; return .none
def QgForce (a : V × V) (w : World) (s : S) (y : R V) : Prop := Put a.1 "_buffer_size" (.int 0) w s y fun s => Behind (QbForce a w s) y fun _ s => y = (.ok (.none), s)
theorem qgForce_iff {a w s y} : QgForce a w s y ↔ Gives (qgForce a) w s y := by
  unfold QgForce qgForce; exact step_iff (fun _ h => put_iff h) fun _ _ => behind_iff (fun _ => qbForce_iff) fun _ _ => gives_pure
structure ProSendBy where
  self : V
  data : V
  addr : Option V
  kind : T
/-- TypeError('data argument must be bytes-like object (%r)', type(data)): an exception with two arguments, whose text is that of the tuple. -/
def gramX (c : T) : X := typeX (cs "('data argument must be bytes-like object (%r)', " ++ (c ++ cs ")"))
/-- repr(type(v)); c is that of an object. -/
def typeShown (c : T) (v : V) : T := if isObj v = true then c else cs "<class '" ++ (kindName v ++ cs "'>")
/-- The data and the address are fit (:491-497); kind is the repr() of the class of an object. -/
def qgMay (a : ProSendBy) (t : V) : L Unit := do let b ← askF "isinstance" [a.data,bytesLike] []; if b = true then do let p ← rd a.self "_address"; if p = .none then return () else do let n ← sgOther a.self t; if n = true then do let p ← rd a.self "_address"; let r ← lift (fmtA p); fail (valueX (cs "Invalid address: must be None or " ++ r)) else return () else fail (gramX (typeShown a.kind a.data))
def QgMay (a : ProSendBy) (t : V) (w : World) (s : S) (y : R Unit) : Prop := Behind (AskF "isinstance" [a.data,bytesLike] [] w s) y fun b s => (b = true → ReadP a.self "_address" w s y fun p s => (p = .none → y = (.ok (()), s)) ∧ (¬p = .none → Behind (SgOther a.self t w s) y fun n s => (n = true → ReadP a.self "_address" w s y fun p s => FmtA p w s y fun r s => y = (.error (valueX (cs "Invalid address: must be None or " ++ r)), s)) ∧ (¬n = true → y = (.ok (()), s)))) ∧ (¬b = true → y = (.error (gramX (typeShown a.kind a.data)), s))
theorem qgMay_iff {a t w s y} : QgMay a t w s y ↔ Gives (qgMay a t) w s y := by
  unfold QgMay qgMay; exact behind_iff (fun _ => askF_iff) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => sgOther_iff) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => fmtA_iff h) fun _ _ => gives_raise) (gives_pure))) (gives_raise)
/-- A datagram after the connection is lost (:499-503): one that finds _conn_lost >= 5 is told in the log (constants.LOG_THRESHOLD_FOR_CONNLOST_WRITES is 5). -/
def qgLate (o : V) : L V := do let n ← rd o "_conn_lost"; let b ← lift (geM n (.int 5)); let b ← lift (truthM b); let _ ← whenL b (do let _ ← fn "logger.warning" [st "socket.sendto() raised exception."] []; return ()); let _ ← stUp o; return .none
def QgLate (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_conn_lost" w s y fun n s => GeM n (.int 5) w s y fun b s => Truth b w s y fun b s => Behind (WhenL b (fun s z' => On (w.ask "logger.warning" [st "socket.sendto() raised exception."] s []) z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => Behind (StUp o w s) y fun _ s => y = (.ok (.none), s)
theorem qgLate_iff {o w s y} : QgLate o w s y ↔ Gives (qgLate o) w s y := by
  unfold QgLate qgLate; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => geM_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) fun _ _ => behind_iff (fun _ => stUp_iff) fun _ _ => gives_pure
/-- The datagram goes to the end of the deque, and a write begins when none is under way (:505-514). -/
def qgKeep (o d t : V) : L V := do let q ← rd o "_buffer"; let f ← rd q "append"; let b ← lift (bytesM d); let _ ← app f [V.list [b, t]] []; let _ ← sgSize "+=" [] o d; let q ← rd o "_write_fut"; let _ ← whenL (decide (q = .none)) (do let _ ← me o "_loop_writing" [] []; return ()); let _ ← me o "_maybe_pause_protocol" [] []; return .none
def QgKeep (o d t : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_buffer" w s y fun q s => ReadP q "append" w s y fun f s => BytesM d w s y fun b s => Called f [V.list [b, t]] [] w s y fun _ s => Behind (SgSize "+=" [] o d w s) y fun _ s => ReadP o "_write_fut" w s y fun q s => Behind (WhenL (decide (q = .none)) (fun s z' => MethK o "_loop_writing" [] [] w s z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => MethK o "_maybe_pause_protocol" [] [] w s y fun _ s => y = (.ok (.none), s)
theorem qgKeep_iff {o d t w s y} : QgKeep o d t w s y ↔ Gives (qgKeep o d t) w s y := by
  unfold QgKeep qgKeep; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => bytesM_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => behind_iff (fun _ => sgSize_iff) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- sendto(data, addr=None) (:490-514) -/
def qgSend (a : ProSendBy) : L V := do let t := dflt a.addr .none; let _ ← qgMay a t; let l ← sgGone a.self; if l = true then qgLate a.self else qgKeep a.self a.data t
def QgSend (a : ProSendBy) (w : World) (s : S) (y : R V) : Prop := ∀ t, Arg a.addr .none t → Behind (QgMay a t w s) y fun _ s => Behind (SgGone a.self w s) y fun l s => (l = true → QgLate a.self w s y) ∧ (¬l = true → QgKeep a.self a.data t w s y)
theorem qgSend_iff {a w s y} : QgSend a w s y ↔ Gives (qgSend a) w s y := by
  unfold QgSend qgSend; exact (one_iff fun _ => arg_iff).trans (behind_iff (fun _ => qgMay_iff) fun _ _ => behind_iff (fun _ => sgGone_iff) fun _ _ => gives_if (qgLate_iff) (qgKeep_iff))
/-- The next datagram is given to the proactor (:529-544); false when there is none, for the `return`. -/
def qgGo (o : V) : L Bool := do let b ← flagL o "_buffer"; if b = true then do let q ← rd o "_buffer"; let p ← me q "popleft" [] []; let l ← lift (unpackS 2 p); let _ ← sgSize "-=" [] o (nthV l 0); let a ← rd o "_address"; let g ← rd o "_loop"; let p ← rd g "_proactor"; if a = .none then do let f ← rd p "sendto"; let s' ← rd o "_sock"; let r ← app f [s',nthV l 0] [(cs "addr",nthV l 1)]; let _ ← sets o "_write_fut" r; return true else do let f ← rd p "send"; let s' ← rd o "_sock"; let r ← app f [s',nthV l 0] []; let _ ← sets o "_write_fut" r; return true else do let c ← flagL o "_closing"; let _ ← whenL c (do let _ ← stUp o; let _ ← urLeave o .none; return ()); return false
def QgGo (o : V) (w : World) (s : S) (y : R Bool) : Prop := Behind (FlagL o "_buffer" w s) y fun b s => (b = true → ReadP o "_buffer" w s y fun q s => MethK q "popleft" [] [] w s y fun p s => UnpackS 2 p w s y fun l s => Behind (SgSize "-=" [] o (nthV l 0) w s) y fun _ s => ReadP o "_address" w s y fun a s => ReadP o "_loop" w s y fun g s => ReadP g "_proactor" w s y fun p s => (a = .none → ReadP p "sendto" w s y fun f s => ReadP o "_sock" w s y fun s' s => Called f [s',nthV l 0] [(cs "addr",nthV l 1)] w s y fun r s => Put o "_write_fut" r w s y fun s => y = (.ok (true), s)) ∧ (¬a = .none → ReadP p "send" w s y fun f s => ReadP o "_sock" w s y fun s' s => Called f [s',nthV l 0] [] w s y fun r s => Put o "_write_fut" r w s y fun s => y = (.ok (true), s))) ∧ (¬b = true → Behind (FlagL o "_closing" w s) y fun c s => Behind (WhenL c (fun s z' => Behind (StUp o w s) z' fun _ s => Behind (UrLeave o .none w s) z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => y = (.ok (false), s))
theorem qgGo_iff {o w s y} : QgGo o w s y ↔ Gives (qgGo o) w s y := by
  unfold QgGo qgGo; exact behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => unpackS_iff h) fun _ _ => behind_iff (fun _ => sgSize_iff) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure)) (behind_iff (fun _ => flagL_iff) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => behind_iff (fun _ => stUp_iff) fun _ _ => behind_iff (fun _ => urLeave_iff) fun _ _ => gives_pure) fun _ _ => gives_pure)
/-- The body of the try of _loop_writing() (:518-544); false for a `return` -/
def qgBody (o f : V) : L Bool := do let c ← flagL o "_conn_lost"; if c = true then return false else do let q ← rd o "_write_fut"; if sameThing f q = true then do let _ ← sets o "_write_fut" .none; let b ← lift (truthM f); let _ ← whenL b (do let _ ← me f "result" [] []; return ()); qgGo o else fail (assertX "")
def QgBody (o f : V) (w : World) (s : S) (y : R Bool) : Prop := Behind (FlagL o "_conn_lost" w s) y fun c s => (c = true → y = (.ok (false), s)) ∧ (¬c = true → ReadP o "_write_fut" w s y fun q s => (sameThing f q = true → Put o "_write_fut" .none w s y fun s => Truth f w s y fun b s => Behind (WhenL b (fun s z' => MethK f "result" [] [] w s z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => QgGo o w s y) ∧ (¬(sameThing f q = true) → y = (.error (assertX ""), s)))
theorem qgBody_iff {o f w s y} : QgBody o f w s y ↔ Gives (qgBody o f) w s y := by
  unfold QgBody qgBody; exact behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) fun _ _ => qgGo_iff) (gives_raise))
/-- `self._buffer or self._closing` -/
def qgMoves (o : V) : L Bool := do let b ← flagL o "_buffer"; if b = true then return true else flagL o "_closing" >>= fun c => return c
def QgMoves (o : V) (w : World) (s : S) (y : R Bool) : Prop := Behind (FlagL o "_buffer" w s) y fun b s => (b = true → y = (.ok (true), s)) ∧ (¬b = true → Behind (FlagL o "_closing" w s) y fun c s => y = (.ok (c), s))
theorem qgMoves_iff {o w s y} : QgMoves o w s y ↔ Gives (qgMoves o) w s y := by
  unfold QgMoves qgMoves; exact behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => flagL_iff) fun _ _ => gives_pure)
/-- The function write_next() of _loop_writing(), which holds on to self -/
def nextF (o : V) : V := V.list [cls "write_next", o]
/-- An OSError while writing (:545-567) -/
def qgWrong (o : V) (e : X) : L V := do let p ← rd o "_protocol"; let _ ← me p "error_received" [excObj e] (handling e); let b ← qgMoves o; if b = true then do let l ← rd o "_loop"; let _ ← me l "call_soon" [nextF o] (handling e); return .none else do let _ ← me o "_maybe_resume_protocol" [] (handling e); return .none
def QgWrong (o : V) (e : X) (w : World) (s : S) (y : R V) : Prop := ReadP o "_protocol" w s y fun p s => MethK p "error_received" [excObj e] (handling e) w s y fun _ s => Behind (QgMoves o w s) y fun b s => (b = true → ReadP o "_loop" w s y fun l s => MethK l "call_soon" [nextF o] (handling e) w s y fun _ s => y = (.ok (.none), s)) ∧ (¬b = true → MethK o "_maybe_resume_protocol" [] (handling e) w s y fun _ s => y = (.ok (.none), s))
theorem qgWrong_iff {o e w s y} : QgWrong o e w s y ↔ Gives (qgWrong o e) w s y := by
  unfold QgWrong qgWrong; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => behind_iff (fun _ => qgMoves_iff) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)
/-- A call of write_next() (:555-560) -/
def qgNext (o : V) : L V := do let q ← rd o "_write_fut"; if q = .none then do let _ ← me o "_loop_writing" [] []; return .none else return .none
def QgNext (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_write_fut" w s y fun q s => (q = .none → MethK o "_loop_writing" [] [] w s y fun _ s => y = (.ok (.none), s)) ∧ (¬q = .none → y = (.ok (.none), s))
theorem qgNext_iff {o w s y} : QgNext o w s y ↔ Gives (qgNext o) w s y := by
  unfold QgNext qgNext; exact step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (gives_pure)
/-- _loop_writing(fut=None) (:516-572) -/
def qgWrite (a : V × Option V) : L V := do let f := dflt a.2 .none; match ← tryL (α := Bool) (qgBody a.1 f >>= fun b => return b) ["Exception"] with | .inl e => (do if e.is "OSError" = true then qgWrong a.1 e else do let _ ← me a.1 "_fatal_error" [excObj e,st "Fatal write error on datagram transport"] (handling e); return .none) | .inr b => (do if b = true then do let _ ← qwHook a.1; let _ ← me a.1 "_maybe_resume_protocol" [] []; return .none else return .none)
def QgWrite (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ f, Arg a.2 .none f → Caught (fun z' : R Bool => Behind (QgBody a.1 f w s) z' fun b s => z' = (.ok (b), s)) ["Exception"] y (fun e s => (e.is "OSError" = true → QgWrong a.1 e w s y) ∧ (¬(e.is "OSError" = true) → MethK a.1 "_fatal_error" [excObj e,st "Fatal write error on datagram transport"] (handling e) w s y fun _ s => y = (.ok (.none), s))) (fun b s => (b = true → Behind (QwHook a.1 w s) y fun _ s => MethK a.1 "_maybe_resume_protocol" [] [] w s y fun _ s => y = (.ok (.none), s)) ∧ (¬b = true → y = (.ok (.none), s)))
theorem qgWrite_iff {a w s y} : QgWrite a w s y ↔ Gives (qgWrite a) w s y := by
  unfold QgWrite qgWrite; exact (one_iff fun _ => arg_iff).trans (caught_iff (fun _ => behind_iff (fun _ => qgBody_iff) fun _ _ => gives_pure) (fun _ _ => gives_if (qgWrong_iff) (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)) (fun _ _ => gives_if (behind_iff (fun _ => qwHook_iff) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (gives_pure)))
/-- What was read: data and addr, or None when there is nothing -/
abbrev Came := V × V
/-- The finally of _loop_reading() (:614-616) -/
def qgLast (o : V) (d : Came) (k : Names) : L V := do let b ← lift (truthM d.1); if b = true then do let p ← rd o "_protocol"; let _ ← me p "datagram_received" [d.1,d.2] k; return .none else return .none
def QgLast (o : V) (d : Came) (k : Names) (w : World) (s : S) (y : R V) : Prop := Truth d.1 w s y fun b s => (b = true → ReadP o "_protocol" w s y fun p s => MethK p "datagram_received" [d.1,d.2] k w s y fun _ s => y = (.ok (.none), s)) ∧ (¬b = true → y = (.ok (.none), s))
theorem qgLast_iff {o d k w s y} : QgLast o d k w s y ↔ Gives (qgLast o d k) w s y := by
  unfold QgLast qgLast; exact step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (gives_pure)
/-- `self._protocol.error_received(exc)` -/
def qgTold (o : V) (e : X) : L V := do let p ← rd o "_protocol"; let _ ← me p "error_received" [excObj e] (handling e); return .none
def QgTold (o : V) (e : X) (w : World) (s : S) (y : R V) : Prop := ReadP o "_protocol" w s y fun p s => MethK p "error_received" [excObj e] (handling e) w s y fun _ s => y = (.ok (.none), s)
theorem qgTold_iff {o e w s y} : QgTold o e w s y ↔ Gives (qgTold o e) w s y := by
  unfold QgTold qgTold; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- The three except clauses of _loop_reading() (:597-610) -/
def qgHurt (o : V) (e : X) : L V := do if e.is "ConnectionResetError" = true then do let _ ← qgTold o e; let c ← flagL o "_closing"; if c = true then return .none else do let l ← rd o "_loop"; let f ← rd l "call_soon"; let g ← rd o "_loop_reading"; let _ ← app f [g] (handling e); return .none else do if e.is "OSError" = true then qgTold o e else do if e.is "CancelledError" = true then do let c ← flagL o "_closing"; if c = true then return .none else fail e else fail e
def QgHurt (o : V) (e : X) (w : World) (s : S) (y : R V) : Prop := (e.is "ConnectionResetError" = true → Behind (QgTold o e w s) y fun _ s => Behind (FlagL o "_closing" w s) y fun c s => (c = true → y = (.ok (.none), s)) ∧ (¬c = true → ReadP o "_loop" w s y fun l s => ReadP l "call_soon" w s y fun f s => ReadP o "_loop_reading" w s y fun g s => Called f [g] (handling e) w s y fun _ s => y = (.ok (.none), s))) ∧ (¬(e.is "ConnectionResetError" = true) → (e.is "OSError" = true → QgTold o e w s y) ∧ (¬(e.is "OSError" = true) → (e.is "CancelledError" = true → Behind (FlagL o "_closing" w s) y fun c s => (c = true → y = (.ok (.none), s)) ∧ (¬c = true → y = (.error e, s))) ∧ (¬(e.is "CancelledError" = true) → y = (.error e, s))))
theorem qgHurt_iff {o e w s y} : QgHurt o e w s y ↔ Gives (qgHurt o e) w s y := by
  unfold QgHurt qgHurt; exact gives_if (behind_iff (fun _ => qgTold_iff) fun _ _ => behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure)) (gives_if (qgTold_iff) (gives_if (behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (gives_pure) (gives_raise)) (gives_raise)))
/-- e was raised in the try: the except clauses, and then the finally -/
def qgCaught (o : V) (d : Came) (e : X) : L V := do match ← tryL (α := V) (qgHurt o e >>= fun r => return r) ["BaseException"] with | .inl e' => (do let _ ← qgLast o d (handling e'); fail e') | .inr _v => (qgLast o d [])
def QgCaught (o : V) (d : Came) (e : X) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => Behind (QgHurt o e w s) z' fun r s => z' = (.ok (r), s)) ["BaseException"] y (fun e' s => Behind (QgLast o d (handling e') w s) y fun _ s => y = (.error e', s)) (fun _v s => QgLast o d [] w s y)
theorem qgCaught_iff {o d e w s y} : QgCaught o d e w s y ↔ Gives (qgCaught o d e) w s y := by
  unfold QgCaught qgCaught; exact caught_iff (fun _ => behind_iff (fun _ => qgHurt_iff) fun _ _ => gives_pure) (fun _ _ => behind_iff (fun _ => qgLast_iff) fun _ _ => gives_raise) (fun _ _ => qgLast_iff)
/-- The else clause (:611-613) -/
def qgHook (o : V) : L V := do let q ← rd o "_read_fut"; if q = .none then return .none else do let q ← rd o "_read_fut"; let f ← rd q "add_done_callback"; let g ← rd o "_loop_reading"; let _ ← app f [g] []; return .none
def QgHook (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_read_fut" w s y fun q s => (q = .none → y = (.ok (.none), s)) ∧ (¬q = .none → ReadP o "_read_fut" w s y fun q s => ReadP q "add_done_callback" w s y fun f s => ReadP o "_loop_reading" w s y fun g s => Called f [g] [] w s y fun _ s => y = (.ok (.none), s))
theorem qgHook_iff {o w s y} : QgHook o w s y ↔ Gives (qgHook o) w s y := by
  unfold QgHook qgHook; exact step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure)
/-- The else clause, and then the finally -/
def qgHooked (o : V) (d : Came) : L V := do match ← tryL (α := V) (qgHook o >>= fun r => return r) ["BaseException"] with | .inl e => (do let _ ← qgLast o d (handling e); fail e) | .inr _v => (qgLast o d [])
def QgHooked (o : V) (d : Came) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => Behind (QgHook o w s) z' fun r s => z' = (.ok (r), s)) ["BaseException"] y (fun e s => Behind (QgLast o d (handling e) w s) y fun _ s => y = (.error e, s)) (fun _v s => QgLast o d [] w s y)
theorem qgHooked_iff {o d w s y} : QgHooked o d w s y ↔ Gives (qgHooked o d) w s y := by
  unfold QgHooked qgHooked; exact caught_iff (fun _ => behind_iff (fun _ => qgHook_iff) fun _ _ => gives_pure) (fun _ _ => behind_iff (fun _ => qgLast_iff) fun _ _ => gives_raise) (fun _ _ => qgLast_iff)
/-- The next read (:591-596): recv() when there is an address, else recvfrom() -/
def qgMore (o : V) : L V := do let a ← rd o "_address"; let l ← rd o "_loop"; let p ← rd l "_proactor"; let f ← rd p (if a = .none then "recvfrom" else "recv"); let q ← rd o "_sock"; let m ← rd o "max_size"; let r ← app f [q,m] []; let _ ← sets o "_read_fut" r; return .none
def QgMore (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_address" w s y fun a s => ReadP o "_loop" w s y fun l s => ReadP l "_proactor" w s y fun p s => ReadP p (if a = .none then "recvfrom" else "recv") w s y fun f s => ReadP o "_sock" w s y fun q s => ReadP o "max_size" w s y fun m s => Called f [q,m] [] w s y fun r s => Put o "_read_fut" r w s y fun s => y = (.ok (.none), s)
theorem qgMore_iff {o w s y} : QgMore o w s y ↔ Gives (qgMore o) w s y := by
  unfold QgMore qgMore; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure
/-- From :591 to the end, when d has come -/
def qgRead (o : V) (d : Came) : L V := do match ← tryL (α := V) (qgMore o >>= fun r => return r) ["BaseException"] with | .inl e => (qgCaught o d e) | .inr _v => (qgHooked o d)
def QgRead (o : V) (d : Came) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => Behind (QgMore o w s) z' fun r s => z' = (.ok (r), s)) ["BaseException"] y (fun e s => QgCaught o d e w s y) (fun _v s => QgHooked o d w s y)
theorem qgRead_iff {o d w s y} : QgRead o d w s y ↔ Gives (qgRead o d) w s y := by
  unfold QgRead qgRead; exact caught_iff (fun _ => behind_iff (fun _ => qgMore_iff) fun _ _ => gives_pure) (fun _ _ => qgCaught_iff) (fun _ _ => qgHooked_iff)
/-- What the future f has given (:583-589) -/
def qgFrom (o f : V) : L Came := do let _ ← sets o "_read_fut" .none; if f = .none then return (.none, .none) else do let r ← me f "result" [] []; let a ← rd o "_address"; if a = .none then do let l ← lift (unpackS 2 r); return (nthV l 0, nthV l 1) else do let a ← rd o "_address"; return (r, a)
def QgFrom (o f : V) (w : World) (s : S) (y : R Came) : Prop := Put o "_read_fut" .none w s y fun s => (f = .none → y = (.ok ((.none, .none)), s)) ∧ (¬f = .none → MethK f "result" [] [] w s y fun r s => ReadP o "_address" w s y fun a s => (a = .none → UnpackS 2 r w s y fun l s => y = (.ok ((nthV l 0, nthV l 1)), s)) ∧ (¬a = .none → ReadP o "_address" w s y fun a s => y = (.ok ((r, a)), s)))
theorem qgFrom_iff {o f w s y} : QgFrom o f w s y ↔ Gives (qgFrom o f) w s y := by
  unfold QgFrom qgFrom; exact step_iff (fun _ h => put_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (step_iff (fun _ h => unpackS_iff h) fun _ _ => gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure))
/-- The body of the try down to :589; none for the `return` of a transport that is closed -/
def qgTake (o f : V) : L (Option Came) := do let c ← flagL o "_closing"; if c = true then return none else do let q ← rd o "_read_fut"; if sameThing q f = true then do let d ← qgFrom o f; return some d else fail (assertX "")
def QgTake (o f : V) (w : World) (s : S) (y : R (Option Came)) : Prop := Behind (FlagL o "_closing" w s) y fun c s => (c = true → y = (.ok (none), s)) ∧ (¬c = true → ReadP o "_read_fut" w s y fun q s => (sameThing q f = true → Behind (QgFrom o f w s) y fun d s => y = (.ok (some d), s)) ∧ (¬(sameThing q f = true) → y = (.error (assertX ""), s)))
theorem qgTake_iff {o f w s y} : QgTake o f w s y ↔ Gives (qgTake o f) w s y := by
  unfold QgTake qgTake; exact behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (behind_iff (fun _ => qgFrom_iff) fun _ _ => gives_pure) (gives_raise))
/-- _loop_reading(fut=None) (:574-616) -/
def qgLoop (a : V × Option V) : L V := do let f := dflt a.2 .none; match ← tryL (α := (Option Came)) (qgTake a.1 f >>= fun r => return r) ["BaseException"] with | .inl e => (qgCaught a.1 (.none, .none) e) | .inr r => (optL r (fun d => (qgRead a.1 d)) (return .none))
def QgLoop (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ f, Arg a.2 .none f → Caught (fun z' : R (Option Came) => Behind (QgTake a.1 f w s) z' fun r s => z' = (.ok (r), s)) ["BaseException"] y (fun e s => QgCaught a.1 (.none, .none) e w s y) (fun r s => (∀ d, r = some d → QgRead a.1 d w s y) ∧ (r = none → y = (.ok (.none), s)))
theorem qgLoop_iff {a w s y} : QgLoop a w s y ↔ Gives (qgLoop a) w s y := by
  unfold QgLoop qgLoop; exact (one_iff fun _ => arg_iff).trans (caught_iff (fun _ => behind_iff (fun _ => qgTake_iff) fun _ _ => gives_pure) (fun _ _ => qgCaught_iff) (fun _ _ => optL_iff (fun _ => qgRead_iff) (gives_pure)))
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

