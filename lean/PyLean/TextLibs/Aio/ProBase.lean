import PyLean.TextLibs.Aio.SslLife
import PyLean.TextLibs.Aio.UnixSend

/-! Lib/asyncio/proactor_events.py, CPython 3.15.2: _set_socket_extra() and _ProactorBasePipeTransport (:28-180), with the laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- `a is b`, where each of the two is None or an object -/
def sameThing (a b : V) : Bool := decide (a = b)
/-- getsockname() raised e, an OSError (:33-36). -/
def qbNoName (o sock : V) (e : X) : L V := do let l ← rd o "_loop"; let d ← askB l "get_debug" [] (handling e); let _ ← whenL d (do let _ ← fn "logger.warning" [st "getsockname() failed on %r",sock] ((cs "exc_info",.bool true)::handling e); return ()); return .none
def QbNoName (o sock : V) (e : X) (w : World) (s : S) (y : R V) : Prop := ReadP o "_loop" w s y fun l s => Behind (AskB l "get_debug" [] (handling e) w s) y fun d s => Behind (WhenL d (fun s z' => On (w.ask "logger.warning" [st "getsockname() failed on %r",sock] s ((cs "exc_info",.bool true)::handling e)) z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => y = (.ok (.none), s)
theorem qbNoName_iff {o sock e w s y} : QbNoName o sock e w s y ↔ Gives (qbNoName o sock e) w s y := by
  unfold QbNoName qbNoName; exact step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => askB_iff) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) fun _ _ => gives_pure
/-- The name of the other side, when `extra` did not give one (:38-43) -/
def qbPeer (o sock : V) : L V := do let x ← rd o "_extra"; let b ← lift (inM (st "peername") x); let _ ← whenL (!b) (do let _ ← stAddr "peername" "getpeername" o sock; return ()); return .none
def QbPeer (o sock : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_extra" w s y fun x s => InAt (st "peername") x w s y fun b s => Behind (WhenL (!b) (fun s z' => Behind (StAddr "peername" "getpeername" o sock w s) z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => y = (.ok (.none), s)
theorem qbPeer_iff {o sock w s y} : QbPeer o sock w s y ↔ Gives (qbPeer o sock) w s y := by
  unfold QbPeer qbPeer; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => in_iff h) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => behind_iff (fun _ => stAddr_iff) fun _ _ => gives_pure) fun _ _ => gives_pure
/-- _set_socket_extra(transport, sock) (:28-43) -/
def qbExtra (a : V × V) : L V := do let t ← fn "trsock.TransportSocket" [a.2] []; let _ ← stExtra "socket" a.1 t; match ← tryL (α := V) (do let v ← me a.2 "getsockname" [] []; let _ ← stExtra "sockname" a.1 v; return .none) ["OSError"] with | .inl e => (do let _ ← qbNoName a.1 a.2 e; let _ ← qbPeer a.1 a.2; return .none) | .inr _v => (do let _ ← qbPeer a.1 a.2; return .none)
def QbExtra (a : V × V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "trsock.TransportSocket" [a.2] s []) y fun t s => Behind (StExtra "socket" a.1 t w s) y fun _ s => Caught (fun z' : R V => MethK a.2 "getsockname" [] [] w s z' fun v s => Behind (StExtra "sockname" a.1 v w s) z' fun _ s => z' = (.ok (.none), s)) ["OSError"] y (fun e s => Behind (QbNoName a.1 a.2 e w s) y fun _ s => Behind (QbPeer a.1 a.2 w s) y fun _ s => y = (.ok (.none), s)) (fun _v s => Behind (QbPeer a.1 a.2 w s) y fun _ s => y = (.ok (.none), s))
theorem qbExtra_iff {a w s y} : QbExtra a w s y ↔ Gives (qbExtra a) w s y := by
  unfold QbExtra qbExtra; exact step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => stExtra_iff) fun _ _ => caught_iff (fun _ => step_iff (fun _ h => methK_iff' h) fun _ _ => behind_iff (fun _ => stExtra_iff) fun _ _ => gives_pure) (fun _ _ => behind_iff (fun _ => qbNoName_iff) fun _ _ => behind_iff (fun _ => qbPeer_iff) fun _ _ => gives_pure) (fun _ _ => behind_iff (fun _ => qbPeer_iff) fun _ _ => gives_pure)
structure ProInitBy where
  self : V
  loop : V
  sock : V
  protocol : V
  waiter : Option V
  extra : Option V
  server : Option V
/-- The state of a new transport (:56-67); g is the server. -/
def qbFields (o g : V) : L Unit := do let _ ← sets o "_server" g; let _ ← sets o "_buffer" .none; let _ ← sets o "_read_fut" .none; let _ ← sets o "_write_fut" .none; let _ ← sets o "_pending_write" (.int 0); let _ ← sets o "_conn_lost" (.int 0); let _ ← sets o "_closing" (.bool false); let _ ← sets o "_called_connection_lost" (.bool false); let _ ← sets o "_eof_written" (.bool false); let _ ← sets o "_empty_waiter" .none; let g ← rd o "_server"; whenL (decide (g ≠ .none)) (do let g ← rd o "_server"; let _ ← me g "_attach" [o] []; return ())
def QbFields (o g : V) (w : World) (s : S) (y : R Unit) : Prop := Put o "_server" g w s y fun s => Put o "_buffer" .none w s y fun s => Put o "_read_fut" .none w s y fun s => Put o "_write_fut" .none w s y fun s => Put o "_pending_write" (.int 0) w s y fun s => Put o "_conn_lost" (.int 0) w s y fun s => Put o "_closing" (.bool false) w s y fun s => Put o "_called_connection_lost" (.bool false) w s y fun s => Put o "_eof_written" (.bool false) w s y fun s => Put o "_empty_waiter" .none w s y fun s => ReadP o "_server" w s y fun g s => WhenL (decide (g ≠ .none)) (fun s z' => ReadP o "_server" w s z' fun g s => MethK g "_attach" [o] [] w s z' fun _ s => z' = (.ok (()), s)) s y
theorem qbFields_iff {o g w s y} : QbFields o g w s y ↔ Gives (qbFields o g) w s y := by
  unfold QbFields qbFields; exact step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => whenL_iff fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- _ProactorBasePipeTransport.__init__(loop, sock, protocol, waiter=None, extra=None, server=None) (:50-72); super().__init__(extra, loop) is that of transports._FlowControlMixin. -/
def qbInit (a : ProInitBy) : L V := do let aw := dflt a.waiter .none; let x := dflt a.extra .none; let g := dflt a.server .none; let _ ← flowInit (a.self, some x, some a.loop); let _ ← me a.self "_set_extra" [a.sock] []; let _ ← sets a.self "_sock" a.sock; let _ ← me a.self "set_protocol" [a.protocol] []; let _ ← qbFields a.self g; let _ ← urBegin a.self; urWake a.self aw
def QbInit (a : ProInitBy) (w : World) (s : S) (y : R V) : Prop := ∀ aw, Arg a.waiter .none aw → ∀ x, Arg a.extra .none x → ∀ g, Arg a.server .none g → Behind (FlowInitAt (a.self, some x, some a.loop) w s) y fun _ s => MethK a.self "_set_extra" [a.sock] [] w s y fun _ s => Put a.self "_sock" a.sock w s y fun s => MethK a.self "set_protocol" [a.protocol] [] w s y fun _ s => Behind (QbFields a.self g w s) y fun _ s => Behind (UrBegin a.self w s) y fun _ s => UrWake a.self aw w s y
theorem qbInit_iff {a w s y} : QbInit a w s y ↔ Gives (qbInit a) w s y := by
  unfold QbInit qbInit; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (behind_iff (fun _ => flowInit_iff) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => behind_iff (fun _ => qbFields_iff) fun _ _ => behind_iff (fun _ => urBegin_iff) fun _ _ => urWake_iff)))
/-- `if self._sock is not None: info.append(f'fd={self._sock.fileno()}')` -/
def qbNumber (o : V) : L (List V) := do let q ← rd o "_sock"; if q = .none then return [] else do let q ← rd o "_sock"; let i ← me q "fileno" [] []; let i ← lift (fmtA i); return [.str (cs "fd=" ++ i)]
def QbNumber (o : V) (w : World) (s : S) (y : R (List V)) : Prop := ReadP o "_sock" w s y fun q s => (q = .none → y = (.ok ([]), s)) ∧ (¬q = .none → ReadP o "_sock" w s y fun q s => MethK q "fileno" [] [] w s y fun i s => FmtA i w s y fun i s => y = (.ok ([.str (cs "fd=" ++ i)]), s))
theorem qbNumber_iff {o w s y} : QbNumber o w s y ↔ Gives (qbNumber o) w s y := by
  unfold QbNumber qbNumber; exact step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => fmtA_iff h) fun _ _ => gives_pure)
/-- `if self.n is not None: info.append(t + repr(self.n))` -/
def qbWaits (n t : String) (o : V) : L (List V) := do let q ← rd o n; if q = .none then return [] else do let q ← rd o n; let r ← lift (repA q); return [.str (cs t ++ r)]
def QbWaits (n t : String) (o : V) (w : World) (s : S) (y : R (List V)) : Prop := ReadP o n w s y fun q s => (q = .none → y = (.ok ([]), s)) ∧ (¬q = .none → ReadP o n w s y fun q s => RepW w y .whole q s fun r s => y = (.ok ([.str (cs t ++ r)]), s))
theorem qbWaits_iff {n t o w s y} : QbWaits n t o w s y ↔ Gives (qbWaits n t o) w s y := by
  unfold QbWaits qbWaits; exact step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => repW_iff h) fun _ _ => gives_pure)
/-- `if self._buffer: info.append(f'write_bufsize={len(self._buffer)}')` -/
def qbHolds (o : V) : L (List V) := do let b ← flagL o "_buffer"; if b = true then do let q ← rd o "_buffer"; let k ← lift (lenZ q); let k ← lift (fmtA (.int k)); return [.str (cs "write_bufsize=" ++ k)] else return []
def QbHolds (o : V) (w : World) (s : S) (y : R (List V)) : Prop := Behind (FlagL o "_buffer" w s) y fun b s => (b = true → ReadP o "_buffer" w s y fun q s => LenZ q w s y fun k s => FmtA (.int k) w s y fun k s => y = (.ok ([.str (cs "write_bufsize=" ++ k)]), s)) ∧ (¬b = true → y = (.ok ([]), s))
theorem qbHolds_iff {o w s y} : QbHolds o w s y ↔ Gives (qbHolds o) w s y := by
  unfold QbHolds qbHolds; exact behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => lenZ_iff h) fun _ _ => step_iff (fun _ h => fmtA_iff h) fun _ _ => gives_pure) (gives_pure)
/-- `if self._eof_written: info.append('EOF written')` -/
def qbEofs (o : V) : L (List V) := do let b ← flagL o "_eof_written"; return if b = true then [st "EOF written"] else []
def QbEofs (o : V) (w : World) (s : S) (y : R (List V)) : Prop := Behind (FlagL o "_eof_written" w s) y fun b s => y = (.ok (if b = true then [st "EOF written"] else []), s)
theorem qbEofs_iff {o w s y} : QbEofs o w s y ↔ Gives (qbEofs o) w s y := by
  unfold QbEofs qbEofs; exact behind_iff (fun _ => flagL_iff) fun _ _ => gives_pure
/-- __repr__() (:74-90) -/
def qbRepr (o : V) : L V := do let c ← rd o "__class__"; let n ← rd c "__name__"; let p ← stState o; let i ← qbNumber o; let r ← qbWaits "_read_fut" "read=" o; let q ← qbWaits "_write_fut" "write=" o; let b ← qbHolds o; let e ← qbEofs o; let t ← joinedL (n :: (p ++ (i ++ (r ++ (q ++ (b ++ e)))))); return .str (cs "<" ++ (t ++ cs ">"))
def QbRepr (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "__class__" w s y fun c s => ReadP c "__name__" w s y fun n s => Behind (StState o w s) y fun p s => Behind (QbNumber o w s) y fun i s => Behind (QbWaits "_read_fut" "read=" o w s) y fun r s => Behind (QbWaits "_write_fut" "write=" o w s) y fun q s => Behind (QbHolds o w s) y fun b s => Behind (QbEofs o w s) y fun e s => Behind (JoinedL (n :: (p ++ (i ++ (r ++ (q ++ (b ++ e)))))) w s) y fun t s => y = (.ok (.str (cs "<" ++ (t ++ cs ">"))), s)
theorem qbRepr_iff {o w s y} : QbRepr o w s y ↔ Gives (qbRepr o) w s y := by
  unfold QbRepr qbRepr; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => stState_iff) fun _ _ => behind_iff (fun _ => qbNumber_iff) fun _ _ => behind_iff (fun _ => qbWaits_iff) fun _ _ => behind_iff (fun _ => qbWaits_iff) fun _ _ => behind_iff (fun _ => qbHolds_iff) fun _ _ => behind_iff (fun _ => qbEofs_iff) fun _ _ => behind_iff (fun _ => joinedL_iff) fun _ _ => gives_pure
/-- _set_extra(sock) (:92-93) -/
def qbPipe (a : V × V) : L V := do let _ ← stExtra "pipe" a.1 a.2; return .none
def QbPipe (a : V × V) (w : World) (s : S) (y : R V) : Prop := Behind (StExtra "pipe" a.1 a.2 w s) y fun _ s => y = (.ok (.none), s)
theorem qbPipe_iff {a w s y} : QbPipe a w s y ↔ Gives (qbPipe a) w s y := by
  unfold QbPipe qbPipe; exact behind_iff (fun _ => stExtra_iff) fun _ _ => gives_pure
/-- set_protocol(protocol) (:95-96) -/
def qbSetProto (a : V × V) : L V := do let _ ← sets a.1 "_protocol" a.2; return .none
def QbSetProto (a : V × V) (w : World) (s : S) (y : R V) : Prop := Put a.1 "_protocol" a.2 w s y fun s => y = (.ok (.none), s)
theorem qbSetProto_iff {a w s y} : QbSetProto a w s y ↔ Gives (qbSetProto a) w s y := by
  unfold QbSetProto qbSetProto; exact step_iff (fun _ h => put_iff h) fun _ _ => gives_pure
/-- get_protocol() (:98-99), is_closing() (:101-102), and get_write_buffer_size() of a datagram transport (:479-480): `return self.n` -/
def qbField (n : String) (o : V) : L V := rd o n >>= fun v => return v
def QbField (n : String) (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o n w s y fun v s => y = (.ok (v), s)
theorem qbField_iff {n o w s y} : QbField n o w s y ↔ Gives (qbField n o) w s y := by
  unfold QbField qbField; exact step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure
/-- `not self._buffer and self._write_fut is None` -/
def qbIdle (o : V) : L Bool := do let b ← flagL o "_buffer"; if b = true then return false else do let q ← rd o "_write_fut"; return decide (q = .none)
def QbIdle (o : V) (w : World) (s : S) (y : R Bool) : Prop := Behind (FlagL o "_buffer" w s) y fun b s => (b = true → y = (.ok (false), s)) ∧ (¬b = true → ReadP o "_write_fut" w s y fun q s => y = (.ok (decide (q = .none)), s))
theorem qbIdle_iff {o w s y} : QbIdle o w s y ↔ Gives (qbIdle o) w s y := by
  unfold QbIdle qbIdle; exact behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure)
/-- `if self.n is not None: self.n.cancel(); self.n = None` -/
def qbStop (n : String) (o : V) : L V := do let q ← rd o n; if q = .none then return .none else do let q ← rd o n; let _ ← me q "cancel" [] []; let _ ← sets o n .none; return .none
def QbStop (n : String) (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o n w s y fun q s => (q = .none → y = (.ok (.none), s)) ∧ (¬q = .none → ReadP o n w s y fun q s => MethK q "cancel" [] [] w s y fun _ s => Put o n .none w s y fun s => y = (.ok (.none), s))
theorem qbStop_iff {n o w s y} : QbStop n o w s y ↔ Gives (qbStop n o) w s y := by
  unfold QbStop qbStop; exact step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure)
/-- close() (:104-114) -/
def qbClose (o : V) : L V := do let c ← flagL o "_closing"; if c = true then return .none else do let _ ← sets o "_closing" (.bool true); let b ← qbIdle o; let _ ← whenL b (do let _ ← stUp o; let _ ← urLeave o .none; return ()); qbStop "_read_fut" o
def QbClose (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (FlagL o "_closing" w s) y fun c s => (c = true → y = (.ok (.none), s)) ∧ (¬c = true → Put o "_closing" (.bool true) w s y fun s => Behind (QbIdle o w s) y fun b s => Behind (WhenL b (fun s z' => Behind (StUp o w s) z' fun _ s => Behind (UrLeave o .none w s) z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => QbStop "_read_fut" o w s y)
theorem qbClose_iff {o w s y} : QbClose o w s y ↔ Gives (qbClose o) w s y := by
  unfold QbClose qbClose; exact behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => put_iff h) fun _ _ => behind_iff (fun _ => qbIdle_iff) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => behind_iff (fun _ => stUp_iff) fun _ _ => behind_iff (fun _ => urLeave_iff) fun _ _ => gives_pure) fun _ _ => qbStop_iff)
/-- __del__(_warn=warnings.warn) (:116-119) -/
def qbDel (a : V × Option V) : L V := do let q ← rd a.1 "_sock"; if q = .none then return .none else do let r ← lift (repA a.1); let _ ← warnBy a.2 [.str (cs "unclosed transport " ++ r),cls "ResourceWarning"] [(cs "source",a.1)]; let q ← rd a.1 "_sock"; let _ ← me q "close" [] []; return .none
def QbDel (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ReadP a.1 "_sock" w s y fun q s => (q = .none → y = (.ok (.none), s)) ∧ (¬q = .none → RepW w y .whole a.1 s fun r s => Behind (WarnBy a.2 [.str (cs "unclosed transport " ++ r),cls "ResourceWarning"] [(cs "source",a.1)] w s) y fun _ s => ReadP a.1 "_sock" w s y fun q s => MethK q "close" [] [] w s y fun _ s => y = (.ok (.none), s))
theorem qbDel_iff {a w s y} : QbDel a w s y ↔ Gives (qbDel a) w s y := by
  unfold QbDel qbDel; exact step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => repW_iff h) fun _ _ => behind_iff (fun _ => warnBy_iff) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)
/-- What the log or the exception handler of the loop is told (:123-132) -/
def qbTell (o m : V) (e : X) : L V := do if e.is "OSError" = true then do let _ ← urQuietly o m; return .none else do let _ ← urTold o m e; return .none
def QbTell (o m : V) (e : X) (w : World) (s : S) (y : R V) : Prop := (e.is "OSError" = true → Behind (UrQuietly o m w s) y fun _ s => y = (.ok (.none), s)) ∧ (¬(e.is "OSError" = true) → Behind (UrTold o m e w s) y fun _ s => y = (.ok (.none), s))
theorem qbTell_iff {o m e w s y} : QbTell o m e w s y ↔ Gives (qbTell o m e) w s y := by
  unfold QbTell qbTell; exact gives_if (behind_iff (fun _ => urQuietly_iff) fun _ _ => gives_pure) (behind_iff (fun _ => urTold_iff) fun _ _ => gives_pure)
/-- _fatal_error(exc, message='Fatal error on pipe transport') (:121-134), for an exception -/
def qbFatal (a : V × X × Option V) : L V := do let m := dflt a.2.2 (st "Fatal error on pipe transport"); match ← tryL (α := V) (qbTell a.1 m a.2.1 >>= fun r => return r) ["BaseException"] with | .inl e => (do let _ ← me a.1 "_force_close" [excObj a.2.1] (handling e); fail e) | .inr _v => (do let _ ← me a.1 "_force_close" [excObj a.2.1] []; return .none)
def QbFatal (a : V × X × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ m, Arg a.2.2 (st "Fatal error on pipe transport") m → Caught (fun z' : R V => Behind (QbTell a.1 m a.2.1 w s) z' fun r s => z' = (.ok (r), s)) ["BaseException"] y (fun e s => MethK a.1 "_force_close" [excObj a.2.1] (handling e) w s y fun _ s => y = (.error e, s)) (fun _v s => MethK a.1 "_force_close" [excObj a.2.1] [] w s y fun _ s => y = (.ok (.none), s))
theorem qbFatal_iff {a w s y} : QbFatal a w s y ↔ Gives (qbFatal a) w s y := by
  unfold QbFatal qbFatal; exact (one_iff fun _ => arg_iff).trans (caught_iff (fun _ => behind_iff (fun _ => qbTell_iff) fun _ _ => gives_pure) (fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_raise) (fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure))
/-- `self._empty_waiter is not None and not self._empty_waiter.done()` -/
def qbAwaits (o : V) : L Bool := do let q ← rd o "_empty_waiter"; if q = .none then return false else do let q ← rd o "_empty_waiter"; let d ← askB q "done" [] []; return !d
def QbAwaits (o : V) (w : World) (s : S) (y : R Bool) : Prop := ReadP o "_empty_waiter" w s y fun q s => (q = .none → y = (.ok (false), s)) ∧ (¬q = .none → ReadP o "_empty_waiter" w s y fun q s => Behind (AskB q "done" [] [] w s) y fun d s => y = (.ok (!d), s))
theorem qbAwaits_iff {o w s y} : QbAwaits o w s y ↔ Gives (qbAwaits o) w s y := by
  unfold QbAwaits qbAwaits; exact step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => askB_iff) fun _ _ => gives_pure)
/-- `self._closing and self._called_connection_lost` -/
def qbOver (o : V) : L Bool := do let c ← flagL o "_closing"; if c = true then flagL o "_called_connection_lost" >>= fun d => return d else return false
def QbOver (o : V) (w : World) (s : S) (y : R Bool) : Prop := Behind (FlagL o "_closing" w s) y fun c s => (c = true → Behind (FlagL o "_called_connection_lost" w s) y fun d s => y = (.ok (d), s)) ∧ (¬c = true → y = (.ok (false), s))
theorem qbOver_iff {o w s y} : QbOver o w s y ↔ Gives (qbOver o) w s y := by
  unfold QbOver qbOver; exact behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (behind_iff (fun _ => flagL_iff) fun _ _ => gives_pure) (gives_pure)
/-- _force_close(exc) (:136-154) -/
def qbForce (a : V × V) : L V := do let b ← qbAwaits a.1; let _ ← whenL b (do let q ← rd a.1 "_empty_waiter"; let _ ← me q (if a.2 = .none then "set_result" else "set_exception") [a.2] []; return ()); let d ← qbOver a.1; if d = true then return .none else do let _ ← sets a.1 "_closing" (.bool true); let _ ← stUp a.1; let _ ← zcDrop "_write_fut" a.1; let _ ← zcDrop "_read_fut" a.1; let _ ← sets a.1 "_pending_write" (.int 0); let _ ← sets a.1 "_buffer" .none; urLeave a.1 a.2
def QbForce (a : V × V) (w : World) (s : S) (y : R V) : Prop := Behind (QbAwaits a.1 w s) y fun b s => Behind (WhenL b (fun s z' => ReadP a.1 "_empty_waiter" w s z' fun q s => MethK q (if a.2 = .none then "set_result" else "set_exception") [a.2] [] w s z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => Behind (QbOver a.1 w s) y fun d s => (d = true → y = (.ok (.none), s)) ∧ (¬d = true → Put a.1 "_closing" (.bool true) w s y fun s => Behind (StUp a.1 w s) y fun _ s => Behind (ZcDrop "_write_fut" a.1 w s) y fun _ s => Behind (ZcDrop "_read_fut" a.1 w s) y fun _ s => Put a.1 "_pending_write" (.int 0) w s y fun s => Put a.1 "_buffer" .none w s y fun s => UrLeave a.1 a.2 w s y)
theorem qbForce_iff {a w s y} : QbForce a w s y ↔ Gives (qbForce a) w s y := by
  unfold QbForce qbForce; exact behind_iff (fun _ => qbAwaits_iff) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) fun _ _ => behind_iff (fun _ => qbOver_iff) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => put_iff h) fun _ _ => behind_iff (fun _ => stUp_iff) fun _ _ => behind_iff (fun _ => zcDrop_iff) fun _ _ => behind_iff (fun _ => zcDrop_iff) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => urLeave_iff)
/-- `hasattr(self._sock, 'shutdown') and self._sock.fileno() != -1` -/
def qbOpens (o : V) (k : Names) : L Bool := do let q ← rd o "_sock"; let h ← askF "hasattr" [q,st "shutdown"] k; if h = true then do let q ← rd o "_sock"; let i ← me q "fileno" [] k; let b ← lift (neNum i (-1)); lift (truthM b) >>= fun b => return b else return false
def QbOpens (o : V) (k : Names) (w : World) (s : S) (y : R Bool) : Prop := ReadP o "_sock" w s y fun q s => Behind (AskF "hasattr" [q,st "shutdown"] k w s) y fun h s => (h = true → ReadP o "_sock" w s y fun q s => MethK q "fileno" [] k w s y fun i s => NeNum i (-1) w s y fun b s => Truth b w s y fun b s => y = (.ok (b), s)) ∧ (¬h = true → y = (.ok (false), s))
theorem qbOpens_iff {o k w s y} : QbOpens o k w s y ↔ Gives (qbOpens o k) w s y := by
  unfold QbOpens qbOpens; exact step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => askF_iff) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => neNum_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_pure) (gives_pure)
/-- The finally of _call_connection_lost() (:161-174); SHUT_RDWR is 2. -/
def qbEnd (o : V) (k : Names) : L V := do let b ← qbOpens o k; let _ ← whenL b (do let q ← rd o "_sock"; let _ ← me q "shutdown" [.int 2] k; return ()); let q ← rd o "_sock"; let _ ← me q "close" [] k; let _ ← sets o "_sock" .none; let g ← rd o "_server"; let _ ← whenL (decide (g ≠ .none)) (do let _ ← me g "_detach" [o] k; let _ ← sets o "_server" .none; return ()); let _ ← sets o "_called_connection_lost" (.bool true); return .none
def QbEnd (o : V) (k : Names) (w : World) (s : S) (y : R V) : Prop := Behind (QbOpens o k w s) y fun b s => Behind (WhenL b (fun s z' => ReadP o "_sock" w s z' fun q s => MethK q "shutdown" [.int 2] k w s z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => ReadP o "_sock" w s y fun q s => MethK q "close" [] k w s y fun _ s => Put o "_sock" .none w s y fun s => ReadP o "_server" w s y fun g s => Behind (WhenL (decide (g ≠ .none)) (fun s z' => MethK g "_detach" [o] k w s z' fun _ s => Put o "_server" .none w s z' fun s => z' = (.ok (()), s)) s) y fun _ s => Put o "_called_connection_lost" (.bool true) w s y fun s => y = (.ok (.none), s)
theorem qbEnd_iff {o k w s y} : QbEnd o k w s y ↔ Gives (qbEnd o k) w s y := by
  unfold QbEnd qbEnd; exact behind_iff (fun _ => qbOpens_iff) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure
/-- _call_connection_lost(exc) (:156-174) -/
def qbLost (a : V × V) : L V := do let d ← flagL a.1 "_called_connection_lost"; if d = true then return .none else do match ← tryL (α := V) (do let p ← rd a.1 "_protocol"; me p "connection_lost" [a.2] [] >>= fun r => return r) ["BaseException"] with | .inl e => (do let _ ← qbEnd a.1 (handling e); fail e) | .inr _v => (qbEnd a.1 [])
def QbLost (a : V × V) (w : World) (s : S) (y : R V) : Prop := Behind (FlagL a.1 "_called_connection_lost" w s) y fun d s => (d = true → y = (.ok (.none), s)) ∧ (¬d = true → Caught (fun z' : R V => ReadP a.1 "_protocol" w s z' fun p s => MethK p "connection_lost" [a.2] [] w s z' fun r s => z' = (.ok (r), s)) ["BaseException"] y (fun e s => Behind (QbEnd a.1 (handling e) w s) y fun _ s => y = (.error e, s)) (fun _v s => QbEnd a.1 [] w s y))
theorem qbLost_iff {a w s y} : QbLost a w s y ↔ Gives (qbLost a) w s y := by
  unfold QbLost qbLost; exact behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (gives_pure) (caught_iff (fun _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (fun _ _ => behind_iff (fun _ => qbEnd_iff) fun _ _ => gives_raise) (fun _ _ => qbEnd_iff))
/-- get_write_buffer_size() (:176-180) -/
def qbSize (o : V) : L V := do let n ← rd o "_pending_write"; let q ← rd o "_buffer"; if q = .none then return n else do let q ← rd o "_buffer"; let k ← lift (lenZ q); lift (plusM "+=" n (.int k)) >>= fun n => return n
def QbSize (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_pending_write" w s y fun n s => ReadP o "_buffer" w s y fun q s => (q = .none → y = (.ok (n), s)) ∧ (¬q = .none → ReadP o "_buffer" w s y fun q s => LenZ q w s y fun k s => PlusAt "+=" n (.int k) w s y fun n s => y = (.ok (n), s))
theorem qbSize_iff {o w s y} : QbSize o w s y ↔ Gives (qbSize o) w s y := by
  unfold QbSize qbSize; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => lenZ_iff h) fun _ _ => step_iff (fun _ h => plusAt_iff h) fun _ _ => gives_pure)
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

