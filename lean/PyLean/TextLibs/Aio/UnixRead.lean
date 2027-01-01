import PyLean.TextLibs.Aio.UnixSig

/-! Lib/asyncio/unix_events.py, CPython 3.15.2: _UnixReadPipeTransport (:485-626), with the laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- `self._loop.n(self._fileno)` -/
def urQuiet (n : String) (o : V) : L Unit := do let l ← rd o "_loop"; let f ← rd l n; let i ← rd o "_fileno"; let _ ← app f [i] []; return ()
def UrQuiet (n : String) (o : V) (w : World) (s : S) (y : R Unit) : Prop := ReadP o "_loop" w s y fun l s => ReadP l n w s y fun f s => ReadP o "_fileno" w s y fun i s => Called f [i] [] w s y fun _ s => y = (.ok (()), s)
theorem urQuiet_iff {n o w s y} : UrQuiet n o w s y ↔ Gives (urQuiet n o) w s y := by
  unfold UrQuiet urQuiet; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure
/-- `self._loop.call_soon(self._protocol.connection_made, self)` -/
def urBegin (o : V) : L Unit := do let l ← rd o "_loop"; let g ← rd l "call_soon"; let p ← rd o "_protocol"; let m ← rd p "connection_made"; let _ ← app g [m,o] []; return ()
def UrBegin (o : V) (w : World) (s : S) (y : R Unit) : Prop := ReadP o "_loop" w s y fun l s => ReadP l "call_soon" w s y fun g s => ReadP o "_protocol" w s y fun p s => ReadP p "connection_made" w s y fun m s => Called g [m,o] [] w s y fun _ s => y = (.ok (()), s)
theorem urBegin_iff {o w s y} : UrBegin o w s y ↔ Gives (urBegin o) w s y := by
  unfold UrBegin urBegin; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure
/-- The waiter gets its result behind the calls that were planned before (:514-517, :677-680). -/
def urWake (o aw : V) : L V := do if aw = .none then return .none else do let l ← rd o "_loop"; let g ← rd l "call_soon"; let _ ← app g [cls "futures._set_result_unless_cancelled",aw,.none] []; return .none
def UrWake (o aw : V) (w : World) (s : S) (y : R V) : Prop := (aw = .none → y = (.ok (.none), s)) ∧ (¬aw = .none → ReadP o "_loop" w s y fun l s => ReadP l "call_soon" w s y fun g s => Called g [cls "futures._set_result_unless_cancelled",aw,.none] [] w s y fun _ s => y = (.ok (.none), s))
theorem urWake_iff {o aw w s y} : UrWake o aw w s y ↔ Gives (urWake o aw) w s y := by
  unfold UrWake urWake; exact gives_if (gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure)
/-- The file is of another kind: the three attributes are None, and a ValueError. -/
def urRefuse (t : String) (o : V) : L V := do let _ ← sets o "_pipe" .none; let _ ← sets o "_fileno" .none; let _ ← sets o "_protocol" .none; fail (valueE t)
def UrRefuse (t : String) (o : V) (w : World) (s : S) (y : R V) : Prop := Put o "_pipe" .none w s y fun s => Put o "_fileno" .none w s y fun s => Put o "_protocol" .none w s y fun s => y = (.error (valueE t), s)
theorem urRefuse_iff {t o w s y} : UrRefuse t o w s y ↔ Gives (urRefuse t o) w s y := by
  unfold UrRefuse urRefuse; exact step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_raise
/-- `stat.S_ISFIFO(mode) or stat.S_ISSOCK(mode) or stat.S_ISCHR(mode)` -/
def urFits (m : V) : L Bool := do let b ← askF "stat.S_ISFIFO" [m] []; if b = true then return true else do let b ← askF "stat.S_ISSOCK" [m] []; if b = true then return true else askF "stat.S_ISCHR" [m] [] >>= fun b => return b
def UrFits (m : V) (w : World) (s : S) (y : R Bool) : Prop := Behind (AskF "stat.S_ISFIFO" [m] [] w s) y fun b s => (b = true → y = (.ok (true), s)) ∧ (¬b = true → Behind (AskF "stat.S_ISSOCK" [m] [] w s) y fun b s => (b = true → y = (.ok (true), s)) ∧ (¬b = true → Behind (AskF "stat.S_ISCHR" [m] [] w s) y fun b s => y = (.ok (b), s)))
theorem urFits_iff {m w s y} : UrFits m w s y ↔ Gives (urFits m) w s y := by
  unfold UrFits urFits; exact behind_iff (fun _ => askF_iff) fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => askF_iff) fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => askF_iff) fun _ _ => gives_pure))
/-- `os.set_blocking(self._fileno, False)` -/
def urBlocks (o : V) : L Unit := do let i ← rd o "_fileno"; let _ ← fn "os.set_blocking" [i,.bool false] []; return ()
def UrBlocks (o : V) (w : World) (s : S) (y : R Unit) : Prop := ReadP o "_fileno" w s y fun i s => On (w.ask "os.set_blocking" [i,.bool false] s []) y fun _ s => y = (.ok (()), s)
theorem urBlocks_iff {o w s y} : UrBlocks o w s y ↔ Gives (urBlocks o) w s y := by
  unfold UrBlocks urBlocks; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure
structure PipeInitBy where
  self : V
  loop : V
  pipe : V
  protocol : V
  waiter : Option V
  extra : Option V
/-- What is planned: connection_made(), the reader, the waiter (:507-517) -/
def urStart (o aw : V) : L V := do let _ ← urBlocks o; let _ ← urBegin o; let l ← rd o "_loop"; let g ← rd l "call_soon"; let f ← rd o "_add_reader"; let i ← rd o "_fileno"; let r ← rd o "_read_ready"; let _ ← app g [f,i,r] []; urWake o aw
def UrStart (o aw : V) (w : World) (s : S) (y : R V) : Prop := Behind (UrBlocks o w s) y fun _ s => Behind (UrBegin o w s) y fun _ s => ReadP o "_loop" w s y fun l s => ReadP l "call_soon" w s y fun g s => ReadP o "_add_reader" w s y fun f s => ReadP o "_fileno" w s y fun i s => ReadP o "_read_ready" w s y fun r s => Called g [f,i,r] [] w s y fun _ s => UrWake o aw w s y
theorem urStart_iff {o aw w s y} : UrStart o aw w s y ↔ Gives (urStart o aw) w s y := by
  unfold UrStart urStart; exact behind_iff (fun _ => urBlocks_iff) fun _ _ => behind_iff (fun _ => urBegin_iff) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => urWake_iff
/-- __init__(loop, pipe, protocol, waiter=None, extra=None) (:489-517); super().__init__(extra) is that of transports.BaseTransport. -/
def urInit (a : PipeInitBy) : L V := do let aw := dflt a.waiter .none; let x := dflt a.extra .none; let _ ← transInit (a.self, some x); let _ ← stExtra "pipe" a.self a.pipe; let _ ← sets a.self "_loop" a.loop; let _ ← sets a.self "_pipe" a.pipe; let i ← me a.pipe "fileno" [] []; let _ ← sets a.self "_fileno" i; let _ ← sets a.self "_protocol" a.protocol; let _ ← sets a.self "_closing" (.bool false); let _ ← sets a.self "_paused" (.bool false); let i ← rd a.self "_fileno"; let z ← fn "os.fstat" [i] []; let m ← rd z "st_mode"; let b ← urFits m; if b = true then urStart a.self aw else urRefuse "Pipe transport is for pipes/sockets only." a.self
def UrInit (a : PipeInitBy) (w : World) (s : S) (y : R V) : Prop := ∀ aw, Arg a.waiter .none aw → ∀ x, Arg a.extra .none x → Behind (TransInitAt (a.self, some x) w s) y fun _ s => Behind (StExtra "pipe" a.self a.pipe w s) y fun _ s => Put a.self "_loop" a.loop w s y fun s => Put a.self "_pipe" a.pipe w s y fun s => MethK a.pipe "fileno" [] [] w s y fun i s => Put a.self "_fileno" i w s y fun s => Put a.self "_protocol" a.protocol w s y fun s => Put a.self "_closing" (.bool false) w s y fun s => Put a.self "_paused" (.bool false) w s y fun s => ReadP a.self "_fileno" w s y fun i s => On (w.ask "os.fstat" [i] s []) y fun z s => ReadP z "st_mode" w s y fun m s => Behind (UrFits m w s) y fun b s => (b = true → UrStart a.self aw w s y) ∧ (¬b = true → UrRefuse "Pipe transport is for pipes/sockets only." a.self w s y)
theorem urInit_iff {a w s y} : UrInit a w s y ↔ Gives (urInit a) w s y := by
  unfold UrInit urInit; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (behind_iff (fun _ => transInit_iff) fun _ _ => behind_iff (fun _ => stExtra_iff) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => urFits_iff) fun _ _ => gives_if (urStart_iff) (urRefuse_iff)))
/-- _add_reader(fd, callback) (:519-522) -/
def urAdd (a : V × V × V) : L V := do let b ← askB a.1 "is_reading" [] []; if b = true then do let l ← rd a.1 "_loop"; let _ ← me l "_add_reader" [a.2.1,a.2.2] []; return .none else return .none
def UrAdd (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := Behind (AskB a.1 "is_reading" [] [] w s) y fun b s => (b = true → ReadP a.1 "_loop" w s y fun l s => MethK l "_add_reader" [a.2.1,a.2.2] [] w s y fun _ s => y = (.ok (.none), s)) ∧ (¬b = true → y = (.ok (.none), s))
theorem urAdd_iff {a w s y} : UrAdd a w s y ↔ Gives (urAdd a) w s y := by
  unfold UrAdd urAdd; exact behind_iff (fun _ => askB_iff) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (gives_pure)
/-- is_reading() (:524-525) -/
def urReading (o : V) : L V := do let p ← flagL o "_paused"; if p = true then return .bool false else do let c ← flagL o "_closing"; return .bool !c
def UrReading (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (FlagL o "_paused" w s) y fun p s => (p = true → y = (.ok (.bool false), s)) ∧ (¬p = true → Behind (FlagL o "_closing" w s) y fun c s => y = (.ok (.bool !c), s))
theorem urReading_iff {o w s y} : UrReading o w s y ↔ Gives (urReading o) w s y := by
  unfold UrReading urReading; exact behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => flagL_iff) fun _ _ => gives_pure)
/-- 'closed' or 'closing' in the repr -/
def urState (o : V) : L (List V) := do let q ← rd o "_pipe"; if q = .none then return [st "closed"] else do let b ← flagL o "_closing"; if b = true then return [st "closing"] else return []
def UrState (o : V) (w : World) (s : S) (y : R (List V)) : Prop := ReadP o "_pipe" w s y fun q s => (q = .none → y = (.ok ([st "closed"]), s)) ∧ (¬q = .none → Behind (FlagL o "_closing" w s) y fun b s => (b = true → y = (.ok ([st "closing"]), s)) ∧ (¬b = true → y = (.ok ([]), s)))
theorem urState_iff {o w s y} : UrState o w s y ↔ Gives (urState o) w s y := by
  unfold UrState urState; exact step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (gives_pure) (gives_pure))
/-- Is the selector p asked for the event k of the file? -/
def urPolls (k : Int) (o p : V) : L (List V) := do let i ← rd o "_fileno"; let v ← slTest (p, i, .int k); let b ← lift (truthM v); return [st (if b = true then "polling" else "idle")]
def UrPolls (k : Int) (o p : V) (w : World) (s : S) (y : R (List V)) : Prop := ReadP o "_fileno" w s y fun i s => Behind (SlTest (p, i, .int k) w s) y fun v s => Truth v w s y fun b s => y = (.ok ([st (if b = true then "polling" else "idle")]), s)
theorem urPolls_iff {k o p w s y} : UrPolls k o p w s y ↔ Gives (urPolls k o p) w s y := by
  unfold UrPolls urPolls; exact step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => slTest_iff) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_pure
/-- The pipe without a selector -/
def urOpen (o : V) : L (List V) := do let q ← rd o "_pipe"; return [st (if q = .none then "closed" else "open")]
def UrOpen (o : V) (w : World) (s : S) (y : R (List V)) : Prop := ReadP o "_pipe" w s y fun q s => y = (.ok ([st (if q = .none then "closed" else "open")]), s)
theorem urOpen_iff {o w s y} : UrOpen o w s y ↔ Gives (urOpen o) w s y := by
  unfold UrOpen urOpen; exact step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure
/-- getattr(self._loop, '_selector', None) -/
def urPicker (o : V) : L V := do let l ← rd o "_loop"; let m ← tryA l "_selector"; return m.getD .none
def UrPicker (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_loop" w s y fun l s => Behind (TryA l "_selector" w s) y fun m s => y = (.ok (m.getD .none), s)
theorem urPicker_iff {o w s y} : UrPicker o w s y ↔ Gives (urPicker o) w s y := by
  unfold UrPicker urPicker; exact step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => tryA_iff) fun _ _ => gives_pure
/-- The last part of the repr (:534-545) -/
def urLive (o : V) : L (List V) := do let p ← urPicker o; let q ← rd o "_pipe"; if q = .none ∨ p = .none then urOpen o else urPolls 1 o p
def UrLive (o : V) (w : World) (s : S) (y : R (List V)) : Prop := Behind (UrPicker o w s) y fun p s => ReadP o "_pipe" w s y fun q s => (q = .none ∨ p = .none → UrOpen o w s y) ∧ (¬(q = .none ∨ p = .none) → UrPolls 1 o p w s y)
theorem urLive_iff {o w s y} : UrLive o w s y ↔ Gives (urLive o) w s y := by
  unfold UrLive urLive; exact behind_iff (fun _ => urPicker_iff) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (urOpen_iff) (urPolls_iff)
/-- The first parts of the repr (:528-533, :683-688) -/
def urHead (o : V) : L (List V) := do let c ← rd o "__class__"; let n ← rd c "__name__"; let p ← urState o; let i ← rd o "_fileno"; let i ← lift (fmtA i); return n :: (p ++ [.str (cs "fd=" ++ i)])
def UrHead (o : V) (w : World) (s : S) (y : R (List V)) : Prop := ReadP o "__class__" w s y fun c s => ReadP c "__name__" w s y fun n s => Behind (UrState o w s) y fun p s => ReadP o "_fileno" w s y fun i s => FmtA i w s y fun i s => y = (.ok (n :: (p ++ [.str (cs "fd=" ++ i)])), s)
theorem urHead_iff {o w s y} : UrHead o w s y ↔ Gives (urHead o) w s y := by
  unfold UrHead urHead; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => urState_iff) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => fmtA_iff h) fun _ _ => gives_pure
/-- __repr__() (:527-546) -/
def urRepr (o : V) : L V := do let h ← urHead o; let q ← urLive o; let t ← joinedL (h ++ q); return .str (cs "<" ++ (t ++ cs ">"))
def UrRepr (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (UrHead o w s) y fun h s => Behind (UrLive o w s) y fun q s => Behind (JoinedL (h ++ q) w s) y fun t s => y = (.ok (.str (cs "<" ++ (t ++ cs ">"))), s)
theorem urRepr_iff {o w s y} : UrRepr o w s y ↔ Gives (urRepr o) w s y := by
  unfold UrRepr urRepr; exact behind_iff (fun _ => urHead_iff) fun _ _ => behind_iff (fun _ => urLive_iff) fun _ _ => behind_iff (fun _ => joinedL_iff) fun _ _ => gives_pure
/-- The line of the log that the other side has closed (:557-558, :711-712) -/
def urPeer (o : V) : L Unit := do let l ← rd o "_loop"; let d ← askB l "get_debug" [] []; whenL d (do let _ ← fn "logger.info" [st "%r was closed by peer",o] []; return ())
def UrPeer (o : V) (w : World) (s : S) (y : R Unit) : Prop := ReadP o "_loop" w s y fun l s => Behind (AskB l "get_debug" [] [] w s) y fun d s => WhenL d (fun s z' => On (w.ask "logger.info" [st "%r was closed by peer",o] s []) z' fun _ s => z' = (.ok (()), s)) s y
theorem urPeer_iff {o w s y} : UrPeer o w s y ↔ Gives (urPeer o) w s y := by
  unfold UrPeer urPeer; exact step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => askB_iff) fun _ _ => whenL_iff fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure
/-- `self._loop.call_soon(self._call_connection_lost, x)` -/
def urLeave (o x : V) : L V := do let l ← rd o "_loop"; let g ← rd l "call_soon"; let f ← rd o "_call_connection_lost"; let _ ← app g [f,x] []; return .none
def UrLeave (o x : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_loop" w s y fun l s => ReadP l "call_soon" w s y fun g s => ReadP o "_call_connection_lost" w s y fun f s => Called g [f,x] [] w s y fun _ s => y = (.ok (.none), s)
theorem urLeave_iff {o x w s y} : UrLeave o x w s y ↔ Gives (urLeave o x) w s y := by
  unfold UrLeave urLeave; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure
/-- There is nothing more to read (:556-564). -/
def urEnd (o : V) : L V := do let _ ← urPeer o; let _ ← sets o "_closing" (.bool true); let _ ← urQuiet "_remove_reader" o; let l ← rd o "_loop"; let g ← rd l "call_soon"; let p ← rd o "_protocol"; let f ← rd p "eof_received"; let _ ← app g [f] []; urLeave o .none
def UrEnd (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (UrPeer o w s) y fun _ s => Put o "_closing" (.bool true) w s y fun s => Behind (UrQuiet "_remove_reader" o w s) y fun _ s => ReadP o "_loop" w s y fun l s => ReadP l "call_soon" w s y fun g s => ReadP o "_protocol" w s y fun p s => ReadP p "eof_received" w s y fun f s => Called g [f] [] w s y fun _ s => UrLeave o .none w s y
theorem urEnd_iff {o w s y} : UrEnd o w s y ↔ Gives (urEnd o) w s y := by
  unfold UrEnd urEnd; exact behind_iff (fun _ => urPeer_iff) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => behind_iff (fun _ => urQuiet_iff) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => urLeave_iff
/-- _read_ready() (:548-564) -/
def urReady (o : V) : L V := do match ← tryL (α := V) (do let i ← rd o "_fileno"; let m ← rd o "max_size"; fn "os.read" [i,m] [] >>= fun d => return d) ["OSError"] with | .inl e => (do if blocksX e = true then return .none else do let _ ← me o "_fatal_error" [excObj e,st "Fatal read error on pipe transport"] (handling e); return .none) | .inr d => (do let b ← lift (truthM d); if b = true then do let p ← rd o "_protocol"; let _ ← me p "data_received" [d] []; return .none else urEnd o)
def UrReady (o : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => ReadP o "_fileno" w s z' fun i s => ReadP o "max_size" w s z' fun m s => On (w.ask "os.read" [i,m] s []) z' fun d s => z' = (.ok (d), s)) ["OSError"] y (fun e s => (blocksX e = true → y = (.ok (.none), s)) ∧ (¬(blocksX e = true) → MethK o "_fatal_error" [excObj e,st "Fatal read error on pipe transport"] (handling e) w s y fun _ s => y = (.ok (.none), s))) (fun d s => Truth d w s y fun b s => (b = true → ReadP o "_protocol" w s y fun p s => MethK p "data_received" [d] [] w s y fun _ s => y = (.ok (.none), s)) ∧ (¬b = true → UrEnd o w s y))
theorem urReady_iff {o w s y} : UrReady o w s y ↔ Gives (urReady o) w s y := by
  unfold UrReady urReady; exact caught_iff (fun _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)) (fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (urEnd_iff))
/-- pause_reading() (:566-572) -/
def urPause (o : V) : L V := do let r ← askB o "is_reading" [] []; if r = true then do let _ ← sets o "_paused" (.bool true); let _ ← urQuiet "_remove_reader" o; let _ ← stTell "%r pauses reading" o; return .none else return .none
def UrPause (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (AskB o "is_reading" [] [] w s) y fun r s => (r = true → Put o "_paused" (.bool true) w s y fun s => Behind (UrQuiet "_remove_reader" o w s) y fun _ s => Behind (StTell "%r pauses reading" o w s) y fun _ s => y = (.ok (.none), s)) ∧ (¬r = true → y = (.ok (.none), s))
theorem urPause_iff {o w s y} : UrPause o w s y ↔ Gives (urPause o) w s y := by
  unfold UrPause urPause; exact behind_iff (fun _ => askB_iff) fun _ _ => gives_if (step_iff (fun _ h => put_iff h) fun _ _ => behind_iff (fun _ => urQuiet_iff) fun _ _ => behind_iff (fun _ => stTell_iff) fun _ _ => gives_pure) (gives_pure)
/-- resume_reading() (:574-580) -/
def urResume (o : V) : L V := do let b ← stStays o; if b = true then return .none else do let _ ← sets o "_paused" (.bool false); let l ← rd o "_loop"; let g ← rd l "_add_reader"; let i ← rd o "_fileno"; let r ← rd o "_read_ready"; let _ ← app g [i,r] []; let _ ← stTell "%r resumes reading" o; return .none
def UrResume (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (StStays o w s) y fun b s => (b = true → y = (.ok (.none), s)) ∧ (¬b = true → Put o "_paused" (.bool false) w s y fun s => ReadP o "_loop" w s y fun l s => ReadP l "_add_reader" w s y fun g s => ReadP o "_fileno" w s y fun i s => ReadP o "_read_ready" w s y fun r s => Called g [i,r] [] w s y fun _ s => Behind (StTell "%r resumes reading" o w s) y fun _ s => y = (.ok (.none), s))
theorem urResume_iff {o w s y} : UrResume o w s y ↔ Gives (urResume o) w s y := by
  unfold UrResume urResume; exact behind_iff (fun _ => stStays_iff) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => behind_iff (fun _ => stTell_iff) fun _ _ => gives_pure)
/-- set_protocol(protocol) (:582-583, :793-794) -/
def urSetProto (a : V × V) : L V := do let _ ← sets a.1 "_protocol" a.2; return .none
def UrSetProto (a : V × V) (w : World) (s : S) (y : R V) : Prop := Put a.1 "_protocol" a.2 w s y fun s => y = (.ok (.none), s)
theorem urSetProto_iff {a w s y} : UrSetProto a w s y ↔ Gives (urSetProto a) w s y := by
  unfold UrSetProto urSetProto; exact step_iff (fun _ h => put_iff h) fun _ _ => gives_pure
/-- close() (:591-593) -/
def urClose (o : V) : L V := do let c ← flagL o "_closing"; if c = true then return .none else do let _ ← me o "_close" [.none] []; return .none
def UrClose (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (FlagL o "_closing" w s) y fun c s => (c = true → y = (.ok (.none), s)) ∧ (¬c = true → MethK o "_close" [.none] [] w s y fun _ s => y = (.ok (.none), s))
theorem urClose_iff {o w s y} : UrClose o w s y ↔ Gives (urClose o) w s y := by
  unfold UrClose urClose; exact behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)
/-- __del__(_warn=warnings.warn) (:595-598, :807-810) -/
def urDel (a : V × Option V) : L V := do let q ← rd a.1 "_pipe"; if q = .none then return .none else do let r ← lift (repA a.1); let _ ← warnBy a.2 [.str (cs "unclosed transport " ++ r),cls "ResourceWarning"] [(cs "source",a.1)]; let q ← rd a.1 "_pipe"; let _ ← me q "close" [] []; return .none
def UrDel (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ReadP a.1 "_pipe" w s y fun q s => (q = .none → y = (.ok (.none), s)) ∧ (¬q = .none → RepW w y .whole a.1 s fun r s => Behind (WarnBy a.2 [.str (cs "unclosed transport " ++ r),cls "ResourceWarning"] [(cs "source",a.1)] w s) y fun _ s => ReadP a.1 "_pipe" w s y fun q s => MethK q "close" [] [] w s y fun _ s => y = (.ok (.none), s))
theorem urDel_iff {a w s y} : UrDel a w s y ↔ Gives (urDel a) w s y := by
  unfold UrDel urDel; exact step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => repW_iff h) fun _ _ => behind_iff (fun _ => warnBy_iff) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)
/-- The exception handler of the loop gets a new dict (:606-611, :821-826). -/
def urTold (o m : V) (e : X) : L Unit := do let l ← rd o "_loop"; let f ← rd l "call_exception_handler"; let p ← rd o "_protocol"; let d ← lift (newM 0 (.dict (V.list [V.list [st "message", m], V.list [st "exception", excObj e], V.list [st "transport", o], V.list [st "protocol", p]]))); let _ ← app f [d] []; return ()
def UrTold (o m : V) (e : X) (w : World) (s : S) (y : R Unit) : Prop := ReadP o "_loop" w s y fun l s => ReadP l "call_exception_handler" w s y fun f s => ReadP o "_protocol" w s y fun p s => NewD (.dict (V.list [V.list [st "message", m], V.list [st "exception", excObj e], V.list [st "transport", o], V.list [st "protocol", p]])) s y fun d s => Called f [d] [] w s y fun _ s => y = (.ok (()), s)
theorem urTold_iff {o m e w s y} : UrTold o m e w s y ↔ Gives (urTold o m e) w s y := by
  unfold UrTold urTold; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => newD_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure
/-- A line of the log in debug mode (:603-604, :818-819) -/
def urQuietly (o m : V) : L Unit := do let l ← rd o "_loop"; let d ← askB l "get_debug" [] []; whenL d (do let _ ← fn "logger.debug" [st "%r: %s",o,m] [(cs "exc_info",.bool true)]; return ())
def UrQuietly (o m : V) (w : World) (s : S) (y : R Unit) : Prop := ReadP o "_loop" w s y fun l s => Behind (AskB l "get_debug" [] [] w s) y fun d s => WhenL d (fun s z' => On (w.ask "logger.debug" [st "%r: %s",o,m] s [(cs "exc_info",.bool true)]) z' fun _ s => z' = (.ok (()), s)) s y
theorem urQuietly_iff {o m w s y} : UrQuietly o m w s y ↔ Gives (urQuietly o m) w s y := by
  unfold UrQuietly urQuietly; exact step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => askB_iff) fun _ _ => whenL_iff fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure
/-- `isinstance(exc, OSError) and exc.errno == errno.EIO`; EIO is 5. -/
def urHangs (e : X) : L Bool := do if e.is "OSError" = true then do let i ← fn "errno" [excObj e] []; return decide (numOf i = some 5) else return false
def UrHangs (e : X) (w : World) (s : S) (y : R Bool) : Prop := (e.is "OSError" = true → On (w.ask "errno" [excObj e] s []) y fun i s => y = (.ok (decide (numOf i = some 5)), s)) ∧ (¬(e.is "OSError" = true) → y = (.ok (false), s))
theorem urHangs_iff {e w s y} : UrHangs e w s y ↔ Gives (urHangs e) w s y := by
  unfold UrHangs urHangs; exact gives_if (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (gives_pure)
/-- _fatal_error(exc, message='Fatal error on pipe transport') (:600-612), for an exception -/
def urFatal (a : V × X × Option V) : L V := do let m := dflt a.2.2 (st "Fatal error on pipe transport"); let b ← urHangs a.2.1; if b = true then do let _ ← urQuietly a.1 m; let _ ← me a.1 "_close" [excObj a.2.1] []; return .none else do let _ ← urTold a.1 m a.2.1; let _ ← me a.1 "_close" [excObj a.2.1] []; return .none
def UrFatal (a : V × X × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ m, Arg a.2.2 (st "Fatal error on pipe transport") m → Behind (UrHangs a.2.1 w s) y fun b s => (b = true → Behind (UrQuietly a.1 m w s) y fun _ s => MethK a.1 "_close" [excObj a.2.1] [] w s y fun _ s => y = (.ok (.none), s)) ∧ (¬b = true → Behind (UrTold a.1 m a.2.1 w s) y fun _ s => MethK a.1 "_close" [excObj a.2.1] [] w s y fun _ s => y = (.ok (.none), s))
theorem urFatal_iff {a w s y} : UrFatal a w s y ↔ Gives (urFatal a) w s y := by
  unfold UrFatal urFatal; exact (one_iff fun _ => arg_iff).trans (behind_iff (fun _ => urHangs_iff) fun _ _ => gives_if (behind_iff (fun _ => urQuietly_iff) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (behind_iff (fun _ => urTold_iff) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure))
/-- _close(exc) (:614-617) -/
def urShut (a : V × V) : L V := do let _ ← sets a.1 "_closing" (.bool true); let _ ← urQuiet "_remove_reader" a.1; urLeave a.1 a.2
def UrShut (a : V × V) (w : World) (s : S) (y : R V) : Prop := Put a.1 "_closing" (.bool true) w s y fun s => Behind (UrQuiet "_remove_reader" a.1 w s) y fun _ s => UrLeave a.1 a.2 w s y
theorem urShut_iff {a w s y} : UrShut a w s y ↔ Gives (urShut a) w s y := by
  unfold UrShut urShut; exact step_iff (fun _ h => put_iff h) fun _ _ => behind_iff (fun _ => urQuiet_iff) fun _ _ => urLeave_iff
/-- The finally of _call_connection_lost() (:622-626, :840-844) -/
def urForget (o : V) (k : Names) : L V := do let q ← rd o "_pipe"; let _ ← me q "close" [] k; let _ ← sets o "_pipe" .none; let _ ← sets o "_protocol" .none; let _ ← sets o "_loop" .none; return .none
def UrForget (o : V) (k : Names) (w : World) (s : S) (y : R V) : Prop := ReadP o "_pipe" w s y fun q s => MethK q "close" [] k w s y fun _ s => Put o "_pipe" .none w s y fun s => Put o "_protocol" .none w s y fun s => Put o "_loop" .none w s y fun s => y = (.ok (.none), s)
theorem urForget_iff {o k w s y} : UrForget o k w s y ↔ Gives (urForget o k) w s y := by
  unfold UrForget urForget; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure
/-- _call_connection_lost(exc) (:619-626, :837-844) -/
def urGone (a : V × V) : L V := do match ← tryL (α := V) (do let p ← rd a.1 "_protocol"; let _ ← me p "connection_lost" [a.2] []; return .none) ["BaseException"] with | .inl e => (do let _ ← urForget a.1 (handling e); fail e) | .inr _v => (urForget a.1 [])
def UrGone (a : V × V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => ReadP a.1 "_protocol" w s z' fun p s => MethK p "connection_lost" [a.2] [] w s z' fun _ s => z' = (.ok (.none), s)) ["BaseException"] y (fun e s => Behind (UrForget a.1 (handling e) w s) y fun _ s => y = (.error e, s)) (fun _v s => UrForget a.1 [] w s y)
theorem urGone_iff {a w s y} : UrGone a w s y ↔ Gives (urGone a) w s y := by
  unfold UrGone urGone; exact caught_iff (fun _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (fun _ _ => behind_iff (fun _ => urForget_iff) fun _ _ => gives_raise) (fun _ _ => urForget_iff)
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

