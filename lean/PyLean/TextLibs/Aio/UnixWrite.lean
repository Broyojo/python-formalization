import PyLean.TextLibs.Aio.UnixRead

/-! Lib/asyncio/unix_events.py, CPython 3.15.2: _UnixWritePipeTransport (:629-844), with the laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- The text that sys.platform is; what is no text has no startswith() here. -/
def textL (v : V) : L T := match v with | .str t => return t | _ => fail badShape
def TextL (v : V) (_ : World) (s : S) (y : R T) : Prop := (∀ t, v = .str t → y = (.ok t, s)) ∧ ((∀ t, v ≠ .str t) → y = (.error badShape, s))
theorem textL_iff {v w s y} : TextL v w s y ↔ Gives (textL v) w s y := by
  unfold TextL textL
  cases v with
  | str t => exact Iff.trans ⟨fun g => g.1 t rfl, fun g => ⟨fun _ e => by cases e; exact g, fun h => absurd rfl (h t)⟩⟩ gives_pure
  | _ => exact Iff.trans ⟨fun g => g.2 fun _ e => (by cases e), fun g => ⟨fun _ e => (by cases e), fun _ => g⟩⟩ gives_raise
/-- sys.platform -/
def uwPlat (_u : Unit) : L T := do let p ← rd (cls "sys") "platform"; textL p >>= fun t => return t
def UwPlat (_u : Unit) (w : World) (s : S) (y : R T) : Prop := ReadP (cls "sys") "platform" w s y fun p s => Behind (TextL p w s) y fun t s => y = (.ok (t), s)
theorem uwPlat_iff {_u w s y} : UwPlat _u w s y ↔ Gives (uwPlat _u) w s y := by
  unfold UwPlat uwPlat; exact step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => textL_iff) fun _ _ => gives_pure
/-- The platforms on which a named FIFO tells nothing when its reading end is closed -/
def fifoMute (t : T) : Bool := t = cs "darwin" ∨ t = cs "ios" ∨ t = cs "tvos" ∨ t = cs "watchos" ∨ t = cs "sunos5"
/-- is_named_fifo_without_close_event (:667-669): the value of an `and`, tested later -/
def uwNamed (z fifo : V) : L V := do let t ← uwPlat (); if fifoMute t = true then do let b ← lift (truthM fifo); if b = true then do let n ← rd z "st_nlink"; lift (gtZ n (.int 0)) >>= fun b => return b else return fifo else return .bool false
def UwNamed (z fifo : V) (w : World) (s : S) (y : R V) : Prop := Behind (UwPlat () w s) y fun t s => (fifoMute t = true → Truth fifo w s y fun b s => (b = true → ReadP z "st_nlink" w s y fun n s => GtZ n (.int 0) w s y fun b s => y = (.ok (b), s)) ∧ (¬b = true → y = (.ok (fifo), s))) ∧ (¬(fifoMute t = true) → y = (.ok (.bool false), s))
theorem uwNamed_iff {z fifo w s y} : UwNamed z fifo w s y ↔ Gives (uwNamed z fifo) w s y := by
  unfold UwNamed uwNamed; exact behind_iff (fun _ => uwPlat_iff) fun _ _ => gives_if (step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => gtZ_iff h) fun _ _ => gives_pure) (gives_pure)) (gives_pure)
/-- Does the end of the other side show in a reader? (:670-672) -/
def uwHears (sock fifo named : V) : L Bool := do let b ← lift (truthM sock); if b = true then return true else do let b ← lift (truthM fifo); if b = true then do let t ← uwPlat (); if starts (cs "aix") t = true then return false else do let b ← lift (truthM named); return !b else return false
def UwHears (sock fifo named : V) (w : World) (s : S) (y : R Bool) : Prop := Truth sock w s y fun b s => (b = true → y = (.ok (true), s)) ∧ (¬b = true → Truth fifo w s y fun b s => (b = true → Behind (UwPlat () w s) y fun t s => (starts (cs "aix") t = true → y = (.ok (false), s)) ∧ (¬(starts (cs "aix") t = true) → Truth named w s y fun b s => y = (.ok (!b), s))) ∧ (¬b = true → y = (.ok (false), s)))
theorem uwHears_iff {sock fifo named w s y} : UwHears sock fifo named w s y ↔ Gives (uwHears sock fifo named) w s y := by
  unfold UwHears uwHears; exact step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (behind_iff (fun _ => uwPlat_iff) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => truth_iff h) fun _ _ => gives_pure)) (gives_pure))
/-- `is_char or is_fifo or is_socket` (:647) -/
def uwFits (c f q : V) : L Bool := do let b ← lift (truthM c); if b = true then return true else do let b ← lift (truthM f); if b = true then return true else lift (truthM q) >>= fun b => return b
def UwFits (c f q : V) (w : World) (s : S) (y : R Bool) : Prop := Truth c w s y fun b s => (b = true → y = (.ok (true), s)) ∧ (¬b = true → Truth f w s y fun b s => (b = true → y = (.ok (true), s)) ∧ (¬b = true → Truth q w s y fun b s => y = (.ok (b), s)))
theorem uwFits_iff {c f q w s y} : UwFits c f q w s y ↔ Gives (uwFits c f q) w s y := by
  unfold UwFits uwFits; exact step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => truth_iff h) fun _ _ => gives_pure))
/-- What is planned: connection_made(), the reader, the waiter (:655-680) -/
def uwStart (o aw z fifo sock : V) : L V := do let _ ← urBlocks o; let _ ← urBegin o; let n ← uwNamed z fifo; let b ← uwHears sock fifo n; let _ ← whenL b (do let l ← rd o "_loop"; let g ← rd l "call_soon"; let l ← rd o "_loop"; let f ← rd l "_add_reader"; let i ← rd o "_fileno"; let r ← rd o "_read_ready"; let _ ← app g [f,i,r] []; return ()); urWake o aw
def UwStart (o aw z fifo sock : V) (w : World) (s : S) (y : R V) : Prop := Behind (UrBlocks o w s) y fun _ s => Behind (UrBegin o w s) y fun _ s => Behind (UwNamed z fifo w s) y fun n s => Behind (UwHears sock fifo n w s) y fun b s => Behind (WhenL b (fun s z' => ReadP o "_loop" w s z' fun l s => ReadP l "call_soon" w s z' fun g s => ReadP o "_loop" w s z' fun l s => ReadP l "_add_reader" w s z' fun f s => ReadP o "_fileno" w s z' fun i s => ReadP o "_read_ready" w s z' fun r s => Called g [f,i,r] [] w s z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => UrWake o aw w s y
theorem uwStart_iff {o aw z fifo sock w s y} : UwStart o aw z fifo sock w s y ↔ Gives (uwStart o aw z fifo sock) w s y := by
  unfold UwStart uwStart; exact behind_iff (fun _ => urBlocks_iff) fun _ _ => behind_iff (fun _ => urBegin_iff) fun _ _ => behind_iff (fun _ => uwNamed_iff) fun _ _ => behind_iff (fun _ => uwHears_iff) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure) fun _ _ => urWake_iff
/-- __init__(loop, pipe, protocol, waiter=None, extra=None) (:632-680); super().__init__(extra, loop) is that of transports._FlowControlMixin. -/
def uwInit (a : PipeInitBy) : L V := do let aw := dflt a.waiter .none; let x := dflt a.extra .none; let _ ← flowInit (a.self, some x, some a.loop); let _ ← stExtra "pipe" a.self a.pipe; let _ ← sets a.self "_pipe" a.pipe; let i ← me a.pipe "fileno" [] []; let _ ← sets a.self "_fileno" i; let _ ← sets a.self "_protocol" a.protocol; let q ← fn "bytearray" [] []; let _ ← sets a.self "_buffer" q; let _ ← sets a.self "_conn_lost" (.int 0); let _ ← sets a.self "_closing" (.bool false); let i ← rd a.self "_fileno"; let z ← fn "os.fstat" [i] []; let m ← rd z "st_mode"; let c ← fn "stat.S_ISCHR" [m] []; let f ← fn "stat.S_ISFIFO" [m] []; let q ← fn "stat.S_ISSOCK" [m] []; let b ← uwFits c f q; if b = true then uwStart a.self aw z f q else urRefuse "Pipe transport is only for pipes, sockets and character devices" a.self
def UwInit (a : PipeInitBy) (w : World) (s : S) (y : R V) : Prop := ∀ aw, Arg a.waiter .none aw → ∀ x, Arg a.extra .none x → Behind (FlowInitAt (a.self, some x, some a.loop) w s) y fun _ s => Behind (StExtra "pipe" a.self a.pipe w s) y fun _ s => Put a.self "_pipe" a.pipe w s y fun s => MethK a.pipe "fileno" [] [] w s y fun i s => Put a.self "_fileno" i w s y fun s => Put a.self "_protocol" a.protocol w s y fun s => On (w.ask "bytearray" [] s []) y fun q s => Put a.self "_buffer" q w s y fun s => Put a.self "_conn_lost" (.int 0) w s y fun s => Put a.self "_closing" (.bool false) w s y fun s => ReadP a.self "_fileno" w s y fun i s => On (w.ask "os.fstat" [i] s []) y fun z s => ReadP z "st_mode" w s y fun m s => On (w.ask "stat.S_ISCHR" [m] s []) y fun c s => On (w.ask "stat.S_ISFIFO" [m] s []) y fun f s => On (w.ask "stat.S_ISSOCK" [m] s []) y fun q s => Behind (UwFits c f q w s) y fun b s => (b = true → UwStart a.self aw z f q w s y) ∧ (¬b = true → UrRefuse "Pipe transport is only for pipes, sockets and character devices" a.self w s y)
theorem uwInit_iff {a w s y} : UwInit a w s y ↔ Gives (uwInit a) w s y := by
  unfold UwInit uwInit; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (behind_iff (fun _ => flowInit_iff) fun _ _ => behind_iff (fun _ => stExtra_iff) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => uwFits_iff) fun _ _ => gives_if (uwStart_iff) (urRefuse_iff)))
/-- The state of the writing and the size of the buffer (:690-699) -/
def uwPolls (o p : V) : L (List V) := do let l ← urPolls 2 o p; let z ← me o "get_write_buffer_size" [] []; let z ← lift (fmtA z); return l ++ [.str (cs "bufsize=" ++ z)]
def UwPolls (o p : V) (w : World) (s : S) (y : R (List V)) : Prop := Behind (UrPolls 2 o p w s) y fun l s => MethK o "get_write_buffer_size" [] [] w s y fun z s => FmtA z w s y fun z s => y = (.ok (l ++ [.str (cs "bufsize=" ++ z)]), s)
theorem uwPolls_iff {o p w s y} : UwPolls o p w s y ↔ Gives (uwPolls o p) w s y := by
  unfold UwPolls uwPolls; exact behind_iff (fun _ => urPolls_iff) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => fmtA_iff h) fun _ _ => gives_pure
/-- The last part of the repr (:689-703) -/
def uwLive (o : V) : L (List V) := do let p ← urPicker o; let q ← rd o "_pipe"; if q = .none ∨ p = .none then urOpen o else uwPolls o p
def UwLive (o : V) (w : World) (s : S) (y : R (List V)) : Prop := Behind (UrPicker o w s) y fun p s => ReadP o "_pipe" w s y fun q s => (q = .none ∨ p = .none → UrOpen o w s y) ∧ (¬(q = .none ∨ p = .none) → UwPolls o p w s y)
theorem uwLive_iff {o w s y} : UwLive o w s y ↔ Gives (uwLive o) w s y := by
  unfold UwLive uwLive; exact behind_iff (fun _ => urPicker_iff) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (urOpen_iff) (uwPolls_iff)
/-- __repr__() (:682-704) -/
def uwRepr (o : V) : L V := do let h ← urHead o; let q ← uwLive o; let t ← joinedL (h ++ q); return .str (cs "<" ++ (t ++ cs ">"))
def UwRepr (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (UrHead o w s) y fun h s => Behind (UwLive o w s) y fun q s => Behind (JoinedL (h ++ q) w s) y fun t s => y = (.ok (.str (cs "<" ++ (t ++ cs ">"))), s)
theorem uwRepr_iff {o w s y} : UwRepr o w s y ↔ Gives (uwRepr o) w s y := by
  unfold UwRepr uwRepr; exact behind_iff (fun _ => urHead_iff) fun _ _ => behind_iff (fun _ => uwLive_iff) fun _ _ => behind_iff (fun _ => joinedL_iff) fun _ _ => gives_pure
/-- get_write_buffer_size() (:706-707) -/
def uwSize (o : V) : L V := do let q ← rd o "_buffer"; let n ← lift (lenZ q); return .int n
def UwSize (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_buffer" w s y fun q s => LenZ q w s y fun n s => y = (.ok (.int n), s)
theorem uwSize_iff {o w s y} : UwSize o w s y ↔ Gives (uwSize o) w s y := by
  unfold UwSize uwSize; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => lenZ_iff h) fun _ _ => gives_pure
/-- BrokenPipeError() -/
def brokenX : X := builtinX "BrokenPipeError" ["ConnectionError", "OSError"] []
/-- _read_ready() (:709-716) -/
def uwReady (o : V) : L V := do let _ ← urPeer o; let b ← flagL o "_buffer"; if b = true then do let _ ← me o "_close" [excObj brokenX] []; return .none else do let _ ← me o "_close" [] []; return .none
def UwReady (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (UrPeer o w s) y fun _ s => Behind (FlagL o "_buffer" w s) y fun b s => (b = true → MethK o "_close" [excObj brokenX] [] w s y fun _ s => y = (.ok (.none), s)) ∧ (¬b = true → MethK o "_close" [] [] w s y fun _ s => y = (.ok (.none), s))
theorem uwReady_iff {o w s y} : UwReady o w s y ↔ Gives (uwReady o) w s y := by
  unfold UwReady uwReady; exact behind_iff (fun _ => urPeer_iff) fun _ _ => behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)
/-- The data that is written: a bytearray goes in as a memoryview (:719-721). -/
def uwData (d : V) : L V := do let b ← askF "isinstance" [d,bytesLike] []; if b = true then do let b ← askF "isinstance" [d,cls "bytearray"] []; if b = true then fn "memoryview" [d] [] >>= fun m => return m else return d else do let r ← lift (repA d); fail (builtinX "AssertionError" [] r)
def UwData (d : V) (w : World) (s : S) (y : R V) : Prop := Behind (AskF "isinstance" [d,bytesLike] [] w s) y fun b s => (b = true → Behind (AskF "isinstance" [d,cls "bytearray"] [] w s) y fun b s => (b = true → On (w.ask "memoryview" [d] s []) y fun m s => y = (.ok (m), s)) ∧ (¬b = true → y = (.ok (d), s))) ∧ (¬b = true → RepW w y .whole d s fun r s => y = (.error (builtinX "AssertionError" [] r), s))
theorem uwData_iff {d w s y} : UwData d w s y ↔ Gives (uwData d) w s y := by
  unfold UwData uwData; exact behind_iff (fun _ => askF_iff) fun _ _ => gives_if (behind_iff (fun _ => askF_iff) fun _ _ => gives_if (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (gives_pure)) (step_iff (fun _ h => repW_iff h) fun _ _ => gives_raise)
/-- `self._conn_lost or self._closing` -/
def uwDead (o : V) : L Bool := do let l ← flagL o "_conn_lost"; if l = true then return true else flagL o "_closing" >>= fun c => return c
def UwDead (o : V) (w : World) (s : S) (y : R Bool) : Prop := Behind (FlagL o "_conn_lost" w s) y fun l s => (l = true → y = (.ok (true), s)) ∧ (¬l = true → Behind (FlagL o "_closing" w s) y fun c s => y = (.ok (c), s))
theorem uwDead_iff {o w s y} : UwDead o w s y ↔ Gives (uwDead o) w s y := by
  unfold UwDead uwDead; exact behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => flagL_iff) fun _ _ => gives_pure)
/-- A write after the end (:725-730): one that finds _conn_lost >= 5 is told in the log (constants.LOG_THRESHOLD_FOR_CONNLOST_WRITES is 5). -/
def uwLate (o : V) : L V := do let n ← rd o "_conn_lost"; let b ← lift (geM n (.int 5)); let b ← lift (truthM b); let _ ← whenL b (do let _ ← fn "logger.warning" [st "pipe closed by peer or os.write(pipe, data) raised exception."] []; return ()); let _ ← stUp o; return .none
def UwLate (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_conn_lost" w s y fun n s => GeM n (.int 5) w s y fun b s => Truth b w s y fun b s => Behind (WhenL b (fun s z' => On (w.ask "logger.warning" [st "pipe closed by peer or os.write(pipe, data) raised exception."] s []) z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => Behind (StUp o w s) y fun _ s => y = (.ok (.none), s)
theorem uwLate_iff {o w s y} : UwLate o w s y ↔ Gives (uwLate o) w s y := by
  unfold UwLate uwLate; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => geM_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) fun _ _ => behind_iff (fun _ => stUp_iff) fun _ _ => gives_pure
/-- What is not written goes to the end of the buffer (:750-751). -/
def uwKeep (o d : V) : L V := do let q ← rd o "_buffer"; let q ← lift (plusM "+=" q d); let _ ← sets o "_buffer" q; let _ ← me o "_maybe_pause_protocol" [] []; return .none
def UwKeep (o d : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_buffer" w s y fun q s => PlusAt "+=" q d w s y fun q s => Put o "_buffer" q w s y fun s => MethK o "_maybe_pause_protocol" [] [] w s y fun _ s => y = (.ok (.none), s)
theorem uwKeep_iff {o d w s y} : UwKeep o d w s y ↔ Gives (uwKeep o d) w s y := by
  unfold UwKeep uwKeep; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => plusAt_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- The rest d is written when the file is ready (:748-751). -/
def uwAsk (o d : V) : L V := do let l ← rd o "_loop"; let g ← rd l "_add_writer"; let i ← rd o "_fileno"; let r ← rd o "_write_ready"; let _ ← app g [i,r] []; uwKeep o d
def UwAsk (o d : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_loop" w s y fun l s => ReadP l "_add_writer" w s y fun g s => ReadP o "_fileno" w s y fun i s => ReadP o "_write_ready" w s y fun r s => Called g [i,r] [] w s y fun _ s => UwKeep o d w s y
theorem uwAsk_iff {o d w s y} : UwAsk o d w s y ↔ Gives (uwAsk o d) w s y := by
  unfold UwAsk uwAsk; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => uwKeep_iff
/-- `self._conn_lost += 1` while e is handled; an object is asked for its +=. -/
def uwBump (o : V) (e : X) : L Unit := do let n ← rd o "_conn_lost"; if isObj n = true then do let n ← fn "+=" [n,.int 1] (handling e); let _ ← sets o "_conn_lost" n; return () else do let n ← lift (plusM "+=" n (.int 1)); let _ ← sets o "_conn_lost" n; return ()
def UwBump (o : V) (e : X) (w : World) (s : S) (y : R Unit) : Prop := ReadP o "_conn_lost" w s y fun n s => (isObj n = true → On (w.ask "+=" [n,.int 1] s (handling e)) y fun n s => Put o "_conn_lost" n w s y fun s => y = (.ok (()), s)) ∧ (¬(isObj n = true) → PlusAt "+=" n (.int 1) w s y fun n s => Put o "_conn_lost" n w s y fun s => y = (.ok (()), s))
theorem uwBump_iff {o e w s y} : UwBump o e w s y ↔ Gives (uwBump o e) w s y := by
  unfold UwBump uwBump; exact step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure) (step_iff (fun _ h => plusAt_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure)
/-- os.write() raised e at the first try (:738-743). -/
def uwBroke (o : V) (e : X) : L V := do if exitsX e = true then fail e else do let _ ← uwBump o e; let _ ← me o "_fatal_error" [excObj e,st "Fatal write error on pipe transport"] (handling e); return .none
def UwBroke (o : V) (e : X) (w : World) (s : S) (y : R V) : Prop := (exitsX e = true → y = (.error e, s)) ∧ (¬(exitsX e = true) → Behind (UwBump o e w s) y fun _ s => MethK o "_fatal_error" [excObj e,st "Fatal write error on pipe transport"] (handling e) w s y fun _ s => y = (.ok (.none), s))
theorem uwBroke_iff {o e w s y} : UwBroke o e w s y ↔ Gives (uwBroke o e) w s y := by
  unfold UwBroke uwBroke; exact gives_if (gives_raise) (behind_iff (fun _ => uwBump_iff) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)
/-- n bytes of d are written (:744-751). -/
def uwRest (o d n : V) : L V := do let k ← lift (lenZ d); let b ← lift (eqNum n k); let b ← lift (truthM b); if b = true then return .none else do let b ← lift (gtZ n (.int 0)); let b ← lift (truthM b); if b = true then do let m ← fn "memoryview" [d] []; let d ← lift (cutM m n); uwAsk o d else uwAsk o d
def UwRest (o d n : V) (w : World) (s : S) (y : R V) : Prop := LenZ d w s y fun k s => EqNum n k w s y fun b s => Truth b w s y fun b s => (b = true → y = (.ok (.none), s)) ∧ (¬b = true → GtZ n (.int 0) w s y fun b s => Truth b w s y fun b s => (b = true → On (w.ask "memoryview" [d] s []) y fun m s => CutM m n w s y fun d s => UwAsk o d w s y) ∧ (¬b = true → UwAsk o d w s y))
theorem uwRest_iff {o d n w s y} : UwRest o d n w s y ↔ Gives (uwRest o d n) w s y := by
  unfold UwRest uwRest; exact step_iff (fun _ h => lenZ_iff h) fun _ _ => step_iff (fun _ h => eqNum_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => gtZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => cutM_iff h) fun _ _ => uwAsk_iff) (uwAsk_iff))
/-- The buffer is empty: d is written at once (:732-751). -/
def uwNow (o d : V) : L V := do match ← tryL (α := V) (do let i ← rd o "_fileno"; fn "os.write" [i,d] [] >>= fun n => return n) ["BaseException"] with | .inl e => (do if blocksX e = true then uwRest o d (.int 0) else uwBroke o e) | .inr n => (uwRest o d n)
def UwNow (o d : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => ReadP o "_fileno" w s z' fun i s => On (w.ask "os.write" [i,d] s []) z' fun n s => z' = (.ok (n), s)) ["BaseException"] y (fun e s => (blocksX e = true → UwRest o d (.int 0) w s y) ∧ (¬(blocksX e = true) → UwBroke o e w s y)) (fun n s => UwRest o d n w s y)
theorem uwNow_iff {o d w s y} : UwNow o d w s y ↔ Gives (uwNow o d) w s y := by
  unfold UwNow uwNow; exact caught_iff (fun _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (fun _ _ => gives_if (uwRest_iff) (uwBroke_iff)) (fun _ _ => uwRest_iff)
/-- write(data) (:718-751) -/
def uwWrite (a : V × V) : L V := do let d ← uwData a.2; let b ← lift (truthM d); if b = true then do let l ← uwDead a.1; if l = true then uwLate a.1 else do let b ← flagL a.1 "_buffer"; if b = true then uwKeep a.1 d else uwNow a.1 d else return .none
def UwWrite (a : V × V) (w : World) (s : S) (y : R V) : Prop := Behind (UwData a.2 w s) y fun d s => Truth d w s y fun b s => (b = true → Behind (UwDead a.1 w s) y fun l s => (l = true → UwLate a.1 w s y) ∧ (¬l = true → Behind (FlagL a.1 "_buffer" w s) y fun b s => (b = true → UwKeep a.1 d w s y) ∧ (¬b = true → UwNow a.1 d w s y))) ∧ (¬b = true → y = (.ok (.none), s))
theorem uwWrite_iff {a w s y} : UwWrite a w s y ↔ Gives (uwWrite a) w s y := by
  unfold UwWrite uwWrite; exact behind_iff (fun _ => uwData_iff) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (behind_iff (fun _ => uwDead_iff) fun _ _ => gives_if (uwLate_iff) (behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (uwKeep_iff) (uwNow_iff))) (gives_pure)
/-- `b[:n]` as an index -/
def upToOf (n : V) : V := V.list [cls "slice", .none, n, .none]
/-- `self._buffer.clear()` -/
def uwEmpty (o : V) (k : Names) : L Unit := do let q ← rd o "_buffer"; let _ ← me q "clear" [] k; return ()
def UwEmpty (o : V) (k : Names) (w : World) (s : S) (y : R Unit) : Prop := ReadP o "_buffer" w s y fun q s => MethK q "clear" [] k w s y fun _ s => y = (.ok (()), s)
theorem uwEmpty_iff {o k w s y} : UwEmpty o k w s y ↔ Gives (uwEmpty o k) w s y := by
  unfold UwEmpty uwEmpty; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- os.write() raised e while the buffer was written (:760-769). -/
def uwFailed (o : V) (e : X) : L V := do if exitsX e = true then fail e else do let _ ← uwEmpty o (handling e); let _ ← uwBump o e; let l ← rd o "_loop"; let f ← rd l "_remove_writer"; let i ← rd o "_fileno"; let _ ← app f [i] (handling e); let _ ← me o "_fatal_error" [excObj e,st "Fatal write error on pipe transport"] (handling e); return .none
def UwFailed (o : V) (e : X) (w : World) (s : S) (y : R V) : Prop := (exitsX e = true → y = (.error e, s)) ∧ (¬(exitsX e = true) → Behind (UwEmpty o (handling e) w s) y fun _ s => Behind (UwBump o e w s) y fun _ s => ReadP o "_loop" w s y fun l s => ReadP l "_remove_writer" w s y fun f s => ReadP o "_fileno" w s y fun i s => Called f [i] (handling e) w s y fun _ s => MethK o "_fatal_error" [excObj e,st "Fatal write error on pipe transport"] (handling e) w s y fun _ s => y = (.ok (.none), s))
theorem uwFailed_iff {o e w s y} : UwFailed o e w s y ↔ Gives (uwFailed o e) w s y := by
  unfold UwFailed uwFailed; exact gives_if (gives_raise) (behind_iff (fun _ => uwEmpty_iff) fun _ _ => behind_iff (fun _ => uwBump_iff) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)
/-- All of the buffer is written (:771-777). -/
def uwDone (o : V) : L V := do let _ ← uwEmpty o []; let _ ← urQuiet "_remove_writer" o; let _ ← me o "_maybe_resume_protocol" [] []; let c ← flagL o "_closing"; if c = true then do let _ ← urQuiet "_remove_reader" o; let _ ← me o "_call_connection_lost" [.none] []; return .none else return .none
def UwDone (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (UwEmpty o [] w s) y fun _ s => Behind (UrQuiet "_remove_writer" o w s) y fun _ s => MethK o "_maybe_resume_protocol" [] [] w s y fun _ s => Behind (FlagL o "_closing" w s) y fun c s => (c = true → Behind (UrQuiet "_remove_reader" o w s) y fun _ s => MethK o "_call_connection_lost" [.none] [] w s y fun _ s => y = (.ok (.none), s)) ∧ (¬c = true → y = (.ok (.none), s))
theorem uwDone_iff {o w s y} : UwDone o w s y ↔ Gives (uwDone o) w s y := by
  unfold UwDone uwDone; exact behind_iff (fun _ => uwEmpty_iff) fun _ _ => behind_iff (fun _ => urQuiet_iff) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (behind_iff (fun _ => urQuiet_iff) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (gives_pure)
/-- n bytes of the buffer are written (:770-779). -/
def uwSome (o n : V) : L V := do let q ← rd o "_buffer"; let k ← lift (lenZ q); let b ← lift (eqNum n k); let b ← lift (truthM b); if b = true then uwDone o else do let b ← lift (gtZ n (.int 0)); let b ← lift (truthM b); let _ ← whenL b (do let q ← rd o "_buffer"; let _ ← lift (itemDel q (upToOf n)); return ()); return .none
def UwSome (o n : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_buffer" w s y fun q s => LenZ q w s y fun k s => EqNum n k w s y fun b s => Truth b w s y fun b s => (b = true → UwDone o w s y) ∧ (¬b = true → GtZ n (.int 0) w s y fun b s => Truth b w s y fun b s => Behind (WhenL b (fun s z' => ReadP o "_buffer" w s z' fun q s => ItemDel q (upToOf n) w s z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => y = (.ok (.none), s))
theorem uwSome_iff {o n w s y} : UwSome o n w s y ↔ Gives (uwSome o n) w s y := by
  unfold UwSome uwSome; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => lenZ_iff h) fun _ _ => step_iff (fun _ h => eqNum_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (uwDone_iff) (step_iff (fun _ h => gtZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => itemDel_iff h) fun _ _ => gives_pure) fun _ _ => gives_pure)
/-- _write_ready() (:753-779) -/
def uwNext (o : V) : L V := do let b ← flagL o "_buffer"; if b = true then do match ← tryL (α := V) (do let i ← rd o "_fileno"; let q ← rd o "_buffer"; fn "os.write" [i,q] [] >>= fun n => return n) ["BaseException"] with | .inl e => (do if blocksX e = true then return .none else uwFailed o e) | .inr n => (uwSome o n) else fail (assertX "Data should not be empty")
def UwNext (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (FlagL o "_buffer" w s) y fun b s => (b = true → Caught (fun z' : R V => ReadP o "_fileno" w s z' fun i s => ReadP o "_buffer" w s z' fun q s => On (w.ask "os.write" [i,q] s []) z' fun n s => z' = (.ok (n), s)) ["BaseException"] y (fun e s => (blocksX e = true → y = (.ok (.none), s)) ∧ (¬(blocksX e = true) → UwFailed o e w s y)) (fun n s => UwSome o n w s y)) ∧ (¬b = true → y = (.error (assertX "Data should not be empty"), s))
theorem uwNext_iff {o w s y} : UwNext o w s y ↔ Gives (uwNext o) w s y := by
  unfold UwNext uwNext; exact behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (caught_iff (fun _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (fun _ _ => gives_if (gives_pure) (uwFailed_iff)) (fun _ _ => uwSome_iff)) (gives_raise)
/-- can_write_eof() (:781-782), a constant -/
def uwCan (_o : V) : L V := return .bool true
def UwCan (_o : V) (_ : World) (s : S) (y : R V) : Prop := y = (.ok (.bool true), s)
theorem uwCan_iff {_o w s y} : UwCan _o w s y ↔ Gives (uwCan _o) w s y := by
  unfold UwCan uwCan; exact gives_pure
/-- write_eof() (:784-791) -/
def uwEof (o : V) : L V := do let c ← flagL o "_closing"; if c = true then return .none else do let p ← flagL o "_pipe"; if p = true then do let _ ← sets o "_closing" (.bool true); let b ← flagL o "_buffer"; if b = true then return .none else do let _ ← urQuiet "_remove_reader" o; urLeave o .none else fail (assertX "")
def UwEof (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (FlagL o "_closing" w s) y fun c s => (c = true → y = (.ok (.none), s)) ∧ (¬c = true → Behind (FlagL o "_pipe" w s) y fun p s => (p = true → Put o "_closing" (.bool true) w s y fun s => Behind (FlagL o "_buffer" w s) y fun b s => (b = true → y = (.ok (.none), s)) ∧ (¬b = true → Behind (UrQuiet "_remove_reader" o w s) y fun _ s => UrLeave o .none w s y)) ∧ (¬p = true → y = (.error (assertX ""), s)))
theorem uwEof_iff {o w s y} : UwEof o w s y ↔ Gives (uwEof o) w s y := by
  unfold UwEof uwEof; exact behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (step_iff (fun _ h => put_iff h) fun _ _ => behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => urQuiet_iff) fun _ _ => urLeave_iff)) (gives_raise))
/-- close() (:802-805) -/
def uwClose (o : V) : L V := do let q ← rd o "_pipe"; if q = .none then return .none else do let c ← flagL o "_closing"; if c = true then return .none else do let _ ← me o "write_eof" [] []; return .none
def UwClose (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_pipe" w s y fun q s => (q = .none → y = (.ok (.none), s)) ∧ (¬q = .none → Behind (FlagL o "_closing" w s) y fun c s => (c = true → y = (.ok (.none), s)) ∧ (¬c = true → MethK o "write_eof" [] [] w s y fun _ s => y = (.ok (.none), s)))
theorem uwClose_iff {o w s y} : UwClose o w s y ↔ Gives (uwClose o) w s y := by
  unfold UwClose uwClose; exact step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure))
/-- abort() (:812-813) -/
def uwAbort (o : V) : L V := do let _ ← me o "_close" [.none] []; return .none
def UwAbort (o : V) (w : World) (s : S) (y : R V) : Prop := MethK o "_close" [.none] [] w s y fun _ s => y = (.ok (.none), s)
theorem uwAbort_iff {o w s y} : UwAbort o w s y ↔ Gives (uwAbort o) w s y := by
  unfold UwAbort uwAbort; exact step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- _fatal_error(exc, message='Fatal error on pipe transport') (:815-827), for an exception -/
def uwFatal (a : V × X × Option V) : L V := do let m := dflt a.2.2 (st "Fatal error on pipe transport"); if a.2.1.is "OSError" = true then do let _ ← urQuietly a.1 m; let _ ← me a.1 "_close" [excObj a.2.1] []; return .none else do let _ ← urTold a.1 m a.2.1; let _ ← me a.1 "_close" [excObj a.2.1] []; return .none
def UwFatal (a : V × X × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ m, Arg a.2.2 (st "Fatal error on pipe transport") m → (a.2.1.is "OSError" = true → Behind (UrQuietly a.1 m w s) y fun _ s => MethK a.1 "_close" [excObj a.2.1] [] w s y fun _ s => y = (.ok (.none), s)) ∧ (¬(a.2.1.is "OSError" = true) → Behind (UrTold a.1 m a.2.1 w s) y fun _ s => MethK a.1 "_close" [excObj a.2.1] [] w s y fun _ s => y = (.ok (.none), s))
theorem uwFatal_iff {a w s y} : UwFatal a w s y ↔ Gives (uwFatal a) w s y := by
  unfold UwFatal uwFatal; exact (one_iff fun _ => arg_iff).trans (gives_if (behind_iff (fun _ => urQuietly_iff) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (behind_iff (fun _ => urTold_iff) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure))
/-- _close(exc=None) (:829-835) -/
def uwShut (a : V × Option V) : L V := do let x := dflt a.2 .none; let _ ← sets a.1 "_closing" (.bool true); let b ← flagL a.1 "_buffer"; let _ ← whenL b (do let _ ← urQuiet "_remove_writer" a.1; return ()); let _ ← uwEmpty a.1 []; let _ ← urQuiet "_remove_reader" a.1; urLeave a.1 x
def UwShut (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ x, Arg a.2 .none x → Put a.1 "_closing" (.bool true) w s y fun s => Behind (FlagL a.1 "_buffer" w s) y fun b s => Behind (WhenL b (fun s z' => Behind (UrQuiet "_remove_writer" a.1 w s) z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => Behind (UwEmpty a.1 [] w s) y fun _ s => Behind (UrQuiet "_remove_reader" a.1 w s) y fun _ s => UrLeave a.1 x w s y
theorem uwShut_iff {a w s y} : UwShut a w s y ↔ Gives (uwShut a) w s y := by
  unfold UwShut uwShut; exact (one_iff fun _ => arg_iff).trans (step_iff (fun _ h => put_iff h) fun _ _ => behind_iff (fun _ => flagL_iff) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => behind_iff (fun _ => urQuiet_iff) fun _ _ => gives_pure) fun _ _ => behind_iff (fun _ => uwEmpty_iff) fun _ _ => behind_iff (fun _ => urQuiet_iff) fun _ _ => urLeave_iff)
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

