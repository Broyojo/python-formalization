import PyLean.TextLibs.Aio.TrSock

/-! Lib/asyncio/subprocess.py, CPython 3.15.2, with the laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- `' '.join(l)` -/
def joinedL (l : List V) : L T := do let t ← lift (textsM 0 l); return spaced t
def JoinedL (l : List V) (_ : World) (s : S) (y : R T) : Prop := Texts s y 0 l fun t => y = (.ok (spaced t), s)
theorem joinedL_iff {l w s y} : JoinedL l w s y ↔ Gives (joinedL l) w s y := by
  unfold JoinedL joinedL; exact step_iff (K := fun t s => y = (.ok (spaced t), s)) (fun _ h => texts_iff fun _ => h _ _) fun _ _ => gives_pure

/-! ### SubprocessStreamProtocol (:17-115) -/
/-- __init__(limit, loop) (:21-28); super().__init__(loop=loop) is that of FlowControlMixin. a is self, limit and loop. -/
def spInit (a : V × V × V) : L V := do let _ ← flowMix (a.1, some a.2.2); let _ ← sets a.1 "_limit" a.2.1; let _ ← sets a.1 "stdin" .none; let _ ← sets a.1 "stdout" .none; let _ ← sets a.1 "stderr" .none; let _ ← sets a.1 "_transport" .none; let _ ← sets a.1 "_process_exited" (.bool false); let q ← lift (newOf []); let _ ← sets a.1 "_pipe_fds" q; let l ← rd a.1 "_loop"; let f ← me l "create_future" [] []; let _ ← sets a.1 "_stdin_closed" f; return .none
def SpInit (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := Behind (FlowMixAt (a.1, some a.2.2) w s) y fun _ s => Put a.1 "_limit" a.2.1 w s y fun s => Put a.1 "stdin" .none w s y fun s => Put a.1 "stdout" .none w s y fun s => Put a.1 "stderr" .none w s y fun s => Put a.1 "_transport" .none w s y fun s => Put a.1 "_process_exited" (.bool false) w s y fun s => NewOf [] s y fun q s => Put a.1 "_pipe_fds" q w s y fun s => ReadP a.1 "_loop" w s y fun l s => MethK l "create_future" [] [] w s y fun f s => Put a.1 "_stdin_closed" f w s y fun s => y = (.ok (.none), s)
theorem spInit_iff {a w s y} : SpInit a w s y ↔ Gives (spInit a) w s y := by
  unfold SpInit spInit; exact behind_iff (fun _ => flowMix_iff) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => newOf_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure
/-- One of the three streams in the repr -/
def spShown (n : String) (o : V) (l : List V) : L (List V) := do let v ← rd o n; if v = .none then return l else do let v ← rd o n; let r ← lift (repA v); return l ++ [.str (cs (n ++ "=") ++ r)]
def SpShown (n : String) (o : V) (l : List V) (w : World) (s : S) (y : R (List V)) : Prop := ReadP o n w s y fun v s => (v = .none → y = (.ok (l), s)) ∧ (¬v = .none → ReadP o n w s y fun v s => RepW w y .whole v s fun r s => y = (.ok (l ++ [.str (cs (n ++ "=") ++ r)]), s))
theorem spShown_iff {n o l w s y} : SpShown n o l w s y ↔ Gives (spShown n o l) w s y := by
  unfold SpShown spShown; exact step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => repW_iff h) fun _ _ => gives_pure)
/-- __repr__() (:30-38) -/
def spRepr (o : V) : L V := do let c ← rd o "__class__"; let n ← rd c "__name__"; let l ← spShown "stdin" o [n]; let l ← spShown "stdout" o l; let l ← spShown "stderr" o l; let t ← joinedL l; return .str (cs "<" ++ (t ++ cs ">"))
def SpRepr (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "__class__" w s y fun c s => ReadP c "__name__" w s y fun n s => Behind (SpShown "stdin" o [n] w s) y fun l s => Behind (SpShown "stdout" o l w s) y fun l s => Behind (SpShown "stderr" o l w s) y fun l s => Behind (JoinedL l w s) y fun t s => y = (.ok (.str (cs "<" ++ (t ++ cs ">"))), s)
theorem spRepr_iff {o w s y} : SpRepr o w s y ↔ Gives (spRepr o) w s y := by
  unfold SpRepr spRepr; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => spShown_iff) fun _ _ => behind_iff (fun _ => spShown_iff) fun _ _ => behind_iff (fun _ => spShown_iff) fun _ _ => behind_iff (fun _ => joinedL_iff) fun _ _ => gives_pure
/-- A reader for the pipe k, when the transport t has one (:43-55) -/
def spReader (n : String) (k : Int) (o t : V) : L V := do let p ← me t "get_pipe_transport" [.int k] []; if p = .none then return .none else do let l ← rd o "_limit"; let u ← rd o "_loop"; let r ← fn "streams.StreamReader" [] [(cs "limit",l),(cs "loop",u)]; let _ ← sets o n r; let r ← rd o n; let _ ← me r "set_transport" [p] []; let q ← rd o "_pipe_fds"; let _ ← me q "append" [.int k] []; return .none
def SpReader (n : String) (k : Int) (o t : V) (w : World) (s : S) (y : R V) : Prop := MethK t "get_pipe_transport" [.int k] [] w s y fun p s => (p = .none → y = (.ok (.none), s)) ∧ (¬p = .none → ReadP o "_limit" w s y fun l s => ReadP o "_loop" w s y fun u s => On (w.ask "streams.StreamReader" [] s [(cs "limit",l),(cs "loop",u)]) y fun r s => Put o n r w s y fun s => ReadP o n w s y fun r s => MethK r "set_transport" [p] [] w s y fun _ s => ReadP o "_pipe_fds" w s y fun q s => MethK q "append" [.int k] [] w s y fun _ s => y = (.ok (.none), s))
theorem spReader_iff {n k o t w s y} : SpReader n k o t w s y ↔ Gives (spReader n k o t) w s y := by
  unfold SpReader spReader; exact step_iff (fun _ h => methK_iff' h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)
/-- connection_made(transport) (:40-62) -/
def spMade (a : V × V) : L V := do let _ ← sets a.1 "_transport" a.2; let _ ← spReader "stdout" 1 a.1 a.2; let _ ← spReader "stderr" 2 a.1 a.2; let p ← me a.2 "get_pipe_transport" [.int 0] []; if p = .none then return .none else do let l ← rd a.1 "_loop"; let r ← fn "streams.StreamWriter" [p] [(cs "protocol",a.1),(cs "reader",.none),(cs "loop",l)]; let _ ← sets a.1 "stdin" r; return .none
def SpMade (a : V × V) (w : World) (s : S) (y : R V) : Prop := Put a.1 "_transport" a.2 w s y fun s => Behind (SpReader "stdout" 1 a.1 a.2 w s) y fun _ s => Behind (SpReader "stderr" 2 a.1 a.2 w s) y fun _ s => MethK a.2 "get_pipe_transport" [.int 0] [] w s y fun p s => (p = .none → y = (.ok (.none), s)) ∧ (¬p = .none → ReadP a.1 "_loop" w s y fun l s => On (w.ask "streams.StreamWriter" [p] s [(cs "protocol",a.1),(cs "reader",.none),(cs "loop",l)]) y fun r s => Put a.1 "stdin" r w s y fun s => y = (.ok (.none), s))
theorem spMade_iff {a w s y} : SpMade a w s y ↔ Gives (spMade a) w s y := by
  unfold SpMade spMade; exact step_iff (fun _ h => put_iff h) fun _ _ => behind_iff (fun _ => spReader_iff) fun _ _ => behind_iff (fun _ => spReader_iff) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure)
/-- The reader of fd, or None (:65-70, 88-93) -/
def spPick (o fd : V) : L V := do let e ← lift (eqNum fd 1); let b ← lift (truthM e); if b = true then rd o "stdout" >>= fun r => return r else do let e ← lift (eqNum fd 2); let b ← lift (truthM e); if b = true then rd o "stderr" >>= fun r => return r else return .none
def SpPick (o fd : V) (w : World) (s : S) (y : R V) : Prop := EqNum fd 1 w s y fun e s => Truth e w s y fun b s => (b = true → ReadP o "stdout" w s y fun r s => y = (.ok (r), s)) ∧ (¬b = true → EqNum fd 2 w s y fun e s => Truth e w s y fun b s => (b = true → ReadP o "stderr" w s y fun r s => y = (.ok (r), s)) ∧ (¬b = true → y = (.ok (.none), s)))
theorem spPick_iff {o fd w s y} : SpPick o fd w s y ↔ Gives (spPick o fd) w s y := by
  unfold SpPick spPick; exact step_iff (fun _ h => eqNum_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure) (step_iff (fun _ h => eqNum_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure) (gives_pure))
/-- pipe_data_received(fd, data) (:64-72) -/
def spData (a : V × V × V) : L V := do let r ← spPick a.1 a.2.1; if r = .none then return .none else do let _ ← me r "feed_data" [a.2.2] []; return .none
def SpData (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := Behind (SpPick a.1 a.2.1 w s) y fun r s => (r = .none → y = (.ok (.none), s)) ∧ (¬r = .none → MethK r "feed_data" [a.2.2] [] w s y fun _ s => y = (.ok (.none), s))
theorem spData_iff {a w s y} : SpData a w s y ↔ Gives (spData a) w s y := by
  unfold SpData spData; exact behind_iff (fun _ => spPick_iff) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)
/-- stdin is lost with x (:76-87). -/
def spInLost (o x : V) : L V := do let p ← rd o "stdin"; let _ ← whenL (decide (p ≠ .none)) (do let _ ← me p "close" [] []; return ()); let _ ← me o "connection_lost" [x] []; let f ← rd o "_stdin_closed"; if x = .none then do let _ ← me f "set_result" [.none] []; return .none else do let _ ← me f "set_exception" [x] []; let f ← rd o "_stdin_closed"; let _ ← sets f "_log_traceback" (.bool false); return .none
def SpInLost (o x : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "stdin" w s y fun p s => Behind (WhenL (decide (p ≠ .none)) (fun s z' => MethK p "close" [] [] w s z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => MethK o "connection_lost" [x] [] w s y fun _ s => ReadP o "_stdin_closed" w s y fun f s => (x = .none → MethK f "set_result" [.none] [] w s y fun _ s => y = (.ok (.none), s)) ∧ (¬x = .none → MethK f "set_exception" [x] [] w s y fun _ s => ReadP o "_stdin_closed" w s y fun f s => Put f "_log_traceback" (.bool false) w s y fun s => y = (.ok (.none), s))
theorem spInLost_iff {o x w s y} : SpInLost o x w s y ↔ Gives (spInLost o x) w s y := by
  unfold SpInLost spInLost; exact step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure)
/-- pipe_connection_lost(fd, exc) (:74-102) -/
def spLost (a : V × V × V) : L V := do let e ← lift (eqNum a.2.1 0); let b ← lift (truthM e); if b = true then spInLost a.1 a.2.2 else do let r ← spPick a.1 a.2.1; let _ ← whenL (decide (r ≠ .none)) (do if a.2.2 = .none then do let _ ← me r "feed_eof" [] []; return () else do let _ ← me r "set_exception" [a.2.2] []; return ()); let q ← rd a.1 "_pipe_fds"; let c ← lift (inM a.2.1 q); let _ ← whenL c (do let q ← rd a.1 "_pipe_fds"; let _ ← me q "remove" [a.2.1] []; return ()); let _ ← me a.1 "_maybe_close_transport" [] []; return .none
def SpLost (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := EqNum a.2.1 0 w s y fun e s => Truth e w s y fun b s => (b = true → SpInLost a.1 a.2.2 w s y) ∧ (¬b = true → Behind (SpPick a.1 a.2.1 w s) y fun r s => Behind (WhenL (decide (r ≠ .none)) (fun s z' => (a.2.2 = .none → MethK r "feed_eof" [] [] w s z' fun _ s => z' = (.ok (()), s)) ∧ (¬a.2.2 = .none → MethK r "set_exception" [a.2.2] [] w s z' fun _ s => z' = (.ok (()), s))) s) y fun _ s => ReadP a.1 "_pipe_fds" w s y fun q s => InAt a.2.1 q w s y fun c s => Behind (WhenL c (fun s z' => ReadP a.1 "_pipe_fds" w s z' fun q s => MethK q "remove" [a.2.1] [] w s z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => MethK a.1 "_maybe_close_transport" [] [] w s y fun _ s => y = (.ok (.none), s))
theorem spLost_iff {a w s y} : SpLost a w s y ↔ Gives (spLost a) w s y := by
  unfold SpLost spLost; exact step_iff (fun _ h => eqNum_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (spInLost_iff) (behind_iff (fun _ => spPick_iff) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => gives_if (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => in_iff h) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)
/-- process_exited() (:104-106) -/
def spExited (o : V) : L V := do let _ ← sets o "_process_exited" (.bool true); let _ ← me o "_maybe_close_transport" [] []; return .none
def SpExited (o : V) (w : World) (s : S) (y : R V) : Prop := Put o "_process_exited" (.bool true) w s y fun s => MethK o "_maybe_close_transport" [] [] w s y fun _ s => y = (.ok (.none), s)
theorem spExited_iff {o w s y} : SpExited o w s y ↔ Gives (spExited o) w s y := by
  unfold SpExited spExited; exact step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- _maybe_close_transport() (:108-111) -/
def spMaybe (o : V) : L V := do let q ← rd o "_pipe_fds"; let n ← lift (lenZ q); if n = 0 then do let b ← flagL o "_process_exited"; if b = true then do let t ← rd o "_transport"; let _ ← me t "close" [] []; let _ ← sets o "_transport" .none; return .none else return .none else return .none
def SpMaybe (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_pipe_fds" w s y fun q s => LenZ q w s y fun n s => (n = 0 → Behind (FlagL o "_process_exited" w s) y fun b s => (b = true → ReadP o "_transport" w s y fun t s => MethK t "close" [] [] w s y fun _ s => Put o "_transport" .none w s y fun s => y = (.ok (.none), s)) ∧ (¬b = true → y = (.ok (.none), s))) ∧ (¬n = 0 → y = (.ok (.none), s))
theorem spMaybe_iff {o w s y} : SpMaybe o w s y ↔ Gives (spMaybe o) w s y := by
  unfold SpMaybe spMaybe; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => lenZ_iff h) fun _ _ => gives_if (behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure) (gives_pure)) (gives_pure)
/-- _get_close_waiter(stream) (:113-115) -/
def spWaiter (a : V × V) : L V := do let i ← rd a.1 "stdin"; if a.2 = i then rd a.1 "_stdin_closed" >>= fun f => return f else return .none
def SpWaiter (a : V × V) (w : World) (s : S) (y : R V) : Prop := ReadP a.1 "stdin" w s y fun i s => (a.2 = i → ReadP a.1 "_stdin_closed" w s y fun f s => y = (.ok (f), s)) ∧ (¬a.2 = i → y = (.ok (.none), s))
theorem spWaiter_iff {a w s y} : SpWaiter a w s y ↔ Gives (spWaiter a) w s y := by
  unfold SpWaiter spWaiter; exact step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure) (gives_pure)

/-! ### Process (:118-203) -/
/-- __init__(transport, protocol, loop) (:119-126) -/
def prInit (a : V × V × V × V) : L V := do let _ ← sets a.1 "_transport" a.2.1; let _ ← sets a.1 "_protocol" a.2.2.1; let _ ← sets a.1 "_loop" a.2.2.2; let v ← rd a.2.2.1 "stdin"; let _ ← sets a.1 "stdin" v; let v ← rd a.2.2.1 "stdout"; let _ ← sets a.1 "stdout" v; let v ← rd a.2.2.1 "stderr"; let _ ← sets a.1 "stderr" v; let i ← me a.2.1 "get_pid" [] []; let _ ← sets a.1 "pid" i; return .none
def PrInit (a : V × V × V × V) (w : World) (s : S) (y : R V) : Prop := Put a.1 "_transport" a.2.1 w s y fun s => Put a.1 "_protocol" a.2.2.1 w s y fun s => Put a.1 "_loop" a.2.2.2 w s y fun s => ReadP a.2.2.1 "stdin" w s y fun v s => Put a.1 "stdin" v w s y fun s => ReadP a.2.2.1 "stdout" w s y fun v s => Put a.1 "stdout" v w s y fun s => ReadP a.2.2.1 "stderr" w s y fun v s => Put a.1 "stderr" v w s y fun s => MethK a.2.1 "get_pid" [] [] w s y fun i s => Put a.1 "pid" i w s y fun s => y = (.ok (.none), s)
theorem prInit_iff {a w s y} : PrInit a w s y ↔ Gives (prInit a) w s y := by
  unfold PrInit prInit; exact step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure
/-- __repr__() (:128-129) -/
def prRepr (o : V) : L V := do let c ← rd o "__class__"; let n ← rd c "__name__"; let n ← lift (fmtA n); let i ← rd o "pid"; let i ← lift (fmtA i); return .str (cs "<" ++ (n ++ (cs " " ++ (i ++ cs ">"))))
def PrRepr (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "__class__" w s y fun c s => ReadP c "__name__" w s y fun n s => FmtA n w s y fun n s => ReadP o "pid" w s y fun i s => FmtA i w s y fun i s => y = (.ok (.str (cs "<" ++ (n ++ (cs " " ++ (i ++ cs ">"))))), s)
theorem prRepr_iff {o w s y} : PrRepr o w s y ↔ Gives (prRepr o) w s y := by
  unfold PrRepr prRepr; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => fmtA_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => fmtA_iff h) fun _ _ => gives_pure
/-- returncode (:131-133) -/
def prCode (o : V) : L V := do let t ← rd o "_transport"; me t "get_returncode" [] [] >>= fun v => return v
def PrCode (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_transport" w s y fun t s => MethK t "get_returncode" [] [] w s y fun v s => y = (.ok (v), s)
theorem prCode_iff {o w s y} : PrCode o w s y ↔ Gives (prCode o) w s y := by
  unfold PrCode prCode; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- wait() (:135-137) -/
def prWait (o : V) : L V := do let t ← rd o "_transport"; let c ← me t "_wait" [] []; awaitL c >>= fun v => return v
def PrWait (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_transport" w s y fun t s => MethK t "_wait" [] [] w s y fun c s => Awaited c w s y fun v s => y = (.ok (v), s)
theorem prWait_iff {o w s y} : PrWait o w s y ↔ Gives (prWait o) w s y := by
  unfold PrWait prWait; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => awaited_iff fun _ _ => gives_pure
/-- send_signal(signal) (:139-140) -/
def prSignal (a : V × V) : L V := do let t ← rd a.1 "_transport"; let _ ← me t "send_signal" [a.2] []; return .none
def PrSignal (a : V × V) (w : World) (s : S) (y : R V) : Prop := ReadP a.1 "_transport" w s y fun t s => MethK t "send_signal" [a.2] [] w s y fun _ s => y = (.ok (.none), s)
theorem prSignal_iff {a w s y} : PrSignal a w s y ↔ Gives (prSignal a) w s y := by
  unfold PrSignal prSignal; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- terminate() (:142-143) -/
def prTerm (o : V) : L V := do let t ← rd o "_transport"; let _ ← me t "terminate" [] []; return .none
def PrTerm (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_transport" w s y fun t s => MethK t "terminate" [] [] w s y fun _ s => y = (.ok (.none), s)
theorem prTerm_iff {o w s y} : PrTerm o w s y ↔ Gives (prTerm o) w s y := by
  unfold PrTerm prTerm; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- kill() (:145-146) -/
def prKill (o : V) : L V := do let t ← rd o "_transport"; let _ ← me t "kill" [] []; return .none
def PrKill (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_transport" w s y fun t s => MethK t "kill" [] [] w s y fun _ s => y = (.ok (.none), s)
theorem prKill_iff {o w s y} : PrKill o w s y ↔ Gives (prKill o) w s y := by
  unfold PrKill prKill; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- stdin is closed (:164-166); d is what get_debug() gave. -/
def prShut (o d : V) : L V := do let b ← lift (truthM d); let _ ← whenL b (do let _ ← fn "logger.debug" [st "%r communicate: close stdin",o] []; return ()); let i ← rd o "stdin"; let _ ← me i "close" [] []; return .none
def PrShut (o d : V) (w : World) (s : S) (y : R V) : Prop := Truth d w s y fun b s => Behind (WhenL b (fun s z' => On (w.ask "logger.debug" [st "%r communicate: close stdin",o] s []) z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => ReadP o "stdin" w s y fun i s => MethK i "close" [] [] w s y fun _ s => y = (.ok (.none), s)
theorem prShut_iff {o d w s y} : PrShut o d w s y ↔ Gives (prShut o d) w s y := by
  unfold PrShut prShut; exact step_iff (fun _ h => truth_iff h) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- The input x is written (:152-155). -/
def prPut (o x d : V) : L Unit := do let i ← rd o "stdin"; let _ ← me i "write" [x] []; let b ← lift (truthM d); whenL b (do let n ← lift (lenZ x); let _ ← fn "logger.debug" [st "%r communicate: feed stdin (%s bytes)",o,.int n] []; return ())
def PrPut (o x d : V) (w : World) (s : S) (y : R Unit) : Prop := ReadP o "stdin" w s y fun i s => MethK i "write" [x] [] w s y fun _ s => Truth d w s y fun b s => WhenL b (fun s z' => LenZ x w s z' fun n s => On (w.ask "logger.debug" [st "%r communicate: feed stdin (%s bytes)",o,.int n] s []) z' fun _ s => z' = (.ok (()), s)) s y
theorem prPut_iff {o x d w s y} : PrPut o x d w s y ↔ Gives (prPut o x d) w s y := by
  unfold PrPut prPut; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => whenL_iff fun _ _ => step_iff (fun _ h => lenZ_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure
/-- _feed_stdin(input) (:148-166) -/
def prFeed (a : V × V) : L V := do let l ← rd a.1 "_loop"; let d ← me l "get_debug" [] []; match ← tryL (α := V) (do let _ ← whenL (decide (a.2 ≠ .none)) (do let _ ← prPut a.1 a.2 d; return ()); let i ← rd a.1 "stdin"; let c ← me i "drain" [] []; let _ ← awaitL c; return .none) ["BrokenPipeError", "ConnectionResetError"] with | .inl e => (do let b ← lift (truthM d); let _ ← whenL b (do let _ ← fn "logger.debug" [st "%r communicate: stdin got %r",a.1,excObj e] (handling e); return ()); prShut a.1 d) | .inr _v => (prShut a.1 d)
def PrFeed (a : V × V) (w : World) (s : S) (y : R V) : Prop := ReadP a.1 "_loop" w s y fun l s => MethK l "get_debug" [] [] w s y fun d s => Caught (fun z' : R V => Behind (WhenL (decide (a.2 ≠ .none)) (fun s z' => Behind (PrPut a.1 a.2 d w s) z' fun _ s => z' = (.ok (()), s)) s) z' fun _ s => ReadP a.1 "stdin" w s z' fun i s => MethK i "drain" [] [] w s z' fun c s => Awaited c w s z' fun _ s => z' = (.ok (.none), s)) ["BrokenPipeError", "ConnectionResetError"] y (fun e s => Truth d w s y fun b s => Behind (WhenL b (fun s z' => On (w.ask "logger.debug" [st "%r communicate: stdin got %r",a.1,excObj e] s (handling e)) z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => PrShut a.1 d w s y) (fun _v s => PrShut a.1 d w s y)
theorem prFeed_iff {a w s y} : PrFeed a w s y ↔ Gives (prFeed a) w s y := by
  unfold PrFeed prFeed; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => caught_iff (fun _ => behind_iff (fun _ => whenL_iff fun _ _ => behind_iff (fun _ => prPut_iff) fun _ _ => gives_pure) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => awaited_iff fun _ _ => gives_pure) (fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) fun _ _ => prShut_iff) (fun _ _ => prShut_iff)
/-- _noop() (:168-169) -/
def prNoop (_o : V) : L V := return .none
def PrNoop (_o : V) (_ : World) (s : S) (y : R V) : Prop := y = (.ok (.none), s)
theorem prNoop_iff {_o w s y} : PrNoop _o w s y ↔ Gives (prNoop _o) w s y := by
  unfold PrNoop prNoop; exact gives_pure
/-- A line of the log in debug mode, with the name of the stream (:178-180, 182-184) -/
def prSay (t : String) (o fd : V) : L Unit := do let l ← rd o "_loop"; let d ← askB l "get_debug" [] []; whenL d (do let e ← lift (eqNum fd 1); let b ← lift (truthM e); let _ ← fn "logger.debug" [st t,o,st (if b = true then "stdout" else "stderr")] []; return ())
def PrSay (t : String) (o fd : V) (w : World) (s : S) (y : R Unit) : Prop := ReadP o "_loop" w s y fun l s => Behind (AskB l "get_debug" [] [] w s) y fun d s => WhenL d (fun s z' => EqNum fd 1 w s z' fun e s => Truth e w s z' fun b s => On (w.ask "logger.debug" [st t,o,st (if b = true then "stdout" else "stderr")] s []) z' fun _ s => z' = (.ok (()), s)) s y
theorem prSay_iff {t o fd w s y} : PrSay t o fd w s y ↔ Gives (prSay t o fd) w s y := by
  unfold PrSay prSay; exact step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => askB_iff) fun _ _ => whenL_iff fun _ _ => step_iff (fun _ h => eqNum_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure
/-- The stream of fd (:173-177) -/
def prStream (o fd : V) : L V := do let e ← lift (eqNum fd 2); let b ← lift (truthM e); if b = true then rd o "stderr" >>= fun r => return r else do let e ← lift (eqNum fd 1); let b ← lift (truthM e); if b = true then rd o "stdout" >>= fun r => return r else fail (assertX "")
def PrStream (o fd : V) (w : World) (s : S) (y : R V) : Prop := EqNum fd 2 w s y fun e s => Truth e w s y fun b s => (b = true → ReadP o "stderr" w s y fun r s => y = (.ok (r), s)) ∧ (¬b = true → EqNum fd 1 w s y fun e s => Truth e w s y fun b s => (b = true → ReadP o "stdout" w s y fun r s => y = (.ok (r), s)) ∧ (¬b = true → y = (.error (assertX ""), s)))
theorem prStream_iff {o fd w s y} : PrStream o fd w s y ↔ Gives (prStream o fd) w s y := by
  unfold PrStream prStream; exact step_iff (fun _ h => eqNum_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure) (step_iff (fun _ h => eqNum_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure) (gives_raise))
/-- _read_stream(fd) (:171-186) -/
def prRead (a : V × V) : L V := do let t ← rd a.1 "_transport"; let t ← me t "get_pipe_transport" [a.2] []; let r ← prStream a.1 a.2; let _ ← prSay "%r communicate: read %s" a.1 a.2; let c ← me r "read" [] []; let v ← awaitL c; let _ ← prSay "%r communicate: close %s" a.1 a.2; let _ ← me t "close" [] []; return v
def PrRead (a : V × V) (w : World) (s : S) (y : R V) : Prop := ReadP a.1 "_transport" w s y fun t s => MethK t "get_pipe_transport" [a.2] [] w s y fun t s => Behind (PrStream a.1 a.2 w s) y fun r s => Behind (PrSay "%r communicate: read %s" a.1 a.2 w s) y fun _ s => MethK r "read" [] [] w s y fun c s => Awaited c w s y fun v s => Behind (PrSay "%r communicate: close %s" a.1 a.2 w s) y fun _ s => MethK t "close" [] [] w s y fun _ s => y = (.ok (v), s)
theorem prRead_iff {a w s y} : PrRead a w s y ↔ Gives (prRead a) w s y := by
  unfold PrRead prRead; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => behind_iff (fun _ => prStream_iff) fun _ _ => behind_iff (fun _ => prSay_iff) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => awaited_iff fun _ _ => behind_iff (fun _ => prSay_iff) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- `self.m(*l)` when there is self.n, else `self._noop()` (:189-200) -/
def prPart (n m : String) (l : List V) (o : V) : L V := do let v ← rd o n; if v = .none then me o "_noop" [] [] >>= fun c => return c else me o m l [] >>= fun c => return c
def PrPart (n m : String) (l : List V) (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o n w s y fun v s => (v = .none → MethK o "_noop" [] [] w s y fun c s => y = (.ok (c), s)) ∧ (¬v = .none → MethK o m l [] w s y fun c s => y = (.ok (c), s))
theorem prPart_iff {n m l o w s y} : PrPart n m l o w s y ↔ Gives (prPart n m l o) w s y := by
  unfold PrPart prPart; exact step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)
/-- communicate(input=None) (:188-203) -/
def prComm (a : V × Option V) : L V := do let x := dflt a.2 .none; let i ← prPart "stdin" "_feed_stdin" [x] a.1; let u ← prPart "stdout" "_read_stream" [.int 1] a.1; let e ← prPart "stderr" "_read_stream" [.int 2] a.1; let g ← fn "tasks.gather" [i,u,e] []; let r ← awaitL g; let r ← lift (unpackS 3 r); let c ← me a.1 "wait" [] []; let _ ← awaitL c; return V.list [nthV r 1, nthV r 2]
def PrComm (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ x, Arg a.2 .none x → Behind (PrPart "stdin" "_feed_stdin" [x] a.1 w s) y fun i s => Behind (PrPart "stdout" "_read_stream" [.int 1] a.1 w s) y fun u s => Behind (PrPart "stderr" "_read_stream" [.int 2] a.1 w s) y fun e s => On (w.ask "tasks.gather" [i,u,e] s []) y fun g s => Awaited g w s y fun r s => UnpackS 3 r w s y fun r s => MethK a.1 "wait" [] [] w s y fun c s => Awaited c w s y fun _ s => y = (.ok (V.list [nthV r 1, nthV r 2]), s)
theorem prComm_iff {a w s y} : PrComm a w s y ↔ Gives (prComm a) w s y := by
  unfold PrComm prComm; exact (one_iff fun _ => arg_iff).trans (behind_iff (fun _ => prPart_iff) fun _ _ => behind_iff (fun _ => prPart_iff) fun _ _ => behind_iff (fun _ => prPart_iff) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => awaited_iff fun _ _ => step_iff (fun _ h => unpackS_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => awaited_iff fun _ _ => gives_pure)

/-! ### create_subprocess_shell() and create_subprocess_exec() (:206-229) -/
/-- The function without arguments that makes the protocol; it holds on to limit and loop. -/
def spFactory (l o : V) : V := V.list [cls "<lambda>", l, o]
/-- What a call of it does (:209-210, 222-223); a is limit and loop. -/
def spMake (a : V × V) : L V := fn "SubprocessStreamProtocol" [] [(cs "limit",a.1),(cs "loop",a.2)] >>= fun p => return p
def SpMake (a : V × V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "SubprocessStreamProtocol" [] s [(cs "limit",a.1),(cs "loop",a.2)]) y fun p s => y = (.ok (p), s)
theorem spMake_iff {a w s y} : SpMake a w s y ↔ Gives (spMake a) w s y := by
  unfold SpMake spMake; exact step_iff (fun _ h => on_iff h) fun _ _ => gives_pure
/-- cmd, or program and *args; the keywords with a default, and **kwds -/
structure ChildBy where
  cmd : List V
  stdin : Option V
  stdout : Option V
  stderr : Option V
  limit : Option V
  kw : Names
/-- create_subprocess_shell(cmd, stdin=None, stdout=None, stderr=None, limit=65536, **kwds) and create_subprocess_exec(program, *args, stdin=None, stdout=None, stderr=None, limit=65536, **kwds); m is the method of the loop that is called. -/
def spChild (m : String) (a : ChildBy) : L V := do let i := dflt a.stdin .none; let u := dflt a.stdout .none; let e := dflt a.stderr .none; let n := dflt a.limit (.int 65536); let l ← fn "events.get_running_loop" [] []; let c ← me l m (spFactory n l::a.cmd) ((cs "stdin",i)::(cs "stdout",u)::(cs "stderr",e)::a.kw); let r ← awaitL c; let r ← lift (unpackS 2 r); fn "Process" [nthV r 0,nthV r 1,l] [] >>= fun p => return p
def SpChild (m : String) (a : ChildBy) (w : World) (s : S) (y : R V) : Prop := ∀ i, Arg a.stdin .none i → ∀ u, Arg a.stdout .none u → ∀ e, Arg a.stderr .none e → ∀ n, Arg a.limit (.int 65536) n → On (w.ask "events.get_running_loop" [] s []) y fun l s => MethK l m (spFactory n l::a.cmd) ((cs "stdin",i)::(cs "stdout",u)::(cs "stderr",e)::a.kw) w s y fun c s => Awaited c w s y fun r s => UnpackS 2 r w s y fun r s => On (w.ask "Process" [nthV r 0,nthV r 1,l] s []) y fun p s => y = (.ok (p), s)
theorem spChild_iff {m a w s y} : SpChild m a w s y ↔ Gives (spChild m a) w s y := by
  unfold SpChild spChild; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => awaited_iff fun _ _ => step_iff (fun _ h => unpackS_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure))))
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

