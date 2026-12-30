import PyLean.TextLibs.Rd.Base

/-! Lib/multiprocessing/resource_sharer.py:47-150, CPython 3.15.2: DupFd and _ResourceSharer over the outside: os, the connections, the threads, signal, util and self -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Rd

open PyLean PyLean.CoreLibs.Cli Cn Ct Rs
open PyLean.TextLibs.Bd (T)
open PyLean.Binary64 (F64)

/-- DupFd.__init__ (:47-53); a is self and fd. The two functions that it makes are known by their names and the new descriptor that they hold. -/
def dupInit (a : V × V) : L V := do let n ← fn "os.dup" [a.2] []; let i ← me (cls "_resource_sharer") "register" [V.list [cls "DupFd.send", n], V.list [cls "DupFd.close", n]] []; let _ ← sets a.1 "_id" i; return V.none
def DupInitAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "os.dup" [a.2] s []) y fun n s => MethK (cls "_resource_sharer") "register" [V.list [cls "DupFd.send", n], V.list [cls "DupFd.close", n]] [] w s y fun i s => Put a.1 "_id" i w s y fun s => y = (.ok V.none, s)
theorem dupInit_iff {a w s y} : DupInitAt a w s y ↔ Gives (dupInit a) w s y := by unfold DupInitAt dupInit; cz

/-- What a call send(conn, pid) of the function of DupFd does (:49-50); a is its new descriptor, conn and pid. -/
def dupSend (a : V × V × V) : L V := do let _ ← fn "reduction.send_handle" [a.2.1, a.1, a.2.2] []; return V.none
def DupSendAt (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "reduction.send_handle" [a.2.1, a.1, a.2.2] s []) y fun _ s => y = (.ok V.none, s)
theorem dupSend_iff {a w s y} : DupSendAt a w s y ↔ Gives (dupSend a) w s y := by unfold DupSendAt dupSend; cz

/-- What a call close() of the function of DupFd does (:51-52); n is its new descriptor. -/
def dupClose (n : V) : L V := do let _ ← fn "os.close" [n] []; return V.none
def DupCloseAt (n : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "os.close" [n] s []) y fun _ s => y = (.ok V.none, s)
theorem dupClose_iff {n w s y} : DupCloseAt n w s y ↔ Gives (dupClose n) w s y := by unfold DupCloseAt dupClose; cz

/-- DupFd.detach (:55-58) -/
def dupDetach (o : V) : L V := do let g ← rd (cls "_resource_sharer") "get_connection"; let i ← rd o "_id"; let c ← app g [i] []; withA c (fun x => do let v ← fn "reduction.recv_handle" [x] []; return v)
def DupDetachAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP (cls "_resource_sharer") "get_connection" w s y fun g s => ReadP o "_id" w s y fun i s => Called g [i] [] w s y fun c s => WithA c (fun x s (z0 : R V) => On (w.ask "reduction.recv_handle" [x] s []) z0 fun v s => z0 = (.ok v, s)) w s y
theorem dupDetach_iff {o w s y} : DupDetachAt o w s y ↔ Gives (dupDetach o) w s y := by unfold DupDetachAt dupDetach; cz

/-- _ResourceSharer.__init__ (:63-70) -/
def sharerInit (o : V) : L V := do let _ ← sets o "_key" (.int 0); let d ← lift (newM 0 (V.dict .nil)); let _ ← sets o "_cache" d; let l ← fn "threading.Lock" [] []; let _ ← sets o "_lock" l; let _ ← sets o "_listener" .none; let _ ← sets o "_address" .none; let _ ← sets o "_thread" .none; let _ ← fn "util.register_after_fork" [o, cls "_ResourceSharer._afterfork"] []; return V.none
def SharerInitAt (o : V) (w : World) (s : S) (y : R V) : Prop := Put o "_key" (.int 0) w s y fun s => NewIs (V.dict .nil) s y fun d s => Put o "_cache" d w s y fun s => On (w.ask "threading.Lock" [] s []) y fun l s => Put o "_lock" l w s y fun s => Put o "_listener" .none w s y fun s => Put o "_address" .none w s y fun s => Put o "_thread" .none w s y fun s => On (w.ask "util.register_after_fork" [o, cls "_ResourceSharer._afterfork"] s []) y fun _ s => y = (.ok V.none, s)
theorem sharerInit_iff {o w s y} : SharerInitAt o w s y ↔ Gives (sharerInit o) w s y := by unfold SharerInitAt sharerInit; cz

/-- _start() when there is no address (:75-76) -/
def addrStart (a : V × V) : L Unit := do if a.2 = V.none then do let _ ← me a.1 "_start" [] []; return () else return ()
def AddrStartAt (a : V × V) (w : World) (s : S) (y : R Unit) : Prop := (a.2 = V.none → MethK a.1 "_start" [] [] w s y fun _ s => y = (.ok (), s)) ∧ (¬(a.2 = V.none) → y = (.ok (), s))
theorem addrStart_iff {a w s y} : AddrStartAt a w s y ↔ Gives (addrStart a) w s y := by unfold AddrStartAt addrStart; cz

/-- _ResourceSharer.register (:72-79); a is self, send and close. -/
def sharerRegister (a : V × V × V) : L V := do let o := a.1; let l ← rd o "_lock"; withA l (fun _ => do let d ← rd o "_address"; let _ ← addrStart (o, d); let k ← rd o "_key"; let k ← lift (plusM "+=" k (.int 1)); let _ ← sets o "_key" k; let c ← rd o "_cache"; let k ← rd o "_key"; let _ ← lift (itemSet c k (V.list [a.2.1, a.2.2])); let d ← rd o "_address"; let k ← rd o "_key"; return (V.list [d, k]))
def SharerRegisterAt (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := let o := a.1; ReadP o "_lock" w s y fun l s => WithA l (fun _ s (z1 : R V) => ReadP o "_address" w s z1 fun d s => Behind (AddrStartAt (o, d) w s) z1 fun _ s => ReadP o "_key" w s z1 fun k s => PlusAt "+=" k (.int 1) w s z1 fun k s => Put o "_key" k w s z1 fun s => ReadP o "_cache" w s z1 fun c s => ReadP o "_key" w s z1 fun k s => ItemSet c k (V.list [a.2.1, a.2.2]) w s z1 fun s => ReadP o "_address" w s z1 fun d s => ReadP o "_key" w s z1 fun k s => z1 = (.ok (V.list [d, k]), s)) w s y
theorem sharerRegister_iff {a w s y} : SharerRegisterAt a w s y ↔ Gives (sharerRegister a) w s y := by unfold SharerRegisterAt sharerRegister; repeat' (first | cz1 | exact addrStart_iff | refine behind_iff (fun _ => addrStart_iff) fun _ _ => ?_)

/-- _ResourceSharer.get_connection (:82-88), a static method; i is the pair that register() gave. -/
def getConnection (i : V) : L V := do let q ← unpackL 2 i; let p ← fn "process.current_process" [] []; let k ← rd p "authkey"; let c ← fn "Client" [q.getD 0 .none] [(cs "authkey", k)]; let f ← rd c "send"; let p ← fn "os.getpid" [] []; let _ ← app f [V.list [q.getD 1 .none, p]] []; return c
def GetConnectionAt (i : V) (w : World) (s : S) (y : R V) : Prop := Unpacks 2 i w s y fun q s => On (w.ask "process.current_process" [] s []) y fun p s => ReadP p "authkey" w s y fun k s => On (w.ask "Client" [q.getD 0 .none] s [(cs "authkey", k)]) y fun c s => ReadP c "send" w s y fun f s => On (w.ask "os.getpid" [] s []) y fun p s => Called f [V.list [q.getD 1 .none, p]] [] w s y fun _ s => y = (.ok c, s)
theorem getConnection_iff {i w s y} : GetConnectionAt i w s y ↔ Gives (getConnection i) w s y := by unfold GetConnectionAt getConnection; cz

/-- The functions `close` of the cache are called, and then it is cleared (:107-109, :112-114). -/
def closeAll (o : V) : L Unit := do let c ← rd o "_cache"; let l ← me c "items" [] []; let u ← forL l () (fun _ x => do let p ← unpackL 2 x; let q ← unpackL 2 (p.getD 1 .none); let _ ← app (q.getD 1 .none) [] []; return ()); let c ← rd o "_cache"; let _ ← me c "clear" [] []; return ()
def CloseAllAt (o : V) (w : World) (s : S) (y : R Unit) : Prop := ReadP o "_cache" w s y fun c s => MethK c "items" [] [] w s y fun l s => For l () (fun _ x s (z2 : R Unit) => Unpacks 2 x w s z2 fun p s => Unpacks 2 (p.getD 1 .none) w s z2 fun q s => Called (q.getD 1 .none) [] [] w s z2 fun _ s => z2 = (.ok (), s)) w s y fun u s => ReadP o "_cache" w s y fun c s => MethK c "clear" [] [] w s y fun _ s => y = (.ok (), s)
theorem closeAll_iff {o w s y} : CloseAllAt o w s y ↔ Gives (closeAll o) w s y := by unfold CloseAllAt closeAll; cz

/-- A thread that is still alive is warned about (:100-102). -/
def warnAlive (b : V) : L Unit := do if (← is b) = true then do let _ ← fn "util.sub_warning" [st "_ResourceSharer thread did not stop when asked"] []; return () else return ()
def WarnAliveAt (b : V) (w : World) (s : S) (y : R Unit) : Prop := Truth b w s y fun b3 s => (b3 = true → On (w.ask "util.sub_warning" [st "_ResourceSharer thread did not stop when asked"] s []) y fun _ s => y = (.ok (), s)) ∧ (¬b3 = true → y = (.ok (), s))
theorem warnAlive_iff {b w s y} : WarnAliveAt b w s y ↔ Gives (warnAlive b) w s y := by unfold WarnAliveAt warnAlive; cz

/-- _ResourceSharer.stop (:90-109); a is self and timeout. -/
def sharerStop (a : V × Option V) : L V := do let t := dflt a.2 .none; let o := a.1; let l ← rd o "_lock"; withA l (fun _ => do let d ← rd o "_address"; if d = V.none then return V.none else do let d ← rd o "_address"; let p ← fn "process.current_process" [] []; let k ← rd p "authkey"; let c ← fn "Client" [d] [(cs "authkey", k)]; let _ ← me c "send" [.none] []; let _ ← me c "close" [] []; let h ← rd o "_thread"; let _ ← me h "join" [t] []; let h ← rd o "_thread"; let b ← me h "is_alive" [] []; let _ ← warnAlive b; let h ← rd o "_listener"; let _ ← me h "close" [] []; let _ ← sets o "_thread" .none; let _ ← sets o "_address" .none; let _ ← sets o "_listener" .none; let _ ← closeAll o; return V.none)
def SharerStopAt (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ t, Arg a.2 .none t → let o := a.1; ReadP o "_lock" w s y fun l s => WithA l (fun _ s (z4 : R V) => ReadP o "_address" w s z4 fun d s => (d = V.none → z4 = (.ok V.none, s)) ∧ (¬(d = V.none) → ReadP o "_address" w s z4 fun d s => On (w.ask "process.current_process" [] s []) z4 fun p s => ReadP p "authkey" w s z4 fun k s => On (w.ask "Client" [d] s [(cs "authkey", k)]) z4 fun c s => MethK c "send" [.none] [] w s z4 fun _ s => MethK c "close" [] [] w s z4 fun _ s => ReadP o "_thread" w s z4 fun h s => MethK h "join" [t] [] w s z4 fun _ s => ReadP o "_thread" w s z4 fun h s => MethK h "is_alive" [] [] w s z4 fun b s => Behind (WarnAliveAt b w s) z4 fun _ s => ReadP o "_listener" w s z4 fun h s => MethK h "close" [] [] w s z4 fun _ s => Put o "_thread" .none w s z4 fun s => Put o "_address" .none w s z4 fun s => Put o "_listener" .none w s z4 fun s => Behind (CloseAllAt o w s) z4 fun _ s => z4 = (.ok V.none, s))) w s y
theorem sharerStop_iff {a w s y} : SharerStopAt a w s y ↔ Gives (sharerStop a) w s y := by unfold SharerStopAt sharerStop; rw [one_iff fun _ => arg_iff]; repeat' (first | cz1 | exact warnAlive_iff | exact closeAll_iff | refine behind_iff (fun _ => warnAlive_iff) fun _ _ => ?_ | refine behind_iff (fun _ => closeAll_iff) fun _ _ => ?_)

/-- The listener is closed when there is one (:116-117). -/
def endListener (a : V × V) : L Unit := do if a.2 = V.none then return () else do let h ← rd a.1 "_listener"; let _ ← me h "close" [] []; return ()
def EndListenerAt (a : V × V) (w : World) (s : S) (y : R Unit) : Prop := (a.2 = V.none → y = (.ok (), s)) ∧ (¬(a.2 = V.none) → ReadP a.1 "_listener" w s y fun h s => MethK h "close" [] [] w s y fun _ s => y = (.ok (), s))
theorem endListener_iff {a w s y} : EndListenerAt a w s y ↔ Gives (endListener a) w s y := by unfold EndListenerAt endListener; cz

/-- _ResourceSharer._afterfork (:111-120) -/
def sharerAfterfork (o : V) : L V := do let _ ← closeAll o; let l ← rd o "_lock"; let _ ← me l "_at_fork_reinit" [] []; let h ← rd o "_listener"; let _ ← endListener (o, h); let _ ← sets o "_listener" .none; let _ ← sets o "_address" .none; let _ ← sets o "_thread" .none; return V.none
def SharerAfterforkAt (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (CloseAllAt o w s) y fun _ s => ReadP o "_lock" w s y fun l s => MethK l "_at_fork_reinit" [] [] w s y fun _ s => ReadP o "_listener" w s y fun h s => Behind (EndListenerAt (o, h) w s) y fun _ s => Put o "_listener" .none w s y fun s => Put o "_address" .none w s y fun s => Put o "_thread" .none w s y fun s => y = (.ok V.none, s)
theorem sharerAfterfork_iff {o w s y} : SharerAfterforkAt o w s y ↔ Gives (sharerAfterfork o) w s y := by unfold SharerAfterforkAt sharerAfterfork; repeat' (first | cz1 | exact closeAll_iff | exact endListener_iff | refine behind_iff (fun _ => closeAll_iff) fun _ _ => ?_ | refine behind_iff (fun _ => endListener_iff) fun _ _ => ?_)

/-- _ResourceSharer._start (:122-131) -/
def sharerStart (o : V) : L V := do let h ← rd o "_listener"; if h = V.none then do let _ ← fn "util.debug" [st "starting listener and thread for sending handles"] []; let p ← fn "process.current_process" [] []; let k ← rd p "authkey"; let h ← fn "Listener" [] [(cs "authkey", k), (cs "backlog", V.int 128)]; let _ ← sets o "_listener" h; let h ← rd o "_listener"; let d ← rd h "address"; let _ ← sets o "_address" d; let f ← rd o "_serve"; let t ← fn "threading.Thread" [] [(cs "target", f)]; let _ ← sets t "daemon" (.bool true); let _ ← me t "start" [] []; let _ ← sets o "_thread" t; return V.none else fail (builtinX "AssertionError" [] (cs "Already have Listener"))
def SharerStartAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_listener" w s y fun h s => (h = V.none → On (w.ask "util.debug" [st "starting listener and thread for sending handles"] s []) y fun _ s => On (w.ask "process.current_process" [] s []) y fun p s => ReadP p "authkey" w s y fun k s => On (w.ask "Listener" [] s [(cs "authkey", k), (cs "backlog", V.int 128)]) y fun h s => Put o "_listener" h w s y fun s => ReadP o "_listener" w s y fun h s => ReadP h "address" w s y fun d s => Put o "_address" d w s y fun s => ReadP o "_serve" w s y fun f s => On (w.ask "threading.Thread" [] s [(cs "target", f)]) y fun t s => Put t "daemon" (.bool true) w s y fun s => MethK t "start" [] [] w s y fun _ s => Put o "_thread" t w s y fun s => y = (.ok V.none, s)) ∧ (¬(h = V.none) → y = (.error (builtinX "AssertionError" [] (cs "Already have Listener")), s))
theorem sharerStart_iff {o w s y} : SharerStartAt o w s y ↔ Gives (sharerStart o) w s y := by unfold SharerStartAt sharerStart; cz

/-- The block of a connection (:140-149): is there to be another one? a is self and conn. -/
def serveOne (a : V × V) : L Bool := do let o := a.1; let m ← me a.2 "recv" [] []; if m = V.none then return false else do let q ← unpackL 2 m; let c ← rd o "_cache"; let p ← me c "pop" [q.getD 0 .none] []; let p ← unpackL 2 p; do match ← tryL (do let _ ← app (p.getD 0 .none) [a.2, q.getD 1 .none] []; return ()) ["BaseException"] with | .inl e => (do let _ ← app (p.getD 1 .none) [] (handling e); fail (e)) | .inr _u => (do let _ ← app (p.getD 1 .none) [] []; return true)
def ServeOneAt (a : V × V) (w : World) (s : S) (y : R Bool) : Prop := let o := a.1; MethK a.2 "recv" [] [] w s y fun m s => (m = V.none → y = (.ok false, s)) ∧ (¬(m = V.none) → Unpacks 2 m w s y fun q s => ReadP o "_cache" w s y fun c s => MethK c "pop" [q.getD 0 .none] [] w s y fun p s => Unpacks 2 p w s y fun p s => Caught (fun z5 : R Unit => Called (p.getD 0 .none) [a.2, q.getD 1 .none] [] w s z5 fun _ s => z5 = (.ok (), s)) ["BaseException"] y (fun e s => Called (p.getD 1 .none) [] (handling e) w s y fun _ s => y = (.error (e), s)) fun _u s => Called (p.getD 1 .none) [] [] w s y fun _ s => y = (.ok true, s))
theorem serveOne_iff {a w s y} : ServeOneAt a w s y ↔ Gives (serveOne a) w s y := by unfold ServeOneAt serveOne; cz

/-- One turn of the loop (:137-150) -/
def serveTurn (a : V × Unit) : L (Unit ⊕ V) := do let o := a.1; do match ← tryL (do let h ← rd o "_listener"; let c ← me h "accept" [] []; let b ← withB c true (fun x => serveOne (o, x)); return b) ["BaseException"] with | .inl e => (do let b ← fn "util.is_exiting" [] (handling e); do if (← is b) = true then return (.inl ()) else do let _ ← fn "sys.excepthook" [excObj e] (handling e); return (.inl ())) | .inr b => (if b = true then return (.inl ()) else return (.inr V.none))
def ServeTurnAt (a : V × Unit) (w : World) (s : S) (y : R (Unit ⊕ V)) : Prop := let o := a.1; Caught (fun z8 : R Bool => ReadP o "_listener" w s z8 fun h s => MethK h "accept" [] [] w s z8 fun c s => WithB c true (fun x s (z6 : R Bool) => ServeOneAt (o, x) w s z6) w s z8 fun b s => z8 = (.ok b, s)) ["BaseException"] y (fun e s => On (w.ask "util.is_exiting" [] s (handling e)) y fun b s => Truth b w s y fun b7 s => (b7 = true → y = (.ok (.inl ()), s)) ∧ (¬b7 = true → On (w.ask "sys.excepthook" [excObj e] s (handling e)) y fun _ s => y = (.ok (.inl ()), s))) fun b s => (b = true → y = (.ok (.inl ()), s)) ∧ (¬(b = true) → y = (.ok (.inr V.none), s))
theorem serveTurn_iff {a w s y} : ServeTurnAt a w s y ↔ Gives (serveTurn a) w s y := by unfold ServeTurnAt serveTurn; repeat' (first | cz1 | exact serveOne_iff | refine behind_iff (fun _ => serveOne_iff) fun _ _ => ?_)

/-- The loop (:136-150) -/
def serveLoop (o : V) : L V := do loop (fun u => serveTurn (o, u)) ()
def ServeLoopAt (o : V) (w : World) (s : S) (y : R V) : Prop := Runs (fun u s r => ServeTurnAt (o, u) w s r) () s y
theorem serveLoop_iff {o w s y} : ServeLoopAt o w s y ↔ Gives (serveLoop o) w s y := gives_loop (At := fun u s r => ServeTurnAt (o, u) w s r) (step := fun u => serveTurn (o, u)) fun u s y => @serveTurn_iff (o, u) w s y

/-- _ResourceSharer._serve (:133-150); a is whether there is signal.pthread_sigmask, and self. -/
def sharerServe (a : Bool × V) : L V := do if a.1 = true then do let v ← fn "signal.valid_signals" [] []; let _ ← fn "signal.pthread_sigmask" [cls "signal.SIG_BLOCK", v] []; serveLoop a.2 else serveLoop a.2
def SharerServeAt (a : Bool × V) (w : World) (s : S) (y : R V) : Prop := (a.1 = true → On (w.ask "signal.valid_signals" [] s []) y fun v s => On (w.ask "signal.pthread_sigmask" [cls "signal.SIG_BLOCK", v] s []) y fun _ s => ServeLoopAt a.2 w s y) ∧ (¬(a.1 = true) → ServeLoopAt a.2 w s y)
theorem sharerServe_iff {a w s y} : SharerServeAt a w s y ↔ Gives (sharerServe a) w s y := by unfold SharerServeAt sharerServe; repeat' (first | cz1 | exact serveLoop_iff | refine behind_iff (fun _ => serveLoop_iff) fun _ _ => ?_)

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Rd
