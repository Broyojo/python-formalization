import PyLean.TextLibs.Fk.Base

/-! Lib/multiprocessing/forkserver.py:35-226 and 466-483, CPython 3.15.2: class ForkServer and the signed numbers, over the outside: os, the sockets, the connections, spawn, util, the resource tracker and self -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Fk

open PyLean PyLean.CoreLibs.Cli Cn Ct Rs Rd Pf Sn
open PyLean.TextLibs.Bd (T)
open PyLean.Binary64 (F64)

/-- ForkServer.__init__ (:37-45) -/
def serverStart (o : V) : L V := do let _ ← sets o "_forkserver_authkey" .none; let _ ← sets o "_forkserver_address" .none; let _ ← sets o "_forkserver_alive_fd" .none; let _ ← sets o "_forkserver_pid" .none; let _ ← sets o "_inherited_fds" .none; let l ← fn "threading.Lock" [] []; let _ ← sets o "_lock" l; let m ← lift (newM 0 (V.list [st "__main__"])); let _ ← sets o "_preload_modules" m; let _ ← sets o "_preload_on_error" (st "ignore"); return V.none
def ServerStartAt (o : V) (w : World) (s : S) (y : R V) : Prop := Put o "_forkserver_authkey" .none w s y fun s => Put o "_forkserver_address" .none w s y fun s => Put o "_forkserver_alive_fd" .none w s y fun s => Put o "_forkserver_pid" .none w s y fun s => Put o "_inherited_fds" .none w s y fun s => On (w.ask "threading.Lock" [] s []) y fun l s => Put o "_lock" l w s y fun s => NewIs (V.list [st "__main__"]) s y fun m s => Put o "_preload_modules" m w s y fun s => Put o "_preload_on_error" (st "ignore") w s y fun s => y = (.ok V.none, s)
theorem serverStart_iff {o w s y} : ServerStartAt o w s y ↔ Gives (serverStart o) w s y := by unfold ServerStartAt serverStart; cz

/-- ForkServer._stop (:47-50) -/
def serverStop (o : V) : L V := do let l ← rd o "_lock"; withA l (fun _ => do let _ ← me o "_stop_unlocked" [] []; return V.none)
def ServerStopAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_lock" w s y fun l s => WithA l (fun _ s (z0 : R V) => MethK o "_stop_unlocked" [] [] w s z0 fun _ s => z0 = (.ok V.none, s)) w s y
theorem serverStop_iff {o w s y} : ServerStopAt o w s y ↔ Gives (serverStop o) w s y := by unfold ServerStopAt serverStop; cz

/-- The file of the socket is removed when there is one (:63-64). -/
def unlinkIt (o b : V) : L Unit := do if (← is b) = true then return () else do let d ← rd o "_forkserver_address"; let _ ← fn "os.unlink" [d] []; return ()
def UnlinkItAt (o b : V) (w : World) (s : S) (y : R Unit) : Prop := Truth b w s y fun b1 s => (b1 = true → y = (.ok (), s)) ∧ (¬b1 = true → ReadP o "_forkserver_address" w s y fun d s => On (w.ask "os.unlink" [d] s []) y fun _ s => y = (.ok (), s))
theorem unlinkIt_iff {o b w s y} : UnlinkItAt o b w s y ↔ Gives (unlinkIt o b) w s y := by unfold UnlinkItAt unlinkIt; cz

/-- ForkServer._stop_unlocked (:52-66) -/
def stopUnlocked (o : V) : L V := do let p ← rd o "_forkserver_pid"; if p = V.none then return V.none else do let f ← rd o "_forkserver_alive_fd"; let _ ← fn "os.close" [f] []; let _ ← sets o "_forkserver_alive_fd" .none; let p ← rd o "_forkserver_pid"; let _ ← fn "os.waitpid" [p, .int 0] []; let _ ← sets o "_forkserver_pid" .none; let d ← rd o "_forkserver_address"; let b ← fn "util.is_abstract_socket_namespace" [d] []; let _ ← unlinkIt o b; let _ ← sets o "_forkserver_address" .none; let _ ← sets o "_forkserver_authkey" .none; return V.none
def StopUnlockedAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_forkserver_pid" w s y fun p s => (p = V.none → y = (.ok V.none, s)) ∧ (¬(p = V.none) → ReadP o "_forkserver_alive_fd" w s y fun f s => On (w.ask "os.close" [f] s []) y fun _ s => Put o "_forkserver_alive_fd" .none w s y fun s => ReadP o "_forkserver_pid" w s y fun p s => On (w.ask "os.waitpid" [p, .int 0] s []) y fun _ s => Put o "_forkserver_pid" .none w s y fun s => ReadP o "_forkserver_address" w s y fun d s => On (w.ask "util.is_abstract_socket_namespace" [d] s []) y fun b s => Behind (UnlinkItAt o b w s) y fun _ s => Put o "_forkserver_address" .none w s y fun s => Put o "_forkserver_authkey" .none w s y fun s => y = (.ok V.none, s))
theorem stopUnlocked_iff {o w s y} : StopUnlockedAt o w s y ↔ Gives (stopUnlocked o) w s y := by unfold StopUnlockedAt stopUnlocked; repeat' (first | cz1 | exact unlinkIt_iff | refine behind_iff (fun _ => unlinkIt_iff) fun _ _ => ?_)

/-- `all(type(mod) is str for mod in v)`: the members are fetched up to the first one that is no text. -/
def allTexts (v : V) : L Bool := do let q ← lift (srcM v); loop textTurn q
def AllTextsAt (v : V) (w : World) (s : S) (y : R Bool) : Prop := Source v w s y fun q s => Runs (fun q s r => TextTurn w q s r) q s y
theorem allTexts_iff {v w s y} : AllTextsAt v w s y ↔ Gives (allTexts v) w s y := step_iff (fun _ h => source_iff h) fun _ _ => gives_loop (At := fun q s r => TextTurn w q s r) (step := textTurn) fun _ _ _ => textTurn_iff

/-- ForkServer.set_forkserver_preload (:68-83); a is self, modules_names and on_error. -/
def setPreload (a : V × V × Option V) : L V := do let e := dflt a.2.2 (st "ignore"); let b ← allTexts a.2.1; if b = true then do let b ← lift (inN e (V.list [st "ignore", st "warn", st "fail"])); if b = true then do let _ ← sets a.1 "_preload_modules" a.2.1; let _ ← sets a.1 "_preload_on_error" e; return V.none else do let t ← lift (repA e); fail (builtinX "ValueError" [] (cs "on_error must be 'ignore', 'warn', or 'fail', not " ++ t)) else fail (builtinX "TypeError" [] (cs "module_names must be a list of strings"))
def SetPreloadAt (a : V × V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ e, Arg a.2.2 (st "ignore") e → Behind (AllTextsAt a.2.1 w s) y fun b s => (b = true → InN e (V.list [st "ignore", st "warn", st "fail"]) w s y fun b s => (b = true → Put a.1 "_preload_modules" a.2.1 w s y fun s => Put a.1 "_preload_on_error" e w s y fun s => y = (.ok V.none, s)) ∧ (¬(b = true) → RepW w y .whole e s fun t s => y = (.error (builtinX "ValueError" [] (cs "on_error must be 'ignore', 'warn', or 'fail', not " ++ t)), s))) ∧ (¬(b = true) → y = (.error (builtinX "TypeError" [] (cs "module_names must be a list of strings")), s))
theorem setPreload_iff {a w s y} : SetPreloadAt a w s y ↔ Gives (setPreload a) w s y := by unfold SetPreloadAt setPreload; rw [one_iff fun _ => arg_iff]; repeat' (first | cz1 | exact allTexts_iff | refine behind_iff (fun _ => allTexts_iff) fun _ _ => ?_)

/-- ForkServer.get_inherited_fds (:85-91) -/
def inheritedFds (o : V) : L V := do let v ← rd o "_inherited_fds"; return v
def InheritedFdsAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_inherited_fds" w s y fun v s => y = (.ok v, s)
theorem inheritedFds_iff {o w s y} : InheritedFdsAt o w s y ↔ Gives (inheritedFds o) w s y := by unfold InheritedFdsAt inheritedFds; cz

/-- The note for a server that may have died of a module (:123-128) -/
def noteIt (o : V) (e : X) : L Unit := do let p ← rd o "_preload_modules"; do if (← is p) = true then do let q ← rd o "_preload_on_error"; let b ← lift (eqM q (st "fail")); do if (← is b) = true then do let _ ← fn "exc.add_note" [excObj e, st "Forkserver process may have crashed during module preloading. Check stderr."] []; return () else return () else return ()
def NoteItAt (o : V) (e : X) (w : World) (s : S) (y : R Unit) : Prop := ReadP o "_preload_modules" w s y fun p s => Truth p w s y fun b3 s => (b3 = true → ReadP o "_preload_on_error" w s y fun q s => Compared q (st "fail") w s y fun b s => Truth b w s y fun b2 s => (b2 = true → On (w.ask "exc.add_note" [excObj e, st "Forkserver process may have crashed during module preloading. Check stderr."] s []) y fun _ s => y = (.ok (), s)) ∧ (¬b2 = true → y = (.ok (), s))) ∧ (¬b3 = true → y = (.ok (), s))
theorem noteIt_iff {o e w s y} : NoteItAt o e w s y ↔ Gives (noteIt o e) w s y := by unfold NoteItAt noteIt; cz

/-- The two sides show that they have the key (:117-129). -/
def shakeHands (o c : V) : L Unit := do match ← tryL (do let k ← rd o "_forkserver_authkey"; let _ ← fn "connection.answer_challenge" [c, k] []; let k ← rd o "_forkserver_authkey"; let _ ← fn "connection.deliver_challenge" [c, k] []; return ()) ["EOFError", "ConnectionError", "BrokenPipeError"] with | .inl e => (do let _ ← noteIt o e; fail (e)) | .inr _u => (return ())
def ShakeHandsAt (o c : V) (w : World) (s : S) (y : R Unit) : Prop := Caught (fun z4 : R Unit => ReadP o "_forkserver_authkey" w s z4 fun k s => On (w.ask "connection.answer_challenge" [c, k] s []) z4 fun _ s => ReadP o "_forkserver_authkey" w s z4 fun k s => On (w.ask "connection.deliver_challenge" [c, k] s []) z4 fun _ s => z4 = (.ok (), s)) ["EOFError", "ConnectionError", "BrokenPipeError"] y (fun e s => Behind (NoteItAt o e w s) y fun _ s => y = (.error (e), s)) fun _u s => y = (.ok (), s)
theorem shakeHands_iff {o c w s y} : ShakeHandsAt o c w s y ↔ Gives (shakeHands o c) w s y := by unfold ShakeHandsAt shakeHands; repeat' (first | cz1 | exact noteIt_iff | refine behind_iff (fun _ => noteIt_iff) fun _ _ => ?_)

/-- The block under try (:113-133) -/
def passAll (o c : V) (l : List V) : L Unit := do let _ ← me c "setblocking" [.bool true] []; let n ← me c "fileno" [] []; let x ← fn "connection.Connection" [n] []; do match ← tryL (shakeHands o x) ["BaseException"] with | .inl e => (do let _ ← me x "_detach" [] (handling e); fail (e)) | .inr _u => (do let _ ← me x "_detach" [] []; let l ← lift (newM 0 (V.list l)); let _ ← fn "reduction.sendfds" [c, l] []; return ())
def PassAllAt (o c : V) (l : List V) (w : World) (s : S) (y : R Unit) : Prop := MethK c "setblocking" [.bool true] [] w s y fun _ s => MethK c "fileno" [] [] w s y fun n s => On (w.ask "connection.Connection" [n] s []) y fun x s => Caught (fun z5 : R Unit => ShakeHandsAt o x w s z5) ["BaseException"] y (fun e s => MethK x "_detach" [] (handling e) w s y fun _ s => y = (.error (e), s)) fun _u s => MethK x "_detach" [] [] w s y fun _ s => NewIs (V.list l) s y fun l s => On (w.ask "reduction.sendfds" [c, l] s []) y fun _ s => y = (.ok (), s)
theorem passAll_iff {o c l w s y} : PassAllAt o c l w s y ↔ Gives (passAll o c l) w s y := by unfold PassAllAt passAll; repeat' (first | cz1 | exact shakeHands_iff | refine behind_iff (fun _ => shakeHands_iff) fun _ _ => ?_)

/-- `except: close(a); close(b); raise` and `finally: close(c); close(d)` for the exception e (:135-141, :210-216) -/
def dropAll (e : X) (a b c d : V) : L V := do match ← tryL (do let _ ← fn "os.close" [a] (handling e); let _ ← fn "os.close" [b] (handling e); return ()) ["BaseException"] with | .inl d' => (do let _ ← fn "os.close" [c] (handling d'); let _ ← fn "os.close" [d] (handling d'); fail (d')) | .inr _u => (do let _ ← fn "os.close" [c] (handling e); let _ ← fn "os.close" [d] (handling e); fail (e))
def DropAllAt (e : X) (a b c d : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z6 : R Unit => On (w.ask "os.close" [a] s (handling e)) z6 fun _ s => On (w.ask "os.close" [b] s (handling e)) z6 fun _ s => z6 = (.ok (), s)) ["BaseException"] y (fun d' s => On (w.ask "os.close" [c] s (handling d')) y fun _ s => On (w.ask "os.close" [d] s (handling d')) y fun _ s => y = (.error (d'), s)) fun _u s => On (w.ask "os.close" [c] s (handling e)) y fun _ s => On (w.ask "os.close" [d] s (handling e)) y fun _ s => y = (.error (e), s)
theorem dropAll_iff {e a b c d w s y} : DropAllAt e a b c d w s y ↔ Gives (dropAll e a b c d) w s y := by unfold DropAllAt dropAll; cz

/-- The block under with (:106-141); p is parent_r, child_w and q is child_r, parent_w. -/
def connectWith (o fds c : V) : L V := do let f ← rd c "connect"; let d ← rd o "_forkserver_address"; let _ ← app f [d] []; let p ← fn "os.pipe" [] []; let p ← unpackL 2 p; let q ← fn "os.pipe" [] []; let q ← unpackL 2 q; let a ← rd o "_forkserver_alive_fd"; let t ← fn "resource_tracker.getfd" [] []; let l ← lift (listOnly fds); do match ← tryL (passAll o c ([q.getD 0 .none, p.getD 1 .none, a, t] ++ l)) ["BaseException"] with | .inl e => (dropAll e (p.getD 0 .none) (q.getD 1 .none) (q.getD 0 .none) (p.getD 1 .none)) | .inr _u => (do let _ ← fn "os.close" [q.getD 0 .none] []; let _ ← fn "os.close" [p.getD 1 .none] []; return (V.list [p.getD 0 V.none, q.getD 1 V.none]))
def ConnectWithAt (o fds c : V) (w : World) (s : S) (y : R V) : Prop := ReadP c "connect" w s y fun f s => ReadP o "_forkserver_address" w s y fun d s => Called f [d] [] w s y fun _ s => On (w.ask "os.pipe" [] s []) y fun p s => Unpacks 2 p w s y fun p s => On (w.ask "os.pipe" [] s []) y fun q s => Unpacks 2 q w s y fun q s => ReadP o "_forkserver_alive_fd" w s y fun a s => On (w.ask "resource_tracker.getfd" [] s []) y fun t s => ListOnly fds s y fun l s => Caught (fun z7 : R Unit => PassAllAt o c ([q.getD 0 .none, p.getD 1 .none, a, t] ++ l) w s z7) ["BaseException"] y (fun e s => DropAllAt e (p.getD 0 .none) (q.getD 1 .none) (q.getD 0 .none) (p.getD 1 .none) w s y) fun _u s => On (w.ask "os.close" [q.getD 0 .none] s []) y fun _ s => On (w.ask "os.close" [p.getD 1 .none] s []) y fun _ s => y = (.ok (V.list [p.getD 0 V.none, q.getD 1 V.none]), s)
theorem connectWith_iff {o fds c w s y} : ConnectWithAt o fds c w s y ↔ Gives (connectWith o fds c) w s y := by unfold ConnectWithAt connectWith; repeat' (first | cz1 | exact passAll_iff | exact dropAll_iff | refine behind_iff (fun _ => passAll_iff) fun _ _ => ?_ | refine behind_iff (fun _ => dropAll_iff) fun _ _ => ?_)

/-- ForkServer.connect_to_new_process (:93-141); a is self and fds. -/
def connectNew (a : V × V) : L V := do let o := a.1; let _ ← me o "ensure_running" [] []; let k ← rd o "_forkserver_authkey"; do if (← is k) = true then do let n ← lift (lenZ a.2); if 256 ≤ n + 4 then fail (builtinX "ValueError" [] (cs "too many fds")) else do let c ← fn "socket.socket" [(cls "socket.AF_UNIX")] []; withA c (fun x => connectWith o a.2 x) else fail (builtinX "AssertionError" [] ([]))
def ConnectNewAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := let o := a.1; MethK o "ensure_running" [] [] w s y fun _ s => ReadP o "_forkserver_authkey" w s y fun k s => Truth k w s y fun b9 s => (b9 = true → LenZ a.2 w s y fun n s => (256 ≤ n + 4 → y = (.error (builtinX "ValueError" [] (cs "too many fds")), s)) ∧ (¬(256 ≤ n + 4) → On (w.ask "socket.socket" [(cls "socket.AF_UNIX")] s []) y fun c s => WithA c (fun x s (z8 : R V) => ConnectWithAt o a.2 x w s z8) w s y)) ∧ (¬b9 = true → y = (.error (builtinX "AssertionError" [] ([])), s))
theorem connectNew_iff {a w s y} : ConnectNewAt a w s y ↔ Gives (connectNew a) w s y := by unfold ConnectNewAt connectNew; repeat' (first | cz1 | exact connectWith_iff | refine behind_iff (fun _ => connectWith_iff) fun _ _ => ?_)

/-- (:184-185) -/
def onErrorKw (o : V) : L (List V) := do let e ← rd o "_preload_on_error"; let b ← lift (Ut.neM e (st "ignore")); do if (← is b) = true then do let e ← rd o "_preload_on_error"; return [kv "on_error" e] else return []
def OnErrorKwAt (o : V) (w : World) (s : S) (y : R (List V)) : Prop := ReadP o "_preload_on_error" w s y fun e s => NotSame e (st "ignore") w s y fun b s => Truth b w s y fun b10 s => (b10 = true → ReadP o "_preload_on_error" w s y fun e s => y = (.ok [kv "on_error" e], s)) ∧ (¬b10 = true → y = (.ok [], s))
theorem onErrorKw_iff {o w s y} : OnErrorKwAt o w s y ↔ Gives (onErrorKw o) w s y := by unfold OnErrorKwAt onErrorKw; cz

/-- (:178-179) -/
def pathKw (d : V) : L (List V) := do let b ← lift (inN (st "sys_path") d); if b = true then do let v ← lift (itemGet d (st "sys_path")); return [kv "sys_path" v] else return []
def PathKwAt (d : V) (w : World) (s : S) (y : R (List V)) : Prop := InN (st "sys_path") d w s y fun b s => (b = true → ItemGet d (st "sys_path") w s y fun v s => y = (.ok [kv "sys_path" v], s)) ∧ (¬(b = true) → y = (.ok [], s))
theorem pathKw_iff {d w s y} : PathKwAt d w s y ↔ Gives (pathKw d) w s y := by unfold PathKwAt pathKw; cz

/-- (:180-181) -/
def mainKw (d : V) : L (List V) := do let b ← lift (inN (st "init_main_from_path") d); if b = true then do let v ← lift (itemGet d (st "init_main_from_path")); return [kv "main_path" v] else return []
def MainKwAt (d : V) (w : World) (s : S) (y : R (List V)) : Prop := InN (st "init_main_from_path") d w s y fun b s => (b = true → ItemGet d (st "init_main_from_path") w s y fun v s => y = (.ok [kv "main_path" v], s)) ∧ (¬(b = true) → y = (.ok [], s))
theorem mainKw_iff {d w s y} : MainKwAt d w s y ↔ Gives (mainKw d) w s y := by unfold MainKwAt mainKw; cz

/-- (:182-183) -/
def argvOf (d : V) : L V := do let b ← lift (inN (st "sys_argv") d); if b = true then do let v ← lift (itemGet d (st "sys_argv")); return v else return V.none
def ArgvOfAt (d : V) (w : World) (s : S) (y : R V) : Prop := InN (st "sys_argv") d w s y fun b s => (b = true → ItemGet d (st "sys_argv") w s y fun v s => y = (.ok v, s)) ∧ (¬(b = true) → y = (.ok V.none, s))
theorem argvOf_iff {d w s y} : ArgvOfAt d w s y ↔ Gives (argvOf d) w s y := by unfold ArgvOfAt argvOf; cz

/-- main_kws and sys_argv (:174-185) -/
def serverKws (o : V) : L (List V × V) := do let p ← rd o "_preload_modules"; do if (← is p) = true then do let d ← fn "spawn.get_preparation_data" [st "ignore"] []; let a ← pathKw d; let b ← mainKw d; let v ← argvOf d; let c ← onErrorKw o; return (a ++ (b ++ c), v) else return ([], V.none)
def ServerKwsAt (o : V) (w : World) (s : S) (y : R (List V × V)) : Prop := ReadP o "_preload_modules" w s y fun p s => Truth p w s y fun b11 s => (b11 = true → On (w.ask "spawn.get_preparation_data" [st "ignore"] s []) y fun d s => Behind (PathKwAt d w s) y fun a s => Behind (MainKwAt d w s) y fun b s => Behind (ArgvOfAt d w s) y fun v s => Behind (OnErrorKwAt o w s) y fun c s => y = (.ok (a ++ (b ++ c), v), s)) ∧ (¬b11 = true → y = (.ok ([], V.none), s))
theorem serverKws_iff {o w s y} : ServerKwsAt o w s y ↔ Gives (serverKws o) w s y := by
  unfold ServerKwsAt serverKws; cz1; refine step_iff (fun _ h => truth_iff h) fun _ _ => gives_if ?_ gives_pure
  cz1; exact behind_iff (fun _ => pathKw_iff) fun _ _ => behind_iff (fun _ => mainKw_iff) fun _ _ => behind_iff (fun _ => argvOf_iff) fun _ _ => behind_iff (fun _ => onErrorKw_iff) fun _ _ => gives_pure

/-- The words of sys_argv (:207-208) -/
def moreArgs (v : V) : L (List V) := do if v = V.none then return ([] : List V) else do let l ← lift (listOnly v); return l
def MoreArgsAt (v : V) (w : World) (s : S) (y : R (List V)) : Prop := (v = V.none → y = (.ok [], s)) ∧ (¬(v = V.none) → ListOnly v s y fun l s => y = (.ok l, s))
theorem moreArgs_iff {v w s y} : MoreArgsAt v w s y ↔ Gives (moreArgs v) w s y := by
  unfold MoreArgsAt moreArgs; exact gives_if gives_pure (last_iff (listOnly_iff fun _ _ => Iff.rfl))

/-- The block under try (:200-209); l is the listener, ar and kr the ends of the pipes that the server reads, k main_kws and sys_argv. -/
def startServer (o l ar kr : V) (k : List V × V) : L V := do let n1 ← me l "fileno" [] []; let n2 ← me l "fileno" [] []; let p ← rd o "_preload_modules"; let t1 ← lift (decM 1 n2); let t2 ← lift (decM 2 ar); let t3 ← lift (repA p); let t4 ← lift (repA (V.dict (V.list (k.1 ++ [kv "authkey_r" kr])))); let x ← fn "spawn.get_executable" [] []; let f ← fn "util._args_from_interpreter_flags" [] []; let f ← lift (addedM f); let m ← moreArgs k.2; let a ← lift (newM 0 (V.list (x :: (f ++ ([st "-c", .str (cs "import sys; from multiprocessing.forkserver import main; main(" ++ (t1 ++ (cs ", " ++ (t2 ++ (cs ", " ++ (t3 ++ (cs ", sys_argv=sys.argv[1:], **" ++ (t4 ++ cs ")"))))))))] ++ m))))); let b ← lift (newM 1 (V.list [n1, ar, kr])); let v ← fn "util.spawnv_passfds" [x, a, b] []; return v
def StartServerAt (o l ar kr : V) (k : List V × V) (w : World) (s : S) (y : R V) : Prop := MethK l "fileno" [] [] w s y fun n1 s => MethK l "fileno" [] [] w s y fun n2 s => ReadP o "_preload_modules" w s y fun p s => DecAt 1 n2 s y fun t1 s => DecAt 2 ar s y fun t2 s => RepW w y .whole p s fun t3 s => RepW w y .whole (V.dict (V.list (k.1 ++ [kv "authkey_r" kr]))) s fun t4 s => On (w.ask "spawn.get_executable" [] s []) y fun x s => On (w.ask "util._args_from_interpreter_flags" [] s []) y fun f s => Sn.Added f s y fun f s => Behind (MoreArgsAt k.2 w s) y fun m s => NewIs (V.list (x :: (f ++ ([st "-c", .str (cs "import sys; from multiprocessing.forkserver import main; main(" ++ (t1 ++ (cs ", " ++ (t2 ++ (cs ", " ++ (t3 ++ (cs ", sys_argv=sys.argv[1:], **" ++ (t4 ++ cs ")"))))))))] ++ m)))) s y fun a s => Rd.NewAt 1 (V.list [n1, ar, kr]) s y fun b s => On (w.ask "util.spawnv_passfds" [x, a, b] s []) y fun v s => y = (.ok v, s)
theorem startServer_iff {o l ar kr k w s y} : StartServerAt o l ar kr k w s y ↔ Gives (startServer o l ar kr k) w s y := by unfold StartServerAt startServer; repeat' (first | cz1 | exact moreArgs_iff | refine behind_iff (fun _ => moreArgs_iff) fun _ _ => ?_)

/-- The new key goes to the server (:219-223). -/
def tellKey (o kw : V) : L Unit := do match ← tryL (do let k ← fn "os.urandom" [.int 32] []; let _ ← sets o "_forkserver_authkey" k; let k ← rd o "_forkserver_authkey"; let _ ← fn "os.write" [kw, k] []; return ()) ["BaseException"] with | .inl e => (do let _ ← fn "os.close" [kw] (handling e); fail (e)) | .inr _u => (do let _ ← fn "os.close" [kw] []; return ())
def TellKeyAt (o kw : V) (w : World) (s : S) (y : R Unit) : Prop := Caught (fun z12 : R Unit => On (w.ask "os.urandom" [.int 32] s []) z12 fun k s => Put o "_forkserver_authkey" k w s z12 fun s => ReadP o "_forkserver_authkey" w s z12 fun k s => On (w.ask "os.write" [kw, k] s []) z12 fun _ s => z12 = (.ok (), s)) ["BaseException"] y (fun e s => On (w.ask "os.close" [kw] s (handling e)) y fun _ s => y = (.error (e), s)) fun _u s => On (w.ask "os.close" [kw] s []) y fun _ s => y = (.ok (), s)
theorem tellKey_iff {o kw w s y} : TellKeyAt o kw w s y ↔ Gives (tellKey o kw) w s y := by unfold TellKeyAt tellKey; cz

/-- 0o600 (:190-191) -/
def chmodIt (b d : V) : L Unit := do if (← is b) = true then return () else do let _ ← fn "os.chmod" [d, .int 384] []; return ()
def ChmodItAt (b d : V) (w : World) (s : S) (y : R Unit) : Prop := Truth b w s y fun b13 s => (b13 = true → y = (.ok (), s)) ∧ (¬b13 = true → On (w.ask "os.chmod" [d, .int 384] s []) y fun _ s => y = (.ok (), s))
theorem chmodIt_iff {b d w s y} : ChmodItAt b d w s y ↔ Gives (chmodIt b d) w s y := by unfold ChmodItAt chmodIt; cz

/-- The block under with (:188-226); p are the ends of the pipe alive, q those of authkey. -/
def listenWith (o : V) (k : List V × V) (l : V) : L V := do let d ← fn "connection.arbitrary_address" [st "AF_UNIX"] []; let _ ← me l "bind" [d] []; let b ← fn "util.is_abstract_socket_namespace" [d] []; let _ ← chmodIt b d; let _ ← me l "listen" [] []; let p ← fn "os.pipe" [] []; let p ← unpackL 2 p; let q ← fn "os.pipe" [] []; let q ← unpackL 2 q; do match ← tryL (startServer o l (p.getD 0 .none) (q.getD 0 .none) k) ["BaseException"] with | .inl e => (dropAll e (p.getD 1 .none) (q.getD 1 .none) (p.getD 0 .none) (q.getD 0 .none)) | .inr i => (do let _ ← fn "os.close" [p.getD 0 .none] []; let _ ← fn "os.close" [q.getD 0 .none] []; let _ ← tellKey o (q.getD 1 .none); let _ ← sets o "_forkserver_address" d; let _ ← sets o "_forkserver_alive_fd" (p.getD 1 .none); let _ ← sets o "_forkserver_pid" i; return V.none)
def ListenWithAt (o : V) (k : List V × V) (l : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "connection.arbitrary_address" [st "AF_UNIX"] s []) y fun d s => MethK l "bind" [d] [] w s y fun _ s => On (w.ask "util.is_abstract_socket_namespace" [d] s []) y fun b s => Behind (ChmodItAt b d w s) y fun _ s => MethK l "listen" [] [] w s y fun _ s => On (w.ask "os.pipe" [] s []) y fun p s => Unpacks 2 p w s y fun p s => On (w.ask "os.pipe" [] s []) y fun q s => Unpacks 2 q w s y fun q s => Caught (fun z14 : R V => StartServerAt o l (p.getD 0 .none) (q.getD 0 .none) k w s z14) ["BaseException"] y (fun e s => DropAllAt e (p.getD 1 .none) (q.getD 1 .none) (p.getD 0 .none) (q.getD 0 .none) w s y) fun i s => On (w.ask "os.close" [p.getD 0 .none] s []) y fun _ s => On (w.ask "os.close" [q.getD 0 .none] s []) y fun _ s => Behind (TellKeyAt o (q.getD 1 .none) w s) y fun _ s => Put o "_forkserver_address" d w s y fun s => Put o "_forkserver_alive_fd" (p.getD 1 .none) w s y fun s => Put o "_forkserver_pid" i w s y fun s => y = (.ok V.none, s)
theorem listenWith_iff {o k l w s y} : ListenWithAt o k l w s y ↔ Gives (listenWith o k l) w s y := by unfold ListenWithAt listenWith; repeat' (first | cz1 | exact chmodIt_iff | exact startServer_iff | exact dropAll_iff | exact tellKey_iff | refine behind_iff (fun _ => chmodIt_iff) fun _ _ => ?_ | refine behind_iff (fun _ => startServer_iff) fun _ _ => ?_ | refine behind_iff (fun _ => dropAll_iff) fun _ _ => ?_ | refine behind_iff (fun _ => tellKey_iff) fun _ _ => ?_)

/-- A server is started (:170-226). -/
def launchIt (o : V) : L V := do let k ← serverKws o; let l ← fn "socket.socket" [(cls "socket.AF_UNIX")] []; withA l (fun x => listenWith o k x)
def LaunchItAt (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (ServerKwsAt o w s) y fun k s => On (w.ask "socket.socket" [(cls "socket.AF_UNIX")] s []) y fun l s => WithA l (fun x s (z15 : R V) => ListenWithAt o k x w s z15) w s y
theorem launchIt_iff {o w s y} : LaunchItAt o w s y ↔ Gives (launchIt o) w s y := by unfold LaunchItAt launchIt; repeat' (first | cz1 | exact serverKws_iff | exact listenWith_iff | refine behind_iff (fun _ => serverKws_iff) fun _ _ => ?_ | refine behind_iff (fun _ => listenWith_iff) fun _ _ => ?_)

/-- The block under the lock (:151-226) -/
def ensureIn (o : V) : L V := do let _ ← fn "resource_tracker.ensure_running" [] []; let p ← rd o "_forkserver_pid"; if p = V.none then launchIt o else do let p ← rd o "_forkserver_pid"; let q ← fn "os.waitpid" [p, .int 1] []; let q ← unpackL 2 q; do if (← is (q.getD 0 .none)) = true then do let f ← rd o "_forkserver_alive_fd"; let _ ← fn "os.close" [f] []; let _ ← sets o "_forkserver_authkey" .none; let _ ← sets o "_forkserver_address" .none; let _ ← sets o "_forkserver_alive_fd" .none; let _ ← sets o "_forkserver_pid" .none; launchIt o else return V.none
def EnsureInAt (o : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "resource_tracker.ensure_running" [] s []) y fun _ s => ReadP o "_forkserver_pid" w s y fun p s => (p = V.none → LaunchItAt o w s y) ∧ (¬(p = V.none) → ReadP o "_forkserver_pid" w s y fun p s => On (w.ask "os.waitpid" [p, .int 1] s []) y fun q s => Unpacks 2 q w s y fun q s => Truth (q.getD 0 .none) w s y fun b16 s => (b16 = true → ReadP o "_forkserver_alive_fd" w s y fun f s => On (w.ask "os.close" [f] s []) y fun _ s => Put o "_forkserver_authkey" .none w s y fun s => Put o "_forkserver_address" .none w s y fun s => Put o "_forkserver_alive_fd" .none w s y fun s => Put o "_forkserver_pid" .none w s y fun s => LaunchItAt o w s y) ∧ (¬b16 = true → y = (.ok V.none, s)))
theorem ensureIn_iff {o w s y} : EnsureInAt o w s y ↔ Gives (ensureIn o) w s y := by unfold EnsureInAt ensureIn; repeat' (first | cz1 | exact launchIt_iff | refine behind_iff (fun _ => launchIt_iff) fun _ _ => ?_)

/-- ForkServer.ensure_running (:143-226) -/
def ensureRunning (o : V) : L V := do let l ← rd o "_lock"; withA l (fun _ => ensureIn o)
def EnsureRunningAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_lock" w s y fun l s => WithA l (fun _ s (z17 : R V) => EnsureInAt o w s z17) w s y
theorem ensureRunning_iff {o w s y} : EnsureRunningAt o w s y ↔ Gives (ensureRunning o) w s y := by unfold EnsureRunningAt ensureRunning; repeat' (first | cz1 | exact ensureIn_iff | refine behind_iff (fun _ => ensureIn_iff) fun _ _ => ?_)

/-- One step of the loop: t are the bytes that are there already. What os.readinto() does is known by the bytes that it puts at the front of the rest of the buffer, whose length it gets. -/
def readTurn (f : V) (t : T) : L (T ⊕ V) := if 8 ≤ t.length then return .inr (.int (unpackQ t)) else do
  let v ← fn "os.readinto" [f, .int (8 - t.length : Nat)]; let u ← lift (Rd.bytesM v)
  if u = [] then fail (builtinX "EOFError" [] (cs "unexpected EOF")) else if t.length + u.length ≤ 8 then return .inl (t ++ u) else fail badShape
def ReadTurnAt (f : V) (t : T) (w : World) (s : S) (y : R (T ⊕ V)) : Prop := (8 ≤ t.length → y = (.ok (.inr (.int (unpackQ t))), s)) ∧ (¬8 ≤ t.length → On (w.ask "os.readinto" [f, .int (8 - t.length : Nat)] s) y fun v s => Rd.BytesAt v s y fun u s =>
  (u = [] → y = (.error (builtinX "EOFError" [] (cs "unexpected EOF")), s)) ∧ (¬u = [] → (t.length + u.length ≤ 8 → y = (.ok (.inl (t ++ u)), s)) ∧ (¬t.length + u.length ≤ 8 → y = (.error badShape, s))))
theorem readTurn_iff {f t w s y} : ReadTurnAt f t w s y ↔ Gives (readTurn f t) w s y := gives_if gives_pure (step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => Rd.bytes_iff h) fun _ _ => gives_if gives_raise (gives_if gives_pure gives_raise))
/-- read_signed (:466-475) -/
def readSigned (f : V) : L V := loop (readTurn f) []
def ReadSignedAt (f : V) (w : World) (s : S) (y : R V) : Prop := Runs (fun t s r => ReadTurnAt f t w s r) [] s y
theorem readSigned_iff {f w s y} : ReadSignedAt f w s y ↔ Gives (readSigned f) w s y := gives_loop (At := fun t s r => ReadTurnAt f t w s r) (step := readTurn f) fun _ _ _ => readTurn_iff

/-- One step of the loop: t are the bytes that are still to be sent. -/
def writeTurn (f : V) (t : T) : L (T ⊕ Unit) := if t = [] then return .inr () else do
  let v ← fn "os.write" [f, bytesV t]; let n ← lift (intL v)
  if n = 0 then fail (builtinX "RuntimeError" [] (cs "should not get here")) else return .inl (cutN t n)
def WriteTurnAt (f : V) (t : T) (w : World) (s : S) (y : R (T ⊕ Unit)) : Prop := (t = [] → y = (.ok (.inr ()), s)) ∧ (¬t = [] → On (w.ask "os.write" [f, bytesV t] s) y fun v s => IntIs v s y fun n s => (n = 0 → y = (.error (builtinX "RuntimeError" [] (cs "should not get here")), s)) ∧ (¬n = 0 → y = (.ok (.inl (cutN t n)), s)))
theorem writeTurn_iff {f t w s y} : WriteTurnAt f t w s y ↔ Gives (writeTurn f t) w s y := gives_if gives_pure (step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => intL_iff h) fun _ _ => gives_if gives_raise gives_pure)
def sendAll (f : V) (t : T) : L Unit := loop (writeTurn f) t
def SendAllAt (f : V) (t : T) (w : World) (s : S) (y : R Unit) : Prop := Runs (fun t s r => WriteTurnAt f t w s r) t s y
theorem sendAll_iff {f t w s y} : SendAllAt f t w s y ↔ Gives (sendAll f t) w s y := gives_loop (At := fun t s r => WriteTurnAt f t w s r) (step := writeTurn f) fun _ _ _ => writeTurn_iff

/-- write_signed (:477-483) -/
def writeSigned (f n : V) : L Unit := do match numOf n with | some i => if -9223372036854775808 ≤ i ∧ i ≤ 9223372036854775807 then sendAll f (packQ i) else fail (builtinX "error" [] (cs "'q' format requires -9223372036854775808 <= number <= 9223372036854775807")) | none => if isObj n = true then fail badShape else fail (builtinX "error" [] (cs "required argument is not an integer"))
def WriteSignedAt (f n : V) (w : World) (s : S) (y : R Unit) : Prop := (∀ i, numOf n = some i → (-9223372036854775808 ≤ i ∧ i ≤ 9223372036854775807 → SendAllAt f (packQ i) w s y) ∧ (¬(-9223372036854775808 ≤ i ∧ i ≤ 9223372036854775807) → y = (.error (builtinX "error" [] (cs "'q' format requires -9223372036854775808 <= number <= 9223372036854775807")), s))) ∧
  (numOf n = none → (isObj n = true → y = (.error badShape, s)) ∧ (¬isObj n = true → y = (.error (builtinX "error" [] (cs "required argument is not an integer")), s)))
theorem writeSigned_iff {f n w s y} : WriteSignedAt f n w s y ↔ Gives (writeSigned f n) w s y := by
  unfold WriteSignedAt writeSigned; cases numOf n with
  | some i => exact Iff.trans ⟨fun g => g.1 i rfl, fun g => ⟨fun _ e => (by cases e; exact g), nofun⟩⟩ (gives_if sendAll_iff gives_raise)
  | none => exact Iff.trans ⟨fun g => g.2 rfl, fun g => ⟨nofun, fun _ => g⟩⟩ (gives_if gives_raise gives_raise)

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Fk
