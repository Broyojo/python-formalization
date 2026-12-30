import PyLean.TextLibs.Cs.Kinds

/-! Lib/multiprocessing/managers.py:1292-1438: _SharedMemoryTracker, SharedMemoryServer and SharedMemoryManager -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs

open PyLean PyLean.CoreLibs.Cli Cn
open PyLean.TextLibs.Bd (T)

/-- `with f as v: ...`: the body gets what `__enter__` of f gives. -/
def withV {α : Type} (f : V) (m : V → L α) : L α := if plain f = true then lift (raise (noWithX f)) else do
  let v ← lift (call "with" [f])
  match ← tryL (m v) ["BaseException"] with
  | .inl e => do let _ ← lift (call "with end" [f, excObj e]); lift (raise e)
  | .inr v => do let _ ← lift (call "with end" [f, .none]); return v
def WithV {α : Type} (f : V) (A : V → S → R α → Prop) (w : World) (s : S) (y : R α) : Prop := (plain f = true → y = (.error (builtinX "TypeError" [] (cs "'" ++ (kindName f ++ cs "' object does not support the context manager protocol (missed __exit__ method)"))), s)) ∧
  (¬plain f = true → On (w.ask "with" [f] s) y fun v s => Caught (A v s) ["BaseException"] y (fun e s => On (w.ask "with end" [f, excObj e] s) y fun _ s => y = (.error e, s)) fun v s => On (w.ask "with end" [f, .none] s) y fun _ s => y = (.ok v, s))
theorem withV_iff {α : Type} {f : V} {A : V → S → R α → Prop} {m : V → L α} {w s y} (hA : ∀ v s r, A v s r ↔ Gives (m v) w s r) : WithV f A w s y ↔ Gives (withV f m) w s y := by
  unfold WithV withV; refine gives_if gives_raise ?_
  exact step_iff (fun _ h => on_iff h) fun v s => caught_iff (hA v _) (fun e s => step_iff (fun _ h => on_iff h) fun _ _ => gives_raise) fun v s => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure
abbrev osV : V := cls "os"

/-- _SharedMemoryTracker.__init__ (:1297-1299); a is self, name and segment_names. -/
def trackInit (a : V × V × Option V) : L V := do let l := dflt a.2.2 .none; let _ ← sets a.1 "shared_memory_context_name" a.2.1; if l = .none then do let d ← lift (newM 0 (V.list [])); let _ ← sets a.1 "segment_names" d; return V.none else do let _ ← sets a.1 "segment_names" l; return V.none
def TrackInitAt (a : V × V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ l, Arg a.2.2 .none l → Put a.1 "shared_memory_context_name" a.2.1 w s y fun s => (l = .none → NewIs (V.list []) s y fun d s => Put a.1 "segment_names" d w s y fun s => y = (.ok V.none, s)) ∧ (¬(l = .none) → Put a.1 "segment_names" l w s y fun s => y = (.ok V.none, s))
theorem trackInit_iff {a w s y} : TrackInitAt a w s y ↔ Gives (trackInit a) w s y := by unfold TrackInitAt trackInit; rw [one_iff fun _ => arg_iff]; cz

/-- register_segment (:1301-1304); a is self and segment_name. -/
def trackAdd (a : V × V) : L V := do let r ← lift (repA a.2); let g ← fn "getpid" [] []; let g ← lift (fmtA g); let _ ← fn "util.debug" [.str (cs "Register segment " ++ (r ++ (cs " in pid " ++ (g))))] []; let l ← rd a.1 "segment_names"; let _ ← me l "append" [a.2] []; return V.none
def TrackAddAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := RepW w y .whole a.2 s fun r s => On (w.ask "getpid" [] s []) y fun g s => FmtA g w s y fun g s => On (w.ask "util.debug" [.str (cs "Register segment " ++ (r ++ (cs " in pid " ++ (g))))] s []) y fun _ s => ReadP a.1 "segment_names" w s y fun l s => MethK l "append" [a.2] [] w s y fun _ s => y = (.ok V.none, s)
theorem trackAdd_iff {a w s y} : TrackAddAt a w s y ↔ Gives (trackAdd a) w s y := by unfold TrackAddAt trackAdd; cz

/-- destroy_segment (:1306-1313) -/
def trackDrop (a : V × V) : L V := do let r ← lift (repA a.2); let g ← fn "getpid" [] []; let g ← lift (fmtA g); let _ ← fn "util.debug" [.str (cs "Destroy segment " ++ (r ++ (cs " in pid " ++ (g))))] []; let l ← rd a.1 "segment_names"; let _ ← me l "remove" [a.2] []; let m ← fn "shared_memory.SharedMemory" [a.2] []; let _ ← me m "close" [] []; let _ ← me m "unlink" [] []; return V.none
def TrackDropAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := RepW w y .whole a.2 s fun r s => On (w.ask "getpid" [] s []) y fun g s => FmtA g w s y fun g s => On (w.ask "util.debug" [.str (cs "Destroy segment " ++ (r ++ (cs " in pid " ++ (g))))] s []) y fun _ s => ReadP a.1 "segment_names" w s y fun l s => MethK l "remove" [a.2] [] w s y fun _ s => On (w.ask "shared_memory.SharedMemory" [a.2] s []) y fun m s => MethK m "close" [] [] w s y fun _ s => MethK m "unlink" [] [] w s y fun _ s => y = (.ok V.none, s)
theorem trackDrop_iff {a w s y} : TrackDropAt a w s y ↔ Gives (trackDrop a) w s y := by unfold TrackDropAt trackDrop; cz

/-- unlink (:1315-1318) -/
def trackAll (o : V) : L V := do let l ← rd o "segment_names"; let l ← lift (call "[]" [l, V.list [cls "slice", .none, .none, .none]]); let _x ← forL l .none (fun _x i => do let _ ← me o "destroy_segment" [i] []; return V.none); return V.none
def TrackAllAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "segment_names" w s y fun l s => On (w.ask "[]" [l, V.list [cls "slice", .none, .none, .none]] s) y fun l s => For l .none (fun _x i s (z8 : R V) => MethK o "destroy_segment" [i] [] w s z8 fun _ s => z8 = (.ok V.none, s)) w s y fun _x s => y = (.ok V.none, s)
theorem trackAll_iff {o w s y} : TrackAllAt o w s y ↔ Gives (trackAll o) w s y := by unfold TrackAllAt trackAll; cz

/-- __del__ (:1320-1322) -/
def trackDel (o : V) : L V := do let c ← rd o "__class__"; let c ← rd c "__name__"; let c ← lift (fmtA c); let g ← fn "getpid" [] []; let g ← lift (fmtA g); let _ ← fn "util.debug" [.str (cs "Call " ++ (c ++ (cs ".__del__ in " ++ (g))))] []; let _ ← me o "unlink" [] []; return V.none
def TrackDelAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "__class__" w s y fun c s => ReadP c "__name__" w s y fun c s => FmtA c w s y fun c s => On (w.ask "getpid" [] s []) y fun g s => FmtA g w s y fun g s => On (w.ask "util.debug" [.str (cs "Call " ++ (c ++ (cs ".__del__ in " ++ (g))))] s []) y fun _ s => MethK o "unlink" [] [] w s y fun _ s => y = (.ok V.none, s)
theorem trackDel_iff {o w s y} : TrackDelAt o w s y ↔ Gives (trackDel o) w s y := by unfold TrackDelAt trackDel; cz

/-- __getstate__ (:1324-1325) -/
def trackGet (o : V) : L V := do let n ← rd o "shared_memory_context_name"; let l ← rd o "segment_names"; return (V.list [n, l])
def TrackGetAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "shared_memory_context_name" w s y fun n s => ReadP o "segment_names" w s y fun l s => y = (.ok (V.list [n, l]), s)
theorem trackGet_iff {o w s y} : TrackGetAt o w s y ↔ Gives (trackGet o) w s y := by unfold TrackGetAt trackGet; cz

/-- __setstate__ (:1327-1328); a is self and state. -/
def trackSet (a : V × V) : L V := do let f ← rd a.1 "__init__"; let l ← spread a.2; let _ ← app f l []; return V.none
def TrackSetAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := ReadP a.1 "__init__" w s y fun f s => Behind (SpreadAt a.2 w s) y fun l s => Called f l [] w s y fun _ s => y = (.ok V.none, s)
theorem trackSet_iff {a w s y} : TrackSetAt a w s y ↔ Gives (trackSet a) w s y := by unfold TrackSetAt trackSet; repeat' (first | cz1 | exact spread_iff | refine behind_iff (fun _ => spread_iff) fun _ _ => ?_)

structure InitArgs where
  self : V
  args : List V := []
  kwds : Names := []

/-- What follows the address (:1342-1344) -/
def sharedEnd (o d : V) : L V := do let d ← lift (fmtA d); let g ← fn "getpid" [] []; let g ← lift (fmtA g); let t ← fn "_SharedMemoryTracker" [.str (cs "shm_" ++ (d ++ (cs "_" ++ (g))))] []; let _ ← sets o "shared_memory_context" t; let g ← fn "getpid" [] []; let g ← lift (fmtA g); let _ ← fn "util.debug" [.str (cs "SharedMemoryServer started by pid " ++ (g))] []; return V.none
def SharedEndAt (o d : V) (w : World) (s : S) (y : R V) : Prop := FmtA d w s y fun d s => On (w.ask "getpid" [] s []) y fun g s => FmtA g w s y fun g s => On (w.ask "_SharedMemoryTracker" [.str (cs "shm_" ++ (d ++ (cs "_" ++ (g))))] s []) y fun t s => Put o "shared_memory_context" t w s y fun s => On (w.ask "getpid" [] s []) y fun g s => FmtA g w s y fun g s => On (w.ask "util.debug" [.str (cs "SharedMemoryServer started by pid " ++ (g))] s []) y fun _ s => y = (.ok V.none, s)
theorem sharedEnd_iff {o d w s y} : SharedEndAt o d w s y ↔ Gives (sharedEnd o d) w s y := by unfold SharedEndAt sharedEnd; cz

/-- SharedMemoryServer.__init__ (:1336-1344) -/
def sharedInit (a : InitArgs) : L V := do let _ ← fn "Server.__init__" (a.self :: a.args) a.kwds; let d ← rd a.self "address"; let b ← lift (isInst d "bytes"); if b = true then do let d ← fn "os.fsdecode" [d] []; sharedEnd a.self d else sharedEnd a.self d
def SharedInitAt (a : InitArgs) (w : World) (s : S) (y : R V) : Prop := On (w.ask "Server.__init__" (a.self :: a.args) s a.kwds) y fun _ s => ReadP a.self "address" w s y fun d s => IsInst d "bytes" w s y fun b s => (b = true → On (w.ask "os.fsdecode" [d] s []) y fun d s => SharedEndAt a.self d w s y) ∧ (¬(b = true) → SharedEndAt a.self d w s y)
theorem sharedInit_iff {a w s y} : SharedInitAt a w s y ↔ Gives (sharedInit a) w s y := by unfold SharedInitAt sharedInit; repeat' (first | cz1 | exact sharedEnd_iff | refine behind_iff (fun _ => sharedEnd_iff) fun _ _ => ?_)

/-- SharedMemoryServer.create (:1346-1354) -/
def sharedCreate (a : Create) : L V := do let r ← rd a.self "registry"; let e ← lift (itemGet r a.typeid); let p ← lift (lastM e); let b ← lift (Ut.hasT p (cs "_shared_memory_proxy")); if b = true then do let x ← rd a.self "shared_memory_context"; let v ← fn "Server.create" (a.self :: a.c :: a.typeid :: a.args) (setK "shared_memory_context" x a.kwds); return v else do let v ← fn "Server.create" (a.self :: a.c :: a.typeid :: a.args) a.kwds; return v
def SharedCreateAt (a : Create) (w : World) (s : S) (y : R V) : Prop := ReadP a.self "registry" w s y fun r s => ItemGet r a.typeid w s y fun e s => LastAt e w s y fun p s => Ut.HasT p (cs "_shared_memory_proxy") w s y fun b s => (b = true → ReadP a.self "shared_memory_context" w s y fun x s => On (w.ask "Server.create" (a.self :: a.c :: a.typeid :: a.args) s (setK "shared_memory_context" x a.kwds)) y fun v s => y = (.ok v, s)) ∧ (¬(b = true) → On (w.ask "Server.create" (a.self :: a.c :: a.typeid :: a.args) s a.kwds) y fun v s => y = (.ok v, s))
theorem sharedCreate_iff {a w s y} : SharedCreateAt a w s y ↔ Gives (sharedCreate a) w s y := by unfold SharedCreateAt sharedCreate; cz

/-- SharedMemoryServer.shutdown (:1356-1359); a is self and c. -/
def sharedShut (a : V × V) : L V := do let x ← rd a.1 "shared_memory_context"; let _ ← me x "unlink" [] []; let v ← fn "Server.shutdown" [a.1, a.2] []; return v
def SharedShutAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := ReadP a.1 "shared_memory_context" w s y fun x s => MethK x "unlink" [] [] w s y fun _ s => On (w.ask "Server.shutdown" [a.1, a.2] s []) y fun v s => y = (.ok v, s)
theorem sharedShut_iff {a w s y} : SharedShutAt a w s y ↔ Gives (sharedShut a) w s y := by unfold SharedShutAt sharedShut; cz

/-- track_segment (:1361-1363); a is self, c and segment_name. -/
def trackIt (a : V × V × V) : L V := do let x ← rd a.1 "shared_memory_context"; let _ ← me x "register_segment" [a.2.2] []; return V.none
def TrackItAt (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := ReadP a.1 "shared_memory_context" w s y fun x s => MethK x "register_segment" [a.2.2] [] w s y fun _ s => y = (.ok V.none, s)
theorem trackIt_iff {a w s y} : TrackItAt a w s y ↔ Gives (trackIt a) w s y := by unfold TrackItAt trackIt; cz

/-- release_segment (:1365-1368) -/
def releaseIt (a : V × V × V) : L V := do let x ← rd a.1 "shared_memory_context"; let _ ← me x "destroy_segment" [a.2.2] []; return V.none
def ReleaseItAt (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := ReadP a.1 "shared_memory_context" w s y fun x s => MethK x "destroy_segment" [a.2.2] [] w s y fun _ s => y = (.ok V.none, s)
theorem releaseIt_iff {a w s y} : ReleaseItAt a w s y ↔ Gives (releaseIt a) w s y := by unfold ReleaseItAt releaseIt; cz

/-- list_segments (:1370-1373) -/
def listThem (a : V × V) : L V := do let x ← rd a.1 "shared_memory_context"; let l ← rd x "segment_names"; return l
def ListThemAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := ReadP a.1 "shared_memory_context" w s y fun x s => ReadP x "segment_names" w s y fun l s => y = (.ok l, s)
theorem listThem_iff {a w s y} : ListThemAt a w s y ↔ Gives (listThem a) w s y := by unfold ListThemAt listThem; cz

/-- The end (:1397-1398) -/
def sharedMgrEnd (a : InitArgs) : L V := do let _ ← fn "BaseManager.__init__" (a.self :: a.args) a.kwds; let c ← rd a.self "__class__"; let c ← rd c "__name__"; let c ← lift (fmtA c); let g ← fn "getpid" [] []; let g ← lift (fmtA g); let _ ← fn "util.debug" [.str (c ++ (cs " created by pid " ++ (g)))] []; return V.none
def SharedMgrEndAt (a : InitArgs) (w : World) (s : S) (y : R V) : Prop := On (w.ask "BaseManager.__init__" (a.self :: a.args) s a.kwds) y fun _ s => ReadP a.self "__class__" w s y fun c s => ReadP c "__name__" w s y fun c s => FmtA c w s y fun c s => On (w.ask "getpid" [] s []) y fun g s => FmtA g w s y fun g s => On (w.ask "util.debug" [.str (c ++ (cs " created by pid " ++ (g)))] s []) y fun _ s => y = (.ok V.none, s)
theorem sharedMgrEnd_iff {a w s y} : SharedMgrEndAt a w s y ↔ Gives (sharedMgrEnd a) w s y := by unfold SharedMgrEndAt sharedMgrEnd; cz

/-- SharedMemoryManager.__init__ (:1388-1398) -/
def sharedMgrInit (a : InitArgs) : L V := do let n ← rd osV "name"; let b ← lift (eqM n (.str (cs "posix"))); do if (← is b) = true then do let _ ← fn "import" [st "resource_tracker"] []; let _ ← fn "resource_tracker.ensure_running" [] []; sharedMgrEnd a else sharedMgrEnd a
def SharedMgrInitAt (a : InitArgs) (w : World) (s : S) (y : R V) : Prop := ReadP osV "name" w s y fun n s => Compared n (.str (cs "posix")) w s y fun b s => Truth b w s y fun b9 s => (b9 = true → On (w.ask "import" [st "resource_tracker"] s []) y fun _ s => On (w.ask "resource_tracker.ensure_running" [] s []) y fun _ s => SharedMgrEndAt a w s y) ∧ (¬b9 = true → SharedMgrEndAt a w s y)
theorem sharedMgrInit_iff {a w s y} : SharedMgrInitAt a w s y ↔ Gives (sharedMgrInit a) w s y := by unfold SharedMgrInitAt sharedMgrInit; repeat' (first | cz1 | exact sharedMgrEnd_iff | refine behind_iff (fun _ => sharedMgrEnd_iff) fun _ _ => ?_)

/-- SharedMemoryManager.__del__ (:1400-1401) -/
def sharedMgrDel (o : V) : L V := do let c ← rd o "__class__"; let c ← rd c "__name__"; let c ← lift (fmtA c); let g ← fn "getpid" [] []; let g ← lift (fmtA g); let _ ← fn "util.debug" [.str (c ++ (cs ".__del__ by pid " ++ (g)))] []; return V.none
def SharedMgrDelAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "__class__" w s y fun c s => ReadP c "__name__" w s y fun c s => FmtA c w s y fun c s => On (w.ask "getpid" [] s []) y fun g s => FmtA g w s y fun g s => On (w.ask "util.debug" [.str (c ++ (cs ".__del__ by pid " ++ (g)))] s []) y fun _ s => y = (.ok V.none, s)
theorem sharedMgrDel_iff {o w s y} : SharedMgrDelAt o w s y ↔ Gives (sharedMgrDel o) w s y := by unfold SharedMgrDelAt sharedMgrDel; cz

/-- SharedMemoryManager.get_server (:1403-1414) -/
def sharedServer (o : V) : L V := do let v ← rd o "_state"; let v ← rd v "value"; let b ← lift (Ut.neM v (.int 0)); do if (← is b) = true then do let v ← rd o "_state"; let v ← rd v "value"; let b ← lift (eqM v (.int 1)); do if (← is b) = true then fail (builtinX "ProcessError" [] (cs "Already started SharedMemoryServer")) else do let v ← rd o "_state"; let v ← rd v "value"; let b ← lift (eqM v (.int 2)); do if (← is b) = true then fail (builtinX "ProcessError" [] (cs "SharedMemoryManager has shut down")) else do let v ← rd o "_state"; let v ← rd v "value"; let r ← lift (repA v); fail (builtinX "ProcessError" [] (cs "Unknown state " ++ (r))) else do let f ← rd o "_Server"; let r ← rd o "_registry"; let a ← rd o "_address"; let k ← rd o "_authkey"; let z ← rd o "_serializer"; let v ← app f [r, a, k, z] []; return v
def SharedServerAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_state" w s y fun v s => ReadP v "value" w s y fun v s => NotSame v (.int 0) w s y fun b s => Truth b w s y fun b12 s => (b12 = true → ReadP o "_state" w s y fun v s => ReadP v "value" w s y fun v s => Compared v (.int 1) w s y fun b s => Truth b w s y fun b11 s => (b11 = true → y = (.error (builtinX "ProcessError" [] (cs "Already started SharedMemoryServer")), s)) ∧ (¬b11 = true → ReadP o "_state" w s y fun v s => ReadP v "value" w s y fun v s => Compared v (.int 2) w s y fun b s => Truth b w s y fun b10 s => (b10 = true → y = (.error (builtinX "ProcessError" [] (cs "SharedMemoryManager has shut down")), s)) ∧ (¬b10 = true → ReadP o "_state" w s y fun v s => ReadP v "value" w s y fun v s => RepW w y .whole v s fun r s => y = (.error (builtinX "ProcessError" [] (cs "Unknown state " ++ (r))), s)))) ∧ (¬b12 = true → ReadP o "_Server" w s y fun f s => ReadP o "_registry" w s y fun r s => ReadP o "_address" w s y fun a s => ReadP o "_authkey" w s y fun k s => ReadP o "_serializer" w s y fun z s => Called f [r, a, k, z] [] w s y fun v s => y = (.ok v, s))
theorem sharedServer_iff {o w s y} : SharedServerAt o w s y ↔ Gives (sharedServer o) w s y := by unfold SharedServerAt sharedServer; cz

/-- The message about the block m (:1421-1425) -/
def tellBlock (c m : V) : L V := do match ← tryL (do let n ← rd m "name"; let _ ← fn "dispatch" [c, .none, (.str (cs "track_segment")), V.list [n]] []; return V.none) ["BaseException"] with | .inl e => (do let _ ← me m "unlink" [] (handling e); fail (e)) | .inr _v => (return m)
def TellBlockAt (c m : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z13 : R V => ReadP m "name" w s z13 fun n s => On (w.ask "dispatch" [c, .none, (.str (cs "track_segment")), V.list [n]] s []) z13 fun _ s => z13 = (.ok V.none, s)) ["BaseException"] y (fun e s => MethK m "unlink" [] (handling e) w s y fun _ s => y = (.error (e), s)) fun _v s => y = (.ok m, s)
theorem tellBlock_iff {c m w s y} : TellBlockAt c m w s y ↔ Gives (tellBlock c m) w s y := by unfold TellBlockAt tellBlock; cz

/-- The message about the list m (:1433-1437) -/
def tellList (c m : V) : L V := do match ← tryL (do let h ← rd m "shm"; let n ← rd h "name"; let _ ← fn "dispatch" [c, .none, (.str (cs "track_segment")), V.list [n]] []; return V.none) ["BaseException"] with | .inl e => (do let h ← rd m "shm"; let _ ← me h "unlink" [] (handling e); fail (e)) | .inr _v => (return m)
def TellListAt (c m : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z14 : R V => ReadP m "shm" w s z14 fun h s => ReadP h "name" w s z14 fun n s => On (w.ask "dispatch" [c, .none, (.str (cs "track_segment")), V.list [n]] s []) z14 fun _ s => z14 = (.ok V.none, s)) ["BaseException"] y (fun e s => ReadP m "shm" w s y fun h s => MethK h "unlink" [] (handling e) w s y fun _ s => y = (.error (e), s)) fun _v s => y = (.ok m, s)
theorem tellList_iff {c m w s y} : TellListAt c m w s y ↔ Gives (tellList c m) w s y := by unfold TellListAt tellList; cz

/-- SharedMemory (:1416-1426); a is self and size. -/
def sharedBlock (a : V × V) : L V := do let c ← rd a.1 "_Client"; let d ← rd a.1 "_address"; let k ← rd a.1 "_authkey"; let c ← app c [d] [(cs "authkey", k)]; withV c fun c => (do let m ← fn "shared_memory.SharedMemory" [.none] [(cs "create", (.bool true)), (cs "size", a.2)]; tellBlock c m)
def SharedBlockAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := ReadP a.1 "_Client" w s y fun c s => ReadP a.1 "_address" w s y fun d s => ReadP a.1 "_authkey" w s y fun k s => Called c [d] [(cs "authkey", k)] w s y fun c s => WithV c (fun c s z => On (w.ask "shared_memory.SharedMemory" [.none] s [(cs "create", (.bool true)), (cs "size", a.2)]) z fun m s => TellBlockAt c m w s z) w s y
theorem sharedBlock_iff {a w s y} : SharedBlockAt a w s y ↔ Gives (sharedBlock a) w s y := by unfold SharedBlockAt sharedBlock; cz; exact withV_iff fun _ _ _ => by repeat' (first | cz1 | exact tellBlock_iff)

/-- ShareableList (:1428-1438); a is self and sequence. -/
def sharedList (a : V × V) : L V := do let c ← rd a.1 "_Client"; let d ← rd a.1 "_address"; let k ← rd a.1 "_authkey"; let c ← app c [d] [(cs "authkey", k)]; withV c fun c => (do let m ← fn "shared_memory.ShareableList" [a.2] []; tellList c m)
def SharedListAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := ReadP a.1 "_Client" w s y fun c s => ReadP a.1 "_address" w s y fun d s => ReadP a.1 "_authkey" w s y fun k s => Called c [d] [(cs "authkey", k)] w s y fun c s => WithV c (fun c s z => On (w.ask "shared_memory.ShareableList" [a.2] s []) z fun m s => TellListAt c m w s z) w s y
theorem sharedList_iff {a w s y} : SharedListAt a w s y ↔ Gives (sharedList a) w s y := by unfold SharedListAt sharedList; cz; exact withV_iff fun _ _ _ => by repeat' (first | cz1 | exact tellList_iff)

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs
