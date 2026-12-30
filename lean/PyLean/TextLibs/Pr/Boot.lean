import PyLean.TextLibs.Pr.Proc

/-! Lib/multiprocessing/process.py, CPython 3.15.2: BaseProcess.__repr__ and _bootstrap(), AuthenticationString, _ParentProcess and _MainProcess (:266-422), with their laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Pr

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### __repr__ (:266-293) -/
/-- The exit code, None when there is none to show, and the status -/
def statusOf (o : V) : L (V × T) := do
  if o = (← lift (gP "_current_process")) then return (.none, cs "started") else do
    if (← is (← rd o "_closed")) = true then return (.none, cs "closed") else do
      let i ← rd o "_parent_pid"; let j ← fn "os.getpid"
      if (← is (← lift (neM i j))) = true then return (.none, cs "unknown") else do
        if (← rd o "_popen") = .none then return (.none, cs "initial") else do let r ← me (← rd o "_popen") "poll"; if r = .none then return (.none, cs "started") else return (r, cs "stopped")
def StatusOf (o : V) (w : World) (s : S) (y : R (V × T)) : Prop := GPAt "_current_process" s y fun c s => (o = c → y = (.ok (.none, cs "started"), s)) ∧ (¬o = c → ReadP o "_closed" w s y fun d s => Truth d w s y fun b s => (b = true → y = (.ok (.none, cs "closed"), s)) ∧
  (¬b = true → ReadP o "_parent_pid" w s y fun i s => On (w.ask "os.getpid" [] s) y fun j s => NotSame i j w s y fun e s => Truth e w s y fun b s => (b = true → y = (.ok (.none, cs "unknown"), s)) ∧
    (¬b = true → ReadP o "_popen" w s y fun p s => (p = .none → y = (.ok (.none, cs "initial"), s)) ∧ (¬p = .none → ReadP o "_popen" w s y fun p s => MethK p "poll" [] [] w s y fun r s => (r = .none → y = (.ok (.none, cs "started"), s)) ∧ (¬r = .none → y = (.ok (r, cs "stopped"), s))))))
theorem statusOf_iff {o w s y} : StatusOf o w s y ↔ Gives (statusOf o) w s y := by unfold StatusOf statusOf; pk
/-- `' '.join(l)` between '<' and '>'; the first member is the name of the class, whatever it is. -/
def shown (c : V) (l : List T) : L V := match c with
  | .str t => return .str (cs "<" ++ ((l.foldl (fun a x => a ++ (cs " " ++ x)) t) ++ cs ">")) | v => if isObj v = true then fail badShape else fail (typeX (cs "sequence item 0: expected str instance, " ++ (kindName v ++ cs " found")))
def Shown (c : V) (l : List T) (s : S) (y : R V) : Prop := (∀ t, c = .str t → y = (.ok (.str (cs "<" ++ ((l.foldl (fun a x => a ++ (cs " " ++ x)) t) ++ cs ">"))), s)) ∧ ((∀ t, c ≠ .str t) → (isObj c = true → y = (.error badShape, s)) ∧
  (¬isObj c = true → y = (.error (typeX (cs "sequence item 0: expected str instance, " ++ (kindName c ++ cs " found"))), s)))
theorem shown_iff {c l} {w : World} {s y} : Shown c l s y ↔ Gives (shown c l) w s y := by
  unfold Shown shown; cases c with
  | str t => exact Iff.trans ⟨fun g => g.1 t rfl, fun g => ⟨fun _ e => (by cases e; exact g), fun n => absurd rfl (n t)⟩⟩ gives_pure
  | _ => exact Iff.trans ⟨fun g => g.2 fun _ e => (by cases e), fun g => ⟨fun _ e => (by cases e), fun _ => g⟩⟩ (gives_if gives_raise gives_raise)
/-- The end: 'daemon' when self.daemon is true -/
def reprEnd (o c : V) (l : List T) : L V := do if (← is (← rd o "daemon")) = true then shown c (l ++ [cs "daemon"]) else shown c l
def ReprEnd (o c : V) (l : List T) (w : World) (s : S) (y : R V) : Prop := ReadP o "daemon" w s y fun d s => Truth d w s y fun b s => (b = true → Shown c (l ++ [cs "daemon"]) s y) ∧ (¬b = true → Shown c l s y)
theorem reprEnd_iff {o c l w s y} : ReprEnd o c l w s y ↔ Gives (reprEnd o c l) w s y := by unfold ReprEnd reprEnd; pk <;> exact shown_iff
/-- parent, the status st and the exit code x -/
def reprTail (o c x : V) (st : T) (l : List T) : L V := do
  let p ← lift (pctStr (← rd o "_parent_pid")); let l := l ++ [cs "parent=" ++ p, st]
  if x = .none then reprEnd o c l else do let e ← lift (pctStr (← me (cls "_exitcode_to_name") "get" [x, x])); reprEnd o c (l ++ [cs "exitcode=" ++ e])
def ReprTail (o c x : V) (st : T) (l : List T) (w : World) (s : S) (y : R V) : Prop := ReadP o "_parent_pid" w s y fun p s => PctStr p w s y fun p s => (x = .none → ReprEnd o c (l ++ [cs "parent=" ++ p, st]) w s y) ∧
  (¬x = .none → MethK (.meth (cs "_exitcode_to_name")) "get" [x, x] [] w s y fun e s => PctStr e w s y fun e s => ReprEnd o c (l ++ [cs "parent=" ++ p, st] ++ [cs "exitcode=" ++ e]) w s y)
theorem reprTail_iff {o c x st l w s y} : ReprTail o c x st l w s y ↔ Gives (reprTail o c x st l) w s y := by
  unfold ReprTail reprTail; pk; refine step_iff (fun _ h => pctStr_iff h) fun _ _ => ?_; refine gives_if reprEnd_iff ?_; pk; exact step_iff (fun _ h => pctStr_iff h) fun _ _ => reprEnd_iff
def reprM (o : V) : L V := do
  let (x, st) ← statusOf o; let c ← rd (← fn "type" [o]) "__name__"; let n ← lift (pctRep (← rd o "_name"))
  if (← rd o "_popen") = .none then reprTail o c x st [cs "name=" ++ n] else do let i ← lift (pctStr (← rd (← rd o "_popen") "pid")); reprTail o c x st [cs "name=" ++ n, cs "pid=" ++ i]
def ReprAt (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (StatusOf o w s) y fun q s => On (w.ask "type" [o] s) y fun c s => ReadP c "__name__" w s y fun c s => ReadP o "_name" w s y fun n s => PctRep n w s y fun n s => ReadP o "_popen" w s y fun p s =>
  (p = .none → ReprTail o c q.1 q.2 [cs "name=" ++ n] w s y) ∧ (¬p = .none → ReadP o "_popen" w s y fun p s => ReadP p "pid" w s y fun i s => PctStr i w s y fun i s => ReprTail o c q.1 q.2 [cs "name=" ++ n, cs "pid=" ++ i] w s y)
theorem reprM_iff {o w s y} : ReprAt o w s y ↔ Gives (reprM o) w s y := by
  unfold ReprAt reprM; refine behind_iff (fun _ => statusOf_iff) fun _ _ => ?_; pk; refine step_iff (fun _ h => pctRep_iff h) fun _ _ => ?_; pk
  · exact reprTail_iff
  · exact step_iff (fun _ h => pctStr_iff h) fun _ _ => reprTail_iff

/-! ### _bootstrap and _after_fork (:297-346) -/
/-- The first statements: the start method, a new counter and a new set of children, and self as the current process -/
def bootNow (o p : V) : L V := do
  let c ← fn "itertools.count" [.int 1]; let _ ← lift (setP "_process_counter" c); let k ← fn "set"; let _ ← lift (setP "_children" k); let _ ← fn "util._close_stdin"; let _ ← lift (gP "_current_process"); let _ ← lift (setP "_current_process" o)
  let q ← fn "_ParentProcess" [← rd o "_parent_name", ← rd o "_parent_pid", p]; let _ ← lift (setP "_parent_process" q)
  if (← is (← rd (cls "threading") "_HAVE_THREAD_NATIVE_ID")) = true then do let _ ← me (← fn "threading.main_thread") "_set_native_id"; return .none else return .none
def BootNow (o p : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "itertools.count" [.int 1] s) y fun c s => PutP "_process_counter" c s fun s => On (w.ask "set" [] s) y fun k s => PutP "_children" k s fun s => On (w.ask "util._close_stdin" [] s) y fun _ s =>
  GPAt "_current_process" s y fun _ s => PutP "_current_process" o s fun s => ReadP o "_parent_name" w s y fun n s => ReadP o "_parent_pid" w s y fun i s => On (w.ask "_ParentProcess" [n, i, p] s) y fun q s => PutP "_parent_process" q s fun s =>
  ReadP (.meth (cs "threading")) "_HAVE_THREAD_NATIVE_ID" w s y fun h s => Truth h w s y fun b s => (b = true → On (w.ask "threading.main_thread" [] s) y fun t s => MethK t "_set_native_id" [] [] w s y fun _ s => y = (.ok .none, s)) ∧ (¬b = true → y = (.ok .none, s))
theorem bootNow_iff {o p w s y} : BootNow o p w s y ↔ Gives (bootNow o p) w s y := by unfold BootNow bootNow; pk
/-- The rest of the block of try; the exit code is 0. -/
def bootRun (o p : V) : L V := do let _ ← bootNow o p; let _ ← me o "_after_fork"; let _ ← fn "util.info" [.str (cs "child process calling self.run()")]; let _ ← me o "run"; return .int 0
def BootRun (o p : V) (w : World) (s : S) (y : R V) : Prop := Behind (BootNow o p w s) y fun _ s => MethK o "_after_fork" [] [] w s y fun _ s => On (w.ask "util.info" [.str (cs "child process calling self.run()")] s) y fun _ s => MethK o "run" [] [] w s y fun _ s => y = (.ok (.int 0), s)
theorem bootRun_iff {o p w s y} : BootRun o p w s y ↔ Gives (bootRun o p) w s y := by unfold BootRun bootRun; refine behind_iff (fun _ => bootNow_iff) fun _ _ => ?_; pk
def bootTry (o p : V) : L V := do
  if (← rd o "_start_method") = .none then bootRun o p else do let _ ← fn "context._force_start_method" [← rd o "_start_method"]; bootRun o p
def BootTry (o p : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_start_method" w s y fun m s => (m = .none → BootRun o p w s y) ∧ (¬m = .none → ReadP o "_start_method" w s y fun m s => On (w.ask "context._force_start_method" [m] s) y fun _ s => BootRun o p w s y)
theorem bootTry_iff {o p w s y} : BootTry o p w s y ↔ Gives (bootTry o p) w s y := by unfold BootTry bootTry; pk <;> exact bootRun_iff
/-- `except SystemExit as e`: the exit code; e.code is read again each time. -/
def codeOf (e : X) : L V := do
  if (← fn "exc.code" [excObj e] (handling e)) = .none then return .int 0 else do
    let c ← fn "exc.code" [excObj e] (handling e)
    if (numOf c).isSome = true then do let v ← fn "exc.code" [excObj e] (handling e); return v
    else do let f ← rd (← rd (cls "sys") "stderr") "write"; let c ← fn "exc.code" [excObj e] (handling e); let t ← lift (strA c); let _ ← app f [.str (t ++ cs "\n")] (handling e); return .int 1
def CodeOf (e : X) (w : World) (s : S) (y : R V) : Prop := On (w.ask "exc.code" [excObj e] s (handling e)) y fun c s => (c = .none → y = (.ok (.int 0), s)) ∧ (¬c = .none → On (w.ask "exc.code" [excObj e] s (handling e)) y fun c s =>
  ((numOf c).isSome = true → On (w.ask "exc.code" [excObj e] s (handling e)) y fun v s => y = (.ok v, s)) ∧ (¬(numOf c).isSome = true → ReadP (.meth (cs "sys")) "stderr" w s y fun f s => ReadP f "write" w s y fun f s => On (w.ask "exc.code" [excObj e] s (handling e)) y fun c s =>
    StrA c w s y fun t s => Called f [.str (t ++ cs "\n")] (handling e) w s y fun _ s => y = (.ok (.int 1), s)))
theorem codeOf_iff {e w s y} : CodeOf e w s y ↔ Gives (codeOf e) w s y := by unfold CodeOf codeOf; pk
/-- `except:`: the traceback is printed. -/
def failed (o : V) (e : X) : L V := do
  let _ ← fn "import" [.str (cs "traceback")] (handling e); let f ← rd (← rd (cls "sys") "stderr") "write"; let t ← lift (pctStr (← rd o "name"))
  let _ ← app f [.str (cs "Process " ++ (t ++ cs ":\n"))] (handling e); let _ ← fn "traceback.print_exc" [] (handling e); return .int 1
def Failed (o : V) (e : X) (w : World) (s : S) (y : R V) : Prop := On (w.ask "import" [.str (cs "traceback")] s (handling e)) y fun _ s => ReadP (.meth (cs "sys")) "stderr" w s y fun f s => ReadP f "write" w s y fun f s => ReadP o "name" w s y fun n s => PctStr n w s y fun t s =>
  Called f [.str (cs "Process " ++ (t ++ cs ":\n"))] (handling e) w s y fun _ s => On (w.ask "traceback.print_exc" [] s (handling e)) y fun _ s => y = (.ok (.int 1), s)
theorem failed_iff {o e w s y} : Failed o e w s y ↔ Gives (failed o e) w s y := by unfold Failed failed; pk; refine step_iff (fun _ h => pctStr_iff h) fun _ _ => ?_; pk
/-- The finally clause; x is the exit code, none when it was not set; one that is no int, which only a code that changes between two readings can be, is NOT THE SHAPE; and h names the exception that is handled. -/
def bootEnd (x : Option V) (h : Names) : L V := do
  let _ ← fn "threading._shutdown" [] h
  match x with
  | none => fail (builtinX "UnboundLocalError" ["NameError"] (cs "cannot access local variable 'exitcode' where it is not associated with a value"))
  | some v => do let i ← lift (intL v); let t ← lift (strA (.int i)); let _ ← fn "util.info" [.str (cs "process exiting with exitcode " ++ t)] h; let _ ← fn "util._flush_std_streams" [] h; return .none
def BootEnd (x : Option V) (h : Names) (w : World) (s : S) (y : R V) : Prop := On (w.ask "threading._shutdown" [] s h) y fun _ s => (x = none → y = (.error (builtinX "UnboundLocalError" ["NameError"] (cs "cannot access local variable 'exitcode' where it is not associated with a value")), s)) ∧
  ∀ v, x = some v → IntIs v s y fun i s => StrA (.int i) w s y fun t s => On (w.ask "util.info" [.str (cs "process exiting with exitcode " ++ t)] s h) y fun _ s => On (w.ask "util._flush_std_streams" [] s h) y fun _ s => y = (.ok .none, s)
theorem bootEnd_iff {x h w s y} : BootEnd x h w s y ↔ Gives (bootEnd x h) w s y := by
  unfold BootEnd bootEnd; refine step_iff (fun _ h => on_iff h) fun _ _ => ?_
  cases x with
  | none => exact Iff.trans ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, fun _ e => by cases e⟩⟩ gives_raise
  | some i => refine Iff.trans ⟨fun g => g.2 i rfl, fun g => ⟨fun e => (by cases e), fun _ e => by cases e; exact g⟩⟩ ?_; refine step_iff (fun _ h => intL_iff h) fun _ _ => ?_; pk
/-- The try statement ends with the exit code v, or with the exception e of an except clause, before which exitcode was x. -/
def bootOut (x : Option V) (m : L V) : L V := do
  match ← tryL m ["BaseException"] with | .inl e => do let _ ← bootEnd x (handling e); fail e | .inr v => do let _ ← bootEnd (some v) []; return v
def BootOut (x : Option V) (A : R V → Prop) (w : World) (y : R V) : Prop := Caught A ["BaseException"] y (fun e s => Behind (BootEnd x (handling e) w s) y fun _ s => y = (.error e, s)) fun v s => Behind (BootEnd (some v) [] w s) y fun _ s => y = (.ok v, s)
theorem bootOut_iff {x m w s y} {A : R V → Prop} (h : ∀ r, A r ↔ Gives m w s r) : BootOut x A w y ↔ Gives (bootOut x m) w s y := by
  unfold BootOut bootOut; exact caught_iff h (fun _ _ => behind_iff (fun _ => bootEnd_iff) fun _ _ => gives_raise) fun _ _ => behind_iff (fun _ => bootEnd_iff) fun _ _ => gives_pure
/-- a is self and parent_sentinel. -/
def boot (a : V × Option V) : L V := do
  let _ ← fn "import" [.str (cs "."), V.list [.str (cs "util"), .str (cs "context")]]
  match ← tryL (bootTry a.1 (dflt a.2 .none)) ["BaseException"] with
  | .inr v => bootOut none (return v)
  | .inl e => if e.is "SystemExit" = true then bootOut none (codeOf e) else bootOut (some (.int 1)) (failed a.1 e)
def BootAt (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ p, Arg a.2 .none p → On (w.ask "import" [.str (cs "."), V.list [.str (cs "util"), .str (cs "context")]] s) y fun _ s => Caught (BootTry a.1 p w s) ["BaseException"] y
  (fun e s => (e.is "SystemExit" = true → BootOut none (CodeOf e w s) w y) ∧ (¬e.is "SystemExit" = true → BootOut (some (.int 1)) (Failed a.1 e w s) w y)) fun v s => BootOut none (fun r => r = (.ok v, s)) w y
theorem boot_iff {a w s y} : BootAt a w s y ↔ Gives (boot a) w s y := by
  unfold BootAt boot; rw [one_iff fun _ => arg_iff]; refine step_iff (fun _ h => on_iff h) fun _ _ => ?_
  exact caught_iff (fun _ => bootTry_iff) (fun _ _ => gives_if (bootOut_iff fun _ => codeOf_iff) (bootOut_iff fun _ => failed_iff)) fun _ _ => bootOut_iff fun _ => gives_pure
def forked (_ : Unit) : L V := do let _ ← fn "import" [.str (cs "."), V.list [.str (cs "util")]]; let _ ← fn "util._finalizer_registry.clear"; let _ ← fn "util._run_after_forkers"; return .none
def ForkedAt (_ : Unit) (w : World) (s : S) (y : R V) : Prop := On (w.ask "import" [.str (cs "."), V.list [.str (cs "util")]] s) y fun _ s => On (w.ask "util._finalizer_registry.clear" [] s) y fun _ s => On (w.ask "util._run_after_forkers" [] s) y fun _ s => y = (.ok .none, s)
theorem forked_iff {a w s y} : ForkedAt a w s y ↔ Gives (forked a) w s y := by unfold ForkedAt forked; pk

/-! ### AuthenticationString, _ParentProcess and _MainProcess (:353-422) -/
/-- AuthenticationString.__reduce__(); t is what is in self. -/
def keyReduce (t : T) : L V := do
  let f ← fn "import" [.str (cs "context"), V.list [.str (cs "get_spawning_popen")]]
  if (← app f []) = .none then fail (builtinX "TypeError" [] (cs "Pickling an AuthenticationString object is disallowed for security reasons")) else return V.list [cls "AuthenticationString", V.list [bytesV t]]
def KeyReduceAt (t : T) (w : World) (s : S) (y : R V) : Prop := On (w.ask "import" [.str (cs "context"), V.list [.str (cs "get_spawning_popen")]] s) y fun f s => Called f [] [] w s y fun p s =>
  (p = .none → y = (.error (builtinX "TypeError" [] (cs "Pickling an AuthenticationString object is disallowed for security reasons")), s)) ∧ (¬p = .none → y = (.ok (V.list [.meth (cs "AuthenticationString"), V.list [bytesV t]]), s))
theorem keyReduce_iff {a w s y} : KeyReduceAt a w s y ↔ Gives (keyReduce a) w s y := by unfold KeyReduceAt keyReduce; pk
/-- _ParentProcess.__init__(); a is self, name, pid and sentinel. -/
def parentInit (a : V × V × V × V) : L V := do
  let _ ← sets a.1 "_identity" (V.list []); let _ ← sets a.1 "_name" a.2.1; let _ ← sets a.1 "_pid" a.2.2.1; let _ ← sets a.1 "_parent_pid" .none; let _ ← sets a.1 "_popen" .none; let _ ← sets a.1 "_closed" (.bool false); let _ ← sets a.1 "_sentinel" a.2.2.2
  let d ← lift newD; let _ ← sets a.1 "_config" d; return .none
def ParentInitAt (a : V × V × V × V) (w : World) (s : S) (y : R V) : Prop := Put a.1 "_identity" (V.list []) w s y fun s => Put a.1 "_name" a.2.1 w s y fun s => Put a.1 "_pid" a.2.2.1 w s y fun s => Put a.1 "_parent_pid" .none w s y fun s =>
  Put a.1 "_popen" .none w s y fun s => Put a.1 "_closed" (.bool false) w s y fun s => Put a.1 "_sentinel" a.2.2.2 w s y fun s => NewD s y fun d s => Put a.1 "_config" d w s y fun s => y = (.ok .none, s)
theorem parentInit_iff {a w s y} : ParentInitAt a w s y ↔ Gives (parentInit a) w s y := by unfold ParentInitAt parentInit; pk
/-- `wait([self._sentinel], timeout=t)` with the function that is imported -/
def waitFor1 (o t : V) : L V := do
  let f ← fn "import" [.str (cs "multiprocessing.connection"), V.list [.str (cs "wait")]]; let x ← rd o "_sentinel"; let l ← lift (newOf [x]); let v ← app f [l] [(cs "timeout", t)]; return v
def WaitFor1 (o t : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "import" [.str (cs "multiprocessing.connection"), V.list [.str (cs "wait")]] s) y fun f s => ReadP o "_sentinel" w s y fun x s => NewOf [x] s y fun l s => Called f [l] [(cs "timeout", t)] w s y fun v s => y = (.ok v, s)
theorem waitFor1_iff {o t w s y} : WaitFor1 o t w s y ↔ Gives (waitFor1 o t) w s y := by unfold WaitFor1 waitFor1; pk
def parentAlive (o : V) : L V := do let b ← is (← waitFor1 o (.int 0)); return .bool (!b)
def ParentAliveAt (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (WaitFor1 o (.int 0) w s) y fun v s => Truth v w s y fun b s => y = (.ok (.bool (!b)), s)
theorem parentAlive_iff {a w s y} : ParentAliveAt a w s y ↔ Gives (parentAlive a) w s y := by unfold ParentAliveAt parentAlive; refine behind_iff (fun _ => waitFor1_iff) fun _ _ => ?_; pk
/-- a is self and timeout. -/
def parentJoin (a : V × Option V) : L V := do let _ ← waitFor1 a.1 (dflt a.2 .none); return .none
def ParentJoinAt (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ t, Arg a.2 .none t → Behind (WaitFor1 a.1 t w s) y fun _ s => y = (.ok .none, s)
theorem parentJoin_iff {a w s y} : ParentJoinAt a w s y ↔ Gives (parentJoin a) w s y := by unfold ParentJoinAt parentJoin; rw [one_iff fun _ => arg_iff]; exact behind_iff (fun _ => waitFor1_iff) fun _ _ => gives_pure
/-- The dict of the main process with the key k -/
def mainConfig (k : V) : V := .dict (V.list [V.list [st "authkey", k], V.list [st "semprefix", st "/mp"]])
def newC (k : V) : M V := newM 0 (mainConfig k)
def NewC {β : Type} (k : V) (s : S) (_ : R β) (K : V → S → Prop) : Prop := K (newV s 0 (.dict (V.list [V.list [st "authkey", k], V.list [st "semprefix", st "/mp"]]))) s
theorem newC_iff {β : Type} {c} {w : World} {s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : NewC c s y K ↔ y = Then (newC c w s) k := h _ _
def mainInit (o : V) : L V := do
  let _ ← sets o "_identity" (V.list []); let _ ← sets o "_name" (.str (cs "MainProcess")); let _ ← sets o "_parent_pid" .none; let _ ← sets o "_popen" .none; let _ ← sets o "_closed" (.bool false)
  let k ← fn "AuthenticationString" [← fn "os.urandom" [.int 32]]; let d ← lift (newC k); let _ ← sets o "_config" d; return .none
def MainInitAt (o : V) (w : World) (s : S) (y : R V) : Prop := Put o "_identity" (V.list []) w s y fun s => Put o "_name" (.str (cs "MainProcess")) w s y fun s => Put o "_parent_pid" .none w s y fun s => Put o "_popen" .none w s y fun s => Put o "_closed" (.bool false) w s y fun s =>
  On (w.ask "os.urandom" [.int 32] s) y fun r s => On (w.ask "AuthenticationString" [r] s) y fun k s => NewC k s y fun d s => Put o "_config" d w s y fun s => y = (.ok .none, s)
theorem mainInit_iff {a w s y} : MainInitAt a w s y ↔ Gives (mainInit a) w s y := by unfold MainInitAt mainInit; pk; refine step_iff (fun _ h => newC_iff h) fun _ _ => ?_; pk
def mainClose (_ : V) : L V := return .none
def MainCloseAt (_ : V) (_ : World) (s : S) (y : R V) : Prop := y = (.ok .none, s)
theorem mainClose_iff {a w s y} : MainCloseAt a w s y ↔ Gives (mainClose a) w s y := gives_pure
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Pr
