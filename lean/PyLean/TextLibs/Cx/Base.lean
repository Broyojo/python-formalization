import PyLean.TextLibs.Sy.Cond

/-! Lib/multiprocessing/context.py, CPython 3.15.2: BaseContext (:31-224), with its laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Cx

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### What a method imports -/
/-- `from .m import n` and `return n(*args, **kw, c=self.get_context())`; n is there before get_context() is asked. -/
def factory (m n c : String) (o : V) (args : List V) (kw : Names) : L V := do let f ← fn "import" [.str (cs m), V.list [.str (cs n)]]; let x ← me o "get_context"; let v ← app f args (kw ++ [(cs c, x)]); return v
def Factory (m n c : String) (o : V) (args : List V) (kw : Names) (w : World) (s : S) (y : R V) : Prop := On (w.ask "import" [.str (cs m), V.list [.str (cs n)]] s) y fun f s => MethK o "get_context" [] [] w s y fun x s =>
  Called f args (kw ++ [(cs c, x)]) w s y fun v s => y = (.ok v, s)
theorem factory_iff {m n c o l kw w s y} : Factory m n c o l kw w s y ↔ Gives (factory m n c o l kw) w s y := by unfold Factory factory; ck
/-- `from .m import n` and `return n(*args, **kw)` -/
def plainly (m n : String) (args : List V) (kw : Names) : L V := do let f ← fn "import" [.str (cs m), V.list [.str (cs n)]]; let v ← app f args kw; return v
def Plainly (m n : String) (args : List V) (kw : Names) (w : World) (s : S) (y : R V) : Prop := On (w.ask "import" [.str (cs m), V.list [.str (cs n)]] s) y fun f s => Called f args kw w s y fun v s => y = (.ok v, s)
theorem plainly_iff {m n l kw w s y} : Plainly m n l kw w s y ↔ Gives (plainly m n l kw) w s y := by unfold Plainly plainly; ck
/-- The same without `return` -/
def quietly (m n : String) (args : List V) (kw : Names) : L V := do let f ← fn "import" [.str (cs m), V.list [.str (cs n)]]; let _ ← app f args kw; return .none
def Quietly (m n : String) (args : List V) (kw : Names) (w : World) (s : S) (y : R V) : Prop := On (w.ask "import" [.str (cs m), V.list [.str (cs n)]] s) y fun f s => Called f args kw w s y fun _ s => y = (.ok .none, s)
theorem quietly_iff {m n l kw w s y} : Quietly m n l kw w s y ↔ Gives (quietly m n l kw) w s y := by unfold Quietly quietly; ck

/-! ### The methods that make something (:42-143) -/
def cpuCount (_ : V) : L V := do let n ← fn "os.cpu_count"; if n = .none then fail (builtinX "NotImplementedError" ["RuntimeError"] (cs "cannot determine number of cpus")) else return n
def CpuCountAt (_ : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "os.cpu_count" [] s) y fun n s => (n = .none → y = (.error (builtinX "NotImplementedError" ["RuntimeError"] (cs "cannot determine number of cpus")), s)) ∧ (¬n = .none → y = (.ok n, s))
theorem cpuCount_iff {a w s y} : CpuCountAt a w s y ↔ Gives (cpuCount a) w s y := by unfold CpuCountAt cpuCount; ck
def managerM (o : V) : L V := do let m ← factory "managers" "SyncManager" "ctx" o [] []; let _ ← me m "start"; return m
def ManagerAt (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (Factory "managers" "SyncManager" "ctx" o [] [] w s) y fun m s => MethK m "start" [] [] w s y fun _ s => y = (.ok m, s)
theorem managerM_iff {o w s y} : ManagerAt o w s y ↔ Gives (managerM o) w s y := behind_iff (fun _ => factory_iff) fun _ _ => by ck
/-- a is self and duplex; there is no ctx. -/
def pipeC (a : V × Option V) : L V := plainly "connection" "Pipe" [dflt a.2 (.bool true)] []
def PipeCAt (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ d, Arg a.2 (.bool true) d → Plainly "connection" "Pipe" [d] [] w s y
theorem pipeC_iff {a w s y} : PipeCAt a w s y ↔ Gives (pipeC a) w s y := by unfold PipeCAt pipeC; rw [one_iff fun _ => arg_iff]; exact plainly_iff
/-- Lock(), RLock(), Event() and SimpleQueue(): the class n of the module m, with ctx only -/
def bare (m n : String) (o : V) : L V := factory m n "ctx" o [] []
def BareAt (m n : String) (o : V) (w : World) (s : S) (y : R V) : Prop := Factory m n "ctx" o [] [] w s y
theorem bare_iff {m n o w s y} : BareAt m n o w s y ↔ Gives (bare m n o) w s y := factory_iff
/-- Condition(lock=None), Semaphore(value=1), BoundedSemaphore(value=1), Queue(maxsize=0) and JoinableQueue(maxsize=0): one argument with the default d, given on by its place -/
def withOne (m n : String) (d : V) (a : V × Option V) : L V := factory m n "ctx" a.1 [dflt a.2 d] []
def WithOneAt (m n : String) (d : V) (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ v, Arg a.2 d v → Factory m n "ctx" a.1 [v] [] w s y
theorem withOne_iff {m n d a w s y} : WithOneAt m n d a w s y ↔ Gives (withOne m n d a) w s y := by unfold WithOneAt withOne; rw [one_iff fun _ => arg_iff]; exact factory_iff
/-- a is self, parties, action and timeout. -/
def barrierM (a : V × V × Option V × Option V) : L V := factory "synchronize" "Barrier" "ctx" a.1 [a.2.1, dflt a.2.2.1 .none, dflt a.2.2.2 .none] []
def BarrierMAt (a : V × V × Option V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ f, Arg a.2.2.1 .none f → ∀ t, Arg a.2.2.2 .none t → Factory "synchronize" "Barrier" "ctx" a.1 [a.2.1, f, t] [] w s y
theorem barrierM_iff {a w s y} : BarrierMAt a w s y ↔ Gives (barrierM a) w s y := by unfold BarrierMAt barrierM; rw [one_iff fun _ => arg_iff, one_iff fun _ => arg_iff]; exact factory_iff
structure PoolArgs where
  self : V
  processes : Option V := none
  initializer : Option V := none
  initargs : Option V := none
  maxtasks : Option V := none
def poolM (a : PoolArgs) : L V := factory "pool" "Pool" "context" a.self [dflt a.processes .none, dflt a.initializer .none, dflt a.initargs (V.list []), dflt a.maxtasks .none] []
def PoolAt (a : PoolArgs) (w : World) (s : S) (y : R V) : Prop := ∀ p, Arg a.processes .none p → ∀ i, Arg a.initializer .none i → ∀ l, Arg a.initargs (V.list []) l → ∀ m, Arg a.maxtasks .none m → Factory "pool" "Pool" "context" a.self [p, i, l, m] [] w s y
theorem poolM_iff {a w s y} : PoolAt a w s y ↔ Gives (poolM a) w s y := by unfold PoolAt poolM; rw [one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff]; exact factory_iff
/-- a is self, typecode_or_type and args. -/
def rawValue (a : V × V × List V) : L V := plainly "sharedctypes" "RawValue" (a.2.1 :: a.2.2) []
def RawValueAt (a : V × V × List V) (w : World) (s : S) (y : R V) : Prop := Plainly "sharedctypes" "RawValue" (a.2.1 :: a.2.2) [] w s y
theorem rawValue_iff {a w s y} : RawValueAt a w s y ↔ Gives (rawValue a) w s y := plainly_iff
/-- a is self, typecode_or_type and size_or_initializer. -/
def rawArray (a : V × V × V) : L V := plainly "sharedctypes" "RawArray" [a.2.1, a.2.2] []
def RawArrayAt (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := Plainly "sharedctypes" "RawArray" [a.2.1, a.2.2] [] w s y
theorem rawArray_iff {a w s y} : RawArrayAt a w s y ↔ Gives (rawArray a) w s y := plainly_iff
/-- a is self, typecode_or_type, args and lock. -/
def valueM (a : V × V × List V × Option V) : L V := factory "sharedctypes" "Value" "ctx" a.1 (a.2.1 :: a.2.2.1) [(cs "lock", dflt a.2.2.2 (.bool true))]
def ValueAt (a : V × V × List V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ k, Arg a.2.2.2 (.bool true) k → Factory "sharedctypes" "Value" "ctx" a.1 (a.2.1 :: a.2.2.1) [(cs "lock", k)] w s y
theorem valueM_iff {a w s y} : ValueAt a w s y ↔ Gives (valueM a) w s y := by unfold ValueAt valueM; rw [one_iff fun _ => arg_iff]; exact factory_iff
/-- a is self, typecode_or_type, size_or_initializer and lock. -/
def arrayM (a : V × V × V × Option V) : L V := factory "sharedctypes" "Array" "ctx" a.1 [a.2.1, a.2.2.1] [(cs "lock", dflt a.2.2.2 (.bool true))]
def ArrayAt (a : V × V × V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ k, Arg a.2.2.2 (.bool true) k → Factory "sharedctypes" "Array" "ctx" a.1 [a.2.1, a.2.2.1] [(cs "lock", k)] w s y
theorem arrayM_iff {a w s y} : ArrayAt a w s y ↔ Gives (arrayM a) w s y := by unfold ArrayAt arrayM; rw [one_iff fun _ => arg_iff]; exact factory_iff

/-! ### The other methods (:145-224) -/
/-- `m in ('spawn', None)`: the members are compared one behind the other, for the truth of the answer. -/
def spawnOrNone (m : V) : L Bool := do if (← is (← lift (eqM m (.str (cs "spawn"))))) = true then return true else do let b ← is (← lift (eqM m .none)); return b
def SpawnOrNone (m : V) (w : World) (s : S) (y : R Bool) : Prop := Compared m (.str (cs "spawn")) w s y fun v s => Truth v w s y fun b s => (b = true → y = (.ok true, s)) ∧ (¬b = true → Compared m .none w s y fun v s => Truth v w s y fun b s => y = (.ok b, s))
theorem spawnOrNone_iff {m w s y} : SpawnOrNone m w s y ↔ Gives (spawnOrNone m) w s y := by unfold SpawnOrNone spawnOrNone; ck
def freezeM (o : V) : L V := do
  if (← is (← fn "getattr" [cls "sys", .str (cs "frozen"), .bool false])) = true then do
    let m ← me o "get_start_method" [] [(cs "allow_none", .bool true)]; if (← spawnOrNone m) = true then quietly "spawn" "freeze_support" [] [] else return .none
  else return .none
def FreezeAt (o : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "getattr" [.meth (cs "sys"), .str (cs "frozen"), .bool false] s) y fun f s => Truth f w s y fun b s =>
  (b = true → MethK o "get_start_method" [] [(cs "allow_none", .bool true)] w s y fun m s => Behind (SpawnOrNone m w s) y fun b s => (b = true → Quietly "spawn" "freeze_support" [] [] w s y) ∧ (¬b = true → y = (.ok .none, s))) ∧ (¬b = true → y = (.ok .none, s))
theorem freezeM_iff {o w s y} : FreezeAt o w s y ↔ Gives (freezeM o) w s y := by unfold FreezeAt freezeM; ck; exact behind_iff (fun _ => spawnOrNone_iff) fun _ _ => by ck; exact quietly_iff
def getLog (_ : V) : L V := plainly "util" "get_logger" [] []
def GetLogAt (_ : V) (w : World) (s : S) (y : R V) : Prop := Plainly "util" "get_logger" [] [] w s y
theorem getLog_iff {o w s y} : GetLogAt o w s y ↔ Gives (getLog o) w s y := plainly_iff
/-- a is self and level. -/
def logErr (a : V × Option V) : L V := plainly "util" "log_to_stderr" [dflt a.2 .none] []
def LogErrAt (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ l, Arg a.2 .none l → Plainly "util" "log_to_stderr" [l] [] w s y
theorem logErr_iff {a w s y} : LogErrAt a w s y ↔ Gives (logErr a) w s y := by unfold LogErrAt logErr; rw [one_iff fun _ => arg_iff]; exact plainly_iff
/-- `from . import connection` -/
def allowPickling (_ : V) : L V := do let _ ← fn "import" [.str (cs "."), V.list [.str (cs "connection")]]; return .none
def AllowPicklingAt (_ : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "import" [.str (cs "."), V.list [.str (cs "connection")]] s) y fun _ s => y = (.ok .none, s)
theorem allowPickling_iff {o w s y} : AllowPicklingAt o w s y ↔ Gives (allowPickling o) w s y := by unfold AllowPicklingAt allowPickling; ck
/-- a is self and executable. -/
def setExe (a : V × V) : L V := quietly "spawn" "set_executable" [a.2] []
def SetExeAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := Quietly "spawn" "set_executable" [a.2] [] w s y
theorem setExe_iff {a w s y} : SetExeAt a w s y ↔ Gives (setExe a) w s y := quietly_iff
/-- a is self, module_names and on_error. -/
def setPreload (a : V × V × Option V) : L V := quietly "forkserver" "set_forkserver_preload" [a.2.1] [(cs "on_error", dflt a.2.2 (.str (cs "ignore")))]
def SetPreloadAt (a : V × V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ e, Arg a.2.2 (.str (cs "ignore")) e → Quietly "forkserver" "set_forkserver_preload" [a.2.1] [(cs "on_error", e)] w s y
theorem setPreload_iff {a w s y} : SetPreloadAt a w s y ↔ Gives (setPreload a) w s y := by unfold SetPreloadAt setPreload; rw [one_iff fun _ => arg_iff]; exact quietly_iff

/-! #### The dict _concrete_contexts (:336-340 and, on Windows, :376-378) -/
/-- Its keys; win says whether it is that of Windows. -/
def startNames (win : Bool) : List T := if win = true then [cs "spawn"] else [cs "fork", cs "spawn", cs "forkserver"]
/-- The context for the name t -/
def ctxOf (t : T) : V := .meth (cs "_concrete_contexts['" ++ (t ++ cs "']"))
/-- The name of the type for which hash(v) is a TypeError: a list, a dict, a bytearray, and a tuple with one of them in it -/
def noHash : V → Option T
  | .cons a l => (noHash a).orElse fun _ => noHash l
  | .dict l => if kindName (.dict l) = cs "list" ∨ kindName (.dict l) = cs "dict" ∨ kindName (.dict l) = cs "bytearray" then some (kindName (.dict l)) else none
  | _ => none
/-- `_concrete_contexts[m]`; none for a KeyError -/
def ctxAt (win : Bool) (m : V) : M (Option V) := match noHash m with
  | some t => raise (typeX (cs "cannot use '" ++ (kindName m ++ (cs "' as a dict key (unhashable type: '" ++ (t ++ cs "')")))))
  | none => match m with | .str t => return if t ∈ startNames win then some (ctxOf t) else none | _ => return none
def CtxAt {β : Type} (win : Bool) (m : V) (s : S) (y : R β) (Miss : S → Prop) (K : V → S → Prop) : Prop :=
  (∀ t, noHash m = some t → y = (.error (typeX (cs "cannot use '" ++ (kindName m ++ (cs "' as a dict key (unhashable type: '" ++ (t ++ cs "')"))))), s)) ∧
  (noHash m = none → (∀ t, m = .str t → t ∈ startNames win → K (ctxOf t) s) ∧ ((∀ t, m = .str t → t ∉ startNames win) → Miss s))
theorem ctxAt_iff {β : Type} {win m} {w : World} {s} {y : R β} {Miss K} {k : Option V → S → R β} (g : ∀ s, Miss s ↔ y = k none s) (h : ∀ v s, K v s ↔ y = k (some v) s) : CtxAt win m s y Miss K ↔ y = Then (ctxAt win m w s) k := by
  unfold CtxAt ctxAt; rw [opt_two]; cases noHash m with
  | some t => exact Iff.rfl
  | none =>
    dsimp only; cases m with
    | str t =>
      by_cases e : t ∈ startNames win
      · refine Iff.trans ⟨fun l => l.1 t rfl e, fun l => ⟨fun _ q _ => (by cases q; exact l), fun n => absurd e (n t rfl)⟩⟩ ((h _ _).trans ?_); show _ ↔ y = k (if _ then _ else _) s; rw [if_pos e]
      · refine Iff.trans ⟨fun l => l.2 fun _ q => (by cases q; exact e), fun l => ⟨fun _ q z => (by cases q; exact absurd z e), fun _ => l⟩⟩ ((g _).trans ?_); show _ ↔ y = k (if _ then _ else _) s; rw [if_neg e]
    | _ => exact Iff.trans ⟨fun l => l.2 fun _ q => (by cases q), fun l => ⟨fun _ q => (by cases q), fun _ => l⟩⟩ (g _)
theorem ctxStep {β : Type} {win m} {k : Option V → L β} {w : World} {s y Miss K} (g : ∀ s, Miss s ↔ Gives (k none) w s y) (h : ∀ v s, K v s ↔ Gives (k (some v)) w s y) : CtxAt win m s y Miss K ↔ Gives (lift (ctxAt win m) >>= k) w s y :=
  step_iff (K := fun o s => match o with | none => Miss s | some v => K v s) (fun _ h => ctxAt_iff (fun s => h none s) fun v s => h (some v) s) fun o s => by cases o <;> first | exact g s | exact h _ s
/-- BaseContext.get_context(); a is self and method. -/
def getCtx (win : Bool) (a : V × Option V) : L V := do
  if dflt a.2 .none = .none then return a.1 else do
    match ← lift (ctxAt win (dflt a.2 .none)) with
    | none => do let t ← lift (pctRep (dflt a.2 .none)); fail (builtinX "ValueError" [] (cs "cannot find context for " ++ t))
    | some c => do let _ ← me c "_check_available"; return c
def GetCtxAt (win : Bool) (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ m, Arg a.2 .none m → (m = .none → y = (.ok a.1, s)) ∧ (¬m = .none → CtxAt win m s y
  (fun s => PctRep m w s y fun t s => y = (.error (builtinX "ValueError" [] (cs "cannot find context for " ++ t)), s)) fun c s => MethK c "_check_available" [] [] w s y fun _ s => y = (.ok c, s))
theorem getCtx_iff {win a w s y} : GetCtxAt win a w s y ↔ Gives (getCtx win a) w s y := by
  unfold GetCtxAt getCtx; rw [one_iff fun _ => arg_iff]; refine gives_if gives_pure (ctxStep (fun _ => ?_) fun _ _ => ?_)
  · exact step_iff (fun _ h => pctRep_iff h) fun _ _ => gives_raise
  · ck
/-- a is self and allow_none, which is not looked at. -/
def getName (a : V × Option V) : L V := do let n ← rd a.1 "_name"; return n
def GetNameAt (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ReadP a.1 "_name" w s y fun n s => y = (.ok n, s)
theorem getName_iff {a w s y} : GetNameAt a w s y ↔ Gives (getName a) w s y := by unfold GetNameAt getName; ck
/-- a is self, method and force, which are not looked at. -/
def setFixed (_ : V × V × Option V) : L V := fail (builtinX "ValueError" [] (cs "cannot set start method of concrete context"))
def SetFixedAt (_ : V × V × Option V) (_ : World) (s : S) (y : R V) : Prop := y = (.error (builtinX "ValueError" [] (cs "cannot set start method of concrete context")), s)
theorem setFixed_iff {a w s y} : SetFixedAt a w s y ↔ Gives (setFixed a) w s y := gives_raise
/-- The getter of reducer: the global reduction, or None when there is none -/
def reducerGet (_ : V) : L V := lift fun _ s => (.ok ((s.attrs (cs "context.reduction")).getD .none), s)
def ReducerGetAt (_ : V) (_ : World) (s : S) (y : R V) : Prop := (∀ v, s.attrs (cs "context.reduction") = some v → y = (.ok v, s)) ∧ (s.attrs (cs "context.reduction") = none → y = (.ok .none, s))
theorem reducerGet_iff {a w s y} : ReducerGetAt a w s y ↔ Gives (reducerGet a) w s y := by unfold ReducerGetAt reducerGet; rw [opt_two, ← gives_lift]; cases s.attrs (cs "context.reduction") <;> exact Iff.rfl
/-- The setter; a is self and the new value. -/
def reducerSet (a : V × V) : L V := lift fun _ s => (.ok .none, s.put [(cs "context.reduction", a.2)])
def ReducerSetAt (a : V × V) (_ : World) (s : S) (y : R V) : Prop := y = (.ok .none, s.put [(cs "context.reduction", a.2)])
theorem reducerSet_iff {a w s y} : ReducerSetAt a w s y ↔ Gives (reducerSet a) w s y := by unfold ReducerSetAt reducerSet; rw [← gives_lift]
/-- `pass`: BaseContext._check_available(self), and SpawnProcess._after_fork() -/
def nothing {α : Type} (_ : α) : L V := return .none
def NothingAt {α : Type} (_ : α) (_ : World) (s : S) (y : R V) : Prop := y = (.ok .none, s)
theorem nothing_iff {α : Type} {a : α} {w s y} : NothingAt a w s y ↔ Gives (nothing a) w s y := gives_pure
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Cx
