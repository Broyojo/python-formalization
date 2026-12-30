import PyLean.TextLibs.Cx.Base

/-! Lib/multiprocessing/context.py, CPython 3.15.2: Process, DefaultContext, the classes for each start method and the functions behind them (:230-408), with their laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Cx

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

theorem putOn {o n v w s} {y : R V} : (Put o n v w s y fun s => y = (.ok .none, s)) ↔ Gives (do let _ ← sets o n v; return .none) w s y := by ck
/-- `_default_context.get_context().Process.n(*args)`: Process._Popen(process_obj) and Process._after_fork() (:230-238) -/
def ofDefault (n : String) (args : List V) : L V := do let v ← me (← rd (← fn "_default_context.get_context") "Process") n args; return v
def OfDefaultAt (n : String) (args : List V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "_default_context.get_context" [] s) y fun c s => ReadP c "Process" w s y fun p s => MethK p n args [] w s y fun v s => y = (.ok v, s)
theorem ofDefault_iff {n l w s y} : OfDefaultAt n l w s y ↔ Gives (ofDefault n l) w s y := by unfold OfDefaultAt ofDefault; ck

/-! ### DefaultContext (:240-286) -/
/-- a is self and context. -/
def defaultInit (a : V × Option V) : L V := do
  if dflt a.2 .none = .none then do let _ ← sets a.1 "_actual_context" .none; return .none else do let _ ← sets a.1 "_default_context" (dflt a.2 .none); let _ ← sets a.1 "_actual_context" .none; return .none
def DefaultInitAt (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ c, Arg a.2 .none c → (c = .none → Put a.1 "_actual_context" .none w s y fun s => y = (.ok .none, s)) ∧
  (¬c = .none → Put a.1 "_default_context" c w s y fun s => Put a.1 "_actual_context" .none w s y fun s => y = (.ok .none, s))
theorem defaultInit_iff {a w s y} : DefaultInitAt a w s y ↔ Gives (defaultInit a) w s y := by unfold DefaultInitAt defaultInit; rw [one_iff fun _ => arg_iff]; ck
/-- The function in functools.cached_property -/
def platformCtx (_ : V) : L V := do let c ← fn "_get_platform_default_context"; return c
def PlatformCtxAt (_ : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "_get_platform_default_context" [] s) y fun c s => y = (.ok c, s)
theorem platformCtx_iff {a w s y} : PlatformCtxAt a w s y ↔ Gives (platformCtx a) w s y := by unfold PlatformCtxAt platformCtx; ck
def getDefault (win : Bool) (a : V × Option V) : L V := do
  if dflt a.2 .none = .none then do
    if (← rd a.1 "_actual_context") = .none then do let c ← rd a.1 "_default_context"; let _ ← sets a.1 "_actual_context" c; let v ← rd a.1 "_actual_context"; return v else do let v ← rd a.1 "_actual_context"; return v
  else getCtx win a
def GetDefaultAt (win : Bool) (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ m, Arg a.2 .none m → (m = .none → ReadP a.1 "_actual_context" w s y fun c s =>
  (c = .none → ReadP a.1 "_default_context" w s y fun c s => Put a.1 "_actual_context" c w s y fun s => ReadP a.1 "_actual_context" w s y fun v s => y = (.ok v, s)) ∧ (¬c = .none → ReadP a.1 "_actual_context" w s y fun v s => y = (.ok v, s))) ∧
  (¬m = .none → GetCtxAt win a w s y)
theorem getDefault_iff {win a w s y} : GetDefaultAt win a w s y ↔ Gives (getDefault win a) w s y := by unfold GetDefaultAt getDefault; rw [one_iff fun _ => arg_iff]; ck; exact getCtx_iff
/-- a is self and method: what follows the check. -/
def setNew (a : V × V) (f : V) : L V := do
  if a.2 = .none then do
    if (← is f) = true then do let _ ← sets a.1 "_actual_context" .none; return .none else do let c ← me a.1 "get_context" [a.2]; let _ ← sets a.1 "_actual_context" c; return .none
  else do let c ← me a.1 "get_context" [a.2]; let _ ← sets a.1 "_actual_context" c; return .none
def SetNew (a : V × V) (f : V) (w : World) (s : S) (y : R V) : Prop := (a.2 = .none → Truth f w s y fun b s => (b = true → Put a.1 "_actual_context" .none w s y fun s => y = (.ok .none, s)) ∧
    (¬b = true → MethK a.1 "get_context" [a.2] [] w s y fun c s => Put a.1 "_actual_context" c w s y fun s => y = (.ok .none, s))) ∧
  (¬a.2 = .none → MethK a.1 "get_context" [a.2] [] w s y fun c s => Put a.1 "_actual_context" c w s y fun s => y = (.ok .none, s))
theorem setNew_iff {a f w s y} : SetNew a f w s y ↔ Gives (setNew a f) w s y := by unfold SetNew setNew; ck
/-- a is self, method and force. -/
def setDefault (a : V × V × Option V) : L V := do
  if (← rd a.1 "_actual_context") = .none then setNew (a.1, a.2.1) (dflt a.2.2 (.bool false)) else do
    if (← is (dflt a.2.2 (.bool false))) = true then setNew (a.1, a.2.1) (dflt a.2.2 (.bool false)) else fail (builtinX "RuntimeError" [] (cs "context has already been set"))
def SetDefaultAt (a : V × V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ f, Arg a.2.2 (.bool false) f → ReadP a.1 "_actual_context" w s y fun c s => (c = .none → SetNew (a.1, a.2.1) f w s y) ∧
  (¬c = .none → Truth f w s y fun b s => (b = true → SetNew (a.1, a.2.1) f w s y) ∧ (¬b = true → y = (.error (builtinX "RuntimeError" [] (cs "context has already been set")), s)))
theorem setDefault_iff {a w s y} : SetDefaultAt a w s y ↔ Gives (setDefault a) w s y := by unfold SetDefaultAt setDefault; rw [one_iff fun _ => arg_iff]; ck <;> exact setNew_iff
/-- a is self and allow_none. -/
def startName (a : V × Option V) : L V := do
  if (← rd a.1 "_actual_context") = .none then do
    if (← is (dflt a.2 (.bool false))) = true then return .none else do let c ← rd a.1 "_default_context"; let _ ← sets a.1 "_actual_context" c; let v ← rd (← rd a.1 "_actual_context") "_name"; return v
  else do let v ← rd (← rd a.1 "_actual_context") "_name"; return v
def StartNameAt (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ f, Arg a.2 (.bool false) f → ReadP a.1 "_actual_context" w s y fun c s =>
  (c = .none → Truth f w s y fun b s => (b = true → y = (.ok .none, s)) ∧ (¬b = true → ReadP a.1 "_default_context" w s y fun c s => Put a.1 "_actual_context" c w s y fun s => ReadP a.1 "_actual_context" w s y fun c s => ReadP c "_name" w s y fun v s => y = (.ok v, s))) ∧
  (¬c = .none → ReadP a.1 "_actual_context" w s y fun c s => ReadP c "_name" w s y fun v s => y = (.ok v, s))
theorem startName_iff {a w s y} : StartNameAt a w s y ↔ Gives (startName a) w s y := by unfold StartNameAt startName; rw [one_iff fun _ => arg_iff]; ck
/-- `name for name in l if name != d`; a StopIteration of the comparison becomes a RuntimeError, because it leaves a generator. -/
def others (d : V) : List T → L (List V)
  | [] => return []
  | n :: l => do match ← tryL (do let v ← lift (neM d (.str n)); let b ← is v; return b) ["StopIteration"] with
    | .inl _ => fail (builtinX "RuntimeError" [] (cs "generator raised StopIteration")) | .inr b => do let r ← others d l; if b = true then return .str n :: r else return r
def Others (d : V) (w : World) (s : S) (y : R (List V)) : List T → Prop
  | [] => y = (.ok [], s)
  | n :: l => Caught (fun r : R Bool => NotSame d (.str n) w s r fun v s => Truth v w s r fun b s => r = (.ok b, s)) ["StopIteration"] y (fun _ s => y = (.error (builtinX "RuntimeError" [] (cs "generator raised StopIteration")), s)) fun b s =>
    Behind (fun r => Others d w s r l) y fun r s => (b = true → y = (.ok (.str n :: r), s)) ∧ (¬b = true → y = (.ok r, s))
theorem others_iff {d w} : ∀ {l s y}, Others d w s y l ↔ Gives (others d l) w s y
  | [], _, _ => gives_pure
  | n :: l, _, _ => by unfold Others others; exact caught_iff (fun _ => by ck) (fun _ _ => gives_raise) fun _ _ => behind_iff (fun _ => others_iff) fun _ _ => gives_if gives_pure gives_pure
def allNames (win : Bool) (o : V) : L V := do let d ← me (← rd o "_default_context") "get_start_method"; let l ← others d (startNames win); let v ← lift (newOf (d :: l)); return v
def AllNamesAt (win : Bool) (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_default_context" w s y fun c s => MethK c "get_start_method" [] [] w s y fun d s => Behind (fun r => Others d w s r (startNames win)) y fun l s => NewOf (d :: l) s y fun v s => y = (.ok v, s)
theorem allNames_iff {win o w s y} : AllNamesAt win o w s y ↔ Gives (allNames win o) w s y := by unfold AllNamesAt allNames; ck; exact behind_iff (fun _ => others_iff) fun _ _ => step_iff (fun _ h => newOf_iff h) fun _ _ => gives_pure

/-! ### The classes for each start method, and what follows them (:293-408) -/
/-- `from .m import Popen` and `return Popen(process_obj)` -/
def popenOf (m : String) (x : V) : L V := plainly m "Popen" [x] []
def PopenOfAt (m : String) (x : V) (w : World) (s : S) (y : R V) : Prop := Plainly m "Popen" [x] [] w s y
theorem popenOf_iff {m x w s y} : PopenOfAt m x w s y ↔ Gives (popenOf m x) w s y := plainly_iff
/-- The global reduction, which the setter of reducer changes -/
def gR : M V := heldM "context.reduction" (noGlobalX "reduction")
def GRAt {β : Type} (s : S) (y : R β) (K : V → S → Prop) : Prop := Held s "context.reduction" (builtinX "NameError" [] (cs "name 'reduction' is not defined")) y fun v => K v s
theorem gR_iff {β : Type} {w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : GRAt s y K ↔ y = Then (gR w s) k := held_iff fun _ => h _ _
/-- ForkServerContext._check_available() -/
def forkserverThere (_ : V) : L V := do let r ← lift gR; if (← is (← rd r "HAVE_SEND_HANDLE")) = true then return .none else fail (builtinX "ValueError" [] (cs "forkserver start method not available"))
def ForkserverThereAt (_ : V) (w : World) (s : S) (y : R V) : Prop := GRAt s y fun r s => ReadP r "HAVE_SEND_HANDLE" w s y fun h s => Truth h w s y fun b s => (b = true → y = (.ok .none, s)) ∧ (¬b = true → y = (.error (builtinX "ValueError" [] (cs "forkserver start method not available")), s))
theorem forkserverThere_iff {a w s y} : ForkserverThereAt a w s y ↔ Gives (forkserverThere a) w s y := by unfold ForkserverThereAt forkserverThere; refine step_iff (fun _ h => gR_iff h) fun _ _ => ?_; ck
/-- _get_platform_default_context() without Windows -/
def platformDefault (_ : Unit) : L V := do
  let r ← lift gR
  if (← is (← rd r "HAVE_SEND_HANDLE")) = true then do
    if (← is (← lift (neM (← rd (cls "sys") "platform") (.str (cs "darwin"))))) = true then do
      let u ← fn "import" [.str (cs "."), V.list [.str (cs "util")]]; if (← is (← me u "_has_writeable_tempdir")) = true then return ctxOf (cs "forkserver") else return ctxOf (cs "spawn")
    else return ctxOf (cs "spawn")
  else return ctxOf (cs "spawn")
def PlatformDefaultAt (_ : Unit) (w : World) (s : S) (y : R V) : Prop := GRAt s y fun r s => ReadP r "HAVE_SEND_HANDLE" w s y fun h s => Truth h w s y fun b s =>
  (b = true → ReadP (.meth (cs "sys")) "platform" w s y fun p s => NotSame p (.str (cs "darwin")) w s y fun e s => Truth e w s y fun b s =>
    (b = true → On (w.ask "import" [.str (cs "."), V.list [.str (cs "util")]] s) y fun u s => MethK u "_has_writeable_tempdir" [] [] w s y fun t s => Truth t w s y fun b s => (b = true → y = (.ok (ctxOf (cs "forkserver")), s)) ∧ (¬b = true → y = (.ok (ctxOf (cs "spawn")), s))) ∧
    (¬b = true → y = (.ok (ctxOf (cs "spawn")), s))) ∧ (¬b = true → y = (.ok (ctxOf (cs "spawn")), s))
theorem platformDefault_iff {a w s y} : PlatformDefaultAt a w s y ↔ Gives (platformDefault a) w s y := by unfold PlatformDefaultAt platformDefault; refine step_iff (fun _ h => gR_iff h) fun _ _ => ?_; ck
/-- _get_platform_default_context() of Windows -/
def windowsDefault (_ : Unit) : L V := return ctxOf (cs "spawn")
def WindowsDefaultAt (_ : Unit) (_ : World) (s : S) (y : R V) : Prop := y = (.ok (ctxOf (cs "spawn")), s)
theorem windowsDefault_iff {a w s y} : WindowsDefaultAt a w s y ↔ Gives (windowsDefault a) w s y := gives_pure
/-- An object, a function, a float or an int of more than 4300 digits is in v, so that its text is not known here. A bytes object has a name and a text in it and nothing else. -/
def anyObj : V → Bool
  | .obj _ | .meth _ => true
  | .int i => decide (Long i)
  | .cons a l => anyObj a || anyObj l
  | .dict l => (rawIn (.dict l)).isNone
  | _ => false
/-- _force_start_method(method): the name is looked up before the context is asked. The KeyError has method itself in it, and nobody has asked for the text of it: this is repr(method), and with an object, a function, a float or an int of more than 4300 digits in it the text is given as ~. -/
def forceStart (win : Bool) (m : V) : L V := do
  match ← lift (ctxAt win m) with
  | none => if anyObj m = true then fail (builtinX "KeyError" ["LookupError"] (cs "~")) else do let t ← lift (repA m); fail (builtinX "KeyError" ["LookupError"] t)
  | some c => do let _ ← sets (cls "_default_context") "_actual_context" c; return .none
def ForceStartAt (win : Bool) (m : V) (w : World) (s : S) (y : R V) : Prop := CtxAt win m s y (fun s => (anyObj m = true → y = (.error (builtinX "KeyError" ["LookupError"] (cs "~")), s)) ∧ (¬anyObj m = true → RepW w y .whole m s fun t s => y = (.error (builtinX "KeyError" ["LookupError"] t), s)))
  fun c s => Put (.meth (cs "_default_context")) "_actual_context" c w s y fun s => y = (.ok .none, s)
theorem forceStart_iff {win m w s y} : ForceStartAt win m w s y ↔ Gives (forceStart win m) w s y := by unfold ForceStartAt forceStart; exact ctxStep (fun _ => by ck) fun _ _ => putOn
def getPopen (_ : Unit) : L V := do let p ← fn "getattr" [cls "_tls", .str (cs "spawning_popen"), .none]; return p
def GetPopenAt (_ : Unit) (w : World) (s : S) (y : R V) : Prop := On (w.ask "getattr" [.meth (cs "_tls"), .str (cs "spawning_popen"), .none] s) y fun p s => y = (.ok p, s)
theorem getPopen_iff {a w s y} : GetPopenAt a w s y ↔ Gives (getPopen a) w s y := by unfold GetPopenAt getPopen; ck
def setPopen (p : V) : L V := do let _ ← sets (cls "_tls") "spawning_popen" p; return .none
def SetPopenAt (p : V) (w : World) (s : S) (y : R V) : Prop := Put (.meth (cs "_tls")) "spawning_popen" p w s y fun s => y = (.ok .none, s)
theorem setPopen_iff {a w s y} : SetPopenAt a w s y ↔ Gives (setPopen a) w s y := putOn
def mustSpawn (x : V) : L V := do
  if (← fn "get_spawning_popen") = .none then do let n ← rd (← fn "type" [x]) "__name__"; let t ← lift (pctStr n); fail (builtinX "RuntimeError" [] (t ++ cs " objects should only be shared between processes through inheritance")) else return .none
def MustSpawnAt (x : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "get_spawning_popen" [] s) y fun p s => (p = .none → On (w.ask "type" [x] s) y fun c s => ReadP c "__name__" w s y fun n s => PctStr n w s y fun t s =>
  y = (.error (builtinX "RuntimeError" [] (t ++ cs " objects should only be shared between processes through inheritance")), s)) ∧ (¬p = .none → y = (.ok .none, s))
theorem mustSpawn_iff {x w s y} : MustSpawnAt x w s y ↔ Gives (mustSpawn x) w s y := by unfold MustSpawnAt mustSpawn; ck; exact step_iff (fun _ h => pctStr_iff h) fun _ _ => gives_raise
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Cx
