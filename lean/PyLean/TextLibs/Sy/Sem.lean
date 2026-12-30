import PyLean.TextLibs.Cn.Xml

/-! Lib/multiprocessing/synchronize.py, CPython 3.15.2: SemLock, Semaphore, BoundedSemaphore, Lock and RLock (:46-218), with their laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### Small parts -/
/-- `'...%s...' % v` and `'...%r...' % v` for f = strA and f = repA: a tuple v is taken for the arguments, and one is needed. -/
def pctA (f : V → M T) (v : V) : M T := match v.members with
  | none => f v
  | some [] => raise (typeX (cs "not enough arguments for format string (got 0)"))
  | some (a :: l) => do let t ← f a; if l = [] then return t else raise (typeX (cs "not all arguments converted during string formatting (required 1, got " ++ (Bd.num (l.length + 1) ++ cs ")")))
def PctA {β : Type} (F : V → (T → S → Prop) → Prop) (v : V) (s : S) (y : R β) (K : T → S → Prop) : Prop := (v.members = none → F v K) ∧ (v.members = some [] → y = (.error (typeX (cs "not enough arguments for format string (got 0)")), s)) ∧
  ∀ a l, v.members = some (a :: l) → F a fun t s => (l = [] → K t s) ∧ (¬l = [] → y = (.error (typeX (cs "not all arguments converted during string formatting (required 1, got " ++ (Bd.num (l.length + 1) ++ cs ")"))), s))
theorem pctA_iff {β : Type} {f : V → M T} {F : V → (T → S → Prop) → Prop} {v w s} {y : R β} (hF : ∀ v (K : T → S → Prop) (k : T → S → R β), (∀ t s, K t s ↔ y = k t s) → (F v K ↔ y = Then (f v w s) k))
    {K : T → S → Prop} {k : T → S → R β} (h : ∀ t s, K t s ↔ y = k t s) : PctA F v s y K ↔ y = Then (pctA f v w s) k := by
  unfold PctA pctA; rcases v.members with _ | _ | ⟨a, l⟩
  · exact Iff.trans ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, fun e => (by cases e), fun _ _ e => by cases e⟩⟩ (hF _ _ _ h)
  · exact ⟨fun g => g.2.1 rfl, fun g => ⟨fun e => (by cases e), fun _ => g, fun _ _ e => by cases e⟩⟩
  · refine Iff.trans ⟨fun g => g.2.2 a l rfl, fun g => ⟨fun e => (by cases e), fun e => (by cases e), fun _ _ e => by cases e; exact g⟩⟩ ?_
    dsimp only; rw [bind_run, then_then]; refine hF _ _ _ fun _ _ => ?_; rw [ite_run, then_ite]; exact if_iff (h _ _) Iff.rfl
def pctStr (v : V) : M T := pctA strA v
def PctStr {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : T → S → Prop) : Prop := PctA (fun v K => StrA v w s y K) v s y K
theorem pctStr_iff {β : Type} {v w s} {y : R β} {K} {k : T → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : PctStr v w s y K ↔ y = Then (pctStr v w s) k := pctA_iff (F := fun v K => StrA v w s y K) (fun _ _ _ h => strA_iff h) h
def pctRep (v : V) : M T := pctA repA v
def PctRep {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : T → S → Prop) : Prop := PctA (fun v K => RepW w y .whole v s K) v s y K
theorem pctRep_iff {β : Type} {v w s} {y : R β} {K} {k : T → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : PctRep v w s y K ↔ y = Then (pctRep v w s) k := pctA_iff (F := fun v K => RepW w y .whole v s K) (fun _ _ _ h => repW_iff h) h
/-- The global n of the module -/
def gY (n : String) : M V := heldM ("synchronize." ++ n) (noGlobalX n)
def GYAt {β : Type} (n : String) (s : S) (y : R β) (K : V → S → Prop) : Prop := Held s ("synchronize." ++ n) (builtinX "NameError" [] (cs "name '" ++ (cs n ++ cs "' is not defined"))) y fun v => K v s
theorem gY_iff {β : Type} {n w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : GYAt n s y K ↔ y = Then (gY n w s) k := held_iff fun _ => h _ _

/-! ### SemLock (:50-126) -/
structure SemArgs where
  self : V
  kind : V
  value : V
  maxvalue : V
  ctx : V
/-- One turn of the search for a free name; i is the number of turns before. -/
def semTurn (a : SemArgs) (u : V) (i : Nat) : L (Nat ⊕ V) := do
  match ← tryL (do let n ← me a.self "_make_name"; let l ← fn "_multiprocessing.SemLock" [a.kind, a.value, a.maxvalue, n, u]; let _ ← sets a.self "_semlock" l; return l) ["FileExistsError"] with
  | .inl _ => if i = 99 then fail (builtinX "FileExistsError" ["OSError"] (cs "cannot find name for semaphore")) else return .inl (i + 1)
  | .inr l => return .inr l
def SemTurn (a : SemArgs) (u : V) (w : World) (i : Nat) (s : S) (y : R (Nat ⊕ V)) : Prop :=
  Caught (fun r : R V => MethK a.self "_make_name" [] [] w s r fun n s => On (w.ask "_multiprocessing.SemLock" [a.kind, a.value, a.maxvalue, n, u] s) r fun l s => Put a.self "_semlock" l w s r fun s => r = (.ok l, s)) ["FileExistsError"] y
    (fun _ s => (i = 99 → y = (.error (builtinX "FileExistsError" ["OSError"] (cs "cannot find name for semaphore")), s)) ∧ (¬i = 99 → y = (.ok (.inl (i + 1)), s))) fun l s => y = (.ok (.inr l), s)
theorem semTurn_iff {a u w} (i s y) : SemTurn a u w i s y ↔ Gives (semTurn a u i) w s y := by unfold SemTurn semTurn; ck
/-- What is done when the semaphore has a name: it is registered, and unlinked at the end. -/
def semTrack (o : V) : L V := do
  if (← rd (← rd o "_semlock") "name") = .none then return .none else do
    let r ← fn "import" [.str (cs "resource_tracker"), V.list [.str (cs "register")]]; let n ← rd (← rd o "_semlock") "name"; let _ ← app r [n, .str (cs "semaphore")]
    let n ← rd (← rd o "_semlock") "name"; let _ ← fn "util.Finalize" [o, .meth (cs "SemLock._cleanup"), V.list [n]] [(cs "exitpriority", .int 0)]; return .none
def SemTrack (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_semlock" w s y fun l s => ReadP l "name" w s y fun n s => (n = .none → y = (.ok .none, s)) ∧
  (¬n = .none → On (w.ask "import" [.str (cs "resource_tracker"), V.list [.str (cs "register")]] s) y fun r s => ReadP o "_semlock" w s y fun l s => ReadP l "name" w s y fun n s => Called r [n, .str (cs "semaphore")] [] w s y fun _ s =>
    ReadP o "_semlock" w s y fun l s => ReadP l "name" w s y fun n s => On (w.ask "util.Finalize" [o, .meth (cs "SemLock._cleanup"), V.list [n]] s [(cs "exitpriority", .int 0)]) y fun _ s => y = (.ok .none, s))
theorem semTrack_iff {o w s y} : SemTrack o w s y ↔ Gives (semTrack o) w s y := by unfold SemTrack semTrack; ck
/-- What follows the making of the semaphore l -/
def semRest (o l : V) : L V := do
  let h ← rd l "handle"; let t ← lift (pctStr h); let _ ← fn "util.debug" [.str (cs "created semlock with handle " ++ t)]; let _ ← me o "_make_methods"
  if (← is (← lift (neM (← rd (cls "sys") "platform") (.str (cs "win32"))))) = true then do let _ ← fn "util.register_after_fork" [o, .meth (cs "_after_fork")]; semTrack o else semTrack o
def SemRest (o l : V) (w : World) (s : S) (y : R V) : Prop := ReadP l "handle" w s y fun h s => PctStr h w s y fun t s => On (w.ask "util.debug" [.str (cs "created semlock with handle " ++ t)] s) y fun _ s => MethK o "_make_methods" [] [] w s y fun _ s =>
  ReadP (.meth (cs "sys")) "platform" w s y fun p s => NotSame p (.str (cs "win32")) w s y fun e s => Truth e w s y fun b s => (b = true → On (w.ask "util.register_after_fork" [o, .meth (cs "_after_fork")] s) y fun _ s => SemTrack o w s y) ∧ (¬b = true → SemTrack o w s y)
theorem semRest_iff {o l w s y} : SemRest o l w s y ↔ Gives (semRest o l) w s y := by
  unfold SemRest semRest; refine step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => pctStr_iff h) fun _ _ => ?_; ck <;> exact semTrack_iff
/-- c is the context. -/
def semWith (a : SemArgs) (c : V) : L V := do
  let m ← me c "get_start_method"; let e ← lift (eqM m (.str (cs "fork"))); let _ ← sets a.self "_is_fork_ctx" e
  let p ← lift (eqM (← rd (cls "sys") "platform") (.str (cs "win32")))
  if (← is p) = true then do let l ← loop (semTurn a p) 0; semRest a.self l else do let u ← rd a.self "_is_fork_ctx"; let l ← loop (semTurn a u) 0; semRest a.self l
def SemWith (a : SemArgs) (c : V) (w : World) (s : S) (y : R V) : Prop := MethK c "get_start_method" [] [] w s y fun m s => Compared m (.str (cs "fork")) w s y fun e s => Put a.self "_is_fork_ctx" e w s y fun s =>
  ReadP (.meth (cs "sys")) "platform" w s y fun p s => Compared p (.str (cs "win32")) w s y fun p s => Truth p w s y fun b s => (b = true → Behind (Runs (SemTurn a p w) 0 s) y fun l s => SemRest a.self l w s y) ∧
    (¬b = true → ReadP a.self "_is_fork_ctx" w s y fun u s => Behind (Runs (SemTurn a u w) 0 s) y fun l s => SemRest a.self l w s y)
theorem semWith_iff {a c w s y} : SemWith a c w s y ↔ Gives (semWith a c) w s y := by unfold SemWith semWith; ck <;> exact behind_iff (fun _ => gives_loop semTurn_iff) fun _ _ => semRest_iff
def semInit (a : SemArgs) : L V := do if a.ctx = .none then do let c ← fn "context._default_context.get_context"; semWith a c else semWith a a.ctx
def SemInitAt (a : SemArgs) (w : World) (s : S) (y : R V) : Prop := (a.ctx = .none → On (w.ask "context._default_context.get_context" [] s) y fun c s => SemWith a c w s y) ∧ (¬a.ctx = .none → SemWith a a.ctx w s y)
theorem semInit_iff {a w s y} : SemInitAt a w s y ↔ Gives (semInit a) w s y := by unfold SemInitAt semInit; ck <;> exact semWith_iff
/-- The inner function _after_fork(obj) of __init__() -/
def afterFork (o : V) : L V := do let _ ← me (← rd o "_semlock") "_after_fork"; return .none
def AfterForkAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_semlock" w s y fun l s => MethK l "_after_fork" [] [] w s y fun _ s => y = (.ok .none, s)
theorem afterFork_iff {o w s y} : AfterForkAt o w s y ↔ Gives (afterFork o) w s y := by unfold AfterForkAt afterFork; ck
def semClean (n : V) : L V := do
  let u ← fn "import" [.str (cs "resource_tracker"), V.list [.str (cs "unregister")]]; let _ ← fn "sem_unlink" [n]; let _ ← app u [n, .str (cs "semaphore")]; return .none
def SemCleanAt (n : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "import" [.str (cs "resource_tracker"), V.list [.str (cs "unregister")]] s) y fun u s => On (w.ask "sem_unlink" [n] s) y fun _ s => Called u [n, .str (cs "semaphore")] [] w s y fun _ s => y = (.ok .none, s)
theorem semClean_iff {n w s y} : SemCleanAt n w s y ↔ Gives (semClean n) w s y := by unfold SemCleanAt semClean; ck
/-- SemLock._make_methods() for n = "_semlock", Condition._make_methods() for n = "_lock" -/
def makeMethods (n : String) (o : V) : L V := do let f ← rd (← rd o n) "acquire"; let _ ← sets o "acquire" f; let f ← rd (← rd o n) "release"; let _ ← sets o "release" f; return .none
def MakeMethodsAt (n : String) (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o n w s y fun l s => ReadP l "acquire" w s y fun f s => Put o "acquire" f w s y fun s => ReadP o n w s y fun l s => ReadP l "release" w s y fun f s =>
  Put o "release" f w s y fun s => y = (.ok .none, s)
theorem makeMethods_iff {n o w s y} : MakeMethodsAt n o w s y ↔ Gives (makeMethods n o) w s y := by unfold MakeMethodsAt makeMethods; ck
/-- `return self.n.m(*args)` -/
def passOn (n m : String) (a : V × List V) : L V := do let v ← me (← rd a.1 n) m a.2; return v
def PassOnAt (n m : String) (a : V × List V) (w : World) (s : S) (y : R V) : Prop := ReadP a.1 n w s y fun l s => MethK l m a.2 [] w s y fun v s => y = (.ok v, s)
theorem passOn_iff {n m a w s y} : PassOnAt n m a w s y ↔ Gives (passOn n m a) w s y := by unfold PassOnAt passOn; ck
def forkT : String := "A SemLock created in a fork context is being shared with a process in a spawn context. This is not supported. Please use the same context to create multiprocessing objects and Process."
def semTuple (l h : V) : L V := do let k ← rd l "kind"; let m ← rd l "maxvalue"; let n ← rd l "name"; return V.list [h, k, m, n]
def SemTuple (l h : V) (w : World) (s : S) (y : R V) : Prop := ReadP l "kind" w s y fun k s => ReadP l "maxvalue" w s y fun m s => ReadP l "name" w s y fun n s => y = (.ok (V.list [h, k, m, n]), s)
theorem semTuple_iff {l h w s y} : SemTuple l h w s y ↔ Gives (semTuple l h) w s y := by unfold SemTuple semTuple; ck
def semState (o : V) : L V := do
  let _ ← fn "context.assert_spawning" [o]; let l ← rd o "_semlock"
  if (← lift isWin) = true then do let p ← fn "context.get_spawning_popen"; let f ← rd p "duplicate_for_child"; let h ← rd l "handle"; let h ← app f [h]; semTuple l h
  else do if (← is (← rd o "_is_fork_ctx")) = true then fail (builtinX "RuntimeError" [] (cs forkT)) else do let h ← rd l "handle"; semTuple l h
def SemStateAt (o : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "context.assert_spawning" [o] s) y fun _ s => ReadP o "_semlock" w s y fun l s => IsWin w s y fun b s =>
  (b = true → On (w.ask "context.get_spawning_popen" [] s) y fun p s => ReadP p "duplicate_for_child" w s y fun f s => ReadP l "handle" w s y fun h s => Called f [h] [] w s y fun h s => SemTuple l h w s y) ∧
  (¬b = true → ReadP o "_is_fork_ctx" w s y fun f s => Truth f w s y fun b s => (b = true → y = (.error (builtinX "RuntimeError" [] (cs forkT)), s)) ∧ (¬b = true → ReadP l "handle" w s y fun h s => SemTuple l h w s y))
theorem semState_iff {o w s y} : SemStateAt o w s y ↔ Gives (semState o) w s y := by unfold SemStateAt semState; ck <;> exact semTuple_iff
/-- `f(*v)`: the members of an object are asked for one after the other. -/
def starL (v : V) : L (List V) := if isObj v = true then listL v else lift (argsM v)
def StarL {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : List V → S → Prop) : Prop := (isObj v = true → ListOf v w s y K) ∧ (¬isObj v = true → ArgsAt v w s y K)
theorem starL_iff {β : Type} {v} {k : List V → L β} {w s y K} (h : ∀ v s, K v s ↔ Gives (k v) w s y) : StarL v w s y K ↔ Gives (starL v >>= k) w s y := by
  unfold StarL starL; rw [gives_ite]; exact gives_if (listOf_iff h) (step_iff (fun _ h => argsM_iff h) h)
/-- a is self and state. -/
def semBack (a : V × V) : L V := do
  let l ← starL a.2; let l ← fn "_multiprocessing.SemLock._rebuild" l; let _ ← sets a.1 "_semlock" l; let h ← lift (itemAt a.2 0); let t ← lift (pctRep h); let _ ← fn "util.debug" [.str (cs "recreated blocker with handle " ++ t)]
  let _ ← me a.1 "_make_methods"; let _ ← sets a.1 "_is_fork_ctx" (.bool false); return .none
def SemBackAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := StarL a.2 w s y fun l s => On (w.ask "_multiprocessing.SemLock._rebuild" l s) y fun l s => Put a.1 "_semlock" l w s y fun s => ItemAt a.2 0 w s y fun h s => PctRep h w s y fun t s =>
  On (w.ask "util.debug" [.str (cs "recreated blocker with handle " ++ t)] s) y fun _ s => MethK a.1 "_make_methods" [] [] w s y fun _ s => Put a.1 "_is_fork_ctx" (.bool false) w s y fun s => y = (.ok .none, s)
theorem semBack_iff {a w s y} : SemBackAt a w s y ↔ Gives (semBack a) w s y := by unfold SemBackAt semBack; refine starL_iff fun _ _ => ?_; ck; exact step_iff (fun _ h => pctRep_iff h) fun _ _ => by ck
def makeName (_ : Unit) : L V := do
  let c ← rd (← fn "process.current_process") "_config"; let p ← lift (itemGet c (.str (cs "semprefix"))); let t ← lift (strA p); let n ← fn "next" [.meth (cs "SemLock._rand")]; let u ← lift (strA n); return .str (t ++ (cs "-" ++ u))
def MakeNameAt (_ : Unit) (w : World) (s : S) (y : R V) : Prop := On (w.ask "process.current_process" [] s) y fun p s => ReadP p "_config" w s y fun c s => ItemGet c (.str (cs "semprefix")) w s y fun p s => StrA p w s y fun t s => On (w.ask "next" [.meth (cs "SemLock._rand")] s) y fun n s =>
  StrA n w s y fun u s => y = (.ok (.str (t ++ (cs "-" ++ u))), s)
theorem makeName_iff {a w s y} : MakeNameAt a w s y ↔ Gives (makeName a) w s y := by unfold MakeNameAt makeName; ck

/-! ### Semaphore, BoundedSemaphore, Lock and RLock (:132-218) -/
/-- a is self, value and ctx. SEMAPHORE is 1 and RECURSIVE_MUTEX is 0. -/
def countInit (a : V × Option V × V) : L V := do let m ← lift (gY "SEM_VALUE_MAX"); let _ ← fn "SemLock.__init__" [a.1, .int 1, dflt a.2.1 (.int 1), m] [(cs "ctx", a.2.2)]; return .none
def CountInitAt (a : V × Option V × V) (w : World) (s : S) (y : R V) : Prop := ∀ v, Arg a.2.1 (.int 1) v → GYAt "SEM_VALUE_MAX" s y fun m s => On (w.ask "SemLock.__init__" [a.1, .int 1, v, m] s [(cs "ctx", a.2.2)]) y fun _ s => y = (.ok .none, s)
theorem gYs {β : Type} {n : String} {k : V → L β} {w s y K} (h : ∀ v s, K v s ↔ Gives (k v) w s y) : GYAt n s y K ↔ Gives (lift (gY n) >>= k) w s y := step_iff (fun _ h => gY_iff h) h
theorem countInit_iff {a w s y} : CountInitAt a w s y ↔ Gives (countInit a) w s y := by unfold CountInitAt countInit; rw [one_iff fun _ => arg_iff]; exact gYs fun _ _ => by ck
def boundInit (a : V × Option V × V) : L V := do let v := dflt a.2.1 (.int 1); let _ ← fn "SemLock.__init__" [a.1, .int 1, v, v] [(cs "ctx", a.2.2)]; return .none
def BoundInitAt (a : V × Option V × V) (w : World) (s : S) (y : R V) : Prop := ∀ v, Arg a.2.1 (.int 1) v → On (w.ask "SemLock.__init__" [a.1, .int 1, v, v] s [(cs "ctx", a.2.2)]) y fun _ s => y = (.ok .none, s)
theorem boundInit_iff {a w s y} : BoundInitAt a w s y ↔ Gives (boundInit a) w s y := by unfold BoundInitAt boundInit; rw [one_iff fun _ => arg_iff]; ck
/-- Lock.__init__() for k = 1 and RLock.__init__() for k = 0; a is self and ctx. -/
def lockInit (k : Int) (a : V × V) : L V := do let _ ← fn "SemLock.__init__" [a.1, .int k, .int 1, .int 1] [(cs "ctx", a.2)]; return .none
def LockInitAt (k : Int) (a : V × V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "SemLock.__init__" [a.1, .int k, .int 1, .int 1] s [(cs "ctx", a.2)]) y fun _ s => y = (.ok .none, s)
theorem lockInit_iff {k a w s y} : LockInitAt k a w s y ↔ Gives (lockInit k a) w s y := by unfold LockInitAt lockInit; ck
/-- `self.get_value()`, or 'unknown' after an Exception -/
def valueNow (o : V) : L V := do match ← tryL (do let v ← me o "get_value"; return v) ["Exception"] with | .inl _ => return .str (cs "unknown") | .inr v => return v
def ValueNow (o : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun r : R V => MethK o "get_value" [] [] w s r fun v s => r = (.ok v, s)) ["Exception"] y (fun _ s => y = (.ok (.str (cs "unknown")), s)) fun v s => y = (.ok v, s)
theorem valueNow_iff {o w s y} : ValueNow o w s y ↔ Gives (valueNow o) w s y := by unfold ValueNow valueNow; ck
def countRepr (o : V) : L V := do let v ← valueNow o; let n ← rd (← rd o "__class__") "__name__"; let t ← lift (strA n); let u ← lift (strA v); return .str (cs "<" ++ (t ++ (cs "(value=" ++ (u ++ cs ")>"))))
def CountReprAt (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (ValueNow o w s) y fun v s => ReadP o "__class__" w s y fun c s => ReadP c "__name__" w s y fun n s => StrA n w s y fun t s => StrA v w s y fun u s =>
  y = (.ok (.str (cs "<" ++ (t ++ (cs "(value=" ++ (u ++ cs ")>"))))), s)
theorem countRepr_iff {o w s y} : CountReprAt o w s y ↔ Gives (countRepr o) w s y := behind_iff (fun _ => valueNow_iff) fun _ _ => by ck
def boundRepr (o : V) : L V := do
  let v ← valueNow o; let n ← rd (← rd o "__class__") "__name__"; let t ← lift (strA n); let u ← lift (strA v); let m ← rd (← rd o "_semlock") "maxvalue"; let x ← lift (strA m)
  return .str (cs "<" ++ (t ++ (cs "(value=" ++ (u ++ (cs ", maxvalue=" ++ (x ++ cs ")>"))))))
def BoundReprAt (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (ValueNow o w s) y fun v s => ReadP o "__class__" w s y fun c s => ReadP c "__name__" w s y fun n s => StrA n w s y fun t s => StrA v w s y fun u s =>
  ReadP o "_semlock" w s y fun l s => ReadP l "maxvalue" w s y fun m s => StrA m w s y fun x s => y = (.ok (.str (cs "<" ++ (t ++ (cs "(value=" ++ (u ++ (cs ", maxvalue=" ++ (x ++ cs ")>"))))))), s)
theorem boundRepr_iff {o w s y} : BoundReprAt o w s y ↔ Gives (boundRepr o) w s y := behind_iff (fun _ => valueNow_iff) fun _ _ => by ck
/-- The name of the process, and of the thread when it is not the main one -/
def whoIs : L V := do
  let n ← rd (← fn "process.current_process") "name"; let t ← rd (← fn "threading.current_thread") "name"
  if (← is (← lift (neM t (.str (cs "MainThread"))))) = true then do let t ← rd (← fn "threading.current_thread") "name"; let x ← lift (plusM "+" (.str (cs "|")) t); let v ← lift (plusM "+=" n x); return v else return n
def WhoIs (w : World) (s : S) (y : R V) : Prop := On (w.ask "process.current_process" [] s) y fun p s => ReadP p "name" w s y fun n s => On (w.ask "threading.current_thread" [] s) y fun t s => ReadP t "name" w s y fun t s =>
  NotSame t (.str (cs "MainThread")) w s y fun e s => Truth e w s y fun b s => (b = true → On (w.ask "threading.current_thread" [] s) y fun t s => ReadP t "name" w s y fun t s => PlusAt "+" (.str (cs "|")) t w s y fun x s => PlusAt "+=" n x w s y fun v s => y = (.ok v, s)) ∧
    (¬b = true → y = (.ok n, s))
theorem whoIs_iff {w s y} : WhoIs w s y ↔ Gives whoIs w s y := by unfold WhoIs whoIs; ck
def lockWho (o : V) : L V := do
  if (← is (← me (← rd o "_semlock") "_is_mine")) = true then whoIs else do
    if (← is (← me (← rd o "_semlock") "_is_zero")) = true then do let c ← me (← rd o "_semlock") "_count"; if (← lift (moreI c 0)) = true then return .str (cs "SomeOtherThread") else return .str (cs "SomeOtherProcess") else return .str (cs "None")
def LockWho (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_semlock" w s y fun l s => MethK l "_is_mine" [] [] w s y fun m s => Truth m w s y fun b s => (b = true → WhoIs w s y) ∧ (¬b = true →
  ReadP o "_semlock" w s y fun l s => MethK l "_is_zero" [] [] w s y fun z s => Truth z w s y fun b s => (b = true → ReadP o "_semlock" w s y fun l s => MethK l "_count" [] [] w s y fun c s => MoreI c 0 w s y fun b s =>
    (b = true → y = (.ok (.str (cs "SomeOtherThread")), s)) ∧ (¬b = true → y = (.ok (.str (cs "SomeOtherProcess")), s))) ∧ (¬b = true → y = (.ok (.str (cs "None")), s)))
theorem lockWho_iff {o w s y} : LockWho o w s y ↔ Gives (lockWho o) w s y := by unfold LockWho lockWho; ck; exact whoIs_iff
def lockShow (o n : V) : L V := do let c ← rd (← rd o "__class__") "__name__"; let t ← lift (strA c); let u ← lift (strA n); return .str (cs "<" ++ (t ++ (cs "(owner=" ++ (u ++ cs ")>"))))
def LockShow (o n : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "__class__" w s y fun c s => ReadP c "__name__" w s y fun c s => StrA c w s y fun t s => StrA n w s y fun u s => y = (.ok (.str (cs "<" ++ (t ++ (cs "(owner=" ++ (u ++ cs ")>"))))), s)
theorem lockShow_iff {o n w s y} : LockShow o n w s y ↔ Gives (lockShow o n) w s y := by unfold LockShow lockShow; ck
def lockRepr (o : V) : L V := do match ← tryL (lockWho o) ["Exception"] with | .inl _ => lockShow o (.str (cs "unknown")) | .inr n => lockShow o n
def LockReprAt (o : V) (w : World) (s : S) (y : R V) : Prop := Caught (LockWho o w s) ["Exception"] y (fun _ s => LockShow o (.str (cs "unknown")) w s y) fun n s => LockShow o n w s y
theorem lockRepr_iff {o w s y} : LockReprAt o w s y ↔ Gives (lockRepr o) w s y := caught_iff (fun _ => lockWho_iff) (fun _ _ => lockShow_iff) fun _ _ => lockShow_iff
/-- The name and the count -/
def rlockWho (o : V) : L (V × V) := do
  if (← is (← me (← rd o "_semlock") "_is_mine")) = true then do let n ← whoIs; let c ← me (← rd o "_semlock") "_count"; return (n, c) else do
    if (← is (← me (← rd o "_semlock") "_is_zero")) = true then do
      let c ← me (← rd o "_semlock") "_count"; if (← lift (moreI c 0)) = true then return (.str (cs "SomeOtherThread"), .str (cs "nonzero")) else return (.str (cs "SomeOtherProcess"), .str (cs "nonzero"))
    else return (.str (cs "None"), .int 0)
def RlockWho (o : V) (w : World) (s : S) (y : R (V × V)) : Prop := ReadP o "_semlock" w s y fun l s => MethK l "_is_mine" [] [] w s y fun m s => Truth m w s y fun b s =>
  (b = true → Behind (WhoIs w s) y fun n s => ReadP o "_semlock" w s y fun l s => MethK l "_count" [] [] w s y fun c s => y = (.ok (n, c), s)) ∧ (¬b = true →
  ReadP o "_semlock" w s y fun l s => MethK l "_is_zero" [] [] w s y fun z s => Truth z w s y fun b s => (b = true → ReadP o "_semlock" w s y fun l s => MethK l "_count" [] [] w s y fun c s => MoreI c 0 w s y fun b s =>
    (b = true → y = (.ok (.str (cs "SomeOtherThread"), .str (cs "nonzero")), s)) ∧ (¬b = true → y = (.ok (.str (cs "SomeOtherProcess"), .str (cs "nonzero")), s))) ∧ (¬b = true → y = (.ok (.str (cs "None"), .int 0), s)))
theorem rlockWho_iff {o w s y} : RlockWho o w s y ↔ Gives (rlockWho o) w s y := by unfold RlockWho rlockWho; ck; exact behind_iff (fun _ => whoIs_iff) fun _ _ => by ck
def rlockShow (o : V) (p : V × V) : L V := do
  let c ← rd (← rd o "__class__") "__name__"; let t ← lift (strA c); let u ← lift (strA p.1); let x ← lift (strA p.2); return .str (cs "<" ++ (t ++ (cs "(" ++ (u ++ (cs ", " ++ (x ++ cs ")>"))))))
def RlockShow (o : V) (p : V × V) (w : World) (s : S) (y : R V) : Prop := ReadP o "__class__" w s y fun c s => ReadP c "__name__" w s y fun c s => StrA c w s y fun t s => StrA p.1 w s y fun u s => StrA p.2 w s y fun x s =>
  y = (.ok (.str (cs "<" ++ (t ++ (cs "(" ++ (u ++ (cs ", " ++ (x ++ cs ")>"))))))), s)
theorem rlockShow_iff {o p w s y} : RlockShow o p w s y ↔ Gives (rlockShow o p) w s y := by unfold RlockShow rlockShow; ck
def rlockRepr (o : V) : L V := do match ← tryL (rlockWho o) ["Exception"] with | .inl _ => rlockShow o (.str (cs "unknown"), .str (cs "unknown")) | .inr p => rlockShow o p
def RlockReprAt (o : V) (w : World) (s : S) (y : R V) : Prop := Caught (RlockWho o w s) ["Exception"] y (fun _ s => RlockShow o (.str (cs "unknown"), .str (cs "unknown")) w s y) fun p s => RlockShow o p w s y
theorem rlockRepr_iff {o w s y} : RlockReprAt o w s y ↔ Gives (rlockRepr o) w s y := caught_iff (fun _ => rlockWho_iff) (fun _ _ => rlockShow_iff) fun _ _ => rlockShow_iff
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy
