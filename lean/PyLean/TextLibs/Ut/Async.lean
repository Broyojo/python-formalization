import PyLean.TextLibs.Ut.Main

/-! Lib/unittest/async_case.py, CPython 3.15.2: IsolatedAsyncioTestCase, with its laws. `c` is the name of the class of self. The runner of asyncio, the context, and the methods of TestCase are of the outside; an `await` is a call that gives what the awaited object gives in the end. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### The object, and the cleanups (:39-91) -/
def asyncInitU (name : V) : M V := do
  let _ ← call "super().__init__" [name]
  set "self._asyncioRunner" .none
  set "self._asyncioTestContext" (← call "contextvars.copy_context")
  return .none
def asyncInit (name : Option V) : M V := asyncInitU (dflt name (st "runTest"))
def AsyncInitAt (name : Option V) (w : World) (s : S) (y : R V) : Prop := ∀ n, Arg name (.str (cs "runTest")) n → On (w.ask "super().__init__" [n] s) y fun _ s =>
  On (w.ask "contextvars.copy_context" [] (s.put [(cs "self._asyncioRunner", .none)])) y fun x s => y = (.ok .none, s.put [(cs "self._asyncioTestContext", x)])
theorem asyncInit_iff {n w s y} : AsyncInitAt n w s y ↔ y = asyncInit n w s := by
  unfold AsyncInitAt asyncInit; rw [one_iff fun _ => arg_iff]; unfold asyncInitU; simp only [bind_run, then_then, ask_run, then_set]; exact on_iff fun _ _ => on_iff fun _ _ => Iff.rfl
/-- What awaiting asyncSetUp() or asyncTearDown() gives: the body is `pass`. -/
def asyncHook : M V := return .none
def addAsyncCleanup (f : V) (args : List V) (kw : Names) : M V := do let _ ← call "self.addCleanup" (f :: args) kw; return .none
def AddAsyncCleanupAt (f : V) (args : List V) (kw : Names) (w : World) (s : S) (y : R V) : Prop := On (w.ask "self.addCleanup" (f :: args) s kw) y fun _ s => y = (.ok .none, s)
theorem addAsyncCleanup_iff {f a k w s y} : AddAsyncCleanupAt f a k w s y ↔ y = addAsyncCleanup f a k w s := by unfold AddAsyncCleanupAt addAsyncCleanup; rw [bind_run]; exact on_iff fun _ _ => Iff.rfl
def notAwaitable (v : V) : X := typeX (cs "'" ++ (typeName v ++ cs "' object can't be awaited"))
def awaitM (v : V) : M V := if plain v = true then raise (notAwaitable v) else call "await" [v]
def Awaited {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (plain v = true → y = (.error (notAwaitable v), s)) ∧ (¬plain v = true → On (w.ask "await" [v] s) y K)
theorem awaitM_iff {β : Type} {v w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Awaited v w s y K ↔ y = Then (awaitM v w s) k := by
  unfold Awaited awaitM; rw [ite_run, then_ite]; exact if_iff Iff.rfl (on_iff h)
/-- A StopIteration cannot leave a coroutine. -/
def coStopX : X := builtinX "RuntimeError" [] (cs "coroutine raised StopIteration")
def coStop {α : Type} (r : R α) : R α := match r with | (.error e, s) => (.error (if e.is "StopIteration" = true then coStopX else e), s) | r => r
def CoStop {α : Type} (x y : R α) : Prop := (∀ e s, x = (.error e, s) → e.is "StopIteration" = true → y = (.error (builtinX "RuntimeError" [] (cs "coroutine raised StopIteration")), s)) ∧ ((¬∃ e s, x = (.error e, s) ∧ e.is "StopIteration" = true) → y = x)
theorem coStop_iff {α : Type} {x y : R α} : CoStop x y ↔ y = coStop x := by
  unfold CoStop coStop coStopX
  rcases x with ⟨e | v, s⟩
  · simp only
    by_cases h : e.is "StopIteration" = true
    · rw [if_pos h]; exact ⟨fun l => l.1 _ _ rfl h, fun l => ⟨fun _ _ q _ => (by cases q; exact l), fun q => absurd ⟨_, _, rfl, h⟩ q⟩⟩
    · rw [if_neg h]; exact ⟨fun l => l.2 fun ⟨_, _, q, p⟩ => (by cases q; exact h p), fun l => ⟨fun _ _ q p => (by cases q; exact absurd p h), fun _ => l⟩⟩
  · exact ⟨fun l => l.2 fun ⟨_, _, q, _⟩ => (by cases q), fun l => ⟨fun _ _ q => (by cases q), fun _ => l⟩⟩
def noAsyncText : T := cs "' object does not support the asynchronous context manager protocol"
def useSync : T := cs " but it supports the context manager protocol. Did you mean to use enterContext()?"
def enterBody (cm : V) : M V := do
  let c ← call "type" [cm]
  let (enter, exit) ← tryX (readTwo c "__aenter__" "__aexit__") ["AttributeError"] fun _ => do
    let m ← shown (← readP c "__module__")
    let q ← shown (← readP c "__qualname__")
    let sync ← tryX (do let _ ← readTwo c "__enter__" "__exit__"; return true) ["AttributeError"] fun _ => return false
    raise (typeX (cs "'" ++ (m ++ (cs "." ++ (q ++ (noAsyncText ++ if sync = true then useSync else []))))))
  let r ← awaitM (← callV enter [cm])
  let _ ← call "self.addAsyncCleanup" [exit, cm, .none, .none, .none]
  return r
def EnterBody (cm : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "type" [cm] s) y fun c s => ∀ x, TwoAt c "__aenter__" "__aexit__" w s x →
  Or x ["AttributeError"] y (fun _ s => ReadP c "__module__" w s y fun m s => Shown m w s y fun m s => ReadP c "__qualname__" w s y fun q s => Shown q w s y fun q s => ∀ x, TwoAt c "__enter__" "__exit__" w s x → Or x ["AttributeError"] y
      (fun _ s => y = (.error (typeX (cs "'" ++ (m ++ (cs "." ++ (q ++ cs "' object does not support the asynchronous context manager protocol"))))), s))
      (fun _ s => y = (.error (typeX (cs "'" ++ (m ++ (cs "." ++ (q ++ (cs "' object does not support the asynchronous context manager protocol" ++ cs " but it supports the context manager protocol. Did you mean to use enterContext()?")))))), s)))
    fun f s => Called f.1 [cm] [] w s y fun a s => Awaited a w s y fun r s => On (w.ask "self.addAsyncCleanup" [f.2, cm, .none, .none, .none] s) y fun _ s => y = (.ok r, s)
theorem enterBody_iff {a w s y} : EnterBody a w s y ↔ y = enterBody a w s := by
  unfold enterBody EnterBody; simp only [bind_run, ask_run, then_then, try_run, then_else, pure_run, then_ok, raise_run, then_error]
  refine on_iff fun c s => (one_iff fun _ => two_iff).trans (or_iff (fun _ s => readP_iff fun _ _ => shown_iff fun _ _ => readP_iff fun _ _ => shown_iff fun _ s => (one_iff fun _ => two_iff).trans ?_) fun f s => called_iff fun _ _ => awaitM_iff fun _ _ => on_iff fun _ _ => Iff.rfl)
  rcases readTwo c "__enter__" "__exit__" _ s with ⟨e | v, s⟩
  · refine (or_iff (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl).trans ?_
    unfold Else noAsyncText; simp only [then_error]
    by_cases h : (["AttributeError"].any e.is) = true
    · rw [if_pos h, if_pos h]; simp only [then_ok, Bool.false_eq_true, if_false, List.append_nil]
    · rw [if_neg h, if_neg h]
  · exact (or_iff (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl).trans Iff.rfl
/-- What awaiting `self.enterAsyncContext(cm)` gives -/
def enterAsync (cm : V) : M V := fun w s => coStop (enterBody cm w s)
def EnterAsyncAt (cm : V) (w : World) (s : S) (y : R V) : Prop := ∀ x, EnterBody cm w s x → CoStop x y
theorem enterAsync_iff {a w s y} : EnterAsyncAt a w s y ↔ y = enterAsync a w s := (one_iff fun _ => enterBody_iff).trans coStop_iff

/-! ### The calls of the methods (:93-133) -/
/-- `self._asyncioTestContext.run(self.n)` -/
def inContext (c : T) (n : String) : M Unit := do let _ ← meth (← sf c "_asyncioTestContext") "run" [cls n]; return ()
def InContext {β : Type} (c : T) (n : String) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := Self s c "_asyncioTestContext" y fun x => Meth x "run" [.meth (cs n)] w s y fun _ s => K s
theorem inContext_iff {β : Type} {c n w s} {y : R β} {K} {k : Unit → S → R β} (h : ∀ s, K s ↔ y = k () s) : InContext c n w s y K ↔ y = Then (inContext c n w s) k := by
  unfold InContext inContext; simp only [bind_run, then_then, pure_run, then_ok]; exact self_iff fun _ => meth_iff fun _ _ => h _
def asyncCallSetUp (c : T) : M V := do
  let _ ← meth (← sf c "_asyncioRunner") "get_loop"
  inContext c "self.setUp"
  let _ ← call "self._callAsync" [cls "self.asyncSetUp"]
  return .none
def AsyncCallSetUpAt (c : T) (w : World) (s : S) (y : R V) : Prop := Self s c "_asyncioRunner" y fun r => Meth r "get_loop" [] w s y fun _ s => InContext c "self.setUp" w s y fun s => On (w.ask "self._callAsync" [.meth (cs "self.asyncSetUp")] s) y fun _ s => y = (.ok .none, s)
theorem asyncCallSetUp_iff {c w s y} : AsyncCallSetUpAt c w s y ↔ y = asyncCallSetUp c w s := by
  unfold AsyncCallSetUpAt asyncCallSetUp; simp only [bind_run, ask_run]; exact self_iff fun _ => meth_iff fun _ _ => inContext_iff fun _ => on_iff fun _ _ => Iff.rfl
def asyncCallTearDown (c : T) : M V := do let _ ← call "self._callAsync" [cls "self.asyncTearDown"]; inContext c "self.tearDown"; return .none
def AsyncCallTearDownAt (c : T) (w : World) (s : S) (y : R V) : Prop := On (w.ask "self._callAsync" [.meth (cs "self.asyncTearDown")] s) y fun _ s => InContext c "self.tearDown" w s y fun s => y = (.ok .none, s)
theorem asyncCallTearDown_iff {c w s y} : AsyncCallTearDownAt c w s y ↔ y = asyncCallTearDown c w s := by
  unfold AsyncCallTearDownAt asyncCallTearDown; simp only [bind_run, ask_run]; exact on_iff fun _ _ => inContext_iff fun _ => Iff.rfl
/-- self and function can be given by name here, as `/` is not in the signature (:114): so a keyword of this name is refused. -/
def clashX (n : T) : X := typeX (cs "IsolatedAsyncioTestCase._callCleanup() got multiple values for argument '" ++ (n ++ cs "'"))
def ownName (k : T × V) : Bool := decide (k.1 = cs "self" ∨ k.1 = cs "function")
def asyncCallCleanup (f : V) (args : List V) (kw : Names) : M V := match kw.find? ownName with
  | some k => raise (clashX k.1)
  | none => do let _ ← call "self._callMaybeAsync" (f :: args) kw; return .none
def AsyncCallCleanupAt (f : V) (args : List V) (kw : Names) (w : World) (s : S) (y : R V) : Prop :=
  FirstIn ownName kw (fun k => y = (.error (typeX (cs "IsolatedAsyncioTestCase._callCleanup() got multiple values for argument '" ++ (k.1 ++ cs "'"))), s)) (On (w.ask "self._callMaybeAsync" (f :: args) s kw) y fun _ s => y = (.ok .none, s))
theorem asyncCallCleanup_iff {f a k w s y} : AsyncCallCleanupAt f a k w s y ↔ y = asyncCallCleanup f a k w s := by
  unfold AsyncCallCleanupAt asyncCallCleanup; rw [firstIn_iff]; cases k.find? ownName with
  | some _ => exact Iff.rfl
  | none => dsimp only; rw [bind_run]; exact on_iff fun _ _ => Iff.rfl
/-- The message is a tuple with one text in it: a comma stands behind it in the source (:104-107). -/
def asyncCallTest (method : V) : M V := do
  let r ← call "self._callMaybeAsync" [method]
  if r = .none then return .none else do
    let m ← shown method
    let k ← reprM (← readA (← call "type" [r]) "__name__")
    let _ ← call "warnings.warn" [V.list [.str (cs "It is deprecated to return a value that is not None from a test case (" ++ (m ++ (cs " returned " ++ (k ++ cs ")"))))], cls "DeprecationWarning"] [(cs "stacklevel", .int 4)]
    return .none
def AsyncCallTestAt (method : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "self._callMaybeAsync" [method] s) y fun r s => (r = .none → y = (.ok .none, s)) ∧ (¬r = .none →
  Shown method w s y fun m s => On (w.ask "type" [r] s) y fun k s => Read k "__name__" w s y fun k s => Repr k w s y fun k s =>
    On (w.ask "warnings.warn" [.cons (.str (cs "It is deprecated to return a value that is not None from a test case (" ++ (m ++ (cs " returned " ++ (k ++ cs ")"))))) .nil, .meth (cs "DeprecationWarning")] s [(cs "stacklevel", .int 4)]) y fun _ s => y = (.ok .none, s))
theorem asyncCallTest_iff {a w s y} : AsyncCallTestAt a w s y ↔ y = asyncCallTest a w s := by
  unfold asyncCallTest AsyncCallTestAt; simp only [bind_run, ite_run, ask_run]
  exact on_iff fun _ _ => if_iff Iff.rfl (shown_iff fun _ _ => on_iff fun _ _ => read_iff fun _ _ => repr_iff fun _ _ => on_iff fun _ _ => Iff.rfl)
def assertT (t : T) : X := builtinX "AssertionError" [] t
/-- `self._asyncioRunner.run(func(*args, **kwargs), context=self._asyncioTestContext)`: the method run is looked up before func is called. -/
def onRunner (c : T) (f : V) (args : List V) (kw : Names) : M V := do
  let r ← readP (← sf c "_asyncioRunner") "run"
  let co ← callV f args kw
  callV r [co] [(cs "context", ← sf c "_asyncioTestContext")]
def OnRunner (c : T) (f : V) (args : List V) (kw : Names) (w : World) (y : R V) (s : S) : Prop := Self s c "_asyncioRunner" y fun r => ReadP r "run" w s y fun r s => Called f args kw w s y fun co s => Self s c "_asyncioTestContext" y fun x => y = callV r [co] [(cs "context", x)] w s
theorem onRunner_iff {c f a k w y s} : OnRunner c f a k w y s ↔ y = onRunner c f a k w s := by
  unfold OnRunner onRunner; simp only [bind_run]; exact self_iff fun _ => readP_iff fun _ _ => called_iff fun _ _ => self_iff fun _ => Iff.rfl
abbrev CallArgs := T × V × List V × Names
def callAsync (a : CallArgs) : M V := do
  if (← sf a.1 "_asyncioRunner") = .none then raise (assertT (cs "asyncio runner is not initialized"))
  else if (← truthM (← call "inspect.iscoroutinefunction" [a.2.1])) = true then onRunner a.1 a.2.1 a.2.2.1 a.2.2.2
  else do raise (assertT ((← reprM a.2.1) ++ cs " is not an async function"))
def CallAsyncAt (a : CallArgs) (w : World) (s : S) (y : R V) : Prop := Self s a.1 "_asyncioRunner" y fun r => (r = .none → y = (.error (assertT (cs "asyncio runner is not initialized")), s)) ∧
  (¬r = .none → On (w.ask "inspect.iscoroutinefunction" [a.2.1] s) y fun b s => Truth b w s y fun b s => (b = true → OnRunner a.1 a.2.1 a.2.2.1 a.2.2.2 w y s) ∧ (¬b = true → Repr a.2.1 w s y fun t s => y = (.error (assertT (t ++ cs " is not an async function")), s)))
theorem callAsync_iff {a w s y} : CallAsyncAt a w s y ↔ y = callAsync a w s := by
  unfold CallAsyncAt callAsync; simp only [bind_run, ite_run, ask_run]; exact self_iff fun _ => if_iff Iff.rfl (on_iff fun _ _ => truth_iff fun _ _ => if_iff onRunner_iff (repr_iff fun _ _ => Iff.rfl))
def callMaybe (a : CallArgs) : M V := do
  if (← sf a.1 "_asyncioRunner") = .none then raise (assertT (cs "asyncio runner is not initialized"))
  else if (← truthM (← call "inspect.iscoroutinefunction" [a.2.1])) = true then onRunner a.1 a.2.1 a.2.2.1 a.2.2.2
  else do methK (← sf a.1 "_asyncioTestContext") "run" (a.2.1 :: a.2.2.1) a.2.2.2
def CallMaybeAt (a : CallArgs) (w : World) (s : S) (y : R V) : Prop := Self s a.1 "_asyncioRunner" y fun r => (r = .none → y = (.error (assertT (cs "asyncio runner is not initialized")), s)) ∧
  (¬r = .none → On (w.ask "inspect.iscoroutinefunction" [a.2.1] s) y fun b s => Truth b w s y fun b s => (b = true → OnRunner a.1 a.2.1 a.2.2.1 a.2.2.2 w y s) ∧
    (¬b = true → Self s a.1 "_asyncioTestContext" y fun x => MethK x "run" (a.2.1 :: a.2.2.1) a.2.2.2 w s y fun r s => y = (.ok r, s)))
theorem callMaybe_iff {a w s y} : CallMaybeAt a w s y ↔ y = callMaybe a w s := by
  unfold CallMaybeAt callMaybe; simp only [bind_run, ite_run, ask_run]
  refine self_iff fun _ => if_iff Iff.rfl (on_iff fun _ _ => truth_iff fun _ _ => if_iff onRunner_iff (self_iff fun _ => ?_))
  rw [methK_iff fun _ _ => Iff.rfl, then_pure]

/-! ### The runner (:135-158) -/
def setupRunner (c : T) : M V := do
  if (← sf c "_asyncioRunner") = .none then do
    set "self._asyncioRunner" (← call "asyncio.Runner" [] [(cs "debug", .bool true), (cs "loop_factory", ← orClass "self.loop_factory" .none)]); return .none
  else raise (assertT (cs "asyncio runner is already initialized"))
def SetupRunnerAt (c : T) (w : World) (s : S) (y : R V) : Prop := Self s c "_asyncioRunner" y fun r =>
  (r = .none → OrClass s "self.loop_factory" .none fun f => On (w.ask "asyncio.Runner" [] s [(cs "debug", .bool true), (cs "loop_factory", f)]) y fun r s => y = (.ok .none, s.put [(cs "self._asyncioRunner", r)])) ∧
  (¬r = .none → y = (.error (assertT (cs "asyncio runner is already initialized")), s))
theorem setupRunner_iff {c w s y} : SetupRunnerAt c w s y ↔ y = setupRunner c w s := by
  unfold SetupRunnerAt setupRunner; simp only [bind_run, ite_run, ask_run, then_then, then_set]; exact self_iff fun _ => if_iff (orClass_iff fun _ => on_iff fun _ _ => Iff.rfl) Iff.rfl
/-- The attribute stays as it is. -/
def tearRunner (c : T) : M V := do let _ ← meth (← sf c "_asyncioRunner") "close"; return .none
def TearRunnerAt (c : T) (w : World) (s : S) (y : R V) : Prop := Self s c "_asyncioRunner" y fun r => Meth r "close" [] w s y fun _ s => y = (.ok .none, s)
theorem tearRunner_iff {c w s y} : TearRunnerAt c w s y ↔ y = tearRunner c w s := by unfold TearRunnerAt tearRunner; simp only [bind_run]; exact self_iff fun _ => meth_iff fun _ _ => Iff.rfl
def asyncRunU (result : V) : M V := do
  let _ ← call "self._setupAsyncioRunner"
  finally_ (call "super().run" [result]) (do let _ ← call "self._tearDownAsyncioRunner"; return ())
def asyncRun (result : Option V) : M V := asyncRunU (dflt result .none)
/-- What super().run gives is the outcome, an exception too, unless the end of the runner raises: then it is this exception. -/
def AsyncRunAt (result : Option V) (w : World) (s : S) (y : R V) : Prop := ∀ r, Arg result .none r → On (w.ask "self._setupAsyncioRunner" [] s) y fun _ s => ∀ x t, w.ask "super().run" [r] s = (x, t) → On (w.ask "self._tearDownAsyncioRunner" [] t) y fun _ t => y = (x, t)
theorem asyncRun_iff {a w s y} : AsyncRunAt a w s y ↔ y = asyncRun a w s := by
  unfold AsyncRunAt asyncRun; rw [one_iff fun _ => arg_iff]; unfold asyncRunU; rw [bind_run]
  refine on_iff fun _ s => ?_
  have e : (finally_ (call "super().run" [dflt a .none]) (do let _ ← call "self._tearDownAsyncioRunner"; return ()) : M V) w s = Then (w.ask "self._tearDownAsyncioRunner" [] (w.ask "super().run" [dflt a .none] s).2) fun _ t => ((w.ask "super().run" [dflt a .none] s).1, t) := by
    unfold finally_; simp only [bind_run, then_then, ask_run]; rfl
  rw [e]
  have q : ∀ x t, w.ask "super().run" [dflt a .none] s = (x, t) → (On (w.ask "self._tearDownAsyncioRunner" [] t) y (fun _ t => y = (x, t)) ↔ y = Then (w.ask "self._tearDownAsyncioRunner" [] t) fun _ t => (x, t)) := fun x t _ => on_iff fun _ _ => Iff.rfl
  exact ⟨fun l => (q _ _ rfl).1 (l _ _ rfl), fun l x t z => by rw [z] at l; exact (q x t z).2 l⟩
/-- There is no `finally` here: behind an exception of the test the runner stays open. -/
def asyncDebug : M V := do let _ ← call "self._setupAsyncioRunner"; let _ ← call "super().debug"; let _ ← call "self._tearDownAsyncioRunner"; return .none
def AsyncDebugAt (w : World) (s : S) (y : R V) : Prop := On (w.ask "self._setupAsyncioRunner" [] s) y fun _ s => On (w.ask "super().debug" [] s) y fun _ s => On (w.ask "self._tearDownAsyncioRunner" [] s) y fun _ s => y = (.ok .none, s)
theorem asyncDebug_iff {w s y} : AsyncDebugAt w s y ↔ y = asyncDebug w s := by unfold AsyncDebugAt asyncDebug; simp only [bind_run, ask_run]; exact on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => Iff.rfl
def asyncDel (c : T) : M V := do if (← sf c "_asyncioRunner") ≠ .none then do let _ ← call "self._tearDownAsyncioRunner"; return .none else return .none
def AsyncDelAt (c : T) (w : World) (s : S) (y : R V) : Prop := Self s c "_asyncioRunner" y fun r => (r ≠ .none → On (w.ask "self._tearDownAsyncioRunner" [] s) y fun _ s => y = (.ok .none, s)) ∧ (¬r ≠ .none → y = (.ok .none, s))
theorem asyncDel_iff {c w s y} : AsyncDelAt c w s y ↔ y = asyncDel c w s := by unfold AsyncDelAt asyncDel; simp only [bind_run, ite_run, ask_run]; exact self_iff fun _ => if_iff (on_iff fun _ _ => Iff.rfl) Iff.rfl

/-! ### A second run -/
/-- The methods of self in their own form, in place of the calls: what `run` does to the runner, for a test that gives `x`. -/
def runOnce (c : T) (test : M V) : M V := do let _ ← setupRunner c; finally_ test (do let _ ← tearRunner c; return ())
end PyLean.TextLibs.Pdb.Out.Dt.Ut
