import PyLean.TextLibs.Ut.MainWrong
import PyLean.TextLibs.Ut.Async

/-! The laws of IsolatedAsyncioTestCase (Lib/unittest/async_case.py), wrong functions that do not have them, and two properties that it does not have -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

def ayNs : List String := ["self._asyncioRunner", "self._asyncioTestContext", "self.loop_factory"]
def ayS (more : List (String × V) := []) : S := have_ (more ++ [("self._asyncioRunner", .obj 50), ("self._asyncioTestContext", .obj 51)])
/-- An attribute is obj 8, and what is asked besides is given by name. -/
def ayW (l : List (String × A) := []) : World := by_ (l ++ [("getattr", o 8)])

/-! ### The object, and the cleanups -/
def AsyncInitL (p : Option V → M V) : Prop := Obeys AsyncInitAt p
theorem asyncInit_law : AsyncInitL asyncInit := obeys fun _ _ _ _ => asyncInit_iff
theorem asyncInit_wrong {p} (a w) (d : look ayNs (p a w ab) ≠ look ayNs (asyncInit a w ab)) : ¬AsyncInitL p := not_obeys (At := AsyncInitAt) (fun _ _ _ _ => asyncInit_iff) ayNs a w ab d
theorem asyncInit_wrong1 : ¬AsyncInitL (fun a => asyncInitU (dflt a (st "test"))) := asyncInit_wrong none w0 (by decide +kernel)
/-- The runner is made at once. -/
theorem asyncInit_wrong2 : ¬AsyncInitL (fun a => do let r ← asyncInit a; let _ ← setupRunner C1; return r) := asyncInit_wrong none w0 (by decide +kernel)
/-- The attribute is there before super() is asked, so that `__del__` finds it behind an error. -/
theorem asyncInit_wrong3 : ¬AsyncInitL (fun a => do set "self._asyncioRunner" .none; asyncInit a) := asyncInit_wrong none (tell [VE]) (by decide +kernel)
def HookL (p : M V) : Prop := GivesL .none p
theorem asyncHook_law : HookL asyncHook := fun _ _ => rfl
theorem asyncHook_wrong {p : M V} (w s) (d : look ayNs (p w s) ≠ look ayNs ((.ok .none, s) : R V)) : ¬HookL p := fun h => d (by rw [h w s])
theorem asyncHook_wrong1 : ¬HookL (return .bool true) := asyncHook_wrong w0 ab (by decide +kernel)
theorem asyncHook_wrong2 : ¬HookL (call "self.setUp") := asyncHook_wrong w0 ab (by decide +kernel)
theorem asyncHook_wrong3 : ¬HookL (raise (builtinX "NotImplementedError" ["RuntimeError"] [])) := asyncHook_wrong w0 ab (by decide +kernel)
abbrev FnArgs := V × List V × Names
def AddAsyncL (p : FnArgs → M V) : Prop := Obeys (fun a => AddAsyncCleanupAt a.1 a.2.1 a.2.2) p
theorem addAsync_law : AddAsyncL fun a => addAsyncCleanup a.1 a.2.1 a.2.2 := obeys fun _ _ _ _ => addAsyncCleanup_iff
def fnA : FnArgs := (.obj 1, [.int 2], [(cs "k", .int 3)])
theorem addAsync_wrong {p} (w) (d : look ayNs (p fnA w ab) ≠ look ayNs (addAsyncCleanup fnA.1 fnA.2.1 fnA.2.2 w ab)) : ¬AddAsyncL p := not_obeys (f := fun a : FnArgs => addAsyncCleanup a.1 a.2.1 a.2.2) (fun _ _ _ _ => addAsyncCleanup_iff) ayNs fnA w ab d
theorem addAsync_wrong1 : ¬AddAsyncL (fun a => addAsyncCleanup a.1 a.2.1 []) := addAsync_wrong w0 (by decide +kernel)
theorem addAsync_wrong2 : ¬AddAsyncL (fun a => call "self.addCleanup" (a.1 :: a.2.1) a.2.2) := addAsync_wrong (tell [o 4]) (by decide +kernel)
theorem addAsync_wrong3 : ¬AddAsyncL (fun a => quiet (addAsyncCleanup a.1 a.2.1 a.2.2)) := addAsync_wrong (tell [.error TE]) (by decide +kernel)
def EnterAsyncL (p : V → M V) : Prop := Obeys EnterAsyncAt p
theorem enterAsync_law : EnterAsyncL enterAsync := obeys fun _ _ _ _ => enterAsync_iff
theorem enterAsync_wrong {p} (w) (d : look ayNs (p (.obj 1) w ab) ≠ look ayNs (enterAsync (.obj 1) w ab)) : ¬EnterAsyncL p := not_obeys (At := EnterAsyncAt) (fun _ _ _ _ => enterAsync_iff) ayNs (.obj 1) w ab d
/-- A manager that is not async, but has `__enter__` and `__exit__` -/
def syncCm : World := tell [o 2, .error AE, .ok (st "m"), .ok (st "K"), o 3, o 4]
/-- The cleanup is `__aexit__` of the object without its arguments. -/
theorem enterAsync_wrong1 : ¬EnterAsyncL (fun c => altered (renamed "self.addAsyncCleanup" fun c => { c with args := c.args.take 2 }) (enterAsync c)) := enterAsync_wrong (tell [o 2, o 3, o 4, o 5, o 6]) (by decide +kernel)
/-- The cleanup is added before the manager was entered. -/
theorem enterAsync_wrong2 : ¬EnterAsyncL (fun cm => do let c ← call "type" [cm]; let (a, b) ← readTwo c "__aenter__" "__aexit__"; let _ ← call "self.addAsyncCleanup" [b, cm, .none, .none, .none]; awaitM (← callV a [cm])) := enterAsync_wrong (tell [o 2, o 3, o 4, .error RT]) (by decide +kernel)
/-- What `__aenter__` gives is not awaited. -/
theorem enterAsync_wrong3 : ¬EnterAsyncL (fun cm => do let c ← call "type" [cm]; let (a, b) ← readTwo c "__aenter__" "__aexit__"; let r ← callV a [cm]; let _ ← call "self.addAsyncCleanup" [b, cm, .none, .none, .none]; return r) := enterAsync_wrong (tell [o 2, o 3, o 4, o 5, o 6]) (by decide +kernel)
/-- The hint to enterContext is missing. -/
theorem enterAsync_wrong4 : ¬EnterAsyncL (fun cm => tryX (enterAsync cm) ["TypeError"] fun e => raise { e with text := e.text.take (e.text.length - useSync.length) }) := enterAsync_wrong syncCm (by decide +kernel)
/-- The AttributeError goes on. -/
theorem enterAsync_wrong5 : ¬EnterAsyncL (fun cm => do let c ← call "type" [cm]; let (a, b) ← readTwo c "__aenter__" "__aexit__"; let r ← awaitM (← callV a [cm]); let _ ← call "self.addAsyncCleanup" [b, cm, .none, .none, .none]; return r) := enterAsync_wrong syncCm (by decide +kernel)

/-- A StopIteration of addAsyncCleanup leaves the coroutine as it is. -/
theorem enterAsync_wrong6 : ¬EnterAsyncL enterBody := enterAsync_wrong (tell [o 2, o 3, o 4, o 5, o 6, .error stopIt]) (by decide +kernel)

/-! ### The calls of the methods -/
def CallSetUpL (p : T → M V) : Prop := Obeys AsyncCallSetUpAt p
theorem asyncSetUp_law : CallSetUpL asyncCallSetUp := obeys fun _ _ _ _ => asyncCallSetUp_iff
theorem asyncSetUp_wrong {p} (w) (d : look ayNs (p C1 w ayS) ≠ look ayNs (asyncCallSetUp C1 w ayS)) : ¬CallSetUpL p := not_obeys (At := AsyncCallSetUpAt) (fun _ _ _ _ => asyncCallSetUp_iff) ayNs C1 w ayS d
/-- setUp runs before there is a loop. -/
theorem asyncSetUp_wrong1 : ¬CallSetUpL (fun c => do inContext c "self.setUp"; let _ ← meth (← sf c "_asyncioRunner") "get_loop"; let _ ← call "self._callAsync" [cls "self.asyncSetUp"]; return .none) := asyncSetUp_wrong (ayW) (by decide +kernel)
/-- setUp runs outside of the context. -/
theorem asyncSetUp_wrong2 : ¬CallSetUpL (fun c => do let _ ← meth (← sf c "_asyncioRunner") "get_loop"; let _ ← call "self.setUp"; let _ ← call "self._callAsync" [cls "self.asyncSetUp"]; return .none) := asyncSetUp_wrong (ayW) (by decide +kernel)
/-- asyncSetUp first -/
theorem asyncSetUp_wrong3 : ¬CallSetUpL (fun c => do let _ ← meth (← sf c "_asyncioRunner") "get_loop"; let _ ← call "self._callAsync" [cls "self.asyncSetUp"]; inContext c "self.setUp"; return .none) := asyncSetUp_wrong (ayW) (by decide +kernel)
def CallTearDownL (p : T → M V) : Prop := Obeys AsyncCallTearDownAt p
theorem asyncTear_law : CallTearDownL asyncCallTearDown := obeys fun _ _ _ _ => asyncCallTearDown_iff
theorem asyncTear_wrong {p} (w) (d : look ayNs (p C1 w ayS) ≠ look ayNs (asyncCallTearDown C1 w ayS)) : ¬CallTearDownL p := not_obeys (At := AsyncCallTearDownAt) (fun _ _ _ _ => asyncCallTearDown_iff) ayNs C1 w ayS d
/-- tearDown first -/
theorem asyncTear_wrong1 : ¬CallTearDownL (fun c => do inContext c "self.tearDown"; let _ ← call "self._callAsync" [cls "self.asyncTearDown"]; return .none) := asyncTear_wrong (ayW) (by decide +kernel)
/-- tearDown runs also when asyncTearDown failed. -/
theorem asyncTear_wrong2 : ¬CallTearDownL (fun c => do finally_ (call "self._callAsync" [cls "self.asyncTearDown"]) (inContext c "self.tearDown")) := asyncTear_wrong (ayW [("self._callAsync", VE)]) (by decide +kernel)
theorem asyncTear_wrong3 : ¬CallTearDownL (fun _ => do let _ ← call "self._callAsync" [cls "self.asyncTearDown"]; let _ ← call "self.tearDown"; return .none) := asyncTear_wrong (ayW) (by decide +kernel)
def AsyncCleanupL (p : FnArgs → M V) : Prop := Obeys (fun a => AsyncCallCleanupAt a.1 a.2.1 a.2.2) p
theorem asyncCleanup_law : AsyncCleanupL fun a => asyncCallCleanup a.1 a.2.1 a.2.2 := obeys fun _ _ _ _ => asyncCallCleanup_iff
theorem asyncCleanup_wrong {p} (w) (d : look ayNs (p fnA w ab) ≠ look ayNs (asyncCallCleanup fnA.1 fnA.2.1 fnA.2.2 w ab)) : ¬AsyncCleanupL p := not_obeys (f := fun a : FnArgs => asyncCallCleanup a.1 a.2.1 a.2.2) (fun _ _ _ _ => asyncCallCleanup_iff) ayNs fnA w ab d
theorem asyncCleanup_wrong1 : ¬AsyncCleanupL (fun a => asyncCallCleanup a.1 a.2.1 []) := asyncCleanup_wrong w0 (by decide +kernel)
/-- Only for coroutine functions -/
theorem asyncCleanup_wrong2 : ¬AsyncCleanupL (fun a => altered (renamed "self._callMaybeAsync" fun c => { c with fn := cs "self._callAsync" }) (asyncCallCleanup a.1 a.2.1 a.2.2)) := asyncCleanup_wrong w0 (by decide +kernel)
/-- With `/` behind function, as in case.py -/
theorem asyncCleanup_wrong4 : ¬AsyncCleanupL (fun a => do let _ ← call "self._callMaybeAsync" (a.1 :: a.2.1) a.2.2; return .none) :=
  not_obeys (f := fun a : FnArgs => asyncCallCleanup a.1 a.2.1 a.2.2) (fun _ _ _ _ => asyncCallCleanup_iff) ayNs (.obj 1, [], [(cs "function", .int 3)]) w0 ab (by decide +kernel)
/-- What the cleanup gives is the answer. -/
theorem asyncCleanup_wrong3 : ¬AsyncCleanupL (fun a => call "self._callMaybeAsync" (a.1 :: a.2.1) a.2.2) := asyncCleanup_wrong (tell [o 4]) (by decide +kernel)
def CallTestL (p : V → M V) : Prop := Obeys AsyncCallTestAt p
theorem callTest_law : CallTestL asyncCallTest := obeys fun _ _ _ _ => asyncCallTest_iff
theorem callTest_wrong {p} (w) (d : look ayNs (p (st "m") w ab) ≠ look ayNs (asyncCallTest (st "m") w ab)) : ¬CallTestL p := not_obeys (At := AsyncCallTestAt) (fun _ _ _ _ => asyncCallTest_iff) ayNs (st "m") w ab d
/-- The test gives 5, an int. -/
def fiveW : World := by_ [("self._callMaybeAsync", .ok (.int 5)), ("type", o 9), ("getattr", .ok (st "int"))]
/-- The message is a text, as in case.py. -/
theorem callTest_wrong1 : ¬CallTestL (fun m => altered (renamed "warnings.warn" fun c => match c.args with | [.cons t .nil, k] => { c with args := [t, k] } | _ => c) (asyncCallTest m)) := callTest_wrong fiveW (by decide +kernel)
/-- The stacklevel of case.py -/
theorem callTest_wrong2 : ¬CallTestL (fun m => altered (renamed "warnings.warn" fun c => { c with kw := [(cs "stacklevel", .int 3)] }) (asyncCallTest m)) := callTest_wrong fiveW (by decide +kernel)
/-- A false answer is taken for None. -/
theorem callTest_wrong3 : ¬CallTestL (fun m => do let r ← call "self._callMaybeAsync" [m]; if r.tru = false then return .none else raise badShape) := callTest_wrong (by_ [("self._callMaybeAsync", .ok (.int 0)), ("type", o 9), ("getattr", .ok (st "int"))]) (by decide +kernel)
def callA : CallArgs := (C1, .obj 1, [.int 2], [(cs "k", .int 3)])
def CallAsyncL (p : CallArgs → M V) : Prop := Obeys CallAsyncAt p
theorem callAsync_law : CallAsyncL callAsync := obeys fun _ _ _ _ => callAsync_iff
theorem callAsync_wrong {p} (w s) (d : look ayNs (p callA w s) ≠ look ayNs (callAsync callA w s)) : ¬CallAsyncL p := not_obeys (At := CallAsyncAt) (fun _ _ _ _ => callAsync_iff) ayNs callA w s d
def coW (b : A) : World := ayW [("inspect.iscoroutinefunction", b), ("()", o 7), ("repr", .ok (st "f"))]
/-- The context is left out: each call has a context of its own. -/
theorem callAsync_wrong1 : ¬CallAsyncL (fun a => altered (renamed "()" fun c => { c with kw := c.kw.filter fun x => x.1 ≠ cs "context" }) (callAsync a)) := callAsync_wrong (coW yes) (ayS) (by decide +kernel)
/-- A function that is not async is called. -/
theorem callAsync_wrong2 : ¬CallAsyncL callMaybe := callAsync_wrong (coW no) (ayS) (by decide +kernel)
/-- The keywords are dropped. -/
theorem callAsync_wrong3 : ¬CallAsyncL (fun a => callAsync (a.1, a.2.1, a.2.2.1, [])) := callAsync_wrong (coW yes) (ayS) (by decide +kernel)
/-- The function is called before the runner is looked at. -/
theorem callAsync_wrong4 : ¬CallAsyncL (fun a => do let _ ← callV a.2.1 a.2.2.1 a.2.2.2; callAsync a) := callAsync_wrong (coW yes) (ayS [("self._asyncioRunner", .none)]) (by decide +kernel)
def CallMaybeL (p : CallArgs → M V) : Prop := Obeys CallMaybeAt p
theorem callMaybe_law : CallMaybeL callMaybe := obeys fun _ _ _ _ => callMaybe_iff
theorem callMaybe_wrong {p} (w s) (d : look ayNs (p callA w s) ≠ look ayNs (callMaybe callA w s)) : ¬CallMaybeL p := not_obeys (At := CallMaybeAt) (fun _ _ _ _ => callMaybe_iff) ayNs callA w s d
/-- A plain function is an error. -/
theorem callMaybe_wrong1 : ¬CallMaybeL callAsync := callMaybe_wrong (coW no) (ayS) (by decide +kernel)
/-- A plain function runs outside of the context. -/
theorem callMaybe_wrong2 : ¬CallMaybeL (fun a => do let _ ← sf a.1 "_asyncioRunner"; if (← truthM (← call "inspect.iscoroutinefunction" [a.2.1])) = true then onRunner a.1 a.2.1 a.2.2.1 a.2.2.2 else callV a.2.1 a.2.2.1 a.2.2.2) := callMaybe_wrong (coW no) (ayS) (by decide +kernel)
/-- Without a runner a plain function runs all the same. -/
theorem callMaybe_wrong3 : ¬CallMaybeL (fun a => do if (← sf a.1 "_asyncioRunner") = .none then methK (← sf a.1 "_asyncioTestContext") "run" (a.2.1 :: a.2.2.1) a.2.2.2 else callMaybe a) := callMaybe_wrong (coW no) (ayS [("self._asyncioRunner", .none)]) (by decide +kernel)

/-! ### The runner -/
def SetupL (p : T → M V) : Prop := Obeys SetupRunnerAt p
theorem setupRunner_law : SetupL setupRunner := obeys fun _ _ _ _ => setupRunner_iff
theorem setupRunner_wrong {p} (s) (d : look ayNs (p C1 (tell [o 5]) s) ≠ look ayNs (setupRunner C1 (tell [o 5]) s)) : ¬SetupL p := not_obeys (At := SetupRunnerAt) (fun _ _ _ _ => setupRunner_iff) ayNs C1 _ s d
/-- Without debug=True -/
theorem setupRunner_wrong1 : ¬SetupL (fun c => altered (renamed "asyncio.Runner" fun c => { c with kw := c.kw.drop 1 }) (setupRunner c)) := setupRunner_wrong (ayS [("self._asyncioRunner", .none)]) (by decide +kernel)
/-- The loop_factory of the class is not looked at. -/
theorem setupRunner_wrong2 : ¬SetupL (fun c => altered (renamed "asyncio.Runner" fun c => { c with kw := c.kw.take 1 }) (setupRunner c)) := setupRunner_wrong (ayS [("self._asyncioRunner", .none), ("self.loop_factory", .obj 6)]) (by decide +kernel)
/-- A runner that is there is replaced. -/
theorem setupRunner_wrong3 : ¬SetupL (fun c => do set "self._asyncioRunner" .none; setupRunner c) := setupRunner_wrong (ayS) (by decide +kernel)
def TearL (p : T → M V) : Prop := Obeys TearRunnerAt p
theorem tear_law : TearL tearRunner := obeys fun _ _ _ _ => tearRunner_iff
theorem tear_wrong {p} (w s) (d : look ayNs (p C1 w s) ≠ look ayNs (tearRunner C1 w s)) : ¬TearL p := not_obeys (At := TearRunnerAt) (fun _ _ _ _ => tearRunner_iff) ayNs C1 w s d
/-- The attribute is None afterwards, as up to 3.10. -/
theorem tear_wrong1 : ¬TearL (fun c => clAfter (tearRunner c) [("self._asyncioRunner", .none)]) := tear_wrong (ayW) (ayS) (by decide +kernel)
/-- Without a runner nothing happens. -/
theorem tear_wrong2 : ¬TearL (fun c => do if (← sf c "_asyncioRunner") = .none then return .none else tearRunner c) := tear_wrong w0 (ayS [("self._asyncioRunner", .none)]) (by decide +kernel)
/-- An error of close() is passed over. -/
theorem tear_wrong3 : ¬TearL (fun c => quiet (tearRunner c)) := tear_wrong (ayW [("()", .error RT)]) (ayS) (by decide +kernel)
def AsyncRunL (p : Option V → M V) : Prop := Obeys AsyncRunAt p
theorem asyncRun_law : AsyncRunL asyncRun := obeys fun _ _ _ _ => asyncRun_iff
theorem asyncRun_wrong {p} (a w) (d : look ayNs (p a w ab) ≠ look ayNs (asyncRun a w ab)) : ¬AsyncRunL p := not_obeys (At := AsyncRunAt) (fun _ _ _ _ => asyncRun_iff) ayNs a w ab d
/-- Without `finally` -/
theorem asyncRun_wrong1 : ¬AsyncRunL (fun a => do let _ ← call "self._setupAsyncioRunner"; let r ← call "super().run" [dflt a .none]; let _ ← call "self._tearDownAsyncioRunner"; return r) := asyncRun_wrong none (tell [ok, VE]) (by decide +kernel)
/-- The answer is None. -/
theorem asyncRun_wrong2 : ¬AsyncRunL (fun a => lost (asyncRun a)) := asyncRun_wrong none (tell [ok, o 5]) (by decide +kernel)
/-- The result that is given is dropped. -/
theorem asyncRun_wrong3 : ¬AsyncRunL (fun _ => asyncRun none) := asyncRun_wrong (some (.obj 3)) w0 (by decide +kernel)
/-- The runner is torn down also when it was not set up. -/
theorem asyncRun_wrong4 : ¬AsyncRunL (fun a => finally_ (do let _ ← call "self._setupAsyncioRunner"; call "super().run" [dflt a .none]) (do let _ ← call "self._tearDownAsyncioRunner"; return ())) := asyncRun_wrong none (tell [VE]) (by decide +kernel)
def AsyncDebugL (p : M V) : Prop := Obeys (fun _ : Unit => AsyncDebugAt) fun _ => p
theorem asyncDebug_law : AsyncDebugL asyncDebug := obeys fun _ _ _ _ => asyncDebug_iff
theorem asyncDebug_wrong {p} (w) (d : look ayNs (p w ab) ≠ look ayNs (asyncDebug w ab)) : ¬AsyncDebugL p := not_obeys (At := fun _ : Unit => AsyncDebugAt) (f := fun _ => asyncDebug) (fun _ _ _ _ => asyncDebug_iff) ayNs () w ab d
/-- With `finally`, as in run -/
theorem asyncDebug_wrong1 : ¬AsyncDebugL (do let _ ← call "self._setupAsyncioRunner"; let _ ← finally_ (call "super().debug") (do let _ ← call "self._tearDownAsyncioRunner"; return ()); return .none) := asyncDebug_wrong (tell [ok, VE]) (by decide +kernel)
theorem asyncDebug_wrong2 : ¬AsyncDebugL (do let _ ← call "self._setupAsyncioRunner"; let r ← call "super().debug"; let _ ← call "self._tearDownAsyncioRunner"; return r) := asyncDebug_wrong (tell [ok, o 5]) (by decide +kernel)
theorem asyncDebug_wrong3 : ¬AsyncDebugL (do let _ ← call "self._setupAsyncioRunner"; let _ ← call "super().run" [.none]; let _ ← call "self._tearDownAsyncioRunner"; return .none) := asyncDebug_wrong w0 (by decide +kernel)
def AsyncDelL (p : T → M V) : Prop := Obeys AsyncDelAt p
theorem asyncDel_law : AsyncDelL asyncDel := obeys fun _ _ _ _ => asyncDel_iff
theorem asyncDel_wrong {p} (w s) (d : look ayNs (p C1 w s) ≠ look ayNs (asyncDel C1 w s)) : ¬AsyncDelL p := not_obeys (At := AsyncDelAt) (fun _ _ _ _ => asyncDel_iff) ayNs C1 w s d
/-- An object whose `__init__` failed has no attribute: this is taken for None. -/
theorem asyncDel_wrong1 : ¬AsyncDelL (fun c => do if (← orClass "self._asyncioRunner" .none) ≠ .none then asyncDel c else return .none) := asyncDel_wrong w0 ab (by decide +kernel)
/-- A runner that was never made is torn down. -/
theorem asyncDel_wrong2 : ¬AsyncDelL (fun _ => do let _ ← call "self._tearDownAsyncioRunner"; return .none) := asyncDel_wrong w0 (ayS [("self._asyncioRunner", .none)]) (by decide +kernel)
theorem asyncDel_wrong3 : ¬AsyncDelL (fun c => quiet (asyncDel c)) := asyncDel_wrong (tell [.error RT]) (ayS) (by decide +kernel)

/-! ### Two properties that it does not have -/
/-- A test that ran to its end, from an object without a runner, can be set up again: no `assert` stands in the way. -/
def RunsAgain : Prop := ∀ (c : T) (test : M V) (w : World) (s t : S) (v : V), s.attrs (cs "self._asyncioRunner") = some .none → runOnce c test w s = (.ok v, t) → ∀ u, setupRunner c w t ≠ (.error (assertT (cs "asyncio runner is already initialized")), u)
theorem runsAgain_refuted : ¬RunsAgain := fun h => by
  have q := h C1 (return .none) (ayW [("asyncio.Runner", o 5)]) (have_ [("self._asyncioRunner", .none)])
  cases e : runOnce C1 (return .none) (ayW [("asyncio.Runner", o 5)]) (have_ [("self._asyncioRunner", .none)]) with
  | mk x t =>
    have d : look ayNs (runOnce C1 (return .none) (ayW [("asyncio.Runner", o 5)]) (have_ [("self._asyncioRunner", .none)])) = (some .none, none, [⟨cs "asyncio.Runner", [], [(cs "debug", .bool true), (cs "loop_factory", .none)]⟩, ⟨cs "getattr", [.obj 5, st "close"], []⟩, ⟨cs "()", [.obj 8], []⟩], [some (.obj 5), none, none]) := by decide +kernel
    rw [e] at d; unfold look at d
    have a : t.attrs (cs "self._asyncioRunner") = some (.obj 5) := by have := congrArg (fun z => z.2.2.2.head?) d; simpa [ayNs] using this
    have x' : x = .ok .none := by cases x with | ok v => (have := congrArg (·.1) d; simpa using this) | error e => (have := congrArg (·.1) d; simp at this)
    subst x'
    refine q t .none rfl e t ?_
    exact (setupRunner_iff.1 ⟨fun q => (by have q := a.symm.trans q; cases q), fun v q => (by have q := a.symm.trans q; cases q; exact ⟨fun z => (by cases z), fun _ => rfl⟩)⟩).symm
/-- Each warning has a text as its message. -/
def WarnsText : Prop := ∀ (method : V) (w : World) (s : S), ∀ c ∈ (asyncCallTest method w s).2.log.drop s.log.length, c.fn = cs "warnings.warn" → ∃ t, c.args.head? = some (.str t)
theorem warnsText_refuted : ¬WarnsText := fun h => by
  have m : (⟨cs "warnings.warn", [V.list [st "It is deprecated to return a value that is not None from a test case (m returned 'int')"], cls "DeprecationWarning"], [(cs "stacklevel", .int 4)]⟩ : Call) ∈ (asyncCallTest (st "m") fiveW ab).2.log.drop ab.log.length := by decide +kernel
  obtain ⟨t, e⟩ := h _ _ _ _ m rfl
  cases e

/-- Each cleanup that addCleanup takes is handed on with its arguments and keywords, whatever their names are. -/
def CleanupNames : Prop := ∀ (f : V) (args : List V) (kw : Names) (w : World) (s : S), (asyncCallCleanup f args kw w s).2.log = s.log ++ [⟨cs "self._callMaybeAsync", f :: args, kw⟩]
theorem cleanupNames_refuted : ¬CleanupNames := fun h => by
  have q := congrArg List.length (h (.obj 1) [] [(cs "function", .int 1)] w0 ab)
  exact absurd q (by decide +kernel)

/-! ### What the entries say -/
def AsyncObjectHere : Prop := AsyncInitL asyncInit ∧ HookL asyncHook ∧ (AddAsyncL fun a => addAsyncCleanup a.1 a.2.1 a.2.2) ∧ EnterAsyncL enterAsync
theorem asyncObjectHere : AsyncObjectHere := ⟨asyncInit_law, asyncHook_law, addAsync_law, enterAsync_law⟩
def AsyncCallsHere : Prop := CallSetUpL asyncCallSetUp ∧ CallTearDownL asyncCallTearDown ∧ (AsyncCleanupL fun a => asyncCallCleanup a.1 a.2.1 a.2.2) ∧ CallTestL asyncCallTest ∧ CallAsyncL callAsync ∧ CallMaybeL callMaybe
theorem asyncCallsHere : AsyncCallsHere := ⟨asyncSetUp_law, asyncTear_law, asyncCleanup_law, callTest_law, callAsync_law, callMaybe_law⟩
def AsyncRunnerHere : Prop := SetupL setupRunner ∧ TearL tearRunner ∧ AsyncRunL asyncRun ∧ AsyncDebugL asyncDebug ∧ AsyncDelL asyncDel
theorem asyncRunnerHere : AsyncRunnerHere := ⟨setupRunner_law, tear_law, asyncRun_law, asyncDebug_law, asyncDel_law⟩
end PyLean.TextLibs.Pdb.Out.Dt.Ut
