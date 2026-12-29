import PyLean.TextLibs.Ut.CaseWrong

/-! The laws of Ut/Case.lean, second part: reports to a result, FunctionTestCase, _SubTest; and wrong functions that do not have them -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### Reports to a result -/
def AddExpectedFailureL (p : V × V → M V) : Prop := Obeys (fun a => AddExpectedFailureAt a.1 a.2) p
def AddUnexpectedSuccessL (p : V → M V) : Prop := Obeys AddUnexpectedSuccessAt p
def AddDurationL (p : V × V → M V) : Prop := Obeys (fun a => AddDurationAt a.1 a.2) p
theorem addExpectedFailure_law : AddExpectedFailureL fun a => addExpectedFailure a.1 a.2 := obeys fun _ _ _ _ => addExpectedFailure_iff
theorem addUnexpectedSuccess_law : AddUnexpectedSuccessL addUnexpectedSuccess := obeys fun _ _ _ _ => addUnexpectedSuccess_iff
theorem addDuration_law : AddDurationL fun a => addDuration a.1 a.2 := obeys fun _ _ _ _ => addDuration_iff
theorem addExpectedFailure_wrong {p} (w) (d : look csNs (p (.obj 1, .obj 2) w ab) ≠ look csNs (addExpectedFailure (.obj 1) (.obj 2) w ab)) : ¬AddExpectedFailureL p := not_obeys (f := fun a : V × V => addExpectedFailure a.1 a.2) (fun _ _ _ _ => addExpectedFailure_iff) csNs (_, _) w ab d
theorem addUnexpectedSuccess_wrong {p} (w) (d : look csNs (p (.obj 1) w ab) ≠ look csNs (addUnexpectedSuccess (.obj 1) w ab)) : ¬AddUnexpectedSuccessL p := not_obeys (At := AddUnexpectedSuccessAt) (fun _ _ _ _ => addUnexpectedSuccess_iff) csNs _ w ab d
theorem addDuration_wrong {p} (w) (d : look csNs (p (.obj 1, .obj 2) w ab) ≠ look csNs (addDuration (.obj 1) (.obj 2) w ab)) : ¬AddDurationL p := not_obeys (f := fun a : V × V => addDuration a.1 a.2) (fun _ _ _ _ => addDuration_iff) csNs (_, _) w ab d
/-- The exception is not told. -/
theorem addExpectedFailure_wrong1 : ¬AddExpectedFailureL (fun a => altered (fun c => { c with args := c.args.filter (· ≠ .obj 2) }) (addExpectedFailure a.1 a.2)) := addExpectedFailure_wrong (tell [o 3]) (by decide +kernel)
/-- An old result is told nothing. -/
theorem addExpectedFailure_wrong2 : ¬AddExpectedFailureL (fun a => do let f ← getOr a.1 "addExpectedFailure" .none; if f = .none then return .none else lost (callV f [me, a.2])) := addExpectedFailure_wrong (tell [.error AE]) (by decide +kernel)
/-- Each exception of the reading means that the method is not there. -/
theorem addExpectedFailure_wrong3 : ¬AddExpectedFailureL (fun a => tryX (addExpectedFailure a.1 a.2) ["RuntimeError"] fun _ => lost (call "warnings.warn")) := addExpectedFailure_wrong (tell [.error RT]) (by decide +kernel)
/-- An old result is told a success. -/
theorem addUnexpectedSuccess_wrong1 : ¬AddUnexpectedSuccessL (fun r => altered (fun c => if c.args = [r, st "addFailure"] then { c with args := [r, st "addSuccess"] } else c) (addUnexpectedSuccess r)) := addUnexpectedSuccess_wrong (tell [.error AE, ok, o 3]) (by decide +kernel)
/-- The word of the warning is that of the expected failure. -/
theorem addUnexpectedSuccess_wrong2 : ¬AddUnexpectedSuccessL (fun r => altered (renamed "warnings.warn" fun c => { c with args := [st "TestResult has no addUnexpectedSuccess method, reporting as passes", cls "RuntimeWarning"] }) (addUnexpectedSuccess r)) := addUnexpectedSuccess_wrong (tell [.error AE, ok, o 3]) (by decide +kernel)
theorem addUnexpectedSuccess_wrong3 : ¬AddUnexpectedSuccessL (fun r => quiet (addUnexpectedSuccess r)) := addUnexpectedSuccess_wrong (tell [o 3, .error RT]) (by decide +kernel)
/-- An AttributeError of the call is taken for a missing method. -/
theorem addDuration_wrong1 : ¬AddDurationL (fun a => tryX (addDuration a.1 a.2) ["AttributeError"] fun _ => lost (call "warnings.warn" [st "TestResult has no addDuration method", cls "RuntimeWarning"])) := addDuration_wrong (tell [o 3, .error AE]) (by decide +kernel)
theorem addDuration_wrong2 : ¬AddDurationL (fun a => do let f ← getOr a.1 "addDuration" .none; if f = .none then return .none else lost (callV f [me, a.2])) := addDuration_wrong (tell [.error AE]) (by decide +kernel)
theorem addDuration_wrong3 : ¬AddDurationL (fun a => addDuration a.1 .none) := addDuration_wrong (tell [o 3]) (by decide +kernel)

def Calls0 (fn : String) (p : M V) : Prop := ∀ w s, On (w.ask fn [] s) (p w s) fun _ s' => p w s = (.ok .none, s')
theorem calls0 {fn : String} : Calls0 fn (lost (call fn)) := fun _ _ => (on_iff fun _ _ => Iff.rfl).2 rfl
theorem calls0_wrong {p : M V} {fn} (w) (d : look csNs (p w ab) ≠ look csNs (lost (call fn) w ab)) : ¬Calls0 fn p := fun L => off csNs ((on_iff (k := fun _ s => ((.ok V.none, s) : R V)) fun _ _ => Iff.rfl).1 (L w ab)) d
theorem callSetUp_law : Calls0 "self.setUp" callSetUp := calls0
theorem callTearDown_law : Calls0 "self.tearDown" callTearDown := calls0
theorem callSetUp_wrong1 : ¬Calls0 "self.setUp" callTearDown := calls0_wrong w0 (by decide +kernel)
theorem callSetUp_wrong2 : ¬Calls0 "self.setUp" (call "self.setUp") := calls0_wrong (tell [o 1]) (by decide +kernel)
theorem callSetUp_wrong3 : ¬Calls0 "self.setUp" (quiet callSetUp) := calls0_wrong (tell [.error RT]) (by decide +kernel)
theorem callTearDown_wrong1 : ¬Calls0 "self.tearDown" callSetUp := calls0_wrong w0 (by decide +kernel)
theorem callTearDown_wrong2 : ¬Calls0 "self.tearDown" nothing0 := calls0_wrong w0 (by decide +kernel)
theorem callTearDown_wrong3 : ¬Calls0 "self.tearDown" (quiet callTearDown) := calls0_wrong (tell [.error RT]) (by decide +kernel)

def CallCleanupL (p : V × List V × Names → M V) : Prop := Obeys (fun a w s y => Called a.1 a.2.1 a.2.2 w s y fun _ s => y = (.ok .none, s)) p
theorem callCleanup_iff : ∀ (a : V × List V × Names) w s (y : R V), (Called a.1 a.2.1 a.2.2 w s y fun _ s => y = (.ok .none, s)) ↔ y = callCleanup a.1 a.2.1 a.2.2 w s := fun _ _ _ _ => by unfold callCleanup; ut
theorem callCleanup_law : CallCleanupL fun a => callCleanup a.1 a.2.1 a.2.2 := obeys callCleanup_iff
theorem callCleanup_wrong {p} (w) (d : look csNs (p (.obj 1, [.obj 2], [(cs "k", .int 3)]) w ab) ≠ look csNs (callCleanup (.obj 1) [.obj 2] [(cs "k", .int 3)] w ab)) : ¬CallCleanupL p := not_obeys callCleanup_iff csNs (.obj 1, [.obj 2], [(cs "k", .int 3)]) w ab d
theorem callCleanup_wrong1 : ¬CallCleanupL (fun a => callCleanup a.1 a.2.1 []) := callCleanup_wrong w0 (by decide +kernel)
theorem callCleanup_wrong2 : ¬CallCleanupL (fun a => callV a.1 a.2.1 a.2.2) := callCleanup_wrong (tell [o 1]) (by decide +kernel)
theorem callCleanup_wrong3 : ¬CallCleanupL (fun a => quiet (callCleanup a.1 a.2.1 a.2.2)) := callCleanup_wrong (tell [.error RT]) (by decide +kernel)

def CallTestMethodL (p : V → M V) : Prop := Obeys CallTestMethodAt p
theorem callTestMethod_law : CallTestMethodL callTestMethod := obeys fun _ _ _ _ => callTestMethod_iff
theorem callTestMethod_wrong {p} (w) (d : look csNs (p (.obj 1) w ab) ≠ look csNs (callTestMethod (.obj 1) w ab)) : ¬CallTestMethodL p := not_obeys (At := CallTestMethodAt) (fun _ _ _ _ => callTestMethod_iff) csNs _ w ab d
/-- The answer of the test, one is given: its method, type, the name of this, is it a coroutine -/
def ret (coroutine : A) : World := tell [.ok (.int 0), .ok (st "m"), o 2, .ok (st "int"), coroutine]
/-- An answer that is false counts as None. -/
theorem callTestMethod_wrong1 : ¬CallTestMethodL (fun m => do let r ← callV m; if (← truthM r) = false then return .none else callTestMethod m) := callTestMethod_wrong (ret no) (by decide +kernel)
/-- The answer goes on. -/
theorem callTestMethod_wrong2 : ¬CallTestMethodL (fun m => do let _ ← callTestMethod m; return .int 0) := callTestMethod_wrong (ret no) (by decide +kernel)
/-- No word of IsolatedAsyncioTestCase -/
theorem callTestMethod_wrong3 : ¬CallTestMethodL (fun m => altered (renamed "warnings.warn" fun c => { c with args := (match c.args with | .str t :: l => .str (t.take 81) :: l | l => l) }) (callTestMethod m)) := callTestMethod_wrong (ret yes) (by decide +kernel)
theorem callTestMethod_wrong4 : ¬CallTestMethodL (fun m => altered (renamed "warnings.warn" fun c => { c with kw := [] }) (callTestMethod m)) := callTestMethod_wrong (ret no) (by decide +kernel)

def CallRunL (p : List V × Names → M V) : Prop := Obeys (fun a w s y => y = w.ask "self.run" a.1 s a.2) p
theorem callRun_law : CallRunL fun a => callRun a.1 a.2 := fun _ _ _ => rfl
theorem callRun_wrong {p} (w) (d : look csNs (p ([.obj 1], [(cs "k", .int 3)]) w ab) ≠ look csNs (callRun [.obj 1] [(cs "k", .int 3)] w ab)) : ¬CallRunL p := not_obeys (f := fun a : List V × Names => callRun a.1 a.2) (fun _ _ _ _ => Iff.rfl) csNs ([.obj 1], [(cs "k", .int 3)]) w ab d
theorem callRun_wrong1 : ¬CallRunL (fun a => lost (callRun a.1 a.2)) := callRun_wrong (tell [o 1]) (by decide +kernel)
theorem callRun_wrong2 : ¬CallRunL (fun a => callRun a.1 []) := callRun_wrong w0 (by decide +kernel)
theorem callRun_wrong3 : ¬CallRunL (fun a => call "self.debug" a.1 a.2) := callRun_wrong w0 (by decide +kernel)

def SkipTestL (p : V → M V) : Prop := Obeys (fun r w s y => On (w.ask "SkipTest" [r] s) y fun e s => Raised e s y) p
theorem skipTest_iff : ∀ r w s (y : R V), (On (w.ask "SkipTest" [r] s) y fun e s => Raised e s y) ↔ y = skipTest r w s := fun _ _ _ _ => by unfold skipTest; ut
theorem skipTest_law : SkipTestL skipTest := obeys skipTest_iff
theorem skipTest_wrong {p} (w) (d : look csNs (p (.obj 1) w ab) ≠ look csNs (skipTest (.obj 1) w ab)) : ¬SkipTestL p := not_obeys skipTest_iff csNs _ w ab d
theorem skipTest_wrong1 : ¬SkipTestL (fun r => call "SkipTest" [r]) := skipTest_wrong (tell [ax SK]) (by decide +kernel)
theorem skipTest_wrong2 : ¬SkipTestL (fun _ => skipTest (st "")) := skipTest_wrong (tell [ax SK]) (by decide +kernel)
theorem skipTest_wrong3 : ¬SkipTestL (fun r => quiet (skipTest r) "SkipTest") := skipTest_wrong (tell [ax SK]) (by decide +kernel)
def FailL (p : T × Option V → M V) : Prop := Obeys (fun a w s y => ∀ v, Arg a.2 .none v → FailAt a.1 v w s y) p
theorem fail_iff : ∀ (a : T × Option V) w s y, (∀ v, Arg a.2 .none v → FailAt a.1 v w s y) ↔ y = failUA a.1 a.2 w s := fun a w s _ => given (f := fun v => failU a.1 v w s) fun _ => failU_iff
theorem fail_law : FailL fun a => failUA a.1 a.2 := obeys fail_iff
def fxS : S := have_ [("self.failureException", .obj 7)]
def AS : X := builtinX "AssertionError" [] (cs "f")
theorem fail_wrong {p} (m w s) (d : look csNs (p (C1, m) w s) ≠ look csNs (failUA C1 m w s)) : ¬FailL p := not_obeys fail_iff csNs (C1, m) w s d
/-- Without a message there is no argument. -/
theorem fail_wrong1 : ¬FailL (fun a => match a.2 with | none => do raiseV (← callV (← sf a.1 "failureException")) | m => failUA a.1 m) := fail_wrong none (tell [ax AS]) fxS (by decide +kernel)
/-- The exception is always AssertionError. -/
theorem fail_wrong2 : ¬FailL (fun a => do raiseV (← call "AssertionError" [dflt a.2 .none])) := fail_wrong none (tell [ax AS]) fxS (by decide +kernel)
/-- A text is asked for. -/
theorem fail_wrong3 : ¬FailL (fun a => failU a.1 (dflt a.2 (st ""))) := fail_wrong none (tell [ax AS]) fxS (by decide +kernel)

/-! ### FunctionTestCase -/
def ftNs : List String := ["self._setUpFunc", "self._tearDownFunc", "self._testFunc", "self._description", "self.z"]
def ftS (d : V := .none) : S := have_ [("self._setUpFunc", .obj 1), ("self._tearDownFunc", .obj 2), ("self._testFunc", .obj 3), ("self._description", d), ("other._setUpFunc", .obj 5), ("other._tearDownFunc", .obj 6), ("other._testFunc", .obj 7), ("other._description", .int 8)]
def FtInitL (p : V × Option V × Option V × Option V → M V) : Prop := Obeys (fun a w s y => ∀ b, Arg a.2.1 .none b → ∀ c, Arg a.2.2.1 .none c → ∀ d, Arg a.2.2.2 .none d → FtInitAt a.1 b c d w s y) p
theorem ftInitA_iff : ∀ (a : V × Option V × Option V × Option V) w s y, (∀ b, Arg a.2.1 .none b → ∀ c, Arg a.2.2.1 .none c → ∀ d, Arg a.2.2.2 .none d → FtInitAt a.1 b c d w s y) ↔ y = ftInitA a.1 a.2.1 a.2.2.1 a.2.2.2 w s :=
  fun _ _ _ _ => (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ftInit_iff))
theorem ftInit_law : FtInitL fun a => ftInitA a.1 a.2.1 a.2.2.1 a.2.2.2 := obeys ftInitA_iff
theorem ftInit_wrong {p} (a w) (d : look ftNs (p (.obj 1, a, some (.obj 2), some (st "d")) w ab) ≠ look ftNs (ftInitA (.obj 1) a (some (.obj 2)) (some (st "d")) w ab)) : ¬FtInitL p := not_obeys ftInitA_iff ftNs (.obj 1, a, some (.obj 2), some (st "d")) w ab d
theorem ftInit_wrong1 : ¬FtInitL (fun a => ftInitA a.1 a.2.2.1 a.2.1 a.2.2.2) := ftInit_wrong none w0 (by decide +kernel)
theorem ftInit_wrong2 : ¬FtInitL (fun a => ftInitA a.1 a.2.1 a.2.2.1 none) := ftInit_wrong none w0 (by decide +kernel)
/-- A setUp that is not given is the function itself. -/
theorem ftInit_wrong3 : ¬FtInitL (fun a => ftInit a.1 (dflt a.2.1 a.1) (dflt a.2.2.1 .none) (dflt a.2.2.2 .none)) := ftInit_wrong none w0 (by decide +kernel)

def FtHookL (n : String) (p : T → M V) : Prop := Obeys (FtHookAt n) p
theorem ftSetUp_law : FtHookL "_setUpFunc" (ftHook "_setUpFunc") := obeys fun _ _ _ _ => ftHook_iff
theorem ftTearDown_law : FtHookL "_tearDownFunc" (ftHook "_tearDownFunc") := obeys fun _ _ _ _ => ftHook_iff
theorem ftHook_wrong {n p} (w s) (d : look ftNs (p C1 w s) ≠ look ftNs (ftHook n C1 w s)) : ¬FtHookL n p := not_obeys (At := FtHookAt n) (fun _ _ _ _ => ftHook_iff) ftNs C1 w s d
def lazyS : S := have_ [("self._setUpFunc", .int 0), ("self._tearDownFunc", .int 0)]
theorem ftSetUp_wrong1 : ¬FtHookL "_setUpFunc" (ftHook "_tearDownFunc") := ftHook_wrong w0 (ftS) (by decide +kernel)
/-- What is false is left out, not only None. -/
theorem ftSetUp_wrong2 : ¬FtHookL "_setUpFunc" (fun c => do if (← sf c "_setUpFunc").tru = false then return .none else ftHook "_setUpFunc" c) := ftHook_wrong w0 lazyS (by decide +kernel)
theorem ftSetUp_wrong3 : ¬FtHookL "_setUpFunc" (fun c => do callV (← sf c "_setUpFunc")) := ftHook_wrong (tell [o 9]) (ftS) (by decide +kernel)
theorem ftTearDown_wrong1 : ¬FtHookL "_tearDownFunc" (ftHook "_setUpFunc") := ftHook_wrong w0 (ftS) (by decide +kernel)
theorem ftTearDown_wrong2 : ¬FtHookL "_tearDownFunc" (fun c => do if (← sf c "_tearDownFunc").tru = false then return .none else ftHook "_tearDownFunc" c) := ftHook_wrong w0 lazyS (by decide +kernel)
theorem ftTearDown_wrong3 : ¬FtHookL "_tearDownFunc" (fun c => quiet (ftHook "_tearDownFunc" c)) := ftHook_wrong (tell [.error RT]) (ftS) (by decide +kernel)

def FtRunL (p : T → M V) : Prop := Obeys FtRunAt p
def FtIdL (p : T → M V) : Prop := Obeys FtIdAt p
def FtEqL (p : T × T × V → M V) : Prop := Obeys (fun a => FtEqAt a.1 a.2.1 a.2.2) p
def FtHashL (p : T → M V) : Prop := Obeys FtHashAt p
def FtStrL (p : T → M V) : Prop := Obeys FtStrAt p
def FtReprL (p : T → M V) : Prop := Obeys FtReprAt p
def FtShortL (p : T → M V) : Prop := Obeys FtShortAt p
theorem ftRun_law : FtRunL ftRun := obeys fun _ _ _ _ => ftRun_iff
theorem ftId_law : FtIdL ftId := obeys fun _ _ _ _ => ftId_iff
theorem ftEq_law : FtEqL fun a => ftEq a.1 a.2.1 a.2.2 := obeys fun _ _ _ _ => ftEq_iff
theorem ftHash_law : FtHashL ftHash := obeys fun _ _ _ _ => ftHash_iff
theorem ftStr_law : FtStrL ftStr := obeys fun _ _ _ _ => ftStr_iff
theorem ftRepr_law : FtReprL ftRepr := obeys fun _ _ _ _ => ftRepr_iff
theorem ftShort_law : FtShortL ftShort := obeys fun _ _ _ _ => ftShort_iff
theorem ftRun_wrong {p} (w) (d : look ftNs (p C1 w (ftS)) ≠ look ftNs (ftRun C1 w (ftS))) : ¬FtRunL p := not_obeys (At := FtRunAt) (fun _ _ _ _ => ftRun_iff) ftNs C1 w _ d
theorem ftId_wrong {p} (w) (d : look ftNs (p C1 w (ftS)) ≠ look ftNs (ftId C1 w (ftS))) : ¬FtIdL p := not_obeys (At := FtIdAt) (fun _ _ _ _ => ftId_iff) ftNs C1 w _ d
theorem ftEq_wrong {p} (w) (s : S) (d : look ftNs (p (C1, cs "D", .meth (cs "other")) w s) ≠ look ftNs (ftEq C1 (cs "D") (.meth (cs "other")) w s)) : ¬FtEqL p := not_obeys (f := fun a : T × T × V => ftEq a.1 a.2.1 a.2.2) (fun _ _ _ _ => ftEq_iff) ftNs (C1, _, _) w _ d
theorem ftHash_wrong {p} (w) (d : look ftNs (p C1 w (ftS)) ≠ look ftNs (ftHash C1 w (ftS))) : ¬FtHashL p := not_obeys (At := FtHashAt) (fun _ _ _ _ => ftHash_iff) ftNs C1 w _ d
theorem ftStr_wrong {p} (w) (d : look ftNs (p C1 w (ftS)) ≠ look ftNs (ftStr C1 w (ftS))) : ¬FtStrL p := not_obeys (At := FtStrAt) (fun _ _ _ _ => ftStr_iff) ftNs C1 w _ d
theorem ftRepr_wrong {p} (w) (d : look ftNs (p C1 w (ftS)) ≠ look ftNs (ftRepr C1 w (ftS))) : ¬FtReprL p := not_obeys (At := FtReprAt) (fun _ _ _ _ => ftRepr_iff) ftNs C1 w _ d
theorem ftShort_wrong {p} (w v) (d : look ftNs (p C1 w (ftS v)) ≠ look ftNs (ftShort C1 w (ftS v))) : ¬FtShortL p := not_obeys (At := FtShortAt) (fun _ _ _ _ => ftShort_iff) ftNs C1 w _ d
/-- The answer of the function goes on. -/
theorem ftRun_wrong1 : ¬FtRunL (fun c => do callV (← sf c "_testFunc")) := ftRun_wrong (tell [o 9]) (by decide +kernel)
/-- The function gets the test. -/
theorem ftRun_wrong2 : ¬FtRunL (fun c => do lost (callV (← sf c "_testFunc") [me])) := ftRun_wrong w0 (by decide +kernel)
theorem ftRun_wrong3 : ¬FtRunL (fun c => quiet (ftRun c)) := ftRun_wrong (tell [.error RT]) (by decide +kernel)
theorem ftId_wrong1 : ¬FtIdL caseIdU := ftId_wrong w0 (by decide +kernel)
theorem ftId_wrong2 : ¬FtIdL (fun c => do readP (← sf c "_testFunc") "__qualname__") := ftId_wrong w0 (by decide +kernel)
/-- A function without a name has the id None. -/
theorem ftId_wrong3 : ¬FtIdL (fun c => do getOr (← sf c "_testFunc") "__name__" .none) := ftId_wrong (tell [.error AE]) (by decide +kernel)
/-- The description is not compared. -/
theorem ftEq_wrong1 : ¬FtEqL (fun a => do if (← call "isinstance" [a.2.2, .meth a.1]).tru = false then return notImpl else sameFields a.1 a.2.1 ["_setUpFunc", "_tearDownFunc", "_testFunc"]) := ftEq_wrong (tell [yes, yes, yes, yes, yes]) ftS (by decide +kernel)
theorem ftEq_wrong2 : ¬FtEqL (fun a => do if (← call "isinstance" [a.2.2, .meth a.1]).tru = false then return .bool false else sameFields a.1 a.2.1 ftFields) := ftEq_wrong (tell [no]) ftS (by decide +kernel)
theorem ftEq_wrong3 : ¬FtEqL (fun a => altered (renamed "isinstance" fun c => { c with args := [a.2.2, cls "FunctionTestCase"] }) (ftEq a.1 a.2.1 a.2.2)) := ftEq_wrong (tell [no]) ftS (by decide +kernel)
/-- A missing attribute of the other is told with the class of self. -/
theorem ftEq_wrong4 : ¬FtEqL (fun a => ftEq a.1 a.1 a.2.2) := ftEq_wrong (tell [yes]) (have_ [("self._setUpFunc", .obj 1)]) (by decide +kernel)
/-- An object without the attributes is not equal. -/
theorem ftEq_wrong5 : ¬FtEqL (fun a => tryX (ftEq a.1 a.2.1 a.2.2) ["AttributeError"] fun _ => return .bool false) := ftEq_wrong (tell [yes]) (have_ [("self._setUpFunc", .obj 1)]) (by decide +kernel)
theorem ftHash_wrong1 : ¬FtHashL (fun c => do call "hash" [V.list (← fieldsOf c ftFields)]) := ftHash_wrong w0 (by decide +kernel)
theorem ftHash_wrong2 : ¬FtHashL (fun c => do call "hash" [V.list (.meth c :: (← fieldsOf c (ftFields.take 3)))]) := ftHash_wrong w0 (by decide +kernel)
theorem ftHash_wrong3 : ¬FtHashL (fun c => quiet (ftHash c) "TypeError") := ftHash_wrong (tell [.error TE]) (by decide +kernel)
theorem ftStr_wrong1 : ¬FtStrL (fun c => do let k ← strM (← className c); let n ← strM (← readP (← sf c "_testFunc") "__name__"); return .str (n ++ (cs " (" ++ (k ++ cs ")")))) := ftStr_wrong (tell [cN, .ok (st "f")]) (by decide +kernel)
theorem ftStr_wrong2 : ¬FtStrL ftRepr := ftStr_wrong (tell [cN, .ok (st "f")]) (by decide +kernel)
theorem ftStr_wrong3 : ¬FtStrL (fun c => quiet (ftStr c) "AttributeError") := ftStr_wrong (tell [cN, .error AE]) (by decide +kernel)
theorem ftRepr_wrong1 : ¬FtReprL (fun c => do let k ← strM (← className c); let f ← strM (← sf c "_testFunc"); return .str (cs "<" ++ (k ++ (cs " testFunc=" ++ (f ++ cs ">"))))) := ftRepr_wrong (tell [cN, .ok (st "f")]) (by decide +kernel)
theorem ftRepr_wrong2 : ¬FtReprL ftStr := ftRepr_wrong (tell [cN, .ok (st "f")]) (by decide +kernel)
theorem ftRepr_wrong3 : ¬FtReprL (fun c => quiet (ftRepr c)) := ftRepr_wrong (tell [cN, .error RT]) (by decide +kernel)
/-- An empty description is none. -/
theorem ftShort_wrong1 : ¬FtShortL (fun c => do let d ← sf c "_description"; if d.tru = true then return d else do let _ ← readP (← sf c "_testFunc") "__doc__"; return .none) := ftShort_wrong (tell [o 1]) (.int 0) (by decide +kernel)
/-- The ends are taken off first, as in TestCase.shortDescription. -/
theorem ftShort_wrong2 : ¬FtShortL (fun c => do match ← readP (← sf c "_testFunc") "__doc__" with | .str t => return .str (firstLine t) | _ => return .none) := ftShort_wrong (tell [.ok (st "\n a")]) .none (by decide +kernel)
/-- A blank first line is an empty text. -/
theorem ftShort_wrong3 : ¬FtShortL (fun c => do let r ← ftShort c; if r = .none then return st "" else return r) := ftShort_wrong (tell [.ok (st " \na")]) .none (by decide +kernel)
theorem ftShort_wrong4 : ¬FtShortL (fun c => do if (← sf c "_description") = .none then return .none else ftShort c) := ftShort_wrong (tell [.ok (st "a\nb")]) .none (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Ut
