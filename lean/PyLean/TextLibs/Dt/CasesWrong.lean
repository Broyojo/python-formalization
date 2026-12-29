import PyLean.TextLibs.Dt.Cases

/-! Wrong functions for the laws of the unittest part of doctest.py, and the statements of the entries -/

namespace PyLean.TextLibs.Pdb.Out.Dt

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

def csNs : List String := ["self._test_case", "self._test_result", "self._examplenum", "self._dt_optionflags", "self._dt_checker", "self._dt_test", "self._dt_setUp", "self._dt_tearDown", "self._dt_globs", "self.module", "doctest._unittest_reportflags"]
/-- p does not keep a law that has m as its only function: they differ in the world w from the state s. -/
theorem at_wrong {At : World → S → R V → Prop} {p m : M V} (h : ∀ w s y, At w s y ↔ y = m w s) (w s) (d : look csNs (p w s) ≠ look csNs (m w s)) : ¬∀ w s, At w s (p w s) := fun L => off csNs ((h w s _).1 (L w s)) d
/-- The attributes in more, and else those of a case and of its runner -/
def cst (more : List (String × V) := []) : S := have_ (more ++ [("self._test_case", .obj 30), ("self._test_result", .obj 31), ("self._examplenum", .int 4), ("self._checker", .obj 32), ("self.optionflags", .int 8), ("self._dt_optionflags", .int 8), ("self._dt_checker", .obj 33), ("self._dt_test", .obj 34),
  ("self._dt_setUp", .obj 35), ("self._dt_tearDown", .obj 36), ("self._dt_globs", .obj 37), ("self.module", .obj 38), ("doctest._unittest_reportflags", .int 64)])
def tn (n : Int) : A := .ok (.int n)

/-! ### _DocTestCaseRunner -/
def CaseRunnerInitLaw (p : List V → V → V → List (T × V) → M V) : Prop := ∀ a c r k w s, CaseRunnerInitAt a c r k w s (p a c r k w s)
theorem caseRunnerInit_wrong {p} (w) (d : look csNs (p [.obj 1] (.obj 2) (.obj 3) [(cs "k", .none)] w ab) ≠ look csNs (caseRunnerInit [.obj 1] (.obj 2) (.obj 3) [(cs "k", .none)] w ab)) : ¬CaseRunnerInitLaw p := fun L => off csNs (caseRunnerInit_iff.1 (L _ _ _ _ w ab)) d
/-- The count begins with 1. -/
theorem caseRunnerInit_wrong1 : ¬CaseRunnerInitLaw (fun a c r k => clAfter (caseRunnerInit a c r k) [("self._examplenum", .int 1)]) := caseRunnerInit_wrong w0 (by decide +kernel)
/-- The keyword arguments are dropped. -/
theorem caseRunnerInit_wrong2 : ¬CaseRunnerInitLaw (fun a c r _ => caseRunnerInit a c r []) := caseRunnerInit_wrong w0 (by decide +kernel)
/-- The case and the result are exchanged. -/
theorem caseRunnerInit_wrong3 : ¬CaseRunnerInitLaw (fun a c r k => caseRunnerInit a r c k) := caseRunnerInit_wrong w0 (by decide +kernel)
def SubTestLaw (p : M V) : Prop := ∀ w s, SubTestAt w s (p w s)
theorem subTest_wrong {p} (w s) (d : look csNs (p w s) ≠ look csNs (subTest w s)) : ¬SubTestLaw p := at_wrong (fun _ _ _ => subTest_iff) w s d
/-- The number does not go up. -/
theorem subTest_wrong1 : ¬SubTestLaw (do let n ← cr "_examplenum"; let r ← subTest; set "self._examplenum" n; return r) := subTest_wrong (tell [o 1]) (cst) (by decide +kernel)
/-- The number is given as an int. -/
theorem subTest_wrong2 : ¬SubTestLaw (altered (renamed "unittest.case._SubTest" fun c => { c with args := [.obj 30, .int 4, .dict .nil] }) subTest) := subTest_wrong (tell [o 1]) (cst) (by decide +kernel)
/-- The number goes up before the subtest is made, so that they count from 1. -/
theorem subTest_wrong3 : ¬SubTestLaw (do set "self._examplenum" (.int ((← number (← cr "_examplenum")) + 1)); let n ← cr "_examplenum"; let r ← subTest; set "self._examplenum" n; return r) := subTest_wrong (tell [o 1]) (cst) (by decide +kernel)
def AddSkipLaw (p : V → V → V → M V) : Prop := ∀ o t e w s, AddSkipAt w s (p o t e w s)
theorem addSkip_wrong {p} (w s) (d : look csNs (p (.obj 1) (.obj 2) (.obj 3) w s) ≠ look csNs (addSkip (.obj 1) (.obj 2) (.obj 3) w s)) : ¬AddSkipLaw p := fun L => off csNs ((addSkip_iff (a := .obj 1) (b := .obj 2) (c := .obj 3)).1 (L _ _ _ w s)) d
/-- Nothing is told, as in the class above. -/
theorem addSkip_wrong1 : ¬AddSkipLaw reportSkip := addSkip_wrong (tell [o 1]) (cst) (by decide +kernel)
/-- The example is given in the place of the subtest. -/
theorem addSkip_wrong2 : ¬AddSkipLaw (fun o t e => altered (renamed "unittest.case._addSkip" fun c => { c with args := [.obj 31, e, st ""] }) (addSkip o t e)) := addSkip_wrong (tell [o 1]) (cst) (by decide +kernel)
/-- The answer of _addSkip is given back. -/
theorem addSkip_wrong3 : ¬AddSkipLaw (fun _ _ _ => do let r ← cr "_test_result"; call "unittest.case._addSkip" [r, ← call "self._subTest", st ""]) := addSkip_wrong (tell [o 1, o 2]) (cst) (by decide +kernel)
def AddSuccessLaw (p : V → V → V → V → M V) : Prop := ∀ o t e g w s, ToldResult .none w s (p o t e g w s)
theorem addSuccess_wrong {p} (w s) (d : look csNs (p (.obj 1) (.obj 2) (.obj 3) (.obj 4) w s) ≠ look csNs (addSuccess (.obj 1) (.obj 2) (.obj 3) (.obj 4) w s)) : ¬AddSuccessLaw p := fun L => off csNs (resultTold_iff.1 (L _ _ _ _ w s)) d
/-- Without a result nothing is told. -/
theorem addSuccess_wrong1 : ¬AddSuccessLaw (fun o t e g => do if (← cr "_test_result") = .none then return .none else addSuccess o t e g) := addSuccess_wrong w0 (cst [("self._test_result", .none)]) (by decide +kernel)
/-- The subtest is made before the method is looked up: the number goes up for a result without addSubTest. -/
theorem addSuccess_wrong2 : ¬AddSuccessLaw (fun _ _ _ _ => do let t ← call "self._subTest"; let f ← readP (← cr "_test_result") "addSubTest"; let _ ← call "call" [f, ← cr "_test_case", t, .none]; return .none) := addSuccess_wrong (tell [AE]) (cst) (by decide +kernel)
/-- What was printed is given as the outcome. -/
theorem addSuccess_wrong3 : ¬AddSuccessLaw (fun _ _ _ g => tellResult g) := addSuccess_wrong w0 (cst) (by decide +kernel)
def AddUnexpectedLaw (p : V → V → V → V → M V) : Prop := ∀ o t e i w s, AddUnexpectedAt t e i w s (p o t e i w s)
theorem addUnexpected_wrong {p} (w s) (d : look csNs (p (.obj 1) (.obj 2) (.obj 3) (V.list [.obj 4, .obj 5, .obj 6]) w s) ≠ look csNs (addUnexpected (.obj 1) (.obj 2) (.obj 3) (V.list [.obj 4, .obj 5, .obj 6]) w s)) : ¬AddUnexpectedLaw p :=
  fun L => off csNs ((addUnexpected_iff (o := .obj 1)).1 (L _ _ _ _ w s)) d
/-- The traceback is not put behind that of the test. -/
theorem addUnexpected_wrong1 : ¬AddUnexpectedLaw (fun _ _ _ i => tellResult i) := addUnexpected_wrong (tell [o 7]) (cst) (by decide +kernel)
/-- The traceback of the exception is dropped. -/
theorem addUnexpected_wrong2 : ¬AddUnexpectedLaw (fun o t e i => altered (renamed "self._add_traceback" fun c => { c with args := .none :: c.args.drop 1 }) (addUnexpected o t e i)) := addUnexpected_wrong (tell [o 7]) (cst) (by decide +kernel)
/-- It raises, as in DebugRunner. -/
theorem addUnexpected_wrong3 : ¬AddUnexpectedLaw debugUnexpected := addUnexpected_wrong (tell [o 7]) (cst) (by decide +kernel)
def AddFailureLaw (p : V → V → V → V → M V) : Prop := ∀ o t e g w s, AddFailureAt t e g w s (p o t e g w s)
def failW : World := tell [.ok (st "s\n"), .ok (st "    s\n"), o 9, .ok (st "Expected:\n\n"), o 10, o 5, o 6, o 7, o 8]
theorem addFailure_wrong {p} (w s) (d : look csNs (p (.obj 1) (.obj 2) (.obj 3) (.obj 4) w s) ≠ look csNs (addFailure (.obj 1) (.obj 2) (.obj 3) (.obj 4) w s)) : ¬AddFailureLaw p := fun L => off csNs ((addFailure_iff (o := .obj 1)).1 (L _ _ _ _ w s)) d
/-- The line ends at the end of the difference stay. -/
theorem addFailure_wrong1 : ¬AddFailureLaw (fun o t e g => altered (fun c => if c.args.head? = some (.obj 10) then { c with args := [.obj 10, st "Failed example:\n    s\nExpected:\n\n"] } else c) (addFailure o t e g)) := addFailure_wrong failW (cst) (by decide +kernel)
/-- The flags are those of the case. -/
theorem addFailure_wrong2 : ¬AddFailureLaw (fun o t e g => altered (fun c => if c.args.head? = some (.obj 9) then { c with args := c.args.dropLast ++ [.int 0] } else c) (addFailure o t e g)) := addFailure_wrong failW (cst) (by decide +kernel)
/-- An error of the checker is passed over. -/
theorem addFailure_wrong3 : ¬AddFailureLaw (fun o t e g => tryX (addFailure o t e g) ["RuntimeError"] fun _ => return .none) := addFailure_wrong (tell [.ok (st "s\n"), .ok (st "    s\n"), o 9, .error RT]) (cst) (by decide +kernel)
/-- The flags are read before the method of the checker is looked up. -/
theorem addFailure_wrong4 : ¬AddFailureLaw (fun o t e g => do let _ ← cr "optionflags"; addFailure o t e g) := addFailure_wrong (tell [.ok (st "s\n"), .ok (st "    s\n")]) (have_ [("self._checker", .none)]) (by decide +kernel)
def AddTracebackLaw (p : V → V → V → M V) : Prop := ∀ b t e w s, AddTracebackAt b t e w s (p b t e w s)
theorem addTraceback_wrong {p} (w) (d : look csNs (p (.obj 1) (.obj 2) (.obj 3) w ab) ≠ look csNs (addTraceback (.obj 1) (.obj 2) (.obj 3) w ab)) : ¬AddTracebackLaw p := fun L => off csNs (addTraceback_iff.1 (L _ _ _ w ab)) d
def lineW : World := tell [tn 3, tn 4, tn 3, tn 4, o 5, .ok (st "f"), .ok (st "n")]
/-- The line is one less. -/
theorem addTraceback_wrong1 : ¬AddTracebackLaw (fun b t e => altered (fun c => if c.kw.length = 4 then { c with kw := c.kw.take 3 ++ [(cs "tb_lineno", .int 7)] } else c) (addTraceback b t e)) := addTraceback_wrong lineW (by decide +kernel)
/-- The traceback is dropped. -/
theorem addTraceback_wrong2 : ¬AddTracebackLaw (fun _ t e => addTraceback .none t e) := addTraceback_wrong lineW (by decide +kernel)
/-- The line of the test is given when the example has none. -/
theorem addTraceback_wrong3 : ¬AddTracebackLaw (fun b t e => altered (fun c => if c.kw.length = 4 then { c with kw := c.kw.take 3 ++ [(cs "tb_lineno", .int 3)] } else c) (addTraceback b t e)) := addTraceback_wrong (tell [tn 3, ok]) (by decide +kernel)
def CaseRunnerHere : Prop := CaseRunnerInitLaw caseRunnerInit ∧ SubTestLaw subTest ∧ AddSkipLaw addSkip ∧ AddSuccessLaw addSuccess ∧ AddUnexpectedLaw addUnexpected ∧ AddFailureLaw addFailure ∧ AddTracebackLaw addTraceback
theorem caseRunnerHere : CaseRunnerHere := ⟨fun _ _ _ _ _ _ => caseRunnerInit_iff.2 rfl, fun _ _ => subTest_iff.2 rfl, fun _ _ _ _ _ => addSkip_iff.2 rfl, fun _ _ _ _ _ _ => resultTold_iff.2 rfl, fun _ _ _ _ _ _ => addUnexpected_iff.2 rfl,
  fun _ _ _ _ _ _ => addFailure_iff.2 rfl, fun _ _ _ _ _ => addTraceback_iff.2 rfl⟩

/-! ### DocTestCase -/
def CaseInitLaw (p : V → Option V → Option V → Option V → Option V → M V) : Prop := ∀ t xa xb xc xd a b c d, Arg xa (.int 0) a → Arg xb .none b → Arg xc .none c → Arg xd .none d → ∀ w s, CaseInitAt t a b c d w s (p t xa xb xc xd w s)
theorem caseInit_wrong {p} (a b c e) (d : look csNs (p (.obj 1) a b c e w0 ab) ≠ look csNs (caseInitA (.obj 1) a b c e w0 ab)) : ¬CaseInitLaw p := fun L => off csNs (caseInit_iff.1 (L _ a b c e _ _ _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) w0 ab)) d
/-- The flags are None when they are left out. -/
theorem caseInit_wrong1 : ¬CaseInitLaw (fun t a b c d => caseInitA t (some (dflt a .none)) b c d) := caseInit_wrong none none none none (by decide +kernel)
/-- setUp and tearDown are exchanged. -/
theorem caseInit_wrong2 : ¬CaseInitLaw (fun t a b c d => caseInitA t a c b d) := caseInit_wrong none (some (.obj 5)) none none (by decide +kernel)
/-- The checker is dropped. -/
theorem caseInit_wrong3 : ¬CaseInitLaw (fun t a b c _ => caseInitA t a b c none) := caseInit_wrong none none none (some (.obj 5)) (by decide +kernel)
def SetUpLaw (p : M V) : Prop := ∀ w s, SetUpAt w s (p w s)
theorem setUp_wrong {p} (w s) (d : look csNs (p w s) ≠ look csNs (caseSetUp w s)) : ¬SetUpLaw p := at_wrong (fun _ _ _ => setUp_iff) w s d
/-- The globals themselves are kept, without a copy. -/
theorem setUp_wrong1 : ¬SetUpLaw (do let t ← dc "_dt_test"; set "self._dt_globs" (← readP t "globs"); hook "_dt_setUp" t) := setUp_wrong (tell [o 1, o 2, o 3]) (cst) (by decide +kernel)
/-- setUp is called without the test. -/
theorem setUp_wrong2 : ¬SetUpLaw (altered (fun c => if c.args.head? = some (.obj 35) then { c with args := [.obj 35] } else c) caseSetUp) := setUp_wrong (tell [o 1, o 2, o 3]) (cst) (by decide +kernel)
/-- An error of setUp is passed over. -/
theorem setUp_wrong3 : ¬SetUpLaw (tryX caseSetUp ["RuntimeError"] fun _ => return .none) := setUp_wrong (tell [o 1, o 2, o 3, .error RT]) (cst) (by decide +kernel)
def TearDownLaw (p : M V) : Prop := ∀ w s, TearDownAt w s (p w s)
theorem tearDown_wrong {p} (w s) (d : look csNs (p w s) ≠ look csNs (caseTearDown w s)) : ¬TearDownLaw p := at_wrong (fun _ _ _ => tearDown_iff) w s d
def emptied (t : V) : M V := do call "call" [← readP (← readP t "globs") "clear"]
def globsBack (t : V) : M V := do let f ← readP (← readP t "globs") "update"; let _ ← call "call" [f, ← dc "_dt_globs"]; return .none
/-- The globals are only put back over the new ones. -/
theorem tearDown_wrong1 : ¬TearDownLaw (do let t ← dc "_dt_test"; let _ ← hook "_dt_tearDown" t; globsBack t) := tearDown_wrong (tell [ok, o 1, o 2, o 3, o 4, o 5]) (cst) (by decide +kernel)
/-- tearDown is called behind this. -/
theorem tearDown_wrong2 : ¬TearDownLaw (do let t ← dc "_dt_test"; let _ ← emptied t; let _ ← globsBack t; hook "_dt_tearDown" t) := tearDown_wrong (tell [ok, o 1, o 2, o 3, o 4, o 5]) (cst) (by decide +kernel)
/-- The globals are put back when tearDown raises, too. -/
theorem tearDown_wrong3 : ¬TearDownLaw (tryX caseTearDown ["RuntimeError"] fun e => do let t ← dc "_dt_test"; let _ ← emptied t; raise e) := tearDown_wrong (tell [.error RT]) (cst) (by decide +kernel)
/-- The kept globals are read before the method update is looked up: without both the error is another one. -/
theorem tearDown_wrong4 : ¬TearDownLaw (do let t ← dc "_dt_test"; let _ ← hook "_dt_tearDown" t; let _ ← emptied t; let g ← readP t "globs"; let old ← dc "_dt_globs"; let _ ← call "call" [← readP g "update", old]; return .none) :=
  tearDown_wrong (tell [o 1, o 2, ok, o 3, AE]) (have_ [("self._dt_test", .obj 34), ("self._dt_tearDown", .none)]) (by decide +kernel)
def CaseRunLaw (p : Option V → M V) : Prop := ∀ x r, Arg x .none r → ∀ w s, CaseRunAt r w s (p x w s)
theorem caseRun_wrong {p} (x) (d : look csNs (p x (tell [o 1]) ab) ≠ look csNs (caseRunA x (tell [o 1]) ab)) : ¬CaseRunLaw p := fun L => off csNs (L x _ (arg_iff.2 rfl) (tell [o 1]) ab) d
/-- The result is not kept. -/
theorem caseRun_wrong1 : ¬CaseRunLaw (fun x => call "unittest.TestCase.run" [me, dflt x .none]) := caseRun_wrong none (by decide +kernel)
/-- A new result is made when it is left out. -/
theorem caseRun_wrong2 : ¬CaseRunLaw (fun x => do let r ← (if dflt x .none = .none then call "self.defaultTestResult" else return dflt x .none); caseRun r) := caseRun_wrong none (by decide +kernel)
/-- The answer is None. -/
theorem caseRun_wrong3 : ¬CaseRunLaw (fun x => do let _ ← caseRunA x; return .none) := caseRun_wrong none (by decide +kernel)
def RunCaseLaw (p : M V) : Prop := ∀ w s, RunCaseAt w s (p w s)
theorem runCase_wrong {p} (w s) (d : look csNs (p w s) ≠ look csNs (runCase w s)) : ¬RunCaseLaw p := at_wrong (fun _ _ _ => runCase_iff) w s d
def goW (failfast : Bool) (a b : Int) : World := tell [.ok (.bool failfast), o 2, o 3, tn a, tn b]
/-- The flags of the module are always added. -/
theorem runCase_wrong1 : ¬RunCaseLaw (do set "self._dt_optionflags" (← orM (← dc "_dt_optionflags") (← globM "_unittest_reportflags")); let r ← runCase; set "self._dt_optionflags" (.int 128); return r) := runCase_wrong (goW false 1 2) (cst [("self._dt_optionflags", .int 128)]) (by decide +kernel)
/-- failfast of the result is not looked at. -/
theorem runCase_wrong2 : ¬RunCaseLaw (altered (renamed "_DocTestCaseRunner" fun c => { c with kw := (cs "optionflags", .int 72) :: c.kw.drop 1 }) runCase) := runCase_wrong (goW true 1 2) (cst) (by decide +kernel)
/-- A test whose examples were all skipped is passed. -/
theorem runCase_wrong3 : ¬RunCaseLaw (tryX runCase ["SkipTest"] fun _ => return .none) := runCase_wrong (goW false 2 2) (cst) (by decide +kernel)
/-- The globals are cleared behind the run. -/
theorem runCase_wrong4 : ¬RunCaseLaw (altered (renamed "run" fun c => { c with kw := [] }) runCase) := runCase_wrong (goW false 1 2) (cst) (by decide +kernel)
def FailureTextLaw (p : V → M V) : Prop := ∀ e w s, FailureTextAt e w s (p e w s)
def txtW (line : A) (name : String) : World := match line with | .ok .none => tell [ok, .ok (st name), .ok (st name), .ok (st "f")] | l => tell [l, l, .ok (st name), .ok (st name), .ok (st "f")]
theorem failureText_wrong {p} (w) (d : look csNs (p (st "E") w (cst)) ≠ look csNs (failureText (st "E") w (cst))) : ¬FailureTextLaw p := fun L => off csNs (failureText_iff.1 (L _ w (cst))) d
/-- None is written as it is. -/
theorem failureText_wrong1 : ¬FailureTextLaw (fun e w s => match failureText e w s with | (.ok (.str _), s) => (.ok (st "Failed doctest test for a.b\n  File \"f\", line None, in b\n\nE"), s) | r => r) := failureText_wrong (txtW ok "a.b") (by decide +kernel)
/-- The whole name stands behind in. -/
theorem failureText_wrong2 : ¬FailureTextLaw (fun e w s => match failureText e w s with | (.ok (.str _), s) => (.ok (st "Failed doctest test for a.b\n  File \"f\", line 3, in a.b\n\nE"), s) | r => r) := failureText_wrong (txtW (tn 3) "a.b") (by decide +kernel)
/-- The error is dropped. -/
theorem failureText_wrong3 : ¬FailureTextLaw (fun _ => failureText (st "")) := failureText_wrong (txtW (tn 3) "a.b") (by decide +kernel)
def CaseDebugLaw (p : M V) : Prop := ∀ w s, CaseDebugAt w s (p w s)
theorem caseDebug_wrong {p} (w) (d : look csNs (p w (cst)) ≠ look csNs (caseDebug w (cst))) : ¬CaseDebugLaw p := at_wrong (fun _ _ _ => caseDebug_iff) w (cst) d
/-- tearDown is called behind a failure too. -/
theorem caseDebug_wrong1 : ¬CaseDebugLaw (tryX caseDebug ["RuntimeError"] fun e => do let _ ← call "self.tearDown"; raise e) := caseDebug_wrong (tell [ok, o 1, .error RT]) (by decide +kernel)
/-- The runner is a plain one. -/
theorem caseDebug_wrong2 : ¬CaseDebugLaw (altered (renamed "DebugRunner" fun c => { c with fn := cs "DocTestRunner" }) caseDebug) := caseDebug_wrong (tell [ok, o 1]) (by decide +kernel)
/-- setUp is not called. -/
theorem caseDebug_wrong3 : ¬CaseDebugLaw (do let runner ← call "DebugRunner" [] [(cs "optionflags", ← dc "_dt_optionflags"), (cs "checker", ← dc "_dt_checker"), (cs "verbose", .bool false)]; let _ ← call "run" [runner, ← dc "_dt_test"] [(cs "clear_globs", .bool false)]; let _ ← call "self.tearDown"; return .none) :=
  caseDebug_wrong (tell [o 1]) (by decide +kernel)
def CaseIdLaw (p : M V) : Prop := ∀ w s, CaseIdAt w s (p w s)
theorem caseId_wrong {p} (w s) (d : look csNs (p w s) ≠ look csNs (caseId w s)) : ¬CaseIdLaw p := at_wrong (fun _ _ _ => caseId_iff) w s d
/-- The name is made a text. -/
theorem caseId_wrong1 : ¬CaseIdLaw (do return .str (← strM (← caseId))) := caseId_wrong (tell [tn 5]) (cst) (by decide +kernel)
/-- A case without a test has an empty id. -/
theorem caseId_wrong2 : ¬CaseIdLaw (tryX caseId ["AttributeError"] fun _ => return st "") := caseId_wrong w0 (cst [("self._dt_test", .none)]) (by decide +kernel)
/-- It is the name of the file. -/
theorem caseId_wrong3 : ¬CaseIdLaw (do readP (← dc "_dt_test") "filename") := caseId_wrong (tell [tn 5]) (cst) (by decide +kernel)
def CaseEqLaw (p : T → Bool → M V) : Prop := ∀ c b w s, EqAt ["_dt_test", "_dt_optionflags", "_dt_setUp", "_dt_tearDown", "_dt_checker"] c b w s (p c b w s)
/-- A case self and one that is called other, with checkers a and b -/
def twoS (a b : V) : S := have_ ((caseFields.map fun n => ("self." ++ n, .int 1)).dropLast ++ [("self._dt_checker", a)] ++ (caseFields.map fun n => ("other." ++ n, .int 1)).dropLast ++ [("other._dt_checker", b)])
theorem caseEq_wrong {p} (b w s) (d : look csNs (p (cs "DocTestCase") b w s) ≠ look csNs (caseEq (cs "DocTestCase") b w s)) : ¬CaseEqLaw p := fun L => off csNs (caseEq_iff.1 (L _ b w s)) d
/-- The checker is not compared. -/
theorem caseEq_wrong1 : ¬CaseEqLaw (fun c b => if b = false then return notImpl else sameAll c caseFields.dropLast) := caseEq_wrong true w0 (twoS (.int 1) (.int 2)) (by decide +kernel)
/-- Another class gives False. -/
theorem caseEq_wrong2 : ¬CaseEqLaw (fun c b => if b = false then return .bool false else caseEq c b) := caseEq_wrong false w0 (twoS (.int 1) (.int 1)) (by decide +kernel)
/-- The answer of == is made a bool. -/
theorem caseEq_wrong3 : ¬CaseEqLaw (fun c b => do let r ← caseEq c b; return if r = notImpl then r else .bool r.truth) := caseEq_wrong true (tell [tn 7]) (twoS (.obj 1) (.obj 2)) (by decide +kernel)
def CaseHashLaw (p : T → M V) : Prop := ∀ c w s, CaseHashAt c w s (p c w s)
theorem caseHash_wrong {p} (w s) (d : look csNs (p (cs "DocTestCase") w s) ≠ look csNs (caseHash (cs "DocTestCase") w s)) : ¬CaseHashLaw p := fun L => off csNs (caseHash_iff.1 (L _ w s)) d
/-- The test is hashed too. -/
theorem caseHash_wrong1 : ¬CaseHashLaw (fun c => do call "hash" [V.list (← fieldsOf c caseFields)]) := caseHash_wrong w0 (twoS (.int 1) (.int 2)) (by decide +kernel)
/-- The checker is left out. -/
theorem caseHash_wrong2 : ¬CaseHashLaw (fun c => do call "hash" [V.list (← fieldsOf c ["_dt_optionflags", "_dt_setUp", "_dt_tearDown"])]) := caseHash_wrong w0 (twoS (.int 1) (.int 2)) (by decide +kernel)
/-- What cannot be hashed has the hash 0. -/
theorem caseHash_wrong3 : ¬CaseHashLaw (fun c => tryX (caseHash c) ["TypeError"] fun _ => return .int 0) := caseHash_wrong (tell [.error (typeX [])]) (twoS (.int 1) (.int 2)) (by decide +kernel)
def CaseReprLaw (p : M V) : Prop := ∀ w s, CaseReprAt w s (p w s)
theorem caseRepr_wrong {p} (w s) (d : look csNs (p w s) ≠ look csNs (caseRepr w s)) : ¬CaseReprLaw p := at_wrong (fun _ _ _ => caseRepr_iff) w s d
/-- The module is the first part only. -/
theorem caseRepr_wrong1 : ¬CaseReprLaw (do let l ← nameParts (← readP (← dc "_dt_test") "name"); return .str (l.getLast?.getD [] ++ (cs " (" ++ (l.head?.getD [] ++ cs ")")))) := caseRepr_wrong (tell [.ok (st "a.b.c")]) (cst) (by decide +kernel)
/-- A name without a dot has no parentheses. -/
theorem caseRepr_wrong2 : ¬CaseReprLaw (do let r ← caseRepr; return if r = st "a ()" then st "a" else r) := caseRepr_wrong (tell [.ok (st "a")]) (cst) (by decide +kernel)
/-- The name stands behind the module. -/
theorem caseRepr_wrong3 : ¬CaseReprLaw (do let l ← nameParts (← readP (← dc "_dt_test") "name"); return .str (joinC 46 l.dropLast ++ (cs " (" ++ (l.getLast?.getD [] ++ cs ")")))) := caseRepr_wrong (tell [.ok (st "a.b.c")]) (cst) (by decide +kernel)
def CaseShortLaw (p : M V) : Prop := ∀ w s, CaseShortAt w s (p w s)
theorem caseShort_wrong {p} (w s) (d : look csNs (p w s) ≠ look csNs (caseShort w s)) : ¬CaseShortLaw p := at_wrong (fun _ _ _ => caseShort_iff) w s d
/-- A name that is no text is made one. -/
theorem caseShort_wrong1 : ¬CaseShortLaw (do return .str (cs "Doctest: " ++ (← strM (← caseId)))) := caseShort_wrong (tell [tn 5]) (cst) (by decide +kernel)
/-- The text before the name is dropped. -/
theorem caseShort_wrong2 : ¬CaseShortLaw caseId := caseShort_wrong (tell [.ok (st "n")]) (cst) (by decide +kernel)
/-- A case without a test has no description. -/
theorem caseShort_wrong3 : ¬CaseShortLaw (tryX caseShort ["AttributeError"] fun _ => return .none) := caseShort_wrong w0 (cst [("self._dt_test", .none)]) (by decide +kernel)
def CaseHere : Prop := CaseInitLaw caseInitA ∧ SetUpLaw caseSetUp ∧ TearDownLaw caseTearDown ∧ CaseRunLaw caseRunA ∧ RunCaseLaw runCase ∧ FailureTextLaw failureText ∧ CaseDebugLaw caseDebug ∧ CaseIdLaw caseId ∧ CaseEqLaw caseEq ∧ CaseHashLaw caseHash ∧ CaseReprLaw caseRepr ∧ CaseShortLaw caseShort
theorem caseHere : CaseHere := ⟨fun _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 _ _ => by rw [arg_iff.1 h1, arg_iff.1 h2, arg_iff.1 h3, arg_iff.1 h4]; exact caseInit_iff.2 rfl, fun _ _ => setUp_iff.2 rfl, fun _ _ => tearDown_iff.2 rfl, fun _ _ h _ _ => by rw [arg_iff.1 h]; exact rfl,
  fun _ _ => runCase_iff.2 rfl, fun _ _ _ => failureText_iff.2 rfl, fun _ _ => caseDebug_iff.2 rfl, fun _ _ => caseId_iff.2 rfl, fun _ _ _ _ => caseEq_iff.2 rfl, fun _ _ _ => caseHash_iff.2 rfl, fun _ _ => caseRepr_iff.2 rfl, fun _ _ => caseShort_iff.2 rfl⟩

/-! ### SkipDocTestCase, _DocTestSuite, DocTestSuite -/
def SkipInitLaw (p : V → M V) : Prop := ∀ m w s, SkipInitAt m w s (p m w s)
theorem skipInit_wrong {p} (w) (d : look csNs (p (.obj 1) w ab) ≠ look csNs (skipInit (.obj 1) w ab)) : ¬SkipInitLaw p := fun L => off csNs (skipInit_iff.1 (L _ w ab)) d
/-- The module is given on as the test. -/
theorem skipInit_wrong1 : ¬SkipInitLaw (fun m => altered (renamed "DocTestCase.__init__" fun c => { c with args := [me, m] }) (skipInit m)) := skipInit_wrong w0 (by decide +kernel)
/-- The class above is not called. -/
theorem skipInit_wrong2 : ¬SkipInitLaw (fun m => do set "self.module" m; return .none) := skipInit_wrong w0 (by decide +kernel)
/-- The module is set behind the call, so not when this raises. -/
theorem skipInit_wrong3 : ¬SkipInitLaw (fun m => do let _ ← call "DocTestCase.__init__" [me, .none]; set "self.module" m; return .none) := skipInit_wrong (tell [.error RT]) (by decide +kernel)
def SkipSetUpLaw (p : M V) : Prop := ∀ w s, SkipSetUpAt w s (p w s)
theorem skipSetUp_wrong {p} (w) (d : look csNs (p w (cst)) ≠ look csNs (skipSetUp w (cst))) : ¬SkipSetUpLaw p := at_wrong (fun _ _ _ => skipSetUp_iff) w (cst) d
/-- It is set up as another case. -/
theorem skipSetUp_wrong1 : ¬SkipSetUpLaw caseSetUp := skipSetUp_wrong w0 (by decide +kernel)
/-- The SkipTest does not go on. -/
theorem skipSetUp_wrong2 : ¬SkipSetUpLaw (tryX skipSetUp ["SkipTest"] fun _ => return .none) := skipSetUp_wrong (tell [.error (skipX "s")]) (by decide +kernel)
/-- It has no reason. -/
theorem skipSetUp_wrong3 : ¬SkipSetUpLaw (do let _ ← call "self.skipTest" [st ""]; return .none) := skipSetUp_wrong w0 (by decide +kernel)
/-- The bodies are constant: None, and nothing is looked at or changed. -/
def ConstLaw0 (p : M V) : Prop := ∀ w s, p w s = (.ok .none, s)
def ConstLaw1 (p : V → M V) : Prop := ∀ a w s, p a w s = (.ok .none, s)
theorem testSkip_wrong1 : ¬ConstLaw0 skipSetUp := fun L => off csNs (L w0 ab) (by decide +kernel)
theorem testSkip_wrong2 : ¬ConstLaw0 (raise (skipX "")) := fun L => off csNs (L w0 ab) (by decide +kernel)
theorem testSkip_wrong3 : ¬ConstLaw0 (return .bool true) := fun L => off csNs (L w0 ab) (by decide +kernel)
/-- The test is taken out, as in unittest.TestSuite. -/
theorem removeTest_wrong1 : ¬ConstLaw1 (fun i => do let _ ← call "setitem" [← getA (cs "self._tests"), i, .none]; return .none) := fun L => off csNs (L (.int 0) w0 (have_ [("self._tests", .obj 1)])) (by decide +kernel)
theorem removeTest_wrong2 : ¬ConstLaw1 (fun i => return i) := fun L => off csNs (L (.int 0) w0 ab) (by decide +kernel)
theorem removeTest_wrong3 : ¬ConstLaw1 (fun i => if i = .none then raise (typeX []) else return .none) := fun L => off csNs (L .none w0 ab) (by decide +kernel)
def SkipShortLaw (p : M V) : Prop := ∀ w s, SkipShortAt w s (p w s)
theorem skipShort_wrong {p} (w s) (d : look csNs (p w s) ≠ look csNs (skipShort w s)) : ¬SkipShortLaw p := at_wrong (fun _ _ _ => skipShort_iff) w s d
/-- It is that of another case. -/
theorem skipShort_wrong1 : ¬SkipShortLaw caseShort := skipShort_wrong (tell [.ok (st "m")]) (cst) (by decide +kernel)
/-- The name is written with repr. -/
theorem skipShort_wrong2 : ¬SkipShortLaw (do return .str (cs "Skipping tests from " ++ (← reprM (← readP (← getA (cs "self.module") "SkipDocTestCase") "__name__")))) := skipShort_wrong (tell [.ok (st "m")]) (cst) (by decide +kernel)
/-- None for a module gives an empty name. -/
theorem skipShort_wrong3 : ¬SkipShortLaw (tryX skipShort ["AttributeError"] fun _ => return st "Skipping tests from ") := skipShort_wrong w0 (cst [("self.module", .none)]) (by decide +kernel)
def DocTestSuiteLaw (p : Option V → Option V → Option V → Option V → List (T × V) → M V) : Prop := ∀ xa xb xc xd k a b c d, Arg xa .none a → Arg xb .none b → Arg xc .none c → Arg xd .none d → ∀ w s, DocTestSuiteAt a b c d k w s (p xa xb xc xd k w s)
theorem docTestSuite_wrong {p} (a b c e k w) (d : look csNs (p a b c e k w ab) ≠ look csNs (docTestSuiteA a b c e k w ab)) : ¬DocTestSuiteLaw p := fun L => off csNs (docTestSuite_iff.1 (L a b c e k _ _ _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) w ab)) d
/-- The finder, the module, two tests and their order; the first test has no examples, the second no filename. -/
def suiteW : World := tell [o 1, o 2, .ok (V.list [.obj 3, .obj 4]), .ok (V.list [.obj 4, .obj 3]), o 5, .ok .nil, .ok (V.list [.obj 6]), ok, .ok (st "m.pyc"), ok, o 7, ok]
/-- Without tests an error is raised. -/
theorem docTestSuite_wrong1 : ¬DocTestSuiteLaw (fun a b c d k => do let v ← docTestSuiteA a b c d k; if v = .obj 5 then raise (valueX (cs "has no docstrings")) else return v) := docTestSuite_wrong none none none none [] (tell [o 1, o 2, .ok .nil, tn 0, .ok .nil, o 5]) (by decide +kernel)
/-- The options are dropped. -/
theorem docTestSuite_wrong2 : ¬DocTestSuiteLaw (fun a b c d _ => docTestSuiteA a b c d []) := docTestSuite_wrong none none none none [(cs "optionflags", .int 8)] suiteW (by decide +kernel)
/-- The c of .pyc stays. -/
theorem docTestSuite_wrong3 : ¬DocTestSuiteLaw (fun a b c d k => altered (renamed "setattr" fun x => { x with args := x.args.dropLast ++ [st "m.pyc"] }) (docTestSuiteA a b c d k)) := docTestSuite_wrong none none none none [] suiteW (by decide +kernel)
/-- With -O alone the tests are skipped too. -/
theorem docTestSuite_wrong4 : ¬DocTestSuiteLaw (fun a b c d k w s => docTestSuiteA a b c d k { w with run := fun x s => match w.run x s with | (.ok (.int n), t) => (.ok (.int (n + 1)), t) | r => r } s) := docTestSuite_wrong none none none none [] (tell [o 1, o 2, .ok .nil, tn 1, .ok .nil, o 5]) (by decide +kernel)
/-- extraglobs is dropped. -/
theorem docTestSuite_wrong5 : ¬DocTestSuiteLaw (fun a b _ d k => docTestSuiteA a b none d k) := docTestSuite_wrong none none (some (.obj 9)) none [] suiteW (by decide +kernel)
def SuiteHere : Prop := SkipInitLaw skipInit ∧ SkipSetUpLaw skipSetUp ∧ ConstLaw0 nothing0 ∧ SkipShortLaw skipShort ∧ ConstLaw1 nothing1 ∧ DocTestSuiteLaw docTestSuiteA
theorem suiteHere : SuiteHere := ⟨fun _ _ _ => skipInit_iff.2 rfl, fun _ _ => skipSetUp_iff.2 rfl, fun _ _ => rfl, fun _ _ => skipShort_iff.2 rfl, fun _ _ _ => rfl,
  fun _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 _ _ => by rw [arg_iff.1 h1, arg_iff.1 h2, arg_iff.1 h3, arg_iff.1 h4]; exact docTestSuite_iff.2 rfl⟩

/-! ### DocFileCase, DocFileTest, DocFileSuite -/
def FileIdLaw (p : M V) : Prop := ∀ w s, FileIdAt w s (p w s)
theorem fileId_wrong {p} (w s) (d : look csNs (p w s) ≠ look csNs (fileId w s)) : ¬FileIdLaw p := at_wrong (fun _ _ _ => fileId_iff) w s d
/-- The dots stay. -/
theorem fileId_wrong1 : ¬FileIdLaw caseId := fileId_wrong (tell [.ok (st "a.b")]) (cst) (by decide +kernel)
/-- The first dot only is replaced. -/
theorem fileId_wrong2 : ¬FileIdLaw (do let l ← nameParts (← readP (← fc) "name"); return .str (l.head?.getD [] ++ (if l.length = 1 then [] else 95 :: joinC 46 l.tail))) := fileId_wrong (tell [.ok (st "a.b.c")]) (cst) (by decide +kernel)
/-- A name that is None has the id None. -/
theorem fileId_wrong3 : ¬FileIdLaw (tryX fileId ["AttributeError"] fun _ => return st "None") := fileId_wrong w0 (cst) (by decide +kernel)
def FileReprLaw (p : M V) : Prop := ∀ w s, FileReprAt w s (p w s)
theorem fileRepr_wrong {p} (w s) (d : look csNs (p w s) ≠ look csNs (fileRepr w s)) : ¬FileReprLaw p := at_wrong (fun _ _ _ => fileRepr_iff) w s d
theorem fileRepr_wrong1 : ¬FileReprLaw caseRepr := fileRepr_wrong (tell [.ok (st "a.b")]) (cst) (by decide +kernel)
/-- The filename is made a text. -/
theorem fileRepr_wrong2 : ¬FileReprLaw (do return .str (← strM (← fileRepr))) := fileRepr_wrong w0 (cst) (by decide +kernel)
theorem fileRepr_wrong3 : ¬FileReprLaw fileId := fileRepr_wrong (tell [.ok (st "a.b")]) (cst) (by decide +kernel)
def FileFailureLaw (p : V → M V) : Prop := ∀ e w s, FileFailureAt e w s (p e w s)
def fileTW : World := tell [.ok (st "n"), .ok (st "f"), .ok (st "n"), .ok (st "n"), .ok (st "n")]
theorem fileFailure_wrong {p} (w) (d : look csNs (p (st "E") w (cst)) ≠ look csNs (fileFailure (st "E") w (cst))) : ¬FileFailureLaw p := fun L => off csNs (fileFailure_iff.1 (L _ w (cst))) d
/-- It is that of another case, with the line of the test. -/
theorem fileFailure_wrong1 : ¬FileFailureLaw failureText := fileFailure_wrong fileTW (by decide +kernel)
/-- The error is dropped. -/
theorem fileFailure_wrong2 : ¬FileFailureLaw (fun _ => fileFailure (st "")) := fileFailure_wrong fileTW (by decide +kernel)
/-- The filename stands in the place of the name. -/
theorem fileFailure_wrong3 : ¬FileFailureLaw (fun e => do let f ← strM (← readP (← fc) "filename"); let r ← fileFailure e; return match r with | .str t => .str (f ++ t) | r => r) := fileFailure_wrong fileTW (by decide +kernel)
def DocFileTestLaw (p : V → DocFileArgs (Option V) → List (T × V) → M V) : Prop := ∀ f g k a, DocFileFilled g a → ∀ w s, DocFileTestAt f a k w s (p f g k w s)
def df0 : DocFileArgs (Option V) := ⟨none, none, none, none, none⟩
def dfW : World := tell [.ok (V.list [st "text", st "/d/f"]), .ok (st "f"), o 3, o 4]
theorem docFileTest_wrong {p} (g k w) (d : look csNs (p (st "f") g k w ab) ≠ look csNs (docFileTestA (st "f") g k w ab)) : ¬DocFileTestLaw p := fun L => off csNs (docFileTest_iff.1 (L _ g k _ (docFileFilled_iff.2 rfl) w ab)) d
/-- The globals do not get __file__. -/
theorem docFileTest_wrong1 : ¬DocFileTestLaw (fun f g k => altered (renamed "get_doctest" fun c => { c with args := c.args.take 2 ++ (.dict .nil :: c.args.drop 3) }) (docFileTestA f g k)) := docFileTest_wrong df0 [] dfW (by decide +kernel)
/-- __file__ goes over the one that was given. -/
theorem docFileTest_wrong2 : ¬DocFileTestLaw (fun f g k => altered (renamed "get_doctest" fun c => { c with args := c.args.take 2 ++ (dictV [(cs "__file__", st "/d/f")] :: c.args.drop 3) }) (docFileTestA f g k)) :=
  docFileTest_wrong { df0 with globs := some (.obj 1) } [] (tell [.ok (dictV [(cs "__file__", .int 1)]), .ok (V.list [st "text", st "/d/f"]), .ok (st "f"), o 3, o 4]) (by decide +kernel)
/-- The package is looked at before the globals are copied. -/
theorem docFileTest_wrong3 : ¬DocFileTestLaw (fun f g k => if (dflt g.package .none).truth = true ∧ ¬(dflt g.moduleRelative (.bool true)).truth = true then raise packageX else docFileTestA f g k) :=
  docFileTest_wrong { df0 with globs := some (.obj 1), package := some (.obj 2), moduleRelative := some (.bool false) } [] w0 (by decide +kernel)
/-- The options are dropped. -/
theorem docFileTest_wrong4 : ¬DocFileTestLaw (fun f g _ => docFileTestA f g []) := docFileTest_wrong df0 [(cs "optionflags", .int 8)] dfW (by decide +kernel)
/-- The path is not relative to a module when nothing is said. -/
theorem docFileTest_wrong5 : ¬DocFileTestLaw (fun f g => docFileTestA f { g with moduleRelative := some (dflt g.moduleRelative (.bool false)) }) := docFileTest_wrong df0 [] dfW (by decide +kernel)
/-- The names of the keyword arguments are different. -/
def DocFileSuiteLaw (p : List V → Names → M V) : Prop := ∀ l (kw : Names), (kw.map (·.1)).Nodup → ∀ w s, DocFileSuiteAt l kw w s (p l kw w s)
theorem docFileSuite_wrong {p} (l) (kw : Names) (w) (h : (kw.map (·.1)).Nodup) (d : look csNs (p l kw w ab) ≠ look csNs (docFileSuite l kw w ab)) : ¬DocFileSuiteLaw p := fun L => off csNs ((docFileSuite_iff h).1 (L _ _ h w ab)) d
def fsW : World := tell [o 1, o 2, o 3, ok, o 4, ok]
/-- The module that calls is not looked for. -/
theorem docFileSuite_wrong1 : ¬DocFileSuiteLaw (fun l kw => docFileSuite l (kw ++ [(cs "module_relative", .bool false)])) := docFileSuite_wrong [st "a", st "b"] [] fsW (by decide) (by decide +kernel)
/-- The package that was given is dropped. -/
theorem docFileSuite_wrong2 : ¬DocFileSuiteLaw (fun l kw => docFileSuite l (kw.filter fun x => x.1 ≠ cs "package")) := docFileSuite_wrong [st "a"] [(cs "package", st "p")] fsW (by decide) (by decide +kernel)
/-- A file that is not there is passed over. -/
theorem docFileSuite_wrong3 : ¬DocFileSuiteLaw (fun l kw => tryX (docFileSuite l kw) ["OSError"] fun _ => return .obj 1) := docFileSuite_wrong [st "a"] [] (tell [o 1, o 2, .error (builtinX "OSError" [])]) (by decide) (by decide +kernel)
/-- The package is looked for although the paths are not relative. -/
theorem docFileSuite_wrong4 : ¬DocFileSuiteLaw (fun l kw => docFileSuite l (kw.filter fun x => x.1 ≠ cs "module_relative")) := docFileSuite_wrong [st "a"] [(cs "module_relative", .bool false)] fsW (by decide) (by decide +kernel)
def DocFileHere : Prop := FileIdLaw fileId ∧ FileReprLaw fileRepr ∧ FileFailureLaw fileFailure ∧ DocFileTestLaw docFileTestA ∧ DocFileSuiteLaw docFileSuite
theorem docFileHere : DocFileHere := ⟨fun _ _ => fileId_iff.2 rfl, fun _ _ => fileRepr_iff.2 rfl, fun _ _ _ => fileFailure_iff.2 rfl, fun _ _ _ _ h _ _ => by rw [docFileFilled_iff.1 h]; exact docFileTest_iff.2 rfl, fun _ _ h _ _ => (docFileSuite_iff h).2 rfl⟩
end PyLean.TextLibs.Pdb.Out.Dt
