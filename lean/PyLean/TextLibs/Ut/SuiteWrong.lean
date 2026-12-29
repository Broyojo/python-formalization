import PyLean.TextLibs.Ut.ResultWrong
import PyLean.TextLibs.Ut.SuiteRun

/-! The laws of Lib/unittest/suite.py, and wrong functions that do not have them -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

def suNs : List String := ["self._tests", "self._removed_tests", "self._cleanup", "self.description"]
def suS (tests : List V) (more : List (String × V) := []) : S := have_ (more ++ [("self._tests", named 0 tests), ("self._removed_tests", .int 0)])
/-- An answer for a call by its name and for an attribute by its name; None for others -/
def suW (l r : List (String × A)) : World := ⟨fun c s =>
  (if c.fn = cs "getattr" then (match c.args with | [_, .str n] => (r.find? fun x => cs x.1 = n).elim (.error AE) (·.2) | _ => ok) else (l.find? fun x => cs x.1 = c.fn).elim ok (·.2), s.attrs), fun _ _ => ([], none)⟩
def EG : X := builtinX "ExceptionGroup" ["BaseExceptionGroup"] (cs "g")

/-! ### The functions of the module -/
def CallIfExistsL (p : V × T → M V) : Prop := Obeys (fun a => CallIfExistsAt a.1 a.2) p
theorem callIfExists_law : CallIfExistsL fun a => callIfExists a.1 a.2 := obeys fun _ _ _ _ => callIfExists_iff
theorem callIfExists_wrong {p} (v w) (d : look suNs (p (v, cs "f") w ab) ≠ look suNs (callIfExists v (cs "f") w ab)) : ¬CallIfExistsL p := not_obeys (f := fun a : V × T => callIfExists a.1 a.2) (fun _ _ _ _ => callIfExists_iff) suNs _ w ab d
/-- An attribute that is not there is an error. -/
theorem callIfExists_wrong1 : ¬CallIfExistsL (fun a => do let f ← call "getattr" [a.1, .str a.2]; let _ ← callV f; return .none) := callIfExists_wrong (.obj 1) (tell [.error AE]) (by decide +kernel)
/-- An AttributeError of the function itself is passed over too. -/
theorem callIfExists_wrong2 : ¬CallIfExistsL (fun a => quiet (callIfExists a.1 a.2) "AttributeError") := callIfExists_wrong (.obj 1) (tell [o 2, .error AE]) (by decide +kernel)
/-- The answer of the function is given. -/
theorem callIfExists_wrong3 : ¬CallIfExistsL (fun a => do let f ← call "getattr" [a.1, .str a.2]; callV f) := callIfExists_wrong (.obj 1) (tell [o 2, o 3]) (by decide +kernel)
/-- An attribute that is None is passed over. -/
theorem callIfExists_wrong4 : ¬CallIfExistsL (fun a => do let f ← call "getattr" [a.1, .str a.2]; if f = .none then return .none else lost (callV f)) := callIfExists_wrong (.obj 1) w0 (by decide +kernel)
def IsNotSuiteL (p : V → M V) : Prop := Obeys IsNotSuiteAt p
theorem isNotSuite_law : IsNotSuiteL isNotSuite := obeys fun _ _ _ _ => isNotSuite_iff
theorem isNotSuite_wrong {p} (w) (d : look suNs (p (.obj 1) w ab) ≠ look suNs (isNotSuite (.obj 1) w ab)) : ¬IsNotSuiteL p := not_obeys (At := IsNotSuiteAt) (fun _ _ _ _ => isNotSuite_iff) suNs (.obj 1) w ab d
theorem isNotSuite_wrong1 : ¬IsNotSuiteL (fun t => do match ← tryE (call "iter" [t]) ["TypeError"] with | .inl _ => return .bool false | .inr _ => return .bool true) := isNotSuite_wrong w0 (by decide +kernel)
/-- Any Exception makes it a test. -/
theorem isNotSuite_wrong2 : ¬IsNotSuiteL (fun t => do match ← tryE (call "iter" [t]) ["Exception"] with | .inl _ => return .bool true | .inr _ => return .bool false) := isNotSuite_wrong (tell [VE]) (by decide +kernel)
/-- Nothing is asked. -/
theorem isNotSuite_wrong3 : ¬IsNotSuiteL (fun _ => return .bool true) := isNotSuite_wrong w0 (by decide +kernel)

/-! ### BaseTestSuite -/
def BaseInitL (p : Option V → M V) : Prop := Obeys BaseInitAt p
theorem baseInit_law : BaseInitL baseInit := obeys fun _ _ _ _ => baseInit_iff
theorem baseInit_wrong {p} (a w) (d : look suNs (p a w ab) ≠ look suNs (baseInit a w ab)) : ¬BaseInitL p := not_obeys (At := BaseInitAt) (fun _ _ _ _ => baseInit_iff) suNs a w ab d
/-- The tests that were given are the list itself, and are not looked at. -/
theorem baseInit_wrong1 : ¬BaseInitL (fun a => do set "self._tests" (dflt a .nil); set "self._removed_tests" (.int 0); return .none) := baseInit_wrong (some (.obj 1)) w0 (by decide +kernel)
/-- The tests are dropped. -/
theorem baseInit_wrong2 : ¬BaseInitL (fun _ => baseInit none) := baseInit_wrong (some (.obj 1)) w0 (by decide +kernel)
/-- Without tests nothing is called: a subclass with its own addTests is not told. -/
theorem baseInit_wrong3 : ¬BaseInitL (fun a => if a = none then do set "self._tests" (← newM 0 .nil); set "self._removed_tests" (.int 0); return .none else baseInit a) := baseInit_wrong none w0 (by decide +kernel)
def BaseReprL (p : T → M V) : Prop := Obeys BaseReprAt p
theorem baseRepr_law : BaseReprL baseRepr := obeys fun _ _ _ _ => baseRepr_iff
theorem baseRepr_wrong {p} (w) (d : look suNs (p C1 w (suS [])) ≠ look suNs (baseRepr C1 w (suS []))) : ¬BaseReprL p := not_obeys (At := BaseReprAt) (fun _ _ _ _ => baseRepr_iff) suNs C1 w (suS []) d
def reW : World := by_ [("util.strclass", .ok (st "m.C")), ("iter", .ok (V.list [st "a", .int 2])), ("repr", .ok (st "r"))]
/-- As a tuple -/
theorem baseRepr_wrong1 : ¬BaseReprL (fun c => do let n ← strM (← call "util.strclass" [.meth c]); let l ← textsOfM (← iterM me); return .str (cs "<" ++ (n ++ (cs " tests=(" ++ (List.intercalate (cs ", ") l ++ cs ")>"))))) := baseRepr_wrong reW (by decide +kernel)
/-- The texts of the members, not their repr -/
theorem baseRepr_wrong2 : ¬BaseReprL (fun c => do let _ ← baseRepr c; return st "<m.C tests=[a, 2]>") := baseRepr_wrong reW (by decide +kernel)
/-- The list of the object, not what the iteration gives -/
theorem baseRepr_wrong3 : ¬BaseReprL (fun c => do let n ← strM (← call "util.strclass" [.meth c]); let l ← textsOfM (← iterM (← sf c "_tests")); return .str (cs "<" ++ (n ++ (cs " tests=[" ++ (List.intercalate (cs ", ") l ++ cs "]>"))))) := baseRepr_wrong reW (by decide +kernel)
def BaseEqL (p : T × V → M V) : Prop := Obeys (fun a => BaseEqAt a.1 a.2) p
theorem baseEq_law : BaseEqL fun a => baseEq a.1 a.2 := obeys fun _ _ _ _ => baseEq_iff
theorem baseEq_wrong {p} (w) (d : look suNs (p (C1, .obj 1) w ab) ≠ look suNs (baseEq C1 (.obj 1) w ab)) : ¬BaseEqL p := not_obeys (f := fun a : T × V => baseEq a.1 a.2) (fun _ _ _ _ => baseEq_iff) suNs _ w ab d
/-- False for another class, so that the other side is not asked -/
theorem baseEq_wrong1 : ¬BaseEqL (fun a => do let r ← baseEq a.1 a.2; if r = notImplemented then return .bool false else return r) := baseEq_wrong (tell [no]) (by decide +kernel)
/-- Every other suite is equal. -/
theorem baseEq_wrong2 : ¬BaseEqL (fun a => do let r ← baseEq a.1 a.2; if r = .bool false then return .bool true else return r) := baseEq_wrong (tell [yes, .ok (V.list [.int 1, .int 2]), .ok (V.list [.int 2, .int 1])]) (by decide +kernel)
/-- A longer list with the same beginning is equal. -/
theorem baseEq_wrong3 : ¬BaseEqL (fun a => do if (← truthM (← call "isinstance" [a.2, .meth a.1])) = true then do let l ← iterM me; return .bool (← eqAll l (← iterM a.2)) else return notImplemented) := baseEq_wrong (tell [yes, .ok (V.list [.int 1]), .ok (V.list [.int 1, .int 2])]) (by decide +kernel)
/-- One object is asked whether it is equal to itself. -/
theorem baseEq_wrong4 : ¬BaseEqL (fun a => do let r ← baseEq a.1 a.2; let _ ← call "==" [.obj 5, .obj 5]; return r) := baseEq_wrong (tell [yes, .ok (V.list [.obj 5]), .ok (V.list [.obj 5])]) (by decide +kernel)
def BaseIterL (p : T → M V) : Prop := Obeys BaseIterAt p
theorem baseIter_law : BaseIterL baseIter := obeys fun _ _ _ _ => baseIter_iff
theorem baseIter_wrong {p} (w s) (d : look suNs (p C1 w s) ≠ look suNs (baseIter C1 w s)) : ¬BaseIterL p := not_obeys (At := BaseIterAt) (fun _ _ _ _ => baseIter_iff) suNs C1 w s d
/-- The list itself -/
theorem baseIter_wrong1 : ¬BaseIterL (fun c => do return ← sf c "_tests") := baseIter_wrong w0 (suS []) (by decide +kernel)
/-- Another list with the same members -/
theorem baseIter_wrong2 : ¬BaseIterL (fun c => do let l ← listU (← sf c "_tests"); call "iter" [← newM 0 (V.list l)]) := baseIter_wrong w0 (suS [.int 1]) (by decide +kernel)
theorem baseIter_wrong3 : ¬BaseIterL (fun c => quiet (baseIter c)) := baseIter_wrong w0 ab (by decide +kernel)
def CountTestsL (p : T → M V) : Prop := Obeys CountTestsAt p
theorem countTests_law : CountTestsL countTests := obeys fun _ _ _ _ => countTests_iff
theorem countTests_wrong {p} (w s) (d : look suNs (p C1 w s) ≠ look suNs (countTests C1 w s)) : ¬CountTestsL p := not_obeys (At := CountTestsAt) (fun _ _ _ _ => countTests_iff) suNs C1 w s d
/-- Two suites of three tests each -/
def ctW : World := by_ [("iter", .ok (V.list [.obj 1, .none, .obj 2])), ("bool", yes), ("getattr", o 5), ("()", .ok (.int 3))]
/-- The tests that were removed do not count. -/
theorem countTests_wrong1 : ¬CountTestsL (fun _ => do countAll' (← iterM me) (.int 0)) := countTests_wrong ctW (have_ [("self._removed_tests", .int 4)]) (by decide +kernel)
/-- Each member counts one. -/
theorem countTests_wrong2 : ¬CountTestsL (fun c => do let _ ← countTests c; return .int 2) := countTests_wrong ctW (suS []) (by decide +kernel)
/-- A place that was cleared is asked. -/
theorem countTests_wrong3 : ¬CountTestsL (fun c => do let n ← sf c "_removed_tests"; let l ← iterM me; if .none ∈ l then raise (noAttrOf .none "countTestCases") else countAll' l n) := countTests_wrong ctW (suS []) (by decide +kernel)
def AddTestL (p : T × V → M V) : Prop := Obeys (fun a => AddTestAt a.1 a.2) p
theorem addTest_law : AddTestL fun a => addTestS a.1 a.2 := obeys fun _ _ _ _ => addTestS_iff
theorem addTest_wrong {p} (w) (s := suS []) (d : look suNs (p (C1, .obj 1) w s) ≠ look suNs (addTestS C1 (.obj 1) w s)) : ¬AddTestL p := not_obeys (f := fun a : T × V => addTestS a.1 a.2) (fun _ _ _ _ => addTestS_iff) suNs _ w s d
/-- Anything is added. -/
theorem addTest_wrong1 : ¬AddTestL (fun a => do appendTo "self._tests" (noField a.1 "_tests") a.2; return .none) := addTest_wrong w0 (d := by decide +kernel)
/-- A class of tests is made to a test. -/
theorem addTest_wrong2 : ¬AddTestL (fun a => do let r ← tryE (addTestS a.1 a.2) ["TypeError"]; match r with | .inr v => return v | .inl _ => do appendTo "self._tests" (noField a.1 "_tests") (← callV a.2); return .none) := addTest_wrong (tell [yes, yes, yes]) (d := by decide +kernel)
/-- Every class is refused, also one that is no TestCase. -/
theorem addTest_wrong3 : ¬AddTestL (fun a => do if (← truthM (← call "callable" [a.2])) = true then do if (← truthM (← call "isinstance" [a.2, cls "type"])) = true then raise notInstanceX else do appendTo "self._tests" (noField a.1 "_tests") a.2; return .none else raise notInstanceX) := addTest_wrong (tell [yes, yes, no]) (d := by decide +kernel)
/-- The test is looked at, but the list is empty afterwards. -/
theorem addTest_wrong4 : ¬AddTestL (fun a => do let r ← addTestS a.1 a.2; setIn "self._tests" (V.list []); return r) := addTest_wrong (tell [yes, no]) (d := by decide +kernel)
/-- A tuple is made to a longer one. -/
theorem addTest_wrong5 : ¬AddTestL (fun a => do let r ← tryE (addTestS a.1 a.2) ["AttributeError"]; match r with | .inr v => return v | .inl _ => do set "self._tests" (V.list [a.2]); return .none) := addTest_wrong (tell [yes, no]) (have_ [("self._tests", .nil)]) (d := by decide +kernel)
/-- An object with an append of its own is not asked for it. -/
theorem addTest_wrong6 : ¬AddTestL (fun a => do let r ← addTestS a.1 a.2; set "self._tests" (V.list [a.2]); return r) := addTest_wrong (tell [yes, no, o 9]) (have_ [("self._tests", .obj 3)]) (d := by decide +kernel)
def AddTestsL (tests : V) (p : Nat → World → S → Option (R V)) : Prop := LoopFrom (AddTestsAt tests) .start p
theorem addTests_law : ∀ tests, AddTestsL tests fun n => loopM (addTestsStep tests) n .start := fun _ => loop_from addTests_iff _
theorem addTests_wrong {tests} {p : Nat → Ats → World → S → Option (R V)} (n w) (d : (seen suNs (p n .start w (suS []))).isSome = true ∧ (seen suNs (loopM (addTestsStep tests) n .start w (suS []))).isSome = true ∧ seen suNs (p n .start w (suS [])) ≠ seen suNs (loopM (addTestsStep tests) n .start w (suS []))) :
    ¬AddTestsL tests fun n => p n .start := loop_wrong addTests_iff suNs n .start w (suS []) d
/-- A program without steps of its own, as one that gives its answer in any number of them -/
def whole (m : M V) : Nat → Ats → World → S → Option (R V) := fun _ _ w s => some (m w s)
/-- An iterator that gives obj 7, obj 8 and then fails; addTest may fail too. -/
def nextW (ends : A) (add : A := ok) : World := ⟨fun c s => (if c.fn = cs "isinstance" then no else if c.fn = cs "iter" then o 5 else if c.fn = cs "self.addTest" then add else match s.log.length with | 2 => o 7 | 4 => o 8 | _ => ends, s.attrs), fun _ _ => ([], none)⟩
def stopIt : X := builtinX "StopIteration" []
/-- A text is taken letter by letter. -/
theorem addTests_wrong1 : ¬AddTestsL (st "ab") fun n => whole (do eachM (fun t => do let _ ← call "self.addTest" [t]; return ()) (← iterM (st "ab")); return .none) n .start := addTests_wrong 9 (tell [yes]) (by decide +kernel)
/-- The members go to the list without addTest. -/
theorem addTests_wrong2 : ¬AddTestsL (V.list [.int 1]) fun n => whole (do let _ ← call "isinstance" [V.list [.int 1], cls "str"]; setIn "self._tests" (V.list [.int 1]); return .none) n .start := addTests_wrong 9 (tell [no]) (by decide +kernel)
/-- A bad test is passed over. -/
theorem addTests_wrong3 : ¬AddTestsL (V.list [.int 1]) fun n => whole (do let _ ← call "isinstance" [V.list [.int 1], cls "str"]; let _ ← quiet (call "self.addTest" [.int 1]); return .none) n .start := addTests_wrong 9 (tell [no, .error TE]) (by decide +kernel)
/-- The iterator is read to its end before the first test is added: when it raises, no test is there. -/
theorem addTests_wrong4 : ¬AddTestsL (.obj 1) fun n => whole (do let _ ← call "isinstance" [.obj 1, cls "str"]; let i ← call "iter" [.obj 1]; let a ← call "next" [i]; let b ← call "next" [i]; let _ ← call "next" [i]; let _ ← call "self.addTest" [a]; let _ ← call "self.addTest" [b]; return .none) n .start := addTests_wrong 9 (nextW (.error RT)) (by decide +kernel)
/-- An exception of the iterator is its end. -/
theorem addTests_wrong5 : ¬AddTestsL (.obj 1) fun n => loopM (fun (c : Ats) => match c with | .start => addTestsStep (.obj 1) .start | .items l => addTestsStep (.obj 1) (.items l) | .iter it => do match ← tryE (call "next" [it]) ["Exception"] with | .inl _ => return .inr .none | .inr t => do let _ ← call "self.addTest" [t]; return .inl (.iter it)) n .start := addTests_wrong 9 (nextW (.error RT)) (by decide +kernel)
/-- A StopIteration of addTest is the end of the tests. -/
theorem addTests_wrong6 : ¬AddTestsL (.obj 1) fun n => loopM (fun (c : Ats) => match c with | .start => addTestsStep (.obj 1) .start | .items l => addTestsStep (.obj 1) (.items l) | .iter it => do match ← tryE (do let t ← call "next" [it]; call "self.addTest" [t]) ["StopIteration"] with | .inl _ => return .inr .none | .inr _ => return .inl (.iter it)) n .start := addTests_wrong 9 (nextW (.error stopIt) (.error stopIt)) (by decide +kernel)
def BaseRunL (p : V → M V) : Prop := Obeys BaseRunAt p
theorem baseRun_law : BaseRunL baseRun := obeys fun _ _ _ _ => baseRun_iff
theorem baseRun_wrong {p} (w) (d : look suNs (p (.obj 9) w ab) ≠ look suNs (baseRun (.obj 9) w ab)) : ¬BaseRunL p := not_obeys (At := BaseRunAt) (fun _ _ _ _ => baseRun_iff) suNs (.obj 9) w ab d
def brW (stop : A := no) : World := suW [("iter", .ok (V.list [.obj 1, .obj 2])), ("()", o 7)] [("shouldStop", stop), ("debug", o 6)]
/-- shouldStop is not looked at. -/
theorem baseRun_wrong1 : ¬BaseRunL (fun r => do let l ← iterM me; eachM (fun t => do let _ ← callV t [r]; return ()) l; return r) := baseRun_wrong (brW yes) (by decide +kernel)
/-- Always the first place is cleared. -/
theorem baseRun_wrong2 : ¬BaseRunL (fun r => altered (renamed "self._removeTestAtIndex" fun c => { c with args := [.int 0] }) (baseRun r)) := baseRun_wrong brW (by decide +kernel)
/-- The answer is None. -/
theorem baseRun_wrong3 : ¬BaseRunL (fun r => lost (baseRun r)) := baseRun_wrong brW (by decide +kernel)
/-- The tests are kept. -/
theorem baseRun_wrong4 : ¬BaseRunL (fun r => do let l ← iterM me; eachM (fun t => do let _ ← readP r "shouldStop"; let _ ← callV t [r]; return ()) l; return r) := baseRun_wrong brW (by decide +kernel)
def RemoveTestL (p : T × Int → M V) : Prop := Obeys (fun a => RemoveTestAt a.1 a.2) p
theorem removeTest_law : RemoveTestL fun a => removeTest a.1 a.2 := obeys fun _ _ _ _ => removeTest_iff
theorem removeTest_wrong {p} (i w s) (d : look suNs (p (C1, i) w s) ≠ look suNs (removeTest C1 i w s)) : ¬RemoveTestL p := not_obeys (f := fun a : T × Int => removeTest a.1 a.2) (fun _ _ _ _ => removeTest_iff) suNs _ w s d
def rtW : World := suW [("()", .ok (.int 3))] [("countTestCases", o 5)]
/-- The place is taken out, so that the others move. -/
theorem removeTest_wrong1 : ¬RemoveTestL (fun a => do let r ← removeTest a.1 a.2; setIn "self._tests" (V.list ((← listU (← sf a.1 "_tests")).eraseIdx a.2.toNat)); return r) := removeTest_wrong 0 rtW (suS [.obj 1, .obj 2]) (by decide +kernel)
/-- The number of the tests is lost. -/
theorem removeTest_wrong2 : ¬RemoveTestL (fun a => do clearAt a.1 a.2; return .none) := removeTest_wrong 0 rtW (suS [.obj 1, .obj 2]) (by decide +kernel)
/-- A place beyond the end is passed over. -/
theorem removeTest_wrong3 : ¬RemoveTestL (fun a => quiet (removeTest a.1 a.2) "LookupError") := removeTest_wrong 2 rtW (suS [.obj 1, .obj 2]) (by decide +kernel)
/-- A negative place is an error. -/
theorem removeTest_wrong4 : ¬RemoveTestL (fun a => if a.2 < 0 then raise (outOf "list") else removeTest a.1 a.2) := removeTest_wrong (-1) rtW (suS [.obj 1, .obj 2]) (by decide +kernel)
/-- A suite whose _tests are None is an error. -/
theorem removeTest_wrong5 : ¬RemoveTestL (fun a => do clearAt a.1 a.2; removeTest a.1 a.2) := removeTest_wrong 0 rtW (have_ [("self._tests", .none)]) (by decide +kernel)
def BaseCallL (p : List V × Names → M V) : Prop := Obeys (fun a => BaseCallAt a.1 a.2) p
theorem baseCall_law : BaseCallL fun a => baseCall a.1 a.2 := obeys fun _ _ _ _ => baseCall_iff
theorem baseCall_wrong {p} (w) (d : look suNs (p ([.int 1, .int 2], [(cs "k", .int 6)]) w ab) ≠ look suNs (baseCall [.int 1, .int 2] [(cs "k", .int 6)] w ab)) : ¬BaseCallL p := not_obeys (f := fun a : List V × Names => baseCall a.1 a.2) (fun _ _ _ _ => baseCall_iff) suNs _ w ab d
theorem baseCall_wrong1 : ¬BaseCallL (fun a => baseCall a.1 []) := baseCall_wrong w0 (by decide +kernel)
theorem baseCall_wrong2 : ¬BaseCallL (fun a => lost (baseCall a.1 a.2)) := baseCall_wrong (tell [o 1]) (by decide +kernel)
theorem baseCall_wrong3 : ¬BaseCallL (fun a => baseCall (a.1.take 1) a.2) := baseCall_wrong w0 (by decide +kernel)
def BaseDebugL (p : Unit → M V) : Prop := Obeys BaseDebugAt p
theorem baseDebug_law : BaseDebugL fun _ => baseDebug := obeys fun _ _ _ _ => baseDebug_iff
theorem baseDebug_wrong {p : Unit → M V} (w) (d : look suNs (p () w ab) ≠ look suNs (baseDebug w ab)) : ¬BaseDebugL p := not_obeys (At := BaseDebugAt) (f := fun _ => baseDebug) (fun _ _ _ _ => baseDebug_iff) suNs () w ab d
/-- Each test is called, not its debug. -/
theorem baseDebug_wrong1 : ¬BaseDebugL (fun _ => do eachM (fun t => do let _ ← callV t; return ()) (← iterM me); return .none) := baseDebug_wrong brW (by decide +kernel)
/-- An exception ends one test only. -/
theorem baseDebug_wrong2 : ¬BaseDebugL (fun _ => do eachM (fun t => do let _ ← quiet (meth t "debug"); return ()) (← iterM me); return .none) := baseDebug_wrong (suW [("iter", .ok (V.list [.obj 1, .obj 2]))] []) (by decide +kernel)
theorem baseDebug_wrong3 : ¬BaseDebugL (fun _ => do let l ← iterM me; eachM (fun t => do let _ ← meth t "debug"; return ()) l; return V.list l) := baseDebug_wrong brW (by decide +kernel)

/-! ### _ErrorHolder -/
def hoS : S := have_ [("self.description", st "d")]
def HolderInitL (p : V → M V) : Prop := Obeys HolderInitAt p
theorem holderInit_law : HolderInitL holderInit := obeys fun _ _ _ _ => holderInit_iff
theorem holderInit_wrong {p} (d : look suNs (p (.int 1) w0 ab) ≠ look suNs (holderInit (.int 1) w0 ab)) : ¬HolderInitL p := not_obeys (At := HolderInitAt) (fun _ _ _ _ => holderInit_iff) suNs (.int 1) w0 ab d
theorem holderInit_wrong1 : ¬HolderInitL (fun _ => return .none) := holderInit_wrong (by decide +kernel)
theorem holderInit_wrong2 : ¬HolderInitL (fun d => do set "self.description" (.str (← strM d)); return .none) := holderInit_wrong (by decide +kernel)
theorem holderInit_wrong3 : ¬HolderInitL (fun d => do set "self.description" d; return d) := holderInit_wrong (by decide +kernel)
def HolderIdL (p : T → M V) : Prop := Obeys HolderIdAt p
theorem holderId_law : HolderIdL holderId := obeys fun _ _ _ _ => holderId_iff
theorem holderId_wrong {p} (s) (d : look suNs (p C1 w0 s) ≠ look suNs (holderId C1 w0 s)) : ¬HolderIdL p := not_obeys (At := HolderIdAt) (fun _ _ _ _ => holderId_iff) suNs C1 w0 s d
theorem holderId_wrong1 : ¬HolderIdL (fun _ => return .none) := holderId_wrong hoS (by decide +kernel)
theorem holderId_wrong2 : ¬HolderIdL (fun c => quiet (holderId c)) := holderId_wrong ab (by decide +kernel)
theorem holderId_wrong3 : ¬HolderIdL (fun c => do return .str (← strM (← sf c "description"))) := holderId_wrong (have_ [("self.description", .int 1)]) (by decide +kernel)
/-- countTestCases: always 0 -/
def Zero0 : M V := return .int 0
theorem holderZero_law : GivesL (.int 0) Zero0 := fun _ _ => rfl
theorem holderZero_wrong1 : ¬GivesL (.int 0) (return .int 1) := fun h => absurd (congrArg (look suNs) (h w0 ab)) (by decide +kernel)
theorem holderZero_wrong2 : ¬GivesL (.int 0) nothing0 := fun h => absurd (congrArg (look suNs) (h w0 ab)) (by decide +kernel)
theorem holderZero_wrong3 : ¬GivesL (.int 0) (do let _ ← call "self.run"; return .int 0) := fun h => absurd (congrArg (look suNs) (h w0 ab)) (by decide +kernel)
def HolderReprL (p : T → M V) : Prop := Obeys HolderReprAt p
theorem holderRepr_law : HolderReprL holderRepr := obeys fun _ _ _ _ => holderRepr_iff
theorem holderRepr_wrong {p} (s) (d : look suNs (p C1 w0 s) ≠ look suNs (holderRepr C1 w0 s)) : ¬HolderReprL p := not_obeys (At := HolderReprAt) (fun _ _ _ _ => holderRepr_iff) suNs C1 w0 s d
/-- The text without quotes -/
theorem holderRepr_wrong1 : ¬HolderReprL (fun c => do return .str (cs "<ErrorHolder description=" ++ ((← strM (← sf c "description")) ++ cs ">"))) := holderRepr_wrong hoS (by decide +kernel)
theorem holderRepr_wrong2 : ¬HolderReprL (fun c => do return .str (cs "<ErrorHolder " ++ ((← reprM (← sf c "description")) ++ cs ">"))) := holderRepr_wrong hoS (by decide +kernel)
theorem holderRepr_wrong3 : ¬HolderReprL (fun c => do return .str (cs "<_ErrorHolder description=" ++ ((← reprM (← sf c "description")) ++ cs ">"))) := holderRepr_wrong hoS (by decide +kernel)
def HolderStrL (p : Unit → M V) : Prop := Obeys HolderStrAt p
theorem holderStr_law : HolderStrL fun _ => holderStr := obeys fun _ _ _ _ => holderStr_iff
theorem holderStr_wrong {p : Unit → M V} (w) (d : look suNs (p () w hoS) ≠ look suNs (holderStr w hoS)) : ¬HolderStrL p := not_obeys (At := HolderStrAt) (f := fun _ => holderStr) (fun _ _ _ _ => holderStr_iff) suNs () w hoS d
/-- The description, not what a subclass has as its id -/
theorem holderStr_wrong1 : ¬HolderStrL (fun _ => holderId C1) := holderStr_wrong w0 (by decide +kernel)
theorem holderStr_wrong2 : ¬HolderStrL (fun _ => lost holderStr) := holderStr_wrong (tell [o 1]) (by decide +kernel)
theorem holderStr_wrong3 : ¬HolderStrL (fun _ => quiet holderStr) := holderStr_wrong (tell [VE]) (by decide +kernel)
def HolderCallL (p : V → M V) : Prop := Obeys HolderCallAt p
theorem holderCall_law : HolderCallL holderCall := obeys fun _ _ _ _ => holderCall_iff
theorem holderCall_wrong {p} (w) (d : look suNs (p (.obj 1) w ab) ≠ look suNs (holderCall (.obj 1) w ab)) : ¬HolderCallL p := not_obeys (At := HolderCallAt) (fun _ _ _ _ => holderCall_iff) suNs (.obj 1) w ab d
theorem holderCall_wrong1 : ¬HolderCallL (fun _ => return .none) := holderCall_wrong w0 (by decide +kernel)
theorem holderCall_wrong2 : ¬HolderCallL (fun _ => call "self.run") := holderCall_wrong w0 (by decide +kernel)
theorem holderCall_wrong3 : ¬HolderCallL (fun r => lost (holderCall r)) := holderCall_wrong (tell [o 2]) (by decide +kernel)

/-! ### TestSuite.run, debug -/
def SuiteRunL (p : V × Option V → M V) : Prop := Obeys (fun a => SuiteRunAt a.1 a.2) p
theorem suiteRun_law : SuiteRunL fun a => suiteRun a.1 a.2 := obeys fun _ _ _ _ => suiteRun_iff
theorem suiteRun_wrong {p} (d w) (h : look suNs (p (.obj 9, d) w ab) ≠ look suNs (suiteRun (.obj 9) d w ab)) : ¬SuiteRunL p := not_obeys (f := fun a : V × Option V => suiteRun a.1 a.2) (fun _ _ _ _ => suiteRun_iff) suNs _ w ab h
def srW (failed entered : A) : World := suW [("iter", .ok (V.list [.obj 1])), ("()", o 7), ("_isnotsuite", yes)] [("shouldStop", no), ("debug", o 6), ("__class__", o 4), ("_classSetupFailed", failed), ("_moduleSetUpFailed", no), ("_testRunEntered", entered)]
/-- The default runs the tests with debug. -/
theorem suiteRun_wrong1 : ¬SuiteRunL (fun a => suiteRun a.1 (some (dflt a.2 (.bool true)))) := suiteRun_wrong none (srW no no) (by decide +kernel)
/-- A suite inside another ends the class too. -/
theorem suiteRun_wrong2 : ¬SuiteRunL (fun a => do let r ← suiteRun a.1 a.2; let _ ← call "self._tearDownPreviousClass" [.none, a.1]; return r) := suiteRun_wrong none (srW no yes) (by decide +kernel)
/-- A test runs although the setUpClass of its class failed. -/
theorem suiteRun_wrong3 : ¬SuiteRunL (fun a => do let r ← suiteRun a.1 a.2; let _ ← callV (.obj 1) [a.1]; return r) := suiteRun_wrong none (srW yes yes) (by decide +kernel)
/-- _testRunEntered stays True behind the run. -/
theorem suiteRun_wrong4 : ¬SuiteRunL (fun a => altered (renamed "setattr" fun c => if c.args = [.obj 9, st "_testRunEntered", .bool false] then { c with args := [.obj 9, st "_testRunEntered", .bool true] } else c) (suiteRun a.1 a.2)) := suiteRun_wrong none (srW no no) (by decide +kernel)
/-- The answer is None. -/
theorem suiteRun_wrong5 : ¬SuiteRunL (fun a => lost (suiteRun a.1 a.2)) := suiteRun_wrong none (srW no no) (by decide +kernel)
def SuiteDebugL (p : Unit → M V) : Prop := Obeys SuiteDebugAt p
theorem suiteDebug_law : SuiteDebugL fun _ => suiteDebug := obeys fun _ _ _ _ => suiteDebug_iff
theorem suiteDebug_wrong {p : Unit → M V} (w) (d : look suNs (p () w ab) ≠ look suNs (suiteDebug w ab)) : ¬SuiteDebugL p := not_obeys (At := SuiteDebugAt) (f := fun _ => suiteDebug) (fun _ _ _ _ => suiteDebug_iff) suNs () w ab d
/-- Without the True -/
theorem suiteDebug_wrong1 : ¬SuiteDebugL (fun _ => do let d ← call "_DebugResult"; let _ ← call "self.run" [d]; return .none) := suiteDebug_wrong w0 (by decide +kernel)
/-- With an ordinary result -/
theorem suiteDebug_wrong2 : ¬SuiteDebugL (fun _ => do let d ← call "TestResult"; let _ ← call "self.run" [d, .bool true]; return .none) := suiteDebug_wrong w0 (by decide +kernel)
/-- The result is given. -/
theorem suiteDebug_wrong3 : ¬SuiteDebugL (fun _ => do let d ← call "_DebugResult"; call "self.run" [d, .bool true]) := suiteDebug_wrong (tell [o 1, o 1]) (by decide +kernel)

/-! ### The fixtures -/
abbrev TR := V × V
def ClassSetUpL (p : TR → M V) : Prop := Obeys (fun a => HandleClassSetUpAt a.1 a.2) p
theorem classSetUp_law : ClassSetUpL fun a => handleClassSetUp a.1 a.2 := obeys fun _ _ _ _ => handleClassSetUp_iff
theorem classSetUp_wrong {p} (w) (d : look suNs (p (.obj 1, .obj 9) w ab) ≠ look suNs (handleClassSetUp (.obj 1) (.obj 9) w ab)) : ¬ClassSetUpL p := not_obeys (f := fun a : TR => handleClassSetUp a.1 a.2) (fun _ _ _ _ => handleClassSetUp_iff) suNs _ w ab d
def info1 : V := V.list [cls "ValueError", excObj RT, .none]
/-- setUpClass gives r; the class is not that from before. -/
def csW (r : A) (debug : A := no) (same : A := no) (skip : A := no) : World := suW [("()", r), ("isinstance", debug), ("==", same), ("util.strclass", .ok (st "m.C"))]
  [("_previousTestClass", .ok .none), ("__class__", o 4), ("_moduleSetUpFailed", no), ("__unittest_skip__", skip), ("setUpClass", o 5), ("doClassCleanups", o 6), ("tearDown_exceptions", .ok (V.list [info1]))]
/-- setUpClass runs again for each test. -/
theorem classSetUp_wrong1 : ¬ClassSetUpL (fun a => altered (renamed "==" fun c => { c with fn := cs "!=" }) (handleClassSetUp a.1 a.2)) := classSetUp_wrong (csW ok no yes) (by decide +kernel)
/-- An exception of setUpClass goes on. -/
theorem classSetUp_wrong2 : ¬ClassSetUpL (fun a => do let c ← classOf a.1; let _ ← getOr a.2 "_previousTestClass" .none; withOutput a.2 (do let _ ← callV (← getK c "setUpClass" .none); return .none)) := classSetUp_wrong (csW VE) (by decide +kernel)
/-- Under _DebugResult it is told as well. -/
theorem classSetUp_wrong3 : ¬ClassSetUpL (fun a => altered (renamed "isinstance" fun c => { c with fn := cs "None" }) (handleClassSetUp a.1 a.2)) := classSetUp_wrong (csW VE yes) (by decide +kernel)
/-- A class that is skipped is set up. -/
theorem classSetUp_wrong4 : ¬ClassSetUpL (fun a => altered (renamed "getattr" fun c => if c.args = [.obj 4, st "__unittest_skip__"] then { c with fn := cs "None" } else c) (handleClassSetUp a.1 a.2)) := classSetUp_wrong (csW ok no no yes) (by decide +kernel)
/-- The output is not given back. -/
theorem classSetUp_wrong5 : ¬ClassSetUpL (fun a => altered (renamed "_call_if_exists" fun c => { c with args := [.obj 9, st "_setupStdout"] }) (handleClassSetUp a.1 a.2)) := classSetUp_wrong (csW ok) (by decide +kernel)
def TearPreviousL (p : TR → M V) : Prop := Obeys (fun a => TearDownPreviousAt a.1 a.2) p
theorem tearPrevious_law : TearPreviousL fun a => tearDownPrevious a.1 a.2 := obeys fun _ _ _ _ => tearDownPrevious_iff
theorem tearPrevious_wrong {p} (w) (d : look suNs (p (.none, .obj 9) w ab) ≠ look suNs (tearDownPrevious .none (.obj 9) w ab)) : ¬TearPreviousL p := not_obeys (f := fun a : TR => tearDownPrevious a.1 a.2) (fun _ _ _ _ => tearDownPrevious_iff) suNs _ w ab d
def tpW (r : A) (failed : A := no) (debug : A := no) : World := suW [("()", r), ("isinstance", debug), ("==", no), ("util.strclass", .ok (st "m.C"))]
  [("_previousTestClass", o 4), ("_moduleSetUpFailed", no), ("_classSetupFailed", failed), ("__unittest_skip__", no), ("tearDownClass", o 5), ("doClassCleanups", o 6), ("tearDown_exceptions", .ok (V.list [info1]))]
/-- None as a test: nothing is torn down. -/
theorem tearPrevious_wrong1 : ¬TearPreviousL (fun a => if a.1 = .none then return .none else tearDownPrevious a.1 a.2) := tearPrevious_wrong (tpW ok) (by decide +kernel)
/-- tearDownClass runs also when setUpClass failed. -/
theorem tearPrevious_wrong2 : ¬TearPreviousL (fun a => altered (renamed "getattr" fun c => if c.args = [.obj 4, st "_classSetupFailed"] then { c with fn := cs "None" } else c) (tearDownPrevious a.1 a.2)) := tearPrevious_wrong (tpW ok yes) (by decide +kernel)
/-- The exceptions of the cleanups are told without `info`. -/
theorem tearPrevious_wrong3 : ¬TearPreviousL (fun a => altered (renamed "self._createClassOrModuleLevelException" fun c => { c with kw := [] }) (tearDownPrevious a.1 a.2)) := tearPrevious_wrong (tpW ok) (by decide +kernel)
/-- They are told as those of setUpClass. -/
theorem tearPrevious_wrong4 : ¬TearPreviousL (fun a => altered (renamed "self._createClassOrModuleLevelException" fun c => { c with args := c.args.map fun v => if v = st "tearDownClass" then st "setUpClass" else v }) (tearDownPrevious a.1 a.2)) := tearPrevious_wrong (tpW ok) (by decide +kernel)
/-- An exception of tearDownClass goes on. -/
theorem tearPrevious_wrong5 : ¬TearPreviousL (fun a => do let prev ← getOr a.2 "_previousTestClass" .none; withOutput a.2 (do let _ ← callV (← getK prev "tearDownClass" .none); return .none)) := tearPrevious_wrong (tpW VE) (by decide +kernel)
def PreviousModuleL (p : V → M V) : Prop := Obeys PreviousModuleAt p
theorem previousModule_law : PreviousModuleL previousModule := obeys fun _ _ _ _ => previousModule_iff
theorem previousModule_wrong {p} (w) (d : look suNs (p (.obj 9) w ab) ≠ look suNs (previousModule (.obj 9) w ab)) : ¬PreviousModuleL p := not_obeys (At := PreviousModuleAt) (fun _ _ _ _ => previousModule_iff) suNs (.obj 9) w ab d
/-- A result without the attribute is an error. -/
theorem previousModule_wrong1 : ¬PreviousModuleL (fun r => do let p ← readP r "_previousTestClass"; if p = .none then return .none else moduleOf p) := previousModule_wrong (suW [] []) (by decide +kernel)
/-- The class, not its module -/
theorem previousModule_wrong2 : ¬PreviousModuleL (fun r => getOr r "_previousTestClass" .none) := previousModule_wrong (suW [] [("_previousTestClass", o 4), ("__module__", .ok (st "m"))]) (by decide +kernel)
/-- A class without __module__ has None. -/
theorem previousModule_wrong3 : ¬PreviousModuleL (fun r => quiet (previousModule r) "AttributeError") := previousModule_wrong (suW [] [("_previousTestClass", o 4)]) (by decide +kernel)
def ModuleFixtureL (p : TR → M V) : Prop := Obeys (fun a => HandleModuleFixtureAt a.1 a.2) p
theorem moduleFixture_law : ModuleFixtureL fun a => handleModuleFixture a.1 a.2 := obeys fun _ _ _ _ => handleModuleFixture_iff
theorem moduleFixture_wrong {p} (w) (d : look suNs (p (.obj 1, .obj 9) w ab) ≠ look suNs (handleModuleFixture (.obj 1) (.obj 9) w ab)) : ¬ModuleFixtureL p := not_obeys (f := fun a : TR => handleModuleFixture a.1 a.2) (fun _ _ _ _ => handleModuleFixture_iff) suNs _ w ab d
def mfW (prev : String) (r cleanups : A) (failed : A := yes) (module : A := o 3) : World := suW [("()", r), ("isinstance", no), ("self._get_previous_module", .ok (st prev)), ("sys.modules.__getitem__", module), ("case.doModuleCleanups", cleanups)]
  [("__class__", o 4), ("__module__", .ok (st "m")), ("_moduleSetUpFailed", failed), ("setUpModule", o 5), ("tearDownModule", o 6), ("exceptions", .ok (V.list [excObj RT, excObj AE]))]
/-- The module from before is torn down also when it is the same one. -/
theorem moduleFixture_wrong1 : ¬ModuleFixtureL (fun a => do let r ← handleModuleFixture a.1 a.2; let _ ← call "self._handleModuleTearDown" [a.2]; return r) := moduleFixture_wrong (mfW "m" ok ok) (by decide +kernel)
/-- The module is looked for outside the try statement: one that is not in sys.modules is an error. -/
theorem moduleFixture_wrong2 : ¬ModuleFixtureL (fun a => do let _ ← call "sys.modules.__getitem__" [st "m"]; handleModuleFixture a.1 a.2) := moduleFixture_wrong (mfW "n" ok ok yes (.error (builtinX "KeyError" ["LookupError"] (cs "m")))) (by decide +kernel)
/-- The cleanups run also when setUpModule went well. -/
theorem moduleFixture_wrong3 : ¬ModuleFixtureL (fun a => do let r ← handleModuleFixture a.1 a.2; let _ ← call "case.doModuleCleanups"; return r) := moduleFixture_wrong (mfW "n" ok ok no) (by decide +kernel)
/-- A group is told as one exception. -/
theorem moduleFixture_wrong4 : ¬ModuleFixtureL (fun a => altered (renamed "getattr" fun c => if c.args = [excObj EG, st "exceptions"] then { c with fn := cs "None" } else c) (handleModuleFixture a.1 a.2)) := moduleFixture_wrong (mfW "n" VE (.error EG)) (by decide +kernel)
def ModuleTearDownL (p : V → M V) : Prop := Obeys HandleModuleTearDownAt p
theorem moduleTearDown_law : ModuleTearDownL handleModuleTearDown := obeys fun _ _ _ _ => handleModuleTearDown_iff
theorem moduleTearDown_wrong {p} (w) (d : look suNs (p (.obj 9) w ab) ≠ look suNs (handleModuleTearDown (.obj 9) w ab)) : ¬ModuleTearDownL p := not_obeys (At := HandleModuleTearDownAt) (fun _ _ _ _ => handleModuleTearDown_iff) suNs (.obj 9) w ab d
/-- tearDownModule runs also when setUpModule failed. -/
theorem moduleTearDown_wrong1 : ¬ModuleTearDownL (fun r => altered (renamed "getattr" fun c => if c.args = [.obj 9, st "_moduleSetUpFailed"] then { c with fn := cs "None" } else c) (handleModuleTearDown r)) := moduleTearDown_wrong (mfW "m" ok ok) (by decide +kernel)
/-- After an exception of tearDownModule the cleanups are left out. -/
theorem moduleTearDown_wrong2 : ¬ModuleTearDownL (fun r => altered (renamed "case.doModuleCleanups" fun c => { c with fn := cs "None" }) (handleModuleTearDown r)) := moduleTearDown_wrong (mfW "m" VE ok no) (by decide +kernel)
/-- Only the first exception of a group is told. -/
theorem moduleTearDown_wrong3 : ¬ModuleTearDownL (fun r => altered (renamed "self._createClassOrModuleLevelException" fun c => { c with args := c.args.map fun v => if v = excObj AE then excObj RT else v }) (handleModuleTearDown r)) := moduleTearDown_wrong (mfW "m" ok (.error EG) no) (by decide +kernel)
/-- A KeyboardInterrupt of the cleanups is told as an error. -/
theorem moduleTearDown_wrong4 : ¬ModuleTearDownL (fun r => quiet (handleModuleTearDown r) "BaseException") := moduleTearDown_wrong (mfW "m" ok (.error KI) no) (by decide +kernel)

/-! ### How an exception is told -/
abbrev CrArgs := (V × V × V × V) × Option V
def CreateLevelL (p : CrArgs → M V) : Prop := Obeys (fun a => CreateLevelAt a.1.1 a.1.2.1 a.1.2.2.1 a.1.2.2.2 a.2) p
theorem createLevel_law : CreateLevelL fun a => createLevel a.1.1 a.1.2.1 a.1.2.2.1 a.1.2.2.2 a.2 := obeys fun _ _ _ _ => createLevel_iff
theorem createLevel_wrong {p} (i w) (d : look suNs (p ((.obj 9, .obj 2, st "setUpClass", st "m.C"), i) w ab) ≠ look suNs (createLevel (.obj 9) (.obj 2) (st "setUpClass") (st "m.C") i w ab)) : ¬CreateLevelL p := not_obeys (f := fun a : CrArgs => createLevel a.1.1 a.1.2.1 a.1.2.2.1 a.1.2.2.2 a.2) (fun _ _ _ _ => createLevel_iff) suNs _ w ab d
/-- `info` is dropped. -/
theorem createLevel_wrong1 : ¬CreateLevelL (fun a => createLevel a.1.1 a.1.2.1 a.1.2.2.1 a.1.2.2.2 none) := createLevel_wrong (some (.obj 5)) w0 (by decide +kernel)
/-- `m.C (setUpClass)` -/
theorem createLevel_wrong2 : ¬CreateLevelL (fun a => createLevel a.1.1 a.1.2.1 a.1.2.2.2 a.1.2.2.1 a.2) := createLevel_wrong none w0 (by decide +kernel)
/-- `setUpClass m.C` -/
theorem createLevel_wrong3 : ¬CreateLevelL (fun a => do let m ← shown a.1.2.2.1; let p ← shown a.1.2.2.2; let _ ← call "self._addClassOrModuleLevelException" [a.1.1, a.1.2.1, .str (m ++ (cs " " ++ p)), dflt a.2 .none]; return .none) := createLevel_wrong none w0 (by decide +kernel)
abbrev AlArgs := (V × X × V) × Option V
def AddLevelL (p : AlArgs → M V) : Prop := Obeys (fun a => AddLevelAt a.1.1 a.1.2.1 a.1.2.2 a.2) p
theorem addLevel_law : AddLevelL fun a => addLevel a.1.1 a.1.2.1 a.1.2.2 a.2 := obeys fun _ _ _ _ => addLevel_iff
theorem addLevel_wrong {p} (i w) (d : look suNs (p ((.obj 9, SK, st "n"), i) w ab) ≠ look suNs (addLevel (.obj 9) SK (st "n") i w ab)) : ¬AddLevelL p := not_obeys (f := fun a : AlArgs => addLevel a.1.1 a.1.2.1 a.1.2.2 a.2) (fun _ _ _ _ => addLevel_iff) suNs _ w ab d
def alW (skip : A) : World := suW [("_ErrorHolder", o 3), ("isinstance", skip)] [("addSkip", o 5), ("addError", o 6)]
/-- A SkipTest is an error. -/
theorem addLevel_wrong1 : ¬AddLevelL (fun a => do let h ← call "_ErrorHolder" [a.1.2.2]; let _ ← meth a.1.1 "addError" [h, excInfo a.1.2.1]; return .none) := addLevel_wrong none (alW yes) (by decide +kernel)
/-- `info` is dropped. -/
theorem addLevel_wrong2 : ¬AddLevelL (fun a => addLevel a.1.1 a.1.2.1 a.1.2.2 none) := addLevel_wrong (some (.obj 7)) (suW [("_ErrorHolder", o 3), ("isinstance", no), ("bool", yes)] [("addSkip", o 5), ("addError", o 6)]) (by decide +kernel)
/-- A result without addSkip is an error. -/
theorem addLevel_wrong3 : ¬AddLevelL (fun a => do let _ ← readP a.1.1 "addSkip"; addLevel a.1.1 a.1.2.1 a.1.2.2 a.2) := addLevel_wrong none (suW [("_ErrorHolder", o 3)] [("addError", o 6)]) (by decide +kernel)
/-- An empty info is given on. -/
theorem addLevel_wrong4 : ¬AddLevelL (fun a => do match a.2 with | some .nil => do let h ← call "_ErrorHolder" [a.1.2.2]; let _ ← meth a.1.1 "addError" [h, .nil]; return .none | _ => addLevel a.1.1 a.1.2.1 a.1.2.2 a.2) := addLevel_wrong (some .nil) (suW [("_ErrorHolder", o 3)] [("addError", o 6)]) (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Ut
