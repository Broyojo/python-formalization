import PyLean.TextLibs.Ut.SuiteWrong
import PyLean.TextLibs.Ut.LoaderName

/-! The laws of the first part of Lib/unittest/loader.py, and wrong functions that do not have them -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

def loNs : List String := ["self.errors", "self._loading_packages", "self._exception", "self._testMethodName", "self.suiteClass"]
def loS (more : List (String × V) := []) : S := have_ (more ++ [("self.errors", named 0 [])])
def IE : X := builtinX "ImportError" [] (cs "no")
def fmtW : World := by_ [("traceback.format_exc", .ok (st "tb")), ("_FailedTest", o 3), ("()", o 4), ("case.skip", o 5), ("type", o 6)]

/-! ### Tests that stand for what failed -/
abbrev V3 := V × V × V
def MkImportL (p : V3 → M V) : Prop := Obeys (fun a w s y => MkImport a.1 a.2.1 a.2.2 w s y (Pair y)) p
theorem mkImport_iffs : ∀ (a : V3) w s y, MkImport a.1 a.2.1 a.2.2 w s y (Pair y) ↔ y = paired (mkImport a.1 a.2.1 a.2.2) w s := fun _ _ _ _ => mkImport_iff fun _ _ => Iff.rfl
theorem mkImport_law : MkImportL fun a => paired (mkImport a.1 a.2.1 a.2.2) := obeys mkImport_iffs
theorem mkImport_wrong {p : V3 → M V} (d : look loNs (p (st "a", .obj 1, excObj IE) fmtW ab) ≠ look loNs (paired (mkImport (st "a") (.obj 1) (excObj IE)) fmtW ab)) : ¬MkImportL p := not_obeys (f := fun a : V3 => paired (mkImport a.1 a.2.1 a.2.2)) mkImport_iffs loNs _ fmtW ab d
/-- Without the traceback -/
theorem mkImport_wrong1 : ¬MkImportL (fun a => do let n ← strM a.1; let t := cs "Failed to import test module: " ++ n; paired (mkTest a.1 (excObj (importX t)) a.2.1 (.str t))) := mkImport_wrong (by decide +kernel)
/-- The exception itself, not an ImportError with the text -/
theorem mkImport_wrong2 : ¬MkImportL (fun a => do let n ← strM a.1; let f ← strM (← call "traceback.format_exc" [a.2.2]); paired (mkTest a.1 a.2.2 a.2.1 (.str (cs "Failed to import test module: " ++ (n ++ (cs "\n" ++ f)))))) := mkImport_wrong (by decide +kernel)
/-- Another exception is reported than the one that is handled. -/
theorem mkImport_wrong3 : ¬MkImportL (fun a => paired (mkImport a.1 a.2.1 .none)) := mkImport_wrong (by decide +kernel)
abbrev V4 := V × V × V × V
def MkLoadL (p : V4 → M V) : Prop := Obeys (fun a w s y => MkLoad a.1 a.2.1 a.2.2.1 a.2.2.2 w s y (Pair y)) p
theorem mkLoad_iffs : ∀ (a : V4) w s y, MkLoad a.1 a.2.1 a.2.2.1 a.2.2.2 w s y (Pair y) ↔ y = paired (mkLoad a.1 a.2.1 a.2.2.1 a.2.2.2) w s := fun _ _ _ _ => mkLoad_iff fun _ _ => Iff.rfl
theorem mkLoad_law : MkLoadL fun a => paired (mkLoad a.1 a.2.1 a.2.2.1 a.2.2.2) := obeys mkLoad_iffs
theorem mkLoad_wrong {p : V4 → M V} (d : look loNs (p (st "a", excObj RT, .obj 1, excObj RT) fmtW ab) ≠ look loNs (paired (mkLoad (st "a") (excObj RT) (.obj 1) (excObj RT)) fmtW ab)) : ¬MkLoadL p := not_obeys (f := fun a : V4 => paired (mkLoad a.1 a.2.1 a.2.2.1 a.2.2.2)) mkLoad_iffs loNs _ fmtW ab d
/-- The text of a failed import -/
theorem mkLoad_wrong1 : ¬MkLoadL (fun a => paired (mkImport a.1 a.2.2.1 a.2.2.2)) := mkLoad_wrong (by decide +kernel)
/-- The test is called load_tests, not as the module. -/
theorem mkLoad_wrong2 : ¬MkLoadL (fun a => paired (mkLoad (st "load_tests") a.2.1 a.2.2.1 a.2.2.2)) := mkLoad_wrong (by decide +kernel)
/-- The exception is dropped. -/
theorem mkLoad_wrong3 : ¬MkLoadL (fun a => paired (mkLoad a.1 .none a.2.2.1 a.2.2.2)) := mkLoad_wrong (by decide +kernel)
def MkTestL (p : V4 → M V) : Prop := Obeys (fun a w s y => MkTest a.1 a.2.1 a.2.2.1 a.2.2.2 w s y (Pair y)) p
theorem mkTest_iffs : ∀ (a : V4) w s y, MkTest a.1 a.2.1 a.2.2.1 a.2.2.2 w s y (Pair y) ↔ y = paired (mkTest a.1 a.2.1 a.2.2.1 a.2.2.2) w s := fun _ _ _ _ => mkTest_iff fun _ _ => Iff.rfl
theorem mkTest_law : MkTestL fun a => paired (mkTest a.1 a.2.1 a.2.2.1 a.2.2.2) := obeys mkTest_iffs
theorem mkTest_wrong {p : V4 → M V} (d : look loNs (p (st "a", excObj RT, .obj 1, st "m") fmtW ab) ≠ look loNs (paired (mkTest (st "a") (excObj RT) (.obj 1) (st "m")) fmtW ab)) : ¬MkTestL p := not_obeys (f := fun a : V4 => paired (mkTest a.1 a.2.1 a.2.2.1 a.2.2.2)) mkTest_iffs loNs _ fmtW ab d
/-- The suite alone -/
theorem mkTest_wrong1 : ¬MkTestL (fun a => do return (← mkTest a.1 a.2.1 a.2.2.1 a.2.2.2).1) := mkTest_wrong (by decide +kernel)
/-- The test, not in a suite -/
theorem mkTest_wrong2 : ¬MkTestL (fun a => do return V.list [← call "_FailedTest" [a.1, a.2.1], a.2.2.2]) := mkTest_wrong (by decide +kernel)
/-- The suite is made of the test, not of a tuple with it. -/
theorem mkTest_wrong3 : ¬MkTestL (fun a => do let t ← call "_FailedTest" [a.1, a.2.1]; return V.list [← callV a.2.2.1 [t], a.2.2.2]) := mkTest_wrong (by decide +kernel)
def MkSkippedL (p : V3 → M V) : Prop := Obeys (fun a => MkSkippedAt a.1 a.2.1 a.2.2) p
theorem mkSkipped_law : MkSkippedL fun a => mkSkipped a.1 a.2.1 a.2.2 := obeys fun _ _ _ _ => mkSkipped_iff
theorem mkSkipped_wrong {p : V3 → M V} (d : look loNs (p (st "a", .int 7, .obj 1) fmtW ab) ≠ look loNs (mkSkipped (st "a") (.int 7) (.obj 1) fmtW ab)) : ¬MkSkippedL p := not_obeys (f := fun a : V3 => mkSkipped a.1 a.2.1 a.2.2) (fun _ _ _ _ => mkSkipped_iff) loNs _ fmtW ab d
/-- The exception, not its text, is the reason. -/
theorem mkSkipped_wrong1 : ¬MkSkippedL (fun a => altered (renamed "case.skip" fun c => { c with args := [a.2.1] }) (mkSkipped a.1 a.2.1 a.2.2)) := mkSkipped_wrong (by decide +kernel)
/-- The reason is dropped. -/
theorem mkSkipped_wrong2 : ¬MkSkippedL (fun a => mkSkipped a.1 (st "") a.2.2) := mkSkipped_wrong (by decide +kernel)
/-- The method has always one name. -/
theorem mkSkipped_wrong3 : ¬MkSkippedL (fun a => mkSkipped (st "testSkipped") a.2.1 a.2.2) := mkSkipped_wrong (by decide +kernel)
/-- With the text beside the suite, as the other three give it -/
theorem mkSkipped_wrong4 : ¬MkSkippedL (fun a => do let r ← mkSkipped a.1 a.2.1 a.2.2; return V.list [r, .str []]) := mkSkipped_wrong (by decide +kernel)
def SplitExtL (p : V → M V) : Prop := Obeys SplitExtAt p
theorem splitExt_law : SplitExtL splitExt := obeys fun _ _ _ _ => splitExt_iff
theorem splitExt_wrong {p} (w) (d : look loNs (p (st "a.py") w ab) ≠ look loNs (splitExt (st "a.py") w ab)) : ¬SplitExtL p := not_obeys (At := SplitExtAt) (fun _ _ _ _ => splitExt_iff) loNs (st "a.py") w ab d
theorem splitExt_wrong1 : ¬SplitExtL (fun p => call "os.path.splitext" [p]) := splitExt_wrong (tell [.ok (V.list [st "a", st ".py"])]) (by decide +kernel)
theorem splitExt_wrong2 : ¬SplitExtL (fun p => do let _ ← call "os.path.splitext" [p]; return st ".py") := splitExt_wrong (tell [.ok (V.list [st "a", st ".py"])]) (by decide +kernel)
theorem splitExt_wrong3 : ¬SplitExtL (fun p => quiet (splitExt p)) := splitExt_wrong (tell [.error TE]) (by decide +kernel)

/-! ### _FailedTest -/
def FailedInitL (p : V × V → M V) : Prop := Obeys (fun a => FailedInitAt a.1 a.2) p
theorem failedInit_law : FailedInitL fun a => failedInit a.1 a.2 := obeys fun _ _ _ _ => failedInit_iff
theorem failedInit_wrong {p : V × V → M V} (d : look loNs (p (st "a", .obj 1) w0 ab) ≠ look loNs (failedInit (st "a") (.obj 1) w0 ab)) : ¬FailedInitL p := not_obeys (f := fun a : V × V => failedInit a.1 a.2) (fun _ _ _ _ => failedInit_iff) loNs _ w0 ab d
theorem failedInit_wrong1 : ¬FailedInitL (fun a => do let _ ← call "super().__init__" [a.1]; return .none) := failedInit_wrong (by decide +kernel)
theorem failedInit_wrong2 : ¬FailedInitL (fun a => do set "self._exception" a.2; let _ ← call "super().__init__"; return .none) := failedInit_wrong (by decide +kernel)
theorem failedInit_wrong3 : ¬FailedInitL (fun a => failedInit a.2 a.1) := failedInit_wrong (by decide +kernel)
def FailedAttrL (p : V → M V) : Prop := Obeys (fun n w s y => FailedAttr n w s y fun v s => y = (.ok v, s)) p
theorem failedAttr_iffs : ∀ (n : V) w s y, (FailedAttr n w s y fun v s => y = (.ok v, s)) ↔ y = failedAttr n w s := fun _ _ _ _ => by rw [failedAttr_iff (k := fun v s => (.ok v, s)) fun _ _ => Iff.rfl, then_pure]
theorem failedAttr_law : FailedAttrL failedAttr := obeys failedAttr_iffs
theorem failedAttr_wrong {p} (n s) (d : look loNs (p n w0 s) ≠ look loNs (failedAttr n w0 s)) : ¬FailedAttrL p := not_obeys failedAttr_iffs loNs n w0 s d
/-- Each name has the function that fails. -/
theorem failedAttr_wrong1 : ¬FailedAttrL (fun _ => return cls "testFailure") := failedAttr_wrong (st "b") (have_ [("self._testMethodName", st "a")]) (by decide +kernel)
/-- The test fails as soon as the name is read. -/
theorem failedAttr_wrong2 : ¬FailedAttrL (fun n => do let _ ← failedAttr n; testFailure) := failedAttr_wrong (st "a") (have_ [("self._testMethodName", st "a"), ("self._exception", excObj RT)]) (by decide +kernel)
/-- None for another name -/
theorem failedAttr_wrong3 : ¬FailedAttrL (fun n => quiet (failedAttr n)) := failedAttr_wrong (st "b") (have_ [("self._testMethodName", st "a")]) (by decide +kernel)
def TestFailureL (p : Unit → M V) : Prop := Obeys (fun _ => TestFailureAt) p
theorem testFailure_law : TestFailureL fun _ => testFailure := obeys fun _ _ _ _ => testFailure_iff
theorem testFailure_wrong {p : Unit → M V} (d : look loNs (p () w0 (have_ [("self._exception", excObj RT)])) ≠ look loNs (testFailure w0 (have_ [("self._exception", excObj RT)]))) : ¬TestFailureL p := not_obeys (At := fun _ : Unit => TestFailureAt) (f := fun _ => testFailure) (fun _ _ _ _ => testFailure_iff) loNs () w0 _ d
theorem testFailure_wrong1 : ¬TestFailureL (fun _ => return .none) := testFailure_wrong (by decide +kernel)
theorem testFailure_wrong2 : ¬TestFailureL (fun _ => raise (builtinX "AssertionError" [])) := testFailure_wrong (by decide +kernel)
theorem testFailure_wrong3 : ¬TestFailureL (fun _ => raise noExcX) := testFailure_wrong (by decide +kernel)

/-! ### TestLoader -/
def LoaderInitL (p : Unit → M V) : Prop := Obeys LoaderInitAt p
theorem loaderInit_law : LoaderInitL fun _ => loaderInit := obeys fun _ _ _ _ => loaderInit_iff
theorem loaderInit_wrong {p : Unit → M V} (d : look loNs (p () w0 ab) ≠ look loNs (loaderInit w0 ab)) : ¬LoaderInitL p := not_obeys (At := LoaderInitAt) (f := fun _ => loaderInit) (fun _ _ _ _ => loaderInit_iff) loNs () w0 ab d
/-- One list for all loaders -/
theorem loaderInit_wrong1 : ¬LoaderInitL (fun _ => do let _ ← loaderInit; set "self.errors" (named 0 []); return .none) := loaderInit_wrong (by decide +kernel)
/-- The next class in the order of the bases is not told. -/
theorem loaderInit_wrong2 : ¬LoaderInitL (fun _ => do set "self.errors" (← newM 0 .nil); set "self._loading_packages" (← newM 1 (V.list [cls "set"])); return .none) := loaderInit_wrong (by decide +kernel)
/-- A list of packages, not a set -/
theorem loaderInit_wrong3 : ¬LoaderInitL (fun _ => do let _ ← loaderInit; set "self._loading_packages" (← newM 1 .nil); return .none) := loaderInit_wrong (by decide +kernel)
def FromTestCaseL (p : V → M V) : Prop := Obeys FromTestCaseAt p
theorem fromTestCase_law : FromTestCaseL fromTestCase := obeys fun _ _ _ _ => fromTestCase_iff
theorem fromTestCase_wrong {p} (c w) (d : look loNs (p c w (loS)) ≠ look loNs (fromTestCase c w (loS))) : ¬FromTestCaseL p := not_obeys (At := FromTestCaseAt) (fun _ _ _ _ => fromTestCase_iff) loNs c w (loS) d
/-- The class has a runTest. -/
def tcW (names : List V) (abstr : A := no) : World := suW [("issubclass", no), ("inspect.isabstract", abstr), ("self.getTestCaseNames", .ok (listV names)), ("()", o 8)] [("runTest", o 7)]
/-- runTest is not looked for. -/
theorem fromTestCase_wrong1 : ¬FromTestCaseL (fun c => do if (← isA "issubclass" [c, cls "TestSuite"]) = true then raise notSuiteX else if (← isA "inspect.isabstract" [c]) = true then callV (← suiteC) [← mapOf c (listV [])] else do callV (← suiteC) [← mapOf c (← call "self.getTestCaseNames" [c])]) := fromTestCase_wrong (.obj 1) (tcW []) (by decide +kernel)
/-- runTest is a test beside the others. -/
theorem fromTestCase_wrong2 : ¬FromTestCaseL (fun c => altered (renamed "()" fun x => { x with args := [cls "TestSuite", V.list [cls "map", c, listV [st "test_a", st "runTest"]]] }) (fromTestCase c)) := fromTestCase_wrong (.obj 1) (tcW [st "test_a"]) (by decide +kernel)
/-- TestCase itself is asked for its names. -/
theorem fromTestCase_wrong3 : ¬FromTestCaseL (fun c => do let _ ← isA "issubclass" [c, cls "TestSuite"]; let n ← call "self.getTestCaseNames" [c]; callV (← suiteC) [← mapOf c n]) := fromTestCase_wrong (cls "TestCase") (tcW [st "test_a"]) (by decide +kernel)
/-- An abstract class is an error. -/
theorem fromTestCase_wrong4 : ¬FromTestCaseL (fun c => do if (← isA "issubclass" [c, cls "TestSuite"]) = true then raise notSuiteX else if (← isA "inspect.isabstract" [c]) = true then raise TE else fromTestCase c) := fromTestCase_wrong (.obj 1) (tcW [st "test_a"] yes) (by decide +kernel)
/-- A suite is taken. -/
theorem fromTestCase_wrong5 : ¬FromTestCaseL (fun c => altered (renamed "issubclass" fun x => { x with fn := cs "None" }) (fromTestCase c)) := fromTestCase_wrong (.obj 1) (by_ [("issubclass", yes)]) (by decide +kernel)
def FromModuleL (p : T → V × Option V → M V) : Prop := ∀ c, Obeys (fun a => FromModuleAt c a.1 a.2) (p c)
theorem fromModule_law : FromModuleL fun c a => fromModule c a.1 a.2 := fun _ => obeys fun _ _ _ _ => fromModule_iff
theorem fromModule_wrong {p} (pat w) (s := loS) (d : look loNs (p C1 (.obj 1, pat) w s) ≠ look loNs (fromModule C1 (.obj 1) pat w s)) : ¬FromModuleL p := fun L => not_obeys (f := fun a : V × Option V => fromModule C1 a.1 a.2) (fun _ _ _ _ => fromModule_iff) loNs _ w s d (L C1)
/-- A module with one name k, whose value is `c`; f is its load_tests, r what each call gives -/
def moW (c f r : A) (abstr : A := no) : World := suW [("dir", .ok (listV [st "k"])), ("isinstance", yes), ("issubclass", yes), ("inspect.isabstract", abstr), ("self.loadTestsFromTestCase", o 5), ("traceback.format_exc", .ok (st "tb")), ("_FailedTest", o 6), ("()", r)] [("k", c), ("load_tests", f), ("__name__", .ok (st "m"))]
/-- load_tests is not called. -/
theorem fromModule_wrong1 : ¬FromModuleL (fun c a => do let l ← iterM (← call "dir" [a.1]); let t ← classesOf a.1 l []; callV (← suiteC) [listV t]) := fromModule_wrong none (moW (o 2) (o 3) (o 4)) (d := by decide +kernel)
/-- The pattern is dropped. -/
theorem fromModule_wrong2 : ¬FromModuleL (fun c a => fromModule c a.1 none) := fromModule_wrong (some (st "p*")) (moW (o 2) (o 3) (o 4)) (d := by decide +kernel)
/-- The default pattern is that of discover. -/
theorem fromModule_wrong3 : ¬FromModuleL (fun c a => fromModule c a.1 (some (dflt a.2 (st "test*.py")))) := fromModule_wrong none (moW (o 2) (o 3) (o 4)) (d := by decide +kernel)
/-- TestCase, which a module may have imported, is loaded. -/
theorem fromModule_wrong4 : ¬FromModuleL (fun c a => do let l ← iterM (← call "dir" [a.1]); let t ← (do let o ← readN a.1 (cs "k"); if l = [] then return [] else do return [← call "self.loadTestsFromTestCase" [o]] : M (List V)); callV (← suiteC) [listV t]) := fromModule_wrong none (moW (.ok (cls "TestCase")) ok (o 4)) (d := by decide +kernel)
/-- An abstract class is loaded. -/
theorem fromModule_wrong5 : ¬FromModuleL (fun c a => altered (renamed "inspect.isabstract" fun c => { c with fn := cs "None" }) (fromModule c a.1 a.2)) := fromModule_wrong none (moW (o 2) ok (o 4) yes) (d := by decide +kernel)
/-- What load_tests does when the suite was made, and it raises -/
def ltW : World := ⟨fun c s => if c.fn = cs "()" ∧ c.args.head? = some (.obj 3) then (.error RT, s.attrs) else (moW (o 2) (o 3) (o 4)).run c s, fun _ _ => ([], none)⟩
/-- The text of a failed load_tests is not kept in errors. -/
theorem fromModule_wrong6 : ¬FromModuleL (fun c a => do let r ← fromModule c a.1 a.2; setIn "self.errors" (V.list []); return r) := fromModule_wrong none ltW (d := by decide +kernel)
/-- An exception of load_tests goes on. -/
theorem fromModule_wrong7 : ¬FromModuleL (fun c a => do let r ← fromModule c a.1 a.2; if (← sf c "errors") = named 0 [] then return r else raise RT) := fromModule_wrong none ltW (d := by decide +kernel)
/-- The error for a loader without `errors` names TestLoader, whatever the class of self is. -/
theorem fromModule_wrong8 : ¬FromModuleL (fun _ a => fromModule (cs "TestLoader") a.1 a.2) := fromModule_wrong none ltW ab (d := by decide +kernel)
/-- A tuple under the name errors is made to a longer one. -/
theorem fromModule_wrong9 : ¬FromModuleL (fun c a => do let r ← tryE (fromModule c a.1 a.2) ["AttributeError"]; match r with | .inr v => return v | .inl _ => do setIn "self.errors" (V.list [st "tb"]); return .obj 4) := fromModule_wrong none ltW (have_ [("self.errors", .nil)]) (d := by decide +kernel)

/-! ### The names of the tests of a class -/
def TestNamesL (p : V → M V) : Prop := Obeys TestNamesAt p
theorem testNames_law : TestNamesL testNames := obeys fun _ _ _ _ => testNames_iff
theorem testNames_wrong {p} (w s) (d : look loNs (p (.obj 1) w s) ≠ look loNs (testNames (.obj 1) w s)) : ¬TestNamesL p := not_obeys (At := TestNamesAt) (fun _ _ _ _ => testNames_iff) loNs (.obj 1) w s d
def tnW (l : List V) (b : A := o 2) (fits : A := yes) (cal : A := yes) : World := suW [("dir", .ok (listV l)), ("bool", yes), ("callable", cal), ("fnmatchcase", fits), ("functools.cmp_to_key", o 9), ("list.sort", .ok (listV [st "test_x"]))]
  [("test_b", b), ("test_a", o 3), ("test", o 4), ("tes", o 5), ("x", o 6), ("__module__", .ok (st "m")), ("__qualname__", .ok (st "K"))]
def ab2 : List V := [st "test_b", st "test_a"]
/-- As dir gives them -/
theorem testNames_wrong1 : ¬TestNamesL (fun c => do let l ← iterM (← call "dir" [c]); return listV ((← chosen c l []).map .str)) := testNames_wrong (tnW ab2) ab (by decide +kernel)
/-- The biggest first -/
theorem testNames_wrong2 : ¬TestNamesL (fun c => do let l ← iterM (← call "dir" [c]); return listV ((sortNames (← chosen c l [])).reverse.map .str)) := testNames_wrong (tnW ab2) ab (by decide +kernel)
/-- With another prefix as the default -/
theorem testNames_wrong3 : ¬TestNamesL (fun c => do let f ← orClass "self.testMethodPrefix" (st "tes"); set "self.testMethodPrefix" f; testNames c) := testNames_wrong (tnW [st "tes"]) ab (by decide +kernel)
/-- A StopIteration of the lookup of one attribute goes on; in truth the rest of the names is lost without a word. -/
theorem testNames_wrong4 : ¬TestNamesL (fun c => do let _ ← call "dir" [c]; let _ ← readN c (cs "test_b"); testNames c) := testNames_wrong (tnW ab2 (.error (builtinX "StopIteration" []))) ab (by decide +kernel)
/-- The attribute is not looked at, so that also a value with such a name is a test. -/
theorem testNames_wrong5 : ¬TestNamesL (fun c => do let _ ← call "dir" [c]; return listV [st "test_a", st "test_b"]) := testNames_wrong (tnW ab2 (.ok (.int 5)) yes no) ab (by decide +kernel)
/-- The patterns are matched with the name alone. -/
theorem testNames_wrong6 : ¬TestNamesL (fun c => altered (renamed "fnmatchcase" fun x => { x with args := st "test_a" :: x.args.drop 1 }) (testNames c)) := testNames_wrong (tnW [st "test_a"]) (have_ [("self.testNamePatterns", V.list [st "*a"])]) (by decide +kernel)
/-- An order of one's own is not asked. -/
theorem testNames_wrong7 : ¬TestNamesL (fun c => do set "self.sortTestMethodsUsing" (cls "three_way_cmp"); testNames c) := testNames_wrong (tnW ab2) (have_ [("self.sortTestMethodsUsing", .obj 8)]) (by decide +kernel)

/-! ### For the wrong functions of the files that follow -/
/-- The program itself for each number of turns -/
def always (m : M V) (_ : Nat) (w : World) (s : S) : Option (R V) := some (m w s)
/-- `'%s' % (x,)` for `'%s' % x`: an object of a subclass of tuple is shown as a whole. -/
def asWhole {α : Type} (m : M α) : M α := fun w s => m w { s with attrs := fun n => if n.head? = some 37 then none else s.attrs n }
def readAll (it : V) : Nat → M (List V)
  | 0 => return []
  | n + 1 => do match ← tryE (call "next" [it]) ["StopIteration"] with | .inl _ => return [] | .inr x => return x :: (← readAll it n)
/-- `for x in list(v)`: the iterator is read to its end before the first turn. -/
def atOnce {τ : Type} (step : Ats × τ → M ((Ats × τ) ⊕ V)) : Ats × τ → M ((Ats × τ) ⊕ V) | (.iter it, t) => do return .inl (.items (← readAll it 9), t) | c => step c
/-- The iterator is obj 5: it gives obj 7, then it raises. -/
def onceW (w : World) : World := ⟨fun c s => if c.fn = cs "iter" then (o 5, s.attrs) else if c.fn = cs "next" then (if s.log.any (fun c => c.fn = cs "next") then .error RT else o 7, s.attrs) else w.run c s, w.lines⟩
/-- A loop with nine turns as one program -/
def nine {τ : Type} (step : Ats × τ → M ((Ats × τ) ⊕ V)) (t : τ) : M V := fun w s => (loopM step 9 (.start, t) w s).getD (.error badShape, s)
end PyLean.TextLibs.Pdb.Out.Dt.Ut
