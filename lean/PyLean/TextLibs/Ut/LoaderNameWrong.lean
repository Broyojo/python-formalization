import PyLean.TextLibs.Ut.LoaderWrong

/-! The laws of loadTestsFromName and loadTestsFromNames, and wrong functions that do not have them -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

def FromNameL (p : V × Option V → M V) : Prop := Obeys (fun a => FromNameAt a.1 a.2) p
theorem fromName_law : FromNameL fun a => fromName a.1 a.2 := obeys fun _ _ _ _ => fromName_iff
theorem fromName_wrong {p} (n m w) (d : look loNs (p (n, m) w loS) ≠ look loNs (fromName n m w loS)) : ¬FromNameL p := not_obeys (f := fun a : V × Option V => fromName a.1 a.2) (fun _ _ _ _ => fromName_iff) loNs _ w loS d
/-- The modules that there are, what the attributes give, and what isinstance and issubclass answer, by the class -/
def fnW (mods : List String) (attrs : List (String × A)) (is : List (V × String)) (abstr : A := no) : World := ⟨fun c s =>
  (if c.fn = cs "__import__" then (if mods.any (fun m => c.args = [st m]) then o 1 else .error IE)
   else if c.fn = cs "getattr" then (match c.args with | [_, .str n] => (attrs.find? fun x => cs x.1 = n).elim (.error AE) (·.2) | _ => ok)
   else if c.fn = cs "isinstance" ∨ c.fn = cs "issubclass" then .ok (.bool (is.any fun x => c.args = [x.1, cls x.2]))
   else if c.fn = cs "traceback.format_exc" then .ok (V.list (st "tb" :: c.args)) else if c.fn = cs "str" ∨ c.fn = cs "format" then .ok (st "x")
   else if c.fn = cs "inspect.isabstract" then abstr else if c.fn = cs "callable" then yes else if c.fn = cs "()" then (match c.args with | .obj n :: _ => o (n + 10) | _ => o 99) else o 50, s.attrs), fun _ _ => ([], none)⟩
/-- A class obj 2 with a method obj 3 -/
def ncW (inst : String) (abstr : A := no) : World := fnW ["m"] [("C", o 2), ("test", o 3), ("__name__", .ok (st "C"))] [(.obj 2, "type"), (.obj 2, "TestCase"), (.obj 3, "function"), (.obj 12, inst), (.obj 13, "TestSuite")] abstr
/-- Only the whole name is imported. -/
theorem fromName_wrong1 : ¬FromNameL (fun a => do match a.1 with | .str t => do let m ← call "__import__" [.str t]; along ((splitDots t).drop 1) m (.none, .none) | _ => fromName a.1 a.2) := fromName_wrong (st "m.C") none (ncW "") (by decide +kernel)
/-- The first part is looked for as an attribute of the module that `__import__` gives, too. -/
theorem fromName_wrong2 : ¬FromNameL (fun a => match a.1, a.2 with | .str t, none => do let m ← call "__import__" [.str t]; along (splitDots t) m (.none, .none) | _, _ => fromName a.1 a.2) := fromName_wrong (st "m") none (ncW "") (by decide +kernel)
/-- The module is dropped. -/
theorem fromName_wrong3 : ¬FromNameL (fun a => fromName a.1 none) := fromName_wrong (st "C") (some (.obj 1)) (ncW "") (by decide +kernel)
/-- An attribute that is not there is an error at once. -/
theorem fromName_wrong4 : ¬FromNameL (fun a => match a.1 with | .str t => do let o ← (splitDots t).foldlM readN (dflt a.2 .none); resolve ((splitDots t).getLastD []) none o | _ => fromName a.1 a.2) := fromName_wrong (st "D") (some (.obj 1)) (ncW "") (by decide +kernel)
/-- The texts of the errors are not kept. -/
theorem fromName_wrong5 : ¬FromNameL (fun a => do let r ← fromName a.1 a.2; setIn "self.errors" (V.list []); return r) := fromName_wrong (st "D") (some (.obj 1)) (ncW "") (by decide +kernel)
/-- For a package the failed import is told, not the attribute that is not there: this one always tells the attribute. -/
theorem fromName_wrong6 : ¬FromNameL (fun a => altered (renamed "getattr" fun c => if c.args = [.obj 1, st "__path__"] then { c with args := [.obj 1, st "none"] } else c) (fromName a.1 a.2)) := fromName_wrong (st "m.sub") none (fnW ["m"] [("__path__", o 5)] []) (by decide +kernel)
/-- A method makes the class be loaded. -/
theorem fromName_wrong7 : ¬FromNameL (fun a => do let _ ← fromName a.1 a.2; call "self.loadTestsFromTestCase" [.obj 2]) := fromName_wrong (st "C.test") (some (.obj 1)) (ncW "") (by decide +kernel)
/-- A static method is not called: the test is made of its name. -/
theorem fromName_wrong8 : ¬FromNameL (fun a => do let _ ← fromName a.1 a.2; callV (← suiteC) [listV [.obj 12]]) := fromName_wrong (st "C.test") (some (.obj 1)) (fnW ["m"] [("C", o 2), ("test", o 3)] [(.obj 2, "type"), (.obj 2, "TestCase"), (.obj 3, "function"), (.obj 13, "TestSuite")]) (by decide +kernel)
/-- An abstract class makes an instance. -/
theorem fromName_wrong9 : ¬FromNameL (fun a => altered (renamed "inspect.isabstract" fun c => { c with fn := cs "None" }) (fromName a.1 a.2)) := fromName_wrong (st "C.test") (some (.obj 1)) (ncW "" yes) (by decide +kernel)
/-- What a function gives is taken for a test, whatever it is. -/
theorem fromName_wrong10 : ¬FromNameL (fun a => match a.1 with | .str t => do let f ← readN (dflt a.2 .none) t; callV (← suiteC) [listV [← callV f]] | _ => fromName a.1 a.2) := fromName_wrong (st "f") (some (.obj 1)) (fnW [] [("f", o 7)] []) (by decide +kernel)
/-- None is a name of no test. -/
theorem fromName_wrong11 : ¬FromNameL (fun a => if a.1 = .none then callV (.obj 1) else fromName a.1 a.2) := fromName_wrong .none none w0 (by decide +kernel)
def FromNamesL (p : V × Option V → M V) : Prop := Obeys (fun a => FromNamesAt a.1 a.2) p
theorem fromNames_law : FromNamesL fun a => fromNames a.1 a.2 := obeys fun _ _ _ _ => fromNames_iff
theorem fromNames_wrong {p} (m w) (d : look loNs (p (V.list [st "a", st "b"], m) w loS) ≠ look loNs (fromNames (V.list [st "a", st "b"]) m w loS)) : ¬FromNamesL p := not_obeys (f := fun a : V × Option V => fromNames a.1 a.2) (fun _ _ _ _ => fromNames_iff) loNs _ w loS d
/-- The module is dropped. -/
theorem fromNames_wrong1 : ¬FromNamesL (fun a => fromNames a.1 none) := fromNames_wrong (some (.obj 1)) w0 (by decide +kernel)
/-- The last name first -/
theorem fromNames_wrong2 : ¬FromNamesL (fun a => do let l ← iterM a.1; fromNames (V.list l.reverse) a.2) := fromNames_wrong none w0 (by decide +kernel)
/-- A list of the suites, not a suite -/
theorem fromNames_wrong3 : ¬FromNamesL (fun a => do return listV (← eachName (dflt a.2 .none) (← iterM a.1) [])) := fromNames_wrong none (tell [o 1, o 2, o 3]) (by decide +kernel)
/-- A name that fails is passed over. -/
theorem fromNames_wrong4 : ¬FromNamesL (fun a => quiet (fromNames a.1 a.2)) := fromNames_wrong none (tell [.error TE]) (by decide +kernel)

/-! ### The laws of the file together -/
def LoaderFailedHere : Prop := (FailedInitL fun a => failedInit a.1 a.2) ∧ (FailedAttrL failedAttr ∧ TestFailureL fun _ => testFailure) ∧ (MkImportL fun a => paired (mkImport a.1 a.2.1 a.2.2)) ∧ (MkLoadL fun a => paired (mkLoad a.1 a.2.1 a.2.2.1 a.2.2.2)) ∧
  (MkTestL fun a => paired (mkTest a.1 a.2.1 a.2.2.1 a.2.2.2)) ∧ (MkSkippedL fun a => mkSkipped a.1 a.2.1 a.2.2) ∧ SplitExtL splitExt
theorem loaderFailedHere : LoaderFailedHere := ⟨failedInit_law, ⟨failedAttr_law, testFailure_law⟩, mkImport_law, mkLoad_law, mkTest_law, mkSkipped_law, splitExt_law⟩
def LoaderClassHere : Prop := (LoaderInitL fun _ => loaderInit) ∧ FromTestCaseL fromTestCase ∧ (FromModuleL fun a => fromModule a.1 a.2) ∧ TestNamesL testNames ∧
  ∀ (a b : T) (w : World) (s : S), ∃ n : Int, threeWay (.str a) (.str b) w s = (.ok (.int n), s) ∧ (0 < n ↔ b < a)
theorem loaderClassHere : LoaderClassHere := ⟨loaderInit_law, fromTestCase_law, fromModule_law, testNames_law, fun _ _ _ _ => sorted_cmp⟩
def LoaderNameHere : Prop := (FromNameL fun a => fromName a.1 a.2) ∧ FromNamesL fun a => fromNames a.1 a.2
theorem loaderNameHere : LoaderNameHere := ⟨fromName_law, fromNames_law⟩
end PyLean.TextLibs.Pdb.Out.Dt.Ut
