import PyLean.TextLibs.Ut.AssertsWrong
import PyLean.TextLibs.Ut.RaisesWrong
import PyLean.TextLibs.Ut.SubWrong

/-! More wrong functions for the laws of case.py: lists that are not new, a list taken for a tuple, a StopIteration inside a generator, a global that is not there, and names that are not of str itself -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

def SI : X := builtinX "StopIteration" []
/-- One list or dict that was made when the module was loaded -/
def once (v : V) : V := .dict (V.list [.int (-1), .int 0, v])

/-! ### The global of the module -/
theorem addModuleCleanup_wrongIn {p} (s) (d : look ucNs (p (.obj 1) [.obj 2] [(cs "k", .int 3)] w0 s) ≠ look ucNs (addModuleCleanup (.obj 1) [.obj 2] [(cs "k", .int 3)] w0 s)) : ¬AddModuleCleanupLaw p := fun L => off ucNs (addModuleCleanup_iff.1 (L _ _ _ w0 s)) d
/-- A global that is not there is an attribute that the module lacks. -/
theorem addModuleCleanup_wrong4 : ¬AddModuleCleanupLaw (fun f a k => do let _ ← fieldM "case" (cs "module") "_module_cleanups"; addModuleCleanup f a k) := addModuleCleanup_wrongIn ab (by decide +kernel)
/-- A global that is not there is an empty list. -/
theorem addModuleCleanup_wrong5 : ¬AddModuleCleanupLaw (fun f a k => tryX (addModuleCleanup f a k) ["NameError"] fun _ => do set "case._module_cleanups" (V.list [triple f a k]); return .none) := addModuleCleanup_wrongIn ab (by decide +kernel)
/-- A new list takes the place of the old one. -/
theorem addModuleCleanup_wrong6 : ¬AddModuleCleanupLaw (fun f a k => do let l ← listU (← heldM "case._module_cleanups" (noName "_module_cleanups")); set "case._module_cleanups" (← newM 0 (V.list (l ++ [triple f a k]))); return .none) := addModuleCleanup_wrongIn (have_ [("case._module_cleanups", once .nil)]) (by decide +kernel)
theorem moduleCleanups_wrong6 : ¬ModuleCleanupsLaw (loopM fun exs => do let _ ← fieldM "case" (cs "module") "_module_cleanups"; moduleStep exs) := moduleCleanups_wrong w0 ab (by decide +kernel)
/-- Nothing to do when the global is not there. -/
theorem moduleCleanups_wrong7 : ¬ModuleCleanupsLaw (loopM fun exs => tryX (moduleStep exs) ["NameError"] fun _ => return .inr .none) := moduleCleanups_wrong w0 ab (by decide +kernel)

/-! ### The lists of the class -/
theorem addCleanupTo_wrongIn {who lack n p} (s) (d : look csNs (p clA w0 s) ≠ look csNs (addCleanupTo who lack C1 n (.obj 1) [.obj 2] [(cs "k", .int 3)] w0 s)) : ¬AddCleanupL who lack n p := not_obeys (f := fun a : T × V × List V × Names => addCleanupTo who lack a.1 n a.2.1 a.2.2.1 a.2.2.2) (fun _ _ _ _ => addCleanupTo_iff) csNs clA w0 s d
/-- The error names an object of the class, not the class. -/
theorem addClassCleanup_wrong4 : ¬AddCleanupL "cls" noClassAttr "_class_cleanups" (fun a => addCleanupTo "cls" noField a.1 "_class_cleanups" a.2.1 a.2.2.1 a.2.2.2) := addCleanupTo_wrongIn ab (by decide +kernel)
/-- A class without a list gets one. -/
theorem addClassCleanup_wrong5 : ¬AddCleanupL "cls" noClassAttr "_class_cleanups" (fun a => tryX (addClassCleanup a.1 a.2.1 a.2.2.1 a.2.2.2) ["AttributeError"] fun _ => do set "cls._class_cleanups" (V.list [triple a.2.1 a.2.2.1 a.2.2.2]); return .none) := addCleanupTo_wrongIn ab (by decide +kernel)
theorem addCleanup_wrong4 : ¬AddCleanupL "self" noField "_cleanups" (fun a => addCleanupTo "self" noClassAttr a.1 "_cleanups" a.2.1 a.2.2.1 a.2.2.2) := addCleanupTo_wrongIn ab (by decide +kernel)
theorem doClassCleanups_wrongIn {p : Loop Bool} (w s) (d : (seen clnNs (p 6 false w s)).isSome = true ∧ (seen clnNs (loopM (classStep C1) 6 false w s)).isSome = true ∧ seen clnNs (p 6 false w s) ≠ seen clnNs (loopM (classStep C1) 6 false w s)) : ¬ClassCleanupsL C1 p := loop_wrong (At := ClassStepAt C1) (step := classStep C1) (fun _ _ _ _ => classStep_iff) clnNs 6 false w _ d
theorem doClassCleanups_wrong5 : ¬ClassCleanupsL C1 (loopM fun b => do if b = true then let _ ← fieldM "cls" C1 "_class_cleanups"; classStep C1 b else classStep C1 b) := doClassCleanups_wrongIn w0 ab (by decide +kernel)
/-- One list for all runs: the exceptions of another class come with it. -/
theorem doClassCleanups_wrong6 : ¬ClassCleanupsL C1 (loopM fun b => if b = false then do set "cls.tearDown_exceptions" (once .nil); return .inl true else classStep C1 b) := doClassCleanups_wrongIn w0 ab (by decide +kernel)
/-- One list for all classes -/
theorem initSubclass_wrong4 : ¬InitSubclassL (fun a => do puts [(cs "cls._classSetupFailed", .bool false), (cs "cls._class_cleanups", once .nil)]; lost (call "super().__init_subclass__" a.1 a.2)) := initSubclass_wrong w0 (by decide +kernel)
/-- super comes first. -/
theorem initSubclass_wrong5 : ¬InitSubclassL (fun a => do let _ ← call "super().__init_subclass__" a.1 a.2; puts [(cs "cls._classSetupFailed", .bool false), (cs "cls._class_cleanups", ← newM 0 .nil)]; return .none) := initSubclass_wrong (tell [.error TE]) (by decide +kernel)

/-! ### `__init__` -/
/-- One list of cleanups for all tests -/
theorem caseInit_wrong6 : ¬CaseInitL (fun a => clAfter (caseInitUA a.1 a.2) [("self._cleanups", once .nil)]) := caseInit_wrong none w0 (by decide +kernel)
/-- One table for all tests -/
theorem caseInit_wrong7 : ¬CaseInitL (fun a => clAfter (caseInitUA a.1 a.2) [("self._type_equality_funcs", once (.dict .nil))]) := caseInit_wrong none w0 (by decide +kernel)
/-- `methodName is not 'runTest'`: a name of a subclass of str is not asked. -/
theorem caseInit_wrong8 : ¬CaseInitL (fun a => do
    if plain (dflt a.2 (st "runTest")) = true then caseInitUA a.1 a.2 else do
      puts [(cs "self._testMethodName", dflt a.2 .none), (cs "self._outcome", .none), (cs "self._testMethodDoc", st "No test")]
      match ← tryO (call "getattr" [me, dflt a.2 .none]) ["AttributeError"] with
      | some _ => return .none
      | none => do let k ← strM (.meth a.1); let n ← strM (dflt a.2 .none); raise (valueX (cs "no such test method in " ++ (k ++ (cs ": " ++ n))))) := caseInit_wrong (some (.obj 5)) (by_ [("getattr", .error AE), ("!=", no), ("str", .ok (st "x"))]) (by decide +kernel)
/-- `not methodName == 'runTest'` -/
theorem caseInit_wrong9 : ¬CaseInitL (fun a => altered (renamed "!=" fun c => { c with fn := cs "==" }) (caseInitUA a.1 a.2)) := caseInit_wrong (some (.obj 5)) (by_ [("getattr", .error AE), ("!=", yes), ("str", .ok (st "x"))]) (by decide +kernel)

/-! ### `_is_subtype` -/
/-- A StopIteration of issubclass comes out of the generator as it is. -/
theorem isSubtype_wrong5 : ¬IsSubtypeL (fun a => match a.2 with | .cons x l => do if (← truthM (← isSubtype a.1 x)) = true then isSubtype a.1 l else return .bool false | v => isSubtype a.1 v) := isSubtype_wrong (V.list [.obj 2]) (tell [yes, .error SI]) (by decide +kernel)
/-- The truth is asked inside of the generator too. -/
theorem isSubtype_wrong6 : ¬IsSubtypeL (fun a => match a.2 with | .cons x l => do if (← noStopM (do truthM (← isSubtype a.1 x))) = true then isSubtype a.1 l else return .bool false | v => isSubtype a.1 v) := isSubtype_wrong (V.list [.obj 2]) (tell [yes, o 5, .error SI]) (by decide +kernel)
/-- `isinstance(expected, (tuple, list))` -/
theorem isSubtype_wrong7 : ¬IsSubtypeL (fun a => match a.2 with | .dict (.dict l) => isSubtype a.1 l | v => isSubtype a.1 v) := isSubtype_wrong (listV [.obj 2]) (tell [no]) (by decide +kernel)
theorem handle_wrongIn {p} (e a k w) (d : look rsNs (p (C1, cs "assertRaises", a, k) w (have_ [("self.expected", e), ("self._base_type", cls "BaseException"), ("self._base_type_str", st "an exception type")])) ≠ look rsNs (handle C1 (cs "assertRaises") a k w (have_ [("self.expected", e), ("self._base_type", cls "BaseException"), ("self._base_type_str", st "an exception type")]))) : ¬HandleL p := not_obeys (f := fun a : T × T × List V × Names => handle a.1 a.2.1 a.2.2.1 a.2.2.2) (fun _ _ _ _ => handleCtx_iff) rsNs (_, _, a, k) w _ d
/-- A list of classes is as good as a tuple. -/
theorem handle_wrong8 : ¬HandleL (fun a => do match ← sf a.1 "expected" with | .dict (.dict l) => set "self.expected" l; handle a.1 a.2.1 a.2.2.1 a.2.2.2 | _ => handle a.1 a.2.1 a.2.2.1 a.2.2.2) := handle_wrongIn (listV [.obj 2]) [] [] (tell [no]) (by decide +kernel)
/-- A StopIteration of the check is one of the caller. -/
theorem handle_wrong9 : ¬HandleL (fun a => tryX (handle a.1 a.2.1 a.2.2.1 a.2.2.2) ["RuntimeError"] fun _ => raise SI) := handle_wrongIn (V.list [.obj 2]) [] [] (tell [yes, .error SI]) (by decide +kernel)

/-! ### `_subDescription` -/
theorem subDescription_wrongIn {p} (w s) (d : look sbNs (p C1 w s) ≠ look sbNs (subDescription C1 w s)) : ¬SubDescriptionL p := not_obeys (At := SubDescriptionAt) (fun _ _ _ _ => subDescription_iff) sbNs C1 w s d
/-- A StopIteration of a repr comes out as it is. -/
theorem subDescription_wrong5 : ¬SubDescriptionL (fun c => tryX (subDescription c) ["RuntimeError"] fun _ => raise SI) := subDescription_wrongIn (tell [.error SI]) (sbS sentinel [(cs "i", .obj 1)]) (by decide +kernel)
/-- The message is made in a generator too. -/
theorem subDescription_wrong6 : ¬SubDescriptionL (fun c => noStopM (subDescription c)) := subDescription_wrongIn (tell [.error SI]) (sbS (.obj 1) []) (by decide +kernel)

/-! ### `_AssertWarnsContext.__enter__` -/
/-- One empty registry for all modules: what the one writes down stops the warnings of the other. -/
theorem warnsEnter_wrong5 : ¬WarnsEnterL (fun c => altered (renamed "setattr" fun c => { c with args := c.args.take 2 ++ [once (.dict .nil)] }) (warnsEnter c)) := warnsEnter_wrong (tell [mods, .ok (st "r"), ok, ok, o 5, o 6, o 7]) (by decide +kernel)

/-! ### Truth: a tuple with a class and an empty text in it -/
def pair : V := V.list [cls "bytes", st ""]
theorem assertTrue_wrong7 : ¬AssertTrueL (fun a => if a.1.2.truth = false then raiseWith a.1.1 (dflt a.2 .none) (cs "r is not true") else assertTrueU a.1.1 a.1.2 (dflt a.2 .none)) := assertTrue_wrong (C1, pair) none (aF) (by decide +kernel)
theorem assertFalse_wrong7 : ¬AssertFalseL (fun a => if a.1.2.truth = false then return .none else assertFalseU a.1.1 a.1.2 (dflt a.2 .none)) := assertFalse_wrong (C1, pair) none (aF) (by decide +kernel)

/-! ### A list taken for a tuple -/
def asTuple : V → V | .dict (.dict l) => l | v => v
theorem assertIsInstance_wrong6 : ¬AssertIsInstanceL (fun a => assertIsInstanceU a.1.1 (asTuple a.1.2) (dflt a.2 .none)) := assertIsInstance_wrong (.obj 1, listV [.obj 2]) none (by_ [("isinstance", yes)]) (by decide +kernel)
theorem assertNotIsInstance_wrong7 : ¬AssertNotIsInstanceL (fun a => assertNotIsInstanceU a.1.1 (asTuple a.1.2) (dflt a.2 .none)) := assertNotIsInstance_wrong (.obj 1, listV [.obj 2]) none (by_ [("isinstance", no)]) (by decide +kernel)
theorem assertIsSubclass_wrong8 : ¬AssertIsSubclassL (fun a => assertIsSubclassU a.1.1 (asTuple a.1.2) (dflt a.2 .none)) := assertIsSubclass_wrong (.obj 1, listV [.obj 2]) none (by_ [("issubclass", yes)]) (by decide +kernel)
theorem assertNotIsSubclass_wrong9 : ¬AssertNotIsSubclassL (fun a => assertNotIsSubclassU a.1.1 (asTuple a.1.2) (dflt a.2 .none)) := assertNotIsSubclass_wrong (.obj 1, listV [.obj 2]) none (by_ [("issubclass", no)]) (by decide +kernel)
theorem tailTypeCheck_wrong5 : ¬TailTypeCheckL (fun a => tailTypeCheck a.1 (asTuple a.2.1) a.2.2) := tailTypeCheck_wrong (.obj 1, listV [.int 5, .obj 2], .obj 9) (tell [no, no, yes, no, o 3, .ok (st "K"), o 8, .error AS]) (by decide +kernel)
theorem assertStartsWith_wrong10 : ¬AssertStartsWithL (fun a => assertStartsWithU a.1.1 (asTuple a.1.2) (dflt a.2 .none)) := assertStartsWith_wrong (.str (cs "ab"), listV [st "a"]) none (aF) (by decide +kernel)
theorem assertNotStartsWith_wrong10 : ¬AssertNotStartsWithL (fun a => assertNotStartsWithU a.1.1 (asTuple a.1.2) (dflt a.2 .none)) := assertNotStartsWith_wrong (.str (cs "ab"), listV [st "x"]) none (aF) (by decide +kernel)
theorem assertEndsWith_wrong10 : ¬AssertEndsWithL (fun a => assertEndsWithU a.1.1 (asTuple a.1.2) (dflt a.2 .none)) := assertEndsWith_wrong (.str (cs "ab"), listV [st "b"]) none (aF) (by decide +kernel)
theorem assertNotEndsWith_wrong10 : ¬AssertNotEndsWithL (fun a => assertNotEndsWithU a.1.1 (asTuple a.1.2) (dflt a.2 .none)) := assertNotEndsWith_wrong (.str (cs "ab"), listV [st "x"]) none (aF) (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Ut
