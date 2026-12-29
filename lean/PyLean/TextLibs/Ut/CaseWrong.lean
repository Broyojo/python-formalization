import PyLean.TextLibs.Ut.PartsWrong
import PyLean.TextLibs.Ut.Case

/-! The laws of Ut/Case.lean, and wrong functions that do not have them -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- p gives, for any arguments, any world and any state, what At says. -/
def Obeys {α β : Type} (At : α → World → S → R β → Prop) (p : α → M β) : Prop := ∀ a w s, At a w s (p a w s)
theorem obeys {α β : Type} {At : α → World → S → R β → Prop} {f : α → M β} (h : ∀ a w s y, At a w s y ↔ y = f a w s) : Obeys At f := fun _ _ _ => (h _ _ _ _).2 rfl
theorem not_obeys {α β : Type} {At : α → World → S → R β → Prop} {f : α → M β} (h : ∀ a w s y, At a w s y ↔ y = f a w s) {p : α → M β} (ns : List String) (a w s) (d : look ns (p a w s) ≠ look ns (f a w s)) : ¬Obeys At p :=
  fun L => off ns ((h _ _ _ _).1 (L a w s)) d
theorem given {α β : Type} {x : Option α} {d : α} {At : α → β → Prop} {y : β} {f : α → β} (h : ∀ a, At a y ↔ y = f a) : (∀ v, Arg x d v → At v y) ↔ y = f (dflt x d) := (one_iff fun _ => arg_iff).trans (h _)
def C1 : T := cs "C"
def csNs : List String := ["self._testMethodName", "self._testMethodDoc", "self._outcome", "self._cleanups", "self._subtest", "self._type_equality_funcs", "cls._classSetupFailed", "cls._class_cleanups"]
def rep : V → List T × Option X := fun v => match v with | .obj n => ([cs "o" ++ [48 + n]], none) | _ => ([], none)
/-- A world with texts for its objects -/
def say (l : List A) : World := tell l rep
/-- m, and an exception of the classes c is an answer of None -/
def quiet (m : M V) (c : String := "Exception") : M V := tryX m [c] fun _ => return .none
/-- m, whose answer is thrown away -/
def lost (m : M V) : M V := do let _ ← m; return .none

/-! ### _OrderedChainMap.__iter__ -/
def ChainIterLaw (p : List (List V) → List V) : Prop := ∀ maps, Firsts [] maps.flatten (p maps)
theorem chainIter_law : ChainIterLaw chainIter := fun _ => firsts_iff.2 rfl
theorem chainIter_wrong {p} (m) (d : p m ≠ chainIter m) : ¬ChainIterLaw p := fun L => d (firsts_iff.1 (L m))
/-- A key of two maps comes twice. -/
theorem chainIter_wrong1 : ¬ChainIterLaw List.flatten := chainIter_wrong [[.int 1], [.int 1]] (by decide +kernel)
/-- As ChainMap has it: the last map first. -/
theorem chainIter_wrong2 : ¬ChainIterLaw (fun m => chainIter m.reverse) := chainIter_wrong [[.int 1], [.int 2]] (by decide +kernel)
/-- 1 and True are two keys. -/
theorem chainIter_wrong3 : ¬ChainIterLaw (fun m => m.flatten.eraseDups) := chainIter_wrong [[.int 1], [.bool true]] (by decide +kernel)
/-- Only the first map -/
theorem chainIter_wrong4 : ¬ChainIterLaw (fun m => m.headD []) := chainIter_wrong [[.int 1], [.int 2]] (by decide +kernel)

/-! ### Making a test -/
def InitSubclassL (p : List V × Names → M V) : Prop := Obeys (fun a => InitSubclassAt a.1 a.2) p
theorem initSubclass_law : InitSubclassL fun a => initSubclass a.1 a.2 := obeys fun _ _ _ _ => initSubclass_iff
theorem initSubclass_wrong {p} (w) (d : look csNs (p ([.obj 1], [(cs "k", .int 3)]) w ab) ≠ look csNs (initSubclass [.obj 1] [(cs "k", .int 3)] w ab)) : ¬InitSubclassL p := not_obeys (f := fun a : List V × Names => initSubclass a.1 a.2) (fun _ _ _ _ => initSubclass_iff) csNs ([.obj 1], [(cs "k", .int 3)]) w ab d
/-- The cleanups of the class are those of its base. -/
theorem initSubclass_wrong1 : ¬InitSubclassL (fun a => do set "cls._classSetupFailed" (.bool false); lost (call "super().__init_subclass__" a.1 a.2)) := initSubclass_wrong w0 (by decide +kernel)
/-- The arguments by name go nowhere. -/
theorem initSubclass_wrong2 : ¬InitSubclassL (fun a => initSubclass a.1 []) := initSubclass_wrong w0 (by decide +kernel)
theorem initSubclass_wrong3 : ¬InitSubclassL (fun a => quiet (initSubclass a.1 a.2)) := initSubclass_wrong (tell [.error TE]) (by decide +kernel)

def CaseInitL (p : T × Option V → M V) : Prop := Obeys (fun a w s y => ∀ v, Arg a.2 (.str (cs "runTest")) v → CaseInitUAt a.1 v w s y) p
theorem caseInit_iff : ∀ (a : T × Option V) w s y, (∀ v, Arg a.2 (.str (cs "runTest")) v → CaseInitUAt a.1 v w s y) ↔ y = caseInitUA a.1 a.2 w s := fun a w s _ => given (f := fun v => caseInitU a.1 v w s) fun _ => caseInitU_iff
theorem caseInit_law : CaseInitL fun a => caseInitUA a.1 a.2 := obeys caseInit_iff
theorem caseInit_wrong {p} (n w) (d : look csNs (p (C1, n) w ab) ≠ look csNs (caseInitUA C1 n w ab)) : ¬CaseInitL p := not_obeys caseInit_iff csNs (C1, n) w ab d
/-- Without a name the method is test. -/
theorem caseInit_wrong1 : ¬CaseInitL (fun a => caseInitU a.1 (dflt a.2 (st "test"))) := caseInit_wrong none w0 (by decide +kernel)
/-- A name that is not there is no error. -/
theorem caseInit_wrong2 : ¬CaseInitL (fun a => quiet (caseInitUA a.1 a.2) "ValueError") := caseInit_wrong (some (st "t")) (tell [.error AE, .ok (st "C")]) (by decide +kernel)
/-- runTest has to be there. -/
theorem caseInit_wrong3 : ¬CaseInitL (fun a => do let _ ← call "getattr" [me, dflt a.2 (st "runTest")]; caseInitUA a.1 a.2) := caseInit_wrong none (tell [.error AE, .error AE]) (by decide +kernel)
/-- The doc is not kept. -/
theorem caseInit_wrong4 : ¬CaseInitL (fun a => clAfter (caseInitUA a.1 a.2) [("self._testMethodDoc", st "No test")]) := caseInit_wrong (some (st "t")) (tell [o 1, .ok (st "doc")]) (by decide +kernel)
/-- Texts are compared as other values. -/
theorem caseInit_wrong5 : ¬CaseInitL (fun a => altered (fun c => if c.args.head? = some (cls "str") then { c with args := [cls "str", st "assertEqual"] } else c) (caseInitUA a.1 a.2)) := caseInit_wrong (some (st "t")) w0 (by decide +kernel)

def AddTypeFuncL (p : T × V × V → M V) : Prop := Obeys (fun a _ => AddTypeFuncAt a.1 a.2.1 a.2.2) p
theorem addTypeFunc_law : AddTypeFuncL fun a => addTypeFunc a.1 a.2.1 a.2.2 := obeys fun _ _ _ _ => addTypeFunc_iff
def tfS : S := have_ [("self._type_equality_funcs", .dict (pairsV [(cls "A", .int 1), (cls "B", .int 2)]))]
theorem addTypeFunc_wrong {p} (t) (d : look csNs (p (C1, t, .int 3) w0 tfS) ≠ look csNs (addTypeFunc C1 t (.int 3) w0 tfS)) : ¬AddTypeFuncL p := not_obeys (f := fun a : T × V × V => addTypeFunc a.1 a.2.1 a.2.2) (fun _ _ _ _ => addTypeFunc_iff) csNs (C1, t, .int 3) w0 tfS d
/-- The function that is there stays. -/
theorem addTypeFunc_wrong1 : ¬AddTypeFuncL (fun a => do match ← sf a.1 "_type_equality_funcs" with | .dict l => if (pairsOf l).any (·.1 == a.2.1) = true then return .none else addTypeFunc a.1 a.2.1 a.2.2 | _ => raise badShape) := addTypeFunc_wrong (cls "A") (by decide +kernel)
/-- The others are forgotten. -/
theorem addTypeFunc_wrong2 : ¬AddTypeFuncL (fun a => do set "self._type_equality_funcs" (.dict (pairsV [(a.2.1, a.2.2)])); return .none) := addTypeFunc_wrong (cls "D") (by decide +kernel)
/-- The function is the answer, as for a decorator. -/
theorem addTypeFunc_wrong3 : ¬AddTypeFuncL (fun a => do let _ ← addTypeFunc a.1 a.2.1 a.2.2; return a.2.2) := addTypeFunc_wrong (cls "D") (by decide +kernel)

/-! ### Cleanups -/
def AddCleanupL (who : String) (lack : T → String → X) (n : String) (p : T × V × List V × Names → M V) : Prop := Obeys (fun a _ => AddCleanupAt who lack n a.1 a.2.1 a.2.2.1 a.2.2.2) p
theorem addCleanup_law : AddCleanupL "self" noField "_cleanups" fun a => addCleanup a.1 a.2.1 a.2.2.1 a.2.2.2 := obeys fun _ _ _ _ => addCleanupTo_iff
theorem addClassCleanup_law : AddCleanupL "cls" noClassAttr "_class_cleanups" fun a => addClassCleanup a.1 a.2.1 a.2.2.1 a.2.2.2 := obeys fun _ _ _ _ => addCleanupTo_iff
def clS : S := have_ [("self._cleanups", V.list [.obj 9]), ("cls._class_cleanups", V.list [.obj 8])]
def clA : T × V × List V × Names := (C1, .obj 1, [.obj 2], [(cs "k", .int 3)])
theorem addCleanupTo_wrong {who lack n p} (d : look csNs (p clA w0 clS) ≠ look csNs (addCleanupTo who lack C1 n (.obj 1) [.obj 2] [(cs "k", .int 3)] w0 clS)) : ¬AddCleanupL who lack n p := not_obeys (f := fun a : T × V × List V × Names => addCleanupTo who lack a.1 n a.2.1 a.2.2.1 a.2.2.2) (fun _ _ _ _ => addCleanupTo_iff) csNs clA w0 clS d
/-- The cleanup is kept for the class. -/
theorem addCleanup_wrong1 : ¬AddCleanupL "self" noField "_cleanups" fun a => addClassCleanup a.1 a.2.1 a.2.2.1 a.2.2.2 := addCleanupTo_wrong (by decide +kernel)
theorem addCleanup_wrong2 : ¬AddCleanupL "self" noField "_cleanups" fun a => addCleanup a.1 a.2.1 [] a.2.2.2 := addCleanupTo_wrong (by decide +kernel)
theorem addCleanup_wrong3 : ¬AddCleanupL "self" noField "_cleanups" (fun a => do set "self._cleanups" .nil; addCleanup a.1 a.2.1 a.2.2.1 a.2.2.2) := addCleanupTo_wrong (by decide +kernel)
/-- The cleanup is kept for the one test. -/
theorem addClassCleanup_wrong1 : ¬AddCleanupL "cls" noClassAttr "_class_cleanups" fun a => addCleanup a.1 a.2.1 a.2.2.1 a.2.2.2 := addCleanupTo_wrong (by decide +kernel)
theorem addClassCleanup_wrong2 : ¬AddCleanupL "cls" noClassAttr "_class_cleanups" fun a => addClassCleanup a.1 a.2.1 a.2.2.1 [] := addCleanupTo_wrong (by decide +kernel)
theorem addClassCleanup_wrong3 : ¬AddCleanupL "cls" noClassAttr "_class_cleanups" (fun a => do let _ ← callV a.2.1 a.2.2.1 a.2.2.2; return .none) := addCleanupTo_wrong (by decide +kernel)
def EnterContextUL (p : V → M V) : Prop := Obeys (fun c w s y => y = w.ask "_enter_context" [c, .meth (cs "addCleanup")] s) p
def EnterClassContextL (p : V → M V) : Prop := Obeys (fun c w s y => y = w.ask "_enter_context" [c, .meth (cs "addClassCleanup")] s) p
theorem enterContextU_law : EnterContextUL enterContextU := fun _ _ _ => rfl
theorem enterClassContext_law : EnterClassContextL enterClassContext := fun _ _ _ => rfl
theorem enterContextU_wrong {p} (w) (d : look csNs (p (.obj 1) w ab) ≠ look csNs (enterContextU (.obj 1) w ab)) : ¬EnterContextUL p := not_obeys (fun _ _ _ _ => Iff.rfl) csNs _ w ab d
theorem enterClassContext_wrong {p} (w) (d : look csNs (p (.obj 1) w ab) ≠ look csNs (enterClassContext (.obj 1) w ab)) : ¬EnterClassContextL p := not_obeys (fun _ _ _ _ => Iff.rfl) csNs _ w ab d
theorem enterContextU_wrong1 : ¬EnterContextUL enterClassContext := enterContextU_wrong w0 (by decide +kernel)
theorem enterContextU_wrong2 : ¬EnterContextUL (fun c => lost (enterContextU c)) := enterContextU_wrong (tell [o 3]) (by decide +kernel)
theorem enterContextU_wrong3 : ¬EnterContextUL (fun c => quiet (enterContextU c)) := enterContextU_wrong (tell [.error TE]) (by decide +kernel)
theorem enterClassContext_wrong1 : ¬EnterClassContextL enterContextU := enterClassContext_wrong w0 (by decide +kernel)
theorem enterClassContext_wrong2 : ¬EnterClassContextL (fun c => do let _ ← enterClassContext c; return c) := enterClassContext_wrong (tell [o 3]) (by decide +kernel)
theorem enterClassContext_wrong3 : ¬EnterClassContextL (fun c => quiet (enterClassContext c)) := enterClassContext_wrong (tell [.error TE]) (by decide +kernel)

/-! ### Bodies that are constant: setUp, tearDown, setUpClass, tearDownClass, countTestCases, defaultTestResult, _SubTest.runTest -/
def GivesL (v : V) (p : M V) : Prop := ∀ w s, p w s = (.ok v, s)
def DefaultResultL (p : M V) : Prop := ∀ w s, p w s = w.ask "result.TestResult" [] s
def SubRunL (p : M V) : Prop := ∀ w s, p w s = (.error (builtinX "NotImplementedError" ["RuntimeError"] (cs "subtests cannot be run directly")), s)
theorem nothing_law : GivesL .none nothing0 := fun _ _ => rfl
theorem count_law : GivesL (.int 1) countTestCases := fun _ _ => rfl
theorem defaultResult_law : DefaultResultL defaultTestResult := fun _ _ => rfl
theorem subRun_law : SubRunL subRun := fun _ _ => rfl
/-- The hook has to be written. -/
theorem nothing_wrong1 : ¬GivesL .none (raise (builtinX "NotImplementedError" ["RuntimeError"])) := fun L => off csNs (L w0 ab) (by decide +kernel)
theorem nothing_wrong2 : ¬GivesL .none (return me) := fun L => off csNs (L w0 ab) (by decide +kernel)
/-- The hook of the base is called too. -/
theorem nothing_wrong3 : ¬GivesL .none (lost (call "super().setUp")) := fun L => off csNs (L w0 ab) (by decide +kernel)
theorem count_wrong1 : ¬GivesL (.int 1) (return .int 0) := fun L => off csNs (L w0 ab) (by decide +kernel)
theorem count_wrong2 : ¬GivesL (.int 1) (return .bool true) := fun L => off csNs (L w0 ab) (by decide +kernel)
theorem count_wrong3 : ¬GivesL (.int 1) nothing0 := fun L => off csNs (L w0 ab) (by decide +kernel)
theorem defaultResult_wrong1 : ¬DefaultResultL nothing0 := fun L => off csNs (L w0 ab) (by decide +kernel)
theorem defaultResult_wrong2 : ¬DefaultResultL (call "TextTestResult") := fun L => off csNs (L w0 ab) (by decide +kernel)
theorem defaultResult_wrong3 : ¬DefaultResultL (quiet defaultTestResult) := fun L => off csNs (L (tell [.error TE]) ab) (by decide +kernel)
theorem subRun_wrong1 : ¬SubRunL nothing0 := fun L => off csNs (L w0 ab) (by decide +kernel)
theorem subRun_wrong2 : ¬SubRunL (raise (builtinX "NotImplementedError" ["RuntimeError"])) := fun L => off csNs (L w0 ab) (by decide +kernel)
theorem subRun_wrong3 : ¬SubRunL (raise (builtinX "RuntimeError" [] (cs "subtests cannot be run directly"))) := fun L => off csNs (L w0 ab) (by decide +kernel)

/-! ### Names and texts -/
def ShortDescriptionL (p : T → M V) : Prop := Obeys (fun c _ => ShortDescriptionAt c) p
theorem shortDescription_law : ShortDescriptionL shortDescription := obeys fun _ _ _ _ => shortDescription_iff
def docS (v : V) : S := have_ [("self._testMethodDoc", v)]
theorem shortDescription_wrong {p} (v) (d : look csNs (p C1 w0 (docS v)) ≠ look csNs (shortDescription C1 w0 (docS v))) : ¬ShortDescriptionL p := not_obeys (At := fun c _ => ShortDescriptionAt c) (fun _ _ _ _ => shortDescription_iff) csNs C1 w0 (docS v) d
/-- The first line, before the ends are taken off: it can be blank. -/
theorem shortDescription_wrong1 : ¬ShortDescriptionL (fun c => do match ← sf c "_testMethodDoc" with | .str t => return .str (strip (t.takeWhile (· ≠ 10))) | _ => shortDescription c) := shortDescription_wrong (.str (cs "\n a b \nc")) (by decide +kernel)
/-- The whole doc -/
theorem shortDescription_wrong2 : ¬ShortDescriptionL (fun c => do match ← sf c "_testMethodDoc" with | .str t => return .str (strip t) | _ => shortDescription c) := shortDescription_wrong (st "a\nb") (by decide +kernel)
/-- No doc is an empty text. -/
theorem shortDescription_wrong3 : ¬ShortDescriptionL (fun c => do if (← sf c "_testMethodDoc") = .none then return st "" else shortDescription c) := shortDescription_wrong .none (by decide +kernel)
/-- A doc of blanks is None. -/
theorem shortDescription_wrong4 : ¬ShortDescriptionL (fun c => do let r ← shortDescription c; if r = st "" then return .none else return r) := shortDescription_wrong (st " ") (by decide +kernel)

def nS (v : V) : S := have_ [("self._testMethodName", v), ("other._testMethodName", .obj 6)]
def CaseIdL (p : T → M V) : Prop := Obeys CaseIdUAt p
def CaseStrL (p : T → M V) : Prop := Obeys CaseStrAt p
def CaseReprL (p : T → M V) : Prop := Obeys CaseReprUAt p
def CaseHashL (p : T → M V) : Prop := Obeys CaseHashUAt p
def CaseEqL (p : T × Bool → M V) : Prop := Obeys (fun a => CaseEqUAt a.1 a.2) p
theorem caseId_law : CaseIdL caseIdU := obeys fun _ _ _ _ => caseIdU_iff
theorem caseStr_law : CaseStrL caseStr := obeys fun _ _ _ _ => caseStr_iff
theorem caseRepr_law : CaseReprL caseReprU := obeys fun _ _ _ _ => caseReprU_iff
theorem caseHash_law : CaseHashL caseHashU := obeys fun _ _ _ _ => caseHashU_iff
theorem caseEq_law : CaseEqL fun a => caseEqU a.1 a.2 := obeys fun _ _ _ _ => caseEqU_iff
def cN : A := .ok (st "m.C")
theorem caseId_wrong {p} (w v) (d : look csNs (p C1 w (nS v)) ≠ look csNs (caseIdU C1 w (nS v))) : ¬CaseIdL p := not_obeys (At := CaseIdUAt) (fun _ _ _ _ => caseIdU_iff) csNs C1 w (nS v) d
theorem caseStr_wrong {p} (w v) (d : look csNs (p C1 w (nS v)) ≠ look csNs (caseStr C1 w (nS v))) : ¬CaseStrL p := not_obeys (At := CaseStrAt) (fun _ _ _ _ => caseStr_iff) csNs C1 w (nS v) d
theorem caseRepr_wrong {p} (w v) (d : look csNs (p C1 w (nS v)) ≠ look csNs (caseReprU C1 w (nS v))) : ¬CaseReprL p := not_obeys (At := CaseReprUAt) (fun _ _ _ _ => caseReprU_iff) csNs C1 w (nS v) d
theorem caseHash_wrong {p} (w v) (d : look csNs (p C1 w (nS v)) ≠ look csNs (caseHashU C1 w (nS v))) : ¬CaseHashL p := not_obeys (At := CaseHashUAt) (fun _ _ _ _ => caseHashU_iff) csNs C1 w (nS v) d
theorem caseEq_wrong {p} (b w) (d : look csNs (p (C1, b) w (nS (.obj 5))) ≠ look csNs (caseEqU C1 b w (nS (.obj 5)))) : ¬CaseEqL p := not_obeys (f := fun a : T × Bool => caseEqU a.1 a.2) (fun _ _ _ _ => caseEqU_iff) csNs (C1, b) w _ d
theorem caseId_wrong1 : ¬CaseIdL caseStr := caseId_wrong (tell [cN]) (st "t") (by decide +kernel)
/-- The module is not in the name. -/
theorem caseId_wrong2 : ¬CaseIdL (fun c => do return .str (c ++ (cs "." ++ (← strM (← sf c "_testMethodName"))))) := caseId_wrong (tell [cN]) (st "t") (by decide +kernel)
theorem caseId_wrong3 : ¬CaseIdL (fun c => quiet (caseIdU c)) := caseId_wrong (tell [.error AE]) (st "t") (by decide +kernel)
/-- The name of the method is missing behind the class, as it was up to 3.10. -/
theorem caseStr_wrong1 : ¬CaseStrL (fun c => do let n ← strM (← sf c "_testMethodName"); let k ← strM (← className c); let _ ← strM (← sf c "_testMethodName"); return .str (n ++ (cs " (" ++ (k ++ cs ")")))) := caseStr_wrong (tell [cN]) (st "t") (by decide +kernel)
theorem caseStr_wrong2 : ¬CaseStrL caseIdU := caseStr_wrong (tell [cN]) (st "t") (by decide +kernel)
/-- The name is asked for its text once. -/
theorem caseStr_wrong3 : ¬CaseStrL (fun c => do let n ← strM (← sf c "_testMethodName"); let k ← strM (← className c); return .str (n ++ (cs " (" ++ (k ++ (cs "." ++ (n ++ cs ")")))))) := caseStr_wrong (tell [.ok (st "t"), cN, .ok (st "t")]) (.obj 5) (by decide +kernel)
theorem caseRepr_wrong1 : ¬CaseReprL (fun c => do let k ← strM (← className c); let n ← strM (← sf c "_testMethodName"); return .str (cs "<" ++ (k ++ (cs " tec=" ++ (n ++ cs ">"))))) := caseRepr_wrong (tell [cN]) (st "t") (by decide +kernel)
/-- The name is shown with repr. -/
theorem caseRepr_wrong2 : ¬CaseReprL (fun c => do let k ← strM (← className c); let n ← reprM (← sf c "_testMethodName"); return .str (cs "<" ++ (k ++ (cs " testMethod=" ++ (n ++ cs ">"))))) := caseRepr_wrong (tell [cN]) (st "t") (by decide +kernel)
theorem caseRepr_wrong3 : ¬CaseReprL (fun c => quiet (caseReprU c)) := caseRepr_wrong (tell [.error AE]) (st "t") (by decide +kernel)
/-- The class is not in the hash. -/
theorem caseHash_wrong1 : ¬CaseHashL (fun c => do call "hash" [← sf c "_testMethodName"]) := caseHash_wrong w0 (st "t") (by decide +kernel)
theorem caseHash_wrong2 : ¬CaseHashL (fun _ => call "id" [me]) := caseHash_wrong w0 (st "t") (by decide +kernel)
theorem caseHash_wrong3 : ¬CaseHashL (fun c => quiet (caseHashU c) "TypeError") := caseHash_wrong (tell [.error TE]) (st "t") (by decide +kernel)
/-- Tests of two classes are not equal, instead of leaving the question to the other. -/
theorem caseEq_wrong1 : ¬CaseEqL (fun a => if a.2 = false then return .bool false else caseEqU a.1 a.2) := caseEq_wrong false w0 (by decide +kernel)
/-- The answer of `==` is made a bool. -/
theorem caseEq_wrong2 : ¬CaseEqL (fun a => do if a.2 = false then return notImpl else return .bool (← truthM (← caseEqU a.1 a.2))) := caseEq_wrong true (tell [o 3]) (by decide +kernel)
theorem caseEq_wrong3 : ¬CaseEqL (fun a => sameFields a.1 a.1 ["_testMethodName"]) := caseEq_wrong false w0 (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Ut
