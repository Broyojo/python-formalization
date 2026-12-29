import PyLean.TextLibs.Ut.Parts

/-! The laws of Ut/Parts.lean, and wrong functions that do not have them -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

def ucNs : List String := ["self.expecting_failure", "self.result", "self.result_supports_subtests", "self.success", "self.expectedFailure", "case._module_cleanups", "self.z"]
def yes : A := .ok (.bool true)
def no : A := .ok (.bool false)
def AE : X := builtinX "AttributeError" [] (cs "a")
def TE : X := builtinX "TypeError" [] (cs "t")
def KE : X := ⟨[cs "KeyboardInterrupt", cs "BaseException", cs "object"], []⟩
def SK : X := builtinX "SkipTest" [] (cs "why")
def SH : X := builtinX "_ShouldStop" []
def ax (e : X) : A := .ok (excObj e)

/-! ### _Outcome -/
def OutcomeInitLaw (p : String → Option V → M V) : Prop := ∀ who r v, Arg r .none v → ∀ w s, OutcomeInitAt who v w s (p who r w s)
theorem outcomeInit_law : OutcomeInitLaw outcomeInitA := fun _ _ _ h w s => outcomeInit_iff.2 (by rw [arg_iff.1 h]; rfl)
theorem outcomeInit_wrong {p} (r w) (d : look ucNs (p "self" r w ab) ≠ look ucNs (outcomeInitA "self" r w ab)) : ¬OutcomeInitLaw p := fun L => off ucNs (outcomeInit_iff.1 (L "self" r _ (arg_iff.2 rfl) w ab)) d
/-- A new outcome is no success before a part ran. -/
theorem outcomeInit_wrong1 : ¬OutcomeInitLaw (fun q r => clAfter (outcomeInitA q r) [("self.success", .bool false)]) := outcomeInit_wrong none w0 (by decide +kernel)
/-- The result is not asked whether it knows subtests. -/
theorem outcomeInit_wrong2 : ¬OutcomeInitLaw (fun q r => clAfter (outcomeInitA q r) [("self.result_supports_subtests", .bool (dflt r .none).tru)]) := outcomeInit_wrong (some (.obj 1)) (tell [.error AE]) (by decide +kernel)
/-- Each exception of the question means no. -/
theorem outcomeInit_wrong3 : ¬OutcomeInitLaw (fun q r => tryX (outcomeInitA q r) ["Exception"] fun _ => outcomeInitA q none) := outcomeInit_wrong (some (.obj 1)) (tell [.error RT]) (by decide +kernel)
def TestPartLaw (p : String → V → Option Bool → M V → M V) : Prop := ∀ who tc sub b, Arg sub false b → ∀ body w s, TestPartAt who tc b body w s (p who tc sub body w s)
theorem testPart_law : TestPartLaw testPartA := fun _ _ _ _ h _ _ _ => testPart_iff.2 (by rw [arg_iff.1 h]; rfl)
def oS (l : List (String × V)) : S := have_ (l ++ [("self.expecting_failure", .bool false), ("self.result", .obj 1), ("self.success", .bool true), ("self.expectedFailure", .none)])
theorem testPart_wrong {p} (sub w s) (d : look ucNs (p "self" (.obj 2) sub (call "body") w s) ≠ look ucNs (testPartA "self" (.obj 2) sub (call "body") w s)) : ¬TestPartLaw p := fun L => off ucNs (testPart_iff.1 (L "self" (.obj 2) sub _ (arg_iff.2 rfl) (call "body") w s)) d
/-- A KeyboardInterrupt is an error of the test. -/
theorem testPart_wrong1 : ¬TestPartLaw (fun q t b body => testPartA q t b (tryX body ["KeyboardInterrupt"] fun e => raise { e with mro := cs "KI" :: e.mro.drop 1 })) := testPart_wrong none (tell [.error KE]) (oS []) (by decide +kernel)
/-- An expected failure takes success away. -/
theorem testPart_wrong2 : ¬TestPartLaw (fun q t b body => do let r ← testPartA q t b body; if (← fieldM q oc "expectedFailure") = .none then return r else do set (q ++ ".success") (.bool false); return r) := testPart_wrong none (tell [.error RT]) (oS [("self.expecting_failure", .bool true)]) (by decide +kernel)
/-- A part that goes well makes the outcome a success again. -/
theorem testPart_wrong3 : ¬TestPartLaw (fun q t b body => do let r ← testPartA q t b body; set (q ++ ".success") (.bool true); return r) := testPart_wrong none w0 (oS [("self.success", .bool false)]) (by decide +kernel)
/-- An error of a subtest is told as an error of the test. -/
theorem testPart_wrong4 : ¬TestPartLaw (fun q t _ body => testPartA q t none body) := testPart_wrong (some true) (tell [.error RT]) (oS []) (by decide +kernel)
/-- _ShouldStop is reported. -/
theorem testPart_wrong5 : ¬TestPartLaw (fun q t b body => testPartA q t b (tryX body ["_ShouldStop"] fun _ => raise RT)) := testPart_wrong none (tell [.error SH]) (oS []) (by decide +kernel)
/-- The reason of a skip is lost. -/
theorem testPart_wrong6 : ¬TestPartLaw (fun q t b body => altered (renamed "_addSkip" fun c => { c with args := c.args.take 2 ++ [st ""] }) (testPartA q t b body)) := testPart_wrong none (tell [.error SK]) (oS []) (by decide +kernel)
/-- An exception of the result leaves success as the part had it. -/
theorem testPart_wrong7 : ¬TestPartLaw (fun q t b body => tryX (testPartA q t b body) ["RuntimeError"] fun e => do set (q ++ ".success") (.bool true); raise e) := testPart_wrong none (tell [.error RT, .error RT]) (oS []) (by decide +kernel)
/-- A StopIteration of the result comes out as it is. -/
theorem testPart_wrong8 : ¬TestPartLaw (fun q t b body => tryX (testPartA q t b body) ["RuntimeError"] fun _ => raise (builtinX "StopIteration" [])) := testPart_wrong none (tell [.error RT, .error (builtinX "StopIteration" [])]) (oS []) (by decide +kernel)

/-! ### _addSkip, _addError, _id -/
def AddSkipULaw (p : V → V → V → M V) : Prop := ∀ r t e w s, AddSkipUAt r t e w s (p r t e w s)
theorem addSkipU_law : AddSkipULaw addSkipU := fun _ _ _ _ _ => addSkipU_iff.2 rfl
theorem addSkipU_wrong {p} (w) (d : look ucNs (p (.obj 1) (.obj 2) (.obj 3) w ab) ≠ look ucNs (addSkipU (.obj 1) (.obj 2) (.obj 3) w ab)) : ¬AddSkipULaw p := fun L => off ucNs (addSkipU_iff.1 (L _ _ _ w ab)) d
/-- An old result is told nothing. -/
theorem addSkipU_wrong1 : ¬AddSkipULaw (fun r t e => do let f ← getOr r "addSkip" .none; if f = .none then return .none else do let _ ← callV f [t, e]; return .none) := addSkipU_wrong (tell [.error AE]) (by decide +kernel)
/-- The warning has another stack level. -/
theorem addSkipU_wrong2 : ¬AddSkipULaw (fun r t e => altered (renamed "warnings.warn" fun c => { c with args := c.args.take 2 ++ [.int 1] }) (addSkipU r t e)) := addSkipU_wrong (tell [.error AE]) (by decide +kernel)
/-- The reason is dropped. -/
theorem addSkipU_wrong3 : ¬AddSkipULaw (fun r t _ => addSkipU r t .none) := addSkipU_wrong (tell [o 5]) (by decide +kernel)
def AddErrorULaw (p : V → V → V → M V) : Prop := ∀ r t i w s, AddErrorUAt r t i w s (p r t i w s)
theorem addErrorU_law : AddErrorULaw addErrorU := fun _ _ _ _ _ => addErrorU_iff.2 rfl
theorem addErrorU_wrong {p} (r i w) (d : look ucNs (p r (.obj 2) i w ab) ≠ look ucNs (addErrorU r (.obj 2) i w ab)) : ¬AddErrorULaw p := fun L => off ucNs (addErrorU_iff.1 (L _ _ _ w ab)) d
/-- A failure is told as an error. -/
theorem addErrorU_wrong1 : ¬AddErrorULaw (fun r t i => altered (fun c => if c.args = [r, st "addFailure"] then { c with args := [r, st "addError"] } else c) (addErrorU r t i)) := addErrorU_wrong (.obj 1) (excInfo RT) (tell [o 3, yes, o 4]) (by decide +kernel)
/-- A result of None is asked. -/
theorem addErrorU_wrong2 : ¬AddErrorULaw (fun r t i => if r = .none then raise (noAttrOf r "addError") else addErrorU r t i) := addErrorU_wrong .none (excInfo RT) w0 (by decide +kernel)
/-- None as exc_info is an error. -/
theorem addErrorU_wrong3 : ¬AddErrorULaw (fun r t i => if i = .none then raise badShape else addErrorU r t i) := addErrorU_wrong (.obj 1) .none w0 (by decide +kernel)
/-- The class is compared with AssertionError. -/
theorem addErrorU_wrong4 : ¬AddErrorULaw (fun r t i => altered (renamed "issubclass" fun c => { c with args := c.args.take 1 ++ [cls "AssertionError"] }) (addErrorU r t i)) := addErrorU_wrong (.obj 1) (excInfo RT) (tell [o 3, yes, o 4]) (by decide +kernel)
def IdULaw (p : V → M V) : Prop := ∀ o w s, p o w s = (.ok o, s)
theorem idU_law : IdULaw idU := fun _ _ _ => rfl
theorem idU_wrong {p} (w) (v) (d : look ucNs (p v w ab) ≠ look ucNs (idU v w ab)) : ¬IdULaw p := fun L => off ucNs (L v w ab) d
theorem idU_wrong1 : ¬IdULaw (fun _ => return .none) := idU_wrong w0 (.obj 1) (by decide +kernel)
theorem idU_wrong2 : ¬IdULaw (fun o => call "copy" [o]) := idU_wrong w0 (.obj 1) (by decide +kernel)
theorem idU_wrong3 : ¬IdULaw expectedFailureU := idU_wrong w0 (.obj 1) (by decide +kernel)

/-! ### _enter_context -/
def EnterContextLaw (p : V → V → M V) : Prop := ∀ c a w s, EnterContextAt c a w s (p c a w s)
theorem enterContext_law : EnterContextLaw enterContext := fun _ _ _ _ => enterContext_iff.2 rfl
theorem enterContext_wrong {p} (w) (d : look ucNs (p (.obj 1) (.obj 2) w ab) ≠ look ucNs (enterContext (.obj 1) (.obj 2) w ab)) : ¬EnterContextLaw p := fun L => off ucNs (enterContext_iff.1 (L _ _ w ab)) d
/-- The cleanup is kept before `__enter__` runs, so that it runs also when that raises. -/
theorem enterContext_wrong1 : ¬EnterContextLaw (fun c a => tryX (enterContext c a) ["RuntimeError"] fun e => do let _ ← callV a [.obj 4, c, .none, .none, .none]; raise e) := enterContext_wrong (tell [o 5, o 3, o 4, .error RT]) (by decide +kernel)
/-- The answer of the object is dropped, and the object given. -/
theorem enterContext_wrong2 : ¬EnterContextLaw (fun c a => do let _ ← enterContext c a; return c) := enterContext_wrong (tell [o 5, o 3, o 4, o 6]) (by decide +kernel)
/-- `__exit__` is called without the three Nones. -/
theorem enterContext_wrong3 : ¬EnterContextLaw (fun c a => altered (fun k => if k.args.head? = some a then { k with args := k.args.take 3 } else k) (enterContext c a)) := enterContext_wrong (tell [o 5, o 3, o 4, o 6]) (by decide +kernel)
/-- The AttributeError comes out. -/
theorem enterContext_wrong4 : ¬EnterContextLaw (fun c a => do let k ← call "type" [c]; let x ← readTwo k "__enter__" "__exit__"; let r ← callV x.1 [c]; let _ ← callV a [x.2, c, .none, .none, .none]; return r) := enterContext_wrong (tell [o 5, .error AE, .ok (st "m"), .ok (st "Q"), .error AE]) (by decide +kernel)
/-- No word of enterAsyncContext -/
theorem enterContext_wrong5 : ¬EnterContextLaw (fun c a => tryX (enterContext c a) ["TypeError"] fun e => raise { e with text := e.text.take 60 }) := enterContext_wrong (tell [o 5, .error AE, .ok (st "m"), .ok (st "Q"), o 7, o 8]) (by decide +kernel)

/-! ### The cleanups of the module -/
def AddModuleCleanupLaw (p : V → List V → Names → M V) : Prop := ∀ f a k w s, AddModuleCleanupAt f a k s (p f a k w s)
theorem addModuleCleanup_law : AddModuleCleanupLaw addModuleCleanup := fun _ _ _ _ _ => addModuleCleanup_iff.2 rfl
def mS (l : List V) : S := have_ [("case._module_cleanups", V.list l)]
theorem addModuleCleanup_wrong {p} (l) (d : look ucNs (p (.obj 1) [.obj 2] [(cs "k", .int 3)] w0 (mS l)) ≠ look ucNs (addModuleCleanup (.obj 1) [.obj 2] [(cs "k", .int 3)] w0 (mS l))) : ¬AddModuleCleanupLaw p := fun L => off ucNs (addModuleCleanup_iff.1 (L _ _ _ w0 (mS l))) d
/-- The new one is put first, so that the last one runs last. -/
theorem addModuleCleanup_wrong1 : ¬AddModuleCleanupLaw (fun f a k => do let l ← listU (← heldM "case._module_cleanups" (noName "_module_cleanups")); set "case._module_cleanups" (V.list (triple f a k :: l)); return .none) := addModuleCleanup_wrong [.obj 9] (by decide +kernel)
theorem addModuleCleanup_wrong2 : ¬AddModuleCleanupLaw (fun f a _ => addModuleCleanup f a []) := addModuleCleanup_wrong [] (by decide +kernel)
theorem addModuleCleanup_wrong3 : ¬AddModuleCleanupLaw (fun f a k => do set "case._module_cleanups" .nil; addModuleCleanup f a k) := addModuleCleanup_wrong [.obj 9] (by decide +kernel)
def EnterModuleContextLaw (p : V → M V) : Prop := ∀ c w s, p c w s = w.ask "_enter_context" [c, .meth (cs "addModuleCleanup")] s
theorem enterModuleContext_law : EnterModuleContextLaw enterModuleContext := fun _ _ _ => rfl
theorem enterModuleContext_wrong {p} (w) (d : look ucNs (p (.obj 1) w ab) ≠ look ucNs (enterModuleContext (.obj 1) w ab)) : ¬EnterModuleContextLaw p := fun L => off ucNs (L _ w ab) d
theorem enterModuleContext_wrong1 : ¬EnterModuleContextLaw (fun c => call "_enter_context" [c, cls "addClassCleanup"]) := enterModuleContext_wrong w0 (by decide +kernel)
theorem enterModuleContext_wrong2 : ¬EnterModuleContextLaw (fun c => do let _ ← enterModuleContext c; return .none) := enterModuleContext_wrong (tell [o 3]) (by decide +kernel)
theorem enterModuleContext_wrong3 : ¬EnterModuleContextLaw (fun c => tryX (enterModuleContext c) ["TypeError"] fun _ => return .none) := enterModuleContext_wrong (tell [.error TE]) (by decide +kernel)
abbrev Loop (σ : Type) := Nat → σ → World → S → Option (R V)
/-- For a loop that begins with no exceptions -/
def ModuleCleanupsLaw (p : Loop (List V)) : Prop := LoopFrom ModuleStepAt [] fun n => p n []
theorem moduleCleanups_law : ModuleCleanupsLaw (loopM moduleStep) := loop_from (At := ModuleStepAt) (step := moduleStep) (fun _ _ _ _ => moduleStep_iff) []
theorem moduleCleanups_wrong {p : Loop (List V)} (w s) (d : (seen ucNs (p 5 [] w s)).isSome = true ∧ (seen ucNs (loopM moduleStep 5 [] w s)).isSome = true ∧ seen ucNs (p 5 [] w s) ≠ seen ucNs (loopM moduleStep 5 [] w s)) : ¬ModuleCleanupsLaw p := loop_wrong (At := ModuleStepAt) (step := moduleStep) (fun _ _ _ _ => moduleStep_iff) ucNs 5 [] w s d
def two : S := mS [triple (.obj 1) [] [], triple (.obj 2) [.int 5] [(cs "k", .int 3)]]
/-- The first one kept runs first. -/
theorem moduleCleanups_wrong1 : ¬ModuleCleanupsLaw (loopM fun exs => do
    let l ← listU (← heldM "case._module_cleanups" (noName "_module_cleanups"))
    set "case._module_cleanups" (V.list l.reverse); let r ← moduleStep exs
    let l ← listU (← heldM "case._module_cleanups" (noName "_module_cleanups")); set "case._module_cleanups" (V.list l.reverse); return r) := moduleCleanups_wrong w0 two (by decide +kernel)
/-- The first exception ends the loop. -/
theorem moduleCleanups_wrong2 : ¬ModuleCleanupsLaw (loopM fun exs => do let r ← moduleStep exs; match r with | .inl (x :: _) => raiseV x | r => return r) := moduleCleanups_wrong (tell [.error RT]) two (by decide +kernel)
/-- The exceptions are not raised at the end. -/
theorem moduleCleanups_wrong3 : ¬ModuleCleanupsLaw (loopM fun exs => do let l ← listU (← heldM "case._module_cleanups" (noName "_module_cleanups")); if l = [] then return .inr .none else moduleStep exs) := moduleCleanups_wrong (tell [.error RT]) two (by decide +kernel)
/-- A KeyboardInterrupt is kept too. -/
theorem moduleCleanups_wrong4 : ¬ModuleCleanupsLaw (loopM fun exs => tryX (moduleStep exs) ["KeyboardInterrupt"] fun e => return .inl (exs ++ [excObj e])) := moduleCleanups_wrong (tell [.error KE, ok, ax RT]) two (by decide +kernel)
/-- The arguments by name are dropped. -/
theorem moduleCleanups_wrong5 : ¬ModuleCleanupsLaw (loopM fun exs => altered (renamed "()" fun c => { c with kw := [] }) (moduleStep exs)) := moduleCleanups_wrong w0 two (by decide +kernel)

/-! ### The decorators -/
def SkipULaw (p : V → M V) : Prop := ∀ r w s, SkipUAt r w s (p r w s)
def DecorateLaw (p : V → V → M V) : Prop := ∀ r i w s, DecorateAt r i w s (p r i w s)
def SkipWrapperLaw (p : V → List V → Names → M V) : Prop := ∀ r a k w s, SkipWrapperAt r w s (p r a k w s)
theorem skipU_law : SkipULaw skipU := fun _ _ _ => skipU_iff.2 rfl
theorem decorate_law : DecorateLaw decorate := fun _ _ _ _ => decorate_iff.2 rfl
theorem skipWrapper_law : SkipWrapperLaw skipWrapper := fun _ _ _ _ _ => skipWrapper_iff.2 rfl
theorem skipU_wrong {p} (w) (d : look ucNs (p (.obj 1) w ab) ≠ look ucNs (skipU (.obj 1) w ab)) : ¬SkipULaw p := fun L => off ucNs (skipU_iff.1 (L _ w ab)) d
/-- `@skip` without a reason is not known. -/
theorem skipU_wrong1 : ¬SkipULaw (fun r => return decoratorOf r) := skipU_wrong (tell [yes]) (by decide +kernel)
/-- The function itself is the reason. -/
theorem skipU_wrong2 : ¬SkipULaw (fun r => do if (← call "isinstance" [r, cls "function"]).tru = true then decorate r r else return decoratorOf r) := skipU_wrong (tell [yes, no, o 4, o 5]) (by decide +kernel)
/-- The decorator forgets the reason. -/
theorem skipU_wrong3 : ¬SkipULaw (fun r => do let _ ← call "isinstance" [r, cls "function"]; return decoratorOf (st "")) := skipU_wrong (tell [no]) (by decide +kernel)
theorem decorate_wrong {p} (w) (d : look ucNs (p (.obj 1) (.obj 2) w ab) ≠ look ucNs (decorate (.obj 1) (.obj 2) w ab)) : ¬DecorateLaw p := fun L => off ucNs (decorate_iff.1 (L _ _ w ab)) d
/-- A function is marked, and no wrapper is made. -/
theorem decorate_wrong1 : ¬DecorateLaw (fun r i => marked i r) := decorate_wrong (tell [no, o 4, o 5]) (by decide +kernel)
/-- The reason is not kept with the mark. -/
theorem decorate_wrong2 : ¬DecorateLaw (fun r i => altered (fun c => if c.args.drop 1 = [st "__unittest_skip_why__", r] then { c with args := c.args.take 2 ++ [st ""] } else c) (decorate r i)) := decorate_wrong (tell [yes]) (by decide +kernel)
/-- functools.wraps is forgotten. -/
theorem decorate_wrong3 : ¬DecorateLaw (fun r i => do if (← call "isinstance" [i, cls "type"]).tru = true then marked i r else marked (wrapperOf r) r) := decorate_wrong (tell [no, o 4, o 5]) (by decide +kernel)
theorem skipWrapper_wrong {p} (w) (d : look ucNs (p (.obj 1) [.obj 2] [] w ab) ≠ look ucNs (skipWrapper (.obj 1) [.obj 2] [] w ab)) : ¬SkipWrapperLaw p := fun L => off ucNs (skipWrapper_iff.1 (L _ _ _ w ab)) d
theorem skipWrapper_wrong1 : ¬SkipWrapperLaw (fun _ _ _ => return .none) := skipWrapper_wrong (tell [ax SK]) (by decide +kernel)
theorem skipWrapper_wrong2 : ¬SkipWrapperLaw (fun _ _ _ => do raiseV (← call "SkipTest")) := skipWrapper_wrong (tell [ax SK]) (by decide +kernel)
theorem skipWrapper_wrong3 : ¬SkipWrapperLaw (fun r a k => do let _ ← callV (.obj 7) a k; skipWrapper r a k) := skipWrapper_wrong (tell [ax SK, ax SK]) (by decide +kernel)
def SkipIfLaw (p : V → V → M V) : Prop := ∀ c r w s, SkipIfAt c r w s (p c r w s)
def SkipUnlessLaw (p : V → V → M V) : Prop := ∀ c r w s, SkipUnlessAt c r w s (p c r w s)
theorem skipIf_law : SkipIfLaw skipIf := fun _ _ _ _ => skipIf_iff.2 rfl
theorem skipUnless_law : SkipUnlessLaw skipUnless := fun _ _ _ _ => skipUnless_iff.2 rfl
theorem skipIf_wrong {p} (c w) (d : look ucNs (p c (.obj 2) w ab) ≠ look ucNs (skipIf c (.obj 2) w ab)) : ¬SkipIfLaw p := fun L => off ucNs (skipIf_iff.1 (L _ _ w ab)) d
theorem skipUnless_wrong {p} (c w) (d : look ucNs (p c (.obj 2) w ab) ≠ look ucNs (skipUnless c (.obj 2) w ab)) : ¬SkipUnlessLaw p := fun L => off ucNs (skipUnless_iff.1 (L _ _ w ab)) d
theorem skipIf_wrong1 : ¬SkipIfLaw skipUnless := skipIf_wrong .none w0 (by decide +kernel)
/-- Only True counts. -/
theorem skipIf_wrong2 : ¬SkipIfLaw (fun c r => if c = .bool true then skipIf c r else return cls "_id") := skipIf_wrong (.int 5) w0 (by decide +kernel)
theorem skipIf_wrong3 : ¬SkipIfLaw (fun c _ => skipIf c (st "")) := skipIf_wrong (.bool true) w0 (by decide +kernel)
theorem skipUnless_wrong1 : ¬SkipUnlessLaw skipIf := skipUnless_wrong .none w0 (by decide +kernel)
/-- Only False counts. -/
theorem skipUnless_wrong2 : ¬SkipUnlessLaw (fun c r => if c = .bool false then skipUnless c r else return cls "_id") := skipUnless_wrong (.int 0) w0 (by decide +kernel)
theorem skipUnless_wrong3 : ¬SkipUnlessLaw (fun c r => do let _ ← skipUnless c r; return cls "_id") := skipUnless_wrong (.bool false) (tell [o 4]) (by decide +kernel)
def ExpectedFailureULaw (p : V → M V) : Prop := ∀ i w s, ExpectedFailureAt i w s (p i w s)
theorem expectedFailureU_law : ExpectedFailureULaw expectedFailureU := fun _ _ _ => expectedFailureU_iff.2 rfl
theorem expectedFailureU_wrong {p} (w) (d : look ucNs (p (.obj 1) w ab) ≠ look ucNs (expectedFailureU (.obj 1) w ab)) : ¬ExpectedFailureULaw p := fun L => off ucNs (expectedFailureU_iff.1 (L _ w ab)) d
theorem expectedFailureU_wrong1 : ¬ExpectedFailureULaw idU := expectedFailureU_wrong w0 (by decide +kernel)
theorem expectedFailureU_wrong2 : ¬ExpectedFailureULaw (fun i => do let _ ← expectedFailureU i; return .none) := expectedFailureU_wrong w0 (by decide +kernel)
theorem expectedFailureU_wrong3 : ¬ExpectedFailureULaw (fun i => tryX (expectedFailureU i) ["AttributeError"] fun _ => return i) := expectedFailureU_wrong (tell [.error AE]) (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Ut
