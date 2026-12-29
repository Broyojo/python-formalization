import PyLean.TextLibs.Ut.SuiteRun

/-! Lib/unittest/loader.py, CPython 3.15.2, first part: the names, the tests of a class, of a module and of a name, and the tests that stand for what failed (:21-61, 75-234), with their laws. `isinstance`, `issubclass`, `callable`, `dir`, `__import__` and `inspect.isabstract` are calls of the outside, whose answers are looked at for their truth. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### Small steps -/
/-- The truth of a question to the outside -/
def isA (f : String) (l : List V) : M Bool := do truthM (← call f l)
def IsA {β : Type} (f : String) (l : List V) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := On (w.ask f l s) y fun b s => Truth b w s y K
theorem isA_iff {β : Type} {f l w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ b s, K b s ↔ y = k b s) : IsA f l w s y K ↔ y = Then (isA f l w s) k := by
  unfold IsA isA; rw [bind_run, then_then]; exact on_iff fun _ _ => truth_iff h
/-- `getattr(o, t)` for a text t -/
def noAttrT (o : V) (t : T) : X := builtinX "AttributeError" [] (cs "'" ++ (typeName o ++ (cs "' object has no attribute '" ++ (t ++ cs "'"))))
def readN (o : V) (t : T) : M V := if plain o = true then raise (noAttrT o t) else call "getattr" [o, .str t]
def ReadN {β : Type} (o : V) (t : T) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (plain o = true → y = (.error (noAttrT o t), s)) ∧ (¬plain o = true → On (w.ask "getattr" [o, .str t] s) y K)
theorem readN_iff {β : Type} {o t w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : ReadN o t w s y K ↔ y = Then (readN o t w s) k := by
  unfold ReadN readN; rw [ite_run, then_ite]; exact if_iff Iff.rfl (on_iff h)
/-- `'%s' % v`: a tuple is the list of the arguments, and the first is made a text before they are counted. -/
def fewArgs : X := typeX (cs "not enough arguments for format string (got 0)")
def manyArgs (n : Nat) : X := typeX (cs "not all arguments converted during string formatting (required 1, got " ++ (Bd.num n ++ cs ")"))
def lenOf (v : V) : Nat := (v.members.getD []).length
def tupS : V → M T | .nil => raise fewArgs | .cons a .nil => strM a | .cons a (.cons _ l) => do let _ ← strM a; raise (manyArgs (2 + lenOf l)) | v => strM v
def TupS {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : T → S → Prop) : Prop := match v with
  | .nil => y = (.error fewArgs, s) | .cons a .nil => Str a w s y K | .cons a (.cons _ l) => Str a w s y fun _ s => y = (.error (manyArgs (2 + lenOf l)), s) | v => Str v w s y K
theorem tupS_iff {β : Type} {v w s} {y : R β} {K} {k : T → S → R β} (h : ∀ t s, K t s ↔ y = k t s) : TupS v w s y K ↔ y = Then (tupS v w s) k := by
  unfold TupS tupS; split
  · exact Iff.rfl
  · exact str_iff h
  · rw [bind_run, then_then]; exact str_iff fun _ _ => Iff.rfl
  · exact str_iff h
/-- An object of a subclass of tuple is the tuple of the arguments too: the state has its members under this name. An object without this is of no such class. -/
def argKey (n : Nat) : T := cs "%" ++ Bd.num n
def oneS (v : V) : M T := match v with | .obj n => (fun w s => match s.attrs (argKey n) with | some t => tupS t w s | none => strM (.obj n) w s) | v => tupS v
def OneS {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : T → S → Prop) : Prop := match v with
  | .obj n => (∀ t, s.attrs (argKey n) = some t → TupS t w s y K) ∧ (s.attrs (argKey n) = none → Str (.obj n) w s y K)
  | v => TupS v w s y K
theorem oneS_iff {β : Type} {v w s} {y : R β} {K} {k : T → S → R β} (h : ∀ t s, K t s ↔ y = k t s) : OneS v w s y K ↔ y = Then (oneS v w s) k := by
  unfold OneS oneS; split
  · next n =>
    cases s.attrs (argKey n) with
    | none => exact ⟨fun l => (str_iff h).1 (l.2 rfl), fun l => ⟨fun _ q => (by cases q), fun _ => (str_iff h).2 l⟩⟩
    | some t => exact ⟨fun l => (tupS_iff h).1 (l.1 t rfl), fun l => ⟨fun _ q => (by cases q; exact (tupS_iff h).2 l), fun q => by cases q⟩⟩
  · exact tupS_iff h
/-- `for x in v:` with t for what goes from turn to turn: v is a tuple, a list, a text or a dict, or its iterator is asked for one member after the other. -/
def opens {τ : Type} (v : V) (t : τ) : M ((Ats × τ) ⊕ V) := match itemsU v with | some l => return .inl (.items l, t) | none => if plain v = true then raise (iterX v) else do return .inl (.iter (← call "iter" [v]), t)
def Opens {τ : Type} (v : V) (t : τ) (w : World) (s : S) (y : R ((Ats × τ) ⊕ V)) : Prop := (∀ l, itemsU v = some l → y = (.ok (.inl (.items l, t)), s)) ∧
  (itemsU v = none → (plain v = true → y = (.error (iterX v), s)) ∧ (¬plain v = true → On (w.ask "iter" [v] s) y fun it s => y = (.ok (.inl (.iter it, t)), s)))
theorem opens_iff {τ : Type} {v} {t : τ} {w s y} : Opens v t w s y ↔ y = opens v t w s := by
  unfold Opens opens; rw [opt_iff]; cases itemsU v with
  | some l => exact Iff.rfl
  | none => dsimp only; rw [ite_run]; exact if_iff Iff.rfl (by rw [bind_run]; exact on_iff fun _ _ => Iff.rfl)
/-- One turn: what stands before the loop, one member, or what stands behind it -/
def turnM {τ : Type} (pre : M ((Ats × τ) ⊕ V)) (body : τ → V → M τ) (fin : τ → M V) : Ats × τ → M ((Ats × τ) ⊕ V)
  | (.start, _) => pre
  | (.items [], t) => do return .inr (← fin t)
  | (.items (x :: l), t) => do return .inl (.items l, ← body t x)
  | (.iter it, t) => do match ← tryE (call "next" [it]) ["StopIteration"] with | .inl _ => return .inr (← fin t) | .inr x => do return .inl (.iter it, ← body t x)
def TurnAt {τ : Type} (Pre : World → S → R ((Ats × τ) ⊕ V) → Prop) (Body : τ → V → World → S → R ((Ats × τ) ⊕ V) → (τ → S → Prop) → Prop) (Fin : τ → World → S → R ((Ats × τ) ⊕ V) → (V → S → Prop) → Prop) (w : World) (c : Ats × τ) (s : S) (y : R ((Ats × τ) ⊕ V)) : Prop :=
  (c.1 = .start → Pre w s y) ∧ (c.1 = .items [] → Fin c.2 w s y fun r s => y = (.ok (.inr r), s)) ∧
  (∀ x l, c.1 = .items (x :: l) → Body c.2 x w s y fun t s => y = (.ok (.inl (.items l, t)), s)) ∧
  ∀ it, c.1 = .iter it → Or (w.ask "next" [it] s) ["StopIteration"] y (fun _ s => Fin c.2 w s y fun r s => y = (.ok (.inr r), s)) fun x s => Body c.2 x w s y fun t s => y = (.ok (.inl (.iter it, t)), s)
theorem turn_iff {τ : Type} {Pre Body Fin} {pre : M ((Ats × τ) ⊕ V)} {body : τ → V → M τ} {fin : τ → M V} (hp : ∀ w s y, Pre w s y ↔ y = pre w s)
    (hb : ∀ t x w s y K k, (∀ t s, K t s ↔ y = k t s) → (Body t x w s y K ↔ y = Then (body t x w s) k)) (hf : ∀ t w s y K k, (∀ v s, K v s ↔ y = k v s) → (Fin t w s y K ↔ y = Then (fin t w s) k)) :
    ∀ w c s y, TurnAt Pre Body Fin w c s y ↔ y = turnM pre body fin c w s := by
  intro w ⟨c, t⟩ s y; unfold TurnAt; dsimp only
  rcases c with _ | (_ | ⟨x, l⟩) | it
  · exact Iff.trans ⟨fun l => l.1 rfl, fun l => ⟨fun _ => l, fun q => (by cases q), fun _ _ q => (by cases q), fun _ q => by cases q⟩⟩ (hp _ _ _)
  · refine Iff.trans ⟨fun l => l.2.1 rfl, fun l => ⟨fun q => (by cases q), fun _ => l, fun _ _ q => (by cases q), fun _ q => by cases q⟩⟩ ?_
    unfold turnM; dsimp only; rw [bind_run]; exact hf _ _ _ _ _ _ fun _ _ => Iff.rfl
  · refine Iff.trans ⟨fun k => k.2.2.1 x l rfl, fun k => ⟨fun q => (by cases q), fun q => (by cases q), fun _ _ q => (by cases q; exact k), fun _ q => by cases q⟩⟩ ?_
    unfold turnM; dsimp only; rw [bind_run]; exact hb _ _ _ _ _ _ _ fun _ _ => Iff.rfl
  · refine Iff.trans ⟨fun k => k.2.2.2 it rfl, fun k => ⟨fun q => (by cases q), fun q => (by cases q), fun _ _ q => (by cases q), fun _ q => by cases q; exact k⟩⟩ ?_
    unfold turnM; dsimp only; rw [bind_run, tryE_run]; refine or_iff (fun _ _ => ?_) fun _ _ => ?_ <;> dsimp only <;> rw [bind_run]
    · exact hf _ _ _ _ _ _ fun _ _ => Iff.rfl
    · exact hb _ _ _ _ _ _ _ fun _ _ => Iff.rfl
/-- `self.suiteClass`, TestSuite when neither a subclass nor the object has another -/
def suiteC : M V := orClass "self.suiteClass" (cls "TestSuite")
def SuiteC (s : S) (K : V → Prop) : Prop := OrClass s "self.suiteClass" (cls "TestSuite") K
theorem suiteC_iff {β : Type} {w} {s : S} {y : R β} {K} {k : V → S → R β} (h : ∀ v, K v ↔ y = k v s) : SuiteC s K ↔ y = Then (suiteC w s) k := orClass_iff h
/-- `self.errors.append(text)` -/
def addErr (c : T) (t : V) : M Unit := appendTo "self.errors" (noField c "errors") t
def AddErr {β : Type} (c : T) (t : V) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := AppendTo "self.errors" (noField c "errors") t w s y K
theorem addErr_iff {β : Type} {c t w s} {y : R β} {K} {k : Unit → S → R β} (h : ∀ s, K s ↔ y = k () s) : AddErr c t w s y K ↔ y = Then (addErr c t w s) k := appendTo_iff h

/-! ### Tests that stand for what failed -/
/-- The suite with the one test, and the text. -/
def mkTest (m e sc msg : V) : M (V × V) := do let t ← call "_FailedTest" [m, e]; return (← callV sc [V.list [t]], msg)
def MkTest {β : Type} (m e sc msg : V) (w : World) (s : S) (y : R β) (K : V × V → S → Prop) : Prop := On (w.ask "_FailedTest" [m, e] s) y fun t s => Called sc [V.list [t]] [] w s y fun r s => K (r, msg) s
theorem mkTest_iff {β : Type} {m e sc msg w s} {y : R β} {K} {k : V × V → S → R β} (h : ∀ r s, K r s ↔ y = k r s) : MkTest m e sc msg w s y K ↔ y = Then (mkTest m e sc msg w s) k := by
  unfold MkTest mkTest; simp only [bind_run, then_then]; exact on_iff fun _ _ => called_iff fun _ _ => h _ _
def importX (t : T) : X := builtinX "ImportError" [] t
/-- cur is the exception that is being handled: format_exc looks at it, though nobody gives it. -/
def mkImport (name sc cur : V) : M (V × V) := do
  let n ← strM name
  let f ← strM (← call "traceback.format_exc" [cur])
  let t := cs "Failed to import test module: " ++ (n ++ (cs "\n" ++ f))
  mkTest name (excObj (importX t)) sc (.str t)
def MkImport {β : Type} (name sc cur : V) (w : World) (s : S) (y : R β) (K : V × V → S → Prop) : Prop := Str name w s y fun n s => On (w.ask "traceback.format_exc" [cur] s) y fun f s => Str f w s y fun f s =>
  MkTest name (excObj (importX (cs "Failed to import test module: " ++ (n ++ (cs "\n" ++ f))))) sc (.str (cs "Failed to import test module: " ++ (n ++ (cs "\n" ++ f)))) w s y K
theorem mkImport_iff {β : Type} {n sc c w s} {y : R β} {K} {k : V × V → S → R β} (h : ∀ r s, K r s ↔ y = k r s) : MkImport n sc c w s y K ↔ y = Then (mkImport n sc c w s) k := by
  unfold MkImport mkImport; simp only [bind_run, then_then]; exact str_iff fun _ _ => on_iff fun _ _ => str_iff fun _ _ => mkTest_iff h
def mkLoad (name exc sc cur : V) : M (V × V) := do
  let f ← strM (← call "traceback.format_exc" [cur])
  mkTest name exc sc (.str (cs "Failed to call load_tests:\n" ++ f))
def MkLoad {β : Type} (name exc sc cur : V) (w : World) (s : S) (y : R β) (K : V × V → S → Prop) : Prop := On (w.ask "traceback.format_exc" [cur] s) y fun f s => Str f w s y fun f s => MkTest name exc sc (.str (cs "Failed to call load_tests:\n" ++ f)) w s y K
theorem mkLoad_iff {β : Type} {n e sc c w s} {y : R β} {K} {k : V × V → S → R β} (h : ∀ r s, K r s ↔ y = k r s) : MkLoad n e sc c w s y K ↔ y = Then (mkLoad n e sc c w s) k := by
  unfold MkLoad mkLoad; simp only [bind_run, then_then]; exact on_iff fun _ _ => str_iff fun _ _ => mkTest_iff h
/-- A function of the module that gives the pair -/
def paired (m : M (V × V)) : M V := do let r ← m; return V.list [r.1, r.2]
def Pair (y : R V) (r : V × V) (s : S) : Prop := y = (.ok (V.list [r.1, r.2]), s)
/-- `with str(exception)` as the reason, a class ModuleSkipped is made whose one method, named methodname, skips. -/
def mkSkipped (m exc sc : V) : M V := do
  let t ← strM exc
  let d ← call "case.skip" [.str t]
  let f ← callV d [cls "testSkipped"]
  let c ← call "type" [st "ModuleSkipped", V.list [cls "TestCase"], .dict (V.list [V.list [m, f]])]
  let i ← callV c [m]
  callV sc [V.list [i]]
def MkSkippedAt (m exc sc : V) (w : World) (s : S) (y : R V) : Prop := Str exc w s y fun t s => On (w.ask "case.skip" [.str t] s) y fun d s => Called d [cls "testSkipped"] [] w s y fun f s =>
  On (w.ask "type" [st "ModuleSkipped", V.list [cls "TestCase"], .dict (V.list [V.list [m, f]])] s) y fun c s => Called c [m] [] w s y fun i s => Called sc [V.list [i]] [] w s y fun r s => y = (.ok r, s)
theorem mkSkipped_iff {m e sc w s y} : MkSkippedAt m e sc w s y ↔ y = mkSkipped m e sc w s := by
  unfold MkSkippedAt mkSkipped; simp only [bind_run]
  refine str_iff fun _ _ => on_iff fun _ _ => called_iff fun _ _ => on_iff fun _ _ => called_iff fun _ _ => ?_
  rw [called_iff (k := fun r s => (.ok r, s)) fun _ _ => Iff.rfl, then_pure]
def splitExt (path : V) : M V := do firstU (← call "os.path.splitext" [path])
def SplitExtAt (path : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "os.path.splitext" [path] s) y fun r s => FirstU r w s y fun v s => y = (.ok v, s)
theorem splitExt_iff {p w s y} : SplitExtAt p w s y ↔ y = splitExt p w s := by
  unfold SplitExtAt splitExt; rw [bind_run]; refine on_iff fun _ _ => ?_
  rw [firstU_iff (k := fun r s => (.ok r, s)) fun _ _ => Iff.rfl, then_pure]

/-! ### _FailedTest -/
def failedInit (m e : V) : M V := do set "self._exception" e; let _ ← call "super().__init__" [m]; return .none
def FailedInitAt (m e : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "super().__init__" [m] (s.put [(cs "self._exception", e)])) y fun _ s => y = (.ok .none, s)
theorem failedInit_iff {m e w s y} : FailedInitAt m e w s y ↔ y = failedInit m e w s := by unfold FailedInitAt failedInit; simp only [bind_run, then_set, pure_run]; exact on_iff fun _ _ => Iff.rfl
/-- TestCase has no `__getattr__` itself. -/
def noSuperX : X := builtinX "AttributeError" [] (cs "'super' object has no attribute '__getattr__'")
def failedAttr (name : V) : M V := do
  if (← truthM (← neM name (← orClass "self._testMethodName" .none))) = true then raise noSuperX else return cls "testFailure"
def FailedAttr {β : Type} (name : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := OrClass s "self._testMethodName" .none fun m => NotSame name m w s y fun b s => Truth b w s y fun b s => (b = true → y = (.error noSuperX, s)) ∧ (¬b = true → K (cls "testFailure") s)
theorem failedAttr_iff {β : Type} {n w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : FailedAttr n w s y K ↔ y = Then (failedAttr n w s) k := by
  unfold FailedAttr failedAttr; simp only [bind_run, then_then, ite_run, then_ite, raise_run, pure_run, then_ok]
  exact orClass_iff fun _ => notSame_iff fun _ _ => truth_iff fun _ _ => if_iff Iff.rfl (h _ _)
/-- What `testFailure()` does. An _exception that is not there is looked for with `__getattr__`. -/
def testFailure : M V := fun w s => match s.attrs (cs "self._exception") with
  | some e => raiseAny e w s
  | none => Then (failedAttr (st "_exception") w s) fun e s => raiseAny e w s
def TestFailureAt (w : World) (s : S) (y : R V) : Prop := (∀ e, s.attrs (cs "self._exception") = some e → RaisedAny e s y) ∧ (s.attrs (cs "self._exception") = none → FailedAttr (st "_exception") w s y fun e s => RaisedAny e s y)
theorem raiseAny_iff {v w s} {y : R V} : RaisedAny v s y ↔ y = raiseAny v w s := by
  unfold RaisedAny raiseAny; cases asX v with
  | none => exact ⟨fun l => l.2 rfl, fun l => ⟨fun _ q => (by cases q), fun _ => l⟩⟩
  | some e => exact ⟨fun l => l.1 e rfl, fun l => ⟨fun _ q => (by cases q; exact l), fun q => by cases q⟩⟩
theorem testFailure_iff {w s y} : TestFailureAt w s y ↔ y = testFailure w s := by
  unfold TestFailureAt testFailure; cases s.attrs (cs "self._exception") with
  | some e => exact ⟨fun l => raiseAny_iff.1 (l.1 e rfl), fun l => ⟨fun _ q => (by cases q; exact raiseAny_iff.2 l), fun q => by cases q⟩⟩
  | none => exact ⟨fun l => (failedAttr_iff fun _ _ => raiseAny_iff).1 (l.2 rfl), fun l => ⟨fun _ q => (by cases q), fun _ => (failedAttr_iff fun _ _ => raiseAny_iff).2 l⟩⟩

/-! ### The tests of a class and of a module -/
def loaderInit : M V := do
  let _ ← call "super().__init__"
  set "self.errors" (← newM 0 .nil)
  set "self._loading_packages" (← newM 1 (V.list [cls "set"]))
  return .none
def LoaderInitAt (_ : Unit) (w : World) (s : S) (y : R V) : Prop := On (w.ask "super().__init__" [] s) y fun _ s => y = (.ok .none, (s.put [(cs "self.errors", newV s 0 .nil)]).put [(cs "self._loading_packages", newV s 1 (V.list [cls "set"]))])
theorem loaderInit_iff {u w s y} : LoaderInitAt u w s y ↔ y = loaderInit w s := by unfold LoaderInitAt loaderInit; simp only [bind_run]; exact on_iff fun _ _ => Iff.rfl
/-- The two classes of case.py that are loaded from nowhere -/
def IsBase (c : V) : Prop := c = cls "TestCase" ∨ c = cls "FunctionTestCase"
instance (c) : Decidable (IsBase c) := by unfold IsBase; infer_instance
/-- `map(f, v)`: v is asked for its iterator now, f is called by whoever takes the members. -/
def mapOf (f v : V) : M V := match itemsU v with
  | some _ => return V.list [cls "map", f, v]
  | none => if plain v = true then raise (iterX v) else do return V.list [cls "map", f, ← call "iter" [v]]
def MapOf (f v : V) (w : World) (s : S) (y : R V) (K : V → S → Prop) : Prop := (¬itemsU v = none → K (V.list [cls "map", f, v]) s) ∧
  (itemsU v = none → (plain v = true → y = (.error (iterX v), s)) ∧ (¬plain v = true → On (w.ask "iter" [v] s) y fun i s => K (V.list [cls "map", f, i]) s))
theorem mapOf_iff {f v w s} {y : R V} {K} {k : V → S → R V} (h : ∀ v s, K v s ↔ y = k v s) : MapOf f v w s y K ↔ y = Then (mapOf f v w s) k := by
  unfold MapOf mapOf; cases itemsU v with
  | some l => exact ⟨fun l => (h _ _).1 (l.1 (by simp)), fun l => ⟨fun _ => (h _ _).2 l, fun q => by cases q⟩⟩
  | none =>
    dsimp only; rw [ite_run, then_ite]
    refine Iff.trans ⟨fun l => l.2 rfl, fun l => ⟨fun q => absurd rfl q, fun _ => l⟩⟩ (if_iff Iff.rfl ?_)
    simp only [bind_run, then_then, pure_run, then_ok]; exact on_iff fun _ _ => h _ _
def notSuiteX : X := typeX (cs "Test cases should not be derived from TestSuite. Maybe you meant to derive from TestCase?")
/-- The names of the tests of a class -/
def namesFor (c : V) : M V :=
  if IsBase c then return listV [] else do
    if (← isA "inspect.isabstract" [c]) = true then return listV [] else do
      let n ← call "self.getTestCaseNames" [c]
      if (← truthM n) = true then return n else if (← hasM c "runTest") = true then return listV [st "runTest"] else return n
def NamesFor (c : V) (w : World) (s : S) (y : R V) (K : V → S → Prop) : Prop := (IsBase c → K (listV []) s) ∧ (¬IsBase c → IsA "inspect.isabstract" [c] w s y fun b s => (b = true → K (listV []) s) ∧
  (¬b = true → On (w.ask "self.getTestCaseNames" [c] s) y fun n s => Truth n w s y fun b s => (b = true → K n s) ∧ (¬b = true → Has c "runTest" w s y fun b s => (b = true → K (listV [st "runTest"]) s) ∧ (¬b = true → K n s))))
theorem namesFor_iff {c w s} {y : R V} {K} {k : V → S → R V} (h : ∀ v s, K v s ↔ y = k v s) : NamesFor c w s y K ↔ y = Then (namesFor c w s) k := by
  unfold NamesFor namesFor; simp only [ite_run, then_ite, bind_run, then_then, pure_run, then_ok]
  exact if_iff (h _ _) (isA_iff fun _ _ => if_iff (h _ _) (on_iff fun _ _ => truth_iff fun _ _ => if_iff (h _ _) (has_iff fun _ _ => if_iff (h _ _) (h _ _))))
def fromTestCase (c : V) : M V := do
  if (← isA "issubclass" [c, cls "TestSuite"]) = true then raise notSuiteX else do
    let n ← namesFor c
    let sc ← suiteC
    let m ← mapOf c n
    callV sc [m]
def FromTestCaseAt (c : V) (w : World) (s : S) (y : R V) : Prop := IsA "issubclass" [c, cls "TestSuite"] w s y fun b s => (b = true → y = (.error notSuiteX, s)) ∧
  (¬b = true → NamesFor c w s y fun n s => SuiteC s fun sc => MapOf c n w s y fun m s => Called sc [m] [] w s y fun r s => y = (.ok r, s))
theorem callV_iff {f a kw w s} {y : R V} : (Called f a kw w s y fun r s => y = (.ok r, s)) ↔ y = callV f a kw w s := by
  rw [called_iff (k := fun r s => (.ok r, s)) fun _ _ => Iff.rfl, then_pure]
theorem fromTestCase_iff {c w s y} : FromTestCaseAt c w s y ↔ y = fromTestCase c w s := by
  unfold FromTestCaseAt fromTestCase; simp only [bind_run, ite_run, raise_run]
  exact isA_iff fun _ _ => if_iff Iff.rfl (namesFor_iff fun _ _ => suiteC_iff fun _ => mapOf_iff fun _ _ => callV_iff)
/-- `isinstance(o, type) and issubclass(o, case.TestCase) and o not in (case.TestCase, case.FunctionTestCase)` -/
def testClass (o : V) : M Bool := do
  if (← isA "isinstance" [o, cls "type"]) = true then do
    if (← isA "issubclass" [o, cls "TestCase"]) = true then return decide (¬IsBase o) else return false
  else return false
def TestClass {β : Type} (o : V) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := IsA "isinstance" [o, cls "type"] w s y fun b s => (b = true → IsA "issubclass" [o, cls "TestCase"] w s y fun b s =>
  (b = true → (¬IsBase o → K true s) ∧ (¬¬IsBase o → K false s)) ∧ (¬b = true → K false s)) ∧ (¬b = true → K false s)
theorem testClass_iff {β : Type} {o w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ b s, K b s ↔ y = k b s) : TestClass o w s y K ↔ y = Then (testClass o w s) k := by
  unfold TestClass testClass; simp only [bind_run, then_then, ite_run, then_ite, pure_run, then_ok]
  exact isA_iff fun _ _ => if_iff (isA_iff fun _ _ => if_iff (dec_iff h) (h _ _)) (h _ _)
/-- The tests of the classes that a module has under the names l, in this order -/
def classesOf (m : V) : List V → List V → M (List V)
  | [], acc => return acc
  | n :: l, acc => do
    let n ← strM n
    let o ← readN m n
    if (← testClass o) = true then do
      if (← isA "inspect.isabstract" [o]) = true then classesOf m l acc else do
        let t ← call "self.loadTestsFromTestCase" [o]
        classesOf m l (acc ++ [t])
    else classesOf m l acc
def ClassesOf (m : V) (w : World) (y : R V) (K : List V → S → Prop) : List V → List V → S → Prop
  | [], acc, s => K acc s
  | n :: l, acc, s => Str n w s y fun n s => ReadN m n w s y fun o s => TestClass o w s y fun b s => (b = true → IsA "inspect.isabstract" [o] w s y fun b s => (b = true → ClassesOf m w y K l acc s) ∧
      (¬b = true → On (w.ask "self.loadTestsFromTestCase" [o] s) y fun t s => ClassesOf m w y K l (acc ++ [t]) s)) ∧ (¬b = true → ClassesOf m w y K l acc s)
theorem classesOf_iff {m w} {y : R V} {K} {k : List V → S → R V} (h : ∀ v s, K v s ↔ y = k v s) : ∀ {l acc s}, ClassesOf m w y K l acc s ↔ y = Then (classesOf m l acc w s) k
  | [], _, _ => h _ _
  | n :: l, _, _ => by
    unfold ClassesOf classesOf; simp only [bind_run, then_then, ite_run, then_ite]
    exact str_iff fun _ _ => readN_iff fun _ _ => testClass_iff fun _ _ => if_iff (isA_iff fun _ _ => if_iff (classesOf_iff h) (on_iff fun _ _ => classesOf_iff h)) (classesOf_iff h)
/-- `load_tests(self, tests, pattern)`; an Exception becomes a test that fails, and a text in errors. -/
def loadTests (c : T) (m f tests pattern : V) : M V := do
  match ← tryE (callV f [me, tests, pattern]) ["Exception"] with
  | .inr r => return r
  | .inl e => do
    let n ← readP m "__name__"
    let sc ← suiteC
    let r ← mkLoad n (excObj e) sc (excObj e)
    addErr c r.2
    return r.1
/-- What `f(...)` gives, and what an exception of the classes c does; it may come from the value f itself, which is not callable. -/
def TriedCall (f : V) (args : List V) (c : List String) (w : World) (s : S) (y : R V) (H : X → S → Prop) (K : V → S → Prop) : Prop := ∀ x, (Called f args [] w s x fun r s => x = (.ok r, s)) → Or x c y H K
theorem triedCall_iff {f a c w s y H K} {k : X ⊕ V → S → R V} (h1 : ∀ e s, H e s ↔ y = k (.inl e) s) (h : ∀ v s, K v s ↔ y = k (.inr v) s) : TriedCall f a c w s y H K ↔ y = Then (tryE (callV f a) c w s) k := by
  unfold TriedCall; rw [tryE_run]; exact (one_iff fun _ => callV_iff).trans (or_iff h1 h)
def LoadTests (c : T) (m f tests pattern : V) (w : World) (s : S) (y : R V) : Prop := TriedCall f [me, tests, pattern] ["Exception"] w s y
  (fun e s => ReadP m "__name__" w s y fun n s => SuiteC s fun sc => MkLoad n (excObj e) sc (excObj e) w s y fun r s => AddErr c r.2 w s y fun s => y = (.ok r.1, s)) fun r s => y = (.ok r, s)
theorem loadTests_iff {c m f t p w s y} : LoadTests c m f t p w s y ↔ y = loadTests c m f t p w s := by
  unfold LoadTests loadTests; rw [bind_run]; refine triedCall_iff (fun e s => ?_) fun _ _ => Iff.rfl
  dsimp only; simp only [bind_run]; exact readP_iff fun _ _ => suiteC_iff fun _ => mkLoad_iff fun _ _ => addErr_iff fun _ => Iff.rfl
def fromModule (c : T) (m : V) (pattern : Option V) : M V := do
  let l ← iterM (← call "dir" [m])
  let tests ← classesOf m l []
  let f ← getOr m "load_tests" .none
  let sc ← suiteC
  let tests ← callV sc [listV tests]
  if f = .none then return tests else loadTests c m f tests (dflt pattern .none)
def FromModuleAt (c : T) (m : V) (pattern : Option V) (w : World) (s : S) (y : R V) : Prop := ∀ p, Arg pattern .none p → On (w.ask "dir" [m] s) y fun d s => Iter d w s y fun l s => ClassesOf m w y (fun tests s => GetOr m "load_tests" .none w s y fun f s =>
  SuiteC s fun sc => Called sc [listV tests] [] w s y fun tests s => (f = .none → y = (.ok tests, s)) ∧ (¬f = .none → LoadTests c m f tests p w s y)) l [] s
theorem fromModule_iff {c m p w s y} : FromModuleAt c m p w s y ↔ y = fromModule c m p w s := by
  unfold FromModuleAt fromModule; refine (one_iff fun _ => arg_iff).trans ?_; simp only [bind_run, ite_run, pure_run]
  exact on_iff fun _ _ => iter_iff fun _ _ => classesOf_iff fun _ _ => getOr_iff fun _ _ => suiteC_iff fun _ => called_iff fun _ _ => if_iff Iff.rfl loadTests_iff

/-! ### The names of the tests of a class -/
def anyFits (full : T) : List V → M Bool
  | [] => return false
  | p :: l => do if (← truthM (← noStopM (call "fnmatchcase" [.str full, p]))) = true then return true else anyFits full l
def AnyFits (full : T) (w : World) (x : R Bool) : List V → S → Prop
  | [], s => x = (.ok false, s)
  | p :: l, s => ∀ z, NoStop (w.ask "fnmatchcase" [.str full, p] s) z → On z x fun b s => Truth b w s x fun b s => (b = true → x = (.ok true, s)) ∧ (¬b = true → AnyFits full w x l s)
theorem anyFits_iff {f w} {x : R Bool} : ∀ {l s}, AnyFits f w x l s ↔ x = anyFits f l w s
  | [], _ => Iff.rfl
  | p :: l, s => by
    unfold AnyFits anyFits; simp only [bind_run, ite_run, pure_run]
    exact (one_iff fun _ => noStop_iff).trans (on_iff fun _ _ => truth_iff fun _ _ => if_iff Iff.rfl anyFits_iff)
/-- shouldIncludeMethod(attrname) for the class c -/
def included (c : V) (a : T) : M Bool := do
  let pre ← orClass "self.testMethodPrefix" (st "test")
  if (← edgeM "startswith" (.str a) pre) = true then do
    let f ← readN c a
    if (← isA "callable" [f]) = true then do
      let m ← readP c "__module__"
      let q ← readP c "__qualname__"
      let m ← strM m
      let q ← strM q
      let l ← orClass "self.testNamePatterns" .none
      if l = .none then return true else do anyFits (m ++ (cs "." ++ (q ++ (cs "." ++ a)))) (← iterM l)
    else return false
  else return false
def IncludedAt (c : V) (a : T) (w : World) (s : S) (x : R Bool) : Prop := OrClass s "self.testMethodPrefix" (st "test") fun pre => EdgeAt "startswith" (.str a) pre w s x fun b s => (b = true → ReadN c a w s x fun f s =>
  IsA "callable" [f] w s x fun b s => (b = true → ReadP c "__module__" w s x fun m s => ReadP c "__qualname__" w s x fun q s => Str m w s x fun m s => Str q w s x fun q s => OrClass s "self.testNamePatterns" .none fun l =>
    (l = .none → x = (.ok true, s)) ∧ (¬l = .none → Iter l w s x fun l s => AnyFits (m ++ (cs "." ++ (q ++ (cs "." ++ a)))) w x l s)) ∧ (¬b = true → x = (.ok false, s))) ∧ (¬b = true → x = (.ok false, s))
theorem included_iff {c a w s x} : IncludedAt c a w s x ↔ x = included c a w s := by
  unfold IncludedAt included; simp only [bind_run, ite_run, pure_run]
  exact orClass_iff fun _ => edgeAt_iff fun _ _ => if_iff (readN_iff fun _ _ => isA_iff fun _ _ => if_iff (readP_iff fun _ _ => readP_iff fun _ _ => str_iff fun _ _ => str_iff fun _ _ => orClass_iff fun _ => if_iff Iff.rfl (iter_iff fun _ _ => anyFits_iff)) Iff.rfl) Iff.rfl
/-- `list(filter(shouldIncludeMethod, l))`: a StopIteration out of the function is taken for the end of the list. -/
def chosen (c : V) : List V → List T → M (List T)
  | [], acc => return acc
  | a :: l, acc => do
    let a ← strM a
    match ← tryE (included c a) ["StopIteration"] with
    | .inl _ => return acc
    | .inr b => chosen c l (if b = true then acc ++ [a] else acc)
def Chosen (c : V) (w : World) (y : R V) (K : List T → S → Prop) : List V → List T → S → Prop
  | [], acc, s => K acc s
  | a :: l, acc, s => Str a w s y fun a s => ∀ x, IncludedAt c a w s x → Or x ["StopIteration"] y (fun _ s => K acc s) fun b s => Chosen c w y K l (if b = true then acc ++ [a] else acc) s
theorem chosen_iff {c w} {y : R V} {K} {k : List T → S → R V} (h : ∀ v s, K v s ↔ y = k v s) : ∀ {l acc s}, Chosen c w y K l acc s ↔ y = Then (chosen c l acc w s) k
  | [], _, _ => h _ _
  | a :: l, _, _ => by
    unfold Chosen chosen; simp only [bind_run, then_then, tryE_run]
    refine str_iff fun _ _ => (one_iff fun _ => included_iff).trans ?_
    rw [then_else]; exact or_iff (fun _ _ => h _ _) fun _ _ => chosen_iff h
/-- r has the members of l, none of them before one that is smaller by its code points. -/
def Sorted (l r : List T) : Prop := r.Perm l ∧ r.Pairwise fun a b => ¬b < a
def insertName (a : T) : List T → List T | [] => [a] | b :: l => if b < a then b :: insertName a l else a :: b :: l
def sortNames : List T → List T | [] => [] | a :: l => insertName a (sortNames l)
theorem insertName_perm {a : T} : ∀ {l}, (insertName a l).Perm (a :: l)
  | [] => .refl _
  | b :: l => by
    unfold insertName; split
    · exact (insertName_perm.cons b).trans (.swap ..)
    · exact .refl _
theorem insertName_sorted {a : T} : ∀ {l : List T}, (l.Pairwise fun a b => ¬b < a) → (insertName a l).Pairwise fun a b => ¬b < a
  | [], _ => List.pairwise_singleton ..
  | b :: l, h => by
    have ⟨h1, h2⟩ := List.pairwise_cons.1 h
    unfold insertName; split
    · rename_i q
      refine List.pairwise_cons.2 ⟨fun c hc => ?_, insertName_sorted h2⟩
      rcases List.mem_cons.1 (insertName_perm.mem_iff.1 hc) with rfl | hc
      · exact List.lt_asymm q
      · exact h1 c hc
    · rename_i q
      refine List.pairwise_cons.2 ⟨fun c hc => ?_, h⟩
      rcases List.mem_cons.1 hc with rfl | hc
      · exact q
      · exact List.le_trans (α := Nat) q (h1 c hc)
theorem sortNames_is : ∀ l, Sorted l (sortNames l)
  | [] => ⟨.refl _, .nil⟩
  | a :: l => ⟨insertName_perm.trans ((sortNames_is l).1.cons a), insertName_sorted (sortNames_is l).2⟩
theorem sorted_iff {l r : List T} : Sorted l r ↔ r = sortNames l :=
  ⟨fun h => List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => List.le_antisymm (α := Nat) h1 h2) h.2 (sortNames_is l).2 (h.1.trans (sortNames_is l).1.symm), fun h => h ▸ sortNames_is l⟩
def testNames (c : V) : M V := do
  let l ← iterM (← call "dir" [c])
  let l ← chosen c l []
  let f ← orClass "self.sortTestMethodsUsing" (cls "three_way_cmp")
  if (← truthM f) = true then do
    let f ← orClass "self.sortTestMethodsUsing" (cls "three_way_cmp")
    if f = cls "three_way_cmp" then return listV ((sortNames l).map .str) else do
      let k ← call "functools.cmp_to_key" [f]
      let r ← call "list.sort" [listV (l.map .str)] [(cs "key", k)]
      return listV (← listU r)
  else return listV (l.map .str)
def TestNamesAt (c : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "dir" [c] s) y fun d s => Iter d w s y fun l s => Chosen c w y (fun l s => OrClass s "self.sortTestMethodsUsing" (cls "three_way_cmp") fun f => Truth f w s y fun b s =>
  (b = true → OrClass s "self.sortTestMethodsUsing" (cls "three_way_cmp") fun f => (f = cls "three_way_cmp" → ∀ r, Sorted l r → y = (.ok (listV (r.map .str)), s)) ∧ (¬f = cls "three_way_cmp" → On (w.ask "functools.cmp_to_key" [f] s) y fun k s =>
    On (w.ask "list.sort" [listV (l.map .str)] s [(cs "key", k)]) y fun r s => IsList r s y fun r => y = (.ok (listV r), s))) ∧ (¬b = true → y = (.ok (listV (l.map .str)), s))) l [] s
theorem testNames_iff {c w s y} : TestNamesAt c w s y ↔ y = testNames c w s := by
  unfold TestNamesAt testNames; simp only [bind_run, ite_run, pure_run]
  exact on_iff fun _ _ => iter_iff fun _ _ => chosen_iff fun _ _ => orClass_iff fun _ => truth_iff fun _ _ => if_iff (orClass_iff fun _ => if_iff ⟨fun h => h _ (sorted_iff.2 rfl), fun h r q => by rw [sorted_iff.1 q]; exact h⟩ (on_iff fun _ _ => on_iff fun _ _ => list_iff fun _ => Iff.rfl)) Iff.rfl
/-- For two texts, three_way_cmp of util.py is above 0 for just the pairs that Sorted forbids. -/
theorem sorted_cmp {a b : T} {w s} : (∃ n : Int, threeWay (.str a) (.str b) w s = (.ok (.int n), s) ∧ (0 < n ↔ b < a)) := by
  by_cases h1 : b < a <;> by_cases h2 : a < b
  · exact absurd h2 (List.lt_asymm h1)
  · exact ⟨1, by simp [threeWay, cmpM, numOf, bind_run, pure_run, Then, rel, h1, h2, minusM], by simp [h1]⟩
  · exact ⟨-1, by simp [threeWay, cmpM, numOf, bind_run, pure_run, Then, rel, h1, h2, minusM], by simp [h1]⟩
  · exact ⟨0, by simp [threeWay, cmpM, numOf, bind_run, pure_run, Then, rel, h1, h2, minusM], by simp [h1]⟩
end PyLean.TextLibs.Pdb.Out.Dt.Ut
