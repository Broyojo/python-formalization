import PyLean.TextLibs.Ut.Suite

/-! Lib/unittest/suite.py, second part: TestSuite with the fixtures of classes and modules (:92-337), with its laws. A class that is a type of the interpreter (that of None or of an int) is known by its name; the class of an object is asked. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### Small steps -/
def builtin : V → Bool | .meth _ => true | _ => false
/-- `o.__class__` -/
def classOf (o : V) : M V := if plain o = true then return .meth (typeName o) else readA o "__class__"
def ClassOf {β : Type} (o : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (plain o = true → K (.meth (typeName o)) s) ∧ (¬plain o = true → On (w.ask "getattr" [o, .str (cs "__class__")] s) y K)
theorem classOf_iff {β : Type} {o w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : ClassOf o w s y K ↔ y = Then (classOf o w s) k := by
  unfold ClassOf classOf; rw [ite_run, then_ite]; exact if_iff (h _ _) (on_iff h)
/-- `getattr(c, n, d)`: a type of the interpreter has none of these attributes. -/
def getK (c : V) (n : String) (d : V) : M V := if builtin c = true then return d else getOr c n d
def GetK {β : Type} (c : V) (n : String) (d : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (builtin c = true → K d s) ∧ (¬builtin c = true → GetOr c n d w s y K)
theorem getK_iff {β : Type} {c n d w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : GetK c n d w s y K ↔ y = Then (getK c n d w s) k := by
  unfold GetK getK; rw [ite_run, then_ite]; exact if_iff (h _ _) (getOr_iff h)
/-- `c.__module__` -/
def moduleOf (c : V) : M V := if builtin c = true then return st "builtins" else readP c "__module__"
def ModuleOf {β : Type} (c : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (builtin c = true → K (.str (cs "builtins")) s) ∧ (¬builtin c = true → ReadP c "__module__" w s y K)
theorem moduleOf_iff {β : Type} {c w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : ModuleOf c w s y K ↔ y = Then (moduleOf c w s) k := by
  unfold ModuleOf moduleOf; rw [ite_run, then_ite]; exact if_iff (h _ _) (readP_iff h)
/-- `a == b`, where values and types of the interpreter are compared here -/
def known (v : V) : Bool := plain v || builtin v
def sameK (a b : V) : M V := if known a = true ∧ known b = true then return .bool (sameV a b) else call "==" [a, b]
def SameK {β : Type} (a b : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (known a = true ∧ known b = true → (Same a b → K (.bool true) s) ∧ (¬Same a b → K (.bool false) s)) ∧ (¬(known a = true ∧ known b = true) → On (w.ask "==" [a, b] s) y K)
theorem sameK_iff {β : Type} {a b w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : SameK a b w s y K ↔ y = Then (sameK a b w s) k := by
  unfold SameK sameK; rw [ite_run, then_ite]; refine if_iff ?_ (on_iff h)
  rw [same_v, pure_run, then_ok]
  cases sameV a b with
  | true => exact ⟨fun l => (h _ _).1 (l.1 rfl), fun l => ⟨fun _ => (h _ _).2 l, fun q => absurd rfl q⟩⟩
  | false => exact ⟨fun l => (h _ _).1 (l.2 (by decide)), fun l => ⟨fun q => (by cases q), fun _ => (h _ _).2 l⟩⟩
/-- `c._classSetupFailed = b`, without the TypeError of a type that cannot be changed -/
def markClass (c : V) (b : Bool) : M Unit := if builtin c = true then return () else do match ← tryE (setV c "_classSetupFailed" (.bool b)) ["TypeError"] with | .inl _ => return () | .inr _ => return ()
def MarkClass {β : Type} (c : V) (b : Bool) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := (builtin c = true → K s) ∧ (¬builtin c = true → (plain c = true → y = (.error (noSetOf c "_classSetupFailed"), s)) ∧
  (¬plain c = true → Or (w.ask "setattr" [c, .str (cs "_classSetupFailed"), .bool b] s) ["TypeError"] y (fun _ s => K s) fun _ s => K s))
theorem markClass_iff {β : Type} {c b w s} {y : R β} {K} {k : Unit → S → R β} (h : ∀ s, K s ↔ y = k () s) : MarkClass c b w s y K ↔ y = Then (markClass c b w s) k := by
  unfold MarkClass markClass; rw [ite_run, then_ite]; refine if_iff (h _) ?_
  rw [bind_run, then_then, tryE_run]; unfold setV; rw [ite_run]
  by_cases hp : plain c = true
  · rw [if_pos hp]; exact ⟨fun l => l.1 hp, fun l => ⟨fun _ => l, fun q => absurd hp q⟩⟩
  · rw [if_neg hp]; refine Iff.trans ⟨fun l => l.2 hp, fun l => ⟨fun q => absurd q hp, fun _ => l⟩⟩ (or_iff (fun _ _ => h _) fun _ _ => h _)
/-- `try: f() except Exception as e`: the exception, or none; that f cannot be called is one too. -/
def tryCall (f : V) : M (Option X) := do match ← tryE (callV f) ["Exception"] with | .inl e => return some e | .inr _ => return none
def TryCall {β : Type} (f : V) (w : World) (s : S) (y : R β) (H : X → S → Prop) (K : S → Prop) : Prop := (plain f = true → H (notCallable f) s) ∧ (¬plain f = true → Or (w.ask "()" [f] s) ["Exception"] y H fun _ s => K s)
theorem tryCall_iff {β : Type} {f w s} {y : R β} {H K} {k : Option X → S → R β} (h1 : ∀ e s, H e s ↔ y = k (some e) s) (h : ∀ s, K s ↔ y = k none s) : TryCall f w s y H K ↔ y = Then (tryCall f w s) k := by
  unfold TryCall tryCall; rw [bind_run, then_then, tryE_run]; unfold callV; rw [ite_run]
  by_cases hp : plain f = true
  · rw [if_pos hp]; exact ⟨fun l => (h1 _ _).1 (l.1 hp), fun l => ⟨fun _ => (h1 _ _).2 l, fun q => absurd hp q⟩⟩
  · rw [if_neg hp]; exact Iff.trans ⟨fun l => l.2 hp, fun l => ⟨fun q => absurd q hp, fun _ => l⟩⟩ (or_iff h1 fun _ _ => h _)
def debugging (result : V) : M Bool := do truthM (← call "isinstance" [result, cls "_DebugResult"])
def Debugging {β : Type} (result : V) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := On (w.ask "isinstance" [result, cls "_DebugResult"] s) y fun v s => Truth v w s y K
theorem debugging_iff {β : Type} {r w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Debugging r w s y K ↔ y = Then (debugging r w s) k := by
  unfold Debugging debugging; rw [bind_run, then_then]; exact on_iff fun _ _ => truth_iff h
/-- `self._createClassOrModuleLevelException(result, e, method, parent)` -/
def report (result e : V) (method : String) (parent : V) (kw : Names := []) : M Unit := do let _ ← call "self._createClassOrModuleLevelException" [result, e, st method, parent] kw; return ()
def Report {β : Type} (result e : V) (method : String) (parent : V) (kw : Names) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := On (w.ask "self._createClassOrModuleLevelException" [result, e, .str (cs method), parent] s kw) y fun _ s => K s
theorem report_iff {β : Type} {r e m p kw w s} {y : R β} {K} {k : Unit → S → R β} (h : ∀ s, K s ↔ y = k () s) : Report r e m p kw w s y K ↔ y = Then (report r e m p kw w s) k := by
  unfold Report report; rw [bind_run, then_then]; exact on_iff fun _ _ => h _
/-- `info[1]` for one of the tuples of tearDown_exceptions -/
def secondU (v : V) : M V := match zeroOf v with
  | .seq k l => match l[1]? with | some x => return x | none => raise (outOf k)
  | .pairs _ => raise badShape
  | .other => if plain v = true then raise (noItemX v) else call "[]" [v, .int 1]
def SecondU {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := match zeroOf v with
  | .seq _ (_ :: x :: _) => K x s
  | .seq k _ => y = (.error (outOf k), s)
  | .pairs _ => y = (.error badShape, s)
  | .other => (plain v = true → y = (.error (noItemX v), s)) ∧ (¬plain v = true → On (w.ask "[]" [v, .int 1] s) y K)
theorem secondU_iff {β : Type} {v w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : SecondU v w s y K ↔ y = Then (secondU v w s) k := by
  unfold SecondU secondU
  cases zeroOf v with
  | seq n l => rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> first | exact h _ _ | exact Iff.rfl
  | pairs l => exact Iff.rfl
  | other => dsimp only; rw [ite_run, then_ite]; exact if_iff Iff.rfl (on_iff h)
/-- `_call_if_exists(result, '_setupStdout')`, then m, then `finally: _call_if_exists(result, '_restoreStdout')` -/
def withOutput (result : V) (m : M V) : M V := do
  let _ ← call "_call_if_exists" [result, st "_setupStdout"]
  finally_ m (do let _ ← call "_call_if_exists" [result, st "_restoreStdout"]; return ())
/-- P is the law of what runs between the two. Its exception goes on when the output is given back; one of the giving back takes its place. -/
def WithOutput (result : V) (P : S → R V → Prop) (w : World) (s : S) (y : R V) : Prop := On (w.ask "_call_if_exists" [result, .str (cs "_setupStdout")] s) y fun _ s =>
  ∀ x, P s x → On (w.ask "_call_if_exists" [result, .str (cs "_restoreStdout")] x.2) y fun _ s => y = (x.1, s)
theorem withOutput_iff {r P m w s y} (h : ∀ s x, P s x ↔ x = m w s) : WithOutput r P w s y ↔ y = withOutput r m w s := by
  unfold WithOutput withOutput; rw [bind_run]; refine on_iff fun _ s => (one_iff fun _ => h _ _).trans ?_
  unfold finally_; rcases m w s with ⟨r, s'⟩
  dsimp only; rw [bind_run, then_then]; exact on_iff fun _ _ => Iff.rfl

/-! ### run and debug -/
/-- The fixtures in front of a test; true: the test is left out. -/
def fixtures (result test : V) : M Bool := do
  if (← truthM (← call "_isnotsuite" [test])) = true then do
    let _ ← call "self._tearDownPreviousClass" [test, result]
    let _ ← call "self._handleModuleFixture" [test, result]
    let _ ← call "self._handleClassSetUp" [test, result]
    let _ ← setV result "_previousTestClass" (← classOf test)
    if (← truthM (← getK (← classOf test) "_classSetupFailed" (.bool false))) = true then return true
    else truthM (← getOr result "_moduleSetUpFailed" (.bool false))
  else return false
def Fixtures {β : Type} (result test : V) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := On (w.ask "_isnotsuite" [test] s) y fun b s => Truth b w s y fun b s =>
  (b = true → On (w.ask "self._tearDownPreviousClass" [test, result] s) y fun _ s => On (w.ask "self._handleModuleFixture" [test, result] s) y fun _ s => On (w.ask "self._handleClassSetUp" [test, result] s) y fun _ s =>
    ClassOf test w s y fun c s => Put result "_previousTestClass" c w s y fun s => ClassOf test w s y fun c s => GetK c "_classSetupFailed" (.bool false) w s y fun f s => Truth f w s y fun f s =>
      (f = true → K true s) ∧ (¬f = true → GetOr result "_moduleSetUpFailed" (.bool false) w s y fun m s => Truth m w s y K)) ∧ (¬b = true → K false s)
theorem fixtures_iff {β : Type} {r t w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Fixtures r t w s y K ↔ y = Then (fixtures r t w s) k := by
  unfold Fixtures fixtures; simp only [bind_run, then_then, ite_run, then_ite, pure_run, then_ok]
  exact on_iff fun _ _ => truth_iff fun _ _ => if_iff (on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => classOf_iff fun _ _ => put_iff fun _ _ => classOf_iff fun _ _ => getK_iff fun _ _ => truth_iff fun _ _ => if_iff (h _ _) (getOr_iff fun _ _ => truth_iff h)) (h _ _)
def oneTest (result debug test : V) : M Unit := do
  if (← truthM debug) = true then do let _ ← meth test "debug"; return () else do let _ ← callV test [result]; return ()
def OneTest {β : Type} (result debug test : V) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := Truth debug w s y fun d s => (d = true → Meth test "debug" [] w s y fun _ s => K s) ∧ (¬d = true → Called test [result] [] w s y fun _ s => K s)
theorem oneTest_iff {β : Type} {r d t w s} {y : R β} {K} {k : Unit → S → R β} (h : ∀ s, K s ↔ y = k () s) : OneTest r d t w s y K ↔ y = Then (oneTest r d t w s) k := by
  unfold OneTest oneTest; simp only [bind_run, then_then, ite_run, then_ite, pure_run, then_ok]; exact truth_iff fun _ _ => if_iff (meth_iff fun _ _ => h _) (called_iff fun _ _ => h _)
def suiteTurns (result debug : V) : List V → Nat → M Unit
  | [], _ => return ()
  | t :: l, i => do
    if (← truthM (← readP result "shouldStop")) = true then return ()
    else if (← fixtures result t) = true then suiteTurns result debug l (i + 1)
    else do oneTest result debug t; cleanUp i; suiteTurns result debug l (i + 1)
def SuiteTurns {β : Type} (result debug : V) (w : World) (y : R β) (K : S → Prop) : List V → Nat → S → Prop
  | [], _, s => K s
  | t :: l, i, s => ReadP result "shouldStop" w s y fun b s => Truth b w s y fun b s => (b = true → K s) ∧ (¬b = true → Fixtures result t w s y fun out s =>
    (out = true → SuiteTurns result debug w y K l (i + 1) s) ∧ (¬out = true → OneTest result debug t w s y fun s => CleanUp i w s y fun s => SuiteTurns result debug w y K l (i + 1) s))
theorem suiteTurns_iff {β : Type} {r d w} {y : R β} {K} {k : Unit → S → R β} (h : ∀ s, K s ↔ y = k () s) : ∀ {l i s}, SuiteTurns r d w y K l i s ↔ y = Then (suiteTurns r d l i w s) k
  | [], _, _ => h _
  | t :: l, _, _ => by
    unfold SuiteTurns suiteTurns; simp only [bind_run, then_then, ite_run, then_ite, pure_run, then_ok]
    exact readP_iff fun _ _ => truth_iff fun _ _ => if_iff (h _) (fixtures_iff fun _ _ => if_iff (suiteTurns_iff h) (oneTest_iff fun _ => cleanUp_iff fun _ => suiteTurns_iff h))
def suiteRun (result : V) (debug : Option V) : M V := do
  if (← getOr result "_testRunEntered" (.bool false)) = .bool false then do
    let _ ← setV result "_testRunEntered" (.bool true)
    suiteTurns result (dflt debug (.bool false)) (← iterM me) 0
    let _ ← call "self._tearDownPreviousClass" [.none, result]
    let _ ← call "self._handleModuleTearDown" [result]
    let _ ← setV result "_testRunEntered" (.bool false)
    return result
  else do suiteTurns result (dflt debug (.bool false)) (← iterM me) 0; return result
/-- The run that is the first for this result ends the last class and the last module; one inside another does not. -/
def SuiteRunAt (result : V) (debug : Option V) (w : World) (s : S) (y : R V) : Prop := ∀ d, Arg debug (.bool false) d → GetOr result "_testRunEntered" (.bool false) w s y fun e s =>
  (e = .bool false → Put result "_testRunEntered" (.bool true) w s y fun s => Iter me w s y fun l s => SuiteTurns result d w y (fun s => On (w.ask "self._tearDownPreviousClass" [.none, result] s) y fun _ s => On (w.ask "self._handleModuleTearDown" [result] s) y fun _ s =>
    Put result "_testRunEntered" (.bool false) w s y fun s => y = (.ok result, s)) l 0 s) ∧ (¬e = .bool false → Iter me w s y fun l s => SuiteTurns result d w y (fun s => y = (.ok result, s)) l 0 s)
theorem suiteRun_iff {r d w s y} : SuiteRunAt r d w s y ↔ y = suiteRun r d w s := by
  unfold SuiteRunAt suiteRun; refine (one_iff fun _ => arg_iff).trans ?_; simp only [bind_run, ite_run, pure_run]
  refine getOr_iff fun _ _ => if_iff (put_iff fun _ _ => iter_iff fun _ _ => ?_) (iter_iff fun _ _ => ?_)
  · refine suiteTurns_iff fun _ => ?_; exact on_iff fun _ _ => on_iff fun _ _ => put_iff fun _ _ => Iff.rfl
  · refine suiteTurns_iff fun _ => ?_; exact Iff.rfl
def suiteDebug : M V := do let d ← call "_DebugResult"; let _ ← call "self.run" [d, .bool true]; return .none
def SuiteDebugAt (_ : Unit) (w : World) (s : S) (y : R V) : Prop := On (w.ask "_DebugResult" [] s) y fun d s => On (w.ask "self.run" [d, .bool true] s) y fun _ s => y = (.ok .none, s)
theorem suiteDebug_iff {u w s y} : SuiteDebugAt u w s y ↔ y = suiteDebug w s := by unfold SuiteDebugAt suiteDebug; utr

/-! ### The fixtures of a class -/
def reportEach (result : V) (method : String) (parent : V) (l : List V) : M Unit := eachM (fun i => do let e ← secondU i; report result e method parent [(cs "info", i)]) l
def classFailed (result cur cleanups : V) (e : X) : M V := do
  if (← debugging result) = true then raise e else do
    markClass cur true
    let n ← call "util.strclass" [cur]
    report result (excObj e) "setUpClass" n
    if cleanups = .none then return .none else do
      let _ ← callV cleanups
      reportEach result "setUpClass" n (← iterM (← readP cur "tearDown_exceptions"))
      return .none
def ClassFailed (result cur cleanups : V) (e : X) (w : World) (y : R V) (s : S) : Prop := Debugging result w s y fun d s => (d = true → y = (.error e, s)) ∧ (¬d = true → MarkClass cur true w s y fun s => On (w.ask "util.strclass" [cur] s) y fun n s =>
  Report result (excObj e) "setUpClass" n [] w s y fun s => (cleanups = .none → y = (.ok .none, s)) ∧ (¬cleanups = .none → Called cleanups [] [] w s y fun _ s => ReadP cur "tearDown_exceptions" w s y fun l s => Iter l w s y fun l s =>
    Each (fun i s K => SecondU i w s y fun e s => Report result e "setUpClass" n [(cs "info", i)] w s y K) l s fun s => y = (.ok .none, s)))
theorem classFailed_iff {r c d e w y s} : ClassFailed r c d e w y s ↔ y = classFailed r c d e w s := by
  unfold ClassFailed classFailed reportEach; simp only [bind_run, ite_run, pure_run, raise_run]
  exact debugging_iff fun _ _ => if_iff Iff.rfl (markClass_iff fun _ => on_iff fun _ _ => report_iff fun _ => if_iff Iff.rfl (called_iff fun _ _ => readP_iff fun _ _ => iter_iff fun _ _ =>
    each_iff (fun _ _ _ _ h => by rw [bind_run, then_then]; exact secondU_iff fun _ _ => report_iff h) fun _ => Iff.rfl))
def setUpBody (result cur f cleanups : V) : M V := do match ← tryCall f with | none => return .none | some e => classFailed result cur cleanups e
def handleClassSetUp (test result : V) : M V := do
  let prev ← getOr result "_previousTestClass" .none
  let cur ← classOf test
  if (← truthM (← sameK cur prev)) = true then return .none
  else if (← truthM (← readP result "_moduleSetUpFailed")) = true then return .none
  else if (← truthM (← getK cur "__unittest_skip__" (.bool false))) = true then return .none
  else do
    markClass cur false
    let f ← getK cur "setUpClass" .none
    let d ← getK cur "doClassCleanups" .none
    if f = .none then return .none else withOutput result (setUpBody result cur f d)
def HandleClassSetUpAt (test result : V) (w : World) (s : S) (y : R V) : Prop :=
  let None_ (s : S) : Prop := y = (.ok .none, s)
  GetOr result "_previousTestClass" .none w s y fun prev s => ClassOf test w s y fun cur s => SameK cur prev w s y fun b s => Truth b w s y fun b s => (b = true → None_ s) ∧ (¬b = true →
    ReadP result "_moduleSetUpFailed" w s y fun b s => Truth b w s y fun b s => (b = true → None_ s) ∧ (¬b = true → GetK cur "__unittest_skip__" (.bool false) w s y fun b s => Truth b w s y fun b s => (b = true → None_ s) ∧ (¬b = true →
      MarkClass cur false w s y fun s => GetK cur "setUpClass" .none w s y fun f s => GetK cur "doClassCleanups" .none w s y fun d s => (f = .none → None_ s) ∧
        (¬f = .none → WithOutput result (fun s x => TryCall f w s x (fun e s => ClassFailed result cur d e w x s) fun s => x = (.ok .none, s)) w s y))))
theorem handleClassSetUp_iff {t r w s y} : HandleClassSetUpAt t r w s y ↔ y = handleClassSetUp t r w s := by
  unfold HandleClassSetUpAt handleClassSetUp; simp only [bind_run, ite_run, pure_run]
  exact getOr_iff fun _ _ => classOf_iff fun _ _ => sameK_iff fun _ _ => truth_iff fun _ _ => if_iff Iff.rfl (readP_iff fun _ _ => truth_iff fun _ _ => if_iff Iff.rfl (getK_iff fun _ _ => truth_iff fun _ _ => if_iff Iff.rfl
    (markClass_iff fun _ => getK_iff fun _ _ => getK_iff fun _ _ => if_iff Iff.rfl (withOutput_iff fun _ _ => by unfold setUpBody; rw [bind_run]; exact tryCall_iff (fun _ _ => classFailed_iff) fun _ => Iff.rfl))))
/-- `raise v` for any value but a class -/
def noExcX : X := typeX (cs "exceptions must derive from BaseException")
def raiseAny {α : Type} (v : V) : M α := match asX v with | some e => raise e | none => raise noExcX
def RaisedAny {β : Type} (v : V) (s : S) (y : R β) : Prop := (∀ e, asX v = some e → y = (.error e, s)) ∧ (asX v = none → y = (.error noExcX, s))
/-- What went wrong in doClassCleanups; under _DebugResult the first of them is raised. -/
def tearEach (result prev : V) (l : List V) : M Unit := eachM (fun i => do
  if (← debugging result) = true then do raiseAny (← secondU i)
  else do
    let n ← call "util.strclass" [prev]
    let e ← secondU i
    report result e "tearDownClass" n [(cs "info", i)]) l
def TearEach {β : Type} (result prev : V) (w : World) (y : R β) : List V → S → (S → Prop) → Prop := Each fun i s K => Debugging result w s y fun d s => (d = true → SecondU i w s y fun e s => RaisedAny e s y) ∧
  (¬d = true → On (w.ask "util.strclass" [prev] s) y fun n s => SecondU i w s y fun e s => Report result e "tearDownClass" n [(cs "info", i)] w s y K)
theorem raiseAny_then {β : Type} {v w s} {y : R β} {k : Unit → S → R β} : RaisedAny v s y ↔ y = Then (raiseAny v w s) k := by
  unfold RaisedAny raiseAny; cases asX v with
  | none => exact ⟨fun l => l.2 rfl, fun l => ⟨fun _ q => (by cases q), fun _ => l⟩⟩
  | some e => exact ⟨fun l => l.1 e rfl, fun l => ⟨fun _ q => (by cases q; exact l), fun q => by cases q⟩⟩
theorem tearEach_iff {β : Type} {r p w} {y : R β} {l s K} {k : Unit → S → R β} (h : ∀ s, K s ↔ y = k () s) : TearEach r p w y l s K ↔ y = Then (tearEach r p l w s) k := by
  refine each_iff (fun _ _ _ _ h => ?_) h
  simp only [bind_run, then_then, ite_run, then_ite]
  exact debugging_iff fun _ _ => if_iff (secondU_iff fun _ _ => raiseAny_then) (on_iff fun _ _ => secondU_iff fun _ _ => report_iff h)
def tearCleanups (result prev d : V) : M V := do
  if d = .none then return .none else do
    let _ ← callV d
    tearEach result prev (← iterM (← readP prev "tearDown_exceptions"))
    return .none
def TearCleanups (result prev d : V) (w : World) (y : R V) (s : S) : Prop := (d = .none → y = (.ok .none, s)) ∧ (¬d = .none → Called d [] [] w s y fun _ s => ReadP prev "tearDown_exceptions" w s y fun l s => Iter l w s y fun l s => TearEach result prev w y l s fun s => y = (.ok .none, s))
theorem tearCleanups_iff {r p d w y s} : TearCleanups r p d w y s ↔ y = tearCleanups r p d w s := by
  unfold TearCleanups tearCleanups; simp only [bind_run, ite_run, pure_run]; exact if_iff Iff.rfl (called_iff fun _ _ => readP_iff fun _ _ => iter_iff fun _ _ => tearEach_iff fun _ => Iff.rfl)
def tearBody (result prev f d : V) : M V := do
  if f = .none then tearCleanups result prev d else do
    match ← tryCall f with
    | none => tearCleanups result prev d
    | some e => do
      if (← debugging result) = true then raise e else do
        let n ← call "util.strclass" [prev]
        report result (excObj e) "tearDownClass" n
        tearCleanups result prev d
def TearBody (result prev f d : V) (w : World) (s : S) (y : R V) : Prop := (f = .none → TearCleanups result prev d w y s) ∧ (¬f = .none → TryCall f w s y (fun e s => Debugging result w s y fun b s => (b = true → y = (.error e, s)) ∧
  (¬b = true → On (w.ask "util.strclass" [prev] s) y fun n s => Report result (excObj e) "tearDownClass" n [] w s y (TearCleanups result prev d w y))) (TearCleanups result prev d w y))
theorem tearBody_iff {r p f d w s y} : TearBody r p f d w s y ↔ y = tearBody r p f d w s := by
  unfold TearBody tearBody; simp only [bind_run, ite_run]
  refine if_iff tearCleanups_iff (tryCall_iff (fun _ _ => ?_) fun _ => tearCleanups_iff)
  dsimp only; simp only [bind_run, ite_run, raise_run]; exact debugging_iff fun _ _ => if_iff Iff.rfl (on_iff fun _ _ => report_iff fun _ => tearCleanups_iff)
def tearDownPrevious (test result : V) : M V := do
  let prev ← getOr result "_previousTestClass" .none
  let cur ← classOf test
  if (← truthM (← sameK cur prev)) = true then return .none
  else if prev = .none then return .none
  else if (← truthM (← getK prev "_classSetupFailed" (.bool false))) = true then return .none
  else if (← truthM (← getOr result "_moduleSetUpFailed" (.bool false))) = true then return .none
  else if (← truthM (← getK prev "__unittest_skip__" (.bool false))) = true then return .none
  else do
    let f ← getK prev "tearDownClass" .none
    let d ← getK prev "doClassCleanups" .none
    if f = .none ∧ d = .none then return .none else withOutput result (tearBody result prev f d)
def TearDownPreviousAt (test result : V) (w : World) (s : S) (y : R V) : Prop :=
  let None_ (s : S) : Prop := y = (.ok .none, s)
  GetOr result "_previousTestClass" .none w s y fun prev s => ClassOf test w s y fun cur s => SameK cur prev w s y fun b s => Truth b w s y fun b s => (b = true → None_ s) ∧ (¬b = true → (prev = .none → None_ s) ∧ (¬prev = .none →
    GetK prev "_classSetupFailed" (.bool false) w s y fun b s => Truth b w s y fun b s => (b = true → None_ s) ∧ (¬b = true → GetOr result "_moduleSetUpFailed" (.bool false) w s y fun b s => Truth b w s y fun b s => (b = true → None_ s) ∧ (¬b = true →
      GetK prev "__unittest_skip__" (.bool false) w s y fun b s => Truth b w s y fun b s => (b = true → None_ s) ∧ (¬b = true → GetK prev "tearDownClass" .none w s y fun f s => GetK prev "doClassCleanups" .none w s y fun d s =>
        (f = .none ∧ d = .none → None_ s) ∧ (¬(f = .none ∧ d = .none) → WithOutput result (TearBody result prev f d w) w s y))))))
theorem tearDownPrevious_iff {t r w s y} : TearDownPreviousAt t r w s y ↔ y = tearDownPrevious t r w s := by
  unfold TearDownPreviousAt tearDownPrevious; simp only [bind_run, ite_run, pure_run]
  exact getOr_iff fun _ _ => classOf_iff fun _ _ => sameK_iff fun _ _ => truth_iff fun _ _ => if_iff Iff.rfl (if_iff Iff.rfl (getK_iff fun _ _ => truth_iff fun _ _ => if_iff Iff.rfl (getOr_iff fun _ _ => truth_iff fun _ _ => if_iff Iff.rfl
    (getK_iff fun _ _ => truth_iff fun _ _ => if_iff Iff.rfl (getK_iff fun _ _ => getK_iff fun _ _ => if_iff Iff.rfl (withOutput_iff fun _ _ => tearBody_iff))))))

/-! ### The fixtures of a module -/
def previousModule (result : V) : M V := do let p ← getOr result "_previousTestClass" .none; if p = .none then return .none else moduleOf p
def PreviousModuleAt (result : V) (w : World) (s : S) (y : R V) : Prop := GetOr result "_previousTestClass" .none w s y fun p s => (p = .none → y = (.ok .none, s)) ∧ (¬p = .none → ModuleOf p w s y fun m s => y = (.ok m, s))
theorem then_self {r : R V} : r = Then r fun v s => (.ok v, s) := by rcases r with ⟨_ | _, _⟩ <;> rfl
theorem previousModule_iff {r w s y} : PreviousModuleAt r w s y ↔ y = previousModule r w s := by
  unfold PreviousModuleAt previousModule; simp only [bind_run, ite_run, pure_run]
  refine getOr_iff fun p s => if_iff Iff.rfl ?_; rw [then_self (r := moduleOf p w s)]; exact moduleOf_iff fun _ _ => Iff.rfl
/-- `case.doModuleCleanups()` with its two except clauses. Only when `again` is true does _DebugResult raise them again. -/
def moduleCleans (result : V) (again : Bool) (method : String) (module : V) : M V := fun w s => match call "case.doModuleCleanups" [] [] w s with
  | (.ok _, s) => (.ok .none, s)
  | (.error e, s) =>
    if e.is "ExceptionGroup" = true then (do
      if (← (if again = true then debugging result else return false : M Bool)) = true then raise e else do
        eachM (fun x => report result x method module) (← iterM (← call "getattr" [excObj e, st "exceptions"])); return .none : M V) w s
    else if e.is "Exception" = true then (do
      if (← (if again = true then debugging result else return false : M Bool)) = true then raise e else do report result (excObj e) method module; return .none : M V) w s
    else (.error e, s)
/-- The exceptions of a group are told one by one, any other Exception as it is; a BaseException goes on. -/
def ModuleCleans (result : V) (again : Bool) (method : String) (module : V) (w : World) (y : R V) (s : S) : Prop :=
  let Unless (e : X) (s : S) (K : S → Prop) : Prop := (again = true → Debugging result w s y fun d s => (d = true → y = (.error e, s)) ∧ (¬d = true → K s)) ∧ (¬again = true → K s)
  (∀ v s1, w.ask "case.doModuleCleanups" [] s = (.ok v, s1) → y = (.ok .none, s1)) ∧ ∀ e s1, w.ask "case.doModuleCleanups" [] s = (.error e, s1) →
    (e.is "ExceptionGroup" = true → Unless e s1 fun s => On (w.ask "getattr" [excObj e, .str (cs "exceptions")] s) y fun l s => Iter l w s y fun l s => Each (fun x s K => Report result x method module [] w s y K) l s fun s => y = (.ok .none, s)) ∧
    (¬e.is "ExceptionGroup" = true → (e.is "Exception" = true → Unless e s1 fun s => Report result (excObj e) method module [] w s y fun s => y = (.ok .none, s)) ∧ (¬e.is "Exception" = true → y = (.error e, s1)))
theorem unless_iff {r again e w s} {y : R V} {K : S → Prop} {m : M V} (h : ∀ s, K s ↔ y = m w s) :
    ((again = true → Debugging r w s y fun d s => (d = true → y = (.error e, s)) ∧ (¬d = true → K s)) ∧ (¬again = true → K s)) ↔ y = (do if (← (if again = true then debugging r else return false : M Bool)) = true then raise e else m : M V) w s := by
  rw [bind_run, ite_run, then_ite]
  exact if_iff (debugging_iff fun _ _ => by rw [ite_run]; exact if_iff Iff.rfl (h _)) (by rw [pure_run, then_ok, ite_run, if_neg (by decide)]; exact h _)
theorem moduleCleans_iff {r a m d w y s} : ModuleCleans r a m d w y s ↔ y = moduleCleans r a m d w s := by
  unfold ModuleCleans moduleCleans
  rw [show call "case.doModuleCleanups" [] [] w s = w.ask "case.doModuleCleanups" [] s from rfl]
  rcases w.ask "case.doModuleCleanups" [] s with ⟨e | v, s1⟩
  · refine Iff.trans ⟨fun l => l.2 e s1 rfl, fun l => ⟨fun _ _ q => (by cases q), fun _ _ q => by cases q; exact l⟩⟩ ?_
    dsimp only
    refine if_iff (unless_iff fun _ => ?_) (if_iff (unless_iff fun _ => ?_) Iff.rfl)
    · simp only [bind_run, pure_run]; refine on_iff fun _ _ => iter_iff fun _ _ => ?_; exact each_iff (K := fun s => y = (.ok .none, s)) (k := fun _ s => (.ok .none, s)) (P := fun x s K => Report r x m d [] w s y K) (fun _ _ _ _ h => report_iff h) fun _ => Iff.rfl
    · simp only [bind_run, pure_run]; exact report_iff fun _ => Iff.rfl
  · exact ⟨fun l => l.1 v s1 rfl, fun l => ⟨fun _ _ q => (by cases q; exact l), fun _ _ q => by cases q⟩⟩
def setUpModuleBody (result f cur : V) : M V := do
  match ← tryCall f with
  | none => failedModule
  | some e => do
    if (← debugging result) = true then raise e else do
      let _ ← setV result "_moduleSetUpFailed" (.bool true)
      report result (excObj e) "setUpModule" cur
      failedModule
where failedModule : M V := do if (← truthM (← readP result "_moduleSetUpFailed")) = true then moduleCleans result false "setUpModule" cur else return .none
def FailedModule (result cur : V) (w : World) (y : R V) (s : S) : Prop := ReadP result "_moduleSetUpFailed" w s y fun b s => Truth b w s y fun b s => (b = true → ModuleCleans result false "setUpModule" cur w y s) ∧ (¬b = true → y = (.ok .none, s))
theorem failedModule_iff {r c w y s} : FailedModule r c w y s ↔ y = setUpModuleBody.failedModule r c w s := by
  unfold FailedModule setUpModuleBody.failedModule; simp only [bind_run, ite_run, pure_run]; exact readP_iff fun _ _ => truth_iff fun _ _ => if_iff moduleCleans_iff Iff.rfl
def SetUpModuleBody (result f cur : V) (w : World) (s : S) (y : R V) : Prop := TryCall f w s y (fun e s => Debugging result w s y fun d s => (d = true → y = (.error e, s)) ∧ (¬d = true → Put result "_moduleSetUpFailed" (.bool true) w s y fun s =>
  Report result (excObj e) "setUpModule" cur [] w s y (FailedModule result cur w y))) (FailedModule result cur w y)
theorem setUpModuleBody_iff {r f c w s y} : SetUpModuleBody r f c w s y ↔ y = setUpModuleBody r f c w s := by
  unfold SetUpModuleBody setUpModuleBody; rw [bind_run]
  refine tryCall_iff (fun _ _ => ?_) fun _ => failedModule_iff
  dsimp only; simp only [bind_run, ite_run, raise_run]; exact debugging_iff fun _ _ => if_iff Iff.rfl (put_iff fun _ _ => report_iff fun _ => failedModule_iff)
/-- `sys.modules[m]`: none for a KeyError -/
def moduleNamed (m : V) : M (Option V) := do match ← tryE (call "sys.modules.__getitem__" [m]) ["KeyError"] with | .inl _ => return none | .inr v => return some v
def ModuleNamed {β : Type} (m : V) (w : World) (s : S) (y : R β) (H : S → Prop) (K : V → S → Prop) : Prop := Or (w.ask "sys.modules.__getitem__" [m] s) ["KeyError"] y (fun _ s => H s) K
theorem moduleNamed_iff {β : Type} {m w s} {y : R β} {H K} {k : Option V → S → R β} (h1 : ∀ s, H s ↔ y = k none s) (h : ∀ v s, K v s ↔ y = k (some v) s) : ModuleNamed m w s y H K ↔ y = Then (moduleNamed m w s) k := by
  unfold ModuleNamed moduleNamed; rw [bind_run, then_then, tryE_run]; exact or_iff (fun _ _ => h1 _) h
def moduleSetUp (result cur : V) : M V := do
  match ← moduleNamed cur with
  | none => return .none
  | some m => do let f ← getOr m "setUpModule" .none; if f = .none then return .none else withOutput result (setUpModuleBody result f cur)
def handleModuleFixture (test result : V) : M V := do
  let prev ← call "self._get_previous_module" [result]
  let cur ← moduleOf (← classOf test)
  if (← truthM (← sameK cur prev)) = true then return .none
  else do
    let _ ← call "self._handleModuleTearDown" [result]
    let _ ← setV result "_moduleSetUpFailed" (.bool false)
    moduleSetUp result cur
def HandleModuleFixtureAt (test result : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "self._get_previous_module" [result] s) y fun prev s => ClassOf test w s y fun c s => ModuleOf c w s y fun cur s => SameK cur prev w s y fun b s => Truth b w s y fun b s =>
  (b = true → y = (.ok .none, s)) ∧ (¬b = true → On (w.ask "self._handleModuleTearDown" [result] s) y fun _ s => Put result "_moduleSetUpFailed" (.bool false) w s y fun s =>
    ModuleNamed cur w s y (fun s => y = (.ok .none, s)) fun m s => GetOr m "setUpModule" .none w s y fun f s => (f = .none → y = (.ok .none, s)) ∧ (¬f = .none → WithOutput result (SetUpModuleBody result f cur w) w s y))
theorem handleModuleFixture_iff {t r w s y} : HandleModuleFixtureAt t r w s y ↔ y = handleModuleFixture t r w s := by
  unfold HandleModuleFixtureAt handleModuleFixture moduleSetUp; simp only [bind_run, ite_run, pure_run]
  refine on_iff fun _ _ => classOf_iff fun _ _ => moduleOf_iff fun _ _ => sameK_iff fun _ _ => truth_iff fun _ _ => if_iff Iff.rfl (on_iff fun _ _ => put_iff fun _ _ => moduleNamed_iff (fun _ => Iff.rfl) fun _ _ => ?_)
  dsimp only; simp only [bind_run, ite_run, pure_run]; exact getOr_iff fun _ _ => if_iff Iff.rfl (withOutput_iff fun _ _ => setUpModuleBody_iff)
def tearModuleBody (result module prev : V) : M V := do
  let f ← getOr module "tearDownModule" .none
  if f = .none then moduleCleans result true "tearDownModule" prev else do
    match ← tryCall f with
    | none => moduleCleans result true "tearDownModule" prev
    | some e => do if (← debugging result) = true then raise e else do report result (excObj e) "tearDownModule" prev; moduleCleans result true "tearDownModule" prev
def TearModuleBody (result module prev : V) (w : World) (s : S) (y : R V) : Prop := GetOr module "tearDownModule" .none w s y fun f s => (f = .none → ModuleCleans result true "tearDownModule" prev w y s) ∧
  (¬f = .none → TryCall f w s y (fun e s => Debugging result w s y fun d s => (d = true → y = (.error e, s)) ∧ (¬d = true → Report result (excObj e) "tearDownModule" prev [] w s y (ModuleCleans result true "tearDownModule" prev w y))) (ModuleCleans result true "tearDownModule" prev w y))
theorem tearModuleBody_iff {r m p w s y} : TearModuleBody r m p w s y ↔ y = tearModuleBody r m p w s := by
  unfold TearModuleBody tearModuleBody; simp only [bind_run, ite_run]
  refine getOr_iff fun _ _ => if_iff moduleCleans_iff (tryCall_iff (fun _ _ => ?_) fun _ => moduleCleans_iff)
  dsimp only; simp only [bind_run, ite_run, raise_run]; exact debugging_iff fun _ _ => if_iff Iff.rfl (report_iff fun _ => moduleCleans_iff)
def handleModuleTearDown (result : V) : M V := do
  let prev ← call "self._get_previous_module" [result]
  if prev = .none then return .none
  else if (← truthM (← readP result "_moduleSetUpFailed")) = true then return .none
  else do match ← moduleNamed prev with | none => return .none | some m => withOutput result (tearModuleBody result m prev)
def HandleModuleTearDownAt (result : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "self._get_previous_module" [result] s) y fun prev s => (prev = .none → y = (.ok .none, s)) ∧ (¬prev = .none → ReadP result "_moduleSetUpFailed" w s y fun b s => Truth b w s y fun b s =>
  (b = true → y = (.ok .none, s)) ∧ (¬b = true → ModuleNamed prev w s y (fun s => y = (.ok .none, s)) fun m s => WithOutput result (TearModuleBody result m prev w) w s y))
theorem handleModuleTearDown_iff {r w s y} : HandleModuleTearDownAt r w s y ↔ y = handleModuleTearDown r w s := by
  unfold HandleModuleTearDownAt handleModuleTearDown; simp only [bind_run, ite_run, pure_run]
  exact on_iff fun _ _ => if_iff Iff.rfl (readP_iff fun _ _ => truth_iff fun _ _ => if_iff Iff.rfl (moduleNamed_iff (fun _ => Iff.rfl) fun _ _ => withOutput_iff fun _ _ => tearModuleBody_iff))

/-! ### How an exception of a fixture is told -/
def createLevel (result exc method parent : V) (info : Option V) : M V := do
  let m ← shown method
  let p ← shown parent
  let _ ← call "self._addClassOrModuleLevelException" [result, exc, .str (m ++ (cs " (" ++ (p ++ cs ")"))), dflt info .none]
  return .none
def CreateLevelAt (result exc method parent : V) (info : Option V) (w : World) (s : S) (y : R V) : Prop := ∀ i, Arg info .none i → Shown method w s y fun m s => Shown parent w s y fun p s =>
  On (w.ask "self._addClassOrModuleLevelException" [result, exc, .str (m ++ (cs " (" ++ (p ++ cs ")"))), i] s) y fun _ s => y = (.ok .none, s)
theorem createLevel_iff {r e m p i w s y} : CreateLevelAt r e m p i w s y ↔ y = createLevel r e m p i w s := by
  unfold CreateLevelAt createLevel; refine (one_iff fun _ => arg_iff).trans ?_; simp only [bind_run]; exact shown_iff fun _ _ => shown_iff fun _ _ => on_iff fun _ _ => Iff.rfl
/-- exc is an exception that was raised. -/
def addLevel (result : V) (exc : X) (errorName : V) (info : Option V) : M V := do
  let h ← call "_ErrorHolder" [errorName]
  let a ← getOr result "addSkip" .none
  if (← (do if a = .none then return false else truthM (← call "isinstance" [excObj exc, cls "SkipTest"]) : M Bool)) = true then do let _ ← callV a [h, .str exc.text]; return .none
  else do
    let given ← truthM (dflt info .none)
    let _ ← meth result "addError" [h, if given = true then dflt info .none else excInfo exc]
    return .none
def AddLevelAt (result : V) (exc : X) (errorName : V) (info : Option V) (w : World) (s : S) (y : R V) : Prop := ∀ i, Arg info .none i → On (w.ask "_ErrorHolder" [errorName] s) y fun h s => GetOr result "addSkip" .none w s y fun a s =>
  let Error (s : S) : Prop := Truth i w s y fun b s => (b = true → Meth result "addError" [h, i] w s y fun _ s => y = (.ok .none, s)) ∧ (¬b = true → Meth result "addError" [h, excInfo exc] w s y fun _ s => y = (.ok .none, s))
  (a = .none → Error s) ∧ (¬a = .none → On (w.ask "isinstance" [excObj exc, cls "SkipTest"] s) y fun b s => Truth b w s y fun b s => (b = true → Called a [h, .str exc.text] [] w s y fun _ s => y = (.ok .none, s)) ∧ (¬b = true → Error s))
theorem addLevel_iff {r e n i w s y} : AddLevelAt r e n i w s y ↔ y = addLevel r e n i w s := by
  unfold AddLevelAt addLevel; refine (one_iff fun _ => arg_iff).trans ?_
  simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok, Bool.false_eq_true, if_false]
  have h : ∀ h (g : Bool) s, ((g = true → Meth r "addError" [h, dflt i .none] w s y fun _ s => y = (.ok .none, s)) ∧ (¬g = true → Meth r "addError" [h, excInfo e] w s y fun _ s => y = (.ok .none, s))) ↔ y = Then (meth r "addError" [h, if g = true then dflt i .none else excInfo e] w s) fun _ s => ((.ok .none, s) : R V) := by
    intro h g s; cases g with
    | true => exact ⟨fun l => (meth_iff fun _ _ => Iff.rfl).1 (l.1 rfl), fun l => ⟨fun _ => (meth_iff fun _ _ => Iff.rfl).2 l, fun q => absurd rfl q⟩⟩
    | false => exact ⟨fun l => (meth_iff fun _ _ => Iff.rfl).1 (l.2 (by decide)), fun l => ⟨fun q => (by cases q), fun _ => (meth_iff fun _ _ => Iff.rfl).2 l⟩⟩
  exact on_iff fun _ _ => getOr_iff fun _ _ => if_iff (truth_iff fun _ _ => h _ _ _) (on_iff fun _ _ => truth_iff fun _ _ => if_iff (called_iff fun _ _ => Iff.rfl) (truth_iff fun _ _ => h _ _ _))
end PyLean.TextLibs.Pdb.Out.Dt.Ut
