import PyLean.TextLibs.Ut.Case

/-! Lib/unittest/case.py: subTest, run, doCleanups, doClassCleanups and debug (:568-597, 656-764), with their laws. The outcome that `run` makes has its attributes under the name outcome. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

def outV : V := .meth (cs "outcome")
/-- `self._outcome.n` -/
def selfOut (c : T) (n : String) : M V := do
  let o ← sf c "_outcome"
  if o = outV then fieldM "outcome" oc n else if plain o = true then raise (noAttrOf o n) else raise badShape
def SelfOut {β : Type} (c : T) (n : String) (s : S) (y : R β) (K : V → Prop) : Prop := Self s c "_outcome" y fun o => (o = .meth (cs "outcome") → Field s "outcome" oc n y K) ∧ (¬o = .meth (cs "outcome") → (plain o = true → y = (.error (noAttrOf o n), s)) ∧ (¬plain o = true → y = (.error badShape, s)))
theorem selfOut_iff {β : Type} {c n s} {y : R β} {K} {k : V → S → R β} {w} (h : ∀ v, K v ↔ y = k v s) : SelfOut c n s y K ↔ y = Then (selfOut c n w s) k := by
  unfold selfOut SelfOut; simp only [bind_run, then_then, ite_run, then_ite, raise_run, then_error]; exact self_iff fun _ => if_iff (field_iff h) (if_iff Iff.rfl Iff.rfl)
/-- `self._outcome.testPartExecutor`: it is there when there is an outcome. -/
def executor (c : T) : M V := do
  let o ← sf c "_outcome"
  if o = outV then return .none else if plain o = true then raise (noAttrOf o "testPartExecutor") else raise badShape
def Executor {β : Type} (c : T) (s : S) (y : R β) (K : Prop) : Prop := Self s c "_outcome" y fun o => (o = .meth (cs "outcome") → K) ∧ (¬o = .meth (cs "outcome") → (plain o = true → y = (.error (noAttrOf o "testPartExecutor"), s)) ∧ (¬plain o = true → y = (.error badShape, s)))
theorem executor_iff {β : Type} {c s} {y : R β} {K} {k : V → S → R β} {w} (h : K ↔ y = k .none s) : Executor c s y K ↔ y = Then (executor c w s) k := by
  unfold executor Executor; simp only [bind_run, then_then, ite_run, then_ite, raise_run, then_error, pure_run, then_ok]; exact self_iff fun _ => if_iff h (if_iff Iff.rfl Iff.rfl)
/-- `finally` with attributes that are set -/
def finallyPut {α : Type} (m : M α) (l : List (T × V)) : M α := fun w s => ((m w s).1, (m w s).2.put l)

/-! ### subTest (:568-597) -/
def supports (c : T) : M V := do
  if (← sf c "_outcome") = .none then return .bool false else return .bool (← truthM (← selfOut c "result_supports_subtests"))
def shouldStop : X := builtinX "_ShouldStop" []
/-- The try statement (:586-595) -/
def subBody (c : T) (body : M V) : M V := do
  let _ ← executor c
  let t ← sf c "_subtest"
  let _ ← testPart "outcome" t true body
  if (← truthM (← selfOut c "success")) = false then do
    let r ← selfOut c "result"
    if r = .none then return .none else if (← truthM (← readP r "failfast")) = true then raise shouldStop else return .none
  else if (← truthM (← selfOut c "expectedFailure")) = true then raise shouldStop else return .none
def subMade (c : T) (msg : V) (params : Names) (body : M V) : M V := do
  let parent ← sf c "_subtest"
  let map ← (if parent = .none then call "_OrderedChainMap" [dictV params] else do let p ← readP parent "params"; callV (← readP p "new_child") [dictV params] : M V)
  let t ← call "_SubTest" [me, msg, map]
  set "self._subtest" t
  finallyPut (subBody c body) [(cs "self._subtest", parent)]
def subTestU (c : T) (msg : V) (params : Names) (body : M V) : M V := do
  if (← noStopM (supports c)) = .bool false then do let _ ← body; return .none
  else noStopM (subMade c msg params body)
def subTestUA (c : T) (msg : Option V) (params : Names) (body : M V) : M V := subTestU c (dflt msg sentinel) params body
def SupportsAt (c : T) (w : World) (s : S) (y : R V) : Prop := Self s c "_outcome" y fun o => (o = .none → y = (.ok (.bool false), s)) ∧ (¬o = .none → SelfOut c "result_supports_subtests" s y fun b => Truth b w s y fun b s => y = (.ok (.bool b), s))
theorem supports_iff {c w s y} : SupportsAt c w s y ↔ y = supports c w s := by
  unfold supports SupportsAt; simp only [bind_run, ite_run, then_then, pure_run]; exact self_iff fun _ => if_iff Iff.rfl (selfOut_iff fun _ => truth_iff fun _ _ => Iff.rfl)
/-- After the part: _ShouldStop when it is no success and the result says failfast, and when a failure was expected and came. -/
def SubBodyAt (c : T) (body : M V) (w : World) (s : S) (y : R V) : Prop := Executor c s y (Self s c "_subtest" y fun t => ∀ x, TestPartAt "outcome" t true body w s x → On x y fun _ s =>
  SelfOut c "success" s y fun b => Truth b w s y fun b s =>
    (b = false → SelfOut c "result" s y fun r => (r = .none → y = (.ok .none, s)) ∧ (¬r = .none → ReadP r "failfast" w s y fun f s => Truth f w s y fun f s => (f = true → y = (.error (builtinX "_ShouldStop" []), s)) ∧ (¬f = true → y = (.ok .none, s)))) ∧
    (¬b = false → SelfOut c "expectedFailure" s y fun e => Truth e w s y fun e s => (e = true → y = (.error (builtinX "_ShouldStop" []), s)) ∧ (¬e = true → y = (.ok .none, s))))
theorem subBody_iff {c body w s y} : SubBodyAt c body w s y ↔ y = subBody c body w s := by
  unfold subBody SubBodyAt; simp only [bind_run, ite_run, then_then, pure_run, raise_run, then_ite]
  exact executor_iff (self_iff fun _ => (one_iff fun _ => testPart_iff).trans (on_iff fun _ _ => selfOut_iff fun _ => truth_iff fun _ _ => if_iff (selfOut_iff fun _ => if_iff Iff.rfl (readP_iff fun _ _ => truth_iff fun _ _ => if_iff Iff.rfl Iff.rfl))
    (selfOut_iff fun _ => truth_iff fun _ _ => if_iff Iff.rfl Iff.rfl)))
def SubMadeAt (c : T) (msg : V) (params : Names) (body : M V) (w : World) (s : S) (y : R V) : Prop := Self s c "_subtest" y fun parent =>
  let Rest (map : V) (s : S) : Prop := On (w.ask "_SubTest" [.meth (cs "self"), msg, map] s) y fun t s => ∀ x, SubBodyAt c body w (s.put [(cs "self._subtest", t)]) x → y = (x.1, x.2.put [(cs "self._subtest", parent)])
  (parent = .none → On (w.ask "_OrderedChainMap" [dictV params] s) y Rest) ∧ (¬parent = .none → ReadP parent "params" w s y fun p s => ReadP p "new_child" w s y fun f s => Called f [dictV params] [] w s y Rest)
theorem subMade_iff {c msg params body w s y} : SubMadeAt c msg params body w s y ↔ y = subMade c msg params body w s := by
  unfold subMade SubMadeAt; simp only [bind_run, ite_run, then_then, set_run, then_ok, then_ite, ask_run]
  exact self_iff fun _ => if_iff (on_iff fun _ _ => on_iff fun _ _ => one_iff fun _ => subBody_iff) (readP_iff fun _ _ => readP_iff fun _ _ => called_iff fun _ _ => on_iff fun _ _ => one_iff fun _ => subBody_iff)
/-- Without an outcome that knows subtests the block is run as if the statement were not there. -/
def SubTestUAt (c : T) (msg : V) (params : Names) (body : M V) (w : World) (s : S) (y : R V) : Prop := ∀ x, SupportsAt c w s x → ∀ z, NoStop x z → On z y fun b s =>
  (b = .bool false → On (body w s) y fun _ s => y = (.ok .none, s)) ∧ (¬b = .bool false → ∀ x, SubMadeAt c msg params body w s x → NoStop x y)
theorem subTestU_iff {c msg params body w s y} : SubTestUAt c msg params body w s y ↔ y = subTestU c msg params body w s := by
  unfold subTestU SubTestUAt; simp only [bind_run, ite_run]
  exact (one_iff fun _ => supports_iff).trans ((one_iff fun _ => noStop_iff).trans (on_iff fun _ _ => if_iff (on_iff fun _ _ => Iff.rfl) ((one_iff fun _ => subMade_iff).trans noStop_iff)))

/-! ### run (:656-719) -/
/-- The result, and what stopTestRun is: for a result that is made here both ends of the run are told. -/
def runResult (result : V) : M (V × V) :=
  if result = .none then do
    let r ← call "self.defaultTestResult"
    let a ← getOr r "startTestRun" .none
    let b ← getOr r "stopTestRun" .none
    if a = .none then return (r, b) else do let _ ← callV a; return (r, b)
  else return (result, .none)
def skipAsked (c : T) (method : V) : M Bool := do
  if (← truthM (← getOr (.meth c) "__unittest_skip__" (.bool false))) = true then return true else truthM (← getOr method "__unittest_skip__" (.bool false))
/-- `getattr(a, n, d) or getattr(b, n, d)` -/
def eitherOf (a b : V) (n : String) (d : V) : M V := do
  let x ← getOr a n d
  if (← truthM x) = true then return x else getOr b n d
/-- The cleanups, the time, and the word for a success (:693-704) -/
def runLast (result ex start : V) : M V := do
  let _ ← call "self.doCleanups"
  let now ← call "time.perf_counter"
  let d ← call "-" [now, start]
  let _ ← call "self._addDuration" [result, d]
  if (← truthM (← fieldM "outcome" oc "success")) = true then do
    if (← truthM ex) = true then do
      if (← truthM (← fieldM "outcome" oc "expectedFailure")) = true then do let _ ← call "self._addExpectedFailure" [result, ← fieldM "outcome" oc "expectedFailure"]; return result
      else do let _ ← call "self._addUnexpectedSuccess" [result]; return result
    else do let _ ← callV (← readP result "addSuccess") [me]; return result
  else return result
def runParts (c : T) (result method ex start : V) : M V := do
  set "self._outcome" outV
  let _ ← testPart "outcome" me false (call "self._callSetUp")
  let _ ← (do
    if (← truthM (← fieldM "outcome" oc "success")) = true then do
      set "outcome.expecting_failure" ex
      let _ ← testPart "outcome" me false (call "self._callTestMethod" [method])
      set "outcome.expecting_failure" (.bool false)
      testPart "outcome" me false (call "self._callTearDown")
    else return .none : M V)
  runLast result ex start
def runBody (c : T) (result : V) : M V := do
  let method ← call "getattr" [me, ← sf c "_testMethodName"]
  if (← skipAsked c method) = true then do
    let why ← eitherOf (.meth c) method "__unittest_skip_why__" (st "")
    let _ ← call "_addSkip" [result, me, why]
    return result
  else do
    let ex ← eitherOf me method "__unittest_expecting_failure__" (.bool false)
    let _ ← outcomeInit "outcome" result
    let start ← call "time.perf_counter"
    finallyPut (runParts c result method ex start) [(cs "outcome.expectedFailure", .none), (cs "self._outcome", .none)]
/-- stopTest, and stopTestRun; then the run ends as it did before. -/
def runEnd (result stop : V) (r : R V) : M V := do
  let _ ← callV (← readP result "stopTest") [me]
  if stop = .none then fun _ s => (r.1, s) else do let _ ← callV stop; fun _ s => (r.1, s)
def runU (c : T) (result : V) : M V := do
  let (result, stop) ← runResult result
  let _ ← callV (← readP result "startTest") [me]
  fun w s => runEnd result stop (runBody c result w s) w (runBody c result w s).2
def runUA (c : T) (result : Option V) : M V := runU c (dflt result .none)

def RunResultAt (result : V) (w : World) (s : S) (y : R (V × V)) : Prop := (result = .none → On (w.ask "self.defaultTestResult" [] s) y fun r s => GetOr r "startTestRun" .none w s y fun a s => GetOr r "stopTestRun" .none w s y fun b s =>
  (a = .none → y = (.ok (r, b), s)) ∧ (¬a = .none → Called a [] [] w s y fun _ s => y = (.ok (r, b), s))) ∧ (¬result = .none → y = (.ok (result, .none), s))
theorem runResult_iff {r w s y} : RunResultAt r w s y ↔ y = runResult r w s := by unfold runResult RunResultAt; ut
def SkipAsked {β : Type} (c : T) (method : V) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := GetOr (.meth c) "__unittest_skip__" (.bool false) w s y fun a s => Truth a w s y fun a s => (a = true → K true s) ∧ (¬a = true →
  GetOr method "__unittest_skip__" (.bool false) w s y fun b s => Truth b w s y K)
theorem skipAsked_iff {β : Type} {c m w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ b s, K b s ↔ y = k b s) : SkipAsked c m w s y K ↔ y = Then (skipAsked c m w s) k := by
  unfold skipAsked SkipAsked; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]; exact getOr_iff fun _ _ => truth_iff fun _ _ => if_iff (h _ _) (getOr_iff fun _ _ => truth_iff h)
/-- What a says when that is true, and else what b says -/
def EitherOf {β : Type} (a b : V) (n : String) (d : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := GetOr a n d w s y fun x s => Truth x w s y fun t s => (t = true → K x s) ∧ (¬t = true → GetOr b n d w s y K)
theorem eitherOf_iff {β : Type} {a b n d w s} {y : R β} {K} {k : V → S → R β} (h : ∀ b s, K b s ↔ y = k b s) : EitherOf a b n d w s y K ↔ y = Then (eitherOf a b n d w s) k := by
  unfold eitherOf EitherOf; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]; exact getOr_iff fun _ _ => truth_iff fun _ _ => if_iff (h _ _) (getOr_iff h)
/-- One part of the test under the outcome, which has self as its test -/
def Part {β : Type} (body : M V) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := ∀ x, TestPartAt "outcome" (.meth (cs "self")) false body w s x → On x y fun _ s => K s
theorem part_iff {β : Type} {body w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K s ↔ y = k v s) : Part body w s y K ↔ y = Then (testPart "outcome" me false body w s) k := (one_iff fun _ => testPart_iff).trans (on_iff h)
/-- The cleanups, the time, and the word for a success -/
def RunLast (result ex start : V) (w : World) (y : R V) (s : S) : Prop := On (w.ask "self.doCleanups" [] s) y fun _ s => On (w.ask "time.perf_counter" [] s) y fun now s => On (w.ask "-" [now, start] s) y fun d s => On (w.ask "self._addDuration" [result, d] s) y fun _ s =>
  Field s "outcome" oc "success" y fun b => Truth b w s y fun b s => (b = true → Truth ex w s y fun e s =>
    (e = true → Field s "outcome" oc "expectedFailure" y fun f => Truth f w s y fun f s => (f = true → Field s "outcome" oc "expectedFailure" y fun f => On (w.ask "self._addExpectedFailure" [result, f] s) y fun _ s => y = (.ok result, s)) ∧
      (¬f = true → On (w.ask "self._addUnexpectedSuccess" [result] s) y fun _ s => y = (.ok result, s))) ∧
    (¬e = true → ReadP result "addSuccess" w s y fun f s => Called f [.meth (cs "self")] [] w s y fun _ s => y = (.ok result, s))) ∧ (¬b = true → y = (.ok result, s))
/-- setUp; then, if this went well, the test itself, for which alone a failure can be expected, and tearDown -/
def RunPartsAt (result method ex start : V) (w : World) (s : S) (y : R V) : Prop := Part (call "self._callSetUp") w (s.put [(cs "self._outcome", .meth (cs "outcome"))]) y fun s => Field s "outcome" oc "success" y fun b => Truth b w s y fun b s =>
  (b = true → Part (call "self._callTestMethod" [method]) w (s.put [(cs "outcome.expecting_failure", ex)]) y fun s => Part (call "self._callTearDown") w (s.put [(cs "outcome.expecting_failure", .bool false)]) y (RunLast result ex start w y)) ∧ (¬b = true → RunLast result ex start w y s)
theorem runLast_iff {r ex start w s y} : RunLast r ex start w y s ↔ y = runLast r ex start w s := by
  unfold runLast RunLast; simp only [bind_run, ite_run, then_then, then_ite, pure_run, ask_run]
  exact on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => field_iff fun _ => truth_iff fun _ _ => if_iff (truth_iff fun _ _ => if_iff (field_iff fun _ => truth_iff fun _ _ => if_iff (field_iff fun _ => on_iff fun _ _ => Iff.rfl) (on_iff fun _ _ => Iff.rfl))
    (readP_iff fun _ _ => called_iff fun _ _ => Iff.rfl)) Iff.rfl
theorem runParts_iff {c r m ex start w s y} : RunPartsAt r m ex start w s y ↔ y = runParts c r m ex start w s := by
  unfold runParts RunPartsAt; simp only [bind_run, ite_run, then_then, then_ite, set_run, then_ok, pure_run]
  exact part_iff fun _ _ => field_iff fun _ => truth_iff fun _ _ => if_iff (part_iff fun _ _ => part_iff fun _ _ => runLast_iff) runLast_iff
def RunBodyAt (c : T) (result : V) (w : World) (s : S) (y : R V) : Prop := Self s c "_testMethodName" y fun name => On (w.ask "getattr" [.meth (cs "self"), name] s) y fun method s => SkipAsked c method w s y fun b s =>
  (b = true → EitherOf (.meth c) method "__unittest_skip_why__" (.str []) w s y fun why s => On (w.ask "_addSkip" [result, .meth (cs "self"), why] s) y fun _ s => y = (.ok result, s)) ∧
  (¬b = true → EitherOf (.meth (cs "self")) method "__unittest_expecting_failure__" (.bool false) w s y fun ex s => OutcomeMade "outcome" result w s y fun s => On (w.ask "time.perf_counter" [] s) y fun start s =>
    ∀ x, RunPartsAt result method ex start w s x → y = (x.1, x.2.put [(cs "outcome.expectedFailure", .none), (cs "self._outcome", .none)]))
theorem runBody_iff {c r w s y} : RunBodyAt c r w s y ↔ y = runBody c r w s := by
  unfold runBody RunBodyAt; simp only [bind_run, ite_run, then_then, pure_run, ask_run, st]
  exact self_iff fun _ => on_iff fun _ _ => skipAsked_iff fun _ _ => if_iff (eitherOf_iff fun _ _ => on_iff fun _ _ => Iff.rfl) (eitherOf_iff fun _ _ => outcomeMade_iff fun _ => on_iff fun _ _ => one_iff fun _ => runParts_iff (c := c))
/-- The test is started before and stopped after everything else, also behind an exception; an exception of these last calls comes out in place of what the run gave. -/
def RunUAt (c : T) (result : V) (w : World) (s : S) (y : R V) : Prop := ∀ x, RunResultAt result w s x → On x y fun p s => ReadP p.1 "startTest" w s y fun f s => Called f [.meth (cs "self")] [] w s y fun _ s => ∀ z, RunBodyAt c p.1 w s z →
  ReadP p.1 "stopTest" w z.2 y fun f s => Called f [.meth (cs "self")] [] w s y fun _ s => (p.2 = .none → y = (z.1, s)) ∧ (¬p.2 = .none → Called p.2 [] [] w s y fun _ s => y = (z.1, s))
theorem runU_iff {c r w s y} : RunUAt c r w s y ↔ y = runU c r w s := by
  unfold runU RunUAt runEnd; simp only [bind_run, ite_run, then_then]
  exact (one_iff fun _ => runResult_iff).trans (on_iff fun _ _ => readP_iff fun _ _ => called_iff fun _ _ => (one_iff fun _ => runBody_iff).trans (readP_iff fun _ _ => called_iff fun _ _ => if_iff Iff.rfl (called_iff fun _ _ => Iff.rfl)))

/-! ### doCleanups, doClassCleanups, debug (:721-764): loops; the state says what came before the first turn. -/
/-- none: the outcome is not looked up yet; else the name of the outcome -/
def cleanStep (c : T) : Option String → M (Option String ⊕ V)
  | none => do
    let o ← sf c "_outcome"
    if o = .none then do let _ ← outcomeInit "fresh" .none; return .inl (some "fresh") else if o = outV then return .inl (some "outcome") else raise badShape
  | some who => do
    let l ← listU (← sf c "_cleanups")
    match l.getLast? with
    | none => do return .inr (← fieldM who oc "success")
    | some x => do
      setIn "self._cleanups" (V.list l.dropLast)
      match callOf x with
      | none => raise badShape
      | some (f, a, k) => do let _ ← testPart who me false (call "self._callCleanup" (f :: a) k); return .inl (some who)
def Cleanups {β : Type} (who : String) (c : T) (n : String) (s : S) (y : R β) (K : List V → Prop) : Prop := Field s who c n y fun v => IsList v s y K
theorem cleanups_iff {β : Type} {who c n s w} {y : R β} {K} {k : List V → S → R β} (h : ∀ v, K v ↔ y = k v s) : Cleanups who c n s y K ↔ y = Then (fieldM who c n w s) fun v s => Then (listU v w s) k := field_iff fun _ => list_iff h
/-- The same for a list of the class: without it the error names the class. -/
def ClassHas {β : Type} (c : T) (n : String) (s : S) (y : R β) (K : List V → Prop) : Prop := Held s ("cls." ++ n) (noClassAttr c n) y fun v => IsList v s y K
theorem classHas_iff {β : Type} {c n s w} {y : R β} {K} {k : List V → S → R β} (h : ∀ v, K v ↔ y = k v s) : ClassHas c n s y K ↔ y = Then (heldM ("cls." ++ n) (noClassAttr c n) w s) fun v s => Then (listU v w s) k := held_iff fun _ => list_iff h
/-- K gets the parts of a cleanup. -/
def Parted {β : Type} (x : V) (s : S) (y : R β) (K : V → List V → Names → Prop) : Prop := (∀ f a k, callOf x = some (f, a, k) → K f a k) ∧ (callOf x = none → y = (.error badShape, s))
def CleanStepAt (c : T) (w : World) (who : Option String) (s : S) (y : R (Option String ⊕ V)) : Prop :=
  (who = none → Self s c "_outcome" y fun o => (o = .none → OutcomeMade "fresh" .none w s y fun s => y = (.ok (.inl (some "fresh")), s)) ∧ (¬o = .none → (o = .meth (cs "outcome") → y = (.ok (.inl (some "outcome")), s)) ∧ (¬o = .meth (cs "outcome") → y = (.error badShape, s)))) ∧
  ∀ who', who = some who' → Cleanups "self" c "_cleanups" s y fun l => (l = [] → Field s who' oc "success" y fun b => y = (.ok (.inr b), s)) ∧ ∀ i x, l = i ++ [x] → Parted x (s.putIn (cs "self._cleanups") (V.list i)) y fun f a k =>
    ∀ z, TestPartAt who' (.meth (cs "self")) false (call "self._callCleanup" (f :: a) k) w (s.putIn (cs "self._cleanups") (V.list i)) z → On z y fun _ s => y = (.ok (.inl (some who')), s)
theorem parted_iff {β : Type} {x s w} {y : R β} {K} {k : V → List V → Names → M β} (h : ∀ f a kw, K f a kw ↔ y = k f a kw w s) : Parted x s y K ↔ y = (match callOf x with | none => raise badShape | some (f, a, kw) => k f a kw : M β) w s := by
  unfold Parted; cases callOf x with
  | none => exact ⟨fun l => l.2 rfl, fun l => ⟨fun _ _ _ q => (by cases q), fun _ => l⟩⟩
  | some p => obtain ⟨f, a, kw⟩ := p; exact ⟨fun l => (h f a kw).1 (l.1 _ _ _ rfl), fun l => ⟨fun _ _ _ q => (by cases q; exact (h f a kw).2 l), fun q => by cases q⟩⟩
theorem cleanStep_iff {c w who s y} : CleanStepAt c w who s y ↔ y = cleanStep c who w s := by
  unfold CleanStepAt; cases who with
  | none =>
    have : (Self s c "_outcome" y fun o => (o = .none → OutcomeMade "fresh" .none w s y fun s => y = (.ok (.inl (some "fresh")), s)) ∧ (¬o = .none → (o = .meth (cs "outcome") → y = (.ok (.inl (some "outcome")), s)) ∧ (¬o = .meth (cs "outcome") → y = (.error badShape, s)))) ↔ y = cleanStep c none w s := by
      unfold cleanStep; simp only [bind_run, ite_run, pure_run, raise_run]
      exact self_iff fun o => if_iff (c := o = .none) (outcomeMade_iff fun _ => Iff.rfl) (if_iff Iff.rfl Iff.rfl)
    exact ⟨fun l => this.1 (l.1 rfl), fun l => ⟨fun _ => this.2 l, fun _ q => by cases q⟩⟩
  | some who =>
    have := cleanups_iff (who := "self") (c := c) (n := "_cleanups") (s := s) (w := w) (y := y) (k := fun l s => (match l.getLast? with
      | none => do return .inr (← fieldM who oc "success")
      | some x => do
        setIn "self._cleanups" (V.list l.dropLast)
        match callOf x with
        | none => raise badShape
        | some (f, a, k) => do let _ ← testPart who me false (call "self._callCleanup" (f :: a) k); return .inl (some who) : M (Option String ⊕ V)) w s) (fun l => (last_cases (l := l) (A := Field s who oc "success" y fun b => y = (.ok (.inr b), s)) (B := fun i x => Parted x (s.putIn (cs "self._cleanups") (V.list i)) y fun f a k =>
        ∀ z, TestPartAt who (.meth (cs "self")) false (call "self._callCleanup" (f :: a) k) w (s.putIn (cs "self._cleanups") (V.list i)) z → On z y fun _ s => y = (.ok (.inl (some who)), s))).trans (by
      cases l.getLast? with
      | none => exact field_iff fun _ => Iff.rfl
      | some x => simp only [bind_run, setIn_run, then_ok]; exact parted_iff fun _ _ _ => (one_iff fun _ => testPart_iff).trans (on_iff fun _ _ => Iff.rfl)))
    have e : cleanStep c (some who) w s = _ := rfl
    exact ⟨fun l => this.1 (l.2 who rfl), fun l => ⟨fun q => (by cases q), fun _ q => by cases q; exact this.2 l⟩⟩
/-- false: the list of exceptions is not there yet -/
def classStep (c : T) : Bool → M (Bool ⊕ V)
  | false => do set "cls.tearDown_exceptions" (← newM 0 .nil); return .inl true
  | true => do
    let l ← listU (← heldM "cls._class_cleanups" (noClassAttr c "_class_cleanups"))
    match l.getLast? with
    | none => return .inr .none
    | some x => do
      setIn "cls._class_cleanups" (V.list l.dropLast)
      match ← tryX (do let _ ← runTriple x; return none) ["Exception"] (fun e => return some e) with
      | none => return .inl true
      | some e => do
        let es ← listU (← heldM "cls.tearDown_exceptions" (noClassAttr c "tearDown_exceptions"))
        setIn "cls.tearDown_exceptions" (V.list (es ++ [excInfo e]))
        return .inl true
def ClassStepAt (c : T) (w : World) (begun : Bool) (s : S) (y : R (Bool ⊕ V)) : Prop := (begun = false → y = (.ok (.inl true), s.put [(cs "cls.tearDown_exceptions", newV s 0 .nil)])) ∧ (begun = true → ClassHas c "_class_cleanups" s y fun l =>
  (l = [] → y = (.ok (.inr .none), s)) ∧ ∀ i x, l = i ++ [x] → ∀ z, TripleAt x w (s.putIn (cs "cls._class_cleanups") (V.list i)) z → Or z ["Exception"] y
    (fun e s => ClassHas c "tearDown_exceptions" s y fun es => y = (.ok (.inl true), s.putIn (cs "cls.tearDown_exceptions") (V.list (es ++ [excInfo e])))) fun _ s => y = (.ok (.inl true), s))
theorem classStep_iff {c w b s y} : ClassStepAt c w b s y ↔ y = classStep c b w s := by
  unfold ClassStepAt; cases b with
  | false => exact ⟨fun l => l.1 rfl, fun l => ⟨fun _ => l, fun q => by cases q⟩⟩
  | true =>
    have := classHas_iff (c := c) (n := "_class_cleanups") (s := s) (w := w) (y := y) (K := fun l => (l = [] → y = (.ok (.inr .none), s)) ∧ ∀ i x, l = i ++ [x] → ∀ z, TripleAt x w (s.putIn (cs "cls._class_cleanups") (V.list i)) z → Or z ["Exception"] y
        (fun e s => ClassHas c "tearDown_exceptions" s y fun es => y = (.ok (.inl true), s.putIn (cs "cls.tearDown_exceptions") (V.list (es ++ [excInfo e])))) fun _ s => y = (.ok (.inl true), s)) (k := fun l s => (match l.getLast? with
      | none => return .inr .none
      | some x => do
        setIn "cls._class_cleanups" (V.list l.dropLast)
        match ← tryX (do let _ ← runTriple x; return none) ["Exception"] (fun e => return some e) with
        | none => return .inl true
        | some e => do
          let es ← listU (← heldM "cls.tearDown_exceptions" (noClassAttr c "tearDown_exceptions"))
          setIn "cls.tearDown_exceptions" (V.list (es ++ [excInfo e]))
          return .inl true : M (Bool ⊕ V)) w s) (fun l => last_cases.trans (by
      cases l.getLast? with
      | none => exact Iff.rfl
      | some x =>
        simp only [bind_run, setIn_run, then_ok, try_after, then_else, pure_run, then_then]
        exact (one_iff fun _ => triple_iff).trans (or_iff (fun _ _ => classHas_iff fun _ => Iff.rfl) fun _ _ => Iff.rfl)))
    exact ⟨fun l => this.1 (l.2 rfl), fun l => ⟨fun q => (by cases q), fun _ => this.2 l⟩⟩
/-- false: the test did not run yet -/
def debugStep (c : T) : Bool → M (Bool ⊕ V)
  | false => do
    let method ← call "getattr" [me, ← sf c "_testMethodName"]
    if (← skipAsked c method) = true then do
      let why ← eitherOf (.meth c) method "__unittest_skip_why__" (st "")
      raiseV (← call "SkipTest" [why])
    else do
      let _ ← call "self._callSetUp"
      let _ ← call "self._callTestMethod" [method]
      let _ ← call "self._callTearDown"
      return .inl true
  | true => do
    let l ← listU (← sf c "_cleanups")
    match l.getLast? with
    | none => return .inr .none
    | some x => do
      setIn "self._cleanups" (V.list l.dropLast)
      match callOf x with
      | none => raise badShape
      | some (f, a, k) => do let _ ← call "self._callCleanup" (f :: a) k; return .inl true
def DebugFirst (c : T) (w : World) (s : S) (y : R (Bool ⊕ V)) : Prop := Self s c "_testMethodName" y fun name => On (w.ask "getattr" [.meth (cs "self"), name] s) y fun method s => SkipAsked c method w s y fun b s =>
  (b = true → EitherOf (.meth c) method "__unittest_skip_why__" (.str []) w s y fun why s => On (w.ask "SkipTest" [why] s) y fun e s => Raised e s y) ∧
  (¬b = true → On (w.ask "self._callSetUp" [] s) y fun _ s => On (w.ask "self._callTestMethod" [method] s) y fun _ s => On (w.ask "self._callTearDown" [] s) y fun _ s => y = (.ok (.inl true), s))
def DebugStepAt (c : T) (w : World) (begun : Bool) (s : S) (y : R (Bool ⊕ V)) : Prop := (begun = false → DebugFirst c w s y) ∧ (begun = true → Cleanups "self" c "_cleanups" s y fun l =>
  (l = [] → y = (.ok (.inr .none), s)) ∧ ∀ i x, l = i ++ [x] → Parted x (s.putIn (cs "self._cleanups") (V.list i)) y fun f a k => On (w.ask "self._callCleanup" (f :: a) (s.putIn (cs "self._cleanups") (V.list i)) k) y fun _ s => y = (.ok (.inl true), s))
theorem debugStep_iff {c w b s y} : DebugStepAt c w b s y ↔ y = debugStep c b w s := by
  unfold DebugStepAt; cases b with
  | false =>
    have : DebugFirst c w s y ↔ y = debugStep c false w s := by
      unfold DebugFirst debugStep; simp only [bind_run, ite_run, ask_run, then_then, pure_run, st]
      exact self_iff fun _ => on_iff fun _ _ => skipAsked_iff fun _ _ => if_iff (eitherOf_iff fun _ _ => on_iff fun _ _ => raised_iff) (on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => Iff.rfl)
    exact ⟨fun l => this.1 (l.1 rfl), fun l => ⟨fun _ => this.2 l, fun q => by cases q⟩⟩
  | true =>
    have := cleanups_iff (who := "self") (c := c) (n := "_cleanups") (s := s) (w := w) (y := y) (K := fun l => (l = [] → y = (.ok (.inr .none), s)) ∧ ∀ i x, l = i ++ [x] → Parted x (s.putIn (cs "self._cleanups") (V.list i)) y fun f a k => On (w.ask "self._callCleanup" (f :: a) (s.putIn (cs "self._cleanups") (V.list i)) k) y fun _ s => y = (.ok (.inl true), s)) (k := fun l s => (match l.getLast? with
      | none => return .inr .none
      | some x => do
        setIn "self._cleanups" (V.list l.dropLast)
        match callOf x with
        | none => raise badShape
        | some (f, a, k) => do let _ ← call "self._callCleanup" (f :: a) k; return .inl true : M (Bool ⊕ V)) w s) (fun l => last_cases.trans (by
      cases l.getLast? with
      | none => exact Iff.rfl
      | some x => simp only [bind_run, setIn_run, then_ok]; exact parted_iff fun _ _ _ => on_iff fun _ _ => Iff.rfl))
    exact ⟨fun l => this.1 (l.2 rfl), fun l => ⟨fun q => (by cases q), fun _ => this.2 l⟩⟩
end PyLean.TextLibs.Pdb.Out.Dt.Ut
