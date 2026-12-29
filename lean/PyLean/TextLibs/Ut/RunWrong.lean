import PyLean.TextLibs.Ut.SubWrong

/-! The laws of run, doCleanups, doClassCleanups and debug (Ut/Run.lean), and wrong functions that do not have them -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### run -/
def RunL (p : T × Option V → M V) : Prop := Obeys (fun a w s y => ∀ v, Arg a.2 .none v → RunUAt a.1 v w s y) p
theorem run_iff : ∀ (a : T × Option V) w s y, (∀ v, Arg a.2 .none v → RunUAt a.1 v w s y) ↔ y = runUA a.1 a.2 w s := fun a w s _ => given (f := fun v => runU a.1 v w s) fun _ => runU_iff
theorem run_law : RunL fun a => runUA a.1 a.2 := obeys run_iff
def rnNs : List String := ["self._outcome", "outcome.success", "outcome.expectedFailure", "outcome.expecting_failure"]
def rnS : S := have_ [("self._testMethodName", st "t"), ("self._outcome", .none)]
/-- Without a wrong answer each call gives None, but `l` says what each function gives. -/
def by_ (l : List (String × A)) : World := ⟨fun c s => ((l.find? fun x => cs x.1 = c.fn).elim ok (·.2), s.attrs), fun _ _ => ([], none)⟩
/-- As `by_`; `r` is for the reading of attributes. -/
def byR (l r : List (String × A)) : World := ⟨fun c s =>
  (if c.fn = cs "getattr" then (match c.args with | [.meth m, .str n] => if m = cs "self" ∧ n = cs "t" then o 2 else (r.find? fun x => cs x.1 = n).elim (.error AE) (·.2) | [_, .str n] => (r.find? fun x => cs x.1 = n).elim (.error AE) (·.2) | _ => ok)
    else (l.find? fun x => cs x.1 = c.fn).elim ok (·.2), s.attrs), fun _ _ => ([], none)⟩
/-- The methods of a result -/
def rm : List (String × A) := [("startTest", o 11), ("stopTest", o 12), ("addSuccess", o 13), ("startTestRun", o 14), ("stopTestRun", o 15)]
theorem run_wrong {p} (r w) (d : look rnNs (p (C1, r) w rnS) ≠ look rnNs (runUA C1 r w rnS)) : ¬RunL p := not_obeys run_iff rnNs (C1, r) w rnS d
/-- The test is not stopped behind an exception. -/
theorem run_wrong1 : ¬RunL (fun a => do
    let (r, stop) ← runResult (dflt a.2 .none)
    let _ ← callV (← readP r "startTest") [me]
    let x ← runBody a.1 r
    let _ ← callV (← readP r "stopTest") [me]
    if stop = .none then return x else do let _ ← callV stop; return x) := run_wrong (some (.obj 1)) (byR [("self._callSetUp", .error KE)] rm) (by decide +kernel)
/-- startTestRun is told for a result that is given. -/
theorem run_wrong2 : ¬RunL (fun a => do if a.2.isSome = true then do let _ ← callV (← readP (dflt a.2 .none) "startTestRun"); runUA a.1 a.2 else runUA a.1 a.2) := run_wrong (some (.obj 1)) (byR [] rm) (by decide +kernel)
/-- stopTestRun is forgotten for a result that is made here. -/
theorem run_wrong3 : ¬RunL (fun a => if dflt a.2 .none ≠ .none then runUA a.1 a.2 else do
    let r ← call "self.defaultTestResult"
    let a' ← getOr r "startTestRun" .none
    let _ ← getOr r "stopTestRun" .none
    let _ ← callV a'
    runUA a.1 (some r)) := run_wrong none (byR [("self.defaultTestResult", o 1)] rm) (by decide +kernel)
/-- None is the answer. -/
theorem run_wrong4 : ¬RunL (fun a => lost (runUA a.1 a.2)) := run_wrong (some (.obj 1)) (byR [] rm) (by decide +kernel)
/-- tearDown runs after a setUp that failed. -/
theorem run_wrong5 : ¬RunL (fun a => do
    let r := dflt a.2 .none
    let _ ← callV (← readP r "startTest") [me]
    fun w s =>
      let m : M V := do
        let method ← call "getattr" [me, ← sf a.1 "_testMethodName"]
        let _ ← skipAsked a.1 method
        let ex ← eitherOf me method "__unittest_expecting_failure__" (.bool false)
        let _ ← outcomeInit "outcome" r
        let start ← call "time.perf_counter"
        set "self._outcome" outV
        let _ ← testPart "outcome" me false (call "self._callSetUp")
        let _ ← testPart "outcome" me false (call "self._callTearDown")
        finallyPut (runLast r ex start) [(cs "outcome.expectedFailure", .none), (cs "self._outcome", .none)]
      runEnd r .none (m w s) w (m w s).2) := run_wrong (some (.obj 1)) (byR [("self._callSetUp", .error RT)] rm) (by decide +kernel)
/-- The outcome is left with the test. -/
theorem run_wrong6 : ¬RunL (fun a => clAfter (runUA a.1 a.2) [("self._outcome", outV)]) := run_wrong (some (.obj 1)) (byR [] rm) (by decide +kernel)
/-- A test that was to fail and did not is a success. -/
theorem run_wrong7 : ¬RunL (fun a => altered (renamed "self._addUnexpectedSuccess" fun _ => ⟨cs "()", [.obj 13, me], []⟩) (runUA a.1 a.2)) := run_wrong (some (.obj 1)) (byR [] (("__unittest_expecting_failure__", yes) :: rm)) (by decide +kernel)
/-- The reason of the skip is dropped. -/
theorem run_wrong8 : ¬RunL (fun a => altered (renamed "_addSkip" fun c => { c with args := c.args.take 2 ++ [st ""] }) (runUA a.1 a.2)) := run_wrong (some (.obj 1)) (byR [] (("__unittest_skip__", yes) :: ("__unittest_skip_why__", .ok (st "why")) :: rm)) (by decide +kernel)
/-- The class is not asked whether it is skipped, only the method. -/
theorem run_wrong9 : ¬RunL (fun a => altered (fun c => if c.args = [.meth a.1, st "__unittest_skip__"] then { c with args := [.obj 2, st "__unittest_skip__"] } else c) (runUA a.1 a.2)) := run_wrong (some (.obj 1)) (byR [] rm) (by decide +kernel)

/-! ### doCleanups, doClassCleanups, debug -/
def clnNs : List String := ["self._cleanups", "cls._class_cleanups", "cls.tearDown_exceptions", "outcome.success", "fresh.success"]
def CleanupsL (c : T) (p : Loop (Option String)) : Prop := LoopFrom (CleanStepAt c) none fun n => p n none
def ClassCleanupsL (c : T) (p : Loop Bool) : Prop := LoopFrom (ClassStepAt c) false fun n => p n false
def DebugL (c : T) (p : Loop Bool) : Prop := LoopFrom (DebugStepAt c) false fun n => p n false
theorem doCleanups_law (c : T) : CleanupsL c (loopM (cleanStep c)) := loop_from (At := CleanStepAt c) (step := cleanStep c) (fun _ _ _ _ => cleanStep_iff) none
theorem doClassCleanups_law (c : T) : ClassCleanupsL c (loopM (classStep c)) := loop_from (At := ClassStepAt c) (step := classStep c) (fun _ _ _ _ => classStep_iff) false
theorem debug_law (c : T) : DebugL c (loopM (debugStep c)) := loop_from (At := DebugStepAt c) (step := debugStep c) (fun _ _ _ _ => debugStep_iff) false
def cA : V := triple (.obj 1) [] []
def cB : V := triple (.obj 2) [.int 5] [(cs "k", .int 3)]
def cuS (out : V := outV) : S := have_ [("self._outcome", out), ("self._cleanups", V.list [cA, cB]), ("cls._class_cleanups", V.list [cA, cB]), ("self._testMethodName", st "t"), ("outcome.success", .bool true), ("outcome.expecting_failure", .bool false), ("outcome.result", .obj 1), ("outcome.expectedFailure", .none)]
theorem doCleanups_wrong {p : Loop (Option String)} (w s) (d : (seen clnNs (p 6 none w s)).isSome = true ∧ (seen clnNs (loopM (cleanStep C1) 6 none w s)).isSome = true ∧ seen clnNs (p 6 none w s) ≠ seen clnNs (loopM (cleanStep C1) 6 none w s)) : ¬CleanupsL C1 p :=
  loop_wrong (At := CleanStepAt C1) (step := cleanStep C1) (fun _ _ _ _ => cleanStep_iff) clnNs 6 none w s d
theorem doClassCleanups_wrong {p : Loop Bool} (w) (d : (seen clnNs (p 6 false w (cuS))).isSome = true ∧ (seen clnNs (loopM (classStep C1) 6 false w (cuS))).isSome = true ∧ seen clnNs (p 6 false w (cuS)) ≠ seen clnNs (loopM (classStep C1) 6 false w (cuS))) : ¬ClassCleanupsL C1 p :=
  loop_wrong (At := ClassStepAt C1) (step := classStep C1) (fun _ _ _ _ => classStep_iff) clnNs 6 false w _ d
theorem debug_wrong {p : Loop Bool} (w) (d : (seen clnNs (p 6 false w (cuS))).isSome = true ∧ (seen clnNs (loopM (debugStep C1) 6 false w (cuS))).isSome = true ∧ seen clnNs (p 6 false w (cuS)) ≠ seen clnNs (loopM (debugStep C1) 6 false w (cuS))) : ¬DebugL C1 p :=
  loop_wrong (At := DebugStepAt C1) (step := debugStep C1) (fun _ _ _ _ => debugStep_iff) clnNs 6 false w _ d
/-- m, with the list n turned round before and after -/
def turned {α : Type} (who n : String) (m : M α) : M α := do
  let l ← listU (← fieldM who C1 n); set (who ++ "." ++ n) (V.list l.reverse)
  let r ← m
  let l ← listU (← fieldM who C1 n); set (who ++ "." ++ n) (V.list l.reverse)
  return r
/-- The first cleanup that was added runs first. -/
theorem doCleanups_wrong1 : ¬CleanupsL C1 (loopM fun a => turned "self" "_cleanups" (cleanStep C1 a)) := doCleanups_wrong w0 (cuS) (by decide +kernel)
/-- The first exception ends the loop. -/
theorem doCleanups_wrong2 : ¬CleanupsL C1 (loopM fun a => do
    let r ← cleanStep C1 a
    match r with | .inl (some q) => do if (← fieldM q oc "success") = .bool false then return .inr (.bool false) else return r | r => return r) := doCleanups_wrong (tell [.error RT]) (cuS) (by decide +kernel)
/-- None is the answer. -/
theorem doCleanups_wrong3 : ¬CleanupsL C1 (loopM fun a => do match ← cleanStep C1 a with | .inr _ => return .inr .none | r => return r) := doCleanups_wrong w0 (cuS) (by decide +kernel)
/-- Outside of a run there is no outcome, and nothing is done. -/
theorem doCleanups_wrong4 : ¬CleanupsL C1 (loopM fun a => do if a = none ∧ (← sf C1 "_outcome") = .none then return .inr .none else cleanStep C1 a) := doCleanups_wrong w0 (cuS .none) (by decide +kernel)
theorem doCleanups_wrong5 : ¬CleanupsL C1 (loopM fun a => altered (renamed "self._callCleanup" fun c => { c with kw := [] }) (cleanStep C1 a)) := doCleanups_wrong w0 (cuS) (by decide +kernel)
theorem doClassCleanups_wrong1 : ¬ClassCleanupsL C1 (loopM fun a => turned "cls" "_class_cleanups" (classStep C1 a)) := doClassCleanups_wrong w0 (by decide +kernel)
/-- The exceptions of the last time are kept. -/
theorem doClassCleanups_wrong2 : ¬ClassCleanupsL C1 (loopM fun a => if a = false then return .inl true else classStep C1 a) := doClassCleanups_wrong w0 (by decide +kernel)
/-- An exception comes out. -/
theorem doClassCleanups_wrong3 : ¬ClassCleanupsL C1 (loopM fun a => do let r ← classStep C1 a; if (← fieldM "cls" C1 "tearDown_exceptions") = .nil then return r else raise RT) := doClassCleanups_wrong (tell [.error RT]) (by decide +kernel)
/-- A KeyboardInterrupt is kept too. -/
theorem doClassCleanups_wrong4 : ¬ClassCleanupsL C1 (loopM fun a => tryX (classStep C1 a) ["KeyboardInterrupt"] fun e => do set "cls.tearDown_exceptions" (V.list [excInfo e]); return .inl true) := doClassCleanups_wrong (tell [.error KE]) (by decide +kernel)
/-- An exception of the test is caught, as in run. -/
theorem debug_wrong1 : ¬DebugL C1 (loopM fun a => tryX (debugStep C1 a) ["RuntimeError"] fun _ => return .inl true) := debug_wrong (byR [("self._callTestMethod", .error RT)] []) (by decide +kernel)
/-- A skipped test is left out in silence. -/
theorem debug_wrong2 : ¬DebugL C1 (loopM fun a => tryX (debugStep C1 a) ["SkipTest"] fun _ => return .inr .none) := debug_wrong (byR [("SkipTest", ax SK)] [("__unittest_skip__", yes)]) (by decide +kernel)
/-- The cleanups are left. -/
theorem debug_wrong3 : ¬DebugL C1 (loopM fun a => if a = true then return .inr .none else debugStep C1 a) := debug_wrong (byR [] []) (by decide +kernel)
theorem debug_wrong4 : ¬DebugL C1 (loopM fun a => if a = true then turned "self" "_cleanups" (debugStep C1 a) else debugStep C1 a) := debug_wrong (byR [] []) (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Ut
