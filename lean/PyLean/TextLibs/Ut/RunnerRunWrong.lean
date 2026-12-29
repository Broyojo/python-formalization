import PyLean.TextLibs.Ut.RunnerWrong
import PyLean.TextLibs.Ut.RunnerRun

/-! The laws of TextTestRunner (Lib/unittest/runner.py:180-312), and wrong functions that do not have them -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### The object, and the result that it makes -/
def TextRunnerL (p : RunnerArgs → M V) : Prop := Obeys TextRunnerAt p
theorem textRunner_law : TextRunnerL textRunner := obeys fun _ _ _ _ => textRunner_iff
def stdS : S := have_ [("sys.stderr", .obj 16), ("sys.stdout", .obj 15)]
theorem textRunner_wrong {p} (a) (d : look ttNs (p a (tell [o 5]) stdS) ≠ look ttNs (textRunner a (tell [o 5]) stdS)) : ¬TextRunnerL p := not_obeys (At := TextRunnerAt) (fun _ _ _ _ => textRunner_iff) ttNs a _ _ d
/-- sys.stdout -/
theorem textRunner_wrong1 : ¬TextRunnerL (fun a => do if dflt a.stream .none = .none then textRunner { a with stream := some (← sysM "stdout") } else textRunner a) := textRunner_wrong {} (by decide +kernel)
/-- Another default of descriptions, of verbosity, of buffer -/
theorem textRunner_wrong2 : ¬TextRunnerL (fun a => textRunner { a with descriptions := some (dflt a.descriptions .none) }) := textRunner_wrong {} (by decide +kernel)
theorem textRunner_wrong3 : ¬TextRunnerL (fun a => textRunner { a with verbosity := some (dflt a.verbosity (.int 0)) }) := textRunner_wrong {} (by decide +kernel)
theorem textRunner_wrong4 : ¬TextRunnerL (fun a => textRunner { a with buffer := some (dflt a.buffer (.bool true)) }) := textRunner_wrong {} (by decide +kernel)
/-- The stream is not wrapped. -/
theorem textRunner_wrong5 : ¬TextRunnerL (fun a => do let r ← textRunner a; set "self.stream" (dflt a.stream .none); return r) := textRunner_wrong { stream := some (.obj 1) } (by decide +kernel)
/-- A resultclass None is kept on the object, where it hides the one of the class. -/
theorem textRunner_wrong6 : ¬TextRunnerL (fun a => do let r ← textRunner a; set "self.resultclass" (dflt a.resultclass .none); return r) := textRunner_wrong {} (by decide +kernel)
/-- tb_locals is dropped. -/
theorem textRunner_wrong7 : ¬TextRunnerL (fun a => textRunner { a with tbLocals := none }) := textRunner_wrong { tbLocals := some (.bool true) } (by decide +kernel)
def MakeResultL (p : T → M V) : Prop := Obeys MakeResultAt p
theorem makeResult_law : MakeResultL makeResult := obeys fun _ _ _ _ => makeResult_iff
def runS (more : List (String × V) := []) : S := have_ (more ++ [("self.stream", .obj 50), ("self.descriptions", .bool true), ("self.verbosity", .int 1), ("self.failfast", .bool false), ("self.buffer", .bool true), ("self.tb_locals", .bool false), ("self.durations", .none), ("self.warnings", st "default")])
theorem makeResult_wrong {p} (w s) (d : look ttNs (p C1 w s) ≠ look ttNs (makeResult C1 w s)) : ¬MakeResultL p := not_obeys (At := MakeResultAt) (fun _ _ _ _ => makeResult_iff) ttNs C1 w s d
/-- The durations are not given. -/
theorem makeResult_wrong1 : ¬MakeResultL (fun c => makeWith c (return [])) := makeResult_wrong w0 (runS) (by decide +kernel)
/-- A TypeError goes on. -/
theorem makeResult_wrong2 : ¬MakeResultL (fun c => makeWith c (do return [(cs "durations", ← sf c "durations")])) := makeResult_wrong (tell [.error TE, o 5]) (runS) (by decide +kernel)
/-- Any exception means that the constructor is of the old kind. -/
theorem makeResult_wrong3 : ¬MakeResultL (fun c => tryX (makeResult c) ["Exception"] fun _ => makeWith c (return [])) := makeResult_wrong (tell [VE, o 5]) (runS) (by decide +kernel)
/-- Always TextTestResult -/
theorem makeResult_wrong4 : ¬MakeResultL (fun c => do let r ← attr (cs "self.resultclass"); set "self.resultclass" (cls "TextTestResult"); let x ← makeResult c; set "self.resultclass" (r.getD .none); return x) := makeResult_wrong w0 (runS [("self.resultclass", .obj 9)]) (by decide +kernel)

/-! ### The slowest tests -/
def DurKeyL (p : V → M V) : Prop := Obeys DurKeyAt p
theorem durKey_law : DurKeyL durKey := obeys fun _ _ _ _ => durKey_iff
theorem durKey_wrong {p} (v) (d : look ttNs (p v w0 ab) ≠ look ttNs (durKey v w0 ab)) : ¬DurKeyL p := not_obeys (At := DurKeyAt) (fun _ _ _ _ => durKey_iff) ttNs v w0 ab d
theorem durKey_wrong1 : ¬DurKeyL firstU := durKey_wrong (V.list [.int 1, .int 2]) (by decide +kernel)
/-- The last member -/
theorem durKey_wrong2 : ¬DurKeyL (fun v => match v.members.bind List.getLast? with | some x => return x | none => durKey v) := durKey_wrong (V.list [.int 1, .int 2, .int 3]) (by decide +kernel)
/-- A row without a time is 0. -/
theorem durKey_wrong3 : ¬DurKeyL (fun v => tryX (durKey v) ["IndexError"] fun _ => return .int 0) := durKey_wrong (V.list [.int 1]) (by decide +kernel)
def PrintDurationsL (p : T × V → M V) : Prop := Obeys (fun a => PrintDurationsAt a.1 a.2) p
theorem printDurations_law : PrintDurationsL fun a => printDurations a.1 a.2 := obeys fun _ _ _ _ => printDurations_iff
theorem printDurations_wrong {p} (w s) (d : look ttNs (p (C1, .obj 1) w s) ≠ look ttNs (printDurations C1 (.obj 1) w s)) : ¬PrintDurationsL p := not_obeys (f := fun a : T × V => printDurations a.1 a.2) (fun _ _ _ _ => printDurations_iff) ttNs _ w s d
/-- Two times, obj 31 and obj 32; `tiny` says whether they are less than 0.001. -/
def durW (tiny : Bool) : World := rnW [("collectedDurations", .ok (V.list [.obj 1])), ("separator2", .error AE)] [("sorted", .ok (listV [V.list [st "a", .obj 31], V.list [st "b", .obj 32]])), ("<", .ok (.bool tiny)), ("%.3f", .ok (st "0.500"))]
def durS (n v : Int) : S := runS [("self.durations", .int n), ("self.verbosity", .int v)]
/-- Only the first is shown when all are asked for: 0 is taken for a number like the others. -/
theorem printDurations_wrong1 : ¬PrintDurationsL (fun a => do let d ← sf a.1 "durations"; if d = .int 0 then do set "self.durations" (.int 1); let r ← printDurations a.1 a.2; set "self.durations" d; return r else printDurations a.1 a.2) := printDurations_wrong (durW false) (durS 0 1) (by decide +kernel)
/-- One row too many -/
theorem printDurations_wrong2 : ¬PrintDurationsL (fun a => do let d ← sf a.1 "durations"; if d = .int 1 then do set "self.durations" (.int 2); let r ← printDurations a.1 a.2; set "self.durations" d; return r else printDurations a.1 a.2) := printDurations_wrong (durW false) (durS 1 1) (by decide +kernel)
/-- The fastest first -/
theorem printDurations_wrong3 : ¬PrintDurationsL (fun a => altered (renamed "sorted" fun c => { c with kw := [(cs "key", durKeyName)] }) (printDurations a.1 a.2)) := printDurations_wrong (durW false) (durS 1 1) (by decide +kernel)
/-- Sorted by the name of the test -/
theorem printDurations_wrong4 : ¬PrintDurationsL (fun a => altered (renamed "sorted" fun c => { c with kw := [(cs "reverse", .bool true)] }) (printDurations a.1 a.2)) := printDurations_wrong (durW false) (durS 1 1) (by decide +kernel)
/-- The short ones are hidden with -v too. -/
theorem printDurations_wrong5 : ¬PrintDurationsL (fun a => do let v ← sf a.1 "verbosity"; set "self.verbosity" (.int 1); let r ← printDurations a.1 a.2; set "self.verbosity" v; return r) := printDurations_wrong (durW true) (durS 0 2) (by decide +kernel)
/-- Nothing is said of the hidden ones. -/
theorem printDurations_wrong6 : ¬PrintDurationsL (fun a => altered (renamed "()" fun c => if c.args.getLast? = some (st hiddenLine) then { c with args := c.args.dropLast ++ [st ""] } else c) (printDurations a.1 a.2)) := printDurations_wrong (durW true) (durS 0 1) (by decide +kernel)
/-- A title without a table -/
theorem printDurations_wrong7 : ¬PrintDurationsL (fun a => do if (← truthM (← readP a.2 "collectedDurations")) = true then printDurations a.1 a.2 else do sayW a.1 "writeln" [st "Slowest test durations"]; return .none) := printDurations_wrong (rnW [("collectedDurations", .ok .nil)]) (durS 0 1) (by decide +kernel)

/-! ### The run -/
def RunTL (p : T × V → M V) : Prop := Obeys (fun a => RunTAt a.1 a.2) p
theorem runT_law : RunTL fun a => runT a.1 a.2 := obeys fun _ _ _ _ => runT_iff
theorem runT_wrong {p} (w s) (d : look ttNs (p (C1, .obj 1) w s) ≠ look ttNs (runT C1 (.obj 1) w s)) : ¬RunTL p := not_obeys (f := fun a : T × V => runT a.1 a.2) (fun _ _ _ _ => runT_iff) ttNs _ w s d
/-- A run: the counts of the result, whether it was successful, and what a call of an object does. The result is obj 2. -/
def runWorld (n : Int) (f e x u k : Nat) (ok' : A) (more : List (String × A) := []) : World :=
  let l (i : Nat) : A := .ok (V.list (List.replicate i .none))
  rnW [("testsRun", .ok (.int n)), ("failures", l f), ("errors", l e), ("expectedFailures", l x), ("unexpectedSuccesses", l u), ("skipped", l k), ("separator2", .error AE)]
    (more ++ [("self._makeResult", o 2), ("()", ok'), ("-", o 40), ("%.3f", .ok (st "0.100")), ("get_theme", o 60), ("warnings.catch_warnings", o 45), ("time.perf_counter", o 41)])
/-- Text that is written is changed. -/
def rewritten (f : T → T) (m : M V) : M V := altered (renamed "()" fun c => match c.args with | [g, .str t] => { c with args := [g, .str (f t)] } | _ => c) m
/-- `Ran 1 tests` -/
theorem runT_wrong1 : ¬RunTL (fun a => rewritten (fun t => if t = cs "Ran 1 test in 0.100s" then cs "Ran 1 tests in 0.100s" else t) (runT a.1 a.2)) := runT_wrong (runWorld 1 0 0 0 0 0 yes) (runS) (by decide +kernel)
/-- A run without a test is OK. -/
theorem runT_wrong2 : ¬RunTL (fun a => rewritten (fun t => if t = cs "<w>NO TESTS RAN</>" then cs "<p>OK</>" else t) (runT a.1 a.2)) := runT_wrong (runWorld 0 0 0 0 0 0 yes) (runS) (by decide +kernel)
/-- NO TESTS RAN also when tests were skipped -/
theorem runT_wrong3 : ¬RunTL (fun a => rewritten (fun t => if t = cs "<p>OK</>" then cs "<w>NO TESTS RAN</>" else t) (runT a.1 a.2)) := runT_wrong (runWorld 0 0 0 0 0 2 yes) (runS) (by decide +kernel)
/-- The unexpected successes are counted among the failures. -/
theorem runT_wrong4 : ¬RunTL (fun a => rewritten (fun t => if t = cs " (<i>failures=1</>, <f>unexpected successes=1</>)" then cs " (<i>failures=2</>)" else t) (runT a.1 a.2)) := runT_wrong (runWorld 3 1 0 0 1 0 no) (runS) (by decide +kernel)
/-- The answer is None. -/
theorem runT_wrong5 : ¬RunTL (fun a => lost (runT a.1 a.2)) := runT_wrong (runWorld 1 0 0 0 0 0 yes) (runS) (by decide +kernel)
/-- The flag failfast is not handed to the result. -/
theorem runT_wrong6 : ¬RunTL (fun a => altered (renamed "setattr" fun c => match c.args with | [r, .str n, v] => if n = cs "failfast" then { c with args := [r, .str n, .bool true] } else { c with args := [r, .str n, v] } | _ => c) (runT a.1 a.2)) := runT_wrong (runWorld 1 0 0 0 0 0 yes) (runS) (by decide +kernel)
/-- `simplefilter('default')` whatever is asked for -/
theorem runT_wrong7 : ¬RunTL (fun a => altered (renamed "warnings.simplefilter" fun c => { c with args := [st "default"] }) (runT a.1 a.2)) := runT_wrong (runWorld 1 0 0 0 0 0 yes) (runS [("self.warnings", st "error")]) (by decide +kernel)
/-- An exception of the test is swallowed. -/
theorem runT_wrong8 : ¬RunTL (fun a => quiet (runT a.1 a.2)) := runT_wrong (runWorld 1 0 0 0 0 0 VE) (runS) (by decide +kernel)
/-- stopTestRun is not asked behind an exception. -/
theorem runT_wrong9 : ¬RunTL (fun a => do
    let result ← call "self._makeResult"; let _ ← call "registerResult" [result]
    let _ ← setV result "failfast" (← sf a.1 "failfast"); let _ ← setV result "buffer" (← sf a.1 "buffer"); let _ ← setV result "tb_locals" (← sf a.1 "tb_locals")
    match ← caughtBy (do let t ← call "time.perf_counter"; callHook result "startTestRun"; let _ ← callV a.2 [result]; callHook result "stopTestRun"; return (t, ← call "time.perf_counter")) with
    | none => raise unboundTime
    | some (x, y) => do let taken ← minusM y x; let _ ← meth result "printErrors"; report2 a.1 result taken) :=
  runT_wrong (rnW [("startTestRun", .ok .none), ("stopTestRun", o 42)] [("self._makeResult", o 2), ("()", VE), ("warnings.catch_warnings", o 45), ("time.perf_counter", o 41)]) (runS [("self.warnings", .none)]) (by decide +kernel)
/-- An AttributeError of len means that there are no counts. -/
theorem runT_wrong10 : ¬RunTL (fun a => tryX (runT a.1 a.2) ["AttributeError"] fun _ => return .obj 2) := runT_wrong (rnW [("testsRun", .ok (.int 1)), ("separator2", .error AE)] [("self._makeResult", o 2), ("()", yes), ("-", o 40), ("%.3f", .ok (st "0.100")), ("get_theme", o 60), ("warnings.catch_warnings", o 45), ("time.perf_counter", o 41), ("len", .error AE)]) (runS) (by decide +kernel)
/-- The parts in another order: the skipped tests at the end -/
theorem runT_wrong11 : ¬RunTL (fun a => rewritten (fun t => if t = cs " (<w>skipped=1</>, <w>expected failures=1</>)" then cs " (<w>expected failures=1</>, <w>skipped=1</>)" else t) (runT a.1 a.2)) := runT_wrong (runWorld 3 0 0 1 0 1 yes) (runS) (by decide +kernel)
/-- The durations are printed when they were not asked for. -/
theorem runT_wrong12 : ¬RunTL (fun a => do let d ← sf a.1 "durations"; if d = .none then do set "self.durations" (.int 0); let r ← runT a.1 a.2; set "self.durations" d; return r else runT a.1 a.2) := runT_wrong (runWorld 1 0 0 0 0 0 yes) (runS) (by decide +kernel)
/-- `len(a), len(b), len(c)` without map(): the StopIteration of a len goes on as it is. -/
theorem runT_wrong13 : ¬RunTL (fun a => tryX (runT a.1 a.2) ["ValueError"] fun _ => raise (builtinX "StopIteration" [])) := runT_wrong (rnW [("testsRun", .ok (.int 1)), ("separator2", .error AE), ("expectedFailures", .ok .nil)] [("self._makeResult", o 2), ("()", yes), ("-", o 40), ("%.3f", .ok (st "0.100")), ("get_theme", o 60), ("warnings.catch_warnings", o 45), ("time.perf_counter", o 41), ("len", .error (builtinX "StopIteration" []))]) (runS) (by decide +kernel)

/-! ### What the entries say -/
def WritelnHere : Prop := WritelnInitL writelnInit ∧ WritelnAttrL writelnAttr ∧ WritelnL writelnA
theorem writelnHere : WritelnHere := ⟨writelnInit_law, writelnAttr_law, writeln_law⟩
def TextResultHere : Prop := TextInitL textInitA ∧ (DescriptionL fun a => getDescription a.1 a.2) ∧ (StartTestTL fun a => startTestT a.1 a.2) ∧ WriteStatusL fun a => writeStatus a.1 a.2.1 a.2.2
theorem textResultHere : TextResultHere := ⟨textInit_law, description_law, startTestT_law, writeStatus_law⟩
def TextAddHere : Prop := (AddSubTestTL fun a => addSubTestT a.1 a.2.1 a.2.2.1 a.2.2.2) ∧ (AddSuccessTL fun a => addSuccessT a.1 a.2) ∧ (AddErrorTL fun a => addErrorT a.1 a.2.1 a.2.2) ∧ (AddFailureTL fun a => addFailureT a.1 a.2.1 a.2.2) ∧
  (AddSkipTL fun a => addSkipT a.1 a.2.1 a.2.2) ∧ (AddExpectedTL fun a => addExpectedT a.1 a.2.1 a.2.2) ∧ AddUnexpectedTL fun a => addUnexpectedT a.1 a.2
theorem textAddHere : TextAddHere := ⟨addSubTestT_law, addSuccessT_law, addErrorT_law, addFailureT_law, addSkipT_law, addExpectedT_law, addUnexpectedT_law⟩
def TextErrorsHere : Prop := (PrintErrorsTL fun c n => loopM (printErrorsT c) n (.start, .none)) ∧ PrintErrorListL fun a n => loopM (printErrorList a.1 a.2.1 a.2.2) n (.start, .none)
theorem textErrorsHere : TextErrorsHere := ⟨printErrorsT_law, printErrorList_law⟩
def RunnerInitHere : Prop := TextRunnerL textRunner ∧ MakeResultL makeResult
theorem runnerInitHere : RunnerInitHere := ⟨textRunner_law, makeResult_law⟩
def RunnerDurationsHere : Prop := (PrintDurationsL fun a => printDurations a.1 a.2) ∧ DurKeyL durKey
theorem runnerDurationsHere : RunnerDurationsHere := ⟨printDurations_law, durKey_law⟩
def RunnerRunHere : Prop := RunTL fun a => runT a.1 a.2
theorem runnerRunHere : RunnerRunHere := runT_law
end PyLean.TextLibs.Pdb.Out.Dt.Ut
