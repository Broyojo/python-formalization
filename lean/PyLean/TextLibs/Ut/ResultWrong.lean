import PyLean.TextLibs.Ut.LogWrong
import PyLean.TextLibs.Ut.Result

/-! The laws of Lib/unittest/result.py up to stop(), and wrong functions that do not have them -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

def resNs : List String := ["self.failures", "self.errors", "self.skipped", "self.expectedFailures", "self.unexpectedSuccesses", "self.collectedDurations", "self.failfast", "self.testsRun", "self.shouldStop", "self.buffer", "self.tb_locals", "self._stdout_buffer", "self._stderr_buffer", "self._original_stdout", "self._original_stderr", "self._mirrorOutput", "sys.stdout", "sys.stderr"]
def named (k : Int) (l : List V) : V := .dict (V.list [.int (-1), .int k, V.list l])
def rsS (more : List (String × V) := []) : S := have_ (more ++ [("self.failures", named 0 []), ("self.errors", named 1 [.obj 90]), ("self.skipped", named 2 []), ("self.expectedFailures", named 3 []), ("self.unexpectedSuccesses", named 4 []), ("self.collectedDurations", named 5 []), ("self.failfast", .bool true), ("self.testsRun", .int 3), ("self.shouldStop", .bool false), ("self.buffer", .bool true), ("self.tb_locals", .bool false),
  ("self._stdout_buffer", .obj 11), ("self._stderr_buffer", .obj 12), ("self._original_stdout", .obj 13), ("self._original_stderr", .obj 14), ("self._mirrorOutput", .bool true), ("sys.stdout", .obj 15), ("sys.stderr", .obj 16)])

/-! ### failfast -/
def FailfastL (p : V → M V) : Prop := Obeys FailfastAt p
theorem failfast_law : FailfastL failfastU := obeys fun _ _ _ _ => failfastU_iff
theorem failfast_wrong {p} (w) (d : look resNs (p (.obj 1) w ab) ≠ look resNs (failfastU (.obj 1) w ab)) : ¬FailfastL p := not_obeys (At := FailfastAt) (fun _ _ _ _ => failfastU_iff) resNs (.obj 1) w ab d
/-- The method as it is -/
theorem failfast_wrong1 : ¬FailfastL (fun m => return m) := failfast_wrong w0 (by decide +kernel)
/-- Without functools.wraps, so that the name of the method is lost -/
theorem failfast_wrong2 : ¬FailfastL (fun m => return innerOf m) := failfast_wrong w0 (by decide +kernel)
/-- wraps gets the wrapper. -/
theorem failfast_wrong3 : ¬FailfastL (fun m => do let d ← call "functools.wraps" [innerOf m]; callV d [m]) := failfast_wrong (tell [o 7, o 8]) (by decide +kernel)
abbrev InnerArgs := V × List V × Names
def InnerRunL (p : InnerArgs → M V) : Prop := Obeys (fun a => InnerRunAt a.1 a.2.1 a.2.2) p
theorem innerRun_law : InnerRunL fun a => innerRun a.1 a.2.1 a.2.2 := obeys fun _ _ _ _ => innerRun_iff
theorem innerRun_wrong {p} (w s) (d : look resNs (p (.obj 1, [.int 5], [(cs "k", .int 6)]) w s) ≠ look resNs (innerRun (.obj 1) [.int 5] [(cs "k", .int 6)] w s)) : ¬InnerRunL p := not_obeys (f := fun a : InnerArgs => innerRun a.1 a.2.1 a.2.2) (fun _ _ _ _ => innerRun_iff) resNs _ w s d
/-- stop() comes behind the method. -/
theorem innerRun_wrong1 : ¬InnerRunL (fun a => do let r ← callV a.1 (me :: a.2.1) a.2.2; stopFirst; return r) := innerRun_wrong w0 rsS (by decide +kernel)
/-- An object without the attribute failfast stops. -/
theorem innerRun_wrong2 : ¬InnerRunL (fun a => do if (← truthM (← orClass "self.failfast" (.bool true))) = true then do let _ ← call "self.stop"; callV a.1 (me :: a.2.1) a.2.2 else callV a.1 (me :: a.2.1) a.2.2) := innerRun_wrong w0 ab (by decide +kernel)
/-- The keywords are dropped. -/
theorem innerRun_wrong3 : ¬InnerRunL (fun a => innerRun a.1 a.2.1 []) := innerRun_wrong w0 rsS (by decide +kernel)
/-- The answer of the method is thrown away. -/
theorem innerRun_wrong4 : ¬InnerRunL (fun a => lost (innerRun a.1 a.2.1 a.2.2)) := innerRun_wrong (tell [ok, o 7]) rsS (by decide +kernel)

/-! ### The object, and its output -/
abbrev InitArgs := Option V × Option V × Option V
def ResultInitL (p : InitArgs → M V) : Prop := Obeys ResultInitAt p
theorem resultInit_law : ResultInitL resultInit := obeys fun _ _ _ _ => resultInit_iff
theorem resultInit_wrong {p} (a s) (d : look resNs (p a w0 s) ≠ look resNs (resultInit a w0 s)) : ¬ResultInitL p := not_obeys (At := ResultInitAt) (fun _ _ _ _ => resultInit_iff) resNs a w0 s d
/-- One list for the failures and the errors -/
theorem resultInit_wrong1 : ¬ResultInitL (fun a => do let r ← resultInit a; match ← attr (cs "self.failures") with | some l => do set "self.errors" l; return r | none => return r) := resultInit_wrong (none, none, none) rsS (by decide +kernel)
/-- The stream takes the place of sys.stdout. -/
theorem resultInit_wrong2 : ¬ResultInitL (fun a => do let r ← resultInit a; match a.1 with | some v => do set "self._original_stdout" v; return r | none => return r) := resultInit_wrong (some (.obj 5), none, none) rsS (by decide +kernel)
/-- Another default: buffer is True. -/
theorem resultInit_wrong3 : ¬ResultInitL (fun a => do let r ← resultInit a; set "self.buffer" (.bool true); return r) := resultInit_wrong (none, none, none) rsS (by decide +kernel)
/-- A sys without stdout is no error. -/
theorem resultInit_wrong4 : ¬ResultInitL (fun a => quiet (resultInit a)) := resultInit_wrong (none, none, none) ab (by decide +kernel)
def StartTestL (p : T × V → M V) : Prop := Obeys (fun a => StartTestAt a.1 a.2) p
theorem startTest_law : StartTestL fun a => startTest a.1 a.2 := obeys fun _ _ _ _ => startTest_iff
theorem startTest_wrong {p} (w s) (d : look resNs (p (C1, .obj 1) w s) ≠ look resNs (startTest C1 (.obj 1) w s)) : ¬StartTestL p := not_obeys (f := fun a : T × V => startTest a.1 a.2) (fun _ _ _ _ => startTest_iff) resNs _ w s d
/-- The test is counted when the output is set up. -/
theorem startTest_wrong1 : ¬StartTestL (fun a => do let n ← sf a.1 "testsRun"; let r ← startTest a.1 a.2; let k ← sf a.1 "testsRun"; set "self.testsRun" n; set "self.testsRun" k; if n = .int 3 then return r else return n) := startTest_wrong w0 (rsS [("self.testsRun", .int 4)]) (by decide +kernel)
/-- _mirrorOutput stays. -/
theorem startTest_wrong2 : ¬StartTestL (fun a => do set "self.testsRun" (← plusOne (← sf a.1 "testsRun")); let _ ← call "self._setupStdout"; return .none) := startTest_wrong w0 rsS (by decide +kernel)
/-- Two are counted. -/
theorem startTest_wrong3 : ¬StartTestL (fun a => do set "self.testsRun" (← plusOne (← sf a.1 "testsRun")); startTest a.1 a.2) := startTest_wrong w0 rsS (by decide +kernel)
/-- A None is taken for 0. -/
theorem startTest_wrong4 : ¬StartTestL (fun a => do if (← sf a.1 "testsRun") = .none then do set "self.testsRun" (.int 0); startTest a.1 a.2 else startTest a.1 a.2) := startTest_wrong w0 (rsS [("self.testsRun", .none)]) (by decide +kernel)
def SetupStdoutL (p : T → M V) : Prop := Obeys SetupStdoutAt p
theorem setupStdout_law : SetupStdoutL setupStdout := obeys fun _ _ _ _ => setupStdout_iff
theorem setupStdout_wrong {p} (w s) (d : look resNs (p C1 w s) ≠ look resNs (setupStdout C1 w s)) : ¬SetupStdoutL p := not_obeys (At := SetupStdoutAt) (fun _ _ _ _ => setupStdout_iff) resNs C1 w s d
/-- Always a new buffer -/
theorem setupStdout_wrong1 : ¬SetupStdoutL (fun c => do set "self._stderr_buffer" .none; setupStdout c) := setupStdout_wrong (tell [o 7, o 8]) rsS (by decide +kernel)
/-- One buffer for both -/
theorem setupStdout_wrong2 : ¬SetupStdoutL (fun c => do let r ← setupStdout c; let o ← sf c "_stdout_buffer"; set "sys.stderr" o; return r) := setupStdout_wrong w0 rsS (by decide +kernel)
/-- `buffer` is not looked at. -/
theorem setupStdout_wrong3 : ¬SetupStdoutL (fun c => do set "sys.stdout" (← sf c "_stdout_buffer"); set "sys.stderr" (← sf c "_stderr_buffer"); return .none) := setupStdout_wrong w0 (rsS [("self.buffer", .bool false)]) (by decide +kernel)
/-- The buffer that is missing is the one of stdout. -/
theorem setupStdout_wrong4 : ¬SetupStdoutL (fun c => do if (← sf c "_stdout_buffer") = .none then do set "self._stderr_buffer" .none; setupStdout c else setupStdout c) := setupStdout_wrong (tell [o 7, o 8]) (rsS [("self._stdout_buffer", .none)]) (by decide +kernel)
def StopTestL (p : V → M V) : Prop := Obeys StopTestAt p
theorem stopTest_law : StopTestL stopTest := obeys fun _ _ _ _ => stopTest_iff
theorem stopTest_wrong {p} (w) (d : look resNs (p (.obj 1) w rsS) ≠ look resNs (stopTest (.obj 1) w rsS)) : ¬StopTestL p := not_obeys (At := StopTestAt) (fun _ _ _ _ => stopTest_iff) resNs (.obj 1) w rsS d
/-- _mirrorOutput is False before the output is given back: nothing is written. -/
theorem stopTest_wrong1 : ¬StopTestL (fun _ => do set "self._mirrorOutput" (.bool false); let _ ← call "self._restoreStdout"; return .none) := stopTest_wrong (tell [VE]) (by decide +kernel)
theorem stopTest_wrong2 : ¬StopTestL (fun _ => do let _ ← call "self._restoreStdout"; return .none) := stopTest_wrong w0 (by decide +kernel)
theorem stopTest_wrong3 : ¬StopTestL (fun t => quiet (stopTest t)) := stopTest_wrong (tell [VE]) (by decide +kernel)
def RestoreStdoutL (p : T → M V) : Prop := Obeys RestoreStdoutAt p
theorem restoreStdout_law : RestoreStdoutL restoreStdout := obeys fun _ _ _ _ => restoreStdout_iff
theorem restoreStdout_wrong {p} (w s) (d : look resNs (p C1 w s) ≠ look resNs (restoreStdout C1 w s)) : ¬RestoreStdoutL p := not_obeys (At := RestoreStdoutAt) (fun _ _ _ _ => restoreStdout_iff) resNs C1 w s d
def rsW (a b : String) : World := tell [o 21, .ok (st a), o 22, .ok (st b), o 23]
/-- No line feed is added. -/
theorem restoreStdout_wrong1 : ¬RestoreStdoutL (fun c => altered (fun k => { k with args := k.args.map fun v => if v = st "\nStdout:\na\n" then st "\nStdout:\na" else v }) (restoreStdout c)) := restoreStdout_wrong (rsW "a" "") rsS (by decide +kernel)
/-- What was written to stderr goes to stdout. -/
theorem restoreStdout_wrong2 : ¬RestoreStdoutL (fun c => do let e ← sf c "_original_stderr"; set "self._original_stderr" (← sf c "_original_stdout"); let r ← restoreStdout c; set "self._original_stderr" e; set "sys.stderr" e; return r) := restoreStdout_wrong (rsW "" "e") rsS (by decide +kernel)
/-- Written also when no test failed -/
theorem restoreStdout_wrong3 : ¬RestoreStdoutL (fun c => do let m ← sf c "_mirrorOutput"; set "self._mirrorOutput" (.bool true); let r ← restoreStdout c; set "self._mirrorOutput" m; return r) := restoreStdout_wrong (rsW "a" "e") (rsS [("self._mirrorOutput", .bool false)]) (by decide +kernel)
/-- The buffers are not emptied. -/
theorem restoreStdout_wrong4 : ¬RestoreStdoutL (fun c => do if (← truthM (← sf c "buffer")) = true then do set "sys.stdout" (← sf c "_original_stdout"); set "sys.stderr" (← sf c "_original_stderr"); return .none else return .none) := restoreStdout_wrong w0 (rsS [("self._mirrorOutput", .bool false)]) (by decide +kernel)
/-- `finally`: sys.stdout is given back also when the write failed. -/
theorem restoreStdout_wrong5 : ¬RestoreStdoutL (fun c => tryX (restoreStdout c) ["BaseException"] fun e => do set "sys.stdout" (← sf c "_original_stdout"); raise e) := restoreStdout_wrong (tell [VE]) rsS (by decide +kernel)
def StopL (p : Unit → M V) : Prop := Obeys StopAt p
theorem stop_law : StopL fun _ => stopU := obeys fun _ _ _ _ => stopU_iff
theorem stop_wrong {p : Unit → M V} (s) (d : look resNs (p () w0 s) ≠ look resNs (stopU w0 s)) : ¬StopL p := not_obeys (At := StopAt) (f := fun _ => stopU) (fun _ _ _ _ => stopU_iff) resNs () w0 s d
theorem stop_wrong1 : ¬StopL (fun _ => return .none) := stop_wrong rsS (by decide +kernel)
theorem stop_wrong2 : ¬StopL (fun _ => do set "self.shouldStop" (.int 1); return .none) := stop_wrong rsS (by decide +kernel)
theorem stop_wrong3 : ¬StopL (fun _ => do set "self.shouldStop" (.bool true); return .bool true) := stop_wrong rsS (by decide +kernel)

/-! ### What is added -/
abbrev AddArgs := T × V × V
def AddErrorL (p : AddArgs → M V) : Prop := Obeys (fun a => AddToAt "errors" a.1 a.2.1 a.2.2) p
def AddFailureL (p : AddArgs → M V) : Prop := Obeys (fun a => AddToAt "failures" a.1 a.2.1 a.2.2) p
theorem addError_law : AddErrorL fun a => addErrorR a.1 a.2.1 a.2.2 := obeys fun _ _ _ _ => addTo_iff
theorem addFailure_law : AddFailureL fun a => addFailureR a.1 a.2.1 a.2.2 := obeys fun _ _ _ _ => addTo_iff
def AA : AddArgs := (C1, .obj 1, .obj 2)
theorem addError_wrong {p} (w s) (d : look resNs (p AA w s) ≠ look resNs (addErrorR C1 (.obj 1) (.obj 2) w s)) : ¬AddErrorL p := not_obeys (f := fun a : AddArgs => addErrorR a.1 a.2.1 a.2.2) (fun _ _ _ _ => addTo_iff) resNs AA w s d
theorem addFailure_wrong {p} (w s) (d : look resNs (p AA w s) ≠ look resNs (addFailureR C1 (.obj 1) (.obj 2) w s)) : ¬AddFailureL p := not_obeys (f := fun a : AddArgs => addFailureR a.1 a.2.1 a.2.2) (fun _ _ _ _ => addTo_iff) resNs AA w s d
/-- The one for the other -/
theorem addError_wrong1 : ¬AddErrorL (fun a => addFailureR a.1 a.2.1 a.2.2) := addError_wrong w0 rsS (by decide +kernel)
/-- Without failfast -/
theorem addError_wrong2 : ¬AddErrorL (fun a => do addText a.1 "errors" a.2.1 a.2.2 a.2.1; set "self._mirrorOutput" (.bool true); return .none) := addError_wrong w0 rsS (by decide +kernel)
/-- The list is looked for behind the text: a list that _exc_info_to_string puts there gets the error. -/
theorem addError_wrong3 : ¬AddErrorL (fun a => do stopFirst; let t ← call "self._exc_info_to_string" [a.2.2, a.2.1]; appendTo "self.errors" (noField a.1 "errors") (V.list [a.2.1, t]); set "self._mirrorOutput" (.bool true); return .none) :=
  addError_wrong ⟨fun c s => (ok, if c.fn = cs "self._exc_info_to_string" then (s.put [(cs "self.errors", named 9 [])]).attrs else s.attrs), fun _ _ => ([], none)⟩ rsS (by decide +kernel)
/-- An exception in the text leaves the output to be shown. -/
theorem addError_wrong4 : ¬AddErrorL (fun a => do set "self._mirrorOutput" (.bool true); addErrorR a.1 a.2.1 a.2.2) := addError_wrong (tell [ok, VE]) (rsS [("self._mirrorOutput", .bool false)]) (by decide +kernel)
theorem addFailure_wrong1 : ¬AddFailureL (fun a => addErrorR a.1 a.2.1 a.2.2) := addFailure_wrong w0 rsS (by decide +kernel)
/-- The exception and the test change their places. -/
theorem addFailure_wrong2 : ¬AddFailureL (fun a => do stopFirst; addText a.1 "failures" a.2.1 a.2.1 a.2.2; set "self._mirrorOutput" (.bool true); return .none) := addFailure_wrong w0 rsS (by decide +kernel)
theorem addFailure_wrong3 : ¬AddFailureL (fun a => do let r ← addFailureR a.1 a.2.1 a.2.2; set "self._mirrorOutput" (.bool false); return r) := addFailure_wrong w0 rsS (by decide +kernel)
abbrev SubArgs := T × V × V × V
def AddSubTestL (p : SubArgs → M V) : Prop := Obeys (fun a => AddSubTestAt a.1 a.2.1 a.2.2.1 a.2.2.2) p
theorem addSubTest_law : AddSubTestL fun a => addSubTestR a.1 a.2.1 a.2.2.1 a.2.2.2 := obeys fun _ _ _ _ => addSubTestR_iff
theorem addSubTest_wrong {p} (e w) (d : look resNs (p (C1, .obj 1, .obj 2, e) w rsS) ≠ look resNs (addSubTestR C1 (.obj 1) (.obj 2) e w rsS)) : ¬AddSubTestL p := not_obeys (f := fun a : SubArgs => addSubTestR a.1 a.2.1 a.2.2.1 a.2.2.2) (fun _ _ _ _ => addSubTestR_iff) resNs _ w rsS d
def err3 : V := V.list [.obj 31, .obj 32, .obj 33]
/-- The test is kept, not the subtest. -/
theorem addSubTest_wrong1 : ¬AddSubTestL (fun a => addSubTestR a.1 a.2.1 a.2.1 a.2.2.2) := addSubTest_wrong err3 (tell [ok, o 5, yes, .ok (st "t")]) (by decide +kernel)
/-- All are errors. -/
theorem addSubTest_wrong2 : ¬AddSubTestL (fun a => if a.2.2.2 = .none then return .none else addErrorR a.1 a.2.2.1 a.2.2.2) := addSubTest_wrong err3 (tell [ok, o 5, yes, .ok (st "t")]) (by decide +kernel)
/-- `if err`: an empty tuple is a success. -/
theorem addSubTest_wrong3 : ¬AddSubTestL (fun a => if a.2.2.2 = .nil then return .none else addSubTestR a.1 a.2.1 a.2.2.1 a.2.2.2) := addSubTest_wrong .nil w0 (by decide +kernel)
/-- A subtest that ended well with failfast stops. -/
theorem addSubTest_wrong4 : ¬AddSubTestL (fun a => do if a.2.2.2 = .none then do stopFirst; return .none else addSubTestR a.1 a.2.1 a.2.2.1 a.2.2.2) := addSubTest_wrong .none w0 (by decide +kernel)
/-- A key that is an object equal to 0 is not found: only an int or a bool is. -/
def objKey : V := .dict (V.list [V.list [.obj 7, .obj 8]])
theorem addSubTest_wrong5 : ¬AddSubTestL (fun a => if a.2.2.2 = objKey then do stopFirst; raise noZero else addSubTestR a.1 a.2.1 a.2.2.1 a.2.2.2) := addSubTest_wrong objKey (tell [ok, o 8, o 5, yes, .ok (st "t")]) (by decide +kernel)
/-- The first value of a dict, whatever its key is -/
theorem addSubTest_wrong6 : ¬AddSubTestL (fun a => addSubTestR a.1 a.2.1 a.2.2.1 (match a.2.2.2 with | .dict (.cons (.cons _ (.cons v .nil)) _) => V.list [v] | e => e)) := addSubTest_wrong (.dict (V.list [V.list [.int 1, .obj 8]])) w0 (by decide +kernel)
def AddSkipL (p : AddArgs → M V) : Prop := Obeys (fun a => AddSkipAt a.1 a.2.1 a.2.2) p
theorem addSkip_law : AddSkipL fun a => addSkipR a.1 a.2.1 a.2.2 := obeys fun _ _ _ _ => addSkipR_iff
theorem addSkip_wrong {p} (s) (d : look resNs (p AA w0 s) ≠ look resNs (addSkipR C1 (.obj 1) (.obj 2) w0 s)) : ¬AddSkipL p := not_obeys (f := fun a : AddArgs => addSkipR a.1 a.2.1 a.2.2) (fun _ _ _ _ => addSkipR_iff) resNs AA w0 s d
/-- The reason is dropped. -/
theorem addSkip_wrong1 : ¬AddSkipL (fun a => do appendTo "self.skipped" (noField a.1 "skipped") a.2.1; return .none) := addSkip_wrong rsS (by decide +kernel)
theorem addSkip_wrong2 : ¬AddSkipL (fun a => addSkipR a.1 a.2.2 a.2.1) := addSkip_wrong rsS (by decide +kernel)
/-- A skip with failfast stops. -/
theorem addSkip_wrong3 : ¬AddSkipL (fun a => do stopFirst; addSkipR a.1 a.2.1 a.2.2) := addSkip_wrong rsS (by decide +kernel)
theorem addSkip_wrong4 : ¬AddSkipL (fun a => quiet (addSkipR a.1 a.2.1 a.2.2)) := addSkip_wrong ab (by decide +kernel)
def AddExpectedL (p : AddArgs → M V) : Prop := Obeys (fun a => AddExpectedAt a.1 a.2.1 a.2.2) p
theorem addExpected_law : AddExpectedL fun a => addExpectedR a.1 a.2.1 a.2.2 := obeys fun _ _ _ _ => addExpectedR_iff
theorem addExpected_wrong {p} (w s) (d : look resNs (p AA w s) ≠ look resNs (addExpectedR C1 (.obj 1) (.obj 2) w s)) : ¬AddExpectedL p := not_obeys (f := fun a : AddArgs => addExpectedR a.1 a.2.1 a.2.2) (fun _ _ _ _ => addExpectedR_iff) resNs AA w s d
/-- As a failure: the output is shown. -/
theorem addExpected_wrong1 : ¬AddExpectedL (fun a => do let r ← addExpectedR a.1 a.2.1 a.2.2; set "self._mirrorOutput" (.bool true); return r) := addExpected_wrong w0 (rsS [("self._mirrorOutput", .bool false)]) (by decide +kernel)
/-- With failfast -/
theorem addExpected_wrong2 : ¬AddExpectedL (fun a => do stopFirst; addExpectedR a.1 a.2.1 a.2.2) := addExpected_wrong w0 rsS (by decide +kernel)
/-- The exception itself is kept, not its text. -/
theorem addExpected_wrong3 : ¬AddExpectedL (fun a => do appendTo "self.expectedFailures" (noField a.1 "expectedFailures") (V.list [a.2.1, a.2.2]); return .none) := addExpected_wrong w0 rsS (by decide +kernel)
def AddUnexpectedL (p : T × V → M V) : Prop := Obeys (fun a => AddUnexpectedAt a.1 a.2) p
theorem addUnexpected_law : AddUnexpectedL fun a => addUnexpectedR a.1 a.2 := obeys fun _ _ _ _ => addUnexpectedR_iff
theorem addUnexpected_wrong {p} (w) (d : look resNs (p (C1, .obj 1) w rsS) ≠ look resNs (addUnexpectedR C1 (.obj 1) w rsS)) : ¬AddUnexpectedL p := not_obeys (f := fun a : T × V => addUnexpectedR a.1 a.2) (fun _ _ _ _ => addUnexpectedR_iff) resNs _ w rsS d
/-- Without failfast -/
theorem addUnexpected_wrong1 : ¬AddUnexpectedL (fun a => do appendTo "self.unexpectedSuccesses" (noField a.1 "unexpectedSuccesses") a.2; return .none) := addUnexpected_wrong w0 (by decide +kernel)
/-- A tuple of one, as the other lists have tuples -/
theorem addUnexpected_wrong2 : ¬AddUnexpectedL (fun a => addUnexpectedR a.1 (V.list [a.2])) := addUnexpected_wrong w0 (by decide +kernel)
/-- An exception of stop() is taken. -/
theorem addUnexpected_wrong3 : ¬AddUnexpectedL (fun a => quiet (addUnexpectedR a.1 a.2)) := addUnexpected_wrong (tell [VE]) (by decide +kernel)
def AddDurationRL (p : V × V → M V) : Prop := Obeys (fun a => AddDurationRAt a.1 a.2) p
theorem addDuration_law' : AddDurationRL fun a => addDurationR a.1 a.2 := obeys fun _ _ _ _ => addDurationR_iff
theorem addDuration_wrong' {p} (w s) (d : look resNs (p (.obj 1, .int 2) w s) ≠ look resNs (addDurationR (.obj 1) (.int 2) w s)) : ¬AddDurationRL p := not_obeys (f := fun a : V × V => addDurationR a.1 a.2) (fun _ _ _ _ => addDurationR_iff) resNs _ w s d
/-- The test itself is kept. -/
theorem addDuration_wrongA : ¬AddDurationRL (fun a => do match ← attr (cs "self.collectedDurations") with | some l => do appendBack "self.collectedDurations" l (V.list [a.1, a.2]); return .none | none => return .none) := addDuration_wrong' (tell [.ok (st "t")]) rsS (by decide +kernel)
/-- An old result without the list is an error. -/
theorem addDuration_wrongB : ¬AddDurationRL (fun a => do let t ← strM a.1; appendTo "self.collectedDurations" (noField C1 "collectedDurations") (V.list [.str t, a.2]); return .none) := addDuration_wrong' (tell [.ok (st "t")]) ab (by decide +kernel)
/-- An exception of str(test) is taken. -/
theorem addDuration_wrongC : ¬AddDurationRL (fun a => quiet (addDurationR a.1 a.2)) := addDuration_wrong' (tell [VE]) rsS (by decide +kernel)
def WasSuccessfulL (p : T → M V) : Prop := Obeys WasSuccessfulAt p
theorem wasSuccessful_law : WasSuccessfulL wasSuccessful := obeys fun _ _ _ _ => wasSuccessful_iff
theorem wasSuccessful_wrong {p} (w s) (d : look resNs (p C1 w s) ≠ look resNs (wasSuccessful C1 w s)) : ¬WasSuccessfulL p := not_obeys (At := WasSuccessfulAt) (fun _ _ _ _ => wasSuccessful_iff) resNs C1 w s d
/-- Unexpected successes are not looked at. -/
theorem wasSuccessful_wrong1 : ¬WasSuccessfulL (fun c => do let f ← lenM (← sf c "failures"); let e ← lenM (← sf c "errors"); return .bool (decide (f = 0 ∧ e = 0))) := wasSuccessful_wrong w0 (rsS [("self.errors", named 1 []), ("self.unexpectedSuccesses", named 4 [.obj 1])]) (by decide +kernel)
/-- As many failures as errors -/
theorem wasSuccessful_wrong2 : ¬WasSuccessfulL (fun c => do let f ← lenM (← sf c "failures"); let e ← lenM (← sf c "errors"); return .bool (decide (f = e))) := wasSuccessful_wrong w0 (rsS [("self.failures", named 0 [.obj 1])]) (by decide +kernel)
/-- An old result without unexpectedSuccesses failed. -/
theorem wasSuccessful_wrong3 : ¬WasSuccessfulL (fun c => do let r ← wasSuccessful c; if (← attr (cs "self.unexpectedSuccesses")) = none then return .bool false else return r) := wasSuccessful_wrong w0 (have_ [("self.failures", named 0 []), ("self.errors", named 1 [])]) (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Ut
