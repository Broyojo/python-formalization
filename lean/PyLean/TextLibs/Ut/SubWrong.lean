import PyLean.TextLibs.Ut.CaseWrong2
import PyLean.TextLibs.Ut.Run

/-! The laws of _SubTest (Ut/Case.lean) and of TestCase.subTest (Ut/Run.lean), and wrong functions that do not have them -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

def sbNs : List String := ["self._message", "self.test_case", "self.params", "self.failureException", "self._subtest", "outcome.success", "outcome.expectedFailure"]
def SubInitL (p : V × V × V → M V) : Prop := Obeys (fun a => SubInitAt a.1 a.2.1 a.2.2) p
theorem subInit_law : SubInitL fun a => subInit a.1 a.2.1 a.2.2 := obeys fun _ _ _ _ => subInit_iff
theorem subInit_wrong {p} (w) (d : look sbNs (p (.obj 1, .obj 2, .obj 3) w ab) ≠ look sbNs (subInit (.obj 1) (.obj 2) (.obj 3) w ab)) : ¬SubInitL p := not_obeys (f := fun a : V × V × V => subInit a.1 a.2.1 a.2.2) (fun _ _ _ _ => subInit_iff) sbNs (_, _, _) w ab d
theorem subInit_wrong1 : ¬SubInitL (fun a => clAfter (subInit a.1 a.2.1 a.2.2) [("self.failureException", cls "AssertionError")]) := subInit_wrong (tell [ok, o 7]) (by decide +kernel)
theorem subInit_wrong2 : ¬SubInitL (fun a => subInit a.1 a.2.2 a.2.1) := subInit_wrong w0 (by decide +kernel)
theorem subInit_wrong3 : ¬SubInitL (fun a => quiet (subInit a.1 a.2.1 a.2.2) "AttributeError") := subInit_wrong (tell [ok, .error AE]) (by decide +kernel)

def SubDescriptionL (p : T → M V) : Prop := Obeys SubDescriptionAt p
def SubIdL (p : T → M V) : Prop := Obeys SubIdAt p
def SubShortL (p : T → M V) : Prop := Obeys SubShortAt p
def SubStrL (p : T → M V) : Prop := Obeys SubStrAt p
theorem subDescription_law : SubDescriptionL subDescription := obeys fun _ _ _ _ => subDescription_iff
theorem subId_law : SubIdL subId := obeys fun _ _ _ _ => subId_iff
theorem subShort_law : SubShortL subShort := obeys fun _ _ _ _ => subShort_iff
theorem subStr_law : SubStrL subStr := obeys fun _ _ _ _ => subStr_iff
def sbS (m : V) (l : Names) : S := have_ [("self._message", m), ("self.test_case", .obj 1), ("self.params", dictV l)]
theorem subDescription_wrong {p} (m l) (d : look sbNs (p C1 w0 (sbS m l)) ≠ look sbNs (subDescription C1 w0 (sbS m l))) : ¬SubDescriptionL p := not_obeys (At := SubDescriptionAt) (fun _ _ _ _ => subDescription_iff) sbNs C1 w0 _ d
theorem subId_wrong {p} (w) (d : look sbNs (p C1 w (sbS .none [])) ≠ look sbNs (subId C1 w (sbS .none []))) : ¬SubIdL p := not_obeys (At := SubIdAt) (fun _ _ _ _ => subId_iff) sbNs C1 w _ d
theorem subShort_wrong {p} (w) (d : look sbNs (p C1 w (sbS .none [])) ≠ look sbNs (subShort C1 w (sbS .none []))) : ¬SubShortL p := not_obeys (At := SubShortAt) (fun _ _ _ _ => subShort_iff) sbNs C1 w _ d
theorem subStr_wrong {p} (w) (d : look sbNs (p C1 w (sbS .none [])) ≠ look sbNs (subStr C1 w (sbS .none []))) : ¬SubStrL p := not_obeys (At := SubStrAt) (fun _ _ _ _ => subStr_iff) sbNs C1 w _ d
def items2 : Names := [(cs "i", .int 1), (cs "j", .str (cs "a"))]
/-- A message of None is no message. -/
theorem subDescription_wrong1 : ¬SubDescriptionL (fun c => do if (← sf c "_message") = .none then paramsM c [] else subDescription c) := subDescription_wrong .none items2 (by decide +kernel)
/-- The values are shown with str. -/
theorem subDescription_wrong2 : ¬SubDescriptionL (fun c => do
    let _ ← sf c "_message"
    match namesOf (← sf c "params") with
    | some l => do return .str (cs "(" ++ (joinT (cs ", ") (← l.mapM fun x : T × V => do return x.1 ++ (cs "=" ++ (← shown x.2))) ++ cs ")"))
    | none => raise badShape) := subDescription_wrong sentinel items2 (by decide +kernel)
/-- With neither a message nor parameters the text is empty. -/
theorem subDescription_wrong3 : ¬SubDescriptionL (fun c => do let r ← subDescription c; if r = st "(<subtest>)" then return st "" else return r) := subDescription_wrong sentinel [] (by decide +kernel)
/-- A message is enough. -/
theorem subDescription_wrong4 : ¬SubDescriptionL (fun c => do let m ← sf c "_message"; if m = sentinel then paramsM c [] else return .str (cs "[" ++ ((← shown m) ++ cs "]"))) := subDescription_wrong (st "m") items2 (by decide +kernel)
def idW : World := tell [o 5, .ok (st "m.C.t"), .ok (st "(i=1)")]
theorem subId_wrong1 : ¬SubIdL caseIdU := subId_wrong idW (by decide +kernel)
theorem subId_wrong2 : ¬SubIdL (fun c => do callV (← readP (← sf c "test_case") "id")) := subId_wrong idW (by decide +kernel)
/-- The description is made here, and a class that has another one is not asked. -/
theorem subId_wrong3 : ¬SubIdL (fun c => do let i ← shown (← callV (← readP (← sf c "test_case") "id")); match ← subDescription c with | .str d => return .str (i ++ (cs " " ++ d)) | _ => raise badShape) := subId_wrong idW (by decide +kernel)
theorem subShort_wrong1 : ¬SubShortL (fun c => do callV (← readP (← sf c "test_case") "id")) := subShort_wrong (tell [o 5, .ok (st "d")]) (by decide +kernel)
theorem subShort_wrong2 : ¬SubShortL (fun c => lost (subShort c)) := subShort_wrong (tell [o 5, .ok (st "d")]) (by decide +kernel)
theorem subShort_wrong3 : ¬SubShortL (fun c => quiet (subShort c)) := subShort_wrong (tell [o 5, .error RT]) (by decide +kernel)
theorem subStr_wrong1 : ¬SubStrL subId := subStr_wrong idW (by decide +kernel)
theorem subStr_wrong2 : ¬SubStrL (fun c => do let _ ← call "self._subDescription"; return .str (← shown (← sf c "test_case"))) := subStr_wrong (tell [.ok (st "d"), .ok (st "t")]) (by decide +kernel)
theorem subStr_wrong3 : ¬SubStrL (fun c => quiet (subStr c)) := subStr_wrong (tell [.error RT]) (by decide +kernel)

/-! ### TestCase.subTest -/
def SubTestL (p : (T × Option V) × Names × M V → M V) : Prop := Obeys (fun a w s y => ∀ v, Arg a.1.2 (.meth (cs "sentinel")) v → SubTestUAt a.1.1 v a.2.1 a.2.2 w s y) p
theorem subTest_iff : ∀ (a : (T × Option V) × Names × M V) w s y, (∀ v, Arg a.1.2 (.meth (cs "sentinel")) v → SubTestUAt a.1.1 v a.2.1 a.2.2 w s y) ↔ y = subTestUA a.1.1 a.1.2 a.2.1 a.2.2 w s :=
  fun a w s _ => given (f := fun v => subTestU a.1.1 v a.2.1 a.2.2 w s) fun _ => subTestU_iff
theorem subTest_law : SubTestL fun a => subTestUA a.1.1 a.1.2 a.2.1 a.2.2 := obeys subTest_iff
def stS (l : List (String × V) := []) : S := have_ (l ++ [("self._outcome", outV), ("self._subtest", .none), ("outcome.result_supports_subtests", .bool true), ("outcome.expecting_failure", .bool false), ("outcome.result", .obj 1), ("outcome.success", .bool true), ("outcome.expectedFailure", .none)])
def stA (m : Option V) : (T × Option V) × Names × M V := ((C1, m), [(cs "i", .int 1)], call "body")
theorem subTest_wrong {p} (m w s) (d : look sbNs (p (stA m) w s) ≠ look sbNs (subTestUA C1 m [(cs "i", .int 1)] (call "body") w s)) : ¬SubTestL p := not_obeys subTest_iff sbNs (stA m) w s d
/-- Without a message there is one, None. -/
theorem subTest_wrong1 : ¬SubTestL (fun a => subTestU a.1.1 (dflt a.1.2 .none) a.2.1 a.2.2) := subTest_wrong none w0 (stS) (by decide +kernel)
/-- After an exception that leaves the block _subtest stays the subtest. -/
theorem subTest_wrong2 : ¬SubTestL (fun a => tryX (subTestUA a.1.1 a.1.2 a.2.1 a.2.2) ["KeyboardInterrupt"] fun e => do set "self._subtest" (.obj 4); raise e) := subTest_wrong none (tell [o 3, o 4, .error KE]) (stS) (by decide +kernel)
/-- The parameters of the subtest around it are not there. -/
theorem subTest_wrong3 : ¬SubTestL (fun a => do
    let old ← sf a.1.1 "_subtest"
    set "self._subtest" .none; finallyPut (subTestUA a.1.1 a.1.2 a.2.1 a.2.2) [(cs "self._subtest", old)]) := subTest_wrong none w0 (stS [("self._subtest", .obj 6)]) (by decide +kernel)
/-- failfast is not looked at. -/
theorem subTest_wrong4 : ¬SubTestL (fun a => quiet (subTestUA a.1.1 a.1.2 a.2.1 a.2.2) "_ShouldStop") := subTest_wrong none (tell [o 3, o 4, .error RT, o 5, o 6, ok, yes]) (stS) (by decide +kernel)
/-- A result that does not know subtests gets them. -/
theorem subTest_wrong5 : ¬SubTestL (fun a => do if (← sf a.1.1 "_outcome") = .none then lost a.2.2 else noStopM (subMade a.1.1 (dflt a.1.2 sentinel) a.2.1 a.2.2)) := subTest_wrong none w0 (stS [("outcome.result_supports_subtests", .bool false)]) (by decide +kernel)
theorem subTest_wrong6 : ¬SubTestL (fun a => subTestUA a.1.1 a.1.2 [] a.2.2) := subTest_wrong none w0 (stS) (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Ut
