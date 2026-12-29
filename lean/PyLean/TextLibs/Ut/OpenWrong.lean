import PyLean.TextLibs.Ut.AutoWrong
import PyLean.TextLibs.Ut.Open

/-! The laws of Ut/Open.lean (_to_stream, mock_open and seal of Lib/unittest/mock.py), and wrong functions that do not have them -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

def ToStreamL (p : V → M V) : Prop := Obeys ToStreamAt p
theorem toStream_law : ToStreamL toStream := obeys fun _ _ _ _ => toStream_iff
def tsoW (b : A) : World := ckW [] [] [("isinstance", b), ("io.BytesIO", o 5), ("io.StringIO", o 6)]
theorem toStream_wrong {p} (b : A) (d : look clNs (p me1 (tsoW b) ab) ≠ look clNs (toStream me1 (tsoW b) ab)) : ¬ToStreamL p := not_obeys (At := ToStreamAt) (fun _ _ _ _ => toStream_iff) clNs _ _ ab d
/-- Always a stream of texts -/
theorem toStream_wrong1 : ¬ToStreamL (faked (isFn "isinstance") no ∘ toStream) := toStream_wrong yes (by decide +kernel)
theorem toStream_wrong2 : ¬ToStreamL (faked (isFn "isinstance") yes ∘ toStream) := toStream_wrong no (by decide +kernel)
/-- The stream is empty. -/
theorem toStream_wrong3 : ¬ToStreamL (reArg "io.StringIO" (fun _ => []) ∘ toStream) := toStream_wrong no (by decide +kernel)
theorem toStream_wrong4 : ¬ToStreamL (fun d => lost (toStream d)) := toStream_wrong no (by decide +kernel)

abbrev OpArgs := Option V × Option V
def MockOpenL (p : OpArgs → M V) : Prop := Obeys (fun a => MockOpenAt a.1 a.2) p
def mockOpenA (a : OpArgs) : M V := mockOpen a.1 a.2
theorem mockOpen_law : MockOpenL mockOpenA := obeys fun _ _ _ _ => mockOpen_iff
def opNs : List String := ["mock.file_spec", "mock.open_spec"]
def opW : World := ckW [("__enter__", o 31), ("write", o 32), ("read", o 33), ("readline", o 34), ("readlines", o 35), ("__iter__", o 36), ("__next__", o 37), ("__exit__", o 38)] [] [("_to_stream", o 5), ("dir", .ok (V.list [st "read"])), ("MagicMock", o 7)]
/-- The state in which both lists of names are made already -/
def opS : S := ab.put [(cs "mock.file_spec", .obj 8), (cs "mock.open_spec", .obj 9)]
theorem mockOpen_wrong {p} (a : OpArgs) (s : S) (d : look opNs (p a opW s) ≠ look opNs (mockOpenA a opW s)) : ¬MockOpenL p := not_obeys (f := mockOpenA) (fun _ _ _ _ => mockOpen_iff) opNs _ opW s d
/-- b'' is the default of read_data. -/
theorem mockOpen_wrong1 : ¬MockOpenL (fun a => mockOpenA (a.1, some (dflt a.2 (V.list [cls "bytes", st ""])))) := mockOpen_wrong (none, none) opS (by decide +kernel)
/-- The mock that is given is not used. -/
theorem mockOpen_wrong2 : ¬MockOpenL (fun a => mockOpenA (none, a.2)) := mockOpen_wrong (some (.obj 3), none) opS (by decide +kernel)
/-- The names of the file are asked again at each call. -/
theorem mockOpen_wrong3 : ¬MockOpenL (fun a w s => mockOpenA a w (s.put [(cs "mock.file_spec", .none)])) := mockOpen_wrong (none, none) opS (by decide +kernel)
/-- `with open(...) as f` gives another mock. -/
theorem mockOpen_wrong4 : ¬MockOpenL (fun a => setAs "return_value" .none (mockOpenA a)) := mockOpen_wrong (none, none) opS (by decide +kernel)
/-- A second call of the mock does not begin to read again: the side effect is not set. -/
theorem mockOpen_wrong5 : ¬MockOpenL (fun a => setAs "side_effect" .none (mockOpenA a)) := mockOpen_wrong (none, none) opS (by decide +kernel)
/-- The handle is the answer. -/
theorem mockOpen_wrong6 : ¬MockOpenL (fun a => do let _ ← mockOpenA a; return .obj 7) := mockOpen_wrong (some (.obj 3), none) opS (by decide +kernel)
/-- Only the names of the text file are allowed. -/
theorem mockOpen_wrong7 : ¬MockOpenL (fun a w s => mockOpenA a { w with run := fun c s => if c.args = [cls "BytesIO"] then (.ok .nil, s.attrs) else w.run c s } s) := by
  refine not_obeys (f := mockOpenA) (fun _ _ _ _ => mockOpen_iff) opNs (none, none) { opW with run := fun c s => if c.args = [cls "BytesIO"] then (.ok (V.list [st "getvalue"]), s.attrs) else opW.run c s } ab ?_; decide +kernel
/-- The lists of names are not kept for the next call. -/
theorem mockOpen_wrong8 : ¬MockOpenL (fun a w s => let r := mockOpenA a w s; (r.1, { r.2 with attrs := s.attrs })) := mockOpen_wrong (none, none) ab (by decide +kernel)
/-- reset_data puts the new stream into a list of its own: a second open() reads the first stream, which is at its end. -/
def ownState : V → V | .cons (.meth m) (.cons h (.cons (.dict (.cons i (.cons j r))) l)) => if m = cs "mock_open.<locals>.reset_data" then .cons (.meth m) (.cons h (.cons (.dict (.cons i (.cons (.int 1) r))) l)) else .cons (.meth m) (.cons h (.cons (.dict (.cons i (.cons j r))) l)) | v => v
def onlyReset (l : List V) : List V := match l with | [a, k, v] => [a, k, ownState v] | l => l
theorem mockOpen_wrong9 : ¬MockOpenL (fun a => reArg "setattr" onlyReset (mockOpenA a)) := mockOpen_wrong (none, none) opS (by decide +kernel)
/-- The generator of readline() reads another list than the one that reset_data changes. -/
theorem mockOpen_wrong10 : ¬MockOpenL (fun a => reArg "setattr" (fun l => match l with | [a, k, .dict (.cons i (.cons j (.cons (.cons g (.cons h _)) .nil)))] => [a, k, .dict (.cons i (.cons j (.cons (.cons g (.cons h (.cons (.dict (V.list [.int 9, .int 0])) .nil))) .nil)))] | l => l) (mockOpenA a)) := mockOpen_wrong (none, none) opS (by decide +kernel)

abbrev SdArgs := V × V × List V × Names
def ReadSideL (n : String) (p : SdArgs → M V) : Prop := Obeys (fun a => ReadSideAt n a.1 a.2.1 a.2.2.1 a.2.2.2) p
def readSideA (n : String) (a : SdArgs) : M V := readSide n a.1 a.2.1 a.2.2.1 a.2.2.2
theorem readSide_law {n} : ReadSideL n (readSideA n) := obeys fun _ _ _ _ => readSide_iff
def sideA : SdArgs := (me1, .obj 2, [.int 3], [(cs "k", .int 4)])
def sideW (r : A) : World := ckW [("read", o 5), ("readlines", o 5), ("readline", o 5), ("return_value", r), ("side_effect", o 6), ("close", o 10)] [(.obj 5, o 7), (.obj 10, yes)] [("[]", o 8), ("next", o 9), ("_to_stream", o 11), ("==", yes), ("iter", o 12)]
theorem readSide_wrong {p} (n : String) (r : A) (d : look clNs (p sideA (sideW r) ab) ≠ look clNs (readSideA n sideA (sideW r) ab)) : ¬ReadSideL n p := not_obeys (f := readSideA n) (fun _ _ _ _ => readSide_iff) clNs _ _ ab d
/-- The size is dropped. -/
theorem readSide_wrong1 : ¬ReadSideL "read" (fun a => readSideA "read" (a.1, a.2.1, [], [])) := readSide_wrong _ ok (by decide +kernel)
theorem readlinesSide_wrong1 : ¬ReadSideL "readlines" (fun a => readSideA "readlines" (a.1, a.2.1, [], [])) := readSide_wrong _ ok (by decide +kernel)
/-- A return_value that the user has set is not looked at. -/
theorem readSide_wrong2 : ¬ReadSideL "read" (fun a => faked (isAttr "return_value") ok (readSideA "read" a)) := readSide_wrong _ (o 13) (by decide +kernel)
theorem readlinesSide_wrong2 : ¬ReadSideL "readlines" (fun a => faked (isAttr "return_value") ok (readSideA "readlines" a)) := readSide_wrong _ (o 13) (by decide +kernel)
theorem readSide_wrong3 : ¬ReadSideL "read" (readSideA "readlines") := readSide_wrong _ ok (by decide +kernel)
theorem readlinesSide_wrong3 : ¬ReadSideL "readlines" (readSideA "read") := readSide_wrong _ ok (by decide +kernel)
def NextSideL (p : V × V → M V) : Prop := Obeys (fun a => NextSideAt a.1 a.2) p
def nextSideA (a : V × V) : M V := nextSide a.1 a.2
theorem nextSide_law : NextSideL nextSideA := obeys fun _ _ _ _ => nextSide_iff
theorem nextSide_wrong {p} (r : A) (d : look clNs (p (me1, .obj 2) (sideW r) ab) ≠ look clNs (nextSideA (me1, .obj 2) (sideW r) ab)) : ¬NextSideL p := not_obeys (f := nextSideA) (fun _ _ _ _ => nextSide_iff) clNs _ _ ab d
theorem nextSide_wrong1 : ¬NextSideL (fun a => faked (isAttr "return_value") ok (nextSideA a)) := nextSide_wrong (o 13) (by decide +kernel)
/-- readline() in the place of next(): '' at the end, no StopIteration. -/
theorem nextSide_wrong2 : ¬NextSideL (fun a => readSide "readline" a.1 a.2 [] []) := nextSide_wrong ok (by decide +kernel)
theorem nextSide_wrong3 : ¬NextSideL (fun a => lost (nextSideA a)) := nextSide_wrong ok (by decide +kernel)
def ExitSideL (p : V × V × V × V → M V) : Prop := Obeys (fun a => ExitSideAt a.1 a.2.1 a.2.2.1 a.2.2.2) p
def exitSideA (a : V × V × V × V) : M V := exitSide a.1 a.2.1 a.2.2.1 a.2.2.2
theorem exitSide_law : ExitSideL exitSideA := obeys fun _ _ _ _ => exitSide_iff
theorem exitSide_wrong {p} (d : look clNs (p (me1, .obj 2, .obj 3, .obj 4) (sideW ok) ab) ≠ look clNs (exitSideA (me1, .obj 2, .obj 3, .obj 4) (sideW ok) ab)) : ¬ExitSideL p := not_obeys (f := exitSideA) (fun _ _ _ _ => exitSide_iff) clNs _ _ ab d
/-- The handle is not closed. -/
theorem exitSide_wrong1 : ¬ExitSideL (fun _ => return .none) := exitSide_wrong (by decide +kernel)
/-- What close() gives is the answer: a mock, which lets each exception pass. -/
theorem exitSide_wrong2 : ¬ExitSideL (fun a => meth a.1 "close") := exitSide_wrong (by decide +kernel)
/-- close() gets the exception. -/
theorem exitSide_wrong3 : ¬ExitSideL (fun a => do let _ ← meth a.1 "close" [a.2.1, a.2.2.1, a.2.2.2]; return .none) := exitSide_wrong (by decide +kernel)
abbrev RdArgs := (V × V × V) × List V × Names
def ResetDataL (p : RdArgs → M V) : Prop := Obeys (fun a => ResetDataAt a.1.1 a.1.2.1 a.1.2.2 a.2.1 a.2.2) p
def resetDataA (a : RdArgs) : M V := resetData a.1.1 a.1.2.1 a.1.2.2 a.2.1 a.2.2
theorem resetData_law : ResetDataL resetDataA := obeys fun _ _ _ _ => resetData_iff
def resA : RdArgs := ((me1, .obj 2, st "ab"), [st "f"], [])
theorem resetData_wrong {p} (w) (d : look clNs (p resA w ab) ≠ look clNs (resetDataA resA w ab)) : ¬ResetDataL p := not_obeys (f := resetDataA) (fun _ _ _ _ => resetData_iff) clNs _ w ab d
/-- A side effect of the user is overwritten. -/
theorem resetData_wrong1 : ¬ResetDataL (fun a => faked (isFn "==") yes (resetDataA a)) := resetData_wrong { sideW ok with run := fun c s => if c.fn = cs "==" then (no, s.attrs) else (sideW ok).run c s } (by decide +kernel)
/-- readline goes on where it was. -/
theorem resetData_wrong2 : ¬ResetDataL (fun a => faked (isFn "==") no (resetDataA a)) := resetData_wrong (sideW ok) (by decide +kernel)
/-- None is the answer: then the mock gives None for the file. -/
theorem resetData_wrong3 : ¬ResetDataL (fun a => do let _ ← resetDataA a; return .none) := resetData_wrong (sideW ok) (by decide +kernel)
/-- The name of the file is taken for the data. -/
theorem resetData_wrong4 : ¬ResetDataL (fun a => resetDataA ((a.1.1, a.1.2.1, a.2.1.headD .none), a.2)) := resetData_wrong (sideW ok) (by decide +kernel)
abbrev ItArgs := V × V × Gen
def IterStepL (p : ItArgs → M Step) : Prop := Obeys (fun a => IterStepAt a.1 a.2.1 a.2.2) p
def iterStepA (a : ItArgs) : M Step := iterStep a.1 a.2.1 a.2.2
theorem iterStep_law : IterStepL iterStepA := obeys fun _ _ _ _ => iterStep_iff
theorem iterStep_wrong {p} (g : Gen) (w) (d : look clNs (p (me1, .obj 2, g) w ab) ≠ look clNs (iterStepA (me1, .obj 2, g) w ab)) : ¬IterStepL p := not_obeys (f := iterStepA) (fun _ _ _ _ => iterStep_iff) clNs _ w ab d
def atEnd (w : World) : World := { w with run := fun c s => if c.fn = cs "next" then (.error paStopIter, s.attrs) else w.run c s }
/-- A return_value is given once, not again and again. -/
theorem iterStep_wrong1 : ¬IterStepL (fun a => if a.2.2 = .fixed then return none else iterStepA a) := iterStep_wrong .fixed (sideW (o 13)) (by decide +kernel)
/-- A StopIteration on the way comes out as it is. -/
theorem iterStep_wrong2 : ¬IterStepL (fun a => iterRaw a.1 a.2.1 a.2.2) := iterStep_wrong .fixed (sideW (.error paStopIter)) (by decide +kernel)
/-- return_value is looked at again behind each line. -/
theorem iterStep_wrong3 : ¬IterStepL (fun a => iterStepA (a.1, a.2.1, .start)) := iterStep_wrong (.lines (.obj 12)) (sideW ok) (by decide +kernel)
/-- It begins again at the end of the stream. -/
theorem iterStep_wrong4 : ¬IterStepL (fun a => do match (← iterStepA a) with | some x => return some x | none => return some (.none, .start)) := iterStep_wrong (.lines (.obj 12)) (atEnd (sideW ok)) (by decide +kernel)
abbrev LnArgs := (V × V) × List V × Names × Gen
def LineStepL (p : LnArgs → M Step) : Prop := Obeys (fun a => LineStepAt a.1.1 a.1.2 a.2.1 a.2.2.1 a.2.2.2) p
def lineStepA (a : LnArgs) : M Step := lineStep a.1.1 a.1.2 a.2.1 a.2.2.1 a.2.2.2
theorem lineStep_law : LineStepL lineStepA := obeys fun _ _ _ _ => lineStep_iff
theorem lineStep_wrong {p} (g : Gen) (w) (d : look clNs (p ((me1, .obj 2), [.int 1], [], g) w ab) ≠ look clNs (lineStepA ((me1, .obj 2), [.int 1], [], g) w ab)) : ¬LineStepL p := not_obeys (f := lineStepA) (fun _ _ _ _ => lineStep_iff) clNs _ w ab d
/-- The generator ends with the lines: a further readline() is a StopIteration, not ''. -/
theorem lineStep_wrong1 : ¬LineStepL (fun a => iterStepA (a.1.1, a.1.2, a.2.2.2)) := lineStep_wrong (.lines (.obj 12)) (atEnd (sideW ok)) (by decide +kernel)
theorem lineStep_wrong2 : ¬LineStepL (fun a => lineStepA (a.1, [], a.2.2)) := lineStep_wrong .rest { sideW ok with run := fun c s => (sideW ok).run c s } (by decide +kernel)
/-- '' once, then the end -/
theorem lineStep_wrong3 : ¬LineStepL (fun a => if a.2.2.2 = .rest then return none else lineStepA a) := lineStep_wrong .rest (sideW ok) (by decide +kernel)
theorem lineStep_wrong4 : ¬LineStepL (fun a => lineRaw a.1.1 a.1.2 a.2.1 a.2.2.1 a.2.2.2) := lineStep_wrong .rest { sideW ok with run := fun c s => if c.fn = cs "()" then (.error paStopIter, s.attrs) else (sideW ok).run c s } (by decide +kernel)

/-! ### seal -/
def SealL (p : V → M V) : Prop := Obeys SealAt p
theorem seal_law : SealL sealU := obeys fun _ _ _ _ => seal_iff
/-- One attribute a, which is m; its parent is p; mock: is it a mock, state: is it a _SpecState there? -/
def sealW (m p mock state : A) : World := let w := ckW [("a", m), ("_mock_children", o 6), ("get", o 7), ("_mock_new_parent", p)] [(.obj 7, o 8)] [("dir", .ok (V.list [st "a"])), ("seal", ok)]
  { w with run := fun c s => if c.fn = cs "isinstance" then (if c.args.drop 1 = [cls "_SpecState"] then state else mock, s.attrs) else w.run c s }
theorem seal_wrong {p} (w) (d : look clNs (p me1 w ab) ≠ look clNs (sealU me1 w ab)) : ¬SealL p := not_obeys (At := SealAt) (fun _ _ _ _ => seal_iff) clNs _ w ab d
/-- Only the mock itself is sealed. -/
theorem seal_wrong1 : ¬SealL (without "seal" ∘ sealU) := seal_wrong (sealW (o 5) (o 1) yes no) (by decide +kernel)
/-- A mock that belongs to another one is sealed too. -/
theorem seal_wrong2 : ¬SealL (fun a => faked (isAttr "_mock_new_parent") (.ok a) (sealU a)) := seal_wrong (sealW (o 5) (o 9) yes no) (by decide +kernel)
/-- A child that is not made yet is made and sealed. -/
theorem seal_wrong3 : ¬SealL (fun a w s => sealU a { w with run := fun c s => if c.args.drop 1 = [cls "_SpecState"] then (no, s.attrs) else w.run c s } s) := seal_wrong (sealW (o 5) (o 1) yes yes) (by decide +kernel)
/-- An attribute that was deleted ends it with an AttributeError. -/
theorem seal_wrong4 : ¬SealL (fun a w s => sealU a { w with run := fun c s => match w.run c s with | (.error e, s) => (.error (if e = AE then RT else e), s) | r => r } s) := seal_wrong (sealW (.error AE) ok no no) (by decide +kernel)
/-- The mark is not set. -/
theorem seal_wrong5 : ¬SealL (without "setattr" ∘ sealU) := seal_wrong (sealW (o 5) ok no no) (by decide +kernel)

/-! ### What the entries say -/
def OpenHere : Prop := ToStreamL toStream ∧ MockOpenL mockOpenA ∧ ReadSideL "read" (readSideA "read") ∧ ReadSideL "readlines" (readSideA "readlines") ∧ NextSideL nextSideA ∧ ExitSideL exitSideA ∧ ResetDataL resetDataA ∧ IterStepL iterStepA ∧ LineStepL lineStepA
theorem openHere : OpenHere := ⟨toStream_law, mockOpen_law, readSide_law, readSide_law, nextSide_law, exitSide_law, resetData_law, iterStep_law, lineStep_law⟩
def SealHere : Prop := SealL sealU
theorem sealHere : SealHere := seal_law
end PyLean.TextLibs.Pdb.Out.Dt.Ut
