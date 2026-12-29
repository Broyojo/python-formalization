import PyLean.TextLibs.Fi.Small
import PyLean.TextLibs.Tm.WrongSnap

/-! Lib/fileinput.py: the laws of Fi/Small.lean as statements about a function, and wrong functions that they refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Fi

open PyLean PyLean.CoreLibs.Cli 
open Tm (addM GiveAt give_iff)
open PyLean.TextLibs.Bd (T)

def iA : List (String × A) := [("_savestdout", o 11), ("_output", o 12), ("_file", o 13), ("_isstdin", no), ("_backupfilename", .ok (st "a.bak")), ("_backup", .ok (st "")), ("_filename", .ok (st "a")), ("_filelineno", .ok (.int 1)), ("_startlineno", .ok (.int 5))]
def iW (l : List (String × A) := []) (r : List (String × List A) := []) : World := slW (l ++ iA) (r ++ [("_readline", [.ok (st "x")]), ("FileInput", [o 20]), ("fileno", [.ok (.int 3)]), ("filename", [.ok (st "a")])])
/-- _state is v. -/
def sS (v : V := .obj 9) : S := have_ [("fileinput._state", v)]
abbrev stN : List String := ["fileinput._state"]
def look1 (p : M V) (w : World) (s : S) := look stN (p w s)
theorem wrongIn {α : Type} {At : α → World → S → R V → Prop} {f p : α → M V} (h : ∀ a w s y, At a w s y ↔ y = f a w s) (a w s) (d : look1 (p a) w s ≠ look1 (f a) w s) : ¬Obeys At p := not_obeys h stN a w s d
theorem turns_wrong {b} {p : Nat → Unit → World → S → Option (R V)} (n w) (d : (seen [] (p n () w s0)).isSome = true ∧ (seen [] (loopM (turn b me1) n () w s0)).isSome = true ∧ seen [] (p n () w s0) ≠ seen [] (loopM (turn b me1) n () w s0)) : ¬LoopFrom (TurnAt b me1) () (fun n => p n ()) := loop_wrong turn_iff [] n () w s0 d
def three : World := iW [] [("_readline", [.ok (st ""), .ok (st ""), .ok (st "x")])]
def NextL (o : V) (p : Nat → World → S → Option (R V)) : Prop := LoopFrom (TurnAt true o) () p
def ReadlineL (o : V) (p : Nat → World → S → Option (R V)) : Prop := LoopFrom (TurnAt false o) () p
def bare : World := iW [("_file", .ok .none)] [("_readline", [.ok (st "")])]
/-- The empty line of the end is given. -/
theorem next_wrong1 : ¬NextL me1 (fun n => loopM (turn false me1) n ()) := turns_wrong (p := loopM (turn false me1)) 5 bare (by decide +kernel)
/-- The line is not counted. -/
theorem next_wrong2 : ¬NextL me1 (fun n => loopM (fun a => noSet "_filelineno" (turn true me1 a)) n ()) := turns_wrong (p := loopM fun a => noSet "_filelineno" (turn true me1 a)) 5 three (by decide +kernel)
/-- An empty file is the end. -/
theorem next_wrong3 : ¬NextL me1 (fun n => loopM (fun _ => do let l ← meth me1 "_readline"; if l = st "" then raise (builtinX "StopIteration" []) else return .inr l) n ()) := turns_wrong (p := loopM fun _ => do let l ← meth me1 "_readline"; if l = st "" then raise (builtinX "StopIteration" []) else return .inr l) 5 three (by decide +kernel)
theorem next_wrong4 : ¬NextL me1 (fun n => loopM (fun a => skip "nextfile" (turn true me1 a)) n ()) := turns_wrong (p := loopM fun a => skip "nextfile" (turn true me1 a)) 5 three (by decide +kernel)
/-- StopIteration at the end -/
theorem readline_wrong1 : ¬ReadlineL me1 (fun n => loopM (turn true me1) n ()) := turns_wrong (p := loopM (turn true me1)) 5 bare (by decide +kernel)
theorem readline_wrong2 : ¬ReadlineL me1 (fun n => loopM (fun a => noSet "_filelineno" (turn false me1 a)) n ()) := turns_wrong (p := loopM fun a => noSet "_filelineno" (turn false me1 a)) 5 three (by decide +kernel)
/-- The empty line of an empty file is given. -/
theorem readline_wrong3 : ¬ReadlineL me1 (fun n => loopM (fun _ => do return .inr (← meth me1 "_readline")) n ()) := turns_wrong (p := loopM fun _ => do return .inr (← meth me1 "_readline")) 5 three (by decide +kernel)
theorem readline_wrong4 : ¬ReadlineL me1 (fun n => loopM (fun a => skip "nextfile" (turn false me1 a)) n ()) := turns_wrong (p := loopM fun a => skip "nextfile" (turn false me1 a)) 5 three (by decide +kernel)
def InputL (p : InArgs → M V) : Prop := Obeys InputAt p
def CloseAllL (p : Unit → M V) : Prop := Obeys CloseAllAt p
/-- For the function that calls the method n -/
def ViaL (n : String) (p : Unit → M V) : Prop := Obeys (fun _ => ViaAt n) p
/-- A run that is active is left. -/
theorem input_wrong1 : ¬InputL (fun a => startM a) := wrongIn (fun _ _ _ _ => input_iff) {} (iW) (sS) (by decide +kernel)
/-- Another default -/
theorem input_wrong2 : ¬InputL (fun a => inputM { a with inplace := some (dflt a.inplace (.bool true)) }) := wrongIn (fun _ _ _ _ => input_iff) {} (iW) (sS .none) (by decide +kernel)
theorem input_wrong3 : ¬InputL (fun a => inputM { a with mode := some (dflt a.mode (st "rb")) }) := wrongIn (fun _ _ _ _ => input_iff) {} (iW) (sS .none) (by decide +kernel)
/-- Also a run that has ended is active. -/
theorem input_wrong4 : ¬InputL (fun a => do if (← truthM (← stateM)) = true then raise activeX else startM a) := wrongIn (fun _ _ _ _ => input_iff) {} (iW [("_file", .ok .none)]) (sS) (by decide +kernel)
/-- _state is not kept. -/
theorem input_wrong5 : ¬InputL (fun a => do let s ← stateM; let r ← inputM a; set "fileinput._state" s; return r) := wrongIn (fun _ _ _ _ => input_iff) {} (iW) (sS .none) (by decide +kernel)
theorem input_wrong6 : ¬InputL (fun a => noKw "FileInput" (inputM a)) := wrongIn (fun _ _ _ _ => input_iff) {} (iW) (sS .none) (by decide +kernel)
/-- _state stays when close() raises. -/
theorem closeAll_wrong1 : ¬CloseAllL (fun _ => do let v ← stateM; if (← truthM v) = true then do let _ ← meth v "close"; set "fileinput._state" .none; return .none else return .none) := wrongIn (fun _ _ _ _ => closeAll_iff) () (iW [] [("close", [ose])]) (sS) (by decide +kernel)
theorem closeAll_wrong2 : ¬CloseAllL (fun a => skip "close" (closeAll a)) := wrongIn (fun _ _ _ _ => closeAll_iff) () (iW) (sS) (by decide +kernel)
/-- An error without a run -/
theorem closeAll_wrong3 : ¬CloseAllL (fun a => do if (← stateM) = .none then raise noInputX else closeAll a) := wrongIn (fun _ _ _ _ => closeAll_iff) () (iW) (sS .none) (by decide +kernel)
/-- The answer of the method -/
theorem closeAll_wrong4 : ¬CloseAllL (fun _ => do let v ← stateM; set "fileinput._state" .none; if (← truthM v) = true then meth v "close" else return .none) := wrongIn (fun _ _ _ _ => closeAll_iff) () (iW [] [("close", [o 5])]) (sS) (by decide +kernel)
theorem nextfileFn_wrong1 : ¬ViaL "nextfile" (fun _ => via "close") := wrongIn (f := fun _ => via "nextfile") (fun _ _ _ _ => via_iff) () (iW) (sS) (by decide +kernel)
theorem nextfileFn_wrong2 : ¬ViaL "nextfile" (fun _ => passes "RuntimeError" (via "nextfile")) := wrongIn (f := fun _ => via "nextfile") (fun _ _ _ _ => via_iff) () (iW) (sS .none) (by decide +kernel)
theorem nextfileFn_wrong3 : ¬ViaL "nextfile" (fun _ => onAnswer (fun _ => .none) (via "nextfile")) := wrongIn (f := fun _ => via "nextfile") (fun _ _ _ _ => via_iff) () (iW [] [("nextfile", [o 5])]) (sS) (by decide +kernel)
theorem nextfileFn_wrong4 : ¬ViaL "nextfile" (fun _ => passes "OSError" (via "nextfile")) := wrongIn (f := fun _ => via "nextfile") (fun _ _ _ _ => via_iff) () (iW [] [("nextfile", [ose])]) (sS) (by decide +kernel)
theorem filenameFn_wrong1 : ¬ViaL "filename" (fun _ => via "name") := wrongIn (f := fun _ => via "filename") (fun _ _ _ _ => via_iff) () (iW) (sS) (by decide +kernel)
theorem filenameFn_wrong2 : ¬ViaL "filename" (fun _ => passes "RuntimeError" (via "filename")) := wrongIn (f := fun _ => via "filename") (fun _ _ _ _ => via_iff) () (iW) (sS .none) (by decide +kernel)
theorem filenameFn_wrong3 : ¬ViaL "filename" (fun _ => onAnswer (fun _ => .none) (via "filename")) := wrongIn (f := fun _ => via "filename") (fun _ _ _ _ => via_iff) () (iW [] [("filename", [o 5])]) (sS) (by decide +kernel)
theorem filenameFn_wrong4 : ¬ViaL "filename" (fun _ => passes "OSError" (via "filename")) := wrongIn (f := fun _ => via "filename") (fun _ _ _ _ => via_iff) () (iW [] [("filename", [ose])]) (sS) (by decide +kernel)
theorem linenoFn_wrong1 : ¬ViaL "lineno" (fun _ => via "filelineno") := wrongIn (f := fun _ => via "lineno") (fun _ _ _ _ => via_iff) () (iW) (sS) (by decide +kernel)
theorem linenoFn_wrong2 : ¬ViaL "lineno" (fun _ => passes "RuntimeError" (via "lineno")) := wrongIn (f := fun _ => via "lineno") (fun _ _ _ _ => via_iff) () (iW) (sS .none) (by decide +kernel)
theorem linenoFn_wrong3 : ¬ViaL "lineno" (fun _ => onAnswer (fun _ => .none) (via "lineno")) := wrongIn (f := fun _ => via "lineno") (fun _ _ _ _ => via_iff) () (iW [] [("lineno", [o 5])]) (sS) (by decide +kernel)
theorem linenoFn_wrong4 : ¬ViaL "lineno" (fun _ => passes "OSError" (via "lineno")) := wrongIn (f := fun _ => via "lineno") (fun _ _ _ _ => via_iff) () (iW [] [("lineno", [ose])]) (sS) (by decide +kernel)
theorem filelinenoFn_wrong1 : ¬ViaL "filelineno" (fun _ => via "lineno") := wrongIn (f := fun _ => via "filelineno") (fun _ _ _ _ => via_iff) () (iW) (sS) (by decide +kernel)
theorem filelinenoFn_wrong2 : ¬ViaL "filelineno" (fun _ => passes "RuntimeError" (via "filelineno")) := wrongIn (f := fun _ => via "filelineno") (fun _ _ _ _ => via_iff) () (iW) (sS .none) (by decide +kernel)
theorem filelinenoFn_wrong3 : ¬ViaL "filelineno" (fun _ => onAnswer (fun _ => .none) (via "filelineno")) := wrongIn (f := fun _ => via "filelineno") (fun _ _ _ _ => via_iff) () (iW [] [("filelineno", [o 5])]) (sS) (by decide +kernel)
theorem filelinenoFn_wrong4 : ¬ViaL "filelineno" (fun _ => passes "OSError" (via "filelineno")) := wrongIn (f := fun _ => via "filelineno") (fun _ _ _ _ => via_iff) () (iW [] [("filelineno", [ose])]) (sS) (by decide +kernel)
theorem filenoFn_wrong1 : ¬ViaL "fileno" (fun _ => via "filelineno") := wrongIn (f := fun _ => via "fileno") (fun _ _ _ _ => via_iff) () (iW) (sS) (by decide +kernel)
theorem filenoFn_wrong2 : ¬ViaL "fileno" (fun _ => passes "RuntimeError" (via "fileno")) := wrongIn (f := fun _ => via "fileno") (fun _ _ _ _ => via_iff) () (iW) (sS .none) (by decide +kernel)
theorem filenoFn_wrong3 : ¬ViaL "fileno" (fun _ => onAnswer (fun _ => .none) (via "fileno")) := wrongIn (f := fun _ => via "fileno") (fun _ _ _ _ => via_iff) () (iW [] [("fileno", [o 5])]) (sS) (by decide +kernel)
theorem filenoFn_wrong4 : ¬ViaL "fileno" (fun _ => passes "OSError" (via "fileno")) := wrongIn (f := fun _ => via "fileno") (fun _ _ _ _ => via_iff) () (iW [] [("fileno", [ose])]) (sS) (by decide +kernel)
theorem isfirstlineFn_wrong1 : ¬ViaL "isfirstline" (fun _ => via "filelineno") := wrongIn (f := fun _ => via "isfirstline") (fun _ _ _ _ => via_iff) () (iW) (sS) (by decide +kernel)
theorem isfirstlineFn_wrong2 : ¬ViaL "isfirstline" (fun _ => passes "RuntimeError" (via "isfirstline")) := wrongIn (f := fun _ => via "isfirstline") (fun _ _ _ _ => via_iff) () (iW) (sS .none) (by decide +kernel)
theorem isfirstlineFn_wrong3 : ¬ViaL "isfirstline" (fun _ => onAnswer (fun _ => .none) (via "isfirstline")) := wrongIn (f := fun _ => via "isfirstline") (fun _ _ _ _ => via_iff) () (iW [] [("isfirstline", [o 5])]) (sS) (by decide +kernel)
theorem isfirstlineFn_wrong4 : ¬ViaL "isfirstline" (fun _ => passes "OSError" (via "isfirstline")) := wrongIn (f := fun _ => via "isfirstline") (fun _ _ _ _ => via_iff) () (iW [] [("isfirstline", [ose])]) (sS) (by decide +kernel)
theorem isstdinFn_wrong1 : ¬ViaL "isstdin" (fun _ => via "isfirstline") := wrongIn (f := fun _ => via "isstdin") (fun _ _ _ _ => via_iff) () (iW) (sS) (by decide +kernel)
theorem isstdinFn_wrong2 : ¬ViaL "isstdin" (fun _ => passes "RuntimeError" (via "isstdin")) := wrongIn (f := fun _ => via "isstdin") (fun _ _ _ _ => via_iff) () (iW) (sS .none) (by decide +kernel)
theorem isstdinFn_wrong3 : ¬ViaL "isstdin" (fun _ => onAnswer (fun _ => .none) (via "isstdin")) := wrongIn (f := fun _ => via "isstdin") (fun _ _ _ _ => via_iff) () (iW [] [("isstdin", [o 5])]) (sS) (by decide +kernel)
theorem isstdinFn_wrong4 : ¬ViaL "isstdin" (fun _ => passes "OSError" (via "isstdin")) := wrongIn (f := fun _ => via "isstdin") (fun _ _ _ _ => via_iff) () (iW [] [("isstdin", [ose])]) (sS) (by decide +kernel)

def ViaCloseL (p : V → M V) : Prop := Obeys ViaCloseAt p
theorem viaClose_wrong {p : V → M V} (a w) (d : look [] (p a w s0) ≠ look [] (viaClose a w s0)) : ¬ViaCloseL p := not_obeys (f := viaClose) (fun _ _ _ _ => viaClose_iff) [] a w s0 d
theorem viaClose_wrong1 : ¬ViaCloseL (fun o => skip "close" (viaClose o)) := viaClose_wrong me1 (iW) (by decide +kernel)
/-- The answer of close() -/
theorem viaClose_wrong2 : ¬ViaCloseL (fun o => meth o "close") := viaClose_wrong me1 (iW [] [("close", [o 5])]) (by decide +kernel)
theorem viaClose_wrong3 : ¬ViaCloseL (fun o => passes "OSError" (viaClose o)) := viaClose_wrong me1 (iW [] [("close", [ose])]) (by decide +kernel)

def ExitML (p : V × V × V × V → M V) : Prop := Obeys ExitMAt p
theorem exitM_wrong {p : V × V × V × V → M V} (a w) (d : look [] (p a w s0) ≠ look [] (exitM a w s0)) : ¬ExitML p := not_obeys (f := exitM) (fun _ _ _ _ => viaClose_iff) [] a w s0 d
/-- Exceptions are swallowed. -/
theorem exitM_wrong1 : ¬ExitML (fun a => do let _ ← exitM a; return .bool true) := exitM_wrong (me1, .none, .none, .none) (iW) (by decide +kernel)
/-- Closed only without an exception -/
theorem exitM_wrong2 : ¬ExitML (fun a => if a.2.1 = .none then exitM a else return .none) := exitM_wrong (me1, .obj 2, .obj 3, .none) (iW) (by decide +kernel)
theorem exitM_wrong3 : ¬ExitML (fun a => passes "OSError" (exitM a)) := exitM_wrong (me1, .none, .none, .none) (iW [] [("close", [ose])]) (by decide +kernel)

def ItselfL (p : V → M V) : Prop := Obeys ItselfAt p
theorem itself_wrong {p : V → M V} (a w) (d : look [] (p a w s0) ≠ look [] (itself a w s0)) : ¬ItselfL p := not_obeys (f := itself) (fun _ _ _ _ => itself_iff) [] a w s0 d
theorem itself_wrong1 : ¬ItselfL (fun _ => return .none) := itself_wrong me1 (iW) (by decide +kernel)
/-- Another object -/
theorem itself_wrong2 : ¬ItselfL (fun _ => return .obj 77) := itself_wrong me1 (iW) (by decide +kernel)
theorem itself_wrong3 : ¬ItselfL (fun o => do let _ ← meth o "nextfile"; return o) := itself_wrong me1 (iW) (by decide +kernel)

def CloseML (p : V → M V) : Prop := Obeys CloseMAt p
theorem closeM_wrong {p : V → M V} (a w) (d : look [] (p a w s0) ≠ look [] (closeM a w s0)) : ¬CloseML p := not_obeys (f := closeM) (fun _ _ _ _ => close_iff) [] a w s0 d
theorem closeM_wrong1 : ¬CloseML (fun o => noSet "_files" (closeM o)) := closeM_wrong me1 (iW) (by decide +kernel)
/-- _files stays when nextfile() raises. -/
theorem closeM_wrong2 : ¬CloseML (fun o => do let _ ← meth o "nextfile"; setV o "_files" .nil) := closeM_wrong me1 (iW [] [("nextfile", [ose])]) (by decide +kernel)
theorem closeM_wrong3 : ¬CloseML (fun o => skip "nextfile" (closeM o)) := closeM_wrong me1 (iW) (by decide +kernel)
theorem closeM_wrong4 : ¬CloseML (fun o => passes "OSError" (closeM o)) := closeM_wrong me1 (iW [] [("nextfile", [ose])]) (by decide +kernel)
theorem closeM_wrong5 : ¬CloseML (fun o => finalM (meth o "nextfile") (setV o "_files" .nil)) := closeM_wrong me1 (iW [] [("nextfile", [o 5])]) (by decide +kernel)

def NameML (p : V → M V) : Prop := Obeys NameMAt p
theorem nameM_wrong {p : V → M V} (a w) (d : look [] (p a w s0) ≠ look [] (nameM a w s0)) : ¬NameML p := not_obeys (f := nameM) (fun _ _ _ _ => give_iff) [] a w s0 d
theorem nameM_wrong1 : ¬NameML (fun o => readP o "_files") := nameM_wrong me1 (iW) (by decide +kernel)
theorem nameM_wrong2 : ¬NameML (fun o => onAnswer (fun v => if v = .none then .int 0 else v) (readP o "_filename")) := nameM_wrong me1 (iW [("_filename", .ok .none)]) (by decide +kernel)
theorem nameM_wrong3 : ¬NameML (fun o => passes "AttributeError" (readP o "_filename")) := nameM_wrong me1 (iW [("_filename", oops "AttributeError")]) (by decide +kernel)

def FileLineL (p : V → M V) : Prop := Obeys FileLineAt p
theorem fileLine_wrong {p : V → M V} (a w) (d : look [] (p a w s0) ≠ look [] (fileLine a w s0)) : ¬FileLineL p := not_obeys (f := fileLine) (fun _ _ _ _ => give_iff) [] a w s0 d
theorem fileLine_wrong1 : ¬FileLineL (fun o => readP o "_startlineno") := fileLine_wrong me1 (iW) (by decide +kernel)
theorem fileLine_wrong2 : ¬FileLineL (fun o => onAnswer (fun v => if v = .none then .int 0 else v) (readP o "_filelineno")) := fileLine_wrong me1 (iW [("_filelineno", .ok .none)]) (by decide +kernel)
theorem fileLine_wrong3 : ¬FileLineL (fun o => passes "AttributeError" (readP o "_filelineno")) := fileLine_wrong me1 (iW [("_filelineno", oops "AttributeError")]) (by decide +kernel)

def StdinML (p : V → M V) : Prop := Obeys StdinMAt p
theorem stdinM_wrong {p : V → M V} (a w) (d : look [] (p a w s0) ≠ look [] (stdinM a w s0)) : ¬StdinML p := not_obeys (f := stdinM) (fun _ _ _ _ => give_iff) [] a w s0 d
theorem stdinM_wrong1 : ¬StdinML (fun o => readP o "_file") := stdinM_wrong me1 (iW) (by decide +kernel)
theorem stdinM_wrong2 : ¬StdinML (fun o => onAnswer (fun v => if v = .none then .int 0 else v) (readP o "_isstdin")) := stdinM_wrong me1 (iW [("_isstdin", .ok .none)]) (by decide +kernel)
theorem stdinM_wrong3 : ¬StdinML (fun o => passes "AttributeError" (readP o "_isstdin")) := stdinM_wrong me1 (iW [("_isstdin", oops "AttributeError")]) (by decide +kernel)

def LineML (p : V → M V) : Prop := Obeys LineMAt p
theorem lineM_wrong {p : V → M V} (a w) (d : look [] (p a w s0) ≠ look [] (lineM a w s0)) : ¬LineML p := not_obeys (f := lineM) (fun _ _ _ _ => line_iff) [] a w s0 d
/-- Only of this file -/
theorem lineM_wrong1 : ¬LineML (fun o => readP o "_filelineno") := lineM_wrong me1 (iW) (by decide +kernel)
theorem lineM_wrong2 : ¬LineML (fun o => do let r ← lineM o; addM r (.int 1)) := lineM_wrong me1 (iW) (by decide +kernel)
theorem lineM_wrong3 : ¬LineML (fun o => passes "TypeError" (lineM o)) := lineM_wrong me1 (iW [("_startlineno", .ok .none)]) (by decide +kernel)
theorem lineM_wrong4 : ¬LineML (fun o => do sumM (← readP o "_filelineno") (← readP o "_startlineno")) := lineM_wrong me1 (iW) (by decide +kernel)

def NoMinusL (p : V → M V) : Prop := Obeys NoMinusAt p
theorem noMinus_wrong {p : V → M V} (a w) (d : look [] (p a w s0) ≠ look [] (noMinus a w s0)) : ¬NoMinusL p := not_obeys (f := noMinus) (fun _ _ _ _ => noMinus_iff) [] a w s0 d
theorem noMinus_wrong1 : ¬NoMinusL (fun o => do let _ ← noMinus o; return .none) := noMinus_wrong me1 (iW [("_file", .ok .none)]) (by decide +kernel)
/-- A closed file raises. -/
theorem noMinus_wrong2 : ¬NoMinusL (fun o => do if (← truthM (← readP o "_file")) = true then meth (← readP o "_file") "fileno" else return .int (-1)) := noMinus_wrong me1 (iW [] [("fileno", [oops "ValueError"])]) (by decide +kernel)
/-- An OSError too -/
theorem noMinus_wrong3 : ¬NoMinusL (fun o => tryX (noMinus o) ["OSError"] fun _ => return .int (-1)) := noMinus_wrong me1 (iW [] [("fileno", [ose])]) (by decide +kernel)

def FirstLineL (p : V → M V) : Prop := Obeys FirstLineAt p
theorem firstLine_wrong {p : V → M V} (a w) (d : look [] (p a w s0) ≠ look [] (firstLine a w s0)) : ¬FirstLineL p := not_obeys (f := firstLine) (fun _ _ _ _ => firstLine_iff) [] a w s0 d
theorem firstLine_wrong1 : ¬FirstLineL (fun o => do eqM (← readP o "_filelineno") (.int 0)) := firstLine_wrong me1 (iW [("_filelineno", .ok (.int 0))]) (by decide +kernel)
theorem firstLine_wrong2 : ¬FirstLineL (fun o => do let r ← firstLine o; return .bool (!r.truth)) := firstLine_wrong me1 (iW) (by decide +kernel)
/-- The answer is made a bool. -/
theorem firstLine_wrong3 : ¬FirstLineL (fun o => do return .bool (← firstLine o).truth) := firstLine_wrong me1 (iW [("_filelineno", o 4)] [("==", [o 5])]) (by decide +kernel)

def NextfileL (p : V → M V) : Prop := Obeys NextfileAt p
theorem nextfile_wrong {p : V → M V} (a w) (d : look [] (p a w s0) ≠ look [] (nextfile a w s0)) : ¬NextfileL p := not_obeys (f := nextfile) (fun _ _ _ _ => nextfile_iff) [] a w s0 d
/-- sys.stdout stays the output. -/
theorem nextfile_wrong1 : ¬NextfileL (fun o => noSet "stdout" (nextfile o)) := nextfile_wrong me1 (iW) (by decide +kernel)
/-- The backup is not removed. -/
theorem nextfile_wrong2 : ¬NextfileL (fun o => skip "os.unlink" (nextfile o)) := nextfile_wrong me1 (iW) (by decide +kernel)
/-- A backup that is wanted is removed. -/
theorem nextfile_wrong3 : ¬NextfileL (fun o => do let r ← nextfile o; let _ ← call "os.unlink" [st "a.bak"]; return r) := nextfile_wrong me1 (iW [("_backup", .ok (st ".b"))]) (by decide +kernel)
/-- sys.stdin is closed. -/
theorem nextfile_wrong4 : ¬NextfileL (fun o => do let r ← nextfile o; let _ ← meth (.obj 13) "close"; return r) := nextfile_wrong me1 (iW [("_isstdin", yes)]) (by decide +kernel)
/-- Nothing more when output.close() raises -/
theorem nextfile_wrong5 : ¬NextfileL (fun o => do let v ← readP o "_savestdout"; let _ ← setV o "_savestdout" .none; if (← truthM v) = true then do let _ ← setV (cls "sys") "stdout" v; let p ← readP o "_output"; let _ ← setV o "_output" .none; let _ ← shutOut p; middle o else rest o) := nextfile_wrong me1 (iW [] [("close", [ose])]) (by decide +kernel)
/-- A _readline that is not hidden is an error. -/
theorem nextfile_wrong6 : ¬NextfileL (fun o => do let v ← readP o "_savestdout"; let _ ← setV o "_savestdout" .none; let _ ← truthM v; let _ ← setV (cls "sys") "stdout" v; let p ← readP o "_output"; let _ ← setV o "_output" .none; finalM (shutOut p) (do let f ← readP o "_file"; let _ ← setV o "_file" .none; let _ ← call "delattr" [o, st "_readline"]; finalM (shutFile o f) (lastly o))) := nextfile_wrong me1 (iW [] [("delattr", [oops "AttributeError"])]) (by decide +kernel)
theorem nextfile_wrong7 : ¬NextfileL (fun o => passes "ValueError" (nextfile o)) := nextfile_wrong me1 (iW [] [("os.unlink", [oops "ValueError"])]) (by decide +kernel)
theorem nextfile_wrong8 : ¬NextfileL (fun o => passes "OSError" (nextfile o)) := nextfile_wrong me1 (iW [] [("close", [ose])]) (by decide +kernel)
theorem nextfile_wrong9 : ¬NextfileL (fun o => noSet "_isstdin" (nextfile o)) := nextfile_wrong me1 (iW) (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Fi
