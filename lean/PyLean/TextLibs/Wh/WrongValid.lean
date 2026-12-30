import PyLean.TextLibs.Wh.WrongSimple
import PyLean.TextLibs.Wh.Check

/-! Lib/wsgiref/validate.py:126-293: the laws of Wh/Valid.lean as statements about a function, and wrong functions that they refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

def AssertL (p : V × List V → M V) : Prop := Obeys AssertAt p
def aeW : World := slW [] [("AssertionError", [.ok (excV 1 (assertT "m"))])]
/-- The arguments are dropped. -/
theorem assert_wrong1 : ¬AssertL (fun a => assertM (a.1, [])) := wr assert_iff (.none, [st "m"]) aeW (by decide +kernel)
/-- Only False fails, None does not. -/
theorem assert_wrong2 : ¬AssertL (fun a => if a.1 = .bool false then assertM a else return .none) := wr assert_iff (.none, []) aeW (by decide +kernel)
/-- The condition is the answer. -/
theorem assert_wrong3 : ¬AssertL (fun a => do let _ ← assertM a; return a.1) := wr assert_iff (.int 1, []) aeW (by decide +kernel)
/-- The exception is given and not raised. -/
theorem assert_wrong4 : ¬AssertL (fun a => passes "AssertionError" (assertM a)) := wr assert_iff (.none, []) aeW (by decide +kernel)
def StringTypeL (p : V × V → M V) : Prop := Obeys StringTypeAt p
/-- bytes are a text, too. -/
theorem stringType_wrong1 : ¬StringTypeL (fun a => if isB a.1 = true then return a.1 else stringType a) := wr stringType_iff (bytesV (cs "a"), st "Status") (slW []) (by decide +kernel)
/-- None is the answer. -/
theorem stringType_wrong2 : ¬StringTypeL (fun a => give0 (stringType a)) := wr stringType_iff (st "a", st "Status") (slW []) (by decide +kernel)
/-- The value is written without repr(). -/
theorem stringType_wrong3 : ¬StringTypeL (fun a => faked (isFn "repr") (txt "a") (stringType a)) := wr stringType_iff (.obj 5, st "Status") (slW [] [("repr", [txt "'a'"])]) (by decide +kernel)
/-- The title is dropped. -/
theorem stringType_wrong4 : ¬StringTypeL (fun a => stringType (a.1, st "Value")) := wr stringType_iff (.none, st "Status") (slW []) (by decide +kernel)
/-- TypeError -/
theorem stringType_wrong5 : ¬StringTypeL (fun a => textOr a.1 (fun _ => return a.1) do let r ← repA a.1; let t ← fmtA a.2; raise (typeX (t ++ (cs " must be of type str (got " ++ (r ++ cs ")"))))) := wr stringType_iff (.none, st "Status") (slW []) (by decide +kernel)

/-! ### validator -/
def ValidatorL (p : V → M V) : Prop := Obeys ValidatorAt p
/-- The application itself -/
theorem validator_wrong1 : ¬ValidatorL (fun a => return a) := wr validator_iff me1 (slW []) (by decide +kernel)
/-- lint_app holds no application. -/
theorem validator_wrong2 : ¬ValidatorL (fun _ => return lintV .none) := wr validator_iff me1 (slW []) (by decide +kernel)
/-- An application that is None is refused. -/
theorem validator_wrong3 : ¬ValidatorL (fun a => if a = .none then raise (typeX (cs "'NoneType' object is not callable")) else return lintV a) := wr validator_iff .none (slW []) (by decide +kernel)
def LintL (p : LintArgs → M V) : Prop := Obeys LintAt p
def laA : LintArgs := { app := me1, args := [.obj 5, .obj 6] }
def laW (l : List (String × List A) := []) : World := slW [] (l ++ [("!=", [yes]), ("[]", [o 11, o 12]), ("InputWrapper", [o 13]), ("ErrorWrapper", [o 14]), ("", [o 15]), ("IteratorWrapper", [o 16])])
/-- check_environ is not called. -/
theorem lint_wrong1 : ¬LintL (fun a => lacking (isFn "check_environ") (lintApp a)) := wr lint_iff laA laW (by decide +kernel)
/-- An application that gives None is let through. -/
theorem lint_wrong2 : ¬LintL (fun a => passes "AssertionError" (lintApp a)) := wr lint_iff laA (laW [("", [ok])]) (by decide +kernel)
/-- The application gets the start_response of the server. -/
theorem lint_wrong3 : ¬LintL (fun a => altered (fun c => if c.args.take 1 = [me1] then { c with args := [me1, .obj 5, .obj 6] } else c) (lintApp a)) := wr lint_iff laA laW (by decide +kernel)
/-- The iterator is not checked. -/
theorem lint_wrong4 : ¬LintL (fun a => lacking (isFn "check_iterator") (lintApp a)) := wr lint_iff laA laW (by decide +kernel)
/-- The iterator is given without a wrapper. -/
theorem lint_wrong5 : ¬LintL (fun a => onAnswer (fun _ => .obj 15) (lintApp a)) := wr lint_iff laA laW (by decide +kernel)
/-- wsgi.errors stays as it is. -/
theorem lint_wrong6 : ¬LintL (fun a => lacking (setsKey "wsgi.errors") (lintApp a)) := wr lint_iff laA laW (by decide +kernel)
/-- Another text for three arguments -/
theorem lint_wrong7 : ¬LintL (fun a => retold (fun _ => cs "2 arguments required") (lintApp a)) := wr lint_iff { laA with args := [me1] } laW (by decide +kernel)
/-- Keywords are dropped. -/
theorem lint_wrong8 : ¬LintL (fun a => lintApp { a with kw := [] }) := wr lint_iff { laA with kw := [(cs "k", .none)] } laW (by decide +kernel)
/-- None as the application is let through. -/
theorem lint_wrong9 : ¬LintL (fun a => passes "TypeError" (lintApp a)) := wr lint_iff { laA with app := .none } laW (by decide +kernel)
def StartedL (p : StartedArgs → M V) : Prop := Obeys StartWrapperAt p
def stA : StartedArgs := { start := me1, started := .obj 2, args := [st "200 OK", .obj 6] }
def stW (r : A := txt "r") (l : List (String × List A) := []) : World := slW [] (l ++ [("repr", [r]), ("", [o 15]), ("WriteWrapper", [o 16])])
/-- check_status is not called. -/
theorem started_wrong1 : ¬StartedL (fun a => lacking (isFn "check_status") (startWrapper a)) := wr startWrapper_iff stA stW (by decide +kernel)
/-- That start_response was called is not written down. -/
theorem started_wrong2 : ¬StartedL (fun a => skip "append" (startWrapper a)) := wr startWrapper_iff stA stW (by decide +kernel)
/-- exc_info is not handed on. -/
theorem started_wrong3 : ¬StartedL (fun a => altered (fun c => if c.args.take 1 = [me1] then { c with args := c.args.take 3 } else c) (startWrapper a)) := wr startWrapper_iff { stA with args := [st "200 OK", .obj 6, .obj 7] } stW (by decide +kernel)
/-- write() is given without a wrapper. -/
theorem started_wrong4 : ¬StartedL (fun a => onAnswer (fun _ => .obj 15) (startWrapper a)) := wr startWrapper_iff stA stW (by decide +kernel)
/-- The arguments are written in the message only when there are too many: a repr() that fails is no error for two. -/
theorem started_wrong5 : ¬StartedL (fun a => faked (isFn "repr") (txt "r") (startWrapper a)) := wr startWrapper_iff stA (stW ose) (by decide +kernel)
/-- Four arguments are let through. -/
theorem started_wrong6 : ¬StartedL (fun a => startWrapper { a with args := a.args.take 3 }) := wr startWrapper_iff { stA with args := [.none, .none, .none, .none] } stW (by decide +kernel)
/-- Keywords are dropped. -/
theorem started_wrong7 : ¬StartedL (fun a => startWrapper { a with kw := [] }) := wr startWrapper_iff { stA with kw := [(cs "k", .none)] } stW (by decide +kernel)
/-- check_content_type gets the status alone. -/
theorem started_wrong8 : ¬StartedL (fun a => reArg "check_content_type" (·.take 1) (startWrapper a)) := wr startWrapper_iff stA stW (by decide +kernel)
/-- check_exc_info is called only with three arguments. -/
theorem started_wrong9 : ¬StartedL (fun a => lacking (isFn "check_exc_info") (startWrapper a)) := wr startWrapper_iff stA stW (by decide +kernel)

/-! ### The wrappers -/
def WrapL (n : String) (p : V × V → M V) : Prop := Obeys (Wrap1At n) p
/-- Nothing is set, None is set, or v is the answer; for each of the four classes. -/
theorem wrap_wrong1 : ¬WrapL "input" (fun _ => return .none) ∧ ¬WrapL "errors" (fun _ => return .none) ∧ ¬WrapL "writer" (fun _ => return .none) ∧ ¬WrapL "iterator" (fun _ => return .none) :=
  ⟨wr wrap1_iff (me1, .obj 5) (slW []) (by decide +kernel), wr wrap1_iff (me1, .obj 5) (slW []) (by decide +kernel), wr wrap1_iff (me1, .obj 5) (slW []) (by decide +kernel), wr wrap1_iff (me1, .obj 5) (slW []) (by decide +kernel)⟩
theorem wrap_wrong2 : ¬WrapL "input" (fun a => wrap1 "input" (a.1, .none)) ∧ ¬WrapL "errors" (fun a => wrap1 "errors" (a.1, .none)) ∧ ¬WrapL "writer" (fun a => wrap1 "writer" (a.1, .none)) ∧ ¬WrapL "iterator" (fun a => wrap1 "iterator" (a.1, .none)) :=
  ⟨wr wrap1_iff (me1, .obj 5) (slW []) (by decide +kernel), wr wrap1_iff (me1, .obj 5) (slW []) (by decide +kernel), wr wrap1_iff (me1, .obj 5) (slW []) (by decide +kernel), wr wrap1_iff (me1, .obj 5) (slW []) (by decide +kernel)⟩
theorem wrap_wrong3 : ¬WrapL "input" (fun a => do let _ ← wrap1 "input" a; return a.2) ∧ ¬WrapL "errors" (fun a => do let _ ← wrap1 "errors" a; return a.2) ∧ ¬WrapL "writer" (fun a => do let _ ← wrap1 "writer" a; return a.2) ∧ ¬WrapL "iterator" (fun a => do let _ ← wrap1 "iterator" a; return a.2) :=
  ⟨wr wrap1_iff (me1, .obj 5) (slW []) (by decide +kernel), wr wrap1_iff (me1, .obj 5) (slW []) (by decide +kernel), wr wrap1_iff (me1, .obj 5) (slW []) (by decide +kernel), wr wrap1_iff (me1, .obj 5) (slW []) (by decide +kernel)⟩
def rlW (n : String) (a : A) : World := slW [("input", o 5)] [(n, [a])]
def Read1L (p : V × List V → M V) : Prop := Obeys Read1At p
def Line1L (p : V × List V → M V) : Prop := Obeys Line1At p
/-- read() without an argument -/
theorem read1_wrong1 : ¬Read1L (readW (fun n => decide (n ≤ 1)) "read") := wr read1_iff (me1, []) (rlW "read" (raw "a")) (by decide +kernel)
/-- A text is let through. -/
theorem read1_wrong2 : ¬Read1L (fun a => do meth (← readP a.1 "input") "read" a.2) := wr read1_iff (me1, [.int 1]) (rlW "read" (txt "a")) (by decide +kernel)
/-- The size is dropped. -/
theorem read1_wrong3 : ¬Read1L (fun a => giving "read" (fun _ => []) (read1 a)) := wr read1_iff (me1, [.int 1]) (rlW "read" (raw "a")) (by decide +kernel)
/-- An error of the stream is lost. -/
theorem read1_wrong4 : ¬Read1L (fun a => passes "OSError" (read1 a)) := wr read1_iff (me1, [.int 1]) (rlW "read" ose) (by decide +kernel)
/-- A size is needed. -/
theorem line1_wrong1 : ¬Line1L (readW (fun n => n == 1) "readline") := wr line1_iff (me1, []) (rlW "readline" (raw "a")) (by decide +kernel)
/-- None is let through. -/
theorem line1_wrong2 : ¬Line1L (fun a => do meth (← readP a.1 "input") "readline" a.2) := wr line1_iff (me1, []) (rlW "readline" ok) (by decide +kernel)
/-- The size is dropped. -/
theorem line1_wrong3 : ¬Line1L (fun a => giving "readline" (fun _ => []) (line1 a)) := wr line1_iff (me1, [.int 1]) (rlW "readline" (raw "a")) (by decide +kernel)
/-- Two arguments -/
theorem line1_wrong4 : ¬Line1L (readW (fun n => decide (n ≤ 2)) "readline") := wr line1_iff (me1, [.none, .none]) (rlW "readline" (raw "a")) (by decide +kernel)
def LinesWL (p : V × List V → M V) : Prop := Obeys LinesWAt p
/-- The lines are not looked at. -/
theorem linesW_wrong1 : ¬LinesWL (fun a => if a.2.length ≤ 1 then do meth (← readP a.1 "input") "readlines" a.2 else raise plainX) := wr linesW_iff (me1, []) (rlW "readlines" (.ok (listV [st "a"]))) (by decide +kernel)
/-- A tuple of lines is let through. -/
theorem linesW_wrong2 : ¬LinesWL (fun a => passes "AssertionError" (linesW a)) := wr linesW_iff (me1, []) (rlW "readlines" (tuple [bytesV (cs "a")])) (by decide +kernel)
/-- The hint is dropped. -/
theorem linesW_wrong3 : ¬LinesWL (fun a => giving "readlines" (fun _ => []) (linesW a)) := wr linesW_iff (me1, [.int 1]) (rlW "readlines" (.ok (listV []))) (by decide +kernel)
/-- Only the first line is looked at. -/
theorem linesW_wrong4 : ¬LinesWL (fun a => if a.2.length ≤ 1 then do let r ← meth (← readP a.1 "input") "readlines" a.2; if ((listIn r).getD []).take 1 |>.all isB then return r else raise plainX else raise plainX) := wr linesW_iff (me1, []) (rlW "readlines" (.ok (listV [bytesV (cs "a"), st "a"]))) (by decide +kernel)
def LineNextL (n : Nat) (p : V → M V) : Prop := Obeys (fun o w s y => LineNextAt o w n s y) p
def lnW (l : List A) : World := slW [] [("readline", l), ("bool", [yes])]
/-- The stream is read, and not readline() of the wrapper. -/
theorem lineNext_wrong1 : ¬LineNextL 0 (fun o => do let r ← meth (← readP o "input") "readline"; if (← truthM r) = true then return r else raise noMoreX) := wr lineNext_iff me1 (lnW [raw "a"]) (by decide +kernel)
/-- The empty line at the end is given. -/
theorem lineNext_wrong2 : ¬LineNextL 0 (fun o => meth o "readline") := wr lineNext_iff me1 (lnW [raw ""]) (by decide +kernel)
/-- After its end the generator reads again. -/
theorem lineNext_wrong3 : ¬LineNextL 1 (fun o => do let _ ← tryE (lineNext 0 o) ["StopIteration"]; lineNext 0 o) := wr lineNext_iff me1 (lnW [raw "", raw "a"]) (by decide +kernel)
/-- A StopIteration of readline() ends the generator. -/
theorem lineNext_wrong4 : ¬LineNextL 0 (fun o => do let r ← meth o "readline"; if (← truthM r) = true then return r else raise noMoreX) := wr lineNext_iff me1 (lnW [oops "StopIteration" []]) (by decide +kernel)
def NoCloseL (t : String) (p : V → M V) : Prop := Obeys (NoCloseAt t) p
/-- close() of the stream is called, nothing happens, or the text is another one. -/
theorem noClose_wrong1 : ¬NoCloseL "input.close() must not be called" (fun o => do meth (← readP o "input") "close") ∧ ¬NoCloseL "errors.close() must not be called" (fun o => do meth (← readP o "errors") "close") := ⟨wr noClose_iff me1 (slW []) (by decide +kernel), wr noClose_iff me1 (slW []) (by decide +kernel)⟩
theorem noClose_wrong2 : ¬NoCloseL "input.close() must not be called" (fun _ => return .none) ∧ ¬NoCloseL "errors.close() must not be called" (fun _ => return .none) := ⟨wr noClose_iff me1 (slW []) (by decide +kernel), wr noClose_iff me1 (slW []) (by decide +kernel)⟩
theorem noClose_wrong3 : ¬NoCloseL "input.close() must not be called" (noClose "errors.close() must not be called") ∧ ¬NoCloseL "errors.close() must not be called" (noClose "input.close() must not be called") := ⟨wr noClose_iff me1 (slW []) (by decide +kernel), wr noClose_iff me1 (slW []) (by decide +kernel)⟩
def ErrWriteL (p : V × V → M V) : Prop := Obeys ErrWriteAt p
def erW (a : A := ok) : World := slW [("errors", o 5), ("writer", o 6)] [("write", [a]), ("flush", [a]), ("writer", [a]), ("", [a])]
/-- bytes are let through. -/
theorem errWrite_wrong1 : ¬ErrWriteL (fun a => do let _ ← meth (← readP a.1 "errors") "write" [a.2]; return .none) := wr errWrite_iff (me1, bytesV (cs "a")) erW (by decide +kernel)
/-- What write() gives is the answer. -/
theorem errWrite_wrong2 : ¬ErrWriteL (fun a => do let _ ← errWrite a; return .int 1) := wr errWrite_iff (me1, st "a") (erW (int 1)) (by decide +kernel)
/-- An error of the stream is lost. -/
theorem errWrite_wrong3 : ¬ErrWriteL (fun a => passes "OSError" (errWrite a)) := wr errWrite_iff (me1, st "a") (erW ose) (by decide +kernel)
def ErrFlushL (p : V → M V) : Prop := Obeys ErrFlushAt p
/-- Nothing is flushed. -/
theorem errFlush_wrong1 : ¬ErrFlushL (fun o => skip "flush" (errFlush o)) := wr errFlush_iff me1 erW (by decide +kernel)
/-- What flush() gives is the answer. -/
theorem errFlush_wrong2 : ¬ErrFlushL (fun o => do meth (← readP o "errors") "flush") := wr errFlush_iff me1 (erW (int 1)) (by decide +kernel)
/-- An error of the stream is lost. -/
theorem errFlush_wrong3 : ¬ErrFlushL (fun o => passes "OSError" (errFlush o)) := wr errFlush_iff me1 (erW ose) (by decide +kernel)
def WriteLinesL (p : V × V → Nat → World → S → Option (R V)) : Prop := ∀ a, LoopFrom (fun w x s y => LinesStepAt a w x s y) none (p a)
theorem writeLines_law : WriteLinesL writeLines := fun a => loop_from (step := linesStep a) (fun _ _ _ _ => linesStep_iff) _
theorem writeLines_wrong {p : V × V → Nat → World → S → Option (R V)} (a w) (d : (seen [] (p a 9 w s0)).isSome = true ∧ (seen [] (writeLines a 9 w s0)).isSome = true ∧ seen [] (p a 9 w s0) ≠ seen [] (writeLines a 9 w s0)) : ¬WriteLinesL p := fun L =>
  loop_wrong (step := linesStep a) (p := fun n _ => p a n) (fun _ _ _ _ => linesStep_iff) [] 9 none w s0 d (L a)
/-- Only the first line is written. -/
theorem writeLines_wrong1 : ¬WriteLinesL (fun a => writeLines (a.1, .dict (.dict (V.list (((listIn a.2).getD []).take 1))))) := writeLines_wrong (me1, listV [st "a", st "b"]) erW (by decide +kernel)
/-- The errors of a line are lost. -/
theorem writeLines_wrong2 : ¬WriteLinesL (fun a => nth "write" ok (writeLines a)) := writeLines_wrong (me1, listV [st "a", st "b"]) (erW ose) (by decide +kernel)
/-- Nothing is written. -/
theorem writeLines_wrong3 : ¬WriteLinesL (fun a => dropped "write" (writeLines a)) := writeLines_wrong (me1, listV [st "a"]) erW (by decide +kernel)
/-- The lines are the answer. -/
theorem writeLines_wrong4 : ¬WriteLinesL (fun a => endsAs (fun r => (.ok a.2, r.2)) (writeLines a)) := writeLines_wrong (me1, listV []) erW (by decide +kernel)
/-- The first write puts one more line into seq. -/
def growW (v : V) : World := ⟨fun c s => (if c.fn = cs "getattr" then .ok (V.list [st "write"]) else .ok .none, fun n => if n = cs "seq" ∧ c.fn = cs "()" then some v else s.attrs n), fun _ _ => ([], none)⟩
/-- `list(seq)`: what the list holds at the beginning is written, and no more. -/
theorem writeLines_wrong5 : ¬WriteLinesL (fun a => writeLines (a.1, V.list ((itemsU a.2).getD []))) := writeLines_wrong (me1, listV [st "a"]) (growW (listV [st "a", st "b"])) (by decide +kernel)
/-- A dict that has got a key meanwhile is gone through as it was. -/
theorem writeLines_wrong6 : ¬WriteLinesL (fun a => writeLines (a.1, V.list ((itemsU a.2).getD []))) := writeLines_wrong (me1, .dict (V.list [V.list [st "a", .int 1]])) (growW (.dict (V.list [V.list [st "a", .int 1], V.list [st "b", .int 1]]))) (by decide +kernel)
def WriteCallL (p : V × V → M V) : Prop := Obeys WriteCallAt p
/-- A text is let through. -/
theorem writeCall_wrong1 : ¬WriteCallL (fun a => do let _ ← callV (← readP a.1 "writer") [a.2]; return .none) := wr writeCall_iff (me1, st "a") erW (by decide +kernel)
/-- What the writer gives is the answer. -/
theorem writeCall_wrong2 : ¬WriteCallL (fun a => if isB a.2 = true then do callV (← readP a.1 "writer") [a.2] else raise plainX) := wr writeCall_iff (me1, bytesV []) (erW (int 1)) (by decide +kernel)
/-- Empty bytes are not written. -/
theorem writeCall_wrong3 : ¬WriteCallL (fun a => if a.2 = bytesV [] then return .none else writeCall a) := wr writeCall_iff (me1, bytesV []) erW (by decide +kernel)
/-- An error of the writer is lost. -/
theorem writeCall_wrong4 : ¬WriteCallL (fun a => passes "OSError" (writeCall a)) := wr writeCall_iff (me1, bytesV []) (erW ose) (by decide +kernel)
def PartIterL (p : V → M V) : Prop := Obeys PartIterAt p
def piW (a : A := o 8) : World := slW [("iterator", o 5)] [("IteratorWrapper", [a])]
/-- None is left out, which is an error for IteratorWrapper. -/
theorem partIter_wrong1 : ¬PartIterL (fun o => reArg "IteratorWrapper" (·.take 1) (partIter o)) := wr partIter_iff me1 piW (by decide +kernel)
/-- The iterator is given without a wrapper. -/
theorem partIter_wrong2 : ¬PartIterL (fun o => readP o "iterator") := wr partIter_iff me1 piW (by decide +kernel)
/-- The object itself -/
theorem partIter_wrong3 : ¬PartIterL (fun o => return o) := wr partIter_iff me1 piW (by decide +kernel)
def IterInitL (p : V × V × V → M V) : Prop := Obeys IterInitAt p
def iiW : World := slW [] [("iter", [o 8])]
/-- The iterable is kept as the iterator. -/
theorem iterInit_wrong1 : ¬IterInitL (fun a => setAs "iterator" a.2.1 (iterInit a)) := wr iterInit_iff (me1, .obj 5, .none) iiW (by decide +kernel)
/-- It is closed at the beginning. -/
theorem iterInit_wrong2 : ¬IterInitL (fun a => setAs "closed" (.bool true) (iterInit a)) := wr iterInit_iff (me1, .obj 5, .none) iiW (by decide +kernel)
/-- check_start_response is dropped. -/
theorem iterInit_wrong3 : ¬IterInitL (fun a => iterInit (a.1, a.2.1, .none)) := wr iterInit_iff (me1, .obj 5, .obj 6) iiW (by decide +kernel)
/-- None has no turns. -/
theorem iterInit_wrong4 : ¬IterInitL (fun a => passes "TypeError" (iterInit a)) := wr iterInit_iff (me1, .none, .none) iiW (by decide +kernel)
/-- original_iterator is not kept. -/
theorem iterInit_wrong5 : ¬IterInitL (fun a => noSet "original_iterator" (iterInit a)) := wr iterInit_iff (me1, .obj 5, .none) iiW (by decide +kernel)
def IterSelfL (p : V → M V) : Prop := Obeys Fi.ItselfAt p
/-- The inner iterator -/
theorem iterSelf_wrong1 : ¬IterSelfL (fun o => readP o "iterator") := wr Fi.itself_iff me1 piW (by decide +kernel)
/-- None -/
theorem iterSelf_wrong2 : ¬IterSelfL (fun _ => return .none) := wr Fi.itself_iff me1 piW (by decide +kernel)
/-- A new wrapper -/
theorem iterSelf_wrong3 : ¬IterSelfL (fun o => call "IteratorWrapper" [o, .none]) := wr Fi.itself_iff me1 piW (by decide +kernel)
def IterNextL (p : V → M V) : Prop := Obeys IterNextAt p
def inW (closed : A := no) (v : A := raw "a") (check : A := ok) : World := slW [("closed", closed), ("iterator", o 5), ("check_start_response", check)] [("next", [v])]
/-- It is read after close(). -/
theorem iterNext_wrong1 : ¬IterNextL (fun o => faked (isAttr "closed") no (iterNext o)) := wr iterNext_iff me1 (inW yes) (by decide +kernel)
/-- A text is let through. -/
theorem iterNext_wrong2 : ¬IterNextL (fun o => do let _ ← readP o "closed"; call "next" [← readP o "iterator"]) := wr iterNext_iff me1 (inW no (txt "a")) (by decide +kernel)
/-- It does not matter that start_response was not called. -/
theorem iterNext_wrong3 : ¬IterNextL (fun o => faked (isAttr "check_start_response") ok (iterNext o)) := wr iterNext_iff me1 (inW no (raw "a") (.ok (listV []))) (by decide +kernel)
/-- check_start_response stays. -/
theorem iterNext_wrong4 : ¬IterNextL (fun o => noSet "check_start_response" (iterNext o)) := wr iterNext_iff me1 (inW no (raw "a") (.ok (listV [.none]))) (by decide +kernel)
/-- The end is the answer None. -/
theorem iterNext_wrong5 : ¬IterNextL (fun o => passes "StopIteration" (iterNext o)) := wr iterNext_iff me1 (inW no (oops "StopIteration" [])) (by decide +kernel)
def IterCloseL (p : V → M V) : Prop := Obeys IterCloseAt p
def icW (it : A := o 5) (c : A := ok) : World := slW [("original_iterator", it)] [("close", [c])]
/-- It is not marked as closed. -/
theorem iterClose_wrong1 : ¬IterCloseL (fun o => noSet "closed" (iterClose o)) := wr iterClose_iff me1 icW (by decide +kernel)
/-- close() of the iterable is not called. -/
theorem iterClose_wrong2 : ¬IterCloseL (fun o => do let _ ← setV o "closed" (.bool true); return .none) := wr iterClose_iff me1 icW (by decide +kernel)
/-- An error of close() is lost. -/
theorem iterClose_wrong3 : ¬IterCloseL (fun o => passes "OSError" (iterClose o)) := wr iterClose_iff me1 (icW (o 5) ose) (by decide +kernel)
/-- An iterable without close() is an error. -/
theorem iterClose_wrong4 : ¬IterCloseL (fun o => do let _ ← setV o "closed" (.bool true); let _ ← shutM (← readP o "original_iterator"); return .none) := wr iterClose_iff me1 (icW (.ok (listV []))) (by decide +kernel)
def IterDelL (p : V → M V) : Prop := Obeys IterDelAt p
def idW (closed : A) (e : A := ok) : World := slW [("closed", closed), ("stderr", o 5)] [("write", [e])]
/-- Nothing is written. -/
theorem iterDel_wrong1 : ¬IterDelL (fun o => skip "write" (iterDel o)) := wr iterDel_iff me1 (idW no) (by decide +kernel)
/-- No error is raised. -/
theorem iterDel_wrong2 : ¬IterDelL (fun o => passes "AssertionError" (iterDel o)) := wr iterDel_iff me1 (idW no) (by decide +kernel)
/-- An object that is closed is an error, too. -/
theorem iterDel_wrong3 : ¬IterDelL (fun o => faked (isAttr "closed") no (iterDel o)) := wr iterDel_iff me1 (idW yes) (by decide +kernel)
/-- An error of stderr is lost. -/
theorem iterDel_wrong4 : ¬IterDelL (fun o => passes "OSError" (iterDel o)) := wr iterDel_iff me1 (idW no ose) (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh
