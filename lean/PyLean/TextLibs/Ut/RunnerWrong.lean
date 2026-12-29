import PyLean.TextLibs.Ut.LoaderWrong
import PyLean.TextLibs.Ut.Runner

/-! The laws of _WritelnDecorator and TextTestResult (Lib/unittest/runner.py:15-177), and wrong functions that do not have them -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

def ttNs : List String := ["self.stream", "self.showAll", "self.dots", "self.descriptions", "self._theme", "self._newline", "self.durations", "self.errors", "self.failures", "self.unexpectedSuccesses", "self.resultclass", "self.verbosity", "self.failfast", "self.buffer", "self.tb_locals", "self.warnings"]
/-- The theme is obj 60: its colours are asked one after the other. A colour is given as a text by its name. -/
def tints : List (String × V) := [("fail", st "<f>"), ("passed", st "<p>"), ("warn", st "<w>"), ("fail_info", st "<i>"), ("reset", st "</>")]
/-- A world where an attribute is what `l` says by its name, and else an object; the calls by name give what `r` says. -/
def rnW (l : List (String × A)) (r : List (String × A) := []) : World := ⟨fun c s =>
  ((if c.fn = cs "getattr" then match c.args with
      | [_, .str n] => ((l.find? fun x => cs x.1 = n).map (·.2)).getD (((tints.find? fun x => cs x.1 = n).map fun x => Except.ok x.2).getD (o 70))
      | _ => ok
    else (r.find? fun x => cs x.1 = c.fn).elim ok (·.2)), s.attrs), fun _ _ => ([], none)⟩
/-- showAll and dots as given -/
def ttS (all dots : Bool) (more : List (String × V) := []) : S := have_ (more ++ [("self.stream", .obj 50), ("self.showAll", .bool all), ("self.dots", .bool dots), ("self.descriptions", .bool true), ("self._theme", .obj 60), ("self._newline", .bool false), ("self.durations", .none), ("self.errors", .obj 61), ("self.failures", .obj 62), ("self.unexpectedSuccesses", named 4 [.obj 63])])

/-! ### _WritelnDecorator -/
def WritelnInitL (p : V → M V) : Prop := Obeys WritelnInitAt p
theorem writelnInit_law : WritelnInitL writelnInit := obeys fun _ _ _ _ => writelnInit_iff
theorem writelnInit_wrong {p} (v) (d : look ttNs (p v w0 ab) ≠ look ttNs (writelnInit v w0 ab)) : ¬WritelnInitL p := not_obeys (At := WritelnInitAt) (fun _ _ _ _ => writelnInit_iff) ttNs v w0 ab d
/-- None is taken for a stream that is left out. -/
theorem writelnInit_wrong1 : ¬WritelnInitL (fun v => if v = .none then do set "self.stream" (cls "sys.stderr"); return .none else writelnInit v) := writelnInit_wrong .none (by decide +kernel)
/-- The stream is not kept. -/
theorem writelnInit_wrong2 : ¬WritelnInitL (fun _ => return .none) := writelnInit_wrong (.obj 1) (by decide +kernel)
/-- It is flushed first. -/
theorem writelnInit_wrong3 : ¬WritelnInitL (fun v => do let _ ← meth v "flush"; writelnInit v) := writelnInit_wrong (.obj 1) (by decide +kernel)
def WritelnAttrL (p : V → M V) : Prop := Obeys WritelnAttrAt p
theorem writelnAttr_law : WritelnAttrL writelnAttr := obeys fun _ _ _ _ => writelnAttr_iff
theorem writelnAttr_wrong {p} (a s) (d : look ttNs (p a w0 s) ≠ look ttNs (writelnAttr a w0 s)) : ¬WritelnAttrL p := not_obeys (At := WritelnAttrAt) (fun _ _ _ _ => writelnAttr_iff) ttNs a w0 s d
/-- `__getstate__` is handed on to the stream. -/
theorem writelnAttr_wrong1 : ¬WritelnAttrL (fun a => do if a = st "stream" then attrErr a else call "getattr" [← heldM "self.stream" (attrArgX (cs "stream")), a]) := writelnAttr_wrong (st "__getstate__") (ttS true true) (by decide +kernel)
/-- The message is the usual one. -/
theorem writelnAttr_wrong2 : ¬WritelnAttrL (fun a => do if a = st "stream" then raise (noField (cs "_WritelnDecorator") "stream") else writelnAttr a) := writelnAttr_wrong (st "stream") ab (by decide +kernel)
/-- Without a stream the error names the attribute that was asked for. -/
theorem writelnAttr_wrong3 : ¬WritelnAttrL (fun a => do if (← attr (cs "self.stream")) = none then attrErr a else writelnAttr a) := writelnAttr_wrong (st "write") ab (by decide +kernel)
/-- The attribute of self, not of the stream -/
theorem writelnAttr_wrong4 : ¬WritelnAttrL (fun a => altered (renamed "getattr" fun c => { c with args := [me, a] }) (writelnAttr a)) := writelnAttr_wrong (st "write") (ttS true true) (by decide +kernel)
/-- `raise AttributeError(str(attr))`: an attr that is an object is asked for its text. -/
theorem writelnAttr_wrong5 : ¬WritelnAttrL (fun a => do if (← truthM (← eqM (st "stream") a)) = true then raise (attrArgX (← strM a)) else writelnAttr a) := not_obeys (At := WritelnAttrAt) (fun _ _ _ _ => writelnAttr_iff) ttNs (.obj 1) (by_ [("==", yes), ("str", .error (builtinX "KeyError" ["LookupError"])), ("AttributeError", .ok (excObj (attrArgX (cs "x"))))]) ab (by decide +kernel)
def WritelnL (p : Option V → M V) : Prop := Obeys WritelnAt p
theorem writeln_law : WritelnL writelnA := obeys fun _ _ _ _ => writelnA_iff
theorem writeln_wrong {p} (a w) (d : look ttNs (p a w ab) ≠ look ttNs (writelnA a w ab)) : ¬WritelnL p := not_obeys (At := WritelnAt) (fun _ _ _ _ => writelnA_iff) ttNs a w ab d
/-- One write for both, as `arg + '\n'` -/
theorem writeln_wrong1 : ¬WritelnL (fun a => match a with | some (.str t) => do let _ ← call "self.write" [.str (t ++ nl)]; return .none | a => writelnA a) := writeln_wrong (some (st "a")) w0 (by decide +kernel)
/-- An empty text is written too. -/
theorem writeln_wrong2 : ¬WritelnL (fun a => match a with | some a => do let _ ← call "self.write" [a]; let _ ← call "self.write" [st "\n"]; return .none | none => writelnA none) := writeln_wrong (some (st "")) w0 (by decide +kernel)
/-- Another default -/
theorem writeln_wrong3 : ¬WritelnL (fun a => writelnW (dflt a (st " "))) := writeln_wrong none w0 (by decide +kernel)
/-- An error of the first write is passed over. -/
theorem writeln_wrong4 : ¬WritelnL (fun a => do let _ ← quiet (call "self.write" [dflt a .none]); let _ ← call "self.write" [st "\n"]; return .none) := writeln_wrong (some (st "a")) (tell [VE]) (by decide +kernel)

/-! ### TextTestResult: the object, the description, the open line -/
abbrev TextArgs := (V × V × V) × Option V
def TextInitL (p : TextArgs → M V) : Prop := Obeys TextInitAAt p
theorem textInit_law : TextInitL textInitA := obeys fun _ _ _ _ => textInitA_iff
theorem textInit_wrong {p} (a w) (d : look ttNs (p a w ab) ≠ look ttNs (textInitA a w ab)) : ¬TextInitL p := not_obeys (At := TextInitAAt) (fun _ _ _ _ => textInitA_iff) ttNs a w ab d
def twoV : TextArgs := ((.obj 1, .bool true, .int 2), some (.int 5))
/-- `verbosity >= 1` -/
theorem textInit_wrong1 : ¬TextInitL (fun a => do let r ← textInitA a; set "self.showAll" (← cmpM ">=" a.1.2.2 (.int 1)); return r) := textInit_wrong ((.obj 1, .none, .int 1), none) (by_ [("get_theme", o 5)]) (by decide +kernel)
/-- Dots from 1 on: with -v there would be both. -/
theorem textInit_wrong2 : ¬TextInitL (fun a => do let r ← textInitA a; set "self.dots" (← cmpM ">" a.1.2.2 (.int 0)); return r) := textInit_wrong twoV (by_ [("get_theme", o 5)]) (by decide +kernel)
/-- The durations are dropped. -/
theorem textInit_wrong3 : ¬TextInitL (fun a => textInitA (a.1, none)) := textInit_wrong twoV (by_ [("get_theme", o 5)]) (by decide +kernel)
/-- The theme is that of sys.stdout. -/
theorem textInit_wrong4 : ¬TextInitL (fun a => altered (renamed "get_theme" fun c => { c with kw := [] }) (textInitA a)) := textInit_wrong twoV (by_ [("get_theme", o 5)]) (by decide +kernel)
/-- The line is open at the start. -/
theorem textInit_wrong5 : ¬TextInitL (fun a => clAfter (textInitA a) [("self._newline", .bool false)]) := textInit_wrong twoV (by_ [("get_theme", o 5)]) (by decide +kernel)
def DescriptionL (p : T × V → M V) : Prop := Obeys (fun a => GetDescriptionAt a.1 a.2) p
theorem description_law : DescriptionL fun a => getDescription a.1 a.2 := obeys fun _ _ _ _ => getDescription_iff
theorem description_wrong {p} (w s) (d : look ttNs (p (C1, .obj 1) w s) ≠ look ttNs (getDescription C1 (.obj 1) w s)) : ¬DescriptionL p := not_obeys (f := fun a : T × V => getDescription a.1 a.2) (fun _ _ _ _ => getDescription_iff) ttNs _ w s d
def docW (d : V) : World := rnW [] [("()", .ok d), ("str", .ok (st "t"))]
/-- The first line alone -/
theorem description_wrong1 : ¬DescriptionL (fun a => do let d ← getDescription a.1 a.2; if d = st "t\ndoc" then return st "doc" else return d) := description_wrong (docW (st "doc")) (ttS true true) (by decide +kernel)
/-- `descriptions` is not looked at. -/
theorem description_wrong2 : ¬DescriptionL (fun a => do let d ← meth a.2 "shortDescription"; if (← truthM d) = true then joinedDesc (← strM a.2) d else return .str (← strM a.2)) := description_wrong (docW (st "doc")) (ttS true true [("self.descriptions", .bool false)]) (by decide +kernel)
/-- An empty description gives an empty line. -/
theorem description_wrong3 : ¬DescriptionL (fun a => do let d ← meth a.2 "shortDescription"; if (← truthM (← sf a.1 "descriptions")) = true then do if d = .none then return .str (← strM a.2) else joinedDesc (← strM a.2) d else return .str (← strM a.2)) := description_wrong (docW (st "")) (ttS true true) (by decide +kernel)
/-- A description that is no text is made one. -/
theorem description_wrong4 : ¬DescriptionL (fun a => do let r ← tryE (getDescription a.1 a.2) ["TypeError"]; match r with | .inr v => return v | .inl _ => return st "t\n5") := description_wrong (docW (.int 5)) (ttS true true) (by decide +kernel)
def StartTestTL (p : T × V → M V) : Prop := Obeys (fun a => StartTestTAt a.1 a.2) p
theorem startTestT_law : StartTestTL fun a => startTestT a.1 a.2 := obeys fun _ _ _ _ => startTestT_iff
theorem startTestT_wrong {p} (w s) (d : look ttNs (p (C1, .obj 1) w s) ≠ look ttNs (startTestT C1 (.obj 1) w s)) : ¬StartTestTL p := not_obeys (f := fun a : T × V => startTestT a.1 a.2) (fun _ _ _ _ => startTestT_iff) ttNs _ w s d
/-- The parent does not count the test. -/
theorem startTestT_wrong1 : ¬StartTestTL (fun a => do if (← truthM (← sf a.1 "showAll")) = true then do opened a.1 a.2; sayW a.1 "flush" []; set "self._newline" (.bool false); return .none else return .none) := startTestT_wrong w0 (ttS false true) (by decide +kernel)
/-- The line is not marked as open. -/
theorem startTestT_wrong2 : ¬StartTestTL (fun a => clAfter (startTestT a.1 a.2) [("self._newline", .bool true)]) := startTestT_wrong (rnW []) (ttS true false) (by decide +kernel)
/-- The description is made before `write` is looked up. -/
theorem startTestT_wrong3 : ¬StartTestTL (fun a => do let _ ← call "super().startTest" [a.2]; if (← truthM (← sf a.1 "showAll")) = true then do let d ← call "self.getDescription" [a.2]; sayW a.1 "write" [d]; sayW a.1 "write" [st " ... "]; sayW a.1 "flush" []; set "self._newline" (.bool false); return .none else return .none) :=
  startTestT_wrong (rnW []) (ttS true false) (by decide +kernel)
/-- `writeln` for the last `write` -/
theorem startTestT_wrong4 : ¬StartTestTL (fun a => do let _ ← call "super().startTest" [a.2]; if (← truthM (← sf a.1 "showAll")) = true then do let f ← streamF a.1 "write"; doV f [← call "self.getDescription" [a.2]]; sayW a.1 "writeln" [st " ... "]; sayW a.1 "flush" []; set "self._newline" (.bool false); return .none else return .none) :=
  startTestT_wrong (rnW []) (ttS true false) (by decide +kernel)
def WriteStatusL (p : T × V × V → M V) : Prop := Obeys (fun a => WriteStatusAt a.1 a.2.1 a.2.2) p
theorem writeStatus_law : WriteStatusL fun a => writeStatus a.1 a.2.1 a.2.2 := obeys fun _ _ _ _ => writeStatus_iff
theorem writeStatus_wrong {p} (w s) (d : look ttNs (p (C1, .obj 1, st "ok") w s) ≠ look ttNs (writeStatus C1 (.obj 1) (st "ok") w s)) : ¬WriteStatusL p := not_obeys (f := fun a : T × V × V => writeStatus a.1 a.2.1 a.2.2) (fun _ _ _ _ => writeStatus_iff) ttNs _ w s d
def subW (b : Bool) : World := rnW [] [("isinstance", .ok (.bool b))]
/-- A subtest behind an open line does not end this line. -/
theorem writeStatus_wrong1 : ¬WriteStatusL (fun a => do let sub ← call "isinstance" [a.2.1, cls "_SubTest"]; if (← eitherM sub (sf a.1 "_newline")) = true then newLine a.1 sub a.2.1 a.2.2 else closeLine a.1 a.2.2) := writeStatus_wrong (subW true) (ttS true false) (by decide +kernel)
/-- The line is still open afterwards. -/
theorem writeStatus_wrong2 : ¬WriteStatusL (fun a => clAfter (writeStatus a.1 a.2.1 a.2.2) [("self._newline", .bool false)]) := writeStatus_wrong (subW false) (ttS true false) (by decide +kernel)
/-- A test whose line was ended meanwhile gets no name again. -/
theorem writeStatus_wrong3 : ¬WriteStatusL (fun a => do let sub ← call "isinstance" [a.2.1, cls "_SubTest"]; if (← truthM sub) = true then writeStatus a.1 a.2.1 a.2.2 else closeLine a.1 a.2.2) := writeStatus_wrong (subW false) (ttS true false [("self._newline", .bool true)]) (by decide +kernel)
/-- The subtest is not indented. -/
theorem writeStatus_wrong4 : ¬WriteStatusL (fun a => do let sub ← call "isinstance" [a.2.1, cls "_SubTest"]; if (← truthM sub) = true then do sayW a.1 "writeln" []; newLine a.1 (.bool false) a.2.1 a.2.2 else closeLine a.1 a.2.2) := writeStatus_wrong (subW true) (ttS true false) (by decide +kernel)

/-! ### What came out of a test -/
abbrev SubArgsT := T × V × V × V
def AddSubTestTL (p : SubArgsT → M V) : Prop := Obeys (fun a => AddSubTestTAt a.1 a.2.1 a.2.2.1 a.2.2.2) p
theorem addSubTestT_law : AddSubTestTL fun a => addSubTestT a.1 a.2.1 a.2.2.1 a.2.2.2 := obeys fun _ _ _ _ => addSubTestT_iff
theorem addSubTestT_wrong {p} (e w s) (d : look ttNs (p (C1, .obj 1, .obj 2, e) w s) ≠ look ttNs (addSubTestT C1 (.obj 1) (.obj 2) e w s)) : ¬AddSubTestTL p := not_obeys (f := fun a : SubArgsT => addSubTestT a.1 a.2.1 a.2.2.1 a.2.2.2) (fun _ _ _ _ => addSubTestT_iff) ttNs _ w s d
def errV : V := V.list [.obj 7, .obj 8, .obj 9]
def subFailW (b : Bool) : World := rnW [] [("issubclass", .ok (.bool b))]
/-- The class of failures of the test, not of the subtest -/
theorem addSubTestT_wrong1 : ¬AddSubTestTL (fun a => do let _ ← readP a.2.1 "failureException"; addSubTestT a.1 a.2.1 a.2.2.1 a.2.2.2) := addSubTestT_wrong errV (subFailW true) (ttS true false) (by decide +kernel)
/-- An error is told as a failure. -/
theorem addSubTestT_wrong2 : ¬AddSubTestTL (fun a => if a.2.2.2 = .none then addSubTestT a.1 a.2.1 a.2.2.1 a.2.2.2 else do let t ← sf a.1 "_theme"; toldBy a.1 (do let _ ← isFailure a.2.2.1 a.2.2.2; status a.2.2.1 "fail" "FAIL" t) (do let _ ← isFailure a.2.2.1 a.2.2.2; markW a.1 "write" "fail" "F" t); superSub a.2.1 a.2.2.1 a.2.2.2) :=
  addSubTestT_wrong errV (subFailW false) (ttS false true) (by decide +kernel)
/-- The parent is asked first, as in the other methods. -/
theorem addSubTestT_wrong3 : ¬AddSubTestTL (fun a => do let _ ← superSub a.2.1 a.2.2.1 a.2.2.2; if a.2.2.2 = .none then return .none else do let t ← sf a.1 "_theme"; toldBy a.1 (do if (← isFailure a.2.2.1 a.2.2.2) = true then status a.2.2.1 "fail" "FAIL" t else status a.2.2.1 "fail" "ERROR" t) (return ()); return .none) :=
  addSubTestT_wrong errV (subFailW true) (ttS true false) (by decide +kernel)
/-- A subtest that is a success is told too. -/
theorem addSubTestT_wrong4 : ¬AddSubTestTL (fun a => if a.2.2.2 = .none then do let t ← sf a.1 "_theme"; toldBy a.1 (status a.2.2.1 "passed" "ok" t) (markW a.1 "write" "passed" "." t); superSub a.2.1 a.2.2.1 a.2.2.2 else addSubTestT a.1 a.2.1 a.2.2.1 a.2.2.2) := addSubTestT_wrong .none (rnW []) (ttS false true) (by decide +kernel)
/-- The parent is not told of a success. -/
theorem addSubTestT_wrong5 : ¬AddSubTestTL (fun a => if a.2.2.2 = .none then return .none else addSubTestT a.1 a.2.1 a.2.2.1 a.2.2.2) := addSubTestT_wrong .none (rnW []) (ttS false true) (by decide +kernel)
/-- The status of a test, with the parts that a person could write differently -/
def addLike (sup : String) (args : V × V → List V) (long short : T → V → V → M Unit) (a : T × V × V) : M V := do let _ ← call ("super()." ++ sup) (args a.2); let t ← sf a.1 "_theme"; toldBy a.1 (long a.1 a.2.1 t) (short a.1 a.2.1 t); return .none
def AddSuccessTL (p : T × V → M V) : Prop := Obeys (fun a => AddSuccessTAt a.1 a.2) p
theorem addSuccessT_law : AddSuccessTL fun a => addSuccessT a.1 a.2 := obeys fun _ _ _ _ => addSuccessT_iff
theorem addSuccessT_wrong {p} (s) (d : look ttNs (p (C1, .obj 1) (rnW []) s) ≠ look ttNs (addSuccessT C1 (.obj 1) (rnW []) s)) : ¬AddSuccessTL p := not_obeys (f := fun a : T × V => addSuccessT a.1 a.2) (fun _ _ _ _ => addSuccessT_iff) ttNs _ _ s d
theorem addSuccessT_wrong1 : ¬AddSuccessTL (fun a => addLike "addSuccess" (fun x => [x.1]) (fun _ u => status u "passed" "OK") (fun c _ => markW c "write" "passed" ".") (a.1, a.2, .none)) := addSuccessT_wrong (ttS true false) (by decide +kernel)
theorem addSuccessT_wrong2 : ¬AddSuccessTL (fun a => addLike "addSuccess" (fun x => [x.1]) (fun _ u => status u "passed" "ok") (fun c _ => markW c "writeln" "passed" ".") (a.1, a.2, .none)) := addSuccessT_wrong (ttS false true) (by decide +kernel)
/-- With neither of the two there is a dot all the same. -/
theorem addSuccessT_wrong3 : ¬AddSuccessTL (fun a => do let _ ← call "super().addSuccess" [a.2]; let t ← sf a.1 "_theme"; (if (← truthM (← sf a.1 "showAll")) = true then status a.2 "passed" "ok" t else markW a.1 "write" "passed" "." t : M Unit); return .none) := addSuccessT_wrong (ttS false false) (by decide +kernel)
def AddErrorTL (p : T × V × V → M V) : Prop := Obeys (fun a => AddErrorTAt a.1 a.2.1 a.2.2) p
theorem addErrorT_law : AddErrorTL fun a => addErrorT a.1 a.2.1 a.2.2 := obeys fun _ _ _ _ => addErrorT_iff
theorem addErrorT_wrong {p} (s) (d : look ttNs (p (C1, .obj 1, .obj 2) (rnW []) s) ≠ look ttNs (addErrorT C1 (.obj 1) (.obj 2) (rnW []) s)) : ¬AddErrorTL p := not_obeys (f := fun a : T × V × V => addErrorT a.1 a.2.1 a.2.2) (fun _ _ _ _ => addErrorT_iff) ttNs _ _ s d
theorem addErrorT_wrong1 : ¬AddErrorTL (addLike "addError" (fun x => [x.1, x.2]) (fun _ u => status u "fail" "ERROR") fun c _ => markW c "write" "fail" "F") := addErrorT_wrong (ttS false true) (by decide +kernel)
theorem addErrorT_wrong2 : ¬AddErrorTL (addLike "addError" (fun x => [x.1, x.2]) (fun _ u => status u "fail_info" "ERROR") fun c _ => markW c "write" "fail" "E") := addErrorT_wrong (ttS true false) (by decide +kernel)
/-- The parent does not get the error. -/
theorem addErrorT_wrong3 : ¬AddErrorTL (addLike "addError" (fun x => [x.1]) (fun _ u => status u "fail" "ERROR") fun c _ => markW c "write" "fail" "E") := addErrorT_wrong (ttS false false) (by decide +kernel)
def AddFailureTL (p : T × V × V → M V) : Prop := Obeys (fun a => AddFailureTAt a.1 a.2.1 a.2.2) p
theorem addFailureT_law : AddFailureTL fun a => addFailureT a.1 a.2.1 a.2.2 := obeys fun _ _ _ _ => addFailureT_iff
theorem addFailureT_wrong {p} (s) (d : look ttNs (p (C1, .obj 1, .obj 2) (rnW []) s) ≠ look ttNs (addFailureT C1 (.obj 1) (.obj 2) (rnW []) s)) : ¬AddFailureTL p := not_obeys (f := fun a : T × V × V => addFailureT a.1 a.2.1 a.2.2) (fun _ _ _ _ => addFailureT_iff) ttNs _ _ s d
theorem addFailureT_wrong1 : ¬AddFailureTL (fun a => addErrorT a.1 a.2.1 a.2.2) := addFailureT_wrong (ttS false true) (by decide +kernel)
theorem addFailureT_wrong2 : ¬AddFailureTL (addLike "addFailure" (fun x => [x.1, x.2]) (fun _ u => status u "fail" "FAILED") fun c _ => markW c "write" "fail" "F") := addFailureT_wrong (ttS true false) (by decide +kernel)
/-- Both the status and the letter -/
theorem addFailureT_wrong3 : ¬AddFailureTL (fun a => do let _ ← call "super().addFailure" [a.2.1, a.2.2]; let t ← sf a.1 "_theme"; (if (← truthM (← sf a.1 "showAll")) = true then status a.2.1 "fail" "FAIL" t else return () : M Unit); (if (← truthM (← sf a.1 "dots")) = true then markW a.1 "write" "fail" "F" t else return () : M Unit); return .none) := addFailureT_wrong (ttS true true) (by decide +kernel)
def AddSkipTL (p : T × V × V → M V) : Prop := Obeys (fun a => AddSkipTAt a.1 a.2.1 a.2.2) p
theorem addSkipT_law : AddSkipTL fun a => addSkipT a.1 a.2.1 a.2.2 := obeys fun _ _ _ _ => addSkipT_iff
theorem addSkipT_wrong {p} (s) (d : look ttNs (p (C1, .obj 1, st "why") (rnW []) s) ≠ look ttNs (addSkipT C1 (.obj 1) (st "why") (rnW []) s)) : ¬AddSkipTL p := not_obeys (f := fun a : T × V × V => addSkipT a.1 a.2.1 a.2.2) (fun _ _ _ _ => addSkipT_iff) ttNs _ _ s d
/-- The reason as it is, without quotes -/
theorem addSkipT_wrong1 : ¬AddSkipTL (fun a => addLike "addSkip" (fun x => [x.1, x.2]) (fun _ u t => do let x ← paint t "warn" (cs "skipped"); let r ← strM a.2.2; let _ ← call "self._write_status" [u, .str (x ++ (cs " " ++ r))]) (fun c _ => markW c "write" "warn" "s") a) := addSkipT_wrong (ttS true false) (by decide +kernel)
/-- The reason is not told. -/
theorem addSkipT_wrong2 : ¬AddSkipTL (addLike "addSkip" (fun x => [x.1, x.2]) (fun _ u => status u "warn" "skipped") fun c _ => markW c "write" "warn" "s") := addSkipT_wrong (ttS true false) (by decide +kernel)
theorem addSkipT_wrong3 : ¬AddSkipTL (fun a => addLike "addSkip" (fun x => [x.1, x.2]) (fun _ u t => skipped u a.2.2 t) (fun c _ => markW c "write" "warn" "S") a) := addSkipT_wrong (ttS false true) (by decide +kernel)
def AddExpectedTL (p : T × V × V → M V) : Prop := Obeys (fun a => AddExpectedTAt a.1 a.2.1 a.2.2) p
theorem addExpectedT_law : AddExpectedTL fun a => addExpectedT a.1 a.2.1 a.2.2 := obeys fun _ _ _ _ => addExpectedT_iff
theorem addExpectedT_wrong {p} (s) (d : look ttNs (p (C1, .obj 1, .obj 2) (rnW []) s) ≠ look ttNs (addExpectedT C1 (.obj 1) (.obj 2) (rnW []) s)) : ¬AddExpectedTL p := not_obeys (f := fun a : T × V × V => addExpectedT a.1 a.2.1 a.2.2) (fun _ _ _ _ => addExpectedT_iff) ttNs _ _ s d
/-- Through _write_status, as the others: the line would be closed. -/
theorem addExpectedT_wrong1 : ¬AddExpectedTL (addLike "addExpectedFailure" (fun x => [x.1, x.2]) (fun _ u => status u "warn" "expected failure") fun c _ => markW c "write" "warn" "x") := addExpectedT_wrong (ttS true false) (by decide +kernel)
theorem addExpectedT_wrong2 : ¬AddExpectedTL (addLike "addExpectedFailure" (fun x => [x.1, x.2]) (fun c _ => markW c "writeln" "warn" "expected failure") fun c _ => markW c "write" "warn" "X") := addExpectedT_wrong (ttS false true) (by decide +kernel)
/-- Without flush -/
theorem addExpectedT_wrong3 : ¬AddExpectedTL (addLike "addExpectedFailure" (fun x => [x.1, x.2]) (fun c _ => markW c "writeln" "warn" "expected failure") fun c _ t => do let f ← streamF c "write"; doV f [.str (← paint t "warn" (cs "x"))]) := addExpectedT_wrong (ttS false true) (by decide +kernel)
def AddUnexpectedTL (p : T × V → M V) : Prop := Obeys (fun a => AddUnexpectedTAt a.1 a.2) p
theorem addUnexpectedT_law : AddUnexpectedTL fun a => addUnexpectedT a.1 a.2 := obeys fun _ _ _ _ => addUnexpectedT_iff
theorem addUnexpectedT_wrong {p} (s) (d : look ttNs (p (C1, .obj 1) (rnW []) s) ≠ look ttNs (addUnexpectedT C1 (.obj 1) (rnW []) s)) : ¬AddUnexpectedTL p := not_obeys (f := fun a : T × V => addUnexpectedT a.1 a.2) (fun _ _ _ _ => addUnexpectedT_iff) ttNs _ _ s d
/-- In the colour of a warning, as an expected failure -/
theorem addUnexpectedT_wrong1 : ¬AddUnexpectedTL (fun a => addLike "addUnexpectedSuccess" (fun x => [x.1]) (fun c _ => markW c "writeln" "warn" "unexpected success") (fun c _ => markW c "write" "fail" "u") (a.1, a.2, .none)) := addUnexpectedT_wrong (ttS true false) (by decide +kernel)
theorem addUnexpectedT_wrong2 : ¬AddUnexpectedTL (fun a => addLike "addUnexpectedSuccess" (fun x => [x.1]) (fun c _ => markW c "writeln" "fail" "unexpected success") (fun c _ => markW c "write" "fail" "U") (a.1, a.2, .none)) := addUnexpectedT_wrong (ttS false true) (by decide +kernel)
theorem addUnexpectedT_wrong3 : ¬AddUnexpectedTL (fun a => addLike "addSuccess" (fun x => [x.1]) (fun c _ => markW c "writeln" "fail" "unexpected success") (fun c _ => markW c "write" "fail" "u") (a.1, a.2, .none)) := addUnexpectedT_wrong (ttS false false) (by decide +kernel)

/-! ### The errors at the end -/
def PrintErrorsTL (p : T → Nat → World → S → Option (R V)) : Prop := ∀ c, LoopFrom (PrintErrorsTAt c) (.start, .none) (p c)
theorem printErrorsT_law : PrintErrorsTL fun c n => loopM (printErrorsT c) n (.start, .none) := fun _ => loop_from printErrorsT_iff _
theorem printErrorsT_wrong {p} (s) (w := rnW []) (d : (seen ttNs (p C1 9 w s)).isSome = true ∧ (seen ttNs (loopM (printErrorsT C1) 9 (.start, .none) w s)).isSome = true ∧ seen ttNs (p C1 9 w s) ≠ seen ttNs (loopM (printErrorsT C1) 9 (.start, .none) w s)) : ¬PrintErrorsTL p :=
  fun L => loop_wrong (p := fun n _ => p C1 n) printErrorsT_iff ttNs 9 (.start, .none) w s d (L C1)
/-- It as one program, for up to seven unexpected successes -/
def errorsRun (c : T) : M V := nine (printErrorsT c) .none
/-- The empty line is written in every case. -/
theorem printErrorsT_wrong1 : ¬PrintErrorsTL (fun c => always (do let d ← sf c "dots"; set "self.dots" (.bool true); let r ← errorsRun c; set "self.dots" d; return r)) := printErrorsT_wrong (ttS false false) (d := by decide +kernel)
/-- The failures are told under ERROR. -/
theorem printErrorsT_wrong2 : ¬PrintErrorsTL (fun c => always (do let a ← sf c "errors"; let b ← sf c "failures"; puts [(cs "self.errors", b), (cs "self.failures", a)]; let r ← errorsRun c; puts [(cs "self.errors", a), (cs "self.failures", b)]; return r)) := printErrorsT_wrong (ttS false false) (d := by decide +kernel)
/-- The unexpected successes are not told. -/
theorem printErrorsT_wrong3 : ¬PrintErrorsTL (fun c => always (do let u ← sf c "unexpectedSuccesses"; set "self.unexpectedSuccesses" .nil; let r ← errorsRun c; set "self.unexpectedSuccesses" u; return r)) := printErrorsT_wrong (ttS false false) (d := by decide +kernel)
/-- An object without unexpectedSuccesses is an error. -/
theorem printErrorsT_wrong4 : ¬PrintErrorsTL (fun c => always (do let r ← errorsRun c; let _ ← sf c "unexpectedSuccesses"; return r)) := printErrorsT_wrong (have_ [("self.stream", .obj 50), ("self.showAll", .bool false), ("self.dots", .bool false), ("self._theme", .obj 60), ("self.errors", .obj 61), ("self.failures", .obj 62)]) (d := by decide +kernel)
/-- `for test in list(unexpectedSuccesses)`: when the iterator raises, no test is told. -/
theorem printErrorsT_wrong5 : ¬PrintErrorsTL (fun c n => loopM (atOnce (printErrorsT c)) n (.start, .none)) := printErrorsT_wrong (ttS false false [("self.unexpectedSuccesses", .obj 9)]) (onceW (rnW [] [("bool", yes)])) (d := by decide +kernel)
abbrev ListArgs := T × V × V
def PrintErrorListL (p : ListArgs → Nat → World → S → Option (R V)) : Prop := ∀ a, LoopFrom (PrintErrorListAt a.1 a.2.1 a.2.2) (.start, .none) (p a)
theorem printErrorList_law : PrintErrorListL fun a n => loopM (printErrorList a.1 a.2.1 a.2.2) n (.start, .none) := fun _ => loop_from printErrorList_iff _
theorem printErrorList_wrong {p} (l s) (w := rnW []) (d : (seen ttNs (p (C1, st "ERROR", l) 9 w s)).isSome = true ∧ (seen ttNs (loopM (printErrorList C1 (st "ERROR") l) 9 (.start, .none) w s)).isSome = true ∧ seen ttNs (p (C1, st "ERROR", l) 9 w s) ≠ seen ttNs (loopM (printErrorList C1 (st "ERROR") l) 9 (.start, .none) w s)) :
    ¬PrintErrorListL p := fun L => loop_wrong (p := fun n _ => p (C1, st "ERROR", l) n) printErrorList_iff ttNs 9 (.start, .none) w s d (L _)
def oneErr (e : V) : V := V.list [V.list [.obj 1, e]]
def listRun (a : ListArgs) : M V := nine (printErrorList a.1 a.2.1 a.2.2) .none
/-- One flush at the end -/
theorem printErrorList_wrong1 : ¬PrintErrorListL (fun a => always (do let r ← listRun a; sayW a.1 "flush" []; return r)) := printErrorList_wrong .nil (ttS true true) (d := by decide +kernel)
/-- `str(err)` for `"%s" % err` -/
theorem printErrorList_wrong2 : ¬PrintErrorListL (fun a n => loopM (turnM (do let t ← sf a.1 "_theme"; opens a.2.2 t) (fun t r => do let (u, e) ← unpackTwo r; errorRow a.1 a.2.1 t (V.list [u, .str (← strM e)]); return t) fun _ => return .none) n (.start, .none)) := printErrorList_wrong (oneErr (V.list [st "a"])) (ttS true true) (d := by decide +kernel)
/-- The two lines are changed for each other. -/
theorem printErrorList_wrong3 : ¬PrintErrorListL (fun a => always (do puts [(cs "self.separator1", sepLine 70 45), (cs "self.separator2", sepLine 70 61)]; listRun a)) := printErrorList_wrong (oneErr (st "a")) (ttS true true) (d := by decide +kernel)
/-- An error that is no pair is passed over. -/
theorem printErrorList_wrong4 : ¬PrintErrorListL (fun a => always (quiet (listRun a) "ValueError")) := printErrorList_wrong (V.list [V.list [.obj 1]]) (ttS true true) (d := by decide +kernel)
/-- 80 characters -/
theorem printErrorList_wrong5 : ¬PrintErrorListL (fun a => always (do (if (← attr (cs "self.separator1")) = none then set "self.separator1" (sepLine 80 61) else return () : M Unit); listRun a)) := printErrorList_wrong (oneErr (st "a")) (ttS true true) (d := by decide +kernel)
/-- `for test, err in list(errors)`: when the iterator raises, no error is told. -/
theorem printErrorList_wrong6 : ¬PrintErrorListL (fun a n => loopM (atOnce (printErrorList a.1 a.2.1 a.2.2)) n (.start, .none)) := printErrorList_wrong (.obj 9) (ttS true true) (let w := rnW []; ⟨fun c s => if c.fn = cs "iter" then (o 5, s.attrs) else if c.fn = cs "next" then (if s.log.any (fun c => c.fn = cs "next") then .error RT else .ok (V.list [.obj 1, st "a"]), s.attrs) else w.run c s, w.lines⟩) (d := by decide +kernel)
/-- `"%s" % (err,)`: an err of a subclass of tuple is shown as a whole. -/
theorem printErrorList_wrong7 : ¬PrintErrorListL (fun a => always (asWhole (listRun a))) := printErrorList_wrong (oneErr (.obj 7)) (ttS true true [("%7", V.list [st "q"])]) (rnW [] [("str", .ok (st "x"))]) (d := by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Ut
