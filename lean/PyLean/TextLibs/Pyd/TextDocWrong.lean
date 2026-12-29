import PyLean.TextLibs.Pyd.TextClass
import PyLean.TextLibs.Pyd.HtmlWrong

/-! Wrong functions for the laws of TextDoc.lean, TextModule.lean and TextClass.lean, and the statements of the entries -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- The keyword arguments of a call are left out. -/
def noKw (n : String) (m : M V) : M V := altered (renamed n fun c => { c with kw := [] }) m
theorem textReprInit_here : HtmlReprInitLaw textReprInit := fun _ _ => textReprInit_iff.2 rfl
theorem textReprInit_wrong {p} (w s) (d : look ["self.maxlist", "self.maxtuple", "self.maxdict", "self.maxstring", "self.maxother"] (p w s) ≠ look ["self.maxlist", "self.maxtuple", "self.maxdict", "self.maxstring", "self.maxother"] (textReprInit w s)) : ¬HtmlReprInitLaw p := fun L => off _ (textReprInit_iff.1 (L w s)) d
/-- Texts may have 30 characters, as in Repr. -/
theorem textReprInit_wrong1 : ¬HtmlReprInitLaw (clAfter textReprInit [("self.maxstring", .int 30)]) := textReprInit_wrong w0 ab (by decide +kernel)
/-- The __init__ of Repr is not called. -/
theorem textReprInit_wrong2 : ¬HtmlReprInitLaw (do puts [(cs "self.maxlist", .int 20), (cs "self.maxtuple", .int 20), (cs "self.maxdict", .int 10), (cs "self.maxstring", .int 100), (cs "self.maxother", .int 100)]; return .none) := textReprInit_wrong w0 ab (by decide +kernel)
/-- Its exception is not passed on. -/
theorem textReprInit_wrong3 : ¬HtmlReprInitLaw (swallowed textReprInit) := textReprInit_wrong (tell [KE]) ab (by decide +kernel)
def TextRepr1Law (p : V → V → M V) : Prop := ∀ (x : V) (l : V) w s, TextRepr1At x l w s (p x l w s)
theorem textRepr1_here : TextRepr1Law textRepr1 := fun x l _ _ => textRepr1_iff.2 rfl
theorem textRepr1_wrong {p} (x : V) (l : V) (w s) (d : look [] (p x l w s) ≠ look [] (textRepr1 x l w s)) : ¬TextRepr1Law p := fun L => off [] (textRepr1_iff.1 (L x l w s)) d
/-- The name of the type is not split. -/
theorem textRepr1_wrong1 : ¬TextRepr1Law (fun x l => do if (← call "hasattr" [← call "type" [x], st "__name__"]).truth = true then call "hasattr" [me, .str (cs "repr_" ++ (← strM (← readP (← call "type" [x]) "__name__")))] else shortText "self.maxother" x) := textRepr1_wrong (.obj 1) (.int 6) (tell [o 2, yes, o 2, tx "a b"]) lim (by decide +kernel)
/-- The level is not given. -/
theorem textRepr1_wrong2 : ¬TextRepr1Law (fun x l => shorter "call" (textRepr1 x l)) := textRepr1_wrong (.obj 1) (.int 6) (tell [o 2, yes, o 2, tx "a", yes, o 3]) lim (by decide +kernel)
/-- The text is escaped. -/
theorem textRepr1_wrong3 : ¬TextRepr1Law (fun x l => repr1 x l) := textRepr1_wrong (.obj 1) (.int 6) (tell [o 2, yes, o 2, tx "a", no, tx "<a>", tx "e"]) lim (by decide +kernel)
/-- maxstring is the limit. -/
theorem textRepr1_wrong4 : ¬TextRepr1Law (fun x _ => do let _ ← call "type" [x]; let _ ← call "hasattr" [.obj 2, st "__name__"]; shortText "self.maxstring" x) := textRepr1_wrong (.obj 1) (.int 6) (tell [o 2, no, tx "abcdefgh"]) (have_ [("self.maxstring", .int 5), ("self.maxother", .int 6)]) (by decide +kernel)
def TextReprStringLaw (p : V → M V) : Prop := ∀ (x : V) w s, TextReprStringAt x s (p x w s)
theorem textReprString_here : TextReprStringLaw textReprString := fun x _ _ => textReprString_iff.2 rfl
theorem textReprString_wrong {p} (x : V) (w s) (d : look [] (p x w s) ≠ look [] (textReprString x w s)) : ¬TextReprStringLaw p := fun L => off [] (textReprString_iff.1 (L x w s)) d
/-- There are no raw strings. -/
theorem textReprString_wrong1 : ¬TextReprStringLaw (fun x => do let t ← text (← cram x (← getA (cs "self.maxstring") "TextRepr")); return .str (UnicodeObj.unicodeRepr t)) := textReprString_wrong (st "a\\b") w0 lim (by decide +kernel)
/-- The text is not cut. -/
theorem textReprString_wrong2 : ¬TextReprStringLaw (fun x => do return .str (UnicodeObj.unicodeRepr (← text x))) := textReprString_wrong (st "abcdef") w0 (have_ [("self.maxstring", .int 5)]) (by decide +kernel)
/-- None is written as None. -/
theorem textReprString_wrong3 : ¬TextReprStringLaw (fun x => do return .str (← reprM x)) := textReprString_wrong .none w0 lim (by decide +kernel)
def TextReprInstanceLaw (p : V → M V) : Prop := ∀ (x : V) w s, TextReprInstanceAt x w s (p x w s)
theorem textReprInstance_here : TextReprInstanceLaw textReprInstance := fun x _ _ => textReprInstance_iff.2 rfl
theorem textReprInstance_wrong {p} (x : V) (w s) (d : look [] (p x w s) ≠ look [] (textReprInstance x w s)) : ¬TextReprInstanceLaw p := fun L => off [] (textReprInstance_iff.1 (L x w s)) d
/-- An exception of the repr goes on. -/
theorem textReprInstance_wrong1 : ¬TextReprInstanceLaw (fun x => shortText "self.maxstring" x) := textReprInstance_wrong (.obj 1) (tell [KE, o 2, tx "A"]) lim (by decide +kernel)
/-- Only an Exception is caught. -/
theorem textReprInstance_wrong2 : ¬TextReprInstanceLaw (fun x => tryX (shortText "self.maxstring" x) ["Exception"] fun _ => do pct "<" (← classOf x) " instance>") := textReprInstance_wrong (.obj 1) (tell [.error KI, o 2, tx "A"]) lim (by decide +kernel)
/-- The text is escaped. -/
theorem textReprInstance_wrong3 : ¬TextReprInstanceLaw (fun x => reprInstance x) := textReprInstance_wrong (.obj 1) (tell [KE, o 2, tx "A", tx "e"]) lim (by decide +kernel)
/-- maxother is the limit. -/
theorem textReprInstance_wrong4 : ¬TextReprInstanceLaw (fun x => tryX (shortText "self.maxother" x) ["BaseException"] fun _ => do pct "<" (← classOf x) " instance>") := textReprInstance_wrong (.obj 1) (tell [tx "abcdefgh"]) (have_ [("self.maxstring", .int 5), ("self.maxother", .int 6)]) (by decide +kernel)
def BoldLaw (p : V → M V) : Prop := ∀ t w s, BoldAt t s (p t w s)
theorem bold_here : BoldLaw bold := fun _ _ _ => bold_iff.2 rfl
theorem bold_wrong {p} (t) (d : look [] (p t w0 ab) ≠ look [] (bold t w0 ab)) : ¬BoldLaw p := fun L => off [] (bold_iff.1 (L t w0 ab)) d
/-- The text stays, as in _PlainTextDoc. -/
theorem bold_wrong1 : ¬BoldLaw plainBold := bold_wrong (st "a") (by decide +kernel)
/-- There is no backspace. -/
theorem bold_wrong2 : ¬BoldLaw (fun t => do return .str ((← text t).flatMap fun c => [c, c])) := bold_wrong (st "a") (by decide +kernel)
/-- Another control character stands between. -/
theorem bold_wrong3 : ¬BoldLaw (fun t => do return .str ((← text t).flatMap fun c => [c, 7, c])) := bold_wrong (st "a") (by decide +kernel)
/-- None is no error. -/
theorem bold_wrong4 : ¬BoldLaw (fun t => swallowed (bold t)) := bold_wrong .none (by decide +kernel)
/-- The body is constant: the argument comes back as it is, whatever it is, nothing is asked, and nothing changes. -/
def PlainBoldLaw (p : V → M V) : Prop := ∀ t w s, p t w s = (.ok t, s)
theorem plainBold_here : PlainBoldLaw plainBold := fun _ _ _ => rfl
/-- The text is in bold. -/
theorem plainBold_wrong1 : ¬PlainBoldLaw bold := fun L => off [] (L (st "a") w0 ab) (by decide +kernel)
/-- The answer is a text. -/
theorem plainBold_wrong2 : ¬PlainBoldLaw (fun t => do return .str (← strM t)) := fun L => off [] (L .none w0 ab) (by decide +kernel)
/-- None is an error. -/
theorem plainBold_wrong3 : ¬PlainBoldLaw (fun t => do return .str (← text t)) := fun L => off [] (L .none w0 ab) (by decide +kernel)
def dfltT (a : Option V) : T := match dflt a (st "    ") with | .str t => t | _ => []
def IndentLaw (p : V → Option V → M V) : Prop := ∀ t a b w s, Arg a (.str (cs "    ")) b → IndentAt t b s (p t a w s)
theorem indent_here : IndentLaw indentA := fun _ _ _ _ _ h => by rw [arg_iff.1 h]; exact indent_iff.2 rfl
theorem indent_wrong {p} (t a) (d : look [] (p t a w0 ab) ≠ look [] (indentA t a w0 ab)) : ¬IndentLaw p := fun L => off [] (indent_iff.1 (L t a _ w0 ab (arg_iff.2 rfl))) d
/-- The default prefix is two blanks. -/
theorem indent_wrong1 : ¬IndentLaw (fun t a => indentA t (some (dflt a (st "  ")))) := indent_wrong (st "a") none (by decide +kernel)
/-- The prefix is left out. -/
theorem indent_wrong2 : ¬IndentLaw (fun t _ => indentA t none) := indent_wrong (st "a") (some (st "| ")) (by decide +kernel)
/-- Blanks at the end of a line stay. -/
theorem indent_wrong3 : ¬IndentLaw (fun t a => do return .str (joinC 10 ((splitC 10 (← text t)).map fun l => dfltT a ++ l))) := indent_wrong (st "a\n\nb") none (by decide +kernel)
/-- An empty text gets the prefix. -/
theorem indent_wrong4 : ¬IndentLaw (fun t a => do return .str (joinC 10 ((splitC 10 (← text t)).map fun l => Pdb.rstrip (dfltT a ++ l)))) := indent_wrong (st "") (some (st "|")) (by decide +kernel)
/-- An empty line stays empty. -/
theorem indent_wrong5 : ¬IndentLaw (fun t a => do return .str (joinC 10 ((splitC 10 (← text t)).map fun l => if l = [] then [] else Pdb.rstrip (dfltT a ++ l)))) := indent_wrong (st "a\n\nb") (some (st "|")) (by decide +kernel)
/-- A number is no error. -/
theorem indent_wrong6 : ¬IndentLaw (fun t a => swallowed (indentA t a)) := indent_wrong (.int 3) none (by decide +kernel)
def TextSectionLaw (p : V → V → M V) : Prop := ∀ (t : V) (c : V) w s, TextSectionAt t c w s (p t c w s)
theorem textSection_here : TextSectionLaw textSection := fun t c _ _ => textSection_iff.2 rfl
theorem textSection_wrong {p} (t : V) (c : V) (w s) (d : look [] (p t c w s) ≠ look [] (textSection t c w s)) : ¬TextSectionLaw p := fun L => off [] (textSection_iff.1 (L t c w s)) d
/-- One line end stands behind the contents. -/
theorem textSection_wrong1 : ¬TextSectionLaw (fun t c => do let r ← text (← textSection t c); return .str r.dropLast) := textSection_wrong (st "a") (st "b") (tell [tx "i ", tx "b"]) ab (by decide +kernel)
/-- Blank lines at the end of the contents stay. -/
theorem textSection_wrong2 : ¬TextSectionLaw (fun t c => do let i ← told "self.indent" [c]; let b ← told "self.bold" [t]; return .str (b ++ (10 :: (i ++ [10, 10])))) := textSection_wrong (st "a") (st "b") (tell [tx "i\n", tx "b"]) ab (by decide +kernel)
/-- The title is not bold. -/
theorem textSection_wrong3 : ¬TextSectionLaw (fun t c => do let i ← told "self.indent" [c]; return .str ((← text t) ++ (10 :: (Pdb.rstrip i ++ [10, 10])))) := textSection_wrong (st "a") (st "b") (tell [tx "i ", tx "b"]) ab (by decide +kernel)
/-- An exception of indent is not passed on. -/
theorem textSection_wrong4 : ¬TextSectionLaw (fun t c => swallowed (textSection t c)) := textSection_wrong (st "a") (st "b") (tell [KE]) ab (by decide +kernel)
def TextTreeLaw (p : V → V → Option V → Option V → M V) : Prop := ∀ t m a q b r w s, Arg a .none b → Arg q (.str []) r → TextTreeAt t m b r w s (p t m a q w s)
theorem textTree_here : TextTreeLaw textTreeA := fun _ _ _ _ _ _ _ _ h1 h2 => by rw [arg_iff.1 h1, arg_iff.1 h2]; exact textTree_iff.2 rfl
theorem textTree_wrong {p} (t a q w) (d : look [] (p t (st "m") a q w ab) ≠ look [] (textTreeA t (st "m") a q w ab)) : ¬TextTreeLaw p := fun L => off [] (textTree_iff.1 (L t _ a q _ _ w ab (arg_iff.2 rfl) (arg_iff.2 rfl))) d
/-- The parent is always shown. -/
theorem textTree_wrong1 : ¬TextTreeLaw (fun t m _ q => textTreeA t m none q) := textTree_wrong (V.list [leaf 1 [.obj 2]]) (some (.obj 2)) none (tell [tx "A", tx "B"]) (by decide +kernel)
/-- The prefix is left out. -/
theorem textTree_wrong2 : ¬TextTreeLaw (fun t m a _ => textTreeA t m a none) := textTree_wrong (V.list [leaf 1 []]) none (some (st "  ")) (tell [tx "A"]) (by decide +kernel)
/-- The default prefix is a blank. -/
theorem textTree_wrong3 : ¬TextTreeLaw (fun t m a q => textTreeA t m a (some (dflt q (st " ")))) := textTree_wrong (V.list [leaf 1 []]) none none (tell [tx "A"]) (by decide +kernel)
/-- The classes below are not moved to the right. -/
theorem textTree_wrong4 : ¬TextTreeLaw (fun t m a q => shorter "self.formattree" (textTreeA t m a q)) := textTree_wrong (V.list [leaf 1 [], V.list [.int 1]]) none none (tell [tx "A", tx "B"]) (by decide +kernel)
/-- A tree that begins with a list is no error. -/
theorem textTree_wrong5 : ¬TextTreeLaw (fun t m a q => swallowed (textTreeA t m a q)) := textTree_wrong (V.list [V.list []]) none none w0 (by decide +kernel)
/-- A StopIteration of classname for a base comes out as it is, and not as a RuntimeError. -/
theorem textTree_wrong6 : ¬TextTreeLaw (fun t m a q => do let l ← listM t; if l = [leaf 1 [.obj 2]] then (do let k ← told "classname" [.obj 1, m]; let b ← told "classname" [.obj 2, m]; return .str (k ++ (cs "(" ++ (b ++ cs ")\n")))) else textTreeA t m a q) :=
  textTree_wrong (V.list [leaf 1 [.obj 2]]) none none (tell [tx "A", .error (builtinX "StopIteration" ["Exception"] [])]) (by decide +kernel)
def TextValueLaw (p : V → M V) : Prop := ∀ (x : V) w s, TextValueAt x w s (p x w s)
theorem textValue_here : TextValueLaw textValue := fun x _ _ => textValue_iff.2 rfl
theorem textValue_wrong {p} (x : V) (w s) (d : look [] (p x w s) ≠ look [] (textValue x w s)) : ¬TextValueLaw p := fun L => off [] (textValue_iff.1 (L x w s)) d
/-- The = is left out. -/
theorem textValue_wrong1 : ¬TextValueLaw (fun x => call "self.repr" [x]) := textValue_wrong (.obj 1) (tell [tx "r"]) ab (by decide +kernel)
/-- The object is written by str. -/
theorem textValue_wrong2 : ¬TextValueLaw (fun x => altered (renamed "self.repr" fun c => { c with fn := cs "str" }) (textValue x)) := textValue_wrong (.obj 1) (tell [tx "r"]) ab (by decide +kernel)
/-- An exception of the repr is not passed on. -/
theorem textValue_wrong3 : ¬TextValueLaw (fun x => swallowed (textValue x)) := textValue_wrong (.obj 1) (tell [KE]) ab (by decide +kernel)
def TextDataLaw (p : V → Option V → Option V → Option V → List V → M V) : Prop := ∀ x a m c l n w s, Arg a .none n → TextDataAt x n w s (p x a m c l w s)
theorem textData_here : TextDataLaw textDataA := fun _ _ _ _ _ _ _ _ h => by rw [arg_iff.1 h]; exact textData_iff.2 rfl
theorem textData_wrong {p} (a w) (d : look [] (p (.obj 1) a (some (.obj 2)) none [] w ab) ≠ look [] (textDataA (.obj 1) a (some (.obj 2)) none [] w ab)) : ¬TextDataLaw p := fun L => off [] (textData_iff.1 (L _ a _ none [] _ w ab (arg_iff.2 rfl))) d
/-- The name is left out. -/
theorem textData_wrong1 : ¬TextDataLaw (fun x _ m c l => textDataA x none m c l) := textData_wrong (some (st "n")) (tell [tx "N", tx "d", tx "D"]) (by decide +kernel)
/-- The documentation is not indented. -/
theorem textData_wrong2 : ¬TextDataLaw (fun x a m c l => altered (renamed "self.indent" fun c => { c with fn := cs "str" }) (textDataA x a m c l)) := textData_wrong none (tell [tx "d", tx "D"]) (by decide +kernel)
/-- An empty documentation gives a line. -/
theorem textData_wrong3 : ¬TextDataLaw (fun x a m c l => do let r ← text (← textDataA x a m c l); return .str (r ++ [10])) := textData_wrong none (tell [tx ""]) (by decide +kernel)
/-- An exception of getdoc is not passed on. -/
theorem textData_wrong4 : ¬TextDataLaw (fun x a m c l => swallowed (textDataA x a m c l)) := textData_wrong none (tell [KE]) (by decide +kernel)
def TextOtherLaw (p : V → Oth (Option V) → List V → M V) : Prop := ∀ x a l n m d w s, Arg a.name .none n → Arg a.maxlen .none m → Arg a.doc .none d → TextOtherAt x n m d w s (p x a l w s)
theorem textOther_here : TextOtherLaw textOtherA := fun _ _ _ _ _ _ _ _ h1 h2 h3 => by rw [arg_iff.1 h1, arg_iff.1 h2, arg_iff.1 h3]; exact textOther_iff.2 rfl
theorem textOther_wrong {p} (a w) (d : look [] (p (.obj 1) a [] w ab) ≠ look [] (textOtherA (.obj 1) a [] w ab)) : ¬TextOtherLaw p := fun L => off [] (textOther_iff.1 (L _ a [] _ _ _ w ab (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl))) d
def oth0 : Oth (Option V) := ⟨none, none, none, none, none⟩
/-- The default maxlen is 5. -/
theorem textOther_wrong1 : ¬TextOtherLaw (fun x a l => textOtherA x { a with maxlen := some (dflt a.maxlen (.int 5)) } l) := textOther_wrong oth0 (tell [tx "0123456789"]) (by decide +kernel)
/-- The name does not count for the length of the line. -/
theorem textOther_wrong2 : ¬TextOtherLaw (fun x a l => do let r ← text (← textOtherA x { a with name := none } l); let b ← told "self.bold" [dflt a.name .none]; return .str (b ++ (cs " = " ++ r))) := textOther_wrong { oth0 with name := some (st "n"), maxlen := some (.int 10) } (tell [tx "0123456789", tx "N"]) (by decide +kernel)
/-- maxlen is left out. -/
theorem textOther_wrong3 : ¬TextOtherLaw (fun x a l => textOtherA x { a with maxlen := none } l) := textOther_wrong { oth0 with maxlen := some (.int 5) } (tell [tx "0123456789"]) (by decide +kernel)
/-- The documentation that is given is left out. -/
theorem textOther_wrong4 : ¬TextOtherLaw (fun x a l => textOtherA x { a with doc := none } l) := textOther_wrong { oth0 with doc := some (st "d") } (tell [tx "r", tx "D", tx "E"]) (by decide +kernel)
/-- Without a documentation the object is not asked for one. -/
theorem textOther_wrong5 : ¬TextOtherLaw (fun x _ _ => call "self.repr" [x]) := textOther_wrong oth0 (tell [tx "r"]) (by decide +kernel)
/-- An exception of the repr is not passed on. -/
theorem textOther_wrong6 : ¬TextOtherLaw (fun x a l => swallowed (textOtherA x a l)) := textOther_wrong oth0 (tell [KE]) (by decide +kernel)

def TextRoutineLaw (p : V → RtT (Option V) → M V) : Prop := ∀ x a (b : RtT V) w s, Arg a.name .none b.name ∧ Arg a.mod .none b.mod ∧ Arg a.cl .none b.cl ∧ Arg a.homecls .none b.homecls → TextRoutineAt x b w s (p x a w s)
theorem textRoutine_here : TextRoutineLaw textRoutineA := fun x a b w s h => by
  obtain ⟨b1, b2, b3, b4⟩ := b; obtain ⟨h1, h2, h3, h4⟩ := h
  rw [arg_iff] at h1 h2 h3 h4; simp only at h1 h2 h3 h4; subst h1 h2 h3 h4; exact textRoutine_iff.2 rfl
theorem textRoutine_wrong {p} (a w) (d : look [] (p (.obj 1) a w ab) ≠ look [] (textRoutineA (.obj 1) a w ab)) : ¬TextRoutineLaw p := fun L => off [] (textRoutine_iff.1 (L _ a a.fill w ab ⟨arg_iff.2 rfl, arg_iff.2 rfl, arg_iff.2 rfl, arg_iff.2 rfl⟩)) d
def rtt0 : RtT (Option V) := ⟨none, none, none, none⟩
/-- A plain function f: its name, no bound method, no descriptor, a function, neither async, its title, a routine, the signature, the documentation -/
def plainT (n : String) (l : List A) : World := tell ([tx n, no, no, no, yes, no, no, tx "F", yes] ++ l)
def secondT : World := tell [tx "f", no, no, no, yes, tx "m", tx "m", tx "A.f", tx "A", no, no, o 1, tx "G", no]
/-- The name that is given is left out. -/
theorem textRoutine_wrong1 : ¬TextRoutineLaw (fun x a => textRoutineA x { a with name := none }) := textRoutine_wrong { rtt0 with name := some (st "g") } (plainT "f" [tx "(a)", tx "d", tx "D"]) (by decide +kernel)
/-- Behind the documentation there is an empty line. -/
theorem textRoutine_wrong2 : ¬TextRoutineLaw (fun x a => do let r ← text (← textRoutineA x a); return .str (r ++ [10])) := textRoutine_wrong rtt0 (plainT "f" [tx "(a)", tx "d", tx "D"]) (by decide +kernel)
/-- Without a signature there are empty brackets. -/
theorem textRoutine_wrong3 : ¬TextRoutineLaw (fun x a => do let r ← text (← textRoutineA x a); return .str (joinS (cs "()") (splitS (cs "(...)") r.length r))) := textRoutine_wrong rtt0 (plainT "f" [.ok .none, tx ""]) (by decide +kernel)
/-- A second name in the class has its documentation again. -/
theorem textRoutine_wrong4 : ¬TextRoutineLaw (fun x a => do let r ← textRoutineA x a; let _ ← call "getdoc" [x]; return r) := textRoutine_wrong { rtt0 with name := some (st "g"), cl := some (.obj 5) } secondT (by decide +kernel)
/-- The class is not the home when no home is given. -/
theorem textRoutine_wrong5 : ¬TextRoutineLaw (fun x a => textRoutineA x { a with homecls := some (dflt a.homecls (.obj 9)) }) := textRoutine_wrong { rtt0 with name := some (st "g"), cl := some (.obj 5) } secondT (by decide +kernel)
/-- A lambda looks like a function. -/
theorem textRoutine_wrong6 : ¬TextRoutineLaw (fun x a => do let r ← text (← textRoutineA x a); return .str (joinS [] (splitS (cs " lambda ") r.length r))) := textRoutine_wrong rtt0 (plainT "<lambda>" [tx "(a)", tx "L", no, tx ""]) (by decide +kernel)
/-- An exception of getdoc is not passed on. -/
theorem textRoutine_wrong7 : ¬TextRoutineLaw (fun x a => swallowed (textRoutineA x a)) := textRoutine_wrong rtt0 (plainT "f" [tx "(a)", KE]) (by decide +kernel)

def TextModuleLaw (p : V → Option V → Option V → List V → M V) : Prop := ∀ x n m l w s, TextModuleAt x w s (p x n m l w s)
theorem textModule_here : TextModuleLaw textModuleA := fun _ _ _ _ _ _ => textModule_iff.2 rfl
theorem textModule_wrong {p} (w) (d : look [] (p (.obj 1) (some (st "n")) none [] w ab) ≠ look [] (textModuleA (.obj 1) (some (st "n")) none [] w ab)) : ¬TextModuleLaw p := fun L => off [] (textModule_iff.1 (L _ _ none [] w ab)) d
/-- A module with one function, which is its own, one name for data, and no file -/
def modT : World := tell [tx "a.b", tx "d", vl [st "s", st "t"], tx "NAME", ok, ok, tx "DESC", vl [], vl [two_ "f" 5], yes, yes, vl [two_ "v" 6], yes, no, vl [], tx "F", tx "FUNC", tx "V", tx "DATA", ok, no, no, no, .error (typeX []), tx "FILE"]
/-- The name that is given is taken for the module. -/
theorem textModule_wrong1 : ¬TextModuleLaw (fun x n m l => do let r ← textModuleA x n m l; let _ ← call "name" [dflt n .none]; return r) := textModule_wrong modT (by decide +kernel)
/-- Data are written on lines of any length. -/
theorem textModule_wrong2 : ¬TextModuleLaw (fun x n m l => noKw "self.docother" (textModuleA x n m l)) := textModule_wrong modT (by decide +kernel)
/-- Another title for the description. -/
theorem textModule_wrong3 : ¬TextModuleLaw (fun x n m l => altered (renamed "self.section" fun c => if c.args.head? = some (st "DESCRIPTION") then { c with args := st "DOC" :: c.args.tail } else c) (textModuleA x n m l)) := textModule_wrong modT (by decide +kernel)
/-- The name of the module is not given to the documents. -/
theorem textModule_wrong4 : ¬TextModuleLaw (fun x n m l => shorter "self.document" (textModuleA x n m l)) := textModule_wrong modT (by decide +kernel)
/-- The FILE section is left out for a built-in module. -/
theorem textModule_wrong5 : ¬TextModuleLaw (fun x n m l => altered (renamed "self.section" fun c => if c.args.head? = some (st "FILE") then { c with fn := cs "no" } else c) (textModuleA x n m l)) := textModule_wrong modT (by decide +kernel)
/-- An exception is not passed on. -/
theorem textModule_wrong6 : ¬TextModuleLaw (fun x n m l => swallowed (textModuleA x n m l)) := textModule_wrong (tell [KE]) (by decide +kernel)

def TextClassLaw (p : V → Option V → Option V → List V → M V) : Prop := ∀ x a c l n m w s, Arg a .none n → Arg c .none m → TextClassAt x n m w s (p x a c l w s)
theorem textClass_here : TextClassLaw textClassA := fun _ _ _ _ _ _ _ _ h1 h2 => by rw [arg_iff.1 h1, arg_iff.1 h2]; exact textClass_iff.2 rfl
theorem textClass_wrong {p} (a c w) (d : look [] (p (.obj 1) a c [] w ab) ≠ look [] (textClassA (.obj 1) a c [] w ab)) : ¬TextClassLaw p := fun L => off [] (textClass_iff.1 (L _ a c [] _ _ w ab (arg_iff.2 rfl) (arg_iff.2 rfl))) d
/-- A class A of the module m without bases, signature and documentation; these subclasses with their answers; one attribute f of its own -/
def clsT (subs : List V) (l : List A) (k : String) (get : List A) : World := tell ([tx "A", vl [], tx "m", tx "*A", ok, ok, vl [.obj 1, objectV], vl subs] ++ l ++ [vl [quadV "f" k (.obj 1) (.int 3)], yes, .ok .nil] ++ get)
def sub5 : List A := ["a", "B", "c", "d", "e"].flatMap fun n => [tx n, tx "builtins", tx n]
def five : List V := [.obj 11, .obj 12, .obj 13, .obj 14, .obj 15]
/-- The name that is given is left out. -/
theorem textClass_wrong1 : ¬TextClassLaw (fun x _ c l => textClassA x none c l) := textClass_wrong (some (st "B")) none (clsT [] [] "method" [o 6, tx "F", tx "I"]) (by decide +kernel)
/-- The module that is given is left out. -/
theorem textClass_wrong2 : ¬TextClassLaw (fun x a _ l => textClassA x a none l) := textClass_wrong none (some (st "m")) (clsT [] [] "method" [o 6, tx "F", tx "I"]) (by decide +kernel)
/-- The home of a method is not given to its document. -/
theorem textClass_wrong3 : ¬TextClassLaw (fun x a c l => shorter "self.document" (textClassA x a c l)) := textClass_wrong none none (clsT [] [] "method" [o 6, tx "F", tx "I"]) (by decide +kernel)
/-- Data are written without the limit and the documentation. -/
theorem textClass_wrong4 : ¬TextClassLaw (fun x a c l => noKw "self.docother" (textClassA x a c l)) := textClass_wrong none none (clsT [] [] "data" [tx "d", o 6, tx "F", tx "I"]) (by decide +kernel)
/-- A data attribute that is not there is an error. -/
theorem textClass_wrong5 : ¬TextClassLaw (fun x a c l => altered (renamed "getitem" fun c => { c with fn := cs "getattr" }) (textClassA x a c l)) := textClass_wrong none none (clsT [] [] "data" [tx "d", AE, o 8, o 6, tx "F", tx "I"]) (by decide +kernel)
/-- An attribute of another kind is left out without an error. -/
theorem textClass_wrong6 : ¬TextClassLaw (fun x a c l => swallowed (textClassA x a c l)) := textClass_wrong none none (clsT [] [] "other" []) (by decide +kernel)
/-- Another prefix for the contents. -/
theorem textClass_wrong7 : ¬TextClassLaw (fun x a c l => shorter "self.indent" (textClassA x a c l)) := textClass_wrong none none (clsT [] [] "method" [o 6, tx "F", tx "I"]) (by decide +kernel)
/-- Of five built-in subclasses the fifth is not counted. -/
theorem textClass_wrong8 : ¬TextClassLaw (fun x a c l => altered (renamed "self.indent" fun c => { c with args := c.args.map fun v => match v with | .str t => .str (joinS [] (splitS (cs "    ... and 1 other subclasses\n") t.length t)) | v => v }) (textClassA x a c l)) :=
  textClass_wrong none none (clsT five sub5 "method" [o 6, tx "F", tx "I"]) (by decide +kernel)
/-- StopIteration of classname for the second base, and of the name of a built-in subclass: the first ends the bases, the second is a RuntimeError. -/
def stopA : A := .error (builtinX "StopIteration" ["Exception"] [])
/-- `', '.join(makename(c) for c in bases)` in place of map: an exception where the title has the first base only -/
theorem textClass_wrong9 : ¬TextClassLaw (fun x a c l w s => textClassA x a c l { w with run := fun c s => match w.run c s with
    | (.error e, t) => (.error (if c.fn = cs "classname" ∧ e.is "StopIteration" = true then builtinX "RuntimeError" [] (cs "generator raised StopIteration") else e), t)
    | r => r } s) :=
  textClass_wrong none none (tell [tx "A", vl [.obj 2, .obj 3], tx "m", tx "*A", tx "B", stopA, ok, ok, vl [.obj 1, objectV], vl [], vl [quadV "f" "method" (.obj 1) (.int 3)], yes, .ok .nil, o 6, tx "F", tx "I"]) (by decide +kernel)
/-- A StopIteration of the name of a subclass comes out as it is. -/
theorem textClass_wrong10 : ¬TextClassLaw (fun x a c l => tryX (textClassA x a c l) ["RuntimeError"] fun _ => raise (builtinX "StopIteration" ["Exception"] [])) := textClass_wrong none none (clsT [.obj 11] [stopA] "method" [o 6, tx "F", tx "I"]) (by decide +kernel)

/-! ### The statements -/
def TextReprHere : Prop := HtmlReprInitLaw textReprInit ∧ TextRepr1Law textRepr1 ∧ TextReprStringLaw textReprString ∧ TextReprInstanceLaw textReprInstance
theorem textReprHere : TextReprHere := ⟨textReprInit_here, textRepr1_here, textReprString_here, textReprInstance_here⟩
def TextPartsHere : Prop := BoldLaw bold ∧ PlainBoldLaw plainBold ∧ IndentLaw indentA ∧ TextSectionLaw textSection ∧ TextTreeLaw textTreeA ∧ TextValueLaw textValue
theorem textPartsHere : TextPartsHere := ⟨bold_here, plainBold_here, indent_here, textSection_here, textTree_here, textValue_here⟩
def TextDocsHere : Prop := TextRoutineLaw textRoutineA ∧ TextDataLaw textDataA ∧ TextOtherLaw textOtherA
theorem textDocsHere : TextDocsHere := ⟨textRoutine_here, textData_here, textOther_here⟩
def TextPagesHere : Prop := TextModuleLaw textModuleA ∧ TextClassLaw textClassA
theorem textPagesHere : TextPagesHere := ⟨textModule_here, textClass_here⟩
end PyLean.TextLibs.Pdb.Out.Dt.Pd
