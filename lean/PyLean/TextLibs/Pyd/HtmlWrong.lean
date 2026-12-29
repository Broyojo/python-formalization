import PyLean.TextLibs.Pyd.Class
import PyLean.TextLibs.Pyd.FindWrong

/-! Wrong functions for the laws of Html.lean, Links.lean, Markup.lean, Routine.lean, Module.lean, Pages.lean and Class.lean, and the statements of the entries -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- An exception is not passed on. -/
def swallowed (m : M V) : M V := tryX m ["Exception"] fun _ => return .none
/-- The last argument of a call is left out. -/
def shorter (n : String) (m : M V) : M V := altered (renamed n fun c => { c with args := c.args.dropLast }) m
/-- Another text for the first argument of a call -/
def instead (n : String) (t : String) (m : M V) : M V := altered (renamed n fun c => { c with args := st t :: c.args.tail }) m
def lim : S := have_ [("self.maxstring", .int 100), ("self.maxother", .int 100)]

def HtmlReprInitLaw (p : M V) : Prop := ∀ w s, HtmlReprInitAt w s (p w s)
theorem htmlReprInit_here : HtmlReprInitLaw htmlReprInit := fun _ _ => htmlReprInit_iff.2 rfl
theorem htmlReprInit_wrong {p} (w s) (d : look ["self.maxlist", "self.maxtuple", "self.maxdict", "self.maxstring", "self.maxother"] (p  w s) ≠ look ["self.maxlist", "self.maxtuple", "self.maxdict", "self.maxstring", "self.maxother"] (htmlReprInit  w s)) : ¬HtmlReprInitLaw p := fun L => off ["self.maxlist", "self.maxtuple", "self.maxdict", "self.maxstring", "self.maxother"] (htmlReprInit_iff.1 (L  w s)) d
/-- A dict has 20 members, as a list has. -/
theorem htmlReprInit_wrong1 : ¬HtmlReprInitLaw (clAfter htmlReprInit [("self.maxdict", .int 20)]) := htmlReprInit_wrong  w0 ab (by decide +kernel)
/-- The __init__ of Repr is not called. -/
theorem htmlReprInit_wrong2 : ¬HtmlReprInitLaw (do puts [(cs "self.maxlist", .int 20), (cs "self.maxtuple", .int 20), (cs "self.maxdict", .int 10), (cs "self.maxstring", .int 100), (cs "self.maxother", .int 100)]; return .none) := htmlReprInit_wrong  w0 ab (by decide +kernel)
/-- Its exception is not passed on. -/
theorem htmlReprInit_wrong3 : ¬HtmlReprInitLaw (swallowed htmlReprInit) := htmlReprInit_wrong  (tell [KE]) ab (by decide +kernel)
/-- maxother is not set. -/
theorem htmlReprInit_wrong4 : ¬HtmlReprInitLaw (do let _ ← call "Repr.__init__" [me]; puts [(cs "self.maxlist", .int 20), (cs "self.maxtuple", .int 20), (cs "self.maxdict", .int 10), (cs "self.maxstring", .int 100)]; return .none) := htmlReprInit_wrong  w0 ab (by decide +kernel)
def EscapeLaw (p : V → M V) : Prop := ∀ t w s, EscapeAt t s (p t w s)
theorem escape_here : EscapeLaw escape := fun _ _ _ => escape_iff.2 rfl
theorem escape_wrong {p} (t) (d : look [] (p t w0 ab) ≠ look [] (escape t w0 ab)) : ¬EscapeLaw p := fun L => off [] (escape_iff.1 (L t w0 ab)) d
/-- & comes last, so that it is escaped twice. -/
theorem escape_wrong1 : ¬EscapeLaw (fun t => replaceM t [st "<", st "&lt;", st ">", st "&gt;", st "&", st "&amp;"]) := escape_wrong (st "a<b") (by decide +kernel)
/-- > is not escaped. -/
theorem escape_wrong2 : ¬EscapeLaw (fun t => replaceM t [st "&", st "&amp;", st "<", st "&lt;"]) := escape_wrong (st "a>b") (by decide +kernel)
/-- Quotes are escaped too, as html.escape does. -/
theorem escape_wrong3 : ¬EscapeLaw (fun t => replaceM t (escPairs ++ [st "\"", st "&quot;"])) := escape_wrong (st "a\"b") (by decide +kernel)
/-- None is written as a text. -/
theorem escape_wrong4 : ¬EscapeLaw (fun t => do escape (.str (← strM t))) := escape_wrong .none (by decide +kernel)
def HtmlReprLaw (p : V → M V) : Prop := ∀ x w s, p x w s = w.ask "Repr.repr" [me, x] s
theorem htmlRepr_here : HtmlReprLaw htmlRepr := fun _ _ _ => rfl
/-- The object itself is given. -/
theorem htmlRepr_wrong1 : ¬HtmlReprLaw (fun x => return x) := fun L => off [] (L (.obj 1) w0 ab) (by decide +kernel)
/-- self is not given. -/
theorem htmlRepr_wrong2 : ¬HtmlReprLaw (fun x => call "Repr.repr" [x]) := fun L => off [] (L (.obj 1) w0 ab) (by decide +kernel)
/-- An exception is not passed on. -/
theorem htmlRepr_wrong3 : ¬HtmlReprLaw (fun x => swallowed (htmlRepr x)) := fun L => off [] (L (.obj 1) (tell [KE]) ab) (by decide +kernel)
def Repr1Law (p : V → V → M V) : Prop := ∀ (x : V) (l : V) w s, Repr1At x l w s (p x l w s)
theorem repr1_here : Repr1Law repr1 := fun x l _ _ => repr1_iff.2 rfl
theorem repr1_wrong {p} (x : V) (l : V) (w s) (d : look [] (p x l w s) ≠ look [] (repr1 x l w s)) : ¬Repr1Law p := fun L => off [] (repr1_iff.1 (L x l w s)) d
/-- The name of the type is not split. -/
theorem repr1_wrong1 : ¬Repr1Law (fun x l => do if (← call "hasattr" [← call "type" [x], st "__name__"]).truth = true then call "hasattr" [me, .str (cs "repr_" ++ (← strM (← readP (← call "type" [x]) "__name__")))] else shortRepr "self.maxother" x) := repr1_wrong (.obj 1) (.int 6) (tell [o 2, yes, o 2, tx "a b"]) lim (by decide +kernel)
/-- The level is not given. -/
theorem repr1_wrong2 : ¬Repr1Law (fun x l => shorter "call" (repr1 x l)) := repr1_wrong (.obj 1) (.int 6) (tell [o 2, yes, o 2, tx "a", yes, o 3]) lim (by decide +kernel)
/-- A type without a method is asked for one all the same. -/
theorem repr1_wrong3 : ¬Repr1Law (fun x l => do let r ← repr1 x l; let _ ← call "getattr" [me, st "repr_a"]; return r) := repr1_wrong (.obj 1) (.int 6) (tell [o 2, yes, o 2, tx "a", no, tx "<a>", tx "e"]) lim (by decide +kernel)
/-- maxstring is the limit. -/
theorem repr1_wrong4 : ¬Repr1Law (fun x _ => do let _ ← call "type" [x]; let _ ← call "hasattr" [.obj 2, st "__name__"]; shortRepr "self.maxstring" x) := repr1_wrong (.obj 1) (.int 6) (tell [o 2, no, tx "abcdefgh"]) (have_ [("self.maxstring", .int 5), ("self.maxother", .int 6)]) (by decide +kernel)
def ReprStringLaw (p : V → M V) : Prop := ∀ (x : V) w s, ReprStringAt x w s (p x w s)
theorem reprString_here : ReprStringLaw reprString := fun x _ _ => reprString_iff.2 rfl
theorem reprString_wrong {p} (x : V) (w s) (d : look [] (p x w s) ≠ look [] (reprString x w s)) : ¬ReprStringLaw p := fun L => off [] (reprString_iff.1 (L x w s)) d
/-- There are no raw strings. -/
theorem reprString_wrong1 : ¬ReprStringLaw (fun x => do let t ← text (← cram x (← getA (cs "self.maxstring") "HTMLRepr")); let e ← told "self.escape" [.str (UnicodeObj.unicodeRepr t)]; return .str (spans (e.length + 1) false e)) := reprString_wrong (st "a\\b") (tell [tx "a\\b"]) lim (by decide +kernel)
/-- Each escape has its own span. -/
theorem reprString_wrong2 : ¬ReprStringLaw (fun x => do let t ← text (← reprString x); return .str (joinS (cs "</span><span class=\"repr\">\\n") (splitS (cs "\\n") t.length t))) := reprString_wrong (st "\n\n") (tell [tx "'\\n\\n'"]) lim (by decide +kernel)
/-- The text is not cut. -/
theorem reprString_wrong3 : ¬ReprStringLaw (fun x => do let e ← told "self.escape" [.str (UnicodeObj.unicodeRepr (← text x))]; return .str (spans (e.length + 1) false e)) := reprString_wrong (st "abcdef") (tell [tx "e"]) (have_ [("self.maxstring", .int 5)]) (by decide +kernel)
/-- The text is not escaped. -/
theorem reprString_wrong4 : ¬ReprStringLaw (fun x => do let t ← text (← cram x (← getA (cs "self.maxstring") "HTMLRepr")); return .str (UnicodeObj.unicodeRepr t)) := reprString_wrong (st "a") (tell [tx "'a'"]) lim (by decide +kernel)
def ReprInstanceLaw (p : V → M V) : Prop := ∀ (x : V) w s, ReprInstanceAt x w s (p x w s)
theorem reprInstance_here : ReprInstanceLaw reprInstance := fun x _ _ => reprInstance_iff.2 rfl
theorem reprInstance_wrong {p} (x : V) (w s) (d : look [] (p x w s) ≠ look [] (reprInstance x w s)) : ¬ReprInstanceLaw p := fun L => off [] (reprInstance_iff.1 (L x w s)) d
/-- An exception of the repr goes on. -/
theorem reprInstance_wrong1 : ¬ReprInstanceLaw (fun x => shortRepr "self.maxstring" x) := reprInstance_wrong (.obj 1) (tell [KE, o 2, tx "A", tx "e"]) lim (by decide +kernel)
/-- Only an Exception is caught. -/
theorem reprInstance_wrong2 : ¬ReprInstanceLaw (fun x => tryX (shortRepr "self.maxstring" x) ["Exception"] fun _ => do call "self.escape" [← pct "<" (← classOf x) " instance>"]) := reprInstance_wrong (.obj 1) (tell [.error KI, o 2, tx "A", tx "e"]) lim (by decide +kernel)
/-- The name of the class is not escaped. -/
theorem reprInstance_wrong3 : ¬ReprInstanceLaw (fun x => tryX (shortRepr "self.maxstring" x) ["BaseException"] fun _ => do pct "<" (← classOf x) " instance>") := reprInstance_wrong (.obj 1) (tell [KE, o 2, tx "A", tx "e"]) lim (by decide +kernel)
def PageLaw (p : V → V → M V) : Prop := ∀ (t : V) (c : V) w s, PageAt t c w s (p t c w s)
theorem page_here : PageLaw page := fun t c _ _ => page_iff.2 rfl
theorem page_wrong {p} (t : V) (c : V) (w s) (d : look [] (p t c w s) ≠ look [] (page t c w s)) : ¬PageLaw p := fun L => off [] (page_iff.1 (L t c w s)) d
/-- The title does not say Python:. -/
theorem page_wrong1 : ¬PageLaw (fun t c => do let r ← text (← page t c); return .str (joinS [] (splitS (cs "Python: ") r.length r))) := page_wrong (st "a") (st "b") w0 ab (by decide +kernel)
/-- The contents are left out. -/
theorem page_wrong2 : ¬PageLaw (fun t _ => page t (st "")) := page_wrong (st "a") (st "b") w0 ab (by decide +kernel)
/-- The title is escaped. -/
theorem page_wrong3 : ¬PageLaw (fun t c => do page (← escape t) c) := page_wrong (st "a<b") (st "b") w0 ab (by decide +kernel)
/-- An exception of str is not passed on. -/
theorem page_wrong4 : ¬PageLaw (fun t c => swallowed (page t c)) := page_wrong (.obj 1) (st "b") (tell [KE]) ab (by decide +kernel)
def HeadingLaw (p : V → Option V → M V) : Prop := ∀ t a e w s, Arg a (.str []) e → HeadingAt t e w s (p t a w s)
theorem heading_here : HeadingLaw headingA := fun _ _ _ _ _ h => by rw [arg_iff.1 h]; exact heading_iff.2 rfl
theorem heading_wrong {p} (t a w) (d : look [] (p t a w ab) ≠ look [] (headingA t a w ab)) : ¬HeadingLaw p := fun L => off [] (heading_iff.1 (L t a _ w ab (arg_iff.2 rfl))) d
/-- An empty extras stays empty. -/
theorem heading_wrong1 : ¬HeadingLaw (fun t a => do let r ← text (← headingA t a); return .str (joinS [] (splitS (cs "&nbsp;</td></tr>") r.length r))) := heading_wrong (st "a") none w0 (by decide +kernel)
/-- extras is left out. -/
theorem heading_wrong2 : ¬HeadingLaw (fun t _ => headingA t none) := heading_wrong (st "a") (some (st "b")) w0 (by decide +kernel)
/-- An exception of str is not passed on. -/
theorem heading_wrong3 : ¬HeadingLaw (fun t a => swallowed (headingA t a)) := heading_wrong (.obj 1) none (tell [KE]) (by decide +kernel)
/-- The title is escaped. -/
theorem heading_wrong4 : ¬HeadingLaw (fun t a => do headingA (← escape t) a) := heading_wrong (st "<b>") none w0 (by decide +kernel)
def SectionLaw (p : V → V → V → Sect (Option V) → M V) : Prop := ∀ t c q a (b : Sect V) w s, Arg a.width (.int 6) b.width ∧ Arg a.prelude (.str []) b.prelude ∧ Arg a.marginalia .none b.marginalia ∧ Arg a.gap (.str (cs "&nbsp;")) b.gap → SectionAt t c q b w s (p t c q a w s)
theorem section_here : SectionLaw sectionA := fun t c q a b w s h => by
  obtain ⟨b1, b2, b3, b4⟩ := b; obtain ⟨h1, h2, h3, h4⟩ := h
  rw [arg_iff] at h1 h2 h3 h4; simp only at h1 h2 h3 h4; subst h1 h2 h3 h4; exact section_iff.2 rfl
theorem section_wrong {p} (t c q a w) (d : look [] (p t c q a w ab) ≠ look [] (sectionA t c q a w ab)) : ¬SectionLaw p := fun L => off [] (section_iff.1 (L t c q a a.fill w ab ⟨arg_iff.2 rfl, arg_iff.2 rfl, arg_iff.2 rfl, arg_iff.2 rfl⟩)) d
def allLeft : Sect (Option V) := ⟨none, none, none, none⟩
/-- The default width is 3. -/
theorem section_wrong1 : ¬SectionLaw (fun t c q a => sectionA t c q { a with width := some (dflt a.width (.int 3)) }) := section_wrong (st "a") (st "b") (st "c") allLeft w0 (by decide +kernel)
/-- The default gap is empty. -/
theorem section_wrong2 : ¬SectionLaw (fun t c q a => sectionA t c q { a with gap := some (dflt a.gap (st "")) }) := section_wrong (st "a") (st "b") (st "c") allLeft w0 (by decide +kernel)
/-- The prelude is left out. -/
theorem section_wrong3 : ¬SectionLaw (fun t c q a => sectionA t c q { a with prelude := none }) := section_wrong (st "a") (st "b") (st "c") { allLeft with prelude := some (st "p") } w0 (by decide +kernel)
/-- Marginalia that are given are left out. -/
theorem section_wrong4 : ¬SectionLaw (fun t c q a => sectionA t c q { a with marginalia := none }) := section_wrong (st "a") (st "b") (st "c") { allLeft with marginalia := some (st "") } w0 (by decide +kernel)
/-- A width that is no number is not an error. -/
theorem section_wrong5 : ¬SectionLaw (fun t c q a => swallowed (sectionA t c q a)) := section_wrong (st "a") (st "b") (st "c") { allLeft with width := some (st "x") } w0 (by decide +kernel)
/-- A page without blanks for a width below every Py_ssize_t. -/
theorem section_wrong6 : ¬SectionLaw (fun t c q a => tryX (sectionA t c q a) ["OverflowError"] fun _ => sectionA t c q { a with width := some (.int 0) }) := section_wrong (st "a") (st "b") (st "c") { allLeft with width := some (.int (-10 ^ 30)) } w0 (by decide +kernel)
/-- A text that is too long is a MemoryError. -/
theorem section_wrong7 : ¬SectionLaw (fun t c q a => tryX (sectionA t c q a) ["OverflowError"] fun _ => raise (builtinX "MemoryError" [])) := section_wrong (st "a") (st "b") (st "c") { allLeft with width := some (.int (2 ^ 62)) } w0 (by decide +kernel)
def BigSectionLaw (p : V → List V → M V) : Prop := ∀ (t : V) (l : List V) w s, BigSectionAt t l w s (p t l w s)
theorem bigSection_here : BigSectionLaw bigSection := fun t l _ _ => bigSection_iff.2 rfl
theorem bigSection_wrong {p} (t : V) (l : List V) (w s) (d : look [] (p t l w s) ≠ look [] (bigSection t l w s)) : ¬BigSectionLaw p := fun L => off [] (bigSection_iff.1 (L t l w s)) d
/-- The class of the span is section. -/
theorem bigSection_wrong1 : ¬BigSectionLaw (fun t l => do call "self.section" ((← pct "<strong class=\"section\">" t "</strong>") :: l)) := bigSection_wrong (st "a") [] w0 ab (by decide +kernel)
/-- The further arguments are left out. -/
theorem bigSection_wrong2 : ¬BigSectionLaw (fun t _ => bigSection t []) := bigSection_wrong (st "a") [st "b"] w0 ab (by decide +kernel)
/-- An exception of the section is not passed on. -/
theorem bigSection_wrong3 : ¬BigSectionLaw (fun t l => swallowed (bigSection t l)) := bigSection_wrong (st "a") [] (tell [KE]) ab (by decide +kernel)
def PreformatLaw (p : V → M V) : Prop := ∀ (t : V) w s, PreformatAt t w s (p t w s)
theorem preformat_here : PreformatLaw preformat := fun t _ _ => preformat_iff.2 rfl
theorem preformat_wrong {p} (t : V) (w s) (d : look [] (p t w s) ≠ look [] (preformat t w s)) : ¬PreformatLaw p := fun L => off [] (preformat_iff.1 (L t w s)) d
/-- Tabs stay. -/
theorem preformat_wrong1 : ¬PreformatLaw (fun t => do replaceM (← call "self.escape" [t]) [st "\n\n", st "\n \n", st "\n\n", st "\n \n", st " ", st "&nbsp;", st "\n", st "<br>\n"]) := preformat_wrong (st "a\tb") (tell [tx "e"]) ab (by decide +kernel)
/-- Empty lines are looked for once only. -/
theorem preformat_wrong2 : ¬PreformatLaw (fun t => do let t ← asText t "expandtabs"; replaceM (← call "self.escape" [.str (expandTabs 0 t)]) [st "\n\n", st "\n \n", st " ", st "&nbsp;", st "\n", st "<br>\n"]) := preformat_wrong (st "a") (tell [tx "a\n\n\nb"]) ab (by decide +kernel)
/-- The text is not escaped. -/
theorem preformat_wrong3 : ¬PreformatLaw (fun t => do let t ← asText t "expandtabs"; replaceM (.str (expandTabs 0 t)) [st " ", st "&nbsp;", st "\n", st "<br>\n"]) := preformat_wrong (st "a") (tell [tx "a"]) ab (by decide +kernel)
/-- None is no error. -/
theorem preformat_wrong4 : ¬PreformatLaw (fun t => swallowed (preformat t)) := preformat_wrong .none w0 ab (by decide +kernel)
def MulticolumnLaw (p : V → V → M V) : Prop := ∀ (l : V) (f : V) w s, MulticolumnAt l f w s (p l f w s)
theorem multicolumn_here : MulticolumnLaw multicolumn := fun l f _ _ => multicolumn_iff.2 rfl
theorem multicolumn_wrong {p} (l : V) (f : V) (w s) (d : look [] (p l f w s) ≠ look [] (multicolumn l f w s)) : ¬MulticolumnLaw p := fun L => off [] (multicolumn_iff.1 (L l f w s)) d
/-- The rows are rounded down. -/
theorem multicolumn_wrong1 : ¬MulticolumnLaw (fun l f => do let l ← listM l; let r ← columns f l (l.length / 4) [0, 1, 2, 3] []; return .str (cs "<table><tr>" ++ (r ++ cs "</tr></table>"))) := multicolumn_wrong (V.list [.int 1]) (.obj 1) (tell [tx "e"]) ab (by decide +kernel)
/-- There are three columns. -/
theorem multicolumn_wrong2 : ¬MulticolumnLaw (fun l f => do let l ← listM l; let r ← columns f l ((l.length + 3) / 4) [0, 1, 2] []; return .str (cs "<table><tr>" ++ (r ++ cs "</tr></table>"))) := multicolumn_wrong (V.list []) (.obj 1) w0 ab (by decide +kernel)
/-- The members are written without the format. -/
theorem multicolumn_wrong3 : ¬MulticolumnLaw (fun l _ => do let _ ← listM l; return st "<table><tr></tr></table>") := multicolumn_wrong (V.list [.int 1]) (.obj 1) (tell [tx "e"]) ab (by decide +kernel)
/-- An exception of the format is not passed on. -/
theorem multicolumn_wrong4 : ¬MulticolumnLaw (fun l f => swallowed (multicolumn l f)) := multicolumn_wrong (V.list [.int 1]) (.obj 1) (tell [KE]) ab (by decide +kernel)
def GreyLaw (p : V → M V) : Prop := ∀ (t : V) w s, GreyAt t w s (p t w s)
theorem grey_here : GreyLaw grey := fun t _ _ => pct_iff.2 rfl
theorem grey_wrong {p} (t : V) (w s) (d : look [] (p t w s) ≠ look [] (grey t w s)) : ¬GreyLaw p := fun L => off [] (pct_iff.1 (L t w s)) d
/-- Another class. -/
theorem grey_wrong1 : ¬GreyLaw (fun t => pct "<span class=\"gray\">" t "</span>") := grey_wrong (st "a") w0 ab (by decide +kernel)
/-- The text is left out. -/
theorem grey_wrong2 : ¬GreyLaw (fun _ => grey (st "")) := grey_wrong (st "a") w0 ab (by decide +kernel)
/-- A tuple is written as one. -/
theorem grey_wrong3 : ¬GreyLaw (fun t => do return .str (cs "<span class=\"grey\">" ++ ((← strM t) ++ cs "</span>"))) := grey_wrong (tupleV [st "a"]) (tell [tx "e"]) ab (by decide +kernel)
/-- An exception of str is not passed on. -/
theorem grey_wrong4 : ¬GreyLaw (fun t => swallowed (grey t)) := grey_wrong (.obj 1) (tell [KE]) ab (by decide +kernel)
def NameLinkLaw (p : T → List V → M V) : Prop := ∀ n l w s, NameLinkAt n w (p n l w s) l s
theorem nameLink_here : NameLinkLaw nameLink := fun _ _ _ _ => (nameLink_iff _ _).2 rfl
theorem nameLink_wrong {p} (n l w) (d : look [] (p n l w ab) ≠ look [] (nameLink n l w ab)) : ¬NameLinkLaw p := fun L => off [] ((nameLink_iff _ _).1 (L n l w ab)) d
def dA (u : String) : V := .dict (V.list [V.list [st "a", st u]])
/-- The last table decides. -/
theorem nameLink_wrong1 : ¬NameLinkLaw (fun n l => nameLink n l.reverse) := nameLink_wrong (cs "a") [dA "1", dA "2"] w0 (by decide +kernel)
/-- Only the first table is looked at. -/
theorem nameLink_wrong2 : ¬NameLinkLaw (fun n l => nameLink n (l.take 1)) := nameLink_wrong (cs "a") [.dict .nil, dA "2"] w0 (by decide +kernel)
/-- A name that is not there is a link to itself. -/
theorem nameLink_wrong3 : ¬NameLinkLaw (fun n l => do let r ← nameLink n l; if r = .str n then return linkTo n n else return r) := nameLink_wrong (cs "b") [dA "1"] w0 (by decide +kernel)
/-- An exception of the table is not passed on. -/
theorem nameLink_wrong4 : ¬NameLinkLaw (fun n l => swallowed (nameLink n l)) := nameLink_wrong (cs "a") [.obj 1] (tell [KE]) (by decide +kernel)
def ClassLinkLaw (p : V → V → M V) : Prop := ∀ (x : V) (m : V) w s, ClassLinkAt x m w s (p x m w s)
theorem classLink_here : ClassLinkLaw classLink := fun x m _ _ => classLink_iff.2 rfl
theorem classLink_wrong {p} (x : V) (m : V) (w s) (d : look [] (p x m w s) ≠ look [] (classLink x m w s)) : ¬ClassLinkLaw p := fun L => off [] (classLink_iff.1 (L x m w s)) d
/-- There is always a link. -/
theorem classLink_wrong1 : ¬ClassLinkLaw (fun x m => do let r ← classLink x m; return linkTo (cs "m.html#A") (← strM r)) := classLink_wrong (.obj 1) (st "n") (tell [tx "A", tx "m", o 5, no, tx "m.A"]) ab (by decide +kernel)
/-- It is not asked whether the name in the module is this class. -/
theorem classLink_wrong2 : ¬ClassLinkLaw (fun x m => do let n ← readP x "__name__"; let k ← call "sys.modules.get" [← readP x "__module__"]; let _ ← call "hasattr" [k, n]; call "classname" [x, m]) := classLink_wrong (.obj 1) (st "n") (tell [tx "A", tx "m", o 5, yes, o 1, tx "m", tx "m.A"]) ab (by decide +kernel)
/-- The module of the page is not given. -/
theorem classLink_wrong3 : ¬ClassLinkLaw (fun x m => shorter "classname" (classLink x m)) := classLink_wrong (.obj 1) (st "n") (tell [tx "A", tx "m", o 5, yes, o 1, tx "m", tx "m.A"]) ab (by decide +kernel)
/-- The page is named .htm. -/
theorem classLink_wrong4 : ¬ClassLinkLaw (fun x m => do let r ← text (← classLink x m); return .str (joinS (cs ".htm#") (splitS (cs ".html#") r.length r))) := classLink_wrong (.obj 1) (st "n") (tell [tx "A", tx "m", o 5, yes, o 1, tx "m", tx "m.A"]) ab (by decide +kernel)
/-- A class without a name is no error. -/
theorem classLink_wrong5 : ¬ClassLinkLaw (fun x m => swallowed (classLink x m)) := classLink_wrong (.obj 1) (st "n") (tell [AE]) ab (by decide +kernel)
def ParentLinkLaw (p : V → V → M V) : Prop := ∀ (x : V) (m : V) w s, ParentLinkAt x m w s (p x m w s)
theorem parentLink_here : ParentLinkLaw parentLink := fun x m _ _ => parentLink_iff.2 rfl
theorem parentLink_wrong {p} (x : V) (m : V) (w s) (d : look [] (p x m w s) ≠ look [] (parentLink x m w s)) : ¬ParentLinkLaw p := fun L => off [] (parentLink_iff.1 (L x m w s)) d
/-- The page is written also for this module. -/
theorem parentLink_wrong1 : ¬ParentLinkLaw (fun x m => do let r ← text (← parentLink x m); return .str (joinS (cs "\"m.html#") (splitS (cs "\"#") r.length r))) := parentLink_wrong (.obj 1) (st "m") (tell [tx "f", tx "m", o 5, yes, o 1, tx "A.f", tx "A.f", tx "m", tx "m", tx "m.A"]) ab (by decide +kernel)
/-- The module of the page is not given. -/
theorem parentLink_wrong2 : ¬ParentLinkLaw (fun x m => shorter "parentname" (parentLink x m)) := parentLink_wrong (.obj 1) (st "m") (tell [tx "f", tx "m", o 5, yes, o 1, tx "A.f", tx "A.f", tx "m", tx "m", tx "m.A"]) ab (by decide +kernel)
/-- There is never a link. -/
theorem parentLink_wrong3 : ¬ParentLinkLaw (fun x m => call "parentname" [x, m]) := parentLink_wrong (.obj 1) (st "m") (tell [tx "f", tx "m", o 5, yes, o 1, tx "A.f", tx "A.f", tx "m", tx "m", tx "m.A"]) ab (by decide +kernel)
/-- An object without a name is no error. -/
theorem parentLink_wrong4 : ¬ParentLinkLaw (fun x m => swallowed (parentLink x m)) := parentLink_wrong (.obj 1) (st "m") (tell [AE]) ab (by decide +kernel)
def ModuleLinkLaw (p : V → M V) : Prop := ∀ (x : V) w s, ModuleLinkAt x w s (p x w s)
theorem moduleLink_here : ModuleLinkLaw moduleLink := fun x _ _ => moduleLink_iff.2 rfl
theorem moduleLink_wrong {p} (x : V) (w s) (d : look [] (p x w s) ≠ look [] (moduleLink x w s)) : ¬ModuleLinkLaw p := fun L => off [] (moduleLink_iff.1 (L x w s)) d
/-- The page is named .htm. -/
theorem moduleLink_wrong1 : ¬ModuleLinkLaw (fun x => do let a ← strM (← readP x "__name__"); return linkTo (a ++ cs ".htm") (← strM (← readP x "__name__"))) := moduleLink_wrong (.obj 1) (tell [tx "a", tx "a"]) ab (by decide +kernel)
/-- The name is read once. -/
theorem moduleLink_wrong2 : ¬ModuleLinkLaw (fun x => do let a ← strM (← readP x "__name__"); return linkTo (a ++ cs ".html") a) := moduleLink_wrong (.obj 1) (tell [tx "a", tx "a"]) ab (by decide +kernel)
/-- An object without a name is no error. -/
theorem moduleLink_wrong3 : ¬ModuleLinkLaw (fun x => swallowed (moduleLink x)) := moduleLink_wrong .none w0 ab (by decide +kernel)
def ModPkgLinkLaw (p : V → M V) : Prop := ∀ (i : V) w s, ModPkgLinkAt i w s (p i w s)
theorem modPkgLink_here : ModPkgLinkLaw modPkgLink := fun i _ _ => modPkgLink_iff.2 rfl
theorem modPkgLink_wrong {p} (i : V) (w s) (d : look [] (p i w s) ≠ look [] (modPkgLink i w s)) : ¬ModPkgLinkLaw p := fun L => off [] (modPkgLink_iff.1 (L i w s)) d
/-- A hidden module has a link. -/
theorem modPkgLink_wrong1 : ¬ModPkgLinkLaw (fun i => do let (n, p, k, _) ← quad i; modPkgLink (V.list [n, p, k, .int 0])) := modPkgLink_wrong (V.list [st "a", st "", .int 0, .int 1]) w0 ab (by decide +kernel)
/-- The path is left out. -/
theorem modPkgLink_wrong2 : ¬ModPkgLinkLaw (fun i => do let (n, _, k, h) ← quad i; modPkgLink (V.list [n, st "", k, h])) := modPkgLink_wrong (V.list [st "a", st "p", .int 0, .int 0]) w0 ab (by decide +kernel)
/-- A package looks like a module. -/
theorem modPkgLink_wrong3 : ¬ModPkgLinkLaw (fun i => do let (n, p, _, h) ← quad i; modPkgLink (V.list [n, p, .int 0, h])) := modPkgLink_wrong (V.list [st "a", st "p", .int 1, .int 0]) w0 ab (by decide +kernel)
/-- An exception of str is not passed on. -/
theorem modPkgLink_wrong4 : ¬ModPkgLinkLaw (fun i => swallowed (modPkgLink i)) := modPkgLink_wrong (V.list [.obj 1, st "p", .int 0, .int 0]) (tell [KE]) ab (by decide +kernel)
def FileLinkLaw (p : V → V → M V) : Prop := ∀ (u : V) (path : V) w s, FileLinkAt u path w s (p u path w s)
theorem fileLink_here : FileLinkLaw fileLink := fun u path _ _ => fileLink_iff.2 rfl
theorem fileLink_wrong {p} (u : V) (path : V) (w s) (d : look [] (p u path w s) ≠ look [] (fileLink u path w s)) : ¬FileLinkLaw p := fun L => off [] (fileLink_iff.1 (L u path w s)) d
/-- The address has no file:. -/
theorem fileLink_wrong1 : ¬FileLinkLaw (fun u p => do let a ← strM u; return linkTo a (← strM p)) := fileLink_wrong (st "u") (st "p") w0 ab (by decide +kernel)
/-- The url is shown. -/
theorem fileLink_wrong2 : ¬FileLinkLaw (fun u _ => fileLink u u) := fileLink_wrong (st "u") (st "p") w0 ab (by decide +kernel)
/-- An exception of str is not passed on. -/
theorem fileLink_wrong3 : ¬FileLinkLaw (fun u p => swallowed (fileLink u p)) := fileLink_wrong (.obj 1) (st "p") (tell [KE]) ab (by decide +kernel)
structure Mk (α : Type) where
  escape : α
  funcs : α
  classes : α
  methods : α
def markupS (t : V) (a : Mk (Option V)) : M V := markupA t a.escape a.funcs a.classes a.methods
def MarkupLaw (p : V → Mk (Option V) → M V) : Prop := ∀ t a (b : Mk V) w s, Arg a.escape .none b.escape ∧ Arg a.funcs (.dict .nil) b.funcs ∧ Arg a.classes (.dict .nil) b.classes ∧ Arg a.methods (.dict .nil) b.methods → MarkupAt t b.escape b.funcs b.classes b.methods w s (p t a w s)
theorem markup_here : MarkupLaw markupS := fun t a b w s h => by
  obtain ⟨b1, b2, b3, b4⟩ := b; obtain ⟨h1, h2, h3, h4⟩ := h
  rw [arg_iff] at h1 h2 h3 h4; simp only at h1 h2 h3 h4; subst h1 h2 h3 h4; exact markup_iff.2 rfl
theorem markup_wrong {p} (t a w) (d : look [] (p t a w ab) ≠ look [] (markupS t a w ab)) : ¬MarkupLaw p := fun L => off [] (markup_iff.1 (L t a ⟨_, _, _, _⟩ w ab ⟨arg_iff.2 rfl, arg_iff.2 rfl, arg_iff.2 rfl, arg_iff.2 rfl⟩)) d
def noneLeft : Mk (Option V) := ⟨none, none, none, none⟩
/-- The number of a PEP is not filled up. -/
theorem markup_wrong1 : ¬MarkupLaw (fun t a => do let r ← text (← markupS t a); return .str (joinS (cs "pep-") (splitS (cs "pep-000") r.length r))) := markup_wrong (st "PEP 8") noneLeft (tell [tx "", tx "PEP 8", tx ""]) (by decide +kernel)
/-- The escape that is given is left out. -/
theorem markup_wrong2 : ¬MarkupLaw (fun t a => markupS t { a with escape := none }) := markup_wrong (st "") { noneLeft with escape := some (.obj 1) } (tell [tx "e"]) (by decide +kernel)
/-- A function is not looked up among the classes. -/
theorem markup_wrong3 : ¬MarkupLaw (fun t a => shorter "self.namelink" (markupS t a)) := markup_wrong (st "f(") noneLeft (tell [tx "", tx "f", tx "("]) (by decide +kernel)
/-- An attribute of self is a link. -/
theorem markup_wrong4 : ¬MarkupLaw (fun t a => do let r ← markupS t a; let _ ← call "self.namelink" [st "x"]; return r) := markup_wrong (st "self.x") noneLeft (tell [tx "", tx ""]) (by decide +kernel)
/-- The rest behind the last find is not escaped. -/
theorem markup_wrong5 : ¬MarkupLaw (fun t _ => return t) := markup_wrong (st "<") noneLeft (tell [tx "&lt;"]) (by decide +kernel)
/-- None is no error. -/
theorem markup_wrong6 : ¬MarkupLaw (fun t a => swallowed (markupS t a)) := markup_wrong .none noneLeft w0 (by decide +kernel)
def FormatTreeLaw (p : V → V → Option V → M V) : Prop := ∀ t m a b w s, Arg a .none b → FormatTreeAt t m b w s (p t m a w s)
theorem formatTree_here : FormatTreeLaw formatTreeA := fun _ _ _ _ _ _ h => by rw [arg_iff.1 h]; exact formatTree_iff.2 rfl
theorem formatTree_wrong {p} (t m a w) (d : look [] (p t m a w ab) ≠ look [] (formatTreeA t m a w ab)) : ¬FormatTreeLaw p := fun L => off [] (formatTree_iff.1 (L t m a _ w ab (arg_iff.2 rfl))) d
def leaf (c : Nat) (b : List V) : V := tupleV [.obj c, tupleV b]
/-- The parent is always shown. -/
theorem formatTree_wrong1 : ¬FormatTreeLaw (fun t m _ => formatTreeA t m none) := formatTree_wrong (V.list [leaf 1 [.obj 2]]) (st "m") (some (.obj 2)) (tell [tx "A", tx "B"]) (by decide +kernel)
/-- The classes below get no parent. -/
theorem formatTree_wrong2 : ¬FormatTreeLaw (fun t m a => shorter "self.formattree" (formatTreeA t m a)) := formatTree_wrong (V.list [leaf 1 [], V.list [.int 1]]) (st "m") none (tell [tx "A", tx "B"]) (by decide +kernel)
/-- The bases are parted by blanks. -/
theorem formatTree_wrong3 : ¬FormatTreeLaw (fun t m a => do let r ← text (← formatTreeA t m a); return .str (joinS (cs " ") (splitS (cs ", ") r.length r))) := formatTree_wrong (V.list [leaf 1 [.obj 2, .obj 3]]) (st "m") none (tell [tx "A", tx "B", tx "C"]) (by decide +kernel)
/-- A tree that begins with a list is no error. -/
theorem formatTree_wrong4 : ¬FormatTreeLaw (fun t m a => swallowed (formatTreeA t m a)) := formatTree_wrong (V.list [V.list []]) (st "m") none w0 (by decide +kernel)
def FormatValueLaw (p : V → M V) : Prop := ∀ (x : V) w s, FormatValueAt x w s (p x w s)
theorem formatValue_here : FormatValueLaw formatValue := fun x _ _ => formatValue_iff.2 rfl
theorem formatValue_wrong {p} (x : V) (w s) (d : look [] (p x w s) ≠ look [] (formatValue x w s)) : ¬FormatValueLaw p := fun L => off [] (formatValue_iff.1 (L x w s)) d
/-- The = is left out. -/
theorem formatValue_wrong1 : ¬FormatValueLaw (fun x => do let t ← told "self.repr" [x]; call "self.grey" [.str t]) := formatValue_wrong (.obj 1) (tell [tx "r", tx "g"]) ab (by decide +kernel)
/-- The text is not grey. -/
theorem formatValue_wrong2 : ¬FormatValueLaw (fun x => do let t ← told "self.repr" [x]; return .str (61 :: t)) := formatValue_wrong (.obj 1) (tell [tx "r", tx "g"]) ab (by decide +kernel)
/-- An exception of the repr is not passed on. -/
theorem formatValue_wrong3 : ¬FormatValueLaw (fun x => swallowed (formatValue x)) := formatValue_wrong (.obj 1) (tell [KE]) ab (by decide +kernel)
def DocDataLaw (p : V → Option V → Option V → Option V → List V → M V) : Prop := ∀ x a m c l n w s, Arg a .none n → DocDataAt x n w s (p x a m c l w s)
theorem docData_here : DocDataLaw docDataA := fun _ _ _ _ _ _ _ _ h => by rw [arg_iff.1 h]; exact docData_iff.2 rfl
theorem docData_wrong {p} (a w) (d : look [] (p (.obj 1) a (some (.obj 2)) none [] w ab) ≠ look [] (docDataA (.obj 1) a (some (.obj 2)) none [] w ab)) : ¬DocDataLaw p := fun L => off [] (docData_iff.1 (L _ a _ none [] _ w ab (arg_iff.2 rfl))) d
/-- The name is left out. -/
theorem docData_wrong1 : ¬DocDataLaw (fun x _ m c l => docDataA x none m c l) := docData_wrong (some (st "n")) (tell [tx "d", tx "D"]) (by decide +kernel)
/-- The text is not taken as preformatted. -/
theorem docData_wrong2 : ¬DocDataLaw (fun x a m c l => shorter "self.markup" (docDataA x a m c l)) := docData_wrong none (tell [tx "d", tx "D"]) (by decide +kernel)
/-- An empty documentation is shown. -/
theorem docData_wrong3 : ¬DocDataLaw (fun x a m c l => do let r ← text (← docDataA x a m c l); return .str (cs "<dd></dd>" ++ r)) := docData_wrong none (tell [tx "", tx ""]) (by decide +kernel)
/-- An exception of getdoc is not passed on. -/
theorem docData_wrong4 : ¬DocDataLaw (fun x a m c l => swallowed (docDataA x a m c l)) := docData_wrong none (tell [KE]) (by decide +kernel)
def DocOtherLaw (p : V → Option V → Option V → List V → M V) : Prop := ∀ x a m l n w s, Arg a .none n → DocOtherAt x n w s (p x a m l w s)
theorem docOther_here : DocOtherLaw docOtherA := fun _ _ _ _ _ _ _ h => by rw [arg_iff.1 h]; exact docOther_iff.2 rfl
theorem docOther_wrong {p} (a w) (d : look [] (p (.obj 1) a none [] w ab) ≠ look [] (docOtherA (.obj 1) a none [] w ab)) : ¬DocOtherLaw p := fun L => off [] (docOther_iff.1 (L _ a none [] _ w ab (arg_iff.2 rfl))) d
/-- The name is left out. -/
theorem docOther_wrong1 : ¬DocOtherLaw (fun x _ m l => docOtherA x none m l) := docOther_wrong (some (st "n")) (tell [tx "r"]) (by decide +kernel)
/-- An empty name is shown with its =. -/
theorem docOther_wrong2 : ¬DocOtherLaw (fun x a m l => do let r ← text (← docOtherA x a m l); return .str (cs "<strong></strong> = " ++ r)) := docOther_wrong (some (st "")) (tell [tx "r"]) (by decide +kernel)
/-- The object is written by str. -/
theorem docOther_wrong3 : ¬DocOtherLaw (fun x a m l => altered (renamed "self.repr" fun c => { c with fn := cs "str" }) (docOtherA x a m l)) := docOther_wrong none (tell [tx "r"]) (by decide +kernel)
/-- An exception of the repr is not passed on. -/
theorem docOther_wrong4 : ¬DocOtherLaw (fun x a m l => swallowed (docOtherA x a m l)) := docOther_wrong none (tell [KE]) (by decide +kernel)

def DocRoutineLaw (p : V → Rt (Option V) → M V) : Prop := ∀ x a (b : Rt V) w s, Arg a.name .none b.name ∧ Arg a.mod .none b.mod ∧ Arg a.funcs (.dict .nil) b.funcs ∧ Arg a.classes (.dict .nil) b.classes ∧ Arg a.methods (.dict .nil) b.methods ∧ Arg a.cl .none b.cl ∧ Arg a.homecls .none b.homecls →
  DocRoutineAt x b w s (p x a w s)
theorem docRoutine_here : DocRoutineLaw docRoutineA := fun x a b w s h => by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := b; obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  rw [arg_iff] at h1 h2 h3 h4 h5 h6 h7; simp only at h1 h2 h3 h4 h5 h6 h7; subst h1 h2 h3 h4 h5 h6 h7; exact docRoutine_iff.2 rfl
theorem docRoutine_wrong {p} (a w) (d : look [] (p (.obj 1) a w ab) ≠ look [] (docRoutineA (.obj 1) a w ab)) : ¬DocRoutineLaw p := fun L => off [] (docRoutine_iff.1 (L _ a a.fill w ab ⟨arg_iff.2 rfl, arg_iff.2 rfl, arg_iff.2 rfl, arg_iff.2 rfl, arg_iff.2 rfl, arg_iff.2 rfl, arg_iff.2 rfl⟩)) d
def rt0 : Rt (Option V) := ⟨none, none, none, none, none, none, none⟩
def plainF (spec : A) : World := tell [tx "f", no, no, no, yes, no, no, yes, spec, tx "(a)", tx "d", tx "D"]
/-- A second name in the class: all answers up to the decision -/
def secondF : World := tell [tx "f", tx "A", no, no, no, yes, tx "m", tx "m", tx "A.f", tx "A", no, no, o 1, tx "A", no, tx "(...)"]
/-- The name that is given is left out. -/
theorem docRoutine_wrong1 : ¬DocRoutineLaw (fun x a => docRoutineA x { a with name := none }) := docRoutine_wrong { rt0 with name := some (st "g") } (plainF (tx "(a)")) (by decide +kernel)
/-- Without a signature there are empty brackets. -/
theorem docRoutine_wrong2 : ¬DocRoutineLaw (fun x a => altered (renamed "self.escape" fun c => if c.args = [st "(...)"] then { c with args := [st "()"] } else c) (docRoutineA x a)) := docRoutine_wrong rt0 (plainF ok) (by decide +kernel)
/-- The methods are not given to markup. -/
theorem docRoutine_wrong3 : ¬DocRoutineLaw (fun x a => docRoutineA x { a with methods := none }) := docRoutine_wrong { rt0 with methods := some (.obj 7) } (plainF (tx "(a)")) (by decide +kernel)
/-- A second name in the class has its documentation again. -/
theorem docRoutine_wrong4 : ¬DocRoutineLaw (fun x a => do let r ← docRoutineA x a; let _ ← call "getdoc" [x]; return r) := docRoutine_wrong { rt0 with name := some (st "g"), cl := some (.obj 5) } secondF (by decide +kernel)
/-- A lambda keeps its brackets. -/
theorem docRoutine_wrong5 : ¬DocRoutineLaw (fun x a => altered (renamed "self.escape" fun c => if c.args = [st "a"] then { c with args := [st "(a)"] } else c) (docRoutineA x a)) :=
  docRoutine_wrong rt0 (tell [tx "<lambda>", no, no, no, yes, no, no, yes, tx "(a)", no, tx "a", tx "d", tx "D"]) (by decide +kernel)
/-- The class is not the home when no home is given. -/
theorem docRoutine_wrong6 : ¬DocRoutineLaw (fun x a => docRoutineA x { a with homecls := some (dflt a.homecls (.obj 9)) }) := docRoutine_wrong { rt0 with name := some (st "g"), cl := some (.obj 5) } secondF (by decide +kernel)
/-- An exception of getdoc is not passed on. -/
theorem docRoutine_wrong7 : ¬DocRoutineLaw (fun x a => swallowed (docRoutineA x a)) := docRoutine_wrong rt0 (tell [tx "f", no, no, no, yes, no, no, yes, tx "(a)", tx "(a)", KE]) (by decide +kernel)
/-- A descriptor without `__objclass__` is an error. -/
theorem docRoutine_wrong8 : ¬DocRoutineLaw (fun x a w s => match docRoutineA x a w s with | (_, s) => (.error (builtinX "AttributeError" []), s)) := docRoutine_wrong rt0 (tell [tx "f", no, yes, AE, no, no, no, no, tx "(...)", tx "d", tx "D"]) (by decide +kernel)

def DocModuleLaw (p : V → Option V → Option V → List V → M V) : Prop := ∀ x n m l w s, DocModuleAt x w s (p x n m l w s)
theorem docModule_here : DocModuleLaw docModuleA := fun _ _ _ _ _ _ => docModule_iff.2 rfl
theorem docModule_wrong {p} (w) (d : look [] (p (.obj 1) (some (st "n")) none [] w ab) ≠ look [] (docModuleA (.obj 1) (some (st "n")) none [] w ab)) : ¬DocModuleLaw p := fun L => off [] (docModule_iff.1 (L _ _ none [] w ab)) d
def vl (l : List V) : A := .ok (V.list l)
/-- The answers up to the heading, for a module a.b without a file, version, date or place, and without `__all__` -/
def headW : List A := [tx "a.b", AE, .error (typeX []), ok, no, ok, tx "H"]
def two_ (n : String) (v : Nat) : V := V.list [st n, .obj v]
/-- A module with one function, which is its own, and one name for data -/
def modW : World := tell (headW ++ [vl [], vl [], vl [two_ "f" 5], yes, yes, yes, vl [two_ "v" 6], yes, tx "d", tx "D", no, tx "F", tx "S1", tx "V", tx "S2", no, no])
/-- The name that is given is taken for the module. -/
theorem docModule_wrong1 : ¬DocModuleLaw (fun x n m l => do let r ← docModuleA x n m l; let _ ← call "name" [dflt n .none]; return r) := docModule_wrong modW (by decide +kernel)
/-- Another title for the functions. -/
theorem docModule_wrong2 : ¬DocModuleLaw (fun x n m l => altered (renamed "self.bigsection" fun c => if c.args.head? = some (st "Functions") then { c with args := st "Routines" :: c.args.tail } else c) (docModuleA x n m l)) := docModule_wrong modW (by decide +kernel)
/-- The classes are not given to the document of a function. -/
theorem docModule_wrong3 : ¬DocModuleLaw (fun x n m l => shorter "self.document" (docModuleA x n m l)) := docModule_wrong modW (by decide +kernel)
/-- The data are left out. -/
theorem docModule_wrong4 : ¬DocModuleLaw (fun x _ _ _ => altered (renamed "inspect.getmembers" fun c => if c.args.getLast? = some (.meth (cs "isdata")) then { c with args := c.args.dropLast } else c) (docModule x)) := docModule_wrong modW (by decide +kernel)
/-- A module without a file is an error. -/
theorem docModule_wrong5 : ¬DocModuleLaw (fun x _ _ _ => do let _ ← readP x "__name__"; let _ ← tryX (readP x "__all__") ["AttributeError"] fun _ => return .none; call "inspect.getabsfile" [x]) := docModule_wrong modW (by decide +kernel)
/-- An exception is not passed on. -/
theorem docModule_wrong6 : ¬DocModuleLaw (fun x n m l => swallowed (docModuleA x n m l)) := docModule_wrong (tell [KE]) (by decide +kernel)
def ModuleItemLaw (p : V → M V) : Prop := ∀ t w s, ModuleItem t w s (p t w s)
theorem moduleItem_here : ModuleItemLaw moduleItem := fun _ _ _ => moduleItem_iff.2 rfl
/-- The name is taken for the module. -/
theorem moduleItem_wrong1 : ¬ModuleItemLaw (fun t => do let (n, _) ← pair t; call "self.modulelink" [n]) := fun L => off [] (moduleItem_iff.1 (L (V.list [.int 1, .int 2]) w0 ab)) (by decide +kernel)

def DocClassLaw (p : V → Cls (Option V) → List V → M V) : Prop := ∀ x a l (b : Cls V) w s, Arg a.name .none b.name ∧ Arg a.mod .none b.mod ∧ Arg a.funcs (.dict .nil) b.funcs ∧ Arg a.classes (.dict .nil) b.classes → DocClassAt x b w s (p x a l w s)
theorem docClass_here : DocClassLaw docClassA := fun x a l b w s h => by
  obtain ⟨b1, b2, b3, b4⟩ := b; obtain ⟨h1, h2, h3, h4⟩ := h
  rw [arg_iff] at h1 h2 h3 h4; simp only at h1 h2 h3 h4; subst h1 h2 h3 h4; exact docClass_iff.2 rfl
theorem docClass_wrong {p} (a w) (d : look [] (p (.obj 1) a [] w ab) ≠ look [] (docClassA (.obj 1) a [] w ab)) : ¬DocClassLaw p := fun L => off [] (docClass_iff.1 (L _ a [] a.fill w ab ⟨arg_iff.2 rfl, arg_iff.2 rfl, arg_iff.2 rfl, arg_iff.2 rfl⟩)) d
def cl0 : Cls (Option V) := ⟨none, none, none, none⟩
def objectV : V := .meth (cs "object")
def quadV (n k : String) (c : V) (v : V) : V := V.list [st n, st k, c, v]
/-- A class A with a method f of its own, and its end -/
def clsW (k : String) (get : A) : World := tell [tx "A", vl [], vl [.obj 1, objectV], vl [quadV "f" k (.obj 1) (.int 3)], yes, AE, .ok .nil, get, tx "F", ok, tx "d", tx "D", tx "S"]
/-- The name that is given is left out. -/
theorem docClass_wrong1 : ¬DocClassLaw (fun x a l => docClassA x { a with name := none } l) := docClass_wrong { cl0 with name := some (st "B") } (clsW "method" (o 6)) (by decide +kernel)
/-- An attribute that cannot be had is an error. -/
theorem docClass_wrong2 : ¬DocClassLaw (fun x a l => altered (renamed "self.docdata" fun c => { c with fn := cs "self.document" }) (docClassA x a l)) := docClass_wrong cl0 (clsW "method" AE) (by decide +kernel)
/-- The home of a method is not given to its document. -/
theorem docClass_wrong3 : ¬DocClassLaw (fun x a l => shorter "self.document" (docClassA x a l)) := docClass_wrong cl0 (clsW "method" (o 6)) (by decide +kernel)
/-- The width of the section is 6. -/
theorem docClass_wrong4 : ¬DocClassLaw (fun x a l => altered (renamed "self.section" fun c => { c with args := c.args.map fun v => if v = .int 3 then .int 6 else v }) (docClassA x a l)) := docClass_wrong cl0 (clsW "method" (o 6)) (by decide +kernel)
/-- An attribute of another kind is left out without an error. -/
theorem docClass_wrong5 : ¬DocClassLaw (fun x a l => swallowed (docClassA x a l)) := docClass_wrong cl0 (clsW "other" (o 6)) (by decide +kernel)
/-- The functions are not given to the document. -/
theorem docClass_wrong6 : ¬DocClassLaw (fun x a l => docClassA x { a with funcs := none } l) := docClass_wrong { cl0 with funcs := some (.obj 8) } (clsW "method" (o 6)) (by decide +kernel)

def IndexLaw (p : V → Option V → M V) : Prop := ∀ d a b w s, Arg a .none b → IndexAt d b w s (p d a w s)
theorem index_here : IndexLaw indexA := fun _ _ _ _ _ h => by rw [arg_iff.1 h]; exact index_iff.2 rfl
theorem index_wrong {p} (a w) (d : look [] (p (st "/a") a w ab) ≠ look [] (indexA (st "/a") a w ab)) : ¬IndexLaw p := fun L => off [] (index_iff.1 (L _ a _ w ab (arg_iff.2 rfl))) d
def pk (n : T) : V := V.list [.none, .str n, .bool false]
/-- The dict that is given is left out. -/
theorem index_wrong1 : ¬IndexLaw (fun d _ => indexA d none) := index_wrong (some (.obj 3)) (tell [vl [pk (cs "a")], yes, ok, tx "c", tx "b"]) (by decide +kernel)
/-- The modules stay in the order of the directory. -/
theorem index_wrong2 : ¬IndexLaw (fun d a => altered (renamed "self.multicolumn" fun c => { c with args := match c.args with | l :: r => V.list ((l.members.getD []).reverse) :: r | l => l }) (indexA d a)) := index_wrong none (tell [vl [pk (cs "b"), pk (cs "a")], tx "c", tx "b"]) (by decide +kernel)
/-- A name with a surrogate is an error. -/
theorem index_wrong3 : ¬IndexLaw (fun d a w s => match indexA d a w s with | (_, s) => (.error RT, s)) := index_wrong none (tell [vl [pk [0xD800]], tx "c", tx "b"]) (by decide +kernel)
/-- Another class for the section. -/
theorem index_wrong4 : ¬IndexLaw (fun d a => altered (renamed "self.bigsection" fun c => { c with args := c.args.map fun v => if v = st "index" then st "title" else v }) (indexA d a)) := index_wrong none (tell [vl [], tx "c", tx "b"]) (by decide +kernel)
/-- An exception is not passed on. -/
theorem index_wrong5 : ¬IndexLaw (fun d a => swallowed (indexA d a)) := index_wrong none (tell [KE]) (by decide +kernel)

/-! ### The statements -/
def HtmlReprHere : Prop := HtmlReprInitLaw htmlReprInit ∧ EscapeLaw escape ∧ HtmlReprLaw htmlRepr ∧ Repr1Law repr1 ∧ ReprStringLaw reprString ∧ ReprInstanceLaw reprInstance
theorem htmlReprHere : HtmlReprHere := ⟨htmlReprInit_here, escape_here, htmlRepr_here, repr1_here, reprString_here, reprInstance_here⟩
def HtmlPartsHere : Prop := PageLaw page ∧ HeadingLaw headingA ∧ SectionLaw sectionA ∧ BigSectionLaw bigSection ∧ PreformatLaw preformat ∧ MulticolumnLaw multicolumn ∧ GreyLaw grey
theorem htmlPartsHere : HtmlPartsHere := ⟨page_here, heading_here, section_here, bigSection_here, preformat_here, multicolumn_here, grey_here⟩
def HtmlLinksHere : Prop := NameLinkLaw nameLink ∧ ClassLinkLaw classLink ∧ ParentLinkLaw parentLink ∧ ModuleLinkLaw moduleLink ∧ ModPkgLinkLaw modPkgLink ∧ FileLinkLaw fileLink ∧ MarkupLaw markupS
theorem htmlLinksHere : HtmlLinksHere := ⟨nameLink_here, classLink_here, parentLink_here, moduleLink_here, modPkgLink_here, fileLink_here, markup_here⟩
def HtmlDocsHere : Prop := FormatTreeLaw formatTreeA ∧ FormatValueLaw formatValue ∧ DocRoutineLaw docRoutineA ∧ DocDataLaw docDataA ∧ DocOtherLaw docOtherA
theorem htmlDocsHere : HtmlDocsHere := ⟨formatTree_here, formatValue_here, docRoutine_here, docData_here, docOther_here⟩
def HtmlPagesHere : Prop := DocModuleLaw docModuleA ∧ ModuleItemLaw moduleItem ∧ DocClassLaw docClassA ∧ IndexLaw indexA
theorem htmlPagesHere : HtmlPagesHere := ⟨docModule_here, moduleItem_here, docClass_here, index_here⟩
end PyLean.TextLibs.Pdb.Out.Dt.Pd
