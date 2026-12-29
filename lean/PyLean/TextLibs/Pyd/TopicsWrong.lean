import PyLean.TextLibs.Pyd.Topics

/-! Wrong functions for the laws of Topics.lean, and the statement of the entry -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

def two (l : String) (x : String) : V := V.list [st l, st x]
/-- A Helper with small tables; out is its output. -/
def helpS (out : V) : S := have_ [("self._output", out), ("self.symbols", Pdb.Out.dictV [(cs "+", st "OP a b"), (cs "@", st "def")]), ("self.keywords", Pdb.Out.dictV [(cs "None", st ""), (cs "if", two "if" "TRUTH"), (cs "elif", st "if")]),
  ("self.topics", Pdb.Out.dictV [(cs "OP", two "ops" ""), (cs "if", two "topic" "")])]

def HelperHelpLaw (p : V → Option V → M V) : Prop := ∀ r x c, Arg x (.bool false) c → ∀ w s, HelperHelpAt r c w s (p r x w s)
theorem helperHelp_here : HelperHelpLaw helperHelpA := fun _ _ _ h _ _ => by rw [arg_iff.1 h]; exact helperHelp_iff.2 rfl
theorem helperHelp_wrong {p} (r : V) (x w) (d : look [] (p r x w (helpS .none)) ≠ look [] (helperHelpA r x w (helpS .none))) : ¬HelperHelpLaw p := fun L => law_wrong (fun _ _ _ => helperHelp_iff) [] w (helpS .none) d (L r x _ (arg_iff.2 rfl) w (helpS .none))
/-- is_cli is not handed on. -/
theorem helperHelp_wrong1 : ¬HelperHelpLaw (fun r _ => helperHelpA r none) := helperHelp_wrong (st "a") (some (.bool true)) (tell []) (by decide +kernel)
/-- None is documented as a keyword. -/
theorem helperHelp_wrong2 : ¬HelperHelpLaw (fun r x => if r = st "None" then do let _ ← call "self.showtopic" [r]; let _ ← say [10]; return .none else helperHelpA r x) := helperHelp_wrong (st "None") none (tell []) (by decide +kernel)
/-- All behind modules is the word. -/
theorem helperHelp_wrong3 : ¬HelperHelpLaw (fun r x => altered (renamed "self.listmodules" fun c => if c.args = [st "a"] then { c with args := [st "a b"] } else c) (helperHelpA r x)) := helperHelp_wrong (st "modules a b") none (tell []) (by decide +kernel)
/-- The white space counts. -/
theorem helperHelp_wrong4 : ¬HelperHelpLaw (fun r x => if r = st " if" then do let _ ← helpOn r (dflt x (.bool false)); let _ ← say [10]; return .none else helperHelpA r x) := helperHelp_wrong (st " if") none (tell []) (by decide +kernel)
/-- The empty text gives no help. -/
theorem helperHelp_wrong5 : ¬HelperHelpLaw (fun r x => if r = st "" then do let _ ← say [10]; return .none else helperHelpA r x) := helperHelp_wrong (st "") none (tell []) (by decide +kernel)
/-- The last line end is written also behind an error. -/
theorem helperHelp_wrong6 : ¬HelperHelpLaw (fun r x => finally_ (do let _ ← helpBody r (dflt x (.bool false)); return .none) (do let _ ← say [10]; return ())) := helperHelp_wrong (st "a") none (tell [KE, o 2, o 3]) (by decide +kernel)

def HelperListLaw (p : V → Option Int → Option Int → M V) : Prop := ∀ i a b c d, Arg a 4 c → Arg b 80 d → ∀ w s, HelperListAt i c d w s (p i a b w s)
theorem helperList_here : HelperListLaw helperListA := fun _ _ _ _ _ h1 h2 _ _ => by rw [arg_iff.1 h1, arg_iff.1 h2]; exact helperList_iff.2 rfl
/-- A world where each output and each method is there -/
def outW : World := ⟨fun c s => (.ok (if c.fn = cs "self.output" then .obj 1 else if c.fn = cs "getattr" then .obj 2 else .none), s.attrs), fun _ _ => ([], none)⟩
def abc : V := V.list [st "c", st "a", st "b"]
theorem abc_run (a b) : helperListA abc a b outW ab = listRows [cs "a", cs "b", cs "c"] (dflt a 4) (dflt b 80) outW ab := by
  have h : [cs "a", cs "b", cs "c"] = Op.sortT [cs "c", cs "a", cs "b"] := ordered_iff.1 ⟨by decide +kernel, by decide +kernel⟩
  show listRows (Op.sortT [cs "c", cs "a", cs "b"]) _ _ _ _ = _
  rw [h]
theorem helperList_wrong {p} (a b) (d : look [] (p abc a b outW ab) ≠ look [] (listRows [cs "a", cs "b", cs "c"] (dflt a 4) (dflt b 80) outW ab)) : ¬HelperListLaw p := fun L =>
  law_wrong (fun _ _ _ => helperList_iff) [] outW ab (by rw [← abc_run] at d; exact d) (L abc a b _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) outW ab)
/-- The names in order, by insertion -/
def ins (x : T) : List T → List T | [] => [x] | y :: l => if x ≤ y then x :: y :: l else y :: ins x l
def inRow (i : V) : M (List T) := do return (← textsM i).foldr ins []
/-- The names stay in their order. -/
theorem helperList_wrong1 : ¬HelperListLaw (fun i a b => do listRows (← textsM i) (dflt a 4) (dflt b 80)) := helperList_wrong none none (by decide +kernel)
/-- There are three columns. -/
theorem helperList_wrong2 : ¬HelperListLaw (fun i a b => do listRows (← inRow i) (dflt a 3) (dflt b 80)) := helperList_wrong none (some 12) (by decide +kernel)
/-- The names go along the rows. -/
theorem helperList_wrong3 : ¬HelperListLaw (fun i a b => do
    let l ← inRow i; let n := (dflt a 4).toNat
    eachP (fun row => do let _ ← eachP (fun col => match l[row * n + col]? with | some x => (do let _ ← say x; if col < n - 1 then say (List.replicate ((dflt b 80).toNat / n - x.length) 32) else return .none) | none => return .none) (List.range n); let _ ← say [10]; return .none) (List.range ((l.length + n - 1) / n))) :=
  helperList_wrong (some 2) (some 6) (by decide +kernel)
/-- No columns give nothing. -/
theorem helperList_wrong4 : ¬HelperListLaw (fun i a b => do let l ← inRow i; tryX (listRows l (dflt a 4) (dflt b 80)) ["ZeroDivisionError"] fun _ => return .none) := helperList_wrong (some 0) none (by decide +kernel)
/-- A long name is not followed by a blank. -/
theorem helperList_wrong5 : ¬HelperListLaw (fun i a b w s => match (do listRows (← inRow i) (dflt a 4) (dflt b 80) : M V) w s with | (r, s) => (r, { s with log := s.log.filter fun c => c.args != [.obj 2, st " "] })) := helperList_wrong none (some 1) (by decide +kernel)

def NamesLaw (t n : String) (kw : List (T × V)) (p : M V) : Prop := ∀ w s, ListNames t n kw w s (p w s)
theorem names_wrong {t : String} {n kw} {p : M V} (d : look [] (p outW (helpS .none)) ≠ look [] (listNames (cs t) n kw outW (helpS .none))) : ¬NamesLaw t n kw p := fun L => law_wrong (fun _ _ _ => listNames_iff) [] outW (helpS .none) d (L outW (helpS .none))
def ListKeywordsLaw (p : M V) : Prop := NamesLaw "\nHere is a list of the Python keywords.  Enter any keyword to get more help.\n\n" "keywords" [] p
def ListSymbolsLaw (p : M V) : Prop := NamesLaw "\nHere is a list of the punctuation symbols which Python assigns special meaning\nto. Enter any symbol to get more help.\n\n" "symbols" [] p
def ListTopicsLaw (p : M V) : Prop := NamesLaw "\nHere is a list of available topics.  Enter any topic name to get more help.\n\n" "topics" [(cs "columns", .int 3)] p
theorem listKeywords_here : ListKeywordsLaw listKeywords := fun _ _ => listNames_iff.2 rfl
theorem listSymbols_here : ListSymbolsLaw listSymbols := fun _ _ => listNames_iff.2 rfl
theorem listTopics_here : ListTopicsLaw listTopics := fun _ _ => listNames_iff.2 rfl
/-- The topics are listed. -/
theorem listKeywords_wrong1 : ¬ListKeywordsLaw (listNames keywordsText "topics" []) := names_wrong (by decide +kernel)
/-- The text of the symbols stands before them. -/
theorem listKeywords_wrong2 : ¬ListKeywordsLaw (listNames symbolsText "keywords" []) := names_wrong (by decide +kernel)
/-- There are three columns. -/
theorem listKeywords_wrong3 : ¬ListKeywordsLaw (listNames keywordsText "keywords" [(cs "columns", .int 3)]) := names_wrong (by decide +kernel)
/-- The keywords are listed. -/
theorem listSymbols_wrong1 : ¬ListSymbolsLaw (listNames symbolsText "keywords" []) := names_wrong (by decide +kernel)
/-- No text stands before them. -/
theorem listSymbols_wrong2 : ¬ListSymbolsLaw (do let _ ← call "self.list" [keysV (← Pdb.Out.namesM (← hp "symbols"))]; return .none) := names_wrong (by decide +kernel)
/-- There are three columns. -/
theorem listSymbols_wrong3 : ¬ListSymbolsLaw (listNames symbolsText "symbols" [(cs "columns", .int 3)]) := names_wrong (by decide +kernel)
/-- There are four columns. -/
theorem listTopics_wrong1 : ¬ListTopicsLaw (listNames topicsText "topics" []) := names_wrong (by decide +kernel)
/-- The keywords are listed. -/
theorem listTopics_wrong2 : ¬ListTopicsLaw (listNames topicsText "keywords" [(cs "columns", .int 3)]) := names_wrong (by decide +kernel)
/-- An error is passed over. -/
theorem listTopics_wrong3 : ¬ListTopicsLaw (swallowed listTopics) := fun L => law_wrong (fun _ _ _ => listNames_iff) [] (tell [KE]) ab (by decide +kernel) (L (tell [KE]) ab)

def ShowTopicLaw (p : V → Option V → M V) : Prop := ∀ t x m, Arg x (.str []) m → ∀ w s, ShowTopicAt t m w s (p t x w s)
theorem showTopic_here : ShowTopicLaw showTopicA := fun _ _ _ h _ _ => by rw [arg_iff.1 h]; exact showTopic_iff.2 rfl
theorem showTopic_wrong {p} (t : V) (x) (out : V) (w) (d : look [] (p t x w (helpS out)) ≠ look [] (showTopicA t x w (helpS out))) : ¬ShowTopicLaw p := fun L => law_wrong (fun _ _ _ => showTopic_iff) [] w (helpS out) d (L t x _ (arg_iff.2 rfl) w (helpS out))
/-- The module, its table, the text -/
def textW (l : List A) : World := tell ([o 2, o 3, o 4, tx " text "] ++ l)
/-- A keyword comes before a topic of this name. -/
theorem showTopic_wrong1 : ¬ShowTopicLaw (fun t x => altered (renamed "getitem" fun c => { c with args := [.obj 4, st "if"] }) (showTopicA t x)) := showTopic_wrong (st "if") none .none (textW []) (by decide +kernel)
/-- An alias loses the other topics. -/
theorem showTopic_wrong2 : ¬ShowTopicLaw (fun t x => altered (renamed "self.showtopic" fun c => { c with args := c.args.take 1 }) (showTopicA t x)) := showTopic_wrong (st "elif") (some (st "a")) .none (tell [o 2]) (by decide +kernel)
/-- A label without a text is a KeyError. -/
theorem showTopic_wrong3 : ¬ShowTopicLaw (fun t x w s => match showTopicA t x w s with | (r, u) => if u.log.length = 7 then (.error (builtinX "KeyError" ["LookupError"]), u) else (r, u)) := showTopic_wrong (st "OP") none .none (tell [o 2, o 3, o 4, .error (builtinX "KeyError" ["LookupError"]), o 5, o 6]) (by decide +kernel)
/-- The text goes to the pager also when there is an output. -/
theorem showTopic_wrong4 : ¬ShowTopicLaw (fun t x w s => match showTopicA t x w { s with attrs := fun n => if n = cs "self._output" then some .none else s.attrs n } with | (r, u) => (r, { u with attrs := s.attrs })) := showTopic_wrong (st "OP") none (.obj 9) (textW [o 5, o 6]) (by decide +kernel)
/-- The lines have 70 characters. -/
theorem showTopic_wrong5 : ¬ShowTopicLaw (fun t x => altered (renamed "textwrap.wrap" fun c => { c with args := c.args.take 1 ++ [.int 70] }) (showTopicA t x)) := showTopic_wrong (st "OP") (some (st "a")) .none (textW [vl [st "x"]]) (by decide +kernel)
/-- Without the module it is an ImportError. -/
theorem showTopic_wrong6 : ¬ShowTopicLaw (fun t x => do let _ ← call "import pydoc_data.topics"; altered (fun c => c) (showTopicA t x)) := showTopic_wrong (st "OP") none .none (tell [IE, o 2, o 3]) (by decide +kernel)
def GetTopicLaw (p : V → Option V → M V) : Prop := ∀ t x m, Arg x (.str []) m → ∀ w s, GetTopicAt t m w s (p t x w s)
theorem getTopic_here : GetTopicLaw getTopicA := fun _ _ _ h _ _ => by rw [arg_iff.1 h]; exact getTopic_iff.2 rfl
theorem getTopic_wrong {p} (t : V) (x) (w) (d : look [] (p t x w (helpS .none)) ≠ look [] (getTopicA t x w (helpS .none))) : ¬GetTopicLaw p := fun L => law_wrong (fun _ _ _ => getTopic_iff) [] w (helpS .none) d (L t x _ (arg_iff.2 rfl) w (helpS .none))
/-- A missing topic gives a text. -/
theorem getTopic_wrong1 : ¬GetTopicLaw (fun t x => tryX (getTopicA t x) ["ValueError"] fun _ => return V.list [st "no documentation found", st ""]) := getTopic_wrong (st "zz") none (tell [o 2]) (by decide +kernel)
/-- The white space around the text is taken off. -/
theorem getTopic_wrong2 : ¬GetTopicLaw (fun t x => do let r ← getTopicA t x; return if r = V.list [st " text ", st ""] then V.list [st "text", st ""] else r) := getTopic_wrong (st "OP") none (textW []) (by decide +kernel)
/-- The other topics that are given are dropped. -/
theorem getTopic_wrong3 : ¬GetTopicLaw (fun t _ => getTopicA t none) := getTopic_wrong (st "OP") (some (st "a")) (textW []) (by decide +kernel)
/-- An alias is shown, and not given. -/
theorem getTopic_wrong4 : ¬GetTopicLaw (fun t x => altered (renamed "self._gettopic" fun c => { c with fn := cs "self.showtopic" }) (getTopicA t x)) := getTopic_wrong (st "elif") none (tell [o 2]) (by decide +kernel)
def ShowSymbolLaw (p : V → M V) : Prop := ∀ q w s, ShowSymbolAt q w s (p q w s)
theorem showSymbol_here : ShowSymbolLaw showSymbol := fun _ _ _ => showSymbol_iff.2 rfl
theorem showSymbol_wrong {p} (q : V) (d : look [] (p q w0 (helpS .none)) ≠ look [] (showSymbol q w0 (helpS .none))) : ¬ShowSymbolLaw p := fun L => law_wrong (fun _ _ _ => showSymbol_iff) [] w0 (helpS .none) d (L q w0 (helpS .none))
/-- The other topics are dropped. -/
theorem showSymbol_wrong1 : ¬ShowSymbolLaw (fun q => altered (renamed "self.showtopic" fun c => { c with args := c.args.take 1 }) (showSymbol q)) := showSymbol_wrong (st "+") (by decide +kernel)
/-- The last blank parts them. -/
theorem showSymbol_wrong2 : ¬ShowSymbolLaw (fun q => altered (renamed "self.showtopic" fun c => if c.args = [st "OP", st "a b"] then { c with args := [st "OP a", st "b"] } else c) (showSymbol q)) := showSymbol_wrong (st "+") (by decide +kernel)
/-- A missing symbol gives nothing. -/
theorem showSymbol_wrong3 : ¬ShowSymbolLaw (fun q => tryX (showSymbol q) ["KeyError"] fun _ => return .none) := showSymbol_wrong (st "zz") (by decide +kernel)

def ListModulesLaw (p : Option V → M V) : Prop := ∀ x k, Arg x (.str []) k → ∀ w s, ListModulesAt k w s (p x w s)
theorem listModules_here : ListModulesLaw listModulesA := fun _ _ h _ _ => by rw [arg_iff.1 h]; exact listModules_iff.2 rfl
theorem listModules_wrong {p} (x w) (d : look [] (p x w ab) ≠ look [] (listModulesA x w ab)) : ¬ListModulesLaw p := fun L => law_wrong (fun _ _ _ => listModules_iff) [] w ab d (L x _ (arg_iff.2 rfl) w ab)
def cb (n : String) : V := V.list [.meth (cs "callback"), .none, st n, .none]
def scanW (l : List V) : World := tell [o 2, o 3, ok, o 4, o 5, duo (V.list l) .none]
/-- The parts of packages are listed too. -/
theorem listModules_wrong1 : ¬ListModulesLaw (fun x => altered (renamed "self.list" fun c => { c with args := [V.list [st "a", st "a.b"]] }) (listModulesA x)) := listModules_wrong none (scanW [cb "a", cb "a.b"]) (by decide +kernel)
/-- A package keeps the end of its name, and is then left out. -/
theorem listModules_wrong2 : ¬ListModulesLaw (fun x => altered (renamed "self.list" fun c => { c with args := [.nil] }) (listModulesA x)) := listModules_wrong none (scanW [cb "a.__init__"]) (by decide +kernel)
/-- A module that cannot be read is left out. -/
theorem listModules_wrong3 : ¬ListModulesLaw (fun x => altered (renamed "call" fun c => { c with kw := [] }) (listModulesA x)) := listModules_wrong none (scanW []) (by decide +kernel)
/-- A name that comes twice is listed twice. -/
theorem listModules_wrong4 : ¬ListModulesLaw (fun x => altered (renamed "self.list" fun c => { c with args := [V.list [st "a", st "a"]] }) (listModulesA x)) := listModules_wrong none (scanW [cb "a", cb "a"]) (by decide +kernel)
/-- The word is not searched for. -/
theorem listModules_wrong5 : ¬ListModulesLaw (fun _ => listModulesA none) := listModules_wrong (some (st "a")) (tell [o 2, o 3]) (by decide +kernel)
/-- A name is asked for find before it is sliced, so that 5 is an AttributeError. -/
theorem listModules_wrong6 : ¬ListModulesLaw (fun x => tryX (listModulesA x) ["TypeError"] fun _ => raise (noAttrOf (.int 5) "find")) := listModules_wrong none (scanW [V.list [.meth (cs "callback"), .none, .int 5, .none]]) (by decide +kernel)
def TopicsHere : Prop := HelperHelpLaw helperHelpA ∧ HelperListLaw helperListA ∧ ListKeywordsLaw listKeywords ∧ ListSymbolsLaw listSymbols ∧ ListTopicsLaw listTopics ∧ ShowTopicLaw showTopicA ∧ GetTopicLaw getTopicA ∧ ShowSymbolLaw showSymbol ∧
  ListModulesLaw listModulesA
theorem topicsHere : TopicsHere := ⟨helperHelp_here, helperList_here, listKeywords_here, listSymbols_here, listTopics_here, showTopic_here, getTopic_here, showSymbol_here, listModules_here⟩
end PyLean.TextLibs.Pdb.Out.Dt.Pd
