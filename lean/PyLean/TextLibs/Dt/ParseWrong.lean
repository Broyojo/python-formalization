import PyLean.TextLibs.Dt.ParseLoop
import PyLean.TextLibs.Dt.ExampleWrong

/-! Wrong functions for the laws of DocTestParser, and the statements of the entries -/

namespace PyLean.TextLibs.Pdb.Out.Dt

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- The outcome, as a type with decidable equality -/
def out {α : Type} (r : R α) : X ⊕ α := match r.1 with | .ok a => .inr a | .error e => .inl e
def w0 : World := tell []

/-! ### _check_prompt_blank, _check_prefix -/
def PromptLaw (p : List T → Nat → V → Int → M V) : Prop := ∀ lines indent name lineno w s, PromptAt lines indent name lineno w s (p lines indent name lineno w s)
theorem prompt_wrong {p} (l i n k) (d : look [] (p l i n k w0 ab) ≠ look [] (checkPromptBlank l i n k w0 ab)) : ¬PromptLaw p := fun L => off [] (prompt_iff.1 (L l i n k w0 ab)) d
/-- A bare prompt, with nothing behind it, is an error. -/
theorem prompt_wrong1 : ¬PromptLaw (fun lines i name k => firstBad (fun l => l[i + 3]? != some 32) (fun l n => told "docstring" n name (cs " lacks blank after " ++ (l.drop i).take 3 ++ cs ": " ++ UnicodeObj.unicodeRepr l)) lines k) :=
  prompt_wrong [cs ">>>"] 0 (st "t") 0 (by decide +kernel)
/-- The line is counted from 0. -/
theorem prompt_wrong2 : ¬PromptLaw (fun lines i name k => checkPromptBlank lines i name (k - 1)) := prompt_wrong [cs ">>>x"] 0 (st "t") 0 (by decide +kernel)
/-- The prompt is always told as >>>. -/
theorem prompt_wrong3 : ¬PromptLaw (fun lines i name k => firstBad (fun l => decide (l.length ≥ i + 4) && l[i + 3]? != some 32) (fun l n => told "docstring" n name (cs " lacks blank after >>>: " ++ UnicodeObj.unicodeRepr l)) lines k) :=
  prompt_wrong [cs "...x"] 0 (st "t") 0 (by decide +kernel)
/-- A tab behind the prompt will do. -/
theorem prompt_wrong4 : ¬PromptLaw (fun lines i name k => checkPromptBlank (lines.map (·.map fun c => if c = 9 then 32 else c)) i name k) := prompt_wrong [cs ">>>\tx"] 0 (st "t") 0 (by decide +kernel)
def PrefixLaw (p : List T → T → V → Int → M V) : Prop := ∀ lines pre name lineno w s, PrefixAt lines pre name lineno w s (p lines pre name lineno w s)
theorem prefix_wrong {p} (l i n k) (d : look [] (p l i n k w0 ab) ≠ look [] (checkPrefix l i n k w0 ab)) : ¬PrefixLaw p := fun L => off [] (prefix_iff.1 (L l i n k w0 ab)) d
/-- An empty line is an error. -/
theorem prefix_wrong1 : ¬PrefixLaw (fun lines pre name k => firstBad (fun l => !pre.isPrefixOf l) (fun l n => told "docstring" n name (cs " has inconsistent leading whitespace: " ++ UnicodeObj.unicodeRepr l)) lines k) :=
  prefix_wrong [[]] (cs " ") (st "t") 0 (by decide +kernel)
/-- Only the first line is looked at. -/
theorem prefix_wrong2 : ¬PrefixLaw (fun lines => checkPrefix (lines.take 1)) := prefix_wrong [cs " a", cs "b"] (cs " ") (st "t") 0 (by decide +kernel)
/-- A line number of more than 4300 digits is no error of its own. -/
theorem prefix_wrong3 : ¬PrefixLaw (fun lines pre name _ => checkPrefix lines pre name 0) := prefix_wrong [cs "b"] (cs " ") (st "t") 7 (by decide +kernel)

/-! ### _min_indent -/
def MinIndentLaw (p : T → Nat) : Prop := ∀ s, MinIndentAt s (p s)
theorem min_wrong {p} (s) (d : p s ≠ minIndent s) : ¬MinIndentLaw p := fun L => d (minIndent_iff.1 (L s))
/-- The indent of the first line only -/
theorem min_wrong1 : ¬MinIndentLaw (fun s => ((splitC 10 s).filterMap indentOf).headD 0) := min_wrong (cs "  a\n b") (by decide +kernel)
/-- An empty line counts as 0. -/
theorem min_wrong2 : ¬MinIndentLaw (fun s => if [] ∈ splitC 10 s then 0 else minIndent s) := min_wrong (cs "  a\n\n  b") (by decide +kernel)
/-- A line of spaces only counts. -/
theorem min_wrong3 : ¬MinIndentLaw (fun s => match (splitC 10 s).map (fun l => (l.takeWhile (· == 32)).length) with | [] => 0 | a :: l => l.foldl min a) := min_wrong (cs "  a\n ") (by decide +kernel)

/-! ### _find_options -/
def FindLaw (p : Flags → T → V → Int → M (List (Nat × Bool))) : Prop := ∀ f src name k w s, FindOptionsAt f src name k w s (p f src name k w s)
def table : Flags := [(cs "SKIP", 16), (cs "ELLIPSIS", 8)]
theorem find_wrong {p} (src) (d : out (p table src (st "t") 4 w0 ab) ≠ out (findOptions table src (st "t") 4 w0 ab)) : ¬FindLaw p := fun L => d (by rw [findOptions_iff.1 (L table src (st "t") 4 w0 ab)])
/-- - turns an option on too. -/
theorem find_wrong1 : ¬FindLaw (fun f src n k => do return (← findOptions f src n k).map fun x => (x.1, true)) := find_wrong (cs "x # doctest: -SKIP") (by decide +kernel)
/-- A directive on a line with no example has no effect. -/
theorem find_wrong2 : ¬FindLaw (fun f src n k => if blankOrComment src = true then return [] else findOptions f src n k) := find_wrong (cs "# doctest: +SKIP") (by decide +kernel)
/-- The line of that error is lineno + 1. -/
theorem find_wrong3 : ¬FindLaw (fun f src n k => findOptions f src n (if blankOrComment src = true then k + 1 else k)) := find_wrong (cs "# doctest: +SKIP") (by decide +kernel)
/-- An unknown option is passed over. -/
theorem find_wrong4 : ¬FindLaw (fun f src n k => tryX (findOptions f src n k) ["ValueError"] fun _ => return []) := find_wrong (cs "x # doctest: +BAD") (by decide +kernel)
/-- The commas do not divide the options. -/
theorem find_wrong5 : ¬FindLaw (fun f src n k => findOptions f (src.map fun c => if c = 44 then 95 else c) n k) := find_wrong (cs "x # doctest: +SKIP,+ELLIPSIS") (by decide +kernel)

/-! ### _parse_example -/
def ParsedLaw (p : Flags → T → T → T → V → Int → M Parsed) : Prop := ∀ f i src want name k w s, ParsedAt f i src want name k w s (p f i src want name k w s)
theorem parsed_wrong {p} (i src want) (d : out (p table i src want (st "t") 4 w0 ab) ≠ out (parseExample table i src want (st "t") 4 w0 ab)) : ¬ParsedLaw p := fun L => d (by rw [parsed_iff.1 (L table i src want (st "t") 4 w0 ab)])
/-- There is never a message. -/
theorem parsed_wrong1 : ¬ParsedLaw (fun f i a b n k => do return { (← parseExample f i a b n k) with excMsg := none }) := parsed_wrong [] (cs ">>> x") (cs "Traceback (most recent call last):\n  File\nE: a\n") (by decide +kernel)
/-- The last line of want is always taken off. -/
theorem parsed_wrong2 : ¬ParsedLaw (fun f i a b n k => parseExample f i a (joinC 10 (splitC 10 b).dropLast) n k) := parsed_wrong [] (cs ">>> x") (cs "1\n2") (by decide +kernel)
/-- The lines of want are counted from the first line of the source. -/
theorem parsed_wrong3 : ¬ParsedLaw (fun f i a b n k => do
    let _ ← checkPrefix (splitC 10 b) i n k
    parseExample f i a b n k) := parsed_wrong (cs " ") (cs " >>> x") (cs "1\n") (by decide +kernel)
/-- The blank behind the prompt stays in the source. -/
theorem parsed_wrong4 : ¬ParsedLaw (fun f i a b n k => do return { (← parseExample f i a b n k) with source := joinC 10 ((splitC 10 a).map (·.drop (i.length + 3))) }) := parsed_wrong [] (cs ">>> x") [] (by decide +kernel)

/-! ### parse, get_examples, get_doctest -/
/-- A name that is left out is '<string>'. -/
def ParseLaw (p : Flags → T → Option V → M (List Item)) : Prop := ∀ f t x name, Arg x (.str (cs "<string>")) name → ∀ w s, ParseAt f t name w s (p f t x w s)
theorem parse_wrong {p} (t x) (d : out (p table t x w0 ab) ≠ out (parseA table t x w0 ab)) : ¬ParseLaw p := fun L => d (by rw [parse_iff.1 (L table t x _ (arg_iff.2 rfl) w0 ab)]; rfl)
/-- The name is '?' when it is left out. -/
theorem parse_wrong1 : ¬ParseLaw (fun f t x => parse f t (dflt x (st "?"))) := parse_wrong (cs ">>>x") none (by decide +kernel)
/-- The indent that all lines have is not taken off. -/
theorem parse_wrong2 : ¬ParseLaw (fun f t x => parseLoop f (dflt x (st "<string>")) 0 (joinC 10 (blocks 9 [] (splitC 10 t)).2) (blocks 9 [] (splitC 10 t)).1 0) := parse_wrong (cs "  a\n  >>> x\n") none (by decide +kernel)
/-- An example that is a comment only stays in the list. -/
def keepLoop (f : Flags) (name : V) (left : T) : List Block → Int → M (List Item)
  | [], _ => return [.text left]
  | b :: r, k => do
    let p ← parseExample f (spaces b.indent) (joinC 10 b.source) (ended10 b.want) name (k + b.before.length)
    return .text (ended10 b.before) :: .example (ended p.source) (if p.want = [] then [] else ended p.want) (p.excMsg.map ended) (k + b.before.length) b.indent p.options :: (← keepLoop f name left r (k + b.before.length + b.source.length + b.want.length))
def keepAll (f : Flags) (t : T) (x : Option V) : M (List Item) :=
  let l := splitC 10 (expandTabs 0 t)
  keepLoop f (dflt x (st "<string>")) (joinC 10 (blocks l.length [] l).2) (blocks l.length [] l).1 0
theorem parse_wrong3 : ¬ParseLaw keepAll := parse_wrong (cs ">>> # c\n") none (by decide +kernel)
/-- The lines are counted from 1. -/
theorem parse_wrong4 : ¬ParseLaw (fun f t x => do return (← parseA f t x).map fun | .example a b c n i o => .example a b c (n + 1) i o | .text t => .text t) := parse_wrong (cs "a\n>>> x\n1\n") none (by decide +kernel)
/-- A tab is one space. -/
theorem parse_wrong5 : ¬ParseLaw (fun f t => parseA f (t.map fun c => if c = 9 then 32 else c)) := parse_wrong (cs "a\n\t>>> x\n") none (by decide +kernel)
def ExamplesLaw (p : Flags → T → Option V → M (List Item)) : Prop := ∀ f t x name, Arg x (.str (cs "<string>")) name → ∀ w s, GetExamplesAt f t name w s (p f t x w s)
theorem examples_wrong {p} (t x) (d : out (p table t x w0 ab) ≠ out (getExamplesA table t x w0 ab)) : ¬ExamplesLaw p := fun L => d (by rw [getExamples_iff.1 (L table t x _ (arg_iff.2 rfl) w0 ab)]; rfl)
/-- The texts stay. -/
theorem examples_wrong1 : ¬ExamplesLaw parseA := examples_wrong (cs "a") none (by decide +kernel)
/-- The name is dropped. -/
theorem examples_wrong2 : ¬ExamplesLaw (fun f t _ => getExamplesA f t none) := examples_wrong (cs ">>>x") (some (st "n")) (by decide +kernel)
/-- A text with a mistake has no examples. -/
theorem examples_wrong3 : ¬ExamplesLaw (fun f t x => tryX (getExamplesA f t x) ["ValueError"] fun _ => return []) := examples_wrong (cs ">>>x") none (by decide +kernel)
def DoctestLaw (p : Flags → T → V → V → V → V → M V) : Prop := ∀ f t g n file k w s, GetDoctestAt f t g n file k w s (p f t g n file k w s)
def w1 : World := tell [o 2]
theorem doctest_wrong {p} (t) (d : look dtNs (p table t (.obj 1) (st "n") (st "f") (.int 3) w1 ab) ≠ look dtNs (getDoctest table t (.obj 1) (st "n") (st "f") (.int 3) w1 ab)) : ¬DoctestLaw p := fun L => off dtNs (getDoctest_iff.1 (L table t (.obj 1) (st "n") (st "f") (.int 3) w1 ab)) d
/-- The docstring is not kept. -/
theorem doctest_wrong1 : ¬DoctestLaw (fun f t g n file k => clAfter (getDoctest f t g n file k) [("self.docstring", .none)]) := doctest_wrong (cs "a") (by decide +kernel)
/-- The examples do not get the name. -/
theorem doctest_wrong2 : ¬DoctestLaw (fun f t g n file k => do let _ ← getExamplesA f t none; getDoctest f t g n file k) := doctest_wrong (cs ">>>x") (by decide +kernel)
/-- The name and the file are exchanged. -/
theorem doctest_wrong3 : ¬DoctestLaw (fun f t g n file k => getDoctest f t g file n k) := doctest_wrong (cs "a") (by decide +kernel)

/-! ### The statements of the entries -/
def ChecksHere : Prop := PromptLaw checkPromptBlank ∧ PrefixLaw checkPrefix ∧ MinIndentLaw minIndent
theorem checksHere : ChecksHere := ⟨fun _ _ _ _ _ _ => prompt_iff.2 rfl, fun _ _ _ _ _ _ => prefix_iff.2 rfl, fun _ => minIndent_iff.2 rfl⟩
def PiecesHere : Prop := FindLaw findOptions ∧ ParsedLaw parseExample
theorem piecesHere : PiecesHere := ⟨fun _ _ _ _ _ _ => findOptions_iff.2 rfl, fun _ _ _ _ _ _ _ _ => parsed_iff.2 rfl⟩
def ParserHere : Prop := ParseLaw parseA ∧ ExamplesLaw getExamplesA ∧ DoctestLaw getDoctest
theorem parserHere : ParserHere := ⟨fun _ _ _ _ h _ _ => by rw [arg_iff.1 h]; exact parse_iff.2 rfl, fun _ _ _ _ h _ _ => by rw [arg_iff.1 h]; exact getExamples_iff.2 rfl, fun _ _ _ _ _ _ _ _ => getDoctest_iff.2 rfl⟩
end PyLean.TextLibs.Pdb.Out.Dt
