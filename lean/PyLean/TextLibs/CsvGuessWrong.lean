import PyLean.TextLibs.CsvGuessDelim

/-! Wrong guessers, each rejected by one run next to the mirror, which `guessQuote_unique` and `guessDelim_unique` allow. The
engine here gives fixed matches. -/

namespace PyLean.TextLibs.Csv

open PyLean PyLean.TextLibs

/-- The first pattern finds these matches, `(delim, space, quote)`, and one field holds this text. -/
def fixedEngine (ms : List (String × String × String)) (field : String) : Engine where
  findall r _ := .ok (if r = (quotePatterns.map (·.1)).headD [] then
    ms.map fun m => .tuple [.str (cps m.1), .str (cps m.2.1), .str (cps m.2.2)] else [])
  group1 _ _ := .ok [cps field]

def seenQuote (r : Py Guess) : Option Guess := match r with
  | .ok g => some g
  | .error _ => none

def quoteRun (f : Engine → List Nat → Option (List Nat) → Py Guess) (ms : List (String × String × String)) (field : String) :
    Option Guess := seenQuote (f (fixedEngine ms field) (cps "x") none)

/-- Nothing is ever found. -/
def guessQuoteW1 (_ : Engine) (_ : List Nat) (_ : Option (List Nat)) : Py Guess := .ok ⟨[], false, none, .zero⟩
/-- This change of the result. -/
def guessQuoteWith (g : Guess → Guess) (E : Engine) (data : List Nat) (ds : Option (List Nat)) : Py Guess :=
  match guessQuoteAndDelimiter E data ds with
  | .ok r => .ok (g r)
  | .error e => .error e
/-- `doublequote` is never seen. -/
def guessQuoteW2 := guessQuoteWith fun r => { r with doublequote := false }
/-- `skipinitialspace` is `False`. -/
def guessQuoteW3 := guessQuoteWith fun r => { r with skip := .bool false }
/-- The first match decides, not the most frequent quote and delimiter. -/
def guessQuoteW4 (E : Engine) (data : List Nat) (ds : Option (List Nat)) : Py Guess :=
  guessQuoteAndDelimiter { E with findall := fun r d => match E.findall r d with
    | .ok (m :: _) => .ok [m]
    | r => r } data ds
/-- `delimiters` is not looked at. -/
def guessQuoteW5 (E : Engine) (data : List Nat) (_ : Option (List Nat)) : Py Guess := guessQuoteAndDelimiter E data none

theorem guessQuoteW1_refuted : ¬GuessQuoteIs guessQuoteW1 := fun h =>
  absurd (congrArg (quoteRun · [(",", "", "'")] "") (guessQuote_unique h)) (by decide +kernel)
theorem guessQuoteW2_refuted : ¬GuessQuoteIs guessQuoteW2 := fun h =>
  absurd (congrArg (quoteRun · [(",", "", "'")] "a''b") (guessQuote_unique h)) (by decide +kernel)
theorem guessQuoteW3_refuted : ¬GuessQuoteIs guessQuoteW3 := fun h =>
  absurd (congrArg (quoteRun · [(",", " ", "'")] "") (guessQuote_unique h)) (by decide +kernel)
theorem guessQuoteW4_refuted : ¬GuessQuoteIs guessQuoteW4 := fun h =>
  absurd (congrArg (quoteRun · [(",", "", "'"), (";", "", "'"), (";", "", "'")] "") (guessQuote_unique h)) (by decide +kernel)
theorem guessQuoteW5_refuted : ¬GuessQuoteIs guessQuoteW5 := fun h =>
  absurd (congrArg (fun f => seenQuote (f (fixedEngine [(",", "", "'")] "") (cps "x") (some (cps ";")))) (guessQuote_unique h))
    (by decide +kernel)

/-- There is never a delimiter. -/
def guessDelimW1 (_ : List (List Nat)) (_ : List Nat) (_ : Option (List Nat)) : Option Nat × Skip := (none, .zero)
/-- `self.preferred` is not looked at. -/
def guessDelimW2 (_ : List (List Nat)) (sample : List Nat) (ds : Option (List Nat)) : Option Nat × Skip := guessDelim [] sample ds
/-- The last of `self.preferred` that is a candidate. -/
def guessDelimW3 (p : List (List Nat)) (sample : List Nat) (ds : Option (List Nat)) : Option Nat × Skip :=
  guessDelim p.reverse sample ds
/-- `delimiters` is not looked at. -/
def guessDelimW4 (p : List (List Nat)) (sample : List Nat) (_ : Option (List Nat)) : Option Nat × Skip := guessDelim p sample none
/-- Only the first line counts. -/
def guessDelimW5 (p : List (List Nat)) (sample : List Nat) (ds : Option (List Nat)) : Option Nat × Skip :=
  guessDelim p ((splitNL sample).headD []) ds

def delimRun (f : List (List Nat) → List Nat → Option (List Nat) → Option Nat × Skip) (p : List String) (s : String)
    (ds : Option String) : Option Nat := (f (p.map cps) (cps s) (ds.map cps)).1

theorem guessDelimW1_refuted : ¬GuessDelimIs guessDelimW1 := fun h =>
  absurd (congrArg (delimRun · [","] "a,b\nc,d" none) (guessDelim_unique h)) (by decide +kernel)
theorem guessDelimW2_refuted : ¬GuessDelimIs guessDelimW2 := fun h =>
  absurd (congrArg (delimRun · [","] "a,;\nc,;" none) (guessDelim_unique h)) (by decide +kernel)
theorem guessDelimW3_refuted : ¬GuessDelimIs guessDelimW3 := fun h =>
  absurd (congrArg (delimRun · [",", ";"] "a,;\nc,;" none) (guessDelim_unique h)) (by decide +kernel)
theorem guessDelimW4_refuted : ¬GuessDelimIs guessDelimW4 := fun h =>
  absurd (congrArg (delimRun · [",", ";"] "a,;\nc,;" (some ";")) (guessDelim_unique h)) (by decide +kernel)
theorem guessDelimW5_refuted : ¬GuessDelimIs guessDelimW5 := fun h =>
  absurd (congrArg (delimRun · [","] "a,b\nc;d\ne;f" none) (guessDelim_unique h)) (by decide +kernel)

end PyLean.TextLibs.Csv
