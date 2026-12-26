import PyLean.TextLibs.CsvSniff

/-!
`Sniffer._guess_quote_and_delimiter` and `Sniffer._guess_delimiter`, `Lib/csv.py:276-463`, CPython 3.15.2, called on their
own: `self.preferred` is a parameter, and the results that `CsvSniff.lean` merges are apart: no delimiter is `None` or `''`,
and `skipinitialspace` is `0` or a `bool`. The loops are those of `CsvSniff.lean`.

A regular expression is not run here: an `Engine` says what `findall` and `finditer` give for a pattern, and is any
function. `reEngine` is that of the `re` model, which the difftest uses.

Limits: the sample is a `str`, `delimiters` is a `str` or `None`, and `self.preferred` is a list of `str`.
-/

namespace PyLean.TextLibs.Csv

open PyLean PyLean.TextLibs

def cps (s : String) : List Nat := s.toList.map Char.toNat

/-- `skipinitialspace` as it is returned: a `bool`, or the `0` of a sample without a delimiter. -/
inductive Skip where
  | bool (b : Bool)
  | zero
  deriving DecidableEq, Repr

structure Engine where
  /-- `re.compile(p, re.DOTALL | re.MULTILINE).findall(data)`. -/
  findall : List Nat → List Nat → Py (List Re.FindItem)
  /-- `m[1]` for each `m` in `re.compile(p, re.MULTILINE).finditer(data)`. -/
  group1 : List Nat → List Nat → Py (List (List Nat))

structure Guess where
  quotechar : List Nat
  doublequote : Bool
  /-- `None`, or a `str`. -/
  delimiter : Option (List Nat)
  skip : Skip
  deriving DecidableEq, Repr

def body : String := "(?:(?P=quote){2}|(?!(?P=quote)).)*+"

/-- The four patterns, `Lib/csv.py:294-297`, each with the positions of the groups `quote`, `delim` and `space` in an item of
`findall`; the last has no `delim` and no `space`. -/
def quotePatterns : List (List Nat × Nat × Option Nat × Option Nat) :=
  [(cps ("(?P<delim>[^\\w\\n\"\\'])(?P<space> ?)(?P<quote>[\"\\'])" ++ body ++ "(?P=quote)(?P=delim)"), 2, some 0, some 1),
   (cps ("(?:^|\\n)(?P<quote>[\"\\'])" ++ body ++ "(?P=quote)(?P<delim>[^\\w\\n\"\\'])(?P<space> ?)"), 0, some 1, some 2),
   (cps ("(?P<delim>[^\\w\\n\"\\'])(?P<space> ?)(?P<quote>[\"\\'])" ++ body ++ "(?P=quote)(?:$|\\n)"), 2, some 0, some 1),
   (cps ("(?:^|\\n)(?P<quote>[\"\\'])" ++ body ++ "(?P=quote)(?:$|\\n)"), 0, none, none)]

/-- `dq_regexp`, `Lib/csv.py:346-353`. -/
def fieldPattern (delim quote : List Nat) : List Nat :=
  cps "(?:(?<=" ++ Re.escape delim ++ cps ")|^)" ++ (if delim = cps " " then [] else cps " *+") ++ quote ++
    cps "((?:" ++ quote ++ quote ++ cps "|[^" ++ quote ++ cps "]++)*+)" ++ quote ++ cps "(?:" ++ Re.escape delim ++ cps "|$)"

/-- `Lib/csv.py:329-358`, after the matches are counted. -/
def guessFinish (E : Engine) (data : List Nat) (g : GQ) : Py Guess := do
  if g.quotes.isEmpty then throw (.valueError "max() iterable argument is empty")
  let quotechar := maxKey g.quotes
  let (delim, skip) :=
    if !g.delims.isEmpty then
      let d := maxKey g.delims
      (if d = cps "\n" then [] else d, Skip.bool ((g.delims.lookup d).getD 0 == g.spaces))
    else ([], Skip.zero)
  let doublequote ←
    if !delim.isEmpty then do
      let ms ← E.group1 (fieldPattern delim quotechar) data
      pure (ms.any (isInfix (quotechar ++ quotechar)))
    else pure false
  return ⟨quotechar, doublequote, some delim, skip⟩

/-- `Lib/csv.py:293-307`: the first pattern that finds anything. -/
def guessFrom (E : Engine) (data : List Nat) (delimiters : Option (List Nat)) :
    List (List Nat × Nat × Option Nat × Option Nat) → Py Guess
  | [] => .ok ⟨[], false, none, .zero⟩
  | (r, qi, di, si) :: rest => do
    let ms ← E.findall r data
    if ms.isEmpty then guessFrom E data delimiters rest
    else guessFinish E data (tally delimiters qi di si ms {})

/-- `_guess_quote_and_delimiter(data, delimiters)`. -/
def guessQuoteAndDelimiter (E : Engine) (data : List Nat) (delimiters : Option (List Nat)) : Py Guess :=
  guessFrom E data delimiters quotePatterns

/-- `_guess_delimiter(data, delimiters)`: a character, or `none` for `''`. -/
def guessDelim (preferred : List (List Nat)) (sample : List Nat) (delimiters : Option (List Nat)) : Option Nat × Skip :=
  let data := (splitNL sample).filter (!·.isEmpty)
  let chunk := min 10 data.length
  match gdLoop delimiters data chunk (data.length + 1) 0 0 0 chunk [] [] [] with
  | .inl (k, s) => (some k, .bool s)
  | .inr d =>
    if d.isEmpty then (none, .zero)
    else
      let hit := if d.length > 1 then d.map (·.1) |> fun ks => preferred.findSome? fun p => ks.find? (p == [·]) else none
      match hit with
      | some k => (some k, .bool (skipOf data k))
      | none => (some (lastItem d), .bool (skipOf data (lastItem d)))

/-- The model of `re`. -/
def reEngine : Engine where
  findall p data := do Re.findall (← Re.compilePat true p (16 ||| 8)) data 0 data.length
  group1 p data := do
    let ms ← Re.scanAll (← Re.compilePat true p 8) data 0 data.length true
    pure (ms.map fun m => match Re.matchSlice data m 1 with
      | .str t => t
      | .none => [])

end PyLean.TextLibs.Csv
