import PyLean.TextLibs.Dt.FinderLaw

/-! Lib/doctest.py: OutputChecker (:1717-1862). The frame is that of Pdb/Out.lean. The three substitutions of re.sub are written out line by line. -/

namespace PyLean.TextLibs.Pdb.Out.Dt

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- `o & m` is not 0, for m a power of 2 -/
def flagOn (o m : Int) : Bool := o / m % 2 == 1

/-! ### _toAscii (:1726-1730) -/
def hexC (d : Nat) : Nat := if d < 10 then 48 + d else 87 + d
/-- The n last hexadecimal digits of c -/
def hexN : Nat → Nat → T
  | 0, _ => []
  | n + 1, c => hexC (c / 16 ^ n % 16) :: hexN n c
def escC (c : Nat) : T := if c < 128 then [c] else if c < 256 then cs "\\x" ++ hexN 2 c else if c < 65536 then cs "\\u" ++ hexN 4 c else cs "\\U" ++ hexN 8 c
/-- What has no method of this name: None, a bool, an int -/
def plainOf : V → Option T | .none => some (cs "NoneType") | .bool _ => some (cs "bool") | .int _ => some (cs "int") | _ => none
def toAscii (s : V) : M V := match s with
  | .str t => return .str (t.flatMap escC)
  | s => match plainOf s with
    | some c => raise (noField c "encode")
    | none => do call "str" [← call "encode" [s, st "ASCII", st "backslashreplace"], st "ASCII"]

/-! ### check_output (:1732-1792) -/
def marker : T := cs "<BLANKLINE>"
def onLines (f : T → T) (s : T) : T := joinC 10 ((splitC 10 s).map f)
/-- `re.sub(r'(?m)^<BLANKLINE>\s*?$', '', want)` -/
def noMarkers : T → T := onLines fun l => if marker.isPrefixOf l && (l.drop 11).all UnicodeObj.isSpace then [] else l
/-- `re.sub(r'(?m)^[^\S\n]+$', '', got)` -/
def noBlanks : T → T := onLines fun l => if l.all UnicodeObj.isSpace then [] else l
def wordsOf : Nat → T → List T
  | 0, _ => []
  | n + 1, t => let t := t.dropWhile UnicodeObj.isSpace
    if t = [] then [] else t.takeWhile (fun c => !UnicodeObj.isSpace c) :: wordsOf n (t.dropWhile fun c => !UnicodeObj.isSpace c)
/-- `' '.join(s.split())` -/
def spaced (s : T) : T := joinC 32 (wordsOf (s.length + 1) s)
/-- The part behind _toAscii; each step works on what the one before it left. -/
def lastCheck (want got : T) (o : Int) : M V := do
  if flagOn o 8 = true then
    if (← call "_ellipsis_match" [.str want, .str got]).truth = true then return .bool true else return .bool false
  else return .bool false
def spaceCheck (want got : T) (o : Int) : M V :=
  if flagOn o 4 = true then if spaced got = spaced want then return .bool true else lastCheck (spaced want) (spaced got) o else lastCheck want got o
def blankCheck (want got : T) (o : Int) : M V :=
  if ¬flagOn o 2 = true then if noBlanks got = noMarkers want then return .bool true else spaceCheck (noMarkers want) (noBlanks got) o else spaceCheck want got o
def checkOutput (want got : V) (o : Int) : M V := do
  let got ← text (← call "self._toAscii" [got])
  let want ← text (← call "self._toAscii" [want])
  if got = want then return .bool true
  else if ¬flagOn o 1 = true ∧ ((got = cs "True\n" ∧ want = cs "1\n") ∨ (got = cs "False\n" ∧ want = cs "0\n")) then return .bool true
  else blankCheck want got o

/-! ### _do_a_fancy_diff (:1795-1816) and output_difference (:1818-1862) -/
/-- `s.count('\n')` -/
def countM (s : V) : M Int := match s with
  | .str t => return (t.count 10 : Nat)
  | s => match plainOf s with
    | some c => raise (noField c "count")
    | none => do number (← call "count" [s, st "\n"])
def fancyDiff (want got : V) (o : Int) : M V := do
  if ¬flagOn o 64 = true ∧ ¬flagOn o 128 = true ∧ ¬flagOn o 256 = true then return .bool false
  else if flagOn o 256 = true then return .bool true
  else if (← countM want) > 2 then return .bool (decide ((← countM got) > 2)) else return .bool false
/-- `re.sub('(?m)^[ ]*(?=\n)', BLANKLINE_MARKER, got)`: the last line has no \n behind it. -/
def markBlanks (got : T) : T := let ls := splitC 10 got
  joinC 10 (ls.dropLast.map (fun l => if l.all (· == 32) then marker else l) ++ [ls.getLast?.getD []])
def linesV (t : T) : V := V.list ((StrSearch.strSplitlines t true).map .str)
/-- `list(diff)` -/
def diffLines (want got : T) (o : Int) : M (List T × T) := do
  if flagOn o 64 = true then
    let d ← textsM (← call "difflib.unified_diff" [linesV want, linesV got] [(cs "n", .int 2)])
    return (d.drop 2, cs "unified diff with -expected +actual")
  else if flagOn o 128 = true then
    let d ← textsM (← call "difflib.context_diff" [linesV want, linesV got] [(cs "n", .int 2)])
    return (d.drop 2, cs "context diff with expected followed by actual")
  else if flagOn o 256 = true then
    let engine ← call "difflib.Differ" [] [(cs "charjunk", .meth (cs "IS_CHARACTER_JUNK"))]
    let d ← textsM (← call "compare" [engine, linesV want, linesV got])
    return (d, cs "ndiff with -expected +actual")
  else raise (builtinX "AssertionError" [] (cs "Bad diff option"))
def indentM (t : T) : M T := do text (← call "_indent" [.str t])
def difference (want got : T) (o : Int) : M V := do
  if (← call "self._do_a_fancy_diff" [.str want, .str got, .int o]).truth = true then
    let (d, kind) ← diffLines want got o
    return .str (cs "Differences (" ++ (kind ++ (cs "):\n" ++ (← indentM d.flatten))))
  else if want ≠ [] ∧ got ≠ [] then
    let a ← indentM want
    return .str (cs "Expected:\n" ++ (a ++ (cs "Got:\n" ++ (← indentM got))))
  else if want ≠ [] then return .str (cs "Expected:\n" ++ ((← indentM want) ++ cs "Got nothing\n"))
  else if got ≠ [] then return .str (cs "Expected nothing\nGot:\n" ++ (← indentM got))
  else return .str (cs "Expected nothing\nGot nothing\n")
def outputDifference (exampl : V) (got : T) (o : Int) : M V := do
  let want ← text (← readA exampl "want")
  if ¬flagOn o 2 = true then difference want (markBlanks got) o else difference want got o
end PyLean.TextLibs.Pdb.Out.Dt
