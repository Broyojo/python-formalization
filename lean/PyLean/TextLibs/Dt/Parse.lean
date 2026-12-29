import PyLean.TextLibs.Dt.Example
import PyLean.TextLibs.Pdb.CmdText

/-! Lib/doctest.py: DocTestParser (:604-832). A regular expression is written out on the lines of the text: `.` stops at a line feed only, and ^ and $ are the ends of a line, as the patterns are MULTILINE. The calls of the outside are str(name) only. -/

namespace PyLean.TextLibs.Pdb.Out.Dt

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

def spaces (n : Nat) : T := List.replicate n 32
def valueX (t : T) : X := builtinX "ValueError" [] t
/-- `for i, line in enumerate(lines): if ...: raise ...`; n is lineno+i. -/
def firstBad (bad : T → Bool) (told : T → Int → M V) : List T → Int → M V
  | [], _ => return .none
  | l :: r, n => if bad l = true then told l (n + 1) else firstBad bad told r (n + 1)
/-- `_check_prompt_blank` (:809-821) -/
def checkPromptBlank (lines : List T) (indent : Nat) (name : V) : Int → M V := firstBad (fun line => decide (line.length ≥ indent + 4) && line[indent + 3]? != some 32) (fun line n => do
  let n ← numT n
  let name ← strM name
  raise (valueX (cs "line " ++ n ++ cs " of the docstring for " ++ name ++ cs " lacks blank after " ++ (line.drop indent).take 3 ++ cs ": " ++ UnicodeObj.unicodeRepr line))) lines
/-- `_check_prefix` (:823-832) -/
def checkPrefix (lines : List T) (pre : T) (name : V) : Int → M V := firstBad (fun line => line != [] && !pre.isPrefixOf line) (fun line n => do
  let n ← numT n
  let name ← strM name
  raise (valueX (cs "line " ++ n ++ cs " of the docstring for " ++ name ++ cs " has inconsistent leading whitespace: " ++ UnicodeObj.unicodeRepr line))) lines

/-! ### _min_indent (:797-807) -/
/-- `^([ ]*)(?=\S)` on one line -/
def indentOf (l : T) : Option Nat := match l.dropWhile (· == 32) with | c :: _ => if UnicodeObj.isSpace c = true then none else some (l.takeWhile (· == 32)).length | [] => none
def minIndent (s : T) : Nat := match (splitC 10 s).filterMap indentOf with | [] => 0 | n :: l => l.foldl min n

/-! ### _find_options (:771-795) -/
/-- `_IS_BLANK_OR_COMMENT` (:650): `^[ ]*(#.*)?$`, where $ is the end, or the place before a line feed that is the last character -/
def blankOrComment (s : T) : Bool := match s.dropWhile (· == 32) with
  | [] => true
  | c :: r => (c == 10 && r == []) || (c == 35 && !(r.dropLast.contains 10))
def quoteOrEnd (c : Nat) : Bool := c == 10 || c == 39 || c == 34
/-- `#\s*doctest:\s*([^\n'"]*)$` at the start of the text: group 1, and what is behind the match. When a quote stops the group and a line feed stands before it among the white space, the pattern goes back and matches with an empty group; that has no options and no # inside, so it is no match here. -/
def directive : T → Option (T × T)
  | 35 :: r =>
    let r := r.dropWhile UnicodeObj.isSpace
    if (cs "doctest:").isPrefixOf r = true then
      let r := (r.drop 8).dropWhile UnicodeObj.isSpace
      let rest := r.dropWhile fun c => !quoteOrEnd c
      if rest = [] ∨ rest.head? = some 10 then some (r.takeWhile fun c => !quoteOrEnd c, rest) else none
    else none
  | _ => none
/-- group 1 of each match of finditer; n is a bound for the length of the text. -/
def directives : Nat → T → List T
  | 0, _ => []
  | n + 1, t => match directive t with
    | some (body, rest) => body :: directives n rest
    | none => match t with | [] => [] | _ :: r => directives n r
/-- `options[flag] = v` -/
def setOption {α β : Type} [DecidableEq α] (d : List (α × β)) (k : α) (v : β) : List (α × β) := if k ∈ d.map (·.1) then d.map fun x => if x.1 = k then (k, v) else x else d ++ [(k, v)]
def optionLoop (flags : Flags) (name : V) (lineno : Int) : List T → List (Nat × Bool) → M (List (Nat × Bool))
  | [], d => return d
  | o :: r, d => match (if o.head? = some 43 ∨ o.head? = some 45 then flags.lookup (o.drop 1) else none) with
    | some flag => optionLoop flags name lineno r (setOption d flag (o.head? == some 43))
    | none => do
      let n ← numT (lineno + 1)
      let name ← strM name
      raise (valueX (cs "line " ++ n ++ cs " of the doctest for " ++ name ++ cs " has an invalid option: " ++ UnicodeObj.unicodeRepr o))
def commas (t : T) : T := t.map fun c => if c = 44 then 32 else c
/-- flags is OPTIONFLAGS_BY_NAME. -/
def findOptions (flags : Flags) (source : T) (name : V) (lineno : Int) : M (List (Nat × Bool)) := do
  let options ← optionLoop flags name lineno ((directives source.length source).flatMap fun b => Pdb.words (commas b)) []
  if options ≠ [] ∧ blankOrComment source = true then
    let n ← numT lineno
    let name ← strM name
    raise (valueX (cs "line " ++ n ++ cs " of the doctest for " ++ name ++ cs " has an option directive on a line with no example: " ++ UnicodeObj.unicodeRepr source))
  else return options

/-! ### _parse_example (:717-759) -/
structure Parsed where
  source : T
  options : List (Nat × Bool)
  want : T
  excMsg : Option T
deriving DecidableEq
/-- `^\w` -/
def wordStart (l : T) : Bool := match l with | c :: _ => UnicodeObj.isAlnum c || c == 95 | [] => false
def headers : List T := [cs "Traceback (most recent call last):", cs "Traceback (innermost last):"]
/-- `_EXCEPTION_RE.match(want)` and the group msg (:635-646): the first line is a header and white space, and msg goes from the first line below it that begins with a word character to the end. -/
def excMsgOf (want : T) : Option T := match splitC 10 want with
  | [] => none
  | l :: r => if headers.any (fun h => h.isPrefixOf l && (l.drop h.length).all UnicodeObj.isSpace) = true then
      match r.dropWhile fun l => !wordStart l with | [] => none | m => some (joinC 10 m)
    else none
/-- indent, source and want are the groups of the match m. -/
def parseExample (flags : Flags) (indent source want : T) (name : V) (lineno : Int) : M Parsed := do
  let n := indent.length
  let lines := splitC 10 source
  let _ ← checkPromptBlank lines n name lineno
  let _ ← checkPrefix (lines.drop 1) (spaces n ++ cs ".") name lineno
  let source := joinC 10 (lines.map (·.drop (n + 4)))
  let wants := splitC 10 want
  let wants := if wants.length > 1 ∧ (wants.getLast?.getD []).all (· == 32) = true then wants.dropLast else wants
  let _ ← checkPrefix wants (spaces n) name (lineno + lines.length)
  let want := joinC 10 (wants.map (·.drop n))
  let options ← findOptions flags source name lineno
  return ⟨source, options, want, excMsgOf want⟩

/-! ### parse (:652-689) -/
/-- `t.expandtabs()`; col is the column. -/
def expandTabs : Nat → T → T
  | _, [] => []
  | col, c :: r => if c = 9 then spaces (8 - col % 8) ++ expandTabs (col + (8 - col % 8)) r else if c = 10 ∨ c = 13 then c :: expandTabs 0 r else c :: expandTabs (col + 1) r
/-- `[ ]*>>>`: the number of spaces -/
def ps1 (l : T) : Option Nat := if (cs ">>>").isPrefixOf (l.dropWhile (· == 32)) = true then some (l.takeWhile (· == 32)).length else none
/-- `[ ]*\.\.\.` -/
def ps2 (l : T) : Bool := (cs "...").isPrefixOf (l.dropWhile (· == 32))
/-- A line of want: `(?![ ]*$)(?![ ]*>>>).+$` -/
def wantLine (l : T) : Bool := !l.all (· == 32) && (ps1 l).isNone
/-- A match of _EXAMPLE_RE: the lines before it, the group indent, the lines of source, those of want, and whether a line follows (then the last line of the match ends in a line feed) -/
structure Block where
  before : List T
  indent : Nat
  source : List T
  want : List T
  more : Bool
deriving DecidableEq
/-- `_EXAMPLE_RE.finditer(string)` on the lines, and the lines behind the last match; before is what was passed since the match before. n is a bound for the number of lines. -/
def blocks : Nat → List T → List T → List Block × List T
  | _, before, [] => ([], before)
  | 0, before, _ => ([], before)
  | n + 1, before, l :: r => match ps1 l with
    | none => blocks n (before ++ [l]) r
    | some i =>
      let r1 := r.dropWhile ps2
      let r2 := r1.dropWhile wantLine
      let (bs, tail) := blocks n [] r2
      (⟨before, i, l :: r.takeWhile ps2, r1.takeWhile wantLine, r2 != []⟩ :: bs, tail)
/-- Lines that end in a line feed each -/
def ended10 (ls : List T) : T := ls.flatMap (· ++ [10])
/-- What parse puts into its list: texts, and Examples as Example.__init__ makes them -/
inductive Item | text (t : T) | example (source want : T) (excMsg : Option T) (lineno : Int) (indent : Nat) (options : List (Nat × Bool))
deriving DecidableEq
def parseLoop (flags : Flags) (name : V) (minIndent : Nat) (tail : T) : List Block → Int → M (List Item)
  | [], _ => return [.text tail]
  | b :: r, lineno => do
    let lineno := lineno + b.before.length
    let p ← parseExample flags (spaces b.indent) (joinC 10 b.source) (if b.more = true then ended10 b.want else joinC 10 b.want) name lineno
    let items ← parseLoop flags name minIndent tail r (lineno + b.source.length + b.want.length)
    return .text (ended10 b.before) :: ((if blankOrComment p.source = true then [] else [.example (ended p.source) (if p.want = [] then [] else ended p.want) (p.excMsg.map ended) lineno (minIndent + b.indent) p.options]) ++ items)
def parse (flags : Flags) (string : T) (name : V) : M (List Item) :=
  let string := expandTabs 0 string
  let m := minIndent string
  let lines := if m > 0 then (splitC 10 string).map (·.drop m) else splitC 10 string
  let (bs, tail) := blocks lines.length [] lines
  parseLoop flags name m (joinC 10 tail) bs 0
def parseA (flags : Flags) (string : T) (name : Option V) : M (List Item) := parse flags string (dflt name (st "<string>"))
/-- `get_examples` (:703-715) -/
def getExamples (flags : Flags) (string : T) (name : V) : M (List Item) := do return (← parse flags string name).filter fun | .example .. => true | .text _ => false
def getExamplesA (flags : Flags) (string : T) (name : Option V) : M (List Item) := getExamples flags string (dflt name (st "<string>"))
/-- An item in a list: a text, or an Example as the list of source, want, exc_msg, lineno, indent and options -/
def Item.v : Item → V
  | .text t => .str t
  | .example s w e l i o => V.list [.str s, .str w, match e with | some t => .str t | none => .none, .int l, .int i, .dict (V.list (o.map fun x => V.list [.int x.1, .bool x.2]))]
/-- `get_doctest` (:691-701); the attributes self.x behind it are those of the new DocTest, which is the answer. -/
def getDoctest (flags : Flags) (string : T) (globs name filename lineno : V) : M V := do
  let examples ← getExamples flags string name
  let _ ← docTestInit (V.list (examples.map Item.v)) globs name filename lineno (.str string)
  return me
end PyLean.TextLibs.Pdb.Out.Dt
