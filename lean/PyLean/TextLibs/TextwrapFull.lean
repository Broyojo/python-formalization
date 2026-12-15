import PyLean.TextLibs.TextwrapModel
import PyLean.TextLibs.ReEngine
import PyLean.StrSearch.Strip

/-!
The rest of `Lib/textwrap.py`, CPython 3.15.2 (the file is unchanged from 3.14.7): `TextWrapper.__init__`,
`_munge_whitespace`, `_split`, `_fix_sentence_endings`, `_split_chunks`, `wrap`, `fill`, and the module
functions `wrap`, `fill`, `shorten`, `dedent`, `indent`. `_wrap_chunks` is `TextwrapModel.lean`.

Strings are lists of code points. Scope:
* The attributes have their documented types: `width`, `tabsize` and `max_lines` are `int` (or `None`),
  the indents and `placeholder` are `str`. A flag is any object whose truth value does not raise; the
  model keeps that truth value, and for `break_on_hyphens` also whether it `is True`, which `_split`
  tests (`Lib/textwrap.py:174`) while `_handle_long_word` tests the truth value (`:217`).
* `text` is a `str` (an exact `str`: a subclass overriding `expandtabs` or `split` is out of scope);
  `dedent` also takes any object whose `split` raises, which is its documented `TypeError`.
* The two regexes of `_split` are stated as the tokenizers they are (`tokH`, `tokS`), with the regex
  lines cited at each step; the difftest checks them against `re` on 3.15.2. `sentence_end_re` is a
  suffix test (`sentEnd`), since `\z` anchors the only match at the end.
* An unknown keyword argument raises `TypeError`; since 3.12 the message can end with a suggestion
  (". Did you mean 'width'?"), so it is compared by class only (`~`).
-/

namespace PyLean.TextLibs.Textwrap

open PyLean

/-! ## The attributes and `__init__` -/

/-- Every attribute `__init__` stores, `Lib/textwrap.py:112-137`. `breakHyph` (from `TW`) is the truth
value of `break_on_hyphens`, `bohIsTrue` whether it `is True`. -/
structure Cfg extends TW where
  width := 70
  expandTabs : Bool := true
  replaceWs : Bool := true
  fixSE : Bool := false
  tabsize : Int := 8
  bohIsTrue : Bool := true
  deriving Repr, Inhabited

/-- The value bound to `break_on_hyphens`: its truth value and whether it is `True` itself. -/
structure Flag where
  truthy : Bool
  isTrue : Bool
  deriving Repr, DecidableEq, Inhabited

/-- `TextWrapper.__init__`, `Lib/textwrap.py:112-137`: the twelve assignments, in order. -/
def twInit (width : Int) (initialIndent subsequentIndent : List Nat) (expandTabs replaceWhitespace
    fixSentenceEndings breakLongWords dropWhitespace : Bool) (breakOnHyphens : Flag) (tabsize : Int)
    (maxLines : Option Int) (placeholder : List Nat) : Cfg :=
  { width := width, initial := initialIndent, subsequent := subsequentIndent, expandTabs := expandTabs,
    replaceWs := replaceWhitespace, fixSE := fixSentenceEndings, breakLong := breakLongWords,
    dropWs := dropWhitespace, breakHyph := breakOnHyphens.truthy, bohIsTrue := breakOnHyphens.isTrue,
    tabsize := tabsize, maxLines := maxLines, placeholder := placeholder }

/-- One keyword argument of `TextWrapper(...)`, with a value of the parameter's documented type, or a
name that is no parameter. -/
inductive Kw where
  | width (v : Int)
  | initialIndent (s : List Nat)
  | subsequentIndent (s : List Nat)
  | expandTabs (b : Bool)
  | replaceWhitespace (b : Bool)
  | fixSentenceEndings (b : Bool)
  | breakLongWords (b : Bool)
  | dropWhitespace (b : Bool)
  | breakOnHyphens (f : Flag)
  | tabsize (v : Int)
  | maxLines (m : Option Int)
  | placeholder (s : List Nat)
  | other (name : String)
  deriving Repr, DecidableEq, Inhabited

/-- The keyword's name, `Lib/textwrap.py:112-124`. -/
def Kw.name : Kw → String
  | .width _ => "width" | .initialIndent _ => "initial_indent" | .subsequentIndent _ => "subsequent_indent"
  | .expandTabs _ => "expand_tabs" | .replaceWhitespace _ => "replace_whitespace"
  | .fixSentenceEndings _ => "fix_sentence_endings" | .breakLongWords _ => "break_long_words"
  | .dropWhitespace _ => "drop_whitespace" | .breakOnHyphens _ => "break_on_hyphens"
  | .tabsize _ => "tabsize" | .maxLines _ => "max_lines" | .placeholder _ => "placeholder"
  | .other n => n

/-- The first keyword that names no parameter. -/
def firstOther : List Kw → Option String
  | [] => none
  | .other n :: _ => some n
  | _ :: r => firstOther r

/-- The argument bound to one parameter: the keyword's value, or the default of the signature,
`Lib/textwrap.py:112-124`. -/
def kwWidth (kws : List Kw) : Int := kws.foldl (fun a k => match k with | .width v => v | _ => a) 70
def kwInitial (kws : List Kw) : List Nat := kws.foldl (fun a k => match k with | .initialIndent v => v | _ => a) []
def kwSubsequent (kws : List Kw) : List Nat :=
  kws.foldl (fun a k => match k with | .subsequentIndent v => v | _ => a) []
def kwExpand (kws : List Kw) : Bool := kws.foldl (fun a k => match k with | .expandTabs v => v | _ => a) true
def kwReplace (kws : List Kw) : Bool :=
  kws.foldl (fun a k => match k with | .replaceWhitespace v => v | _ => a) true
def kwFix (kws : List Kw) : Bool := kws.foldl (fun a k => match k with | .fixSentenceEndings v => v | _ => a) false
def kwBreakLong (kws : List Kw) : Bool := kws.foldl (fun a k => match k with | .breakLongWords v => v | _ => a) true
def kwDrop (kws : List Kw) : Bool := kws.foldl (fun a k => match k with | .dropWhitespace v => v | _ => a) true
def kwBoh (kws : List Kw) : Flag :=
  kws.foldl (fun a k => match k with | .breakOnHyphens v => v | _ => a) ⟨true, true⟩
def kwTabsize (kws : List Kw) : Int := kws.foldl (fun a k => match k with | .tabsize v => v | _ => a) 8
def kwMax (kws : List Kw) : Option Int := kws.foldl (fun a k => match k with | .maxLines v => v | _ => a) none
def kwPlaceholder (kws : List Kw) : List Nat :=
  kws.foldl (fun a k => match k with | .placeholder v => v | _ => a) [32, 91, 46, 46, 46, 93]

/-- `TextWrapper(**kws)`: binding the keywords (an unknown one is a `TypeError`, the first in order),
then `__init__`. -/
def construct (kws : List Kw) : Py Cfg :=
  match firstOther kws with
  | some n => .error (.typeError s!"~TextWrapper.__init__() got an unexpected keyword argument '{n}'")
  | none => .ok (twInit (kwWidth kws) (kwInitial kws) (kwSubsequent kws) (kwExpand kws) (kwReplace kws)
      (kwFix kws) (kwBreakLong kws) (kwDrop kws) (kwBoh kws) (kwTabsize kws) (kwMax kws) (kwPlaceholder kws))

/-! ## `_munge_whitespace` -/

/-- `PyLong_AsInt` for the `int tabsize` of `str.expandtabs` (Objects/clinic/unicodeobject.c.h:355). -/
def asCInt (v : Int) : Py Int :=
  if v < -2 ^ 31 ∨ v > 2 ^ 31 - 1 then .error (.overflowError "Python int too large to convert to C int")
  else .ok v

/-- The first pass of `unicode_expandtabs_impl`, Objects/unicodeobject.c:11619-11645: the output
length `j` and `found`, or the `OverflowError` of :11679-11681. -/
def expPass1 (ts : Int) : List Nat → Int → Int → Bool → Py (Int × Bool)
  | [], j, _, found => .ok (j, found)
  | ch :: r, j, lp, found =>
    if ch = 9 then
      if ts > 0 then
        let incr := ts - lp % ts
        if j > ssizeMax - incr then .error (.overflowError "new string is too long")
        else expPass1 ts r (j + incr) (lp + incr) true
      else expPass1 ts r j lp true
    else
      if j > ssizeMax - 1 then .error (.overflowError "new string is too long")
      else expPass1 ts r (j + 1) (if ch = 10 ∨ ch = 13 then 0 else lp + 1) found

/-- The second pass, Objects/unicodeobject.c:11654-11676. -/
def expPass2 (ts : Int) : List Nat → Int → List Nat
  | [], _ => []
  | ch :: r, lp =>
    if ch = 9 then
      if ts > 0 then List.replicate (ts - lp % ts).toNat 32 ++ expPass2 ts r (lp + (ts - lp % ts))
      else expPass2 ts r lp
    else ch :: expPass2 ts r (if ch = 10 ∨ ch = 13 then 0 else lp + 1)

/-- `str.expandtabs(tabsize)`, Objects/unicodeobject.c:11609-11682. -/
def expandtabs (s : List Nat) (tabsize : Int) : Py (List Nat) := do
  let ts ← asCInt tabsize
  let (_, found) ← expPass1 ts s 0 0 false
  if !found then return s
  return expPass2 ts s 0

/-- `_whitespace`, `Lib/textwrap.py:15`. -/
def isTwWs (c : Nat) : Bool := c == 9 || c == 10 || c == 11 || c == 12 || c == 13 || c == 32

/-- `text.translate(self.unicode_whitespace_trans)`, `Lib/textwrap.py:69` and `:153`: each character
of `_whitespace` becomes a space. -/
def transWs (s : List Nat) : List Nat := s.map fun c => if isTwWs c then 32 else c

/-- `_munge_whitespace`, `Lib/textwrap.py:143-154`. -/
def munge (c : Cfg) (text : List Nat) : Py (List Nat) := do
  let text ← if c.expandTabs then expandtabs text c.tabsize else pure text
  let text := if c.replaceWs then transWs text else text
  return text

/-! ## `_split` -/

/-- `\w`: `SRE_UNI_IS_WORD`, Modules/_sre/sre.c:171. -/
def isW (c : Nat) : Bool := Re.isWordUni c

/-- `letter = r'[^\d\W]'`, `Lib/textwrap.py:77`: `\w` but not `\d` (`Py_UNICODE_ISDECIMAL`,
Modules/_sre/sre.c:167). -/
def isLt (c : Nat) : Bool := isW c && !PyLean.UnicodeObj.isDecimalDigit c

/-- `word_punct = r'[\w!"\'&.,?]'`, `Lib/textwrap.py:76`. -/
def isWp (c : Nat) : Bool := isW c || c == 33 || c == 34 || c == 39 || c == 38 || c == 46 || c == 44 || c == 63

/-- `-{2,}\w` at the start of `r` (`Lib/textwrap.py:84` and `:93`): a run of two or more hyphens and
then a word character. -/
def dashesWord (r : List Nat) : Bool :=
  decide (2 ≤ (r.takeWhile (· == 45)).length) &&
    match r.dropWhile (· == 45) with
    | c :: _ => isW c
    | [] => false

/-- The hyphen alternative, `Lib/textwrap.py:88-89`, at a hyphen with `back` before it (reversed) and
`r` after it: `(?<=lt{2}-)` or `(?<=lt-lt-)`, then `(?= lt -? lt)`. -/
def hyphBreak (back r : List Nat) : Bool :=
  ((match back with
    | a :: b :: _ => isLt a && isLt b
    | _ => false) ||
   (match back with
    | a :: 45 :: b :: _ => isLt a && isLt b
    | _ => false)) &&
  (match r with
   | x :: 45 :: y :: _ => isLt x && isLt y
   | x :: y :: _ => isLt x && isLt y
   | _ => false)

/-- `%(nws)s+? (?: ... )`, `Lib/textwrap.py:86-95`: the lazy loop over one more non-whitespace
character. `acc` (non-empty) is taken, `back` is everything before the current position, reversed,
and `rest` is what follows. At each position the three alternatives are tried in order: hyphen
(:88-89, takes the hyphen), end of word (:91), em-dash (:93). It gives the match and what is left. -/
def scanWord (back acc : List Nat) : List Nat → List Nat × List Nat
  | [] => (acc, [])
  | c :: r =>
    if c == 45 && hyphBreak back r then (acc ++ [45], r)
    else if isTwWs c then (acc, c :: r)
    else if (back.head?.map isWp == some true) && dashesWord (c :: r) then (acc, c :: r)
    else scanWord (c :: back) (acc ++ [c]) r

theorem scanWord_len (back acc rest : List Nat) : (scanWord back acc rest).2.length ≤ rest.length := by
  induction rest generalizing back acc with
  | nil => simp [scanWord]
  | cons c r ih =>
    simp only [scanWord]
    split
    · simp
    · split
      · simp
      · split
        · simp
        · have := ih (c :: back) (acc ++ [c]); simp at this ⊢; omega

/-- `wordsep_re.split(text)` with the empty strings dropped, `Lib/textwrap.py:80-97` and `:175`. The
three alternatives of the group are tried in order at the current position, and one always matches a
non-empty piece there, so the pieces between matches are all empty: whitespace (:82), em-dash
(:84), or a word (:86-95). `back` is the text before the position, reversed, which the lookbehinds
read. -/
def tokH (back : List Nat) : List Nat → List (List Nat)
  | [] => []
  | c :: r =>
    if isTwWs c then
      (c :: r.takeWhile isTwWs) :: tokH ((c :: r.takeWhile isTwWs).reverse ++ back) (r.dropWhile isTwWs)
    else if (back.head?.map isWp == some true) && dashesWord (c :: r) then
      (c :: r.takeWhile (· == 45)) :: tokH ((c :: r.takeWhile (· == 45)).reverse ++ back) (r.dropWhile (· == 45))
    else
      (scanWord (c :: back) [c] r).1 ::
        tokH ((scanWord (c :: back) [c] r).1.reverse ++ back) (scanWord (c :: back) [c] r).2
termination_by l => l.length
decreasing_by
  all_goals
    have h1 := StrSearch.dropWhile_length_le isTwWs r
    have h2 := StrSearch.dropWhile_length_le (· == 45) r
    have h3 := scanWord_len (c :: back) [c] r
    simp; omega

/-- `wordsep_simple_re.split(text)` with the empty strings dropped, `Lib/textwrap.py:102` and `:175`:
the maximal runs of whitespace and of the rest. -/
def tokS : List Nat → List (List Nat)
  | [] => []
  | c :: r =>
    if isTwWs c then (c :: r.takeWhile isTwWs) :: tokS (r.dropWhile isTwWs)
    else (c :: r.takeWhile (fun x => !isTwWs x)) :: tokS (r.dropWhile (fun x => !isTwWs x))
termination_by l => l.length
decreasing_by
  all_goals
    have h1 := StrSearch.dropWhile_length_le isTwWs r
    have h2 := StrSearch.dropWhile_length_le (fun x => !isTwWs x) r
    simp; omega

/-- `_split`, `Lib/textwrap.py:157-177`: `break_on_hyphens is True` picks the regex. -/
def split (c : Cfg) (text : List Nat) : L :=
  let chunks := if c.bohIsTrue then tokH [] text else tokS text
  chunks.filter (fun x => !x.isEmpty)

/-! ## `_fix_sentence_endings` -/

/-- `sentence_end_re.search(chunk)`, `Lib/textwrap.py:106-109`: `[a-z][\.\!\?][\"\']?\z`. -/
def sentEnd (chunk : List Nat) : Bool :=
  let ends : List Nat → Bool := fun
    | p :: l :: _ => (p == 46 || p == 33 || p == 63) && decide (97 ≤ l ∧ l ≤ 122)
    | _ => false
  ends chunk.reverse ||
    match chunk.reverse with
    | q :: r => (q == 34 || q == 39) && ends r
    | [] => false

/-- The `while` loop of `Lib/textwrap.py:189-195`, from index `i`. -/
def fixLoop : Nat → Nat → L → L
  | 0, _, ch => ch
  | f + 1, i, ch =>
    if i + 1 < ch.length then
      if ch.getD (i + 1) [] == [32] && sentEnd (ch.getD i []) then fixLoop f (i + 2) (ch.set (i + 1) [32, 32])
      else fixLoop f (i + 1) ch
    else ch

/-- `_fix_sentence_endings`, `Lib/textwrap.py:179-195`, on the list it changes in place. -/
def fixSentenceEndings (ch : L) : L := fixLoop ch.length 0 ch

/-! ## `_split_chunks`, `wrap`, `fill` -/

/-- `_split_chunks`, `Lib/textwrap.py:341-343`. -/
def splitChunks (c : Cfg) (text : List Nat) : Py L := do
  let text ← munge c text
  return split c text

/-- `TextWrapper.wrap`, `Lib/textwrap.py:347-359`. -/
def wrapM (c : Cfg) (text : List Nat) : Py L := do
  let chunks ← splitChunks c text
  let chunks := if c.fixSE then fixSentenceEndings chunks else chunks
  wrapChunks c.toTW chunks

/-- `TextWrapper.fill`, `Lib/textwrap.py:361-368`. -/
def fillM (c : Cfg) (text : List Nat) : Py (List Nat) := do
  let ls ← wrapM c text
  return [10].intercalate ls

/-! ## The module functions -/

/-- `textwrap.wrap(text, width, **kws)`, `Lib/textwrap.py:373-384`. `kws` never holds `width`, which
binds to the parameter. -/
def modWrap (text : List Nat) (width : Int) (kws : List Kw) : Py L := do
  let w ← construct (.width width :: kws)
  wrapM w text

/-- `textwrap.fill`, `Lib/textwrap.py:386-396`. -/
def modFill (text : List Nat) (width : Int) (kws : List Kw) : Py (List Nat) := do
  let w ← construct (.width width :: kws)
  fillM w text

/-- `' '.join(text.strip().split())`, `Lib/textwrap.py:411`. -/
def collapse (text : List Nat) : Py (List Nat) := do
  let parts ← StrSearch.strSplit (StrSearch.strStrip text none .both) none (-1)
  return [32].intercalate parts

/-- `textwrap.shorten`, `Lib/textwrap.py:398-411`. Building `width=width, max_lines=1, **kws` fails on a
second `max_lines` before the call. -/
def shortenM (text : List Nat) (width : Int) (kws : List Kw) : Py (List Nat) := do
  if kws.any (fun k => k.name == "max_lines") then
    throw (.typeError "textwrap.TextWrapper() got multiple values for keyword argument 'max_lines'")
  let w ← construct (.width width :: .maxLines (some 1) :: kws)
  let t ← collapse text
  fillM w t

/-! ## `dedent` -/

/-- `str.isspace()`: non-empty, every character `Py_UNICODE_ISSPACE`. -/
def isspace (l : List Nat) : Bool := !l.isEmpty && l.all PyLean.UnicodeObj.isSpace

/-- `<` on `str`: code point by code point. -/
def strLt : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a = b then strLt as bs else decide (a < b)

/-- `min(xs, default='')`: the first smallest item. -/
def strMin : List (List Nat) → List Nat
  | [] => []
  | x :: xs => xs.foldl (fun m y => if strLt y m then y else m) x

/-- `max(xs, default='')`: the first largest item. -/
def strMax : List (List Nat) → List Nat
  | [] => []
  | x :: xs => xs.foldl (fun m y => if strLt m y then y else m) x

/-- `for margin, c in enumerate(l1): if c != l2[margin] or c not in ' \t': break`,
`Lib/textwrap.py:439-442`, from index `i`: the index of the `break`, the last index when the loop runs
out, and `IndexError` when `l2[margin]` is past its end. The caller gives `margin = 0` for an empty
`l1` (:439). -/
def marginLoop (l2 : List Nat) : List Nat → Nat → Py Nat
  | [], i => .ok (i - 1)
  | c :: r, i =>
    match l2[i]? with
    | none => .error (.indexError "string index out of range")
    | some c2 => if c ≠ c2 ∨ ¬(c = 32 ∨ c = 9) then .ok i else marginLoop l2 r (i + 1)

/-- The argument of `dedent`: a `str`, or another object whose `split('\n')` raises `exc`. -/
inductive DArg where
  | str (s : List Nat)
  | other (qualname : String) (exc : PyExc)

/-- `textwrap.dedent`, `Lib/textwrap.py:416-444`. -/
def dedentM : DArg → Py (List Nat)
  | .other q e =>
    match e with
    | .typeError _ | .named "AttributeError" _ => .error (.typeError s!"~expected str object, not '{q}'")
    | e => .error e
  | .str text => do
    let lines := text.splitOn 10
    let nonBlank := lines.filter (fun l => !l.isEmpty && !isspace l)
    let l1 := strMin nonBlank
    let l2 := strMax nonBlank
    let margin ← if l1.isEmpty then pure 0 else marginLoop l2 l1 0
    return [10].intercalate (lines.map fun l => if !isspace l then l.drop margin else [])

/-! ## `indent` -/

/-- The `predicate` argument: `none`, or the outcome of `bool(predicate(line))` at its `i`-th call. -/
abbrev Pred := Option (Nat → List Nat → Py Bool)

/-- The `else` loop, `Lib/textwrap.py:465-468`, from call number `i`. -/
def indentLoop (p : Nat → List Nat → Py Bool) (pre : List Nat) : Nat → List (List Nat) → Py (List (List Nat))
  | _, [] => .ok []
  | i, line :: r => do
    let b ← p i line
    let rest ← indentLoop p pre (i + 1) r
    return (if b then [pre, line] else [line]) ++ rest

/-- `textwrap.indent`, `Lib/textwrap.py:447-469`. `prefix` is a `str`. -/
def indentM (text pre : List Nat) (pred : Pred) : Py (List Nat) :=
  match pred with
  | none =>
    .ok ((StrSearch.strSplitlines text true).map (fun line => (if !isspace line then pre else []) ++ line)).flatten
  | some p => do
    let parts ← indentLoop p pre 0 (StrSearch.strSplitlines text true)
    return parts.flatten

end PyLean.TextLibs.Textwrap
