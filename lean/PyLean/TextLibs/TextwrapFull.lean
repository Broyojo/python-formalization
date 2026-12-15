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
  tests (`Lib/textwrap.py:172`) while `_handle_long_word` tests the truth value (`:217`).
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

/-- The twelve keyword names of `TextWrapper.__init__`, `Lib/textwrap.py:113-125` (`self` is not one:
`slot_tp_init` binds it positionally, Objects/typeobject.c:11282, so a `self` keyword is "got multiple values"). -/
def twKwNames : List String :=
  ["width", "initial_indent", "subsequent_indent", "expand_tabs", "replace_whitespace",
   "fix_sentence_endings", "break_long_words", "drop_whitespace", "break_on_hyphens", "tabsize",
   "max_lines", "placeholder"]

/-- One keyword argument of `TextWrapper(...)`, with a value of the parameter's documented type, or a
name that is none of the twelve parameter names (`other`, e.g. `self`, `text` or an unknown name; its
value is never used). A keyword naming one of the twelve is always its own constructor: `other`
cannot carry such a name (`h`), so every keyword has exactly one encoding. -/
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
  | other (name : String) (h : name ∉ twKwNames := by decide)
  deriving Repr, DecidableEq, Inhabited

/-- The keyword's name, `Lib/textwrap.py:112-124`. -/
def Kw.name : Kw → String
  | .width _ => "width" | .initialIndent _ => "initial_indent" | .subsequentIndent _ => "subsequent_indent"
  | .expandTabs _ => "expand_tabs" | .replaceWhitespace _ => "replace_whitespace"
  | .fixSentenceEndings _ => "fix_sentence_endings" | .breakLongWords _ => "break_long_words"
  | .dropWhitespace _ => "drop_whitespace" | .breakOnHyphens _ => "break_on_hyphens"
  | .tabsize _ => "tabsize" | .maxLines _ => "max_lines" | .placeholder _ => "placeholder"
  | .other n _ => n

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

/-! ### Positional arguments -/

/-- A positional argument of `TextWrapper(...)` or of the module's `wrap`/`fill`: an `int`, a `str`, or
a flag (any object, by its truth value and whether it `is True`). -/
inductive PArg where
  | int (v : Int)
  | str (s : List Nat)
  | flag (f : Flag)
  deriving Repr, DecidableEq, Inhabited

/-- The truth value of a positional argument, and whether it is `True` itself (an `int` or `str` never
is). -/
def PArg.toFlag : PArg → Flag
  | .int v => ⟨v != 0, false⟩
  | .str s => ⟨!s.isEmpty, false⟩
  | .flag f => f

/-- The ten positional-or-keyword parameters after `self`, in order, `Lib/textwrap.py:113-122`;
`max_lines` and `placeholder` follow the `*` (:123-125) and are keyword-only. -/
def initParams : List String :=
  ["width", "initial_indent", "subsequent_indent", "expand_tabs", "replace_whitespace",
   "fix_sentence_endings", "break_long_words", "drop_whitespace", "break_on_hyphens", "tabsize"]

/-- The keyword loop of `initialize_locals`, Python/ceval.c:1803-1903, for `__init__`, with `npos`
positional arguments after `self` already bound (:1765-1774; at most ten are bound). In keyword order:
`self`, a parameter bound by a positional argument, or one an earlier keyword bound is "got multiple
values" (:1894-1899); a name that is no parameter is "unexpected keyword argument" (:1868-1877; its
"Did you mean" suffix is not rendered). `seen` holds the names bound so far. -/
def initKwCheck (npos : Nat) : List String → List Kw → Py Unit
  | _, [] => .ok ()
  | _, .other n _ :: _ =>
    if n = "self" then .error (.typeError "TextWrapper.__init__() got multiple values for argument 'self'")
    else .error (.typeError s!"~TextWrapper.__init__() got an unexpected keyword argument '{n}'")
  | seen, k :: r =>
    if (initParams.take npos).contains k.name || seen.contains k.name then
      .error (.typeError s!"TextWrapper.__init__() got multiple values for argument '{k.name}'")
    else initKwCheck npos (k.name :: seen) r

/-- `too_many_positional`, Python/ceval.c:1616-1671, for `__init__` (`co_argcount` 11, ten defaults):
`nGiven` counts `self`, and the keyword-only arguments given are counted in the message. -/
def initTooMany (nGiven kwonly : Nat) : String :=
  let pl := if kwonly = 1 then "" else "s"
  let kwSig := if kwonly = 0 then "" else
    s!" positional arguments (and {kwonly} keyword-only argument{pl})"
  s!"TextWrapper.__init__() takes from 1 to 11 positional arguments but {nGiven}{kwSig} were given"

/-- Not a Python outcome: a positional argument whose type is not the documented type of its
parameter (`int` for `width` and `tabsize`, `str` for the indents), which the model's attributes
cannot hold. -/
def scopeErr : PyExc := .named "ModelScope" "positional argument outside the model's types"

def asInt : Option PArg → Int → Py Int
  | none, d => .ok d
  | some (.int v), _ => .ok v
  | some _, _ => .error scopeErr

def asStr : Option PArg → List Nat → Py (List Nat)
  | none, d => .ok d
  | some (.str s), _ => .ok s
  | some _, _ => .error scopeErr

def asFlag : Option PArg → Flag → Flag
  | none, d => d
  | some a, _ => a.toFlag

/-- `TextWrapper(*pos, **kws)`: argument binding (Python/ceval.c:1738-1984: positional arguments to
the first parameters in order, then the keywords, then the count check of :1906-1910, then the
defaults), then `__init__`, `Lib/textwrap.py:112-137`. -/
def bindInit (pos : List PArg) (kws : List Kw) : Py Cfg := do
  initKwCheck pos.length [] kws
  if pos.length > 10 then
    throw (.typeError (initTooMany (pos.length + 1)
      (kws.filter (fun k => k.name == "max_lines" || k.name == "placeholder")).length))
  let width ← asInt pos[0]? (kwWidth kws)
  let ii ← asStr pos[1]? (kwInitial kws)
  let si ← asStr pos[2]? (kwSubsequent kws)
  let tabsize ← asInt pos[9]? (kwTabsize kws)
  return twInit width ii si (asFlag pos[3]? ⟨kwExpand kws, false⟩).truthy
    (asFlag pos[4]? ⟨kwReplace kws, false⟩).truthy (asFlag pos[5]? ⟨kwFix kws, false⟩).truthy
    (asFlag pos[6]? ⟨kwBreakLong kws, false⟩).truthy (asFlag pos[7]? ⟨kwDrop kws, false⟩).truthy
    (asFlag pos[8]? (kwBoh kws)) tabsize (kwMax kws) (kwPlaceholder kws)

/-- `TextWrapper(**kws)`: the call with keywords only, bound by `bindInit` like every other call
(so a `self` key is "got multiple values", an unknown one "unexpected"), then `__init__`. -/
def construct (kws : List Kw) : Py Cfg := bindInit [] kws

/-! ## `_munge_whitespace` -/

/-- `PyLong_AsInt` for the `int tabsize` of `str.expandtabs` (Objects/clinic/unicodeobject.c.h:356). -/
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
  let r ← expPass1 ts s 0 0 false
  if !r.2 then return s
  return expPass2 ts s 0

/-- `_whitespace`, `Lib/textwrap.py:15`. -/
def isTwWs (c : Nat) : Bool := c == 9 || c == 10 || c == 11 || c == 12 || c == 13 || c == 32

/-- `text.translate(self.unicode_whitespace_trans)`, `Lib/textwrap.py:66` and `:153`: each character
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

/-- `letter = r'[^\d\W]'`, `Lib/textwrap.py:75`: `\w` but not `\d` (`Py_UNICODE_ISDECIMAL`,
Modules/_sre/sre.c:167). -/
def isLt (c : Nat) : Bool := isW c && !PyLean.UnicodeObj.isDecimalDigit c

/-- `word_punct = r'[\w!"\'&.,?]'`, `Lib/textwrap.py:74`. -/
def isWp (c : Nat) : Bool := isW c || c == 33 || c == 34 || c == 39 || c == 38 || c == 46 || c == 44 || c == 63

/-- `-{2,}\w` at the start of `r` (`Lib/textwrap.py:82` and `:91`): a run of two or more hyphens and
then a word character. -/
def dashesWord (r : List Nat) : Bool :=
  decide (2 ≤ (r.takeWhile (· == 45)).length) &&
    match r.dropWhile (· == 45) with
    | c :: _ => isW c
    | [] => false

/-- The hyphen alternative, `Lib/textwrap.py:86-87`, at a hyphen with `back` before it (reversed) and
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

/-- `%(nws)s+? (?: ... )`, `Lib/textwrap.py:84-92`: the lazy loop over one more non-whitespace
character. `acc` (non-empty) is taken, `back` is everything before the current position, reversed,
and `rest` is what follows. At each position the three alternatives are tried in order: hyphen
(:86-87, takes the hyphen), end of word (:89), em-dash (:91). It gives the match and what is left. -/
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

/-- `wordsep_re.split(text)` with the empty strings dropped, `Lib/textwrap.py:78-95` and `:173`, `:176`. The
three alternatives of the group are tried in order at the current position, and one always matches a
non-empty piece there, so the pieces between matches are all empty: whitespace (:80), em-dash
(:82), or a word (:84-92). `back` is the text before the position, reversed, which the lookbehinds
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

/-- `wordsep_simple_re.split(text)` with the empty strings dropped, `Lib/textwrap.py:102` and `:175-176`:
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

/-- `sentence_end_re.search(chunk)`, `Lib/textwrap.py:107-110`: `[a-z][\.\!\?][\"\']?\z`. -/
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

/-- The keyword loop of `initialize_locals` (Python/ceval.c:1803-1903) for `wrap(text, width=70,
**kwargs)` and `fill`, with `text` given positionally: a `text` keyword is "got multiple values"; a
`width` keyword is too when `width` was given positionally or by an earlier keyword; every other name
goes to `**kwargs` (:1882-1886). -/
def modKwCheck (fname : String) (hasPos : Bool) : Bool → List Kw → Py Unit
  | _, [] => .ok ()
  | seenW, .width _ :: r =>
    if hasPos || seenW then .error (.typeError s!"{fname}() got multiple values for argument 'width'")
    else modKwCheck fname hasPos true r
  | seenW, .other n _ :: r =>
    if n = "text" then .error (.typeError s!"{fname}() got multiple values for argument 'text'")
    else modKwCheck fname hasPos seenW r
  | seenW, _ :: r => modKwCheck fname hasPos seenW r

/-- A `width` keyword. -/
def isWkw : Kw → Bool
  | .width _ => true
  | _ => false

/-- The binding of `wrap(text, *wpos, **kws)` / `fill` (Python/ceval.c:1738-1984): the keywords, then
more than two positional arguments (:1906-1910), then `width` from `wpos`, the keyword or the default
70 (`Lib/textwrap.py:373`, `:386`), then `TextWrapper(width=width, **kwargs)` (:383, :395), the keywords
other than `width` in their order. -/
def modArgs (fname : String) (wpos : List PArg) (kws : List Kw) : Py Cfg := do
  modKwCheck fname (!wpos.isEmpty) false kws
  if wpos.length > 1 then
    throw (.typeError s!"{fname}() takes from 1 to 2 positional arguments but {wpos.length + 1} were given")
  let width ← asInt wpos[0]? (kwWidth kws)
  bindInit [] (.width width :: kws.filter (fun k => !isWkw k))

/-- `textwrap.wrap`, `Lib/textwrap.py:373-384`. -/
def modWrap (text : List Nat) (wpos : List PArg) (kws : List Kw) : Py L := do
  let w ← modArgs "wrap" wpos kws
  wrapM w text

/-- `textwrap.fill`, `Lib/textwrap.py:386-396`. -/
def modFill (text : List Nat) (wpos : List PArg) (kws : List Kw) : Py (List Nat) := do
  let w ← modArgs "fill" wpos kws
  fillM w text

/-- `' '.join(text.strip().split())`, `Lib/textwrap.py:411`. -/
def collapse (text : List Nat) : Py (List Nat) := do
  let parts ← StrSearch.strSplit (StrSearch.strStrip text none .both) none (-1)
  return [32].intercalate parts

/-- The body of `textwrap.shorten`, `Lib/textwrap.py:410-411`, once the call is bound (`shortenCall`):
`kws` is the `**kwargs` dict, in order. Building `width=width, max_lines=1, **kwargs` fails on a
`max_lines` key before the call (`DICT_MERGE`); then `TextWrapper.__init__` binds those keywords
(`bindInit`, so a `self` key is "got multiple values" and an unknown one "unexpected"). -/
def shortenM (text : List Nat) (width : Int) (kws : List Kw) : Py (List Nat) := do
  if kws.any (fun k => k.name == "max_lines") then
    throw (.typeError "textwrap.TextWrapper() got multiple values for keyword argument 'max_lines'")
  let w ← bindInit [] (.width width :: .maxLines (some 1) :: kws)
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

/-- A class in the MRO of a raised exception: the two classes `dedent`'s `except` names, or another
(`other` never names either of them). -/
inductive ExcCls where
  | attributeError
  | typeError
  | other (name : String)
  deriving Repr, DecidableEq, Inhabited

/-- The argument of `dedent`: a `str`, or another object whose `split('\n')` raises `exc`, an
instance of a class whose MRO is `mro`. -/
inductive DArg where
  | str (s : List Nat)
  | other (qualname : String) (exc : PyExc) (mro : List ExcCls)

/-- `except (AttributeError, TypeError)`, `Lib/textwrap.py:431`: `PyErr_GivenExceptionMatches`
(Python/errors.c:338-366) tries each class of the tuple; `PyType_IsSubtype` looks for it in the MRO of
the exception's class (Objects/typeobject.c:2944-2960), so subclasses are caught. -/
def dedentCatches (mro : List ExcCls) : Bool := mro.contains .attributeError || mro.contains .typeError

/-- `textwrap.dedent`, `Lib/textwrap.py:416-444`. -/
def dedentM : DArg → Py (List Nat)
  | .other q e mro =>
    if dedentCatches mro then .error (.typeError s!"~expected str object, not '{q}'")
    else .error e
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

/-! ## Binding a call to a module function

`initialize_locals`, Python/ceval.c:1738-1984, for the five module functions, whose parameters are all
positional-or-keyword (no `/`, `*args` or keyword-only parameter), so `positional_only_passed_as_keyword`
and the keyword-only checks never run. -/

/-- The signature of a module function: its `__qualname__`, its parameters in order (`co_argcount`
of them), how many of the last ones have defaults (`len(__defaults__)`), and whether it takes
`**kwargs` (`CO_VARKEYWORDS`). -/
structure Sig where
  fname : String
  params : List String
  ndef : Nat
  varkw : Bool

/-- `def wrap(text, width=70, **kwargs)`, `Lib/textwrap.py:373`. -/
def wrapSig : Sig := ⟨"wrap", ["text", "width"], 1, true⟩
/-- `def fill(text, width=70, **kwargs)`, `Lib/textwrap.py:386`. -/
def fillSig : Sig := ⟨"fill", ["text", "width"], 1, true⟩
/-- `def shorten(text, width, **kwargs)`, `Lib/textwrap.py:398`. -/
def shortenSig : Sig := ⟨"shorten", ["text", "width"], 0, true⟩
/-- `def dedent(text)`, `Lib/textwrap.py:416`. -/
def dedentSig : Sig := ⟨"dedent", ["text"], 0, false⟩
/-- `def indent(text, prefix, predicate=None)`, `Lib/textwrap.py:447`. -/
def indentSig : Sig := ⟨"indent", ["text", "prefix", "predicate"], 1, false⟩

/-- The keyword loop, Python/ceval.c:1806-1902, with the first `npos` parameters bound by the
positional arguments (:1765-1774; `take` stops at `co_argcount`, :1765-1770). For each keyword name in
order: a parameter already bound, by a positional argument or an earlier keyword, is "got multiple
values" (:1894-1899); another parameter is bound (:1901); a name that is no parameter goes to `**kwargs`
(:1882-1886) or, without one, is "unexpected keyword argument" (:1842-1880; the ". Did you mean"
suffix is not rendered, hence `~`). `seen` holds the parameters bound by keyword so far. -/
def sigKwLoop (s : Sig) (npos : Nat) : List String → List String → Py Unit
  | _, [] => .ok ()
  | seen, n :: r =>
    if s.params.contains n then
      if (s.params.take npos).contains n || seen.contains n then
        .error (.typeError s!"{s.fname}() got multiple values for argument '{n}'")
      else sigKwLoop s npos (n :: seen) r
    else if s.varkw then sigKwLoop s npos seen r
    else .error (.typeError s!"~{s.fname}() got an unexpected keyword argument '{n}'")

/-- `too_many_positional`, Python/ceval.c:1616-1671, with no keyword-only parameter (`kwonly_given`
is 0): "from A to B" when there are defaults, else the count. -/
def sigTooMany (s : Sig) (ngiven : Nat) : String :=
  let argc := s.params.length
  let sig := if s.ndef = 0 then s!"{argc}" else s!"from {argc - s.ndef} to {argc}"
  let plural := if s.ndef = 0 then argc != 1 else true
  let ps := if plural then "s" else ""
  let tail := if ngiven = 1 then " was given" else " were given"
  s!"{s.fname}() takes {sig} positional argument{ps} but {ngiven}{tail}"

/-- `format_missing`, Python/ceval.c:1514-1574: "a", "a and b", "a, b, and c". -/
def fmtNames : List String → String
  | [] => ""
  | [a] => a
  | [a, b] => s!"{a} and {b}"
  | names => ", ".intercalate (names.take (names.length - 2)) ++
      s!", {names.getD (names.length - 2) ""}, and {names.getD (names.length - 1) ""}"

/-- `missing_arguments` (Python/ceval.c:1577-1613) for positional parameters: the names, each its
`repr`, in parameter order. -/
def sigMissing (s : Sig) (names : List String) : String :=
  let ps := if names.length = 1 then "" else "s"
  let quoted := names.map fun n => "'" ++ n ++ "'"
  s!"{s.fname}() missing {names.length} required positional argument{ps}: {fmtNames quoted}"

/-- The required parameters (no default) that neither a positional argument nor a keyword bound,
Python/ceval.c:1913-1921. -/
def sigMissingNames (s : Sig) (npos : Nat) (names : List String) : List String :=
  ((s.params.take (s.params.length - s.ndef)).drop npos).filter (fun p => !names.contains p)

/-- `initialize_locals`, Python/ceval.c:1738-1984, as far as it can fail: the keyword loop, then the
count of positional arguments (:1906-1910), then the missing required parameters (:1913-1926). `npos`
positional arguments and the keyword names in call order. -/
def bindArgs (s : Sig) (npos : Nat) (names : List String) : Py Unit := do
  sigKwLoop s npos [] names
  if s.params.length < npos then throw (.typeError (sigTooMany s npos))
  let missing := sigMissingNames s npos names
  if !missing.isEmpty then throw (.typeError (sigMissing s missing))

/-- The keyword arguments collected in `**kwargs`: those naming no parameter, in call order
(Python/ceval.c:1882-1886). -/
def toKwargs (s : Sig) (kws : List Kw) : List Kw := kws.filter (fun k => !s.params.contains k.name)

/-- `text`, bound by the first positional argument or by the `text=` keyword, whose value is `tkw`
(a call has at most one keyword of a name; a second one never binds). A non-`str` text is outside the
model. -/
def textArg (pos : List PArg) (tkw : List Nat) : Py (List Nat) :=
  match pos[0]? with
  | some (PArg.str t) => .ok t
  | some _ => .error scopeErr
  | none => .ok tkw

/-- `wrap(*pos, **kws)` / `fill` (`s` is `wrapSig` / `fillSig`, `body` `wrapM` / `fillM`),
`Lib/textwrap.py:373-396`: binding, then `TextWrapper(width=width, **kwargs)` (:383, :395) and its
`wrap` / `fill` (:384, :396). A `text=` keyword is `Kw.other "text"` with the value `tkw`. -/
def modCall {β : Type} (s : Sig) (body : Cfg → List Nat → Py β) (pos : List PArg) (kws : List Kw)
    (tkw : List Nat) : Py β := do
  bindArgs s pos.length (kws.map Kw.name)
  let text ← textArg pos tkw
  let width ← asInt pos[1]? (kwWidth kws)
  let w ← bindInit [] (.width width :: toKwargs s kws)
  body w text

def wrapCall (pos : List PArg) (kws : List Kw) (tkw : List Nat) : Py L := modCall wrapSig wrapM pos kws tkw

def fillCall (pos : List PArg) (kws : List Kw) (tkw : List Nat) : Py (List Nat) := modCall fillSig fillM pos kws tkw

/-- `shorten(*pos, **kws)`, `Lib/textwrap.py:398-411`: binding, then the body `shortenM` with the
`**kwargs` dict. -/
def shortenCall (pos : List PArg) (kws : List Kw) (tkw : List Nat) : Py (List Nat) := do
  bindArgs shortenSig pos.length (kws.map Kw.name)
  let text ← textArg pos tkw
  let width ← asInt pos[1]? (kwWidth kws)
  shortenM text width (toKwargs shortenSig kws)

/-- The argument bound to parameter number `i`, named `n`: the positional argument, else the first
keyword of that name. -/
def pick {α : Type} (pos : List α) (kws : List (String × α)) (i : Nat) (n : String) : Option α :=
  match pos[i]? with
  | some a => some a
  | none => kws.lookup n

/-- Not a Python outcome: a required parameter left unbound, which `bindArgs` has already refused. -/
def unboundErr : PyExc := .named "ModelScope" "unbound parameter"

/-- `dedent(*pos, **kws)`, `Lib/textwrap.py:416-444`. -/
def dedentCall (pos : List DArg) (kws : List (String × DArg)) : Py (List Nat) := do
  bindArgs dedentSig pos.length (kws.map (·.1))
  match pick pos kws 0 "text" with
  | some t => dedentM t
  | none => .error unboundErr

/-- An argument of `indent`: a `str`, a predicate (`None` or a callable, as `Pred`), or an object of
another type (outside the model when it binds). -/
inductive IArg where
  | str (s : List Nat)
  | pred (p : Pred)
  | other

def iStr : Option IArg → Py (List Nat)
  | some (.str s) => .ok s
  | some _ => .error scopeErr
  | none => .error unboundErr

/-- `predicate=None` by default, `Lib/textwrap.py:447`. -/
def iPred : Option IArg → Py Pred
  | some (.pred p) => .ok p
  | some _ => .error scopeErr
  | none => .ok none

/-- `indent(*pos, **kws)`, `Lib/textwrap.py:447-469`. -/
def indentCall (pos : List IArg) (kws : List (String × IArg)) : Py (List Nat) := do
  bindArgs indentSig pos.length (kws.map (·.1))
  let text ← iStr (pick pos kws 0 "text")
  let pre ← iStr (pick pos kws 1 "prefix")
  let pred ← iPred (pick pos kws 2 "predicate")
  indentM text pre pred

end PyLean.TextLibs.Textwrap
