import PyLean.ImportSys.ResMplex
import PyLean.UnicodeObj.TextCase
import PyLean.StrSearch.Model

/-!
`importlib.metadata` (CPython 3.15.2), the text-level bodies of `Lib/importlib/metadata/__init__.py`
and `_collections.py`: the entry-point pattern (`EntryPoint.pattern`, `:184-188`, matched by
`_match`, `:239-249`) and `extras` (`:235-237`), `Sectioned.read`/`valid`/`section_pairs`
(`:116-137`), `Pair.parse` (`_collections.py:32-34`), `Prepared.normalize`/`legacy_normalize`
(`:957-977`), `PathDistribution._name_from_stem` (`:1049-1064`), `FileHash.__init__`/`__repr__`
(`:392-396`) and the requirement conversion (`:689-726`).

A `str` is the list of its code points (`UStr`). The `str` methods these bodies call are those of
CPython: `str.lower` is `UnicodeObj.doLower` (full case mapping, final sigma) behind the ASCII
fast path, `str.strip()` strips `Py_UNICODE_ISSPACE`, `str.splitlines()` is
`StrSearch.strSplitlines` (`Py_UNICODE_ISLINEBREAK`, `\r\n` one break), the `re` classes `\w` and
`\s` of a `str` pattern are `Py_UNICODE_ISALNUM(c) || c == '_'` and `Py_UNICODE_ISSPACE`
(`Modules/_sre/sre_lib.h`, `SRE_UNI_IS_WORD`/`SRE_UNI_IS_SPACE`).

The pattern `(?P<module>[\w.]+)\s*(:\s*(?P<attr>[\w.]+)\s*)?((?P<extras>\[.*\])\s*)?$` is matched
by `re.match` (anchored at 0, no flags: `.` is any code point but `\n`, `$` matches at the end or
before a final `\n`). `epParse` is that match in `sre`'s backtracking order: the classes
`[\w.]`, `\s`, `:` and `[` are pairwise disjoint, so the greedy runs never give back (a shorter
run leaves a character that no later item accepts); the attribute group is tried first and
skipped only when it fails; `\[.*\]` takes the last `]` before the first `\n` after which only
whitespace remains (the greedy `.*` backs off one code point at a time, and `\s*$` accepts exactly
an all-whitespace rest). The difftest checks this against `re` on 3.15.2.
-/

namespace PyLean.ImportSys.Meta

open PyLean.ImportSys.Rsrc PyLean.ImportSys.CachePath

/-- `\w` for a `str` pattern. -/
def isWordCh (c : Nat) : Bool := UnicodeObj.isAlnum c || c == 95
/-- `[\w.]`. -/
def isWC (c : Nat) : Bool := isWordCh c || c == 46
/-- `\s`, and `str.strip()`'s whitespace. -/
def isSp (c : Nat) : Bool := UnicodeObj.isSpace c

/-- `str.lower()` (`unicode_lower_impl`, `Objects/unicodeobject.c`): the ASCII fast path, else
`case_operation(self, do_lower)`. -/
def lowerS (s : UStr) : UStr :=
  if UnicodeObj.isAscii s then UnicodeObj.asciiUpperOrLower true s else (UnicodeObj.doLower s).res

/-- `str.strip()` with no argument. -/
def stripS (s : UStr) : UStr := ((s.dropWhile isSp).reverse.dropWhile isSp).reverse

/-- `str.splitlines()`. -/
def splitlinesS (s : UStr) : List UStr := StrSearch.strSplitlines s false

/-- The first index of a non-empty `sep` in `s`. -/
def findSub (sep : UStr) : UStr → Nat → Option Nat
  | [], _ => if sep = [] then some 0 else none
  | c :: cs, i => if sep.isPrefixOf (c :: cs) then some i else findSub sep cs (i + 1)

/-- `s.partition(sep)` for a non-empty `sep`: `(head, found, tail)`. -/
def partitionS (s sep : UStr) : UStr × Bool × UStr :=
  match findSub sep s 0 with
  | some i => (s.take i, true, s.drop (i + sep.length))
  | none => (s, false, [])

/-- `s.replace(a, b)` for one-character `a` and `b`. -/
def replaceCh (a b : Nat) (s : UStr) : UStr := s.map (fun c => if c = a then b else c)

/-- `value.replace("__", "_")`: left to right, non-overlapping. -/
def replUU : UStr → UStr
  | [] => []
  | c :: r => if c = 95 ∧ r.head? = some 95 then 95 :: replUU r.tail else c :: replUU r
termination_by s => s.length
decreasing_by all_goals simp_wf; all_goals (cases r <;> simp <;> omega)

/-- `"__" in value`. -/
def hasUU : UStr → Bool
  | [] => false
  | c :: r => (c = 95 ∧ r.head? = some 95) || hasUU r

/-- `while "__" in value: value = value.replace("__", "_")`. Fuel bounds the loop (each pass
shortens the value, so `len + 1` passes always suffice: `normalize_fuel_enough`). -/
def condense : Nat → UStr → UStr
  | 0, v => v
  | n + 1, v => if hasUU v then condense n (replUU v) else v

/-- `Prepared.normalize(name)`, `__init__.py:957-969`, for a `str` name. -/
def normalize (name : UStr) : UStr :=
  let value := replaceCh 46 95 (replaceCh 45 95 (lowerS name))
  condense (value.length + 1) value

/-- `Prepared.legacy_normalize(name)`, `__init__.py:971-977`. -/
def legacyNormalize (name : UStr) : UStr := replaceCh 45 95 (lowerS name)

/-! ### `os.path.splitext` and `_name_from_stem` -/

/-- `p.rfind(c)` for one code point: the last index, `-1` when absent. -/
def rfindAux (c : Nat) : UStr → Nat → Int → Int
  | [], _, best => best
  | x :: xs, i, best => rfindAux c xs (i + 1) (if x = c then i else best)

def rfindCh (c : Nat) (p : UStr) : Int := rfindAux c p 0 (-1)

/-- The leading-dot loop of `genericpath._splitext` (`Lib/genericpath.py:182-186`): a position
before the dot that is not `.` splits there. -/
def leadDots (p : UStr) (dot : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | n + 1, i => if i < dot then (if p[i]? ≠ some 46 then true else leadDots p dot n (i + 1)) else false

/-- `posixpath.splitext(p)` for a `str` (`Lib/posixpath.py:118-126`, `Lib/genericpath.py:167-188`):
`sep = '/'`, no `altsep`. -/
def splitext (p : UStr) : UStr × UStr :=
  let sepIndex := rfindCh 47 p
  let dotIndex := rfindCh 46 p
  if dotIndex > sepIndex then
    let fi := (sepIndex + 1).toNat
    if leadDots p dotIndex.toNat p.length fi then (p.take dotIndex.toNat, p.drop dotIndex.toNat)
    else (p, [])
  else (p, [])

/-- `PathDistribution._name_from_stem(stem)`, `__init__.py:1049-1064`: the extension must be
exactly `.dist-info` or `.egg-info` (else `None`); the name is the part before the first `-`. -/
def nameFromStem (stem : UStr) : Option UStr :=
  let (filename, ext) := splitext stem
  if ext ≠ u ".dist-info" ∧ ext ≠ u ".egg-info" then none
  else some (partitionS filename (u "-")).1

/-! ### `FileHash` -/

/-- `FileHash(spec)`: `self.mode, _, self.value = spec.partition('=')` (`__init__.py:392-393`). -/
def fileHash (spec : UStr) : UStr × UStr :=
  let (m, _, v) := partitionS spec (u "=")
  (m, v)

/-- `FileHash.__repr__`, `__init__.py:395-396` (`str` fields: `format(s, '')` is `s`). -/
def fileHashRepr (mode value : UStr) : UStr :=
  u "<FileHash mode: " ++ mode ++ u " value: " ++ value ++ u ">"

/-! ### The entry-point pattern -/

/-- The end of a match at a position: `$` (end of string, or a final `\n`). -/
def dollarOk (r : UStr) : Bool := r = [] || r = [10]

/-- The `]` of `t` (after the `[`) that `\[.*\]\s*$` ends at: the last one before the first
`\n` with only whitespace after it, the first one `sre`'s backtracking tries. -/
def lastCloseAux : UStr → Nat → Option Nat → Option Nat
  | [], _, best => best
  | c :: cs, i, best =>
    if c = 10 then best else lastCloseAux cs (i + 1) (if c = 93 ∧ cs.all isSp then some i else best)

def lastClose (t : UStr) : Option Nat := lastCloseAux t 0 none

/-- The extras group and `$` from a position: `((?P<extras>\[.*\])\s*)?$`. -/
def extrasEnd (r : UStr) : Option (Option UStr) :=
  match r with
  | 91 :: t =>
    match lastClose t with
    | some e => some (some (91 :: t.take (e + 1)))
    | none => if dollarOk r then some none else none
  | _ => if dollarOk r then some none else none

/-- `EntryPoint.pattern.match(value)` on a `str`: `(module, attr, extras)` or no match. -/
def epParse (s : UStr) : Option (UStr × Option UStr × Option UStr) :=
  let m := s.takeWhile isWC
  if m = [] then none
  else
    let r2 := (s.dropWhile isWC).dropWhile isSp
    let withAttr : Option (UStr × UStr) := match r2 with
      | 58 :: t =>
        let t1 := t.dropWhile isSp
        let a := t1.takeWhile isWC
        if a = [] then none else some (a, (t1.dropWhile isWC).dropWhile isSp)
      | _ => none
    match withAttr with
    | some (a, r3) =>
      match extrasEnd r3 with
      | some ex => some (m, some a, ex)
      | none => none
    | none =>
      match extrasEnd r2 with
      | some ex => some (m, none, ex)
      | none => none

/-- The maximal runs of characters satisfying `p`, in order: `re.findall(r'\w+', s)` for
`p = isWordCh`, `s.split()` for `p = not isSp`. -/
def runsOf (p : Nat → Bool) : Nat → UStr → List UStr
  | 0, _ => []
  | n + 1, s =>
    let s1 := s.dropWhile (fun c => !p c)
    if s1 = [] then [] else s1.takeWhile p :: runsOf p n (s1.dropWhile p)

def findWords (s : UStr) : List UStr := runsOf isWordCh (s.length + 1) s

/-- `s.split()`. -/
def splitWs (s : UStr) : List UStr := runsOf (fun c => !isSp c) (s.length + 1) s

/-- The message of `_match`'s `ValueError` (`__init__.py:243-247`). -/
def epMsg : String :=
  "Invalid object reference. See https://packaging.python.org/en/latest/specifications/entry-points/#data-model"

/-! ### `Sectioned`, `Pair.parse` -/

/-- `Pair(name, value)`; a section's name is `None` before the first header. -/
structure Pair where
  name : Option UStr
  value : UStr
  deriving DecidableEq

/-- `Sectioned.valid(line)`, `__init__.py:135-137`, on a `str` line: `line and not
line.startswith('#')`, so the empty line itself (falsy) or a `bool`. -/
def validV {O : Type} (line : UStr) : V O :=
  if line = [] then .str [] else .bool !((u "#").isPrefixOf line)

/-- The `filter_` of `Sectioned.read`: `None` (the line's truth) or a callable whose result's
truth decides (`filter_next`, `Python/bltinmodule.c`). -/
def keepLine {S O : Type} (d : D S O) (filt : Option (V O)) (line : UStr) : R S O Bool :=
  match filt with
  | none => pure (line ≠ [])
  | some f => do
    let r ← d.call f [.str line] []
    d.truth r

/-- The loop of `Sectioned.read(text, filter_)`, `__init__.py:124-133`, drained (`list(...)`):
over `filter(filter_, map(str.strip, text.splitlines()))`; a line `[...]` sets the name
(`value.strip('[]')`) and is not yielded; other lines are `Pair(name, value)`. A `StopIteration`
from `filter_` ends the `filter` (it is the `filter`'s `__next__` raising it, so the `for` loop
stops); other exceptions propagate. -/
def readLoop {S O : Type} (d : D S O) (filt : Option (V O)) :
    List UStr → Option UStr → List Pair → R S O (List Pair)
  | [], _, acc => pure acc
  | l :: ls, name, acc => do
    let v := stripS l
    match ← pyNext (do let k ← keepLine d filt v; pure (some k)) with
    | none => pure acc
    | some false => readLoop d filt ls name acc
    | some true =>
      if (u "[").isPrefixOf v ∧ (u "]").isPrefixOf v.reverse then
        readLoop d filt ls (some (stripBr v)) acc
      else readLoop d filt ls name (acc ++ [⟨name, v⟩])
where
  /-- `value.strip('[]')`. -/
  stripBr (v : UStr) : UStr :=
    ((v.dropWhile (fun c => c = 91 ∨ c = 93)).reverse.dropWhile (fun c => c = 91 ∨ c = 93)).reverse

def sectionedRead {S O : Type} (d : D S O) (filt : Option (V O)) (text : UStr) : R S O (List Pair) :=
  readLoop d filt (splitlinesS text) none []

/-- The pure filter `Sectioned.valid` applies (its `bool`/falsy-`''` result's truth). -/
def validKeep (line : UStr) : Bool := line ≠ [] && !((u "#").isPrefixOf line)

/-- `Sectioned.read(text, filter_=Sectioned.valid)` (no user code). -/
def readValid : List UStr → Option UStr → List Pair → List Pair
  | [], _, acc => acc
  | l :: ls, name, acc =>
    let v := stripS l
    if !validKeep v then readValid ls name acc
    else if (u "[").isPrefixOf v ∧ (u "]").isPrefixOf v.reverse then
      readValid ls (some (readLoop.stripBr v)) acc
    else readValid ls name (acc ++ [⟨name, v⟩])

/-- `str.split("=", 1)`. -/
def split1 (t : UStr) : List UStr :=
  match partitionS t (u "=") with
  | (a, true, b) => [a, b]
  | (a, false, _) => [a]

/-- `Pair.parse(text)`, `_collections.py:32-34`: `cls(*map(str.strip, text.split("=", 1)))`; a
text without `=` gives one argument, and the namedtuple's `__new__` raises. -/
def pairParse {O : Type} (text : UStr) : Except (PE O) (UStr × UStr) :=
  match (split1 text).map stripS with
  | [a, b] => .ok (a, b)
  | _ => .error (mkE "TypeError" "Pair.__new__() missing 1 required positional argument: 'value'")

/-- `Sectioned.section_pairs(text)`, `__init__.py:116-122`, drained: the sections of
`read(text, filter_=valid)` with a name, each value parsed (the first failure propagates). -/
def sectionPairs {O : Type} (text : UStr) : Except (PE O) (List (UStr × UStr × UStr)) :=
  ((readValid (splitlinesS text) none []).filterMap fun p => p.name.map (·, p.value)).mapM
    fun (n, v) => do let (a, b) ← pairParse v; pure (n, a, b)

/-! ### `_convert_egg_info_reqs_to_simple_reqs` -/

/-- `make_condition(name)`, `:705-706`: `name and f'extra == "{name}"'`. -/
def makeCondition (name : UStr) : UStr := if name = [] then [] else u "extra == \"" ++ name ++ u "\""

/-- `quoted_marker(section)`, `:708-713`. -/
def quotedMarker (sec : Option UStr) : UStr :=
  let s := sec.getD []
  let (extra, _, markers0) := partitionS s (u ":")
  let markers := if extra ≠ [] ∧ markers0 ≠ [] then u "(" ++ markers0 ++ u ")" else markers0
  let conds := [markers, makeCondition extra].filter (· ≠ [])
  if conds = [] then [] else u "; " ++ (u " and ").intercalate conds

/-- `url_req_space(req)`, `:715-721`: one space when `'@'` is in the requirement. -/
def urlReqSpace (req : UStr) : UStr := if req.contains 64 then [32] else []

/-- The generator body, `:723-725`, drained. -/
def convertReqs (sections : List Pair) : List UStr :=
  sections.map fun p => p.value ++ urlReqSpace p.value ++ quotedMarker p.name

end PyLean.ImportSys.Meta
