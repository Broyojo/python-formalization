import PyLean.TextLibs.FnmatchModel
import PyLean.UnicodeObj.FormatStr

/-!
`string.Template`, `Lib/string/__init__.py:55-197` (CPython 3.15.2).

Scope. A `str` is the list of its code points. The class attributes `delimiter`, `idpattern`
and `braceidpattern` are `str` (`braceidpattern` may be `None`), `flags` is `None` or a
non-negative int (a `RegexFlag` combination); these are the documented types. The compiled
pattern (`self.pattern`) is seen through what `pattern.sub`/`pattern.finditer` read from it:
the subject string and its matches, non-overlapping and in order (`Pat.scan`); a match answers
`group(name)` for the four names (an error when the pattern has no such group), `start('invalid')`,
`group()` and its span. For the default class attributes (`delimiter` '$', `idpattern`
`(?a:[_a-z][_a-z0-9]*)`, `braceidpattern` None, `flags` None so `re.IGNORECASE`) the pattern is
`patD`, a scanner equivalent to the compiled regex: every '$' not inside an earlier match starts
a match, '$$' is `escaped`, '$' and a maximal ASCII identifier (letters of either case, digits,
'_', not starting with a digit) is `named`, '${' identifier '}' is `braced`, anything else is
`invalid` with an empty group right after the '$'. A subclass's pattern is any `Pat` (the
difftest passes the matches the real `re` finds). Mapping values have a fallible `str()`
(`strV`); the mapping is any fallible `__getitem__` (`get`); `**kws` is a dict. An exception is a
`PyExc`: `except KeyError` catches `.keyError` (KeyError subclasses are represented as KeyError).
`re.compile` is a fallible callback of the source and the flags. Classes are modelled by the
state `_compile_pattern` reads and writes (`TCls`).
-/

namespace PyLean.TextLibs.StringMod

open PyLean

abbrev Str := List Nat

/-- An ASCII string literal as code points. -/
def L (s : String) : Str := s.toList.map Char.toNat

/-! ## The template object and its matches -/

/-- `self.template`: a `str`, a `bytes`-like object, or anything else (by type name). -/
inductive TObj where
  | str (s : Str)
  | bytes
  | other (tp : String)
  deriving Repr, DecidableEq

/-- `Template.__init__`, `Lib/string/__init__.py:111-112`: `self.template = template`, any object,
unchanged. -/
structure TInst where
  template : TObj
  deriving Repr, DecidableEq

def tInit (template : TObj) : TInst := { template := template }

/-- A match object: `group(name)` for the four group names (`none` when the group did not
participate; an error when the pattern has no group of that name), `start('invalid')`, `group()`
and the span `[start, stop)` of the whole match. -/
structure TMatch where
  escaped : Py (Option Str)
  named : Py (Option Str)
  braced : Py (Option Str)
  invalid : Py (Option Str)
  invStart : Nat
  whole : Str
  start : Nat
  stop : Nat

/-- The compiled pattern as `sub` and `finditer` see it: the subject string and its matches, or
the exception of the call (a template that is not a `str`). -/
structure Pat where
  scan : TObj → Py (Str × List TMatch)

/-! ## The default pattern -/

/-- `[_a-z]` under `re.IGNORECASE` and the `(?a:...)` local ASCII flag. -/
def isIdStart (c : Nat) : Bool := c == 95 || (65 ≤ c && c ≤ 90) || (97 ≤ c && c ≤ 122)

/-- `[_a-z0-9]` under `re.IGNORECASE` and ASCII. -/
def isIdCont (c : Nat) : Bool := isIdStart c || (48 ≤ c && c ≤ 57)

def escM (pos : Nat) : TMatch :=
  { escaped := .ok (some [36]), named := .ok none, braced := .ok none, invalid := .ok none,
    invStart := 0, whole := [36, 36], start := pos, stop := pos + 2 }

def namedM (pos : Nat) (w : Str) : TMatch :=
  { escaped := .ok none, named := .ok (some w), braced := .ok none, invalid := .ok none,
    invStart := 0, whole := 36 :: w, start := pos, stop := pos + 1 + w.length }

def bracedM (pos : Nat) (w : Str) : TMatch :=
  { escaped := .ok none, named := .ok none, braced := .ok (some w), invalid := .ok none,
    invStart := 0, whole := [36, 123] ++ w ++ [125], start := pos, stop := pos + 3 + w.length }

/-- `(?P<invalid>)`: the empty group right after the delimiter. -/
def invM (pos : Nat) : TMatch :=
  { escaped := .ok none, named := .ok none, braced := .ok none, invalid := .ok (some []),
    invStart := pos + 1, whole := [36], start := pos, stop := pos + 1 }

theorem dropWhile_len_le (p : Nat → Bool) (l : List Nat) : (l.dropWhile p).length ≤ l.length :=
  (List.dropWhile_suffix p).length_le

/-- `'{' identifier '}'` at the head of `u` (the text after "${"): the identifier when it is
there. -/
def bracedId (u : List Nat) : Option Str :=
  if (u.takeWhile isIdCont).head?.map isIdStart = some true ∧ (u.dropWhile isIdCont).head? = some 125
  then some (u.takeWhile isIdCont) else none

/-- The matches of the default pattern in `r`, the text from position `pos` on, as
`finditer` yields them: the alternatives of `Lib/string/__init__.py:99-104` in order. -/
def scanD (pos : Nat) : List Nat → List TMatch
  | [] => []
  | c :: t =>
    if c ≠ 36 then scanD (pos + 1) t
    else
      match t with
      | [] => [invM pos]
      | d :: u =>
        if d = 36 then escM pos :: scanD (pos + 2) u
        else if isIdStart d then
          namedM pos (d :: u.takeWhile isIdCont) ::
            scanD (pos + 2 + (u.takeWhile isIdCont).length) (u.dropWhile isIdCont)
        else if d = 123 ∧ (bracedId u).isSome then
          bracedM pos (u.takeWhile isIdCont) ::
            scanD (pos + 3 + (u.takeWhile isIdCont).length) (u.dropWhile isIdCont).tail
        else invM pos :: scanD (pos + 1) (d :: u)
termination_by l => l.length
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := dropWhile_len_le isIdCont u; omega)
    | (have := dropWhile_len_le isIdCont u; have := List.length_tail (l := u.dropWhile isIdCont); omega)

/-- `self.pattern` of the default class: `re` raises for a template that is not a `str`
(`getstring`, Modules/_sre/sre.c). -/
def patD : Pat where
  scan
    | .str s => .ok (s, scanD 0 s)
    | .bytes => .error (.typeError "cannot use a string pattern on a bytes-like object")
    | .other tp => .error (.typeError s!"expected string or bytes-like object, got '{tp}'")

/-! ## `pattern.sub` -/

/-- `pattern.sub(repl, string)` over the matches: the text between matches is kept and each
match is replaced by `repl(mo)`, called in order; the first exception propagates. -/
def subWith (s : Str) (f : TMatch → Py Str) : Nat → List TMatch → Py Str
  | pos, [] => .ok (s.drop pos)
  | pos, m :: ms => do
    let r ← f m
    let rest ← subWith s f m.stop ms
    .ok ((s.drop pos).take (m.start - pos) ++ r ++ rest)

/-! ## The mapping -/

/-- The positional `mapping` argument: not passed (`_sentinel_dict`), or any object whose
`__getitem__` is `get`. -/
inductive MapArg (V : Type) where
  | sentinel
  | given (get : Str → Py V)

def keyErr (k : Str) : PyExc := .keyError (UnicodeObj.toLeanString (UnicodeObj.unicodeRepr k))

/-- `kws[key]` for the dict of keyword arguments. -/
def dictGet {V : Type} (kws : List (Str × V)) (k : Str) : Py V :=
  match kws.lookup k with
  | some v => .ok v
  | none => .error (keyErr k)

/-- `ChainMap(kws, mapping)[key]`, `Lib/collections/__init__.py` `ChainMap.__getitem__` and
`__missing__`: `kws` first; a `KeyError` from `mapping` becomes `KeyError(key)`. -/
def chainGet {V : Type} (kws : List (Str × V)) (get : Str → Py V) (k : Str) : Py V :=
  match kws.lookup k with
  | some v => .ok v
  | none =>
    match get k with
    | .error (.keyError _) => .error (keyErr k)
    | r => r

/-- `Lib/string/__init__.py:129-133` (and :149-153): the mapping `convert` reads. -/
def lookupOf {V : Type} (mapping : MapArg V) (kws : List (Str × V)) : Str → Py V :=
  match mapping with
  | .sentinel => dictGet kws
  | .given get => if kws.isEmpty then get else chainGet kws get

/-! ## The methods -/

/-- `mo.group('named') or mo.group('braced')`. -/
def namedOrBraced (m : TMatch) : Py (Option Str) := do
  match ← m.named with
  | some (c :: cs) => .ok (some (c :: cs))
  | _ => m.braced

/-- `_invalid`, `Lib/string/__init__.py:116-126`: the line and column, from
`self.template[:i].splitlines(keepends=True)`. -/
def invalidLC (tmpl : Str) (i : Nat) : Nat × Nat :=
  let lines := StrSearch.strSplitlines (tmpl.take i) true
  if lines.isEmpty then (1, 1)
  else (lines.length, i - lines.dropLast.flatten.length)

def invalidMsg (lc : Nat × Nat) : PyExc :=
  .valueError s!"Invalid placeholder in string: line {lc.1}, col {lc.2}"

def tInvalid (tmpl : Str) (m : TMatch) : PyExc := invalidMsg (invalidLC tmpl m.invStart)

/-- `ValueError('Unrecognized named group in pattern', self.pattern)`: its text shows the
pattern's repr, which the model does not render. -/
def unrecognized : PyExc := .valueError "~Unrecognized named group in pattern"

/-- `convert` of `substitute`, `Lib/string/__init__.py:135-145`. `inv` is `self._invalid(mo)`
(looked up on `self`, so a subclass may override it); when it returns, the `raise` at :144-145
follows. -/
def convertSubH {V : Type} (strV : V → Py Str) (get : Str → Py V) (delim : Str)
    (inv : TMatch → Py Unit) (m : TMatch) : Py Str := do
  match ← namedOrBraced m with
  | some n => strV (← get n)
  | none =>
    if (← m.escaped).isSome then .ok delim
    else if (← m.invalid).isSome then do inv m; .error unrecognized
    else .error unrecognized

/-- `convert` with the default `_invalid`, which always raises. -/
def convertSub {V : Type} (strV : V → Py Str) (get : Str → Py V) (delim tmpl : Str)
    (m : TMatch) : Py Str :=
  convertSubH strV get delim (fun m => .error (tInvalid tmpl m)) m

/-- `Template.substitute`, `Lib/string/__init__.py:128-146`, for any `self._invalid` (`inv`, given
the template and the match). -/
def substituteH {V : Type} (pat : Pat) (strV : V → Py Str) (delim : Str)
    (inv : Str → TMatch → Py Unit) (self : TInst) (mapping : MapArg V) (kws : List (Str × V)) :
    Py Str := do
  let get := lookupOf mapping kws
  let (s, ms) ← pat.scan self.template
  subWith s (convertSubH strV get delim (inv s)) 0 ms

/-- `Template.substitute` with the default `_invalid`. -/
def substitute {V : Type} (pat : Pat) (strV : V → Py Str) (delim : Str) (self : TInst)
    (mapping : MapArg V) (kws : List (Str × V)) : Py Str :=
  substituteH pat strV delim (fun s m => .error (tInvalid s m)) self mapping kws

/-- `try: return r except KeyError: return whole`: a `KeyError` gives `whole`, anything else is
`r`. -/
def keyOr (r : Py Str) (whole : Str) : Py Str :=
  match r with
  | .error (.keyError _) => .ok whole
  | r => r

/-- `convert` of `safe_substitute`, `Lib/string/__init__.py:155-167`: the `try` covers the lookup
and `str()`. -/
def convertSafe {V : Type} (strV : V → Py Str) (get : Str → Py V) (delim : Str)
    (m : TMatch) : Py Str := do
  match ← namedOrBraced m with
  | some n => keyOr (do strV (← get n)) m.whole
  | none =>
    if (← m.escaped).isSome then .ok delim
    else if (← m.invalid).isSome then .ok m.whole
    else .error unrecognized

/-- `Template.safe_substitute`, `Lib/string/__init__.py:148-168`. -/
def safeSubstitute {V : Type} (pat : Pat) (strV : V → Py Str) (delim : Str) (self : TInst)
    (mapping : MapArg V) (kws : List (Str × V)) : Py Str := do
  let get := lookupOf mapping kws
  let (s, ms) ← pat.scan self.template
  subWith s (convertSafe strV get delim) 0 ms

/-- The loop of `is_valid`, `Lib/string/__init__.py:171-180`. -/
def isValidLoop : List TMatch → Py Bool
  | [] => .ok true
  | m :: ms => do
    if (← m.invalid).isSome then return false
    if (← m.named).isNone then
      if (← m.braced).isNone then
        if (← m.escaped).isNone then
          throw unrecognized
    isValidLoop ms

/-- `Template.is_valid`, `Lib/string/__init__.py:170-181`. -/
def isValid (pat : Pat) (self : TInst) : Py Bool := do
  let (_, ms) ← pat.scan self.template
  isValidLoop ms

/-- The loop of `get_identifiers`, `Lib/string/__init__.py:185-196`. -/
def getIdsLoop : List Str → List TMatch → Py (List Str)
  | ids, [] => .ok ids
  | ids, m :: ms => do
    let named ← namedOrBraced m
    match named with
    | some n =>
      if n ∉ ids then getIdsLoop (ids ++ [n]) ms else getIdsLoop ids ms
    | none =>
      if (← m.invalid).isNone then
        if (← m.escaped).isNone then
          throw unrecognized
      getIdsLoop ids ms

/-- `Template.get_identifiers`, `Lib/string/__init__.py:183-197`. -/
def getIdentifiers (pat : Pat) (self : TInst) : Py (List Str) := do
  let (_, ms) ← pat.scan self.template
  getIdsLoop [] ms

/-! ## The class: `_TemplatePattern`, `__init_subclass__`, `_compile_pattern` -/

/-- What `re.compile` gets as its pattern: a `str`, or another object (by type name). -/
inductive PSrc where
  | str (s : Str)
  | other (tp : String)
  deriving Repr, DecidableEq

/-- `cls.__dict__.get('pattern', _TemplatePattern)`: the descriptor (or no own entry), an
`re.Pattern`, or anything else. -/
inductive PatAttr (P : Type) where
  | sentinel
  | compiled (p : P)
  | src (o : PSrc)
  deriving Repr, DecidableEq

/-- The class state `_compile_pattern` reads (`delimiter`, `idpattern`, `braceidpattern`,
`flags` through the MRO, `pattern` from the class's own `__dict__`) and writes (`cls.flags`,
`cls.pattern`). -/
structure TCls (P : Type) where
  pattern : PatAttr P
  delimiter : Str
  idpattern : Str
  braceidpattern : Option Str
  flags : Option Nat
  deriving Repr, DecidableEq

/-- `re.escape` of a `str`, `Lib/re/__init__.py`: `pattern.translate(_special_chars_map)`. -/
def reEscape (s : Str) : Str := s.flatMap Fnmatch.reEscape1

/-- The f-string of `Lib/string/__init__.py:98-105`. -/
def patternText (delim id bid : Str) : Str :=
  L "\n            " ++ delim ++ L "(?:\n              (?P<escaped>" ++ delim ++
  L ")  |   # Escape sequence of two delimiters\n              (?P<named>" ++ id ++
  L ")       |   # delimiter and a Python identifier\n              {(?P<braced>" ++ bid ++
  L ")} |   # delimiter and a braced identifier\n              (?P<invalid>)             # Other ill-formed delimiter exprs\n            )\n            "

/-- `re.IGNORECASE` and `re.VERBOSE`. -/
def reIgnorecase : Nat := 2
def reVerbose : Nat := 64

/-- `Template._compile_pattern`, `Lib/string/__init__.py:82-109`: the result, and the class state
after the call (also when `re.compile` raises: `cls.flags` is set before it). -/
def compilePattern {P : Type} (reCompile : PSrc → Nat → Py P) (cls : TCls P) : Py P × TCls P :=
  let go (src : PSrc) : Py P × TCls P :=
    let cls1 := if cls.flags.isNone then { cls with flags := some reIgnorecase } else cls
    match reCompile src (cls1.flags.getD 0 ||| reVerbose) with
    | .ok p => (.ok p, { cls1 with pattern := .compiled p })
    | .error e => (.error e, cls1)
  match cls.pattern with
  | .compiled p => (.ok p, cls)
  | .sentinel =>
    let bid := match cls.braceidpattern with
      | some (c :: cs) => c :: cs
      | _ => cls.idpattern
    go (.str (patternText (reEscape cls.delimiter) cls.idpattern bid))
  | .src o => go o

/-- What `_TemplatePattern.__get__` returns: the descriptor itself, or a compiled pattern. -/
inductive GetRes (P : Type) where
  | descr
  | pat (p : P)
  deriving Repr, DecidableEq

/-- `_TemplatePattern.__get__`, `Lib/string/__init__.py:57-60`. `compile` is
`cls._compile_pattern` (looked up on `cls`, so a subclass may override it); the class state is
returned with the result. -/
def tpGet {P : Type} (compile : TCls P → Py P × TCls P) (cls : Option (TCls P)) :
    Py (GetRes P) × Option (TCls P) :=
  match cls with
  | none => (.ok .descr, none)
  | some c =>
    let (r, c') := compile c
    (GetRes.pat <$> r, some c')

/-- `Template.__init_subclass__`, `Lib/string/__init__.py:78-80`: `super().__init_subclass__()`
(`superInit`, the next class in the MRO; `object`'s does nothing), then `cls._compile_pattern()`
(`compile`, looked up on `cls`). -/
def initSubclass {P : Type} (superInit : Py Unit) (compile : TCls P → Py P × TCls P)
    (cls : TCls P) : Py Unit × TCls P :=
  match superInit with
  | .error e => (.error e, cls)
  | .ok () =>
    let (r, c') := compile cls
    ((fun _ => ()) <$> r, c')

end PyLean.TextLibs.StringMod
