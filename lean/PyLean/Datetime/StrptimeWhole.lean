import PyLean.Datetime.Strptime
import PyLean.CoreLibs.Functools.Eff
import PyLean.UnicodeObj.Repr

/-!
`Lib/_strptime.py` (CPython 3.15.2) from the call of `_strptime` on: `TimeRE.__init__`, `pattern`, `compile`, and `_strptime`
with its cache, as programs over any world.

A world `SWorld σ Rx` says what the calls that leave the file do. Each is any function of a state `σ`, so it can raise any
exception, and what it does to the state is kept when it raises:
* `getlang` is `_getlang()`, and `newLocale` is `LocaleTime()`, whose body is the subject of `strptime-locale-init-exact`;
* `tz` is `(time.tzname, time.daylight)`, which reading does not change;
* `warn` is `warnings.warn(message, DeprecationWarning, ...)`: it returns, or raises, as it does under `-W error`;
* `reCompile` is `re.compile(pattern, flags)`, and `rxMatch` is `format_regex.match(data_string)`. The `re` engine is not
  modelled here: the groups that a match gives are the world's answer.

Limits: strings are sequences of characters, so no lone surrogates, and an instance of a subclass of `str` is out of scope.
`_cache_lock` is held from :546 to :571, so nothing else changes the two caches there; a state `σ` does not hold them.
-/

namespace PyLean.Datetime

open PyLean PyLean.CoreLibs.Functools.Eff

/-- A `LocaleTime` object: what the check of the cache reads (:548-550), and the rest. -/
structure LocaleObj where
  lang : Option String × Option String
  tzname : String × String
  daylight : Int
  v : LocaleTimeV
  deriving Repr, Inhabited

/-- A match object: `end()`, and the named groups in the order of the pattern (`groupindex`, `groupdict()`), with `none` for one
that took no part. -/
structure StrpMatch where
  endPos : Nat
  groups : StrpFound
  deriving Repr, Inhabited

structure SWorld (σ Rx : Type) where
  getlang : EM σ (Option String × Option String)
  tz : σ → (String × String) × Int
  newLocale : EM σ LocaleObj
  warn : String → EM σ Unit
  reCompile : String → Nat → EM σ Rx
  rxMatch : Rx → String → EM σ (Option StrpMatch)

/-- A `TimeRE` object: `locale_time` and the dict. -/
structure TimeREObj where
  locale : LocaleObj
  map : String → Option String

/-- The text of the warning, _strptime.py:493-497. -/
def eWithoutYearMsg : String :=
  "Parsing dates involving a day of month without a year specified is ambiguous\n" ++
  "and fails to parse leap day. '%e' without a year will become an error in Python 3.17.\n" ++
  "To avoid trouble, add a specific year to the input and format.\n" ++
  "See https://github.com/python/cpython/issues/70647."

/-- `re.IGNORECASE`. -/
def IGNORECASE : Nat := 2

section
variable {σ Rx : Type}

/-- `TimeRE.pattern(format)`, _strptime.py:453-500, for `self` with the entries `map`. -/
def patternE (w : SWorld σ Rx) (map : String → Option String) (format : String) : EM σ String :=
  let s := quoteFormat (spaceFormat (escapeFormat format.toList))
  match replaceDirectives map s.length {} s with
  | .error k => raise (.keyError k)
  | .ok (t, f) =>
    if f.year then pure (String.ofList t)
    else if f.dayD then raise (.valueError dayWithoutYearMsg)
    else if f.dayE then do
      w.warn eWithoutYearMsg
      pure (String.ofList t)
    else pure (String.ofList t)

/-- `base.__setitem__(key, self.pattern(format))` for each pair in turn. -/
def setPatterns (w : SWorld σ Rx) : List (String × String) → (String → Option String) → EM σ (String → Option String)
  | [], map => pure map
  | (key, format) :: rest, map => do
    let p ← patternE w map format
    setPatterns w rest fun k => if k = key then some p else map k

/-- `TimeRE.__init__(self, locale_time)`, _strptime.py:343-431. `arg` is the argument: its truth test and the object. -/
def timeREInit (w : SWorld σ Rx) (arg : EM σ Bool × LocaleObj) : EM σ TimeREObj := do
  let t ← arg.1
  let lt ← if t then pure arg.2 else w.newLocale
  let map ← setPatterns w
    [("D", "%m/%d/%y"), ("F", "%Y-%m-%d"), ("T", "%H:%M:%S"), ("R", "%H:%M"), ("r", lt.v.lcTimeAmpm),
      ("X", lt.v.lcTime), ("x", lt.v.lcDate), ("c", lt.v.lcDateTime)]
    (fun k => (timeREBase lt.v).lookup k)
  pure ⟨lt, map⟩

/-- `TimeRE.compile(format)`, _strptime.py:502-504. -/
def compileE (w : SWorld σ Rx) (map : String → Option String) (format : String) : EM σ Rx := do
  let p ← patternE w map format
  w.reCompile p IGNORECASE

/-! ### `_strptime` -/

/-- An argument: a `str`, or an object whose class formats as `cls` (`<class 'int'>`). -/
inductive StrArg where
  | str (s : String)
  | other (cls : String)
  deriving Repr, DecidableEq, Inhabited

/-- The module globals `_TimeRE_cache` and `_regex_cache`, the second in insertion order. -/
structure StrpGlobals (Rx : Type) where
  timeRE : TimeREObj
  regexes : List (String × Rx)

/-- A call that leaves the file, seen from the state with the globals. -/
def up {G α : Type} (m : EM σ α) : EM (G × σ) α := fun s => ((m s.2).1, s.1, (m s.2).2)

def getGlobals {G : Type} : EM (G × σ) G := fun s => (.ok s.1, s)
def setGlobals {G : Type} (g : G) : EM (G × σ) Unit := fun s => (.ok (), g, s.2)

/-- `_CACHE_MAX_SIZE`. -/
def CACHE_MAX_SIZE : Nat := 5

/-- The `except KeyError` of _strptime.py:558-570 around `m`: the first argument of the exception is the bad directive. -/
def badDirective {α : Type} (format : String) (m : EM σ α) : EM σ α := fun s =>
  match m s with
  | (.error (.keyError bad), s) => (.error (badDirectiveError bad format), s)
  | r => r

/-- `repr(s)`. -/
def reprText (s : String) : String :=
  String.ofList ((UnicodeObj.unicodeRepr (s.toList.map Char.toNat)).map Char.ofNat)

/-- _strptime.py:545-571, with the lock: the regular expression of `format`, and the `LocaleTime` it was made with. -/
def cachedRegex (w : SWorld σ Rx) (format : String) : EM (StrpGlobals Rx × σ) (Rx × LocaleObj) := do
  let g ← getGlobals
  let lang ← up w.getlang
  let now ← up fun s => (.ok (w.tz s), s)
  if lang ≠ g.timeRE.locale.lang ∨ now.1 ≠ g.timeRE.locale.tzname ∨ now.2 ≠ g.timeRE.locale.daylight then do
    let tre ← up (timeREInit w (pure false, g.timeRE.locale))
    setGlobals ⟨tre, []⟩
  let g ← getGlobals
  if g.regexes.length > CACHE_MAX_SIZE then setGlobals ⟨g.timeRE, []⟩
  let g ← getGlobals
  match g.regexes.lookup format with
  | some rx => pure (rx, g.timeRE.locale)
  | none => do
    let rx ← up (badDirective format (compileE w g.timeRE.map format))
    setGlobals ⟨g.timeRE, g.regexes ++ [(format, rx)]⟩
    pure (rx, g.timeRE.locale)

/-- `_strptime(data_string, format)`, _strptime.py:534-807. The time zone names that the `%Z` branch compares (:726) are read
after the match. -/
def strptimeE (w : SWorld σ Rx) (data format : StrArg) : EM (StrpGlobals Rx × σ) StrpResult :=
  match data, format with
  | .other cls, _ => raise (.typeError s!"strptime() argument 0 must be str, not {cls}")
  | .str _, .other cls => raise (.typeError s!"strptime() argument 1 must be str, not {cls}")
  | .str data, .str format => do
    let (rx, lt) ← cachedRegex w format
    match ← up (w.rxMatch rx data) with
    | none => raise (.valueError s!"time data {reprText data} does not match format {reprText format}")
    | some m => do
      let now ← up fun s => (.ok (w.tz s), s)
      let v := { lt.v with ambiguousTz := decide (now.1.1 = now.1.2 ∧ now.2 ≠ 0) }
      fun s => (strptimeTail v data.toList m.endPos m.groups (m.groups.lookup "colon_z"), s)

end

end PyLean.Datetime
