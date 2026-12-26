import PyLean.Datetime.Misc
import PyLean.UnicodeObj.TextCase

/-!
`Lib/_strptime.py` (CPython 3.15.2): the format-to-regex translation of `TimeRE`,
and `_strptime` after the regex match.

The `re` engine and the C library's locale are other files' business, so two things
are parameters: `LocaleTimeV` holds what `LocaleTime` computed from the locale, and
`_strptime` takes `found.groupdict()` (group names in pattern order, with their
text, and `none` for an optional group that did not take part: only `z` and `colon_z`
are optional) and `found.end()`. Everything between those two points is mirrored.
-/

namespace PyLean.Datetime

open PyLean

/-- The attributes of `LocaleTime`, _strptime.py:68-337, as far as `TimeRE` and
`_strptime` read them. `timezone` is two lists, each iterated in set order. -/
structure LocaleTimeV where
  fWeekday : List String
  aWeekday : List String
  fMonth : List String
  aMonth : List String
  amPm : List String
  timezone : List (List String)
  lcDateTime : String
  lcDate : String
  lcTime : String
  lcTimeAmpm : String
  /-- `locale_time.LC_alt_digits`. -/
  altDigits : Option (List String)
  /-- `time.tzname[0] == time.tzname[1] and time.daylight`. -/
  ambiguousTz : Bool
  deriving Repr, Inhabited

/-- `str.lower()`, `unicode_lower_impl` over the whole of Unicode. -/
def strLower (s : String) : Py String := do
  let t ← UnicodeObj.unicodeLower (s.toList.map Char.toNat)
  return String.ofList (t.map Char.ofNat)

/-- `re.escape(s)`: the special characters of `re._special_chars_map`. -/
def reEscape (s : String) : String :=
  let special := "()[]{}?*+-|^$\\.&~# \t\n\r\x0b\x0c".toList
  String.ofList (s.toList.flatMap fun c => if special.contains c then ['\\', c] else [c])

/-- Insert after every element at least as long, keeping the sort stable. -/
def insertByLen (x : String) : List String → List String
  | [] => [x]
  | y :: ys => if y.length ≥ x.length then y :: insertByLen x ys else x :: y :: ys

/-- `sorted(xs, key=len, reverse=True)`: stable, longest first. -/
def sortByLenDesc (xs : List String) : List String :=
  xs.foldl (fun acc x => insertByLen x acc) []

/-- `TimeRE.__seqToRE`, _strptime.py:433-451. -/
def seqToRE (toConvert : List String) (directive : String) (altregex : Option String := none) : String :=
  let sorted := sortByLenDesc toConvert
  if sorted.all (· == "") then ""
  else
    let regex := "|".intercalate (sorted.map reEscape)
    let regex := match altregex with
      | some a => regex ++ "|" ++ a
      | none => regex
    s!"(?P<{directive}>{regex})"

/-- `_findall(haystack, needle)`, _strptime.py:33-43, as a list; `fuel` bounds the
loop, each round moving past one match. -/
def findallFrom (needle : List Char) : Nat → Nat → List Char → List Nat
  | 0, _, _ => []
  | fuel + 1, i, hay =>
    if hay.length < needle.length then []
    else if needle.isPrefixOf hay then i :: findallFrom needle fuel (i + needle.length) (hay.drop needle.length)
    else findallFrom needle fuel (i + 1) (hay.drop 1)

def findall (haystack needle : List Char) : List Nat :=
  if needle.isEmpty then [] else findallFrom needle (haystack.length + 1) 0 haystack

/-- The leftmost occurrences of `a`, one after the other, replaced by `b`; `fuel` bounds the characters. -/
def replaceF (a b : List Char) : Nat → List Char → List Char
  | 0, s => s
  | _ + 1, [] => []
  | fuel + 1, c :: r =>
    if a.isPrefixOf (c :: r) then b ++ replaceF a b fuel ((c :: r).drop a.length) else c :: replaceF a b fuel r

/-- `s.replace(a, b)` for a nonempty `a`. -/
def strReplace (s a b : String) : String := String.ofList (replaceF a.toList b.toList s.length s.toList)

/-- `_fixmonths(months)`, _strptime.py:45-52 (`'i̇'` to `'İ'`). -/
def fixMonths (months : List String) : List String :=
  months ++ (months.filter (fun s => !(findall s.toList "i̇".toList).isEmpty)).map (strReplace · "i̇" "İ")

/-! ### `TimeRE` -/

/-- Characters that `\s` matches in a `str` pattern. -/
def isReSpace (c : Char) : Bool :=
  c = ' ' || (9 ≤ c.toNat && c.toNat ≤ 13) || (28 ≤ c.toNat && c.toNat ≤ 31) ||
    unicodeSpaces.contains c.toNat

/-- `re_sub(r"([\\.^$*+?\(\){}\[\]|])", r"\\\1", format)`, _strptime.py:463. -/
def escapeFormat (s : List Char) : List Char :=
  s.flatMap fun c => if "\\.^$*+?(){}[]|".toList.contains c then ['\\', c] else [c]

/-- `re_sub(r'\s+', r'\\s+', format)`, _strptime.py:464; `fuel` is the length. -/
def spaceFormatF : Nat → List Char → List Char
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, c :: cs =>
    if isReSpace c then "\\s+".toList ++ spaceFormatF fuel (cs.dropWhile isReSpace)
    else c :: spaceFormatF fuel cs

def spaceFormat (s : List Char) : List Char := spaceFormatF s.length s

/-- `re_sub(r"'", "['ʼ]", format)`, _strptime.py:465. -/
def quoteFormat (s : List Char) : List Char :=
  s.flatMap fun c => if c = '\'' then "['ʼ]".toList else [c]

/-- The match of `%[-_0^#]*[0-9]*([OE]?[:\\]?.?)` after the `%`, which is the whole of
`directive = m.group()[1:]`, and the rest. Every part is optional and the regex never
has to backtrack, so a greedy left-to-right scan is the match. Flags and widths stay in
the directive since 3.15, so `%-d` looks up `-d` and is a bad directive. -/
def directiveAt (s : List Char) : List Char × List Char :=
  let flags := s.takeWhile (fun c => "-_0^#".toList.contains c)
  let s := s.dropWhile (fun c => "-_0^#".toList.contains c)
  let width := s.takeWhile (fun c => '0' ≤ c && c ≤ '9')
  let s := s.dropWhile (fun c => '0' ≤ c && c ≤ '9')
  let (a, s) := match s with
    | c :: r => if c = 'O' ∨ c = 'E' then ([c], r) else ([], s)
    | [] => ([], s)
  let (b, s) := match s with
    | c :: r => if c = ':' ∨ c = '\\' then ([c], r) else ([], s)
    | [] => ([], s)
  let (d, s) := match s with
    | c :: r => if c ≠ '\n' then ([c], r) else ([], s)
    | [] => ([], [])
  (flags ++ width ++ a ++ b ++ d, s)

/-- The three flags `repl` sets in `TimeRE.pattern`, _strptime.py:466-468. -/
structure PatFlags where
  year : Bool := false
  dayD : Bool := false
  dayE : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- What `repl` records for one directive, _strptime.py:471-480. Only these exact
directives count: `%Oy`, `%D`, `%F`, `%c` and `%x` contain a year and do not set
`year_in_format`. -/
def PatFlags.note (f : PatFlags) : String → PatFlags
  | "Y" | "y" | "G" => { f with year := true }
  | "d" => { f with dayD := true }
  | "e" => { f with dayE := true }
  | _ => f

/-- The directive scan of `TimeRE.pattern`, _strptime.py:482: `re_sub` with `repl`.
A key missing from the mapping is the `KeyError` of `self[directive]`. `fuel` is the
length of the string. -/
def replaceDirectives (map : String → Option String) :
    Nat → PatFlags → List Char → Except String (List Char × PatFlags)
  | 0, f, _ => .ok ([], f)
  | fuel + 1, f, s =>
    match s with
    | [] => .ok ([], f)
    | '%' :: r =>
      let (key, rest) := directiveAt r
      let k := String.ofList key
      let f := f.note k
      match map k with
      | some v => do
        let (t, f) ← replaceDirectives map fuel f rest
        return (v.toList ++ t, f)
      | none => .error k
    | c :: r => do
      let (t, f) ← replaceDirectives map fuel f r
      return (c :: t, f)

/-- What `TimeRE.pattern` raises: the `KeyError` argument of a bad directive, or the
`ValueError` of a day of month with no year. -/
inductive PatternErr where
  | key (k : String)
  | value (msg : String)
  deriving Repr, DecidableEq, Inhabited

/-- The `ValueError` of `TimeRE.pattern`, _strptime.py:485-490. -/
def dayWithoutYearMsg : String :=
  "Day of month directive '%d' may not be used without a year directive. Parsing dates " ++
  "involving a day of month without a year is ambiguous and fails to parse leap day. Add a " ++
  "year to the input and format. See https://github.com/python/cpython/issues/70647."

/-- `TimeRE.pattern(format)`, _strptime.py:453-500. The `DeprecationWarning` for `%e`
with no year (:491-499) only warns, so it has no outcome here; under `-W error` it would
raise. -/
def timeREPattern (map : String → Option String) (format : String) : Except PatternErr String := do
  let s := quoteFormat (spaceFormat (escapeFormat format.toList))
  match replaceDirectives map s.length {} s with
  | .error k => throw (.key k)
  | .ok (t, f) =>
    if !f.year && f.dayD then throw (.value dayWithoutYearMsg)
    return String.ofList t

/-- The `mapping` of `TimeRE.__init__`, _strptime.py:354-421, before `T`, `R`, `r`,
`X`, `x`, `c`. -/
def timeREBase (lt : LocaleTimeV) : List (String × String) :=
  let digit0 := "(?P<U>5[0-3]|[0-4]\\d|\\d)"
  let d := "(?P<d>3[0-1]|[1-2]\\d|0[1-9]|[1-9]| [1-9])"
  let p := seqToRE lt.amPm "p"
  let core : List (String × String) := [
    ("d", d),
    ("f", "(?P<f>[0-9]{1,6})"),
    ("H", "(?P<H>2[0-3]|[0-1]\\d|\\d| \\d)"),
    ("k", "(?P<H>2[0-3]|[0-1]\\d|\\d| \\d)"),
    ("I", "(?P<I>1[0-2]|0[1-9]|[1-9]| [1-9])"),
    ("l", "(?P<I>1[0-2]|0[1-9]|[1-9]| [1-9])"),
    ("G", "(?P<G>\\d\\d\\d\\d)"),
    ("j", "(?P<j>36[0-6]|3[0-5]\\d|[1-2]\\d\\d|0[1-9]\\d|00[1-9]|[1-9]\\d|0[1-9]|[1-9])"),
    ("m", "(?P<m>1[0-2]|0[1-9]|[1-9])"),
    ("M", "(?P<M>[0-5]\\d|\\d)"),
    ("S", "(?P<S>6[0-1]|[0-5]\\d|\\d)"),
    ("U", digit0),
    ("w", "(?P<w>[0-6])"),
    ("u", "(?P<u>[1-7])"),
    ("V", "(?P<V>5[0-3]|0[1-9]|[1-4]\\d|\\d)"),
    ("y", "(?P<y>\\d\\d)"),
    ("Y", "(?P<Y>\\d\\d\\d\\d)"),
    ("z", "(?P<z>([+-]\\d\\d:?[0-5]\\d(:?[0-5]\\d(\\.\\d{1,6})?)?)|(?-i:Z))?"),
    (":z", "(?P<colon_z>([+-]\\d\\d:[0-5]\\d(:[0-5]\\d(\\.\\d{1,6})?)?)|(?-i:Z))?"),
    ("A", seqToRE lt.fWeekday "A"),
    ("a", seqToRE lt.aWeekday "a"),
    ("B", seqToRE (fixMonths (lt.fMonth.drop 1)) "B"),
    ("b", seqToRE (fixMonths (lt.aMonth.drop 1)) "b"),
    ("p", p),
    ("Z", seqToRE lt.timezone.flatten "Z"),
    ("n", "\\s*"),
    ("t", "\\s*"),
    ("%", "%")]
  let alt : List (String × String) := match lt.altDigits with
    | none =>
      "dmyCHIMS".toList.map (fun c => (String.ofList ['O', c], s!"(?P<{c}>\\d\\d|\\d| \\d)")) ++
        [("Ow", "(?P<w>\\d)")]
    | some ds => [
      ("Od", seqToRE ((ds.drop 1).take 31) "d" (some "3[0-1]|[1-2][0-9]|0[1-9]|[1-9]")),
      ("Om", seqToRE ((ds.drop 1).take 12) "m" (some "1[0-2]|0[1-9]|[1-9]")),
      ("Ow", seqToRE (ds.take 7) "w" (some "[0-6]")),
      ("Oy", seqToRE ds "y" (some "[0-9][0-9]")),
      ("OC", seqToRE ds "C" (some "[0-9][0-9]")),
      ("OH", seqToRE (ds.take 24) "H" (some "2[0-3]|[0-1][0-9]|[0-9]")),
      ("OI", seqToRE ((ds.drop 1).take 12) "I" (some "1[0-2]|0[1-9]|[1-9]")),
      ("OM", seqToRE (ds.take 60) "M" (some "[0-5][0-9]|[0-9]")),
      ("OS", seqToRE (ds.take 62) "S" (some "6[0-1]|[0-5][0-9]|[0-9]"))]
  let od := (alt.lookup "Od").getD ""
  core ++ alt ++ [("e", d), ("Oe", od), ("P", p), ("Op", p), ("W", strReplace digit0 "U" "W")]

/-- `base.__setitem__(k, self.pattern(fmt))`, _strptime.py:424-431. -/
def timeREAdd (m : List (String × String)) (k fmt : String) : Except PatternErr (List (String × String)) := do
  return (k, ← timeREPattern (fun k => List.lookup k m) fmt) :: m

/-- The full `TimeRE` mapping: `base.__setitem__` calls of `__init__`, :424-431. -/
def timeREMap (lt : LocaleTimeV) : Except PatternErr (List (String × String)) := do
  let m := timeREBase lt
  let m ← timeREAdd m "D" "%m/%d/%y"
  let m ← timeREAdd m "F" "%Y-%m-%d"
  let m ← timeREAdd m "T" "%H:%M:%S"
  let m ← timeREAdd m "R" "%H:%M"
  let m ← timeREAdd m "r" lt.lcTimeAmpm
  let m ← timeREAdd m "X" lt.lcTime
  let m ← timeREAdd m "x" lt.lcDate
  timeREAdd m "c" lt.lcDateTime

/-- The `KeyError` handler of `_strptime`, _strptime.py:560-569. -/
def badDirectiveError (bad format : String) : PyExc :=
  let bad := strReplace bad "\\s" ""
  if bad.isEmpty then .valueError s!"stray % in format '{format}'"
  else
    -- `bad_directive.replace('\\', '', 1)`
    let bad := String.ofList (bad.toList.takeWhile (· ≠ '\\') ++ (bad.toList.dropWhile (· ≠ '\\')).drop 1)
    .valueError s!"'{bad}' is a bad directive in format '{format}'"

/-- `TimeRE.compile`, _strptime.py:502-504, with the `except KeyError` of `_strptime`,
up to the regex compilation: the pattern string or the `ValueError`. -/
def strptimeCompile (lt : LocaleTimeV) (format : String) : Py String :=
  match timeREMap lt with
  | .error (.key k) => .error (.named "KeyError" k)
  | .error (.value msg) => .error (.valueError msg)
  | .ok m =>
    match timeREPattern (fun k => List.lookup k m) format with
    | .ok p => .ok p
    | .error (.key bad) => .error (badDirectiveError bad format)
    | .error (.value msg) => .error (.valueError msg)

/-! ### `_strptime` after the match -/

/-- The check after `format_regex.match(data_string)`, _strptime.py:576-587. `endPos` is
`found.end()`. `colonZ` is `none` when the pattern has no `colon_z` group, and otherwise
`some` of `found.group("colon_z")`. -/
def strptimeEndCheck (data : List Char) (endPos : Nat) (colonZ : Option (Option String)) : Py Unit :=
  if data.length ≠ endPos then
    let rest := data.drop endPos
    match colonZ with
    | some (some _) =>
      match rest with
      | [] => .error (.indexError "string index out of range")
      | c :: _ =>
        if c ≠ ':' then
          .error (.valueError s!"Missing colon in %:z before '{String.ofList rest}', got '{String.ofList data}'")
        else .error (.valueError s!"unconverted data remains: {String.ofList rest}")
    | _ => .error (.valueError s!"unconverted data remains: {String.ofList rest}")
  else .ok ()

/-- `datetime_date(y, m, d)` for three ints: the class is the C one (:22-24), whose clinic wrapper
(clinic/_datetimemodule.c.h:131-189) makes each a C `int` in turn before the fields are checked. -/
def dateC (y m d : Int) : Py (Int × Int × Int) := do
  let y ← asCInt y
  let m ← asCInt m
  let d ← asCInt d
  checkDate y m d

/-- `_calc_julian_from_U_or_W`, _strptime.py:513-531. -/
def calcJulianFromUorW (year weekOfYear dayOfWeek : Int) (weekStartsMon : Bool) : Py Int := do
  let _ ← dateC year 1 1
  let firstWeekday := dateWeekdayC year 1 1
  let (firstWeekday, dayOfWeek) := if !weekStartsMon then ((firstWeekday + 1) % 7, (dayOfWeek + 1) % 7)
    else (firstWeekday, dayOfWeek)
  let week0Length := (7 - firstWeekday) % 7
  if weekOfYear = 0 then return 1 + dayOfWeek - firstWeekday
  else
    let daysToWeek := week0Length + 7 * (weekOfYear - 1)
    return 1 + daysToWeek + dayOfWeek

/-- The local variables of `_strptime`, :589-599. -/
structure StrpState where
  isoYear : Option Int := none
  year : Option Int := none
  month : Int := 1
  day : Int := 1
  hour : Int := 0
  minute : Int := 0
  second : Int := 0
  fraction : Int := 0
  tz : Int := -1
  gmtoff : Option Int := none
  gmtoffFraction : Int := 0
  isoWeek : Option Int := none
  weekOfYear : Option Int := none
  weekOfYearStart : Option Int := none
  weekday : Option Int := none
  julian : Option Int := none
  deriving Repr, Inhabited

/-- `list.index(x)`, whose error is Objects/listobject.c:3373. -/
def listIndex (xs : List String) (x : String) : Py Int :=
  match xs.findIdx? (· == x) with
  | some i => .ok i
  | none => .error (.valueError "list.index(x): x not in list")

/-- `parse_int`, _strptime.py:602-609. -/
def parseIntLt (lt : LocaleTimeV) (s : String) : Py Int :=
  match lt.altDigits with
  | some ds =>
    if ds.isEmpty then pyInt s.toList
    else match ds.findIdx? (· == s) with
      | some i => .ok i
      | none => pyInt s.toList
  | none => pyInt s.toList

/-- The text of `%z` or `%:z` without its colons, _strptime.py:697-703. -/
def dropColons (found : String) (z : List Char) : Py (List Char) :=
  if z.getD 3 ' ' = ':' then
    let z := z.take 3 ++ z.drop 4
    if z.length > 5 then
      if z.getD 5 ' ' ≠ ':' then .error (.valueError s!"Inconsistent use of : in {found}")
      else .ok (z.take 5 ++ z.drop 6)
    else .ok z
  else .ok z

/-- _strptime.py:704-716: `gmtoff_fraction` and `gmtoff`. -/
def offsetOf (z : List Char) : Py (Int × Option Int) := do
  let hours ← pyInt (slice z 1 3)
  let minutes ← pyInt (slice z 3 5)
  let seconds ← (if slice z 5 7 = [] then .ok 0 else pyInt (slice z 5 7) : Py Int)
  let gmtoff := hours * 60 * 60 + minutes * 60 + seconds
  let rem := z.drop 8
  let frac ← pyInt (rem ++ List.replicate (6 - rem.length) '0')
  if z.head? = some '-' then return (-frac, some (-gmtoff))
  return (frac, some gmtoff)

/-- The `%z` and `%:z` branch, _strptime.py:693-716: `gmtoff_fraction` and `gmtoff`. -/
def parseZ (found : String) : Py (Int × Option Int) :=
  if found.toList = ['Z'] then .ok (0, some 0)
  else do offsetOf (← dropColons found found.toList)

/-- `found.groupdict()`: every group of the pattern, `none` if it did not take part. -/
abbrev StrpFound := List (String × Option String)

/-- `found_dict.get(key)`, with an unmatched group reading as absent. -/
def foundGet (found : StrpFound) (key : String) : Option String := (found.lookup key).join

/-- `for value, tz_values in enumerate(locale_time.timezone)`, _strptime.py:722-733, from `value = i` on: the index of the
first set that holds the name, unless the two names of the time zone are one and this is it. -/
def findZone (ambiguous : Bool) (z : String) : Nat → List (List String) → Option Int
  | _, [] => none
  | i, vs :: rest =>
    if vs.contains z then if ambiguous ∧ z ≠ "utc" ∧ z ≠ "gmt" then none else some i
    else findZone ambiguous z (i + 1) rest

/-- One round of `for group_key in found_dict.keys()`, _strptime.py:610-733. -/
def strpStep (lt : LocaleTimeV) (found : StrpFound) (st : StrpState) (key : String) :
    Py StrpState := do
  let v := (foundGet found key).getD ""
  match key with
  | "y" =>
    let year ← parseIntLt lt v
    match foundGet found "C" with
    | some c =>
      let century ← parseIntLt lt c
      return { st with year := some (year + century * 100) }
    | none => return { st with year := some (if year ≤ 68 then year + 2000 else year + 1900) }
  | "Y" => return { st with year := some (← pyInt v.toList) }
  | "G" => return { st with isoYear := some (← pyInt v.toList) }
  | "m" => return { st with month := ← parseIntLt lt v }
  | "B" => return { st with month := ← listIndex lt.fMonth (← strLower v) }
  | "b" => return { st with month := ← listIndex lt.aMonth (← strLower v) }
  | "d" => return { st with day := ← parseIntLt lt v }
  | "H" => return { st with hour := ← parseIntLt lt v }
  | "I" =>
    let hour ← parseIntLt lt v
    let ampm ← strLower ((foundGet found "p").getD "")
    match lt.amPm[1]? with
    | none => throw (.indexError "list index out of range")
    | some pm =>
      if ampm = pm then return { st with hour := if hour ≠ 12 then hour + 12 else hour }
      else return { st with hour := if hour = 12 then 0 else hour }
  | "M" => return { st with minute := ← parseIntLt lt v }
  | "S" => return { st with second := ← parseIntLt lt v }
  | "f" =>
    let s := v.toList ++ List.replicate (6 - v.length) '0'
    return { st with fraction := ← pyInt s }
  | "A" => return { st with weekday := some (← listIndex lt.fWeekday (← strLower v)) }
  | "a" => return { st with weekday := some (← listIndex lt.aWeekday (← strLower v)) }
  | "w" =>
    let w ← pyInt v.toList
    return { st with weekday := some (if w = 0 then 6 else w - 1) }
  | "u" =>
    let w ← pyInt v.toList
    return { st with weekday := some (w - 1) }
  | "j" => return { st with julian := some (← pyInt v.toList) }
  | "U" => return { st with weekOfYear := some (← pyInt v.toList), weekOfYearStart := some 6 }
  | "W" => return { st with weekOfYear := some (← pyInt v.toList), weekOfYearStart := some 0 }
  | "V" => return { st with isoWeek := some (← pyInt v.toList) }
  | "z" | "colon_z" =>
    -- `if z:`: an unmatched group is `None`, and the group cannot match the empty string
    match foundGet found key with
    | none => return st
    | some z =>
      let (frac, off) ← parseZ z
      return { st with gmtoff := off, gmtoffFraction := if z == "Z" then st.gmtoffFraction else frac }
  | "Z" =>
    let z ← strLower v
    return { st with tz := (findZone lt.ambiguousTz z 0 lt.timezone).getD st.tz }
  | _ => return st

/-- The result of `_strptime`: the eleven-item tuple, `fraction`, `gmtoff_fraction`. -/
structure StrpResult where
  year : Int
  month : Int
  day : Int
  hour : Int
  minute : Int
  second : Int
  weekday : Int
  julian : Int
  tz : Int
  tzname : Option String
  gmtoff : Option Int
  fraction : Int
  gmtoffFraction : Int
  deriving Repr, DecidableEq, Inhabited

/-- The combinations of directives that are refused, _strptime.py:735-753. -/
def refuseCombination (st : StrpState) : Py Unit :=
  if st.isoYear.isSome then
    if st.julian.isSome then
      .error (.valueError "Day of the year directive '%j' is not compatible with ISO year directive '%G'. Use '%Y' instead.")
    else if st.isoWeek.isNone ∨ st.weekday.isNone then
      .error (.valueError "ISO year directive '%G' must be used with the ISO week directive '%V' and a weekday directive ('%A', '%a', '%w', or '%u').")
    else .ok ()
  else if st.isoWeek.isSome then
    if st.year.isNone ∨ st.weekday.isNone then
      .error (.valueError "ISO week directive '%V' must be used with the ISO year directive '%G' and a weekday directive ('%A', '%a', '%w', or '%u').")
    else
      .error (.valueError "ISO week directive '%V' is incompatible with the year directive '%Y'. Use the ISO year '%G' instead.")
  else .ok ()

/-- `year`, `month`, `day` and `julian` after _strptime.py:764-777. -/
def weekToDate (st : StrpState) (year : Int) : Py (Int × Int × Int × Option Int) :=
  match st.julian, st.weekday with
  | none, some weekday =>
    match st.weekOfYear, st.isoYear, st.isoWeek with
    | some week, _, _ => do
      let j ← calcJulianFromUorW year week weekday (st.weekOfYearStart == some 0)
      if j ≤ 0 then
        let year := year - 1
        let yday := if isLeap year then 366 else 365
        return (year, st.month, st.day, some (j + yday))
      return (year, st.month, st.day, some j)
    | none, some isoYear, some isoWeek => do
      let (y, m, d) ← fromisocalendarC isoYear isoWeek (weekday + 1)
      return (y, m, d, none)
    | _, _, _ => .ok (year, st.month, st.day, none)
  | julian, _ => .ok (year, st.month, st.day, julian)

/-- `year`, `month`, `day` and `julian` after _strptime.py:779-793. -/
def julianAndDate : Int × Int × Int × Option Int → Py (Int × Int × Int × Int)
  | (year, month, day, none) => do
    let _ ← dateC year month day
    let _ ← dateC year 1 1
    return (year, month, day, ymdToOrdC year month day - ymdToOrdC year 1 1 + 1)
  | (year, _, _, some julian) => do
    let _ ← dateC year 1 1
    let (y, m, d) ← fromordinalC ((julian - 1) + ymdToOrdC year 1 1)
    return (y, m, d, julian)

/-- `year` and `leap_year_fix` after _strptime.py:754-760. -/
def yearOrDefault (st : StrpState) : Int × Bool :=
  match st.year with
  | some y => (y, false)
  | none => if st.month = 2 ∧ st.day = 29 then (1904, true) else (1900, false)

/-- _strptime.py:794-807, for `year`, `month`, `day` and `julian`; `tzname` is `found_dict.get("Z")`. -/
def strptimeFinish (st : StrpState) (tzname : Option String) (leapYearFix : Bool) (p : Int × Int × Int × Int) : Py StrpResult := do
  let weekday ← (match st.weekday with
    | some w => .ok w
    | none => do
      let _ ← dateC p.1 p.2.1 p.2.2.1
      return dateWeekdayC p.1 p.2.1 p.2.2.1 : Py Int)
  return ⟨if leapYearFix then 1900 else p.1, p.2.1, p.2.2.1, st.hour, st.minute, st.second, weekday, p.2.2.2, st.tz, tzname,
    st.gmtoff, st.fraction, st.gmtoffFraction⟩

/-- `_strptime`, _strptime.py:735-807, after the loop. -/
def strptimeEnd (st : StrpState) (tzname : Option String) : Py StrpResult := do
  refuseCombination st
  let p ← weekToDate st (yearOrDefault st).1
  let p ← julianAndDate p
  strptimeFinish st tzname (yearOrDefault st).2 p

/-- `_strptime`, _strptime.py:534-807, from `found.groupdict()` on. -/
def strptimeCore (lt : LocaleTimeV) (found : StrpFound) : Py StrpResult := do
  let st ← (found.map (·.1)).foldlM (strpStep lt found) ({} : StrpState)
  strptimeEnd st (foundGet found "Z")

/-- `_strptime`, _strptime.py:534-807, from the end of the match on: the check on
`found.end()`, then `strptimeCore`. -/
def strptimeTail (lt : LocaleTimeV) (data : List Char) (endPos : Nat) (found : StrpFound)
    (colonZ : Option (Option String)) : Py StrpResult := do
  strptimeEndCheck data endPos colonZ
  strptimeCore lt found

/-- `_strptime_time`, _strptime.py:809-813: the eleven items of the `struct_time`. -/
def strptimeTime (lt : LocaleTimeV) (found : StrpFound) : Py StrpResult :=
  strptimeCore lt found

/-- `_strptime_datetime_date`, _strptime.py:815-820. -/
def strptimeDate (lt : LocaleTimeV) (found : StrpFound) : Py (Int × Int × Int) := do
  let r ← strptimeCore lt found
  checkDatePy r.year r.month r.day

/-- `_parse_tz`, _strptime.py:822-827: a `timezone`, as its offset and name. `timedelta` and
`timezone` are the C classes (:22-24). Object 0 is `timezone.utc`, 1 a new object. -/
def parseTz (tzname : Option String) (gmtoff gmtoffFraction : Int) : Py Tz := do
  let tzdelta ← deltaC 0 gmtoff gmtoffFraction 0 0 0 0
  match tzname with
  | some name => if name ≠ "" then timezoneNewC 1 tzdelta (.str name) else timezoneNewC 1 tzdelta .omitted
  | none => timezoneNewC 1 tzdelta .omitted

/-- `_strptime_datetime_time`, _strptime.py:829-839. -/
def strptimeDatetimeTime (lt : LocaleTimeV) (found : StrpFound) : Py TM := do
  let r ← strptimeCore lt found
  match r.gmtoff with
  | none => newTM ⟨r.hour, r.minute, r.second, r.fraction, 0, none⟩
  | some g =>
    let tz ← parseTz r.tzname g r.gmtoffFraction
    newTM ⟨r.hour, r.minute, r.second, r.fraction, 0, some tz⟩

/-- `_strptime_datetime_datetime`, _strptime.py:841-851. -/
def strptimeDatetime (lt : LocaleTimeV) (found : StrpFound) : Py DT := do
  let r ← strptimeCore lt found
  match r.gmtoff with
  | none => newDT ⟨r.year, r.month, r.day, r.hour, r.minute, r.second, r.fraction, 0, none⟩
  | some g =>
    let tz ← parseTz r.tzname g r.gmtoffFraction
    newDT ⟨r.year, r.month, r.day, r.hour, r.minute, r.second, r.fraction, 0, some tz⟩

end PyLean.Datetime
