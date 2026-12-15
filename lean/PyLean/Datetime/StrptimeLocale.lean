import PyLean.Datetime.Strptime
import PyLean.StrSearch.Model
import PyLean.UnicodeObj.TextCase
import PyLean.UnicodeObj.MethStrip

/-!
`LocaleTime` and the module helpers of `Lib/_strptime.py` (CPython 3.15.2), and
`_strptime_time`.

`LocaleTime` reads the C library's locale through `time.strftime`, the `calendar` name
tables, `locale.getlocale` (through `_getlang`) and `time.tzname`/`time.daylight`. All of
these are an explicit environment `Env`, so every statement is about every locale and
every time zone, not about the C locale:

* `strftime fmt tt` is `time.strftime(fmt, time.struct_time(tt))` for the probe tuples
  `LocaleTime` builds; it may raise. The locale is fixed during one `LocaleTime()`: a
  locale changed by another thread is what `_getlang`'s two calls (`getlang 0`,
  `getlang 1`) detect, which is how `__init__` itself models it.
* `dayAbbr i`, `dayName i`, `monthAbbr i`, `monthName i` are `calendar.day_abbr[i]` etc.;
  they may raise.
* `tzset` is `time.tzset()`, whose `AttributeError` (a platform without it) is caught.
* `tzname0`/`daylight0` are `time.tzname`/`time.daylight` as `__calc_timezone` reads them
  after `tzset`, `tzname1`/`daylight1` as `__init__`'s final check reads them.
* `setOrder xs` is the iteration order of a `frozenset` built from the distinct strings
  `xs` (first-occurrence order): `str` hashes are randomized per process, so CPython fixes
  no order. Statements that depend on it assume only that it is a permutation.

Strings are lists of code points, so `str.lower`, `str.strip`, `str.replace`, `str.find`
and `in` are the exact models of `Objects/unicodeobject.c` in `UnicodeObj` and `StrSearch`.
-/

namespace PyLean.Datetime.StrpLoc

open PyLean PyLean.StrSearch

abbrev S := List Nat

/-! ### `str` operations -/

/-- `str.lower()`, Objects/unicodeobject.c `unicode_lower_impl`. -/
def lower (s : S) : Py S := UnicodeObj.unicodeLower s

/-- `str.strip()` with no argument: `do_strip` (whitespace). -/
def strip (s : S) : Py S := UnicodeObj.doStrip s .both

/-- `s.replace(old, new)` and `s.replace(old, new, count)`. -/
def replace (s old new : S) (count : Int := -1) : Py S := StrSearch.strReplace s old new count

/-- `sub in s`: `PyUnicode_Contains`, unicodeobject.c:11298, which finds `sub` anywhere in `s`
(an empty `sub` is found). -/
def contains (s sub : S) : Bool := decide (StrSearch.strFind s sub none none ≥ 0)

/-- `str.isascii()`, unicodeobject.c:11784. -/
def isAsciiS (s : S) : Bool := s.all (· < 128)

/-- `\d` of a `str` pattern: `SRE_UNI_IS_DIGIT` is `Py_UNICODE_ISDECIMAL`
(Modules/_sre/sre.c:167). -/
def isDecimal (c : Nat) : Bool := decide (UnicodeObj.toDecimalDigit c ≥ 0)

/-- `xs[i]` of a list: `IndexError` past the end. -/
def getIdx (xs : List S) (i : Nat) : Py S :=
  match xs[i]? with
  | some x => .ok x
  | none => .error (.indexError "list index out of range")

/-! ### `_findall` and `_fixmonths` -/

/-- The `while True` loop of `_findall`, _strptime.py:37-43: `i = haystack.find(needle, i)`,
stop at -1, else yield `i` and move past the match. `fuel` bounds the rounds; each round
moves `i` forward by `len(needle) ≥ 1`. -/
def findallLoop (haystack needle : S) : Nat → Int → Py (List Nat)
  | 0, _ => .error .modelFuel
  | fuel + 1, i =>
    let j := StrSearch.strFind haystack needle (some i) none
    if j < 0 then .ok []
    else (j.toNat :: ·) <$> findallLoop haystack needle fuel (j + needle.length)

/-- `_findall(haystack, needle)`, _strptime.py:33-43: the positions it yields, in order. -/
def findallPy (haystack needle : S) : Py (List Nat) :=
  if needle = [] then .ok []
  else findallLoop haystack needle (haystack.length + 1) 0

/-- `'i̇'` and `'İ'`. -/
def iDot : S := [0x69, 0x307]
def capIDot : S := [0x130]

/-- The second loop of `_fixmonths`, _strptime.py:50-52. -/
def fixLoop : List S → Py (List S)
  | [] => .ok []
  | s :: rest =>
    if contains s iDot then do
      let r ← replace s iDot capIDot
      let t ← fixLoop rest
      return r :: t
    else fixLoop rest

/-- `_fixmonths(months)`, _strptime.py:45-52, as the list of what it yields: `yield from
months`, then each month holding `'i̇'` with it replaced by `'İ'`. -/
def fixMonthsPy (months : List S) : Py (List S) := do
  let t ← fixLoop months
  return months ++ t

/-! ### The environment -/

/-- `_getlang()`: `locale.getlocale(LC_TIME)`, a pair of optional strings. -/
abbrev Lang := Option S × Option S

structure Env where
  strftime : S → List Int → Py S
  dayAbbr : Nat → Py S
  dayName : Nat → Py S
  monthAbbr : Nat → Py S
  monthName : Nat → Py S
  getlang : Nat → Py Lang
  tzset : Py Unit
  tzname0 : S × S
  daylight0 : Int
  tzname1 : S × S
  daylight1 : Int
  setOrder : List S → List S

/-! ### `LocaleTime` -/

/-- `[f(i).lower() for i in range(n)]`. -/
def lowerAll (f : Nat → Py S) (n : Nat) : Py (List S) :=
  (List.range n).mapM fun i => do lower (← f i)

/-- `LocaleTime.__calc_weekday`, _strptime.py:119-125: `(a_weekday, f_weekday)`. -/
def calcWeekday (env : Env) : Py (List S × List S) := do
  let a ← lowerAll env.dayAbbr 7
  let f ← lowerAll env.dayName 7
  return (a, f)

/-- `LocaleTime.__calc_month`, _strptime.py:127-132: `(a_month, f_month)`. -/
def calcMonth (env : Env) : Py (List S × List S) := do
  let a ← lowerAll env.monthAbbr 13
  let f ← lowerAll env.monthName 13
  return (a, f)

/-- `"%p"`. -/
def fmtP : S := [37, 112]

/-- `(1999,3,17,hour,44,55,2,76,0)`, _strptime.py:142. -/
def ampmTT (hour : Int) : List Int := [1999, 3, 17, hour, 44, 55, 2, 76, 0]

/-- `LocaleTime.__calc_am_pm`, _strptime.py:134-145. -/
def calcAmPm (env : Env) : Py (List S) :=
  [1, 22].mapM fun hour => do strip (← lower (← env.strftime fmtP (ampmTT hour)))

/-- `LocaleTime.LC_alt_digits`: `()` and `lzh_TW_alt_digits` are tuples, the computed value a
list, or `None`. -/
inductive Alt where
  | tup (xs : List S)
  | lst (xs : List S)
  | none
  deriving Repr, DecidableEq, Inhabited

/-- Truth value of `LC_alt_digits` (`None` and empty sequences are false). -/
def Alt.truthy : Alt → Bool
  | .tup xs | .lst xs => !xs.isEmpty
  | .none => false

/-- `lzh_TW_alt_digits`, _strptime.py:54-65. -/
def lzhTW : List S :=
  [[0x3007], [0x4e00], [0x4e8c], [0x4e09], [0x56db], [0x4e94], [0x516d], [0x4e03], [0x516b], [0x4e5d],
   [0x5341], [0x5341, 0x4e00], [0x5341, 0x4e8c], [0x5341, 0x4e09], [0x5341, 0x56db],
   [0x5341, 0x4e94], [0x5341, 0x516d], [0x5341, 0x4e03], [0x5341, 0x516b], [0x5341, 0x4e5d],
   [0x5eff], [0x5eff, 0x4e00], [0x5eff, 0x4e8c], [0x5eff, 0x4e09], [0x5eff, 0x56db],
   [0x5eff, 0x4e94], [0x5eff, 0x516d], [0x5eff, 0x4e03], [0x5eff, 0x516b], [0x5eff, 0x4e5d],
   [0x5345], [0x5345, 0x4e00]]

/-- Insert into a strictly increasing list, dropping a duplicate. -/
def insUniq (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x < y then x :: y :: ys else if x = y then y :: ys else y :: insUniq x ys

/-- `sorted(set(cs))` for one-character strings: code points in increasing order, once. -/
def sortedSet (cs : List Nat) : List Nat := cs.foldr insUniq []

def fmtXX : S := [37, 120, 37, 88]          -- "%x%X"
def fmtXsX : S := [37, 120, 32, 37, 88]     -- "%x %X"
def altTT : List Int := [1998, 1, 27, 10, 43, 56, 1, 27, 0]
def altTT2 : List Int := [2000, 1, 1, 1, 1, 1, 5, 1, 0]
def lzhSigns : List Nat := [0x4e00, 0x4e03, 0x4e5d, 0x5341, 0x5eff]

/-- `[a + b for a in digits for b in digits]`. -/
def pairsOf (digits : List Nat) : List S := digits.flatMap fun a => digits.map fun b => [a, b]

/-- `LocaleTime.__calc_alt_digits`, _strptime.py:147-179. -/
def calcAltDigits (env : Env) : Py Alt := do
  let s ← env.strftime fmtXX altTT
  if isAsciiS s then return .tup []
  let digits := sortedSet (s.filter isDecimal)
  if digits.length = 10 ∧ digits.getLast? = digits.head?.map (· + 9) then
    if isAsciiS digits then return .tup []
    let alt := pairsOf digits
    let s2 ← env.strftime fmtXsX altTT2
    if !contains s2 (alt.getD 1 []) then
      return .lst (digits.map (fun d => [d]) ++ alt.drop 10)
    return .lst alt
  if lzhSigns.all (· ∈ s) then return .tup lzhTW
  return .none

def utc : S := [117, 116, 99]
def gmt : S := [103, 109, 116]

/-- What `__calc_timezone` sets: `tzname`, `daylight`, and the iteration orders of the two
frozensets of `timezone`. -/
structure TzOut where
  tzname : S × S
  daylight : Int
  noSaving : List S
  hasSaving : List S
  deriving Repr, DecidableEq, Inhabited

/-- `try: time.tzset() except AttributeError: pass`, _strptime.py:326-329. -/
def tzsetCatch (r : Py Unit) : Py Unit :=
  match r with
  | .error e => if e.className = "AttributeError" then .ok () else .error e
  | .ok () => .ok ()

/-- `LocaleTime.__calc_timezone`, _strptime.py:322-337. -/
def calcTimezone (env : Env) : Py TzOut := do
  tzsetCatch env.tzset
  let tzname := env.tzname0
  let daylight := env.daylight0
  let l0 ← lower tzname.1
  let noSaving := env.setOrder [utc, gmt, l0].eraseDups
  let hasSaving ← if daylight ≠ 0 then do
      let l1 ← lower tzname.2
      pure (env.setOrder [l1])
    else pure (env.setOrder [])
  return ⟨tzname, daylight, noSaving, hasSaving⟩

/-- Index sets as lists; `a &= b`. -/
def inter (a b : List Nat) : List Nat := a.filter (· ∈ b)

/-- `(1999, m, 17, 22, 44, 55, 2, 76, 0)`, _strptime.py:274. -/
def monthTT (m : Nat) : List Int := [1999, m, 17, 22, 44, 55, 2, 76, 0]

/-- `(1999, 3, 17, 22, 44, 55, wd, 76, 0)`, _strptime.py:302. -/
def weekdayTT (wd : Nat) : List Int := [1999, 3, 17, 22, 44, 55, wd, 76, 0]

/-- The pair `(full_indices, abbr_indices)`, `none` standing for `None`. -/
abbrev Idx := Option (List Nat) × Option (List Nat)

/-- A `for` loop whose body may `return None, None` (`none`). -/
def loopIdx (step : Nat → Idx → Py (Option Idx)) : List Nat → Idx → Py (Option Idx)
  | [], st => .ok (some st)
  | m :: ms, st => do
    match ← step m st with
    | none => return none
    | some st' => loopIdx step ms st'

/-- `x &= y` when `x` is not `None`, else `x = y`. -/
def meet (acc : Option (List Nat)) (ys : List Nat) : List Nat :=
  match acc with
  | none => ys
  | some xs => inter xs ys

/-- One round of `__find_month_format`, _strptime.py:273-287. -/
def monthStep (env : Env) (fMonth aMonth : List S) (directive : S) (m : Nat) (st : Idx) :
    Py (Option Idx) := do
  let datetime ← lower (← env.strftime directive (monthTT m))
  let f ← getIdx fMonth m
  let full := meet st.1 (← findallPy datetime f)
  let a ← getIdx aMonth m
  let abbr := meet st.2 (← findallPy datetime a)
  if full.isEmpty ∧ abbr.isEmpty then return none
  return some (some full, some abbr)

/-- `LocaleTime.__find_month_format(directive)`, _strptime.py:260-292: the list and the
directive it returns, `none` for `(None, None)`. -/
def findMonthFormat (env : Env) (fMonth aMonth : List S) (directive : S) : Py (Option (List S × S)) := do
  match ← loopIdx (monthStep env fMonth aMonth directive) (List.range' 1 12) (none, none) with
  | none => return none
  | some (full, abbr) =>
    if !(full.getD []).isEmpty then return some (fMonth, [37, 66])
    if !(abbr.getD []).isEmpty then return some (aMonth, [37, 98])
    return none

/-- One round of `__find_weekday_format`, _strptime.py:301-315. -/
def weekdayStep (env : Env) (fWeekday aWeekday : List S) (directive : S) (wd : Nat) (st : Idx) :
    Py (Option Idx) := do
  let datetime ← lower (← env.strftime directive (weekdayTT wd))
  let f ← getIdx fWeekday wd
  let indices ← findallPy datetime f
  let full := meet st.1 indices
  let f' ← getIdx fWeekday wd
  let a ← getIdx aWeekday wd
  let indices ← if f' ≠ a then findallPy datetime a else pure indices
  let abbr := meet st.2 indices
  if full.isEmpty ∧ abbr.isEmpty then return none
  return some (some full, some abbr)

/-- `LocaleTime.__find_weekday_format(directive)`, _strptime.py:294-320. -/
def findWeekdayFormat (env : Env) (fWeekday aWeekday : List S) (directive : S) :
    Py (Option (List S × S)) := do
  match ← loopIdx (weekdayStep env fWeekday aWeekday directive) (List.range 7) (none, none) with
  | none => return none
  | some (full, abbr) =>
    if !(full.getD []).isEmpty then return some (fWeekday, [37, 65])
    if !(abbr.getD []).isEmpty then return some (aWeekday, [37, 97])
    return none

/-- The attributes `__calc_date_time` reads. `timezone` is the two frozensets in their
iteration order. -/
structure DTIn where
  fWeekday : List S
  aWeekday : List S
  fMonth : List S
  aMonth : List S
  amPm : List S
  alt : Alt
  timezone : List (List S)

def magicTT : List Int := [1999, 3, 17, 22, 44, 55, 2, 76, 0]
def magicTT2 : List Int := [1999, 1, 3, 1, 1, 1, 6, 3, 0]

/-- The pairs of _strptime.py:195-197, as `(n, d)`. -/
def altDirectives : List (Nat × S) :=
  [(19, [37, 79, 67]), (99, [37, 79, 121]), (22, [37, 79, 72]), (44, [37, 79, 77]), (55, [37, 79, 83]),
   (17, [37, 79, 100]), (3, [37, 79, 109]), (2, [37, 79, 119]), (10, [37, 79, 73])]

/-- `replacement_pairs += [...]`, _strptime.py:207-213. -/
def fixedPairs : List (S × S) :=
  [([49, 57, 57, 57], [37, 89]), ([57, 57], [37, 121]), ([50, 50], [37, 72]), ([52, 52], [37, 77]),
   ([53, 53], [37, 83]), ([55, 54], [37, 106]), ([49, 55], [37, 100]), ([48, 51], [37, 109]),
   ([51], [37, 109]), ([50], [37, 119]), ([49, 48], [37, 73])]

/-- The loop of _strptime.py:195-206 for one `(n, d)`. -/
def altPairs (env : Env) (alt : Alt) (nd : Nat × S) : Py (List (S × S)) :=
  let (n, d) := nd
  match alt with
  | .none =>
    let s : S := [0x660 + n / 10, 0x660 + n % 10]
    .ok ((s, d) :: (if n < 10 then [([0x660 + n % 10], d)] else []))
  | .tup xs | .lst xs =>
    if xs.length > n then .ok [(xs.getD n [], d)]
    else do return [(← env.strftime d magicTT, d)]

/-- `replacement_pairs`, _strptime.py:191-213. -/
def replacementPairs (env : Env) (alt : Alt) : Py (List (S × S)) := do
  let ps ← if alt.truthy ∨ alt = .none then
      (altDirectives.mapM (altPairs env alt)).map List.flatten
    else pure []
  return ps ++ fixedPairs

/-- `re_sub(r'\d(?<![0-9])', lambda m: chr(0x0660 + int(m[0])), s)`, _strptime.py:241-243. -/
def normDigits (s : S) : S :=
  s.map fun c => if isDecimal c ∧ ¬(48 ≤ c ∧ c ≤ 57) then 0x660 + (UnicodeObj.toDecimalDigit c).toNat else c

/-- `for tz_values in self.timezone: for tz in tz_values: if tz: s = s.replace(tz, "%Z")`. -/
def tzReplace (s : S) (tzs : List S) : Py S :=
  tzs.foldlM (fun s tz => if tz ≠ [] then replace s tz [37, 90] else .ok s) s

/-- `for old, new in replacement_pairs: s = s.replace(old, new)`. -/
def pairsReplace (s : S) (ps : List (S × S)) : Py S :=
  ps.foldlM (fun s p => replace s p.1 p.2) s

/-- One round of the loop of _strptime.py:216-254. -/
def dateTimeOne (env : Env) (st : DTIn) (pairs : List (S × S)) (directive : S) : Py S := do
  let cf ← lower (← env.strftime directive magicTT)
  let cf ← replace cf [37] [37, 37]
  let cf ← match ← findWeekdayFormat env st.fWeekday st.aWeekday directive with
    | some (lst, fmt) => if lst ≠ [] then do replace cf (← getIdx lst 2) fmt 1 else pure cf
    | none => pure cf
  let cf ← match ← findMonthFormat env st.fMonth st.aMonth directive with
    | some (lst, fmt) => if lst ≠ [] then do replace cf (← getIdx lst 3) fmt 1 else pure cf
    | none => pure cf
  let pm ← getIdx st.amPm 1
  let cf ← if pm ≠ [] then replace cf pm [37, 112] else pure cf
  let cf ← tzReplace cf st.timezone.flatten
  let cf := if !isAsciiS cf ∧ st.alt = .none then normDigits cf else cf
  let cf ← pairsReplace cf pairs
  let s2 ← env.strftime directive magicTT2
  let uw : S := if contains s2 [48, 48] then [37, 87] else [37, 85]
  replace cf [49, 49] uw

def dirC : S := [37, 99]
def dirX : S := [37, 120]
def dirBigX : S := [37, 88]
def dirR : S := [37, 114]

/-- `(LC_date_time, LC_date, LC_time, LC_time_ampm)`. -/
structure DTOut where
  dateTime : S
  date : S
  time : S
  timeAmpm : S
  deriving Repr, DecidableEq, Inhabited

/-- `LocaleTime.__calc_date_time`, _strptime.py:181-258. -/
def calcDateTime (env : Env) (st : DTIn) : Py DTOut := do
  let pairs ← replacementPairs env st.alt
  let c ← dateTimeOne env st pairs dirC
  let x ← dateTimeOne env st pairs dirX
  let bx ← dateTimeOne env st pairs dirBigX
  let r ← dateTimeOne env st pairs dirR
  return ⟨c, x, bx, r⟩

/-- The attributes `LocaleTime()` sets. -/
structure LT where
  lang : Lang
  aWeekday : List S
  fWeekday : List S
  aMonth : List S
  fMonth : List S
  amPm : List S
  alt : Alt
  tz : TzOut
  dt : DTOut
  deriving Repr, DecidableEq, Inhabited

def localeChanged : PyExc := .valueError "locale changed during initialization"
def timezoneChanged : PyExc := .valueError "timezone changed during initialization"

/-- `LocaleTime.__init__`, _strptime.py:87-117. -/
def initLT (env : Env) : Py LT := do
  let lang ← env.getlang 0
  let (aw, fw) ← calcWeekday env
  let (am, fm) ← calcMonth env
  let ampm ← calcAmPm env
  let alt ← calcAltDigits env
  let tz ← calcTimezone env
  let dt ← calcDateTime env ⟨fw, aw, fm, am, ampm, alt, [tz.noSaving, tz.hasSaving]⟩
  let lang' ← env.getlang 1
  if lang' ≠ lang then throw localeChanged
  if env.tzname1 ≠ tz.tzname ∨ env.daylight1 ≠ tz.daylight then throw timezoneChanged
  return ⟨lang, aw, fw, am, fm, ampm, alt, tz, dt⟩

/-! ### `_strptime_time` -/

/-- An item of the tuple `_strptime` returns. -/
inductive TItem where
  | int (v : Int)
  | str (s : String)
  | none
  deriving Repr, DecidableEq, Inhabited

/-- `(year, month, day, hour, minute, second, weekday, julian, tz, tzname, gmtoff)`,
_strptime.py:805-807. -/
def strpTuple (r : StrpResult) : List TItem :=
  [.int r.year, .int r.month, .int r.day, .int r.hour, .int r.minute, .int r.second, .int r.weekday,
   .int r.julian, .int r.tz, (match r.tzname with | some s => .str s | none => .none),
   (match r.gmtoff with | some g => .int g | none => .none)]

/-- `time._STRUCT_TM_ITEMS`, Modules/timemodule.c:2108. -/
def structTmItems : Nat := 11

/-- `time.struct_time(seq)`: `structseq_new_impl`, Objects/structseq.c:167-270, with no
`dict`: 9 visible and 11 real fields, so the length must be 9 to 11 (:201-217), the items
are copied (:233-236) and missing fields are `None` (:262-264). -/
def structTimeNew (xs : List TItem) : Py (List TItem) :=
  if xs.length < 9 then
    .error (.typeError s!"time.struct_time() takes an at least 9-sequence ({xs.length}-sequence given)")
  else if xs.length > 11 then
    .error (.typeError s!"time.struct_time() takes an at most 11-sequence ({xs.length}-sequence given)")
  else .ok (xs ++ List.replicate (11 - xs.length) .none)

/-- `_strptime_time(data_string, format)`, _strptime.py:809-813: `tt = _strptime(...)[0]`
(here `strptimeTail`, `_strptime` from the regex match on), then
`time.struct_time(tt[:time._STRUCT_TM_ITEMS])`. The fields of the result. -/
def strptimeTimeStruct (lt : LocaleTimeV) (data : List Char) (endPos : Nat) (found : StrpFound)
    (colonZ : Option (Option String)) : Py (List TItem) := do
  let r ← strptimeTail lt data endPos found colonZ
  let tt := strpTuple r
  structTimeNew (tt.take structTmItems)

end PyLean.Datetime.StrpLoc
