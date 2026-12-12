import PyLean.CoreLibs.CalStat.CalHtmlProps

/-!
`TextCalendar`, `HTMLCalendar`, `_CLIDemoCalendar` and the module `format`/`formatstring` of
`Lib/calendar.py` (CPython 3.15.2), with method lookup through `type(self)`.

Each method body is a function of the methods it calls on `self`: `self.formatday(...)` is a field of
the record `TextM`, `HtmlM` or `DemoM`, so a subclass that overrides one method (as `_CLIDemoCalendar`
overrides `formatday`, or `LocaleTextCalendar` overrides `formatweekday`) is the same body with another
record. `textCal`, `htmlCal` and `demoCal` tie the knot for the classes themselves, and
`textCal_fix` etc. check that the record is a fixed point of the bodies.

Iterables that a body loops over are `Gen`: the items the loop sees, then the end or the exception
`__next__` raised. A day, weekday, width or year is an `int`; a method result is a `str`; strings
hold no lone surrogates (Lean `Char`). Those are the stated scope limits. `print(x, end='')` of a
`str` writes `x`, so the `pr*` methods are modelled by the text they write.
-/

namespace PyLean.CoreLibs.CalStat

open PyLean PyLean.Datetime

/-! ## Primitives -/

/-- An iterable as the `for` loop over it sees it: the items, then `StopIteration` (`stop = none`) or
the exception `__next__` raised. -/
structure Gen (α : Type) where
  items : List α
  stop : Option PyExc

def Gen.ofList {α : Type} (l : List α) : Gen α := ⟨l, none⟩

/-- `for x in it: r.append(f(x))` (and `sep.join(f(x) for x in it)`, which builds the list
first, Objects/unicodeobject.c `PyUnicode_Join` via `PySequence_Fast`): `f` runs on the items in
order and the first exception ends the loop; the iterator's own exception comes after its last item. -/
def Gen.mapM {α β : Type} (g : Gen α) (f : α → Py β) : Py (List β) := do
  let r ← g.items.mapM f
  match g.stop with
  | some e => .error e
  | none => .ok r

/-- `enumerate(it)`. -/
def Gen.enum {α : Type} (g : Gen α) : Gen (α × Nat) := ⟨g.items.zipIdx, g.stop⟩

/-! ## Computations that record their calls -/

/-- A computation that records the calls it makes on `self` (or the writes it makes): the events,
in order, up to and including the first call that raised, and the outcome. -/
def Logged (ε α : Type) : Type := List ε × Py α

namespace Logged

def pure' {ε α : Type} (v : α) : Logged ε α := ([], .ok v)

/-- Run `x`; when it raised, stop there with its events; otherwise run `f` on its value and append
the events. -/
def bind' {ε α β : Type} (x : Logged ε α) (f : α → Logged ε β) : Logged ε β :=
  match x.2 with
  | .error e => (x.1, .error e)
  | .ok v => let y := f v; (x.1 ++ y.1, y.2)

instance (ε : Type) : Monad (Logged ε) where
  pure := pure'
  bind := bind'

/-- A step that is no call on `self`: its outcome, and no event. -/
def lift {ε α : Type} (r : Py α) : Logged ε α := ([], r)

/-- The call `ev` on `self`, whose outcome is `r`: the event is recorded whether or not it raised. -/
def call {ε α : Type} (ev : ε) (r : Py α) : Logged ε α := ([ev], r)

/-- `for x in xs: r.append(f(x))`. -/
def mapM {ε α β : Type} (f : α → Logged ε β) : List α → Logged ε (List β)
  | [] => pure' []
  | a :: as => bind' (f a) (fun b => bind' (mapM f as) (fun bs => pure' (b :: bs)))

end Logged

/-- `Gen.mapM` recording calls: the iterator's own exception comes after its last item. -/
def Gen.mapML {ε α β : Type} (g : Gen α) (f : α → Logged ε β) : Logged ε (List β) := do
  let r ← Logged.mapM f g.items
  match g.stop with
  | some e => Logged.lift (.error e)
  | none => pure r

/-- `Py_UNICODE_ISSPACE`, Objects/unicodetype_db.h:6546-6581: what `str.strip()` and
`str.rstrip()` remove. -/
def pySpace (c : Char) : Bool :=
  let n := c.toNat
  decide (9 ≤ n ∧ n ≤ 13) || decide (28 ≤ n ∧ n ≤ 32) || n == 0x85 || n == 0xA0 || n == 0x1680 ||
    decide (0x2000 ≤ n ∧ n ≤ 0x200A) || n == 0x2028 || n == 0x2029 || n == 0x202F || n == 0x205F ||
    n == 0x3000

/-- `str.rstrip()`, Objects/unicodeobject.c `do_strip` with `RIGHTSTRIP`. -/
def pyRstrip (s : Str) : Str := (s.reverse.dropWhile pySpace).reverse

/-- `s.strip()` and what lies on either side of it: `(lead, core, trail)`. -/
def pyStripParts (s : Str) : Str × Str × Str :=
  let rest := s.dropWhile pySpace
  let core := pyRstrip rest
  (s.takeWhile pySpace, core, rest.drop core.length)

/-- `s.replace(old, new, 1)`, Objects/unicodeobject.c `replace`: the first occurrence from the
left; an empty `old` matches at the start. -/
def replace1 (old new : Str) : Str → Str
  | [] => if old.isPrefixOf [] then new else []
  | c :: cs => if old.isPrefixOf (c :: cs) then new ++ (c :: cs).drop old.length else c :: replace1 old new cs

/-- `'%2i' % day` and `f'{day:2}'` for an int, Objects/unicodeobject.c `mainformatlong` /
Python/formatter_unicode.c `format_long_internal`: the decimal text, right-aligned in two columns,
subject to the 4300-digit `int`-to-`str` limit. -/
def fmt2iPy (d : Int) : Py Str := do
  let s ← reprInt d
  return spaces (2 - s.length) ++ s

/-! ## class TextCalendar, Lib/calendar.py:349-466 -/

/-- What `self.<method>` finds on a `TextCalendar` instance. Weeks are iterables of `(day, weekday)`. -/
structure TextM where
  formatday : Int → Int → Int → Py Str
  formatweek : Gen (Int × Int) → Int → Py Str
  formatweekday : Int → Int → Py Str
  formatweekheader : Int → Py Str
  formatmonthname : Int → Int → Int → Bool → Py Str
  formatmonth : Int → Int → Int → Int → Py Str
  formatyear : Int → Int → Int → Int → Int → Py Str
  iterweekdays : Py (Gen Int)
  monthdays2calendar : Int → Int → Py (Gen (Gen (Int × Int)))
  yeardays2calendar : Int → Int → Py (Gen (List (List (Gen (Int × Int)))))

/-- `TextCalendar.formatday`, Lib/calendar.py:361-369. -/
def TC.formatday (day _weekday width : Int) : Py Str := do
  let s ← if day = 0 then pure [] else fmt2iPy day
  return center s width

/-- `TextCalendar.formatweek`, Lib/calendar.py:371-375. -/
def TC.formatweek (S : TextM) (theweek : Gen (Int × Int)) (width : Int) : Py Str := do
  let parts ← theweek.mapM (fun p => S.formatday p.1 p.2 width)
  return join [' '] parts

/-- `TextCalendar.prweek`, Lib/calendar.py:355-359: what it writes. -/
def TC.prweek (S : TextM) (theweek : Gen (Int × Int)) (width : Int) : Py Str :=
  S.formatweek theweek width

/-- `TextCalendar.formatweekday`, Lib/calendar.py:377-385; `N` is the table of the current
`LC_TIME` locale, which `day_name` and `day_abbr` read. -/
def TC.formatweekday (N : Names) (day width : Int) : Py Str := tFormatweekday N day width

/-- `TextCalendar.formatweekheader`, Lib/calendar.py:387-391. -/
def TC.formatweekheader (S : TextM) (width : Int) : Py Str := do
  let it ← S.iterweekdays
  let parts ← it.mapM (fun i => S.formatweekday i width)
  return join [' '] parts

/-- `TextCalendar.formatmonthname`, Lib/calendar.py:393-402. -/
def TC.formatmonthname (N : Names) (theyear themonth width : Int) (withyear : Bool) : Py Str :=
  tFormatmonthname N theyear themonth width withyear

/-- `TextCalendar.formatmonth`, Lib/calendar.py:410-424. -/
def TC.formatmonth (S : TextM) (theyear themonth w l : Int) : Py Str := do
  let w := max 2 w
  let l := max 1 l
  let s ← S.formatmonthname theyear themonth (7 * (w + 1) - 1) true
  let s := pyRstrip s
  let s := s ++ nl l
  let h ← S.formatweekheader w
  let s := s ++ pyRstrip h
  let s := s ++ nl l
  let weeks ← S.monthdays2calendar theyear themonth
  let rows ← weeks.mapM (fun week => S.formatweek week w)
  return s ++ (rows.map (fun r => pyRstrip r ++ nl l)).flatten

/-- `TextCalendar.prmonth`, Lib/calendar.py:404-408: what it writes. -/
def TC.prmonth (S : TextM) (theyear themonth w l : Int) : Py Str :=
  S.formatmonth theyear themonth w l

/-- Line `j` of the week lines of a month row, Lib/calendar.py:452-461 (and :809-819). -/
def yearWeekLine (row : List (List (Gen (Int × Int)))) (colwidth c l : Int)
    (fw : Nat → Gen (Int × Int) → Py Str) (j : Nat) : Py Str := do
  let weeks ← row.zipIdx.mapM (fun p => match p.1[j]? with
    | none => pure []
    | some wk => fw p.2 wk)
  return pyRstrip (formatstring weeks colwidth c) ++ nl l

/-- The week lines of one month row of `formatyear`, Lib/calendar.py:450-461 (and :807-819):
`max(len(cal) for cal in row)` raises on an empty row, and column `k` formats its week with `fw k`. -/
def yearWeeks (row : List (List (Gen (Int × Int)))) (colwidth c l : Int)
    (fw : Nat → Gen (Int × Int) → Py Str) : Py Str := do
  if row.isEmpty then throw (.valueError "max() iterable argument is empty")
  let height := (row.map List.length).foldr max 0
  let lines ← (List.range height).mapM (yearWeekLine row colwidth c l fw)
  return lines.flatten

/-- The names and headers lines of one month row, Lib/calendar.py:441-449 (and :785-793). -/
def yearHead (fmn : Int → Py Str) (months : List Int) (header : Str) (colwidth c l : Int) : Py Str := do
  let names ← months.mapM fmn
  return nl l ++ pyRstrip (formatstring names colwidth c) ++ nl l ++
    pyRstrip (formatstring (months.map (fun _ => header)) colwidth c) ++ nl l

/-- One pass of the row loop of `TextCalendar.formatyear`, Lib/calendar.py:439-461, on
`(row, i)` from `enumerate`. -/
def TC.yearRow (S : TextM) (theyear w colwidth c l m : Int) (header : Str)
    (p : List (List (Gen (Int × Int))) × Nat) : Py Str := do
  let months := textMonthRow m (p.2 : Int)
  let head ← yearHead (fun k => S.formatmonthname theyear k colwidth false) months header colwidth c l
  let weeks ← yearWeeks p.1 colwidth c l (fun _ wk => S.formatweek wk w)
  return head ++ weeks

/-- `TextCalendar.formatyear`, Lib/calendar.py:426-462. -/
def TC.formatyear (S : TextM) (theyear w l c m : Int) : Py Str := do
  let w := max 2 w
  let l := max 1 l
  let c := max 2 c
  let colwidth := (w + 1) * 7 - 1
  let yr ← reprInt theyear
  let v := pyRstrip (center yr (colwidth * m + c * (m - 1))) ++ nl l
  let header ← S.formatweekheader w
  let rows ← S.yeardays2calendar theyear m
  let body ← rows.enum.mapM (TC.yearRow S theyear w colwidth c l m header)
  return v ++ body.flatten

/-! ### `formatyear` with its calls on `self` recorded -/

/-- The calls `TextCalendar.formatyear` can make on `self`, with every argument. -/
inductive TCall where
  | formatweekheader (w : Int)
  | yeardays2calendar (theyear m : Int)
  | formatmonthname (theyear themonth width : Int) (withyear : Bool)
  | formatweek (theweek : Gen (Int × Int)) (width : Int)

/-- `yearHead` recording calls, Lib/calendar.py:441-449 (and :785-793): the generator of names is
consumed by `formatstring` (`' '.join`), which calls `fmn k` for every month in order. -/
def yearHeadL {ε : Type} (fmn : Int → Logged ε Str) (months : List Int) (header : Str) (colwidth c l : Int) :
    Logged ε Str := do
  let names ← Logged.mapM fmn months
  return nl l ++ pyRstrip (formatstring names colwidth c) ++ nl l ++
    pyRstrip (formatstring (months.map (fun _ => header)) colwidth c) ++ nl l

/-- `yearWeekLine` recording calls, Lib/calendar.py:453-461 (and :809-819). -/
def yearWeekLineL {ε : Type} (row : List (List (Gen (Int × Int)))) (colwidth c l : Int)
    (fw : Nat → Gen (Int × Int) → Logged ε Str) (j : Nat) : Logged ε Str := do
  let weeks ← Logged.mapM (fun p => match p.1[j]? with
    | none => pure []
    | some wk => fw p.2 wk) row.zipIdx
  return pyRstrip (formatstring weeks colwidth c) ++ nl l

/-- `yearWeeks` recording calls, Lib/calendar.py:450-461 (and :807-819). -/
def yearWeeksL {ε : Type} (row : List (List (Gen (Int × Int)))) (colwidth c l : Int)
    (fw : Nat → Gen (Int × Int) → Logged ε Str) : Logged ε Str :=
  if row.isEmpty then Logged.lift (.error (.valueError "max() iterable argument is empty"))
  else do
    let height := (row.map List.length).foldr max 0
    let lines ← Logged.mapM (yearWeekLineL row colwidth c l fw) (List.range height)
    return lines.flatten

/-- `TC.yearRow` recording calls, Lib/calendar.py:439-461. -/
def TC.yearRowL (S : TextM) (theyear w colwidth c l m : Int) (header : Str)
    (p : List (List (Gen (Int × Int))) × Nat) : Logged TCall Str := do
  let months := textMonthRow m (p.2 : Int)
  let head ← yearHeadL (fun k => Logged.call (.formatmonthname theyear k colwidth false)
    (S.formatmonthname theyear k colwidth false)) months header colwidth c l
  let weeks ← yearWeeksL p.1 colwidth c l (fun _ wk => Logged.call (.formatweek wk w) (S.formatweek wk w))
  return head ++ weeks

/-- `TextCalendar.formatyear`, Lib/calendar.py:426-462, recording every call it makes on `self`
(`TC.formatyear` is its outcome, `tcFormatyearL_snd`). -/
def TC.formatyearL (S : TextM) (theyear w l c m : Int) : Logged TCall Str := do
  let w := max 2 w
  let l := max 1 l
  let c := max 2 c
  let colwidth := (w + 1) * 7 - 1
  let yr ← Logged.lift (reprInt theyear)
  let v := pyRstrip (center yr (colwidth * m + c * (m - 1))) ++ nl l
  let header ← Logged.call (.formatweekheader w) (S.formatweekheader w)
  let rows ← Logged.call (.yeardays2calendar theyear m) (S.yeardays2calendar theyear m)
  let body ← rows.enum.mapML (TC.yearRowL S theyear w colwidth c l m header)
  return v ++ body.flatten

/-- `TextCalendar.pryear`, Lib/calendar.py:464-466: what it writes. -/
def TC.pryear (S : TextM) (theyear w l c m : Int) : Py Str :=
  S.formatyear theyear w l c m

/-- The `Calendar` methods `TextCalendar` inherits, as iterables. -/
def calIterweekdays (cal : Calendar) : Py (Gen Int) := .ok (Gen.ofList cal.iterweekdays)

def calMonthdays2 (cal : Calendar) (y m : Int) : Py (Gen (Gen (Int × Int))) :=
  (cal.monthdays2calendar y m).map (fun ws => Gen.ofList (ws.map Gen.ofList))

def calYeardays2 (cal : Calendar) (y w : Int) : Py (Gen (List (List (Gen (Int × Int))))) :=
  (cal.yeardays2calendar y w).map (fun rows => Gen.ofList (rows.map (·.map (·.map Gen.ofList))))

/-- A `TextCalendar` instance with first weekday `cal` whose `formatweekday` and
`formatmonthname` are `fwd` and `fmn` (the `TextCalendar` ones, or `LocaleTextCalendar`'s). -/
def textCalWith (fwd : Int → Int → Py Str) (fmn : Int → Int → Int → Bool → Py Str) (cal : Calendar) : TextM :=
  let S0 : TextM := {
    formatday := TC.formatday, formatweekday := fwd,
    formatmonthname := fmn, iterweekdays := calIterweekdays cal,
    monthdays2calendar := calMonthdays2 cal, yeardays2calendar := calYeardays2 cal,
    formatweek := fun _ _ => .ok [], formatweekheader := fun _ => .ok [],
    formatmonth := fun _ _ _ _ => .ok [], formatyear := fun _ _ _ _ _ => .ok [] }
  let S1 := { S0 with formatweek := TC.formatweek S0, formatweekheader := TC.formatweekheader S0 }
  { S1 with formatmonth := TC.formatmonth S1, formatyear := TC.formatyear S1 }

/-- A `TextCalendar` instance with first weekday `cal` under the locale table `N`. -/
def textCal (N : Names) (cal : Calendar) : TextM :=
  textCalWith (TC.formatweekday N) (TC.formatmonthname N) cal

/-- `textCal` is a fixed point: each method is its body run on `textCal` itself. -/
theorem textCal_fix (N : Names) (cal : Calendar) :
    let S := textCal N cal
    S.formatday = TC.formatday ∧ S.formatweekday = TC.formatweekday N ∧
    S.formatmonthname = TC.formatmonthname N ∧ S.iterweekdays = calIterweekdays cal ∧
    S.monthdays2calendar = calMonthdays2 cal ∧ S.yeardays2calendar = calYeardays2 cal ∧
    S.formatweek = TC.formatweek S ∧ S.formatweekheader = TC.formatweekheader S ∧
    S.formatmonth = TC.formatmonth S ∧ S.formatyear = TC.formatyear S :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Module `formatstring` and `format`, Lib/calendar.py:854-862 -/

/-- `formatstring(cols, colwidth, spacing)`, Lib/calendar.py:859-862, for any iterable `cols`. -/
def formatstringG (cols : Gen Str) (colwidth spacing : Int) : Py Str := do
  let sp := strTimes [' '] spacing
  let parts ← cols.mapM (fun c => pure (center c colwidth))
  return join sp parts

/-- `format(cols, colwidth, spacing)`, Lib/calendar.py:854-856: what `print` writes. -/
def formatG (cols : Gen Str) (colwidth spacing : Int) : Py Str := do
  let s ← formatstringG cols colwidth spacing
  return s ++ ['\n']

/-! ## class HTMLCalendar, Lib/calendar.py:469-617 -/

/-- The class attributes of Lib/calendar.py:474-493, which a subclass or instance may replace. -/
structure HtmlAttrs where
  cssclasses : List Str
  cssclassesWeekdayHead : List Str
  cssclassNoday : Str
  cssclassMonthHead : Str
  cssclassMonth : Str
  cssclassYearHead : Str
  cssclassYear : Str

/-- The values of Lib/calendar.py:474-493. -/
def htmlDefaults : HtmlAttrs :=
  ⟨cssclasses, cssclasses, lit "noday", lit "month", lit "month", lit "year", lit "year"⟩

/-- What `self.<name>` finds on an `HTMLCalendar` instance. A codec is a map from a character to
its bytes, or `none` when the codec cannot encode it (stateless codecs such as UTF-8, ASCII,
Latin-1; a byte-order mark is out of scope). -/
structure HtmlM where
  attrs : HtmlAttrs
  formatday : Int → Int → Py Str
  formatweek : Gen (Int × Int) → Py Str
  formatweekday : Int → Py Str
  formatweekheader : Py Str
  formatmonthname : Int → Int → Bool → Py Str
  formatmonth : Int → Int → Bool → Py Str
  formatyear : Int → Int → Py Str
  formatHtmlPage : Int → Str → Option Str → Option Str → Py (List Nat)
  iterweekdays : Py (Gen Int)
  monthdays2calendar : Int → Int → Py (Gen (Gen (Int × Int)))

/-- `HTMLCalendar.formatday`, Lib/calendar.py:495-503. -/
def HC.formatday (A : HtmlAttrs) (day weekday : Int) : Py Str := do
  if day = 0 then
    return lit "<td class=\"" ++ A.cssclassNoday ++ lit "\">&nbsp;</td>"
  else
    let cls ← pyIndex A.cssclasses weekday
    let d ← reprInt day
    return lit "<td class=\"" ++ cls ++ lit "\">" ++ d ++ lit "</td>"

/-- `HTMLCalendar.formatweek`, Lib/calendar.py:505-510. -/
def HC.formatweek (S : HtmlM) (theweek : Gen (Int × Int)) : Py Str := do
  let parts ← theweek.mapM (fun p => S.formatday p.1 p.2)
  return lit "<tr>" ++ parts.flatten ++ lit "</tr>"

/-- `HTMLCalendar.formatweekday`, Lib/calendar.py:512-516. -/
def HC.formatweekday (N : Names) (A : HtmlAttrs) (day : Int) : Py Str := do
  let cls ← pyIndex A.cssclassesWeekdayHead day
  let abbr ← localizedGet N.dayAbbr day
  return lit "<th class=\"" ++ cls ++ lit "\">" ++ abbr ++ lit "</th>"

/-- `HTMLCalendar.formatweekheader`, Lib/calendar.py:518-523. -/
def HC.formatweekheader (S : HtmlM) : Py Str := do
  let it ← S.iterweekdays
  let parts ← it.mapM S.formatweekday
  return lit "<tr>" ++ parts.flatten ++ lit "</tr>"

/-- `HTMLCalendar.formatmonthname`, Lib/calendar.py:525-534. -/
def HC.formatmonthname (N : Names) (A : HtmlAttrs) (theyear themonth : Int) (withyear : Bool) : Py Str := do
  validateMonth themonth
  let s ← if withyear then do
      let name ← localizedGet (localizedMonthList N.standaloneName) themonth
      let y ← reprInt theyear
      pure (name ++ [' '] ++ y)
    else localizedGet (localizedMonthList N.standaloneName) themonth
  return lit "<tr><th colspan=\"7\" class=\"" ++ A.cssclassMonthHead ++ lit "\">" ++ s ++ lit "</th></tr>"

/-- `HTMLCalendar.formatmonth`, Lib/calendar.py:536-553. -/
def HC.formatmonth (S : HtmlM) (theyear themonth : Int) (withyear : Bool) : Py Str := do
  let v := lit "<table class=\"" ++ S.attrs.cssclassMonth ++ lit "\">" ++ ['\n']
  let name ← S.formatmonthname theyear themonth withyear
  let v := v ++ name ++ ['\n']
  let head ← S.formatweekheader
  let v := v ++ head ++ ['\n']
  let weeks ← S.monthdays2calendar theyear themonth
  let rows ← weeks.mapM S.formatweek
  return v ++ (rows.map (· ++ ['\n'])).flatten ++ lit "</table>" ++ ['\n']

/-- One cell of `HTMLCalendar.formatyear`, Lib/calendar.py:570-572. -/
def HC.yearCell (S : HtmlM) (theyear m : Int) : Py Str := do
  let t ← S.formatmonth theyear m false
  return lit "<td>" ++ t ++ lit "</td>"

/-- One row of `HTMLCalendar.formatyear`, Lib/calendar.py:565-573: `months = range(i, min(i+width, 13))`. -/
def HC.yearRow (S : HtmlM) (theyear width i : Int) : Py Str := do
  let cells ← (rangeI i (min (i + width) 13)).mapM (HC.yearCell S theyear)
  return lit "<tr>" ++ cells.flatten ++ lit "</tr>"

/-- `HTMLCalendar.formatyear`, Lib/calendar.py:555-575; `JANUARY` is 1. -/
def HC.formatyear (S : HtmlM) (theyear width : Int) : Py Str := do
  let width := max width 1
  let v := lit "<table class=\"" ++ S.attrs.cssclassYear ++ lit "\">" ++ ['\n']
  let ws ← reprInt width
  let ys ← reprInt theyear
  let v := v ++ lit "<tr><th colspan=\"" ++ ws ++ lit "\" class=\"" ++ S.attrs.cssclassYearHead ++
    lit "\">" ++ ys ++ lit "</th></tr>"
  let rows ← (rangeStep 1 13 width).mapM (HC.yearRow S theyear width)
  return v ++ rows.flatten ++ lit "</table>"

/-- The replacement `xmlcharrefreplace` puts for a character: `"&#%d;" % ord(ch)`
(Python/codecs.c `PyCodec_XMLCharRefReplaceErrors`, Objects/unicodeobject.c:8914). -/
def xmlRefText (ch : Char) : Str := lit "&#" ++ Nat.toDigits 10 ch.toNat ++ [';']

/-- The exception when the codec cannot encode a character of the replacement either,
Objects/unicodeobject.c:8919-8921 (`raise_encode_exception(..., "character maps to <undefined>")`). -/
def xmlRefFail : PyExc := .named "UnicodeEncodeError" "~character maps to <undefined>"

/-- One character of the reference through the codec, Objects/unicodeobject.c:8916-8922
(`charmapencode_output`, `enc_FAILED` raising). -/
def xmlRefByte (enc : Char → Option (List Nat)) (c : Char) : Py (List Nat) :=
  match enc c with
  | some b => .ok b
  | none => .error xmlRefFail

/-- One character of `str.encode(codec, "xmlcharrefreplace")`: its bytes when the codec can encode it;
otherwise the reference `&#N;`, each of whose characters is encoded by the same codec
(Objects/unicodeobject.c:8909-8926, `charmap_encoding_error` passes every replacement character
through `charmapencode_output`; the ASCII and Latin-1 encoders write the ASCII bytes, which is
what those codecs give for `&`, `#`, digits and `;`), failing with `xmlRefFail` when it cannot. -/
def xmlEncodeChar (enc : Char → Option (List Nat)) (ch : Char) : Py (List Nat) :=
  match enc ch with
  | some b => .ok b
  | none => do
    let parts ← (xmlRefText ch).mapM (xmlRefByte enc)
    return parts.flatten

/-- `str.encode(codec, "xmlcharrefreplace")` for a stateless codec `enc` (a map from a character
to its bytes, or `none` when the codec cannot encode it), character by character. -/
def xmlEncode (enc : Char → Option (List Nat)) (s : Str) : Py (List Nat) := do
  let parts ← s.mapM (xmlEncodeChar enc)
  return parts.flatten

/-- `HTMLCalendar._format_html_page`, Lib/calendar.py:577-603. `lookup` is the codec registry
(`codecs.lookup`, which raises `LookupError` for an unknown name). The year is formatted into the
title before the text is encoded. -/
def HC.formatHtmlPage (lookup : Str → Py (Char → Option (List Nat))) (theyear : Int) (content : Str)
    (css encoding : Option Str) : Py (List Nat) := do
  let encoding := encoding.getD (lit "utf-8")
  let y ← reprInt theyear
  let enc ← lookup encoding
  xmlEncode enc (htmlPageText y encoding css content)

/-- `HTMLCalendar.formatyearpage`, Lib/calendar.py:605-610. -/
def HC.formatyearpage (S : HtmlM) (theyear width : Int) (css encoding : Option Str) : Py (List Nat) := do
  let content ← S.formatyear theyear width
  S.formatHtmlPage theyear content css encoding

/-- `HTMLCalendar.formatmonthpage`, Lib/calendar.py:612-617. -/
def HC.formatmonthpage (S : HtmlM) (theyear themonth : Int) (css encoding : Option Str) : Py (List Nat) := do
  let content ← S.formatmonth theyear themonth true
  S.formatHtmlPage theyear content css encoding

/-- The decoding table of `cp037` (EBCDIC), Lib/encodings/cp037.py: the code point of each byte. -/
def cp037Table : List Nat := [0, 1, 2, 3, 156, 9, 134, 127, 151, 141, 142, 11, 12, 13, 14, 15, 16, 17, 18, 19,
  157, 133, 8, 135, 24, 25, 146, 143, 28, 29, 30, 31, 128, 129, 130, 131, 132, 10, 23, 27, 136, 137, 138, 139,
  140, 5, 6, 7, 144, 145, 22, 147, 148, 149, 150, 4, 152, 153, 154, 155, 20, 21, 158, 26, 32, 160, 226, 228,
  224, 225, 227, 229, 231, 241, 162, 46, 60, 40, 43, 124, 38, 233, 234, 235, 232, 237, 238, 239, 236, 223, 33,
  36, 42, 41, 59, 172, 45, 47, 194, 196, 192, 193, 195, 197, 199, 209, 166, 44, 37, 95, 62, 63, 248, 201, 202,
  203, 200, 205, 206, 207, 204, 96, 58, 35, 64, 39, 61, 34, 216, 97, 98, 99, 100, 101, 102, 103, 104, 105, 171,
  187, 240, 253, 254, 177, 176, 106, 107, 108, 109, 110, 111, 112, 113, 114, 170, 186, 230, 184, 198, 164, 181,
  126, 115, 116, 117, 118, 119, 120, 121, 122, 161, 191, 208, 221, 222, 174, 94, 163, 165, 183, 169, 167, 182,
  188, 189, 190, 91, 93, 175, 168, 180, 215, 123, 65, 66, 67, 68, 69, 70, 71, 72, 73, 173, 244, 246, 242, 243,
  245, 125, 74, 75, 76, 77, 78, 79, 80, 81, 82, 185, 251, 252, 249, 250, 255, 92, 247, 83, 84, 85, 86, 87, 88,
  89, 90, 178, 212, 214, 210, 211, 213, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 179, 219, 220, 217, 218, 159]

/-- The codecs the difftest passes, as `lookup`: UTF-8, ASCII, Latin-1 and the EBCDIC charmap `cp037`. -/
def codecLookup (name : Str) : Py (Char → Option (List Nat)) :=
  if name = lit "cp037" then
    .ok fun ch => (cp037Table.idxOf? ch.toNat).map (fun i => [i])
  else do
    let k ← codecOf name
    return fun ch => if ch.toNat < k.limit then some (encodeChar k ch) else none

/-- An `HTMLCalendar` instance whose `formatweekday` and `formatmonthname` are `fwd` and `fmn`
(the `HTMLCalendar` ones, or `LocaleHTMLCalendar`'s). -/
def htmlCalWith (fwd : Int → Py Str) (fmn : Int → Int → Bool → Py Str) (A : HtmlAttrs) (cal : Calendar)
    (lookup : Str → Py (Char → Option (List Nat))) : HtmlM :=
  let S0 : HtmlM := {
    attrs := A, formatday := HC.formatday A, formatweekday := fwd,
    formatmonthname := fmn, iterweekdays := calIterweekdays cal,
    monthdays2calendar := calMonthdays2 cal, formatHtmlPage := HC.formatHtmlPage lookup,
    formatweek := fun _ => .ok [], formatweekheader := .ok [], formatmonth := fun _ _ _ => .ok [],
    formatyear := fun _ _ => .ok [] }
  let S1 := { S0 with formatweek := HC.formatweek S0, formatweekheader := HC.formatweekheader S0 }
  let S2 := { S1 with formatmonth := HC.formatmonth S1 }
  { S2 with formatyear := HC.formatyear S2 }

/-- An `HTMLCalendar` instance. -/
def htmlCal (N : Names) (A : HtmlAttrs) (cal : Calendar) (lookup : Str → Py (Char → Option (List Nat))) :
    HtmlM :=
  htmlCalWith (HC.formatweekday N A) (HC.formatmonthname N A) A cal lookup

theorem htmlCal_fix (N : Names) (A : HtmlAttrs) (cal : Calendar) (lookup : Str → Py (Char → Option (List Nat))) :
    let S := htmlCal N A cal lookup
    S.attrs = A ∧ S.formatday = HC.formatday A ∧ S.formatweekday = HC.formatweekday N A ∧
    S.formatmonthname = HC.formatmonthname N A ∧ S.iterweekdays = calIterweekdays cal ∧
    S.monthdays2calendar = calMonthdays2 cal ∧ S.formatHtmlPage = HC.formatHtmlPage lookup ∧
    S.formatweek = HC.formatweek S ∧ S.formatweekheader = HC.formatweekheader S ∧
    S.formatmonth = HC.formatmonth S ∧ S.formatyear = HC.formatyear S :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## class _CLIDemoCalendar, Lib/calendar.py:684-820 -/

/-- What `_colorize` sees, for file objects of type `F`: for each file object, the outcome of
`can_colorize(file=f)` (Lib/_colorize.py:563-604, which reads the environment, `sys.flags` and calls
`f.fileno()` and `f.isatty()`) followed by the truth test of `if` in `get_theme`: `True`/`False`, or
the exception either raised (a closed file's `fileno()` raises `ValueError`, which the
`except OSError` at :603 does not catch); and the `calendar` section of the theme set by `set_theme`
(`_theme`). A theme is modelled by its `calendar` section, the only one `calendar` reads. -/
structure ColorEnv (F : Type) where
  canColorize : F → Py Bool
  theme : Ansi

/-- `theme_no_color.calendar`, Lib/_colorize.py:608 (`Theme.no_colors()` sets every colour to `""`). -/
def noColorAnsi : Ansi := ⟨[], [], [], []⟩

/-- `sys.stdout` and `sys.stderr` when the call happens. -/
structure SysFiles (F : Type) where
  stdout : F
  stderr : F

/-- `_colorize.get_theme(*, tty_file=None, force_color=False, force_no_color=False)`,
Lib/_colorize.py:614-635, with `can_colorize(file=tty_file)` taking `None` as `sys.stdout`
(Lib/_colorize.py:572-573): `force_color or (not force_no_color and can_colorize(...))`
short-circuits, and an exception of `can_colorize` propagates (:631-635). -/
def colorizeGetTheme {F : Type} (env : ColorEnv F) (sys : SysFiles F) (ttyFile : Option F)
    (forceColor forceNoColor : Bool) : Py Ansi := do
  let cond ← if forceColor then pure true
    else if !forceNoColor then env.canColorize (ttyFile.getD sys.stdout)
    else pure false
  if cond then return env.theme
  return noColorAnsi

/-- `_CLIDemoCalendar._get_theme`, Lib/calendar.py:689-692: `get_theme(tty_file=sys.stdout)`. -/
def DC.getTheme {F : Type} (env : ColorEnv F) (sys : SysFiles F) : Py Ansi :=
  colorizeGetTheme env sys (some sys.stdout) false false

/-- What `self.<name>` finds on a `_CLIDemoCalendar` instance. -/
structure DemoM where
  highlightDay : Highlight
  getTheme : Py Ansi
  formatday : Int → Int → Int → Option Int → Py Str
  formatweek : Gen (Int × Int) → Int → Option Int → Py Str
  formatweekheader : Int → Py Str
  formatmonthname : Int → Int → Int → Bool → Py Str
  monthdays2calendar : Int → Int → Py (Gen (Gen (Int × Int)))
  yeardays2calendar : Int → Int → Py (Gen (List (List (Gen (Int × Int)))))

/-- `_CLIDemoCalendar.formatday`, Lib/calendar.py:694-706. -/
def DC.formatday (S : DemoM) (day _weekday width : Int) (highlightDay : Option Int) : Py Str := do
  let s ← if day = 0 then pure [] else fmt2iPy day
  let s := center s width
  if some day = highlightDay then
    let theme ← S.getTheme
    return theme.highlight ++ s ++ theme.reset
  else return s

/-- `_CLIDemoCalendar.formatweek`, Lib/calendar.py:708-715. -/
def DC.formatweek (S : DemoM) (theweek : Gen (Int × Int)) (width : Int) (highlightDay : Option Int) :
    Py Str := do
  let parts ← theweek.mapM (fun p => S.formatday p.1 p.2 width highlightDay)
  return join [' '] parts

/-- `_CLIDemoCalendar.formatweekheader`, Lib/calendar.py:717-723; `sup` is
`super().formatweekheader`. -/
def DC.formatweekheader (sup : Int → Py Str) (S : DemoM) (width : Int) : Py Str := do
  let header ← sup width
  let theme ← S.getTheme
  return theme.weekday ++ header ++ theme.reset

/-- `self.highlight_day and self.highlight_day.year == theyear and self.highlight_day.month == themonth`. -/
def hlIn (hl : Highlight) (theyear themonth : Int) : Bool :=
  match hl with
  | some (y, m, _) => decide (y = theyear) && decide (m = themonth)
  | none => false

/-- `_CLIDemoCalendar.formatmonthname`, Lib/calendar.py:725-742; `sup` is
`super().formatmonthname`. -/
def DC.formatmonthname (sup : Int → Int → Int → Bool → Py Str) (S : DemoM) (theyear themonth width : Int)
    (withyear : Bool) : Py Str := do
  let name ← sup theyear themonth width withyear
  let theme ← S.getTheme
  if hlIn S.highlightDay theyear themonth then
    let nameOnly := (pyStripParts name).2.1
    let colored := theme.highlight ++ nameOnly ++ theme.reset
    return replace1 nameOnly colored name
  else
    return theme.header ++ name ++ theme.reset

/-- `_CLIDemoCalendar.formatmonth`, Lib/calendar.py:744-766. -/
def DC.formatmonth (S : DemoM) (theyear themonth w l : Int) : Py Str := do
  let highlightDay := monthHighlight S.highlightDay theyear themonth
  let w := max 2 w
  let l := max 1 l
  let s ← S.formatmonthname theyear themonth (7 * (w + 1) - 1) true
  let s := pyRstrip s
  let s := s ++ nl l
  let h ← S.formatweekheader w
  let s := s ++ pyRstrip h
  let s := s ++ nl l
  let weeks ← S.monthdays2calendar theyear themonth
  let rows ← weeks.mapM (fun week => S.formatweek week w highlightDay)
  return s ++ (rows.map (fun r => pyRstrip r ++ nl l)).flatten

/-- `month_pos`, Lib/calendar.py:795-802: `months.index(self.highlight_day.month)`. -/
def monthPos (hl : Highlight) (theyear : Int) (months : List Int) : Option Nat :=
  match hl with
  | some (y, mo, _) => if y = theyear ∧ mo ∈ months then some (months.idxOf mo) else none
  | none => none

/-- `self.highlight_day.day if k == month_pos else None`, Lib/calendar.py:812-814. -/
def colDay (hl : Highlight) (pos : Option Nat) (k : Nat) : Option Int :=
  match hl, pos with
  | some (_, _, d), some p => if k = p then some d else none
  | _, _ => none

/-- One pass of the row loop of `_CLIDemoCalendar.formatyear`, Lib/calendar.py:783-819. -/
def DC.yearRow (S : DemoM) (theyear w colwidth c l m : Int) (header : Str)
    (p : List (List (Gen (Int × Int))) × Nat) : Py Str := do
  let months := textMonthRow m (p.2 : Int)
  let head ← yearHead (fun k => S.formatmonthname theyear k colwidth false) months header colwidth c l
  let pos := monthPos S.highlightDay theyear months
  let weeks ← yearWeeks p.1 colwidth c l (fun k wk => S.formatweek wk w (colDay S.highlightDay pos k))
  return head ++ weeks

/-- `_CLIDemoCalendar.formatyear`, Lib/calendar.py:768-820. -/
def DC.formatyear (S : DemoM) (theyear w l c m : Int) : Py Str := do
  let w := max 2 w
  let l := max 1 l
  let c := max 2 c
  let colwidth := (w + 1) * 7 - 1
  let theme ← S.getTheme
  let yr ← reprInt theyear
  let year := pyRstrip (center yr (colwidth * m + c * (m - 1)))
  let v := theme.header ++ year ++ theme.reset ++ nl l
  let header ← S.formatweekheader w
  let rows ← S.yeardays2calendar theyear m
  let body ← rows.enum.mapM (DC.yearRow S theyear w colwidth c l m header)
  return v ++ body.flatten

/-- The calls `_CLIDemoCalendar.formatyear` can make on `self`, with every argument;
`formatweek` carries its `highlight_day` keyword. -/
inductive DCall where
  | getTheme
  | formatweekheader (w : Int)
  | yeardays2calendar (theyear m : Int)
  | formatmonthname (theyear themonth width : Int) (withyear : Bool)
  | formatweek (theweek : Gen (Int × Int)) (width : Int) (highlightDay : Option Int)

/-- `DC.yearRow` recording calls, Lib/calendar.py:783-819. -/
def DC.yearRowL (S : DemoM) (theyear w colwidth c l m : Int) (header : Str)
    (p : List (List (Gen (Int × Int))) × Nat) : Logged DCall Str := do
  let months := textMonthRow m (p.2 : Int)
  let head ← yearHeadL (fun k => Logged.call (.formatmonthname theyear k colwidth false)
    (S.formatmonthname theyear k colwidth false)) months header colwidth c l
  let pos := monthPos S.highlightDay theyear months
  let weeks ← yearWeeksL p.1 colwidth c l (fun k wk =>
    Logged.call (.formatweek wk w (colDay S.highlightDay pos k)) (S.formatweek wk w (colDay S.highlightDay pos k)))
  return head ++ weeks

/-- `_CLIDemoCalendar.formatyear`, Lib/calendar.py:768-820, recording every call it makes on
`self` (`DC.formatyear` is its outcome, `dcFormatyearL_snd`). -/
def DC.formatyearL (S : DemoM) (theyear w l c m : Int) : Logged DCall Str := do
  let w := max 2 w
  let l := max 1 l
  let c := max 2 c
  let colwidth := (w + 1) * 7 - 1
  let theme ← Logged.call .getTheme S.getTheme
  let yr ← Logged.lift (reprInt theyear)
  let year := pyRstrip (center yr (colwidth * m + c * (m - 1)))
  let v := theme.header ++ year ++ theme.reset ++ nl l
  let header ← Logged.call (.formatweekheader w) (S.formatweekheader w)
  let rows ← Logged.call (.yeardays2calendar theyear m) (S.yeardays2calendar theyear m)
  let body ← rows.enum.mapML (DC.yearRowL S theyear w colwidth c l m header)
  return v ++ body.flatten

/-- A `_CLIDemoCalendar` instance with first weekday `cal` and `highlight_day = hl` whose
`_get_theme().calendar` is the outcome `TA`. `super().formatweekheader` is `TextCalendar.formatweekheader` run on
this instance, whose `formatweekday` is `T`'s; `formatmonthname` is `fmn` applied to the instance. -/
def demoCalWith (TA : Py Ansi) (T : TextM) (fmn : DemoM → Int → Int → Int → Bool → Py Str) (cal : Calendar)
    (hl : Highlight) : DemoM :=
  let S0 : DemoM := {
    highlightDay := hl, getTheme := TA, monthdays2calendar := calMonthdays2 cal,
    yeardays2calendar := calYeardays2 cal, formatday := fun _ _ _ _ => .ok [],
    formatweek := fun _ _ _ => .ok [], formatweekheader := fun _ => .ok [],
    formatmonthname := fun _ _ _ _ => .ok [] }
  let S1 := { S0 with formatday := DC.formatday S0 }
  { S1 with
    formatweek := DC.formatweek S1
    formatweekheader := DC.formatweekheader (TC.formatweekheader T) S1
    formatmonthname := fmn S1 }

/-- A `_CLIDemoCalendar(highlight_day=hl)` instance with first weekday `cal`, under the locale
table `N`, whose `_get_theme()` has the outcome `TA`. `super()` is `TextCalendar`, whose
`formatweekheader` runs on this instance with `TextCalendar.formatweekday`. -/
def demoCalT (TA : Py Ansi) (N : Names) (cal : Calendar) (hl : Highlight) : DemoM :=
  demoCalWith TA (textCal N cal) (fun S => DC.formatmonthname (TC.formatmonthname N) S) cal hl

/-- `demoCalT` whose `_get_theme()` gives the theme `A`. -/
def demoCal (A : Ansi) (N : Names) (cal : Calendar) (hl : Highlight) : DemoM := demoCalT (.ok A) N cal hl

theorem demoCal_fix (A : Ansi) (N : Names) (cal : Calendar) (hl : Highlight) :
    let S := demoCal A N cal hl
    S.highlightDay = hl ∧ S.getTheme = .ok A ∧ S.formatday = DC.formatday S ∧
    S.formatweek = DC.formatweek S ∧
    S.formatweekheader = DC.formatweekheader (TC.formatweekheader (textCal N cal)) S ∧
    S.formatmonthname = DC.formatmonthname (TC.formatmonthname N) S ∧
    S.monthdays2calendar = calMonthdays2 cal ∧ S.yeardays2calendar = calYeardays2 cal :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## The locale subclasses, Lib/calendar.py:643-681 and :823-826 -/

/-- `with different_locale(loc): return body`, as a method's result: `__enter__` switches `LC_TIME`
to `loc` (its `locale.Error` is the result), the body reads the names of the locale now set, and
`__exit__` restores the old locale (`withDifferentLocale`, Lib/calendar.py:620-630; that `LC_TIME`
is back afterwards is `DifferentLocaleRestores`). -/
def inLocale {α : Type} (e : LocaleEnv) (loc : String) (body : Names → Py α) : Py α :=
  (withDifferentLocale e loc (fun e' => body (e'.names e'.current))).1

/-- `LocaleHTMLCalendar(locale=loc)` with first weekday `cal`, in the `LC_TIME` state `e`:
`formatweekday` and `formatmonthname` run `HTMLCalendar`'s inside `different_locale(self.locale)`,
Lib/calendar.py:675-681. -/
def locHtmlCal (e : LocaleEnv) (loc : String) (A : HtmlAttrs) (cal : Calendar)
    (lookup : Str → Py (Char → Option (List Nat))) : HtmlM :=
  htmlCalWith (fun d => inLocale e loc (fun N => HC.formatweekday N A d))
    (fun y m wy => inLocale e loc (fun N => HC.formatmonthname N A y m wy)) A cal lookup

/-- `_CLIDemoLocaleCalendar(highlight_day=hl, locale=loc)` (Lib/calendar.py:823-826) whose `_get_theme()` has the outcome `TA`:
its MRO is `LocaleTextCalendar`, `_CLIDemoCalendar`, `TextCalendar`, so `formatweekday` is
`LocaleTextCalendar`'s (Lib/calendar.py:655-657, read by `TextCalendar.formatweekheader` under
`_CLIDemoCalendar.formatweekheader`) and `formatmonthname` is `LocaleTextCalendar`'s, whose
`super()` is `_CLIDemoCalendar.formatmonthname` (Lib/calendar.py:659-661). -/
def locDemoCal (TA : Py Ansi) (e : LocaleEnv) (loc : String) (cal : Calendar) (hl : Highlight) : DemoM :=
  demoCalWith TA
    (textCalWith (fun d w => inLocale e loc (fun N => TC.formatweekday N d w))
      (fun y m w wy => inLocale e loc (fun N => TC.formatmonthname N y m w wy)) cal)
    (fun S y m w wy => inLocale e loc (fun N => DC.formatmonthname (TC.formatmonthname N) S y m w wy)) cal hl

end PyLean.CoreLibs.CalStat
