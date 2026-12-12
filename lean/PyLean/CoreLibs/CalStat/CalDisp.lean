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

/-- `TextCalendar.pryear`, Lib/calendar.py:464-466: what it writes. -/
def TC.pryear (S : TextM) (theyear w l c m : Int) : Py Str :=
  S.formatyear theyear w l c m

/-- The `Calendar` methods `TextCalendar` inherits, as iterables. -/
def calIterweekdays (cal : Calendar) : Py (Gen Int) := .ok (Gen.ofList cal.iterweekdays)

def calMonthdays2 (cal : Calendar) (y m : Int) : Py (Gen (Gen (Int × Int))) :=
  (cal.monthdays2calendar y m).map (fun ws => Gen.ofList (ws.map Gen.ofList))

def calYeardays2 (cal : Calendar) (y w : Int) : Py (Gen (List (List (Gen (Int × Int))))) :=
  (cal.yeardays2calendar y w).map (fun rows => Gen.ofList (rows.map (·.map (·.map Gen.ofList))))

/-- A `TextCalendar` instance with first weekday `cal` under the locale table `N`. -/
def textCal (N : Names) (cal : Calendar) : TextM :=
  let S0 : TextM := {
    formatday := TC.formatday, formatweekday := TC.formatweekday N,
    formatmonthname := TC.formatmonthname N, iterweekdays := calIterweekdays cal,
    monthdays2calendar := calMonthdays2 cal, yeardays2calendar := calYeardays2 cal,
    formatweek := fun _ _ => .ok [], formatweekheader := fun _ => .ok [],
    formatmonth := fun _ _ _ _ => .ok [], formatyear := fun _ _ _ _ _ => .ok [] }
  let S1 := { S0 with formatweek := TC.formatweek S0, formatweekheader := TC.formatweekheader S0 }
  { S1 with formatmonth := TC.formatmonth S1, formatyear := TC.formatyear S1 }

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

/-- `str.encode(codec, "xmlcharrefreplace")`, Python/codecs.c
`PyCodec_XMLCharRefReplaceErrors`: a character the codec cannot encode becomes `&#N;`. -/
def xmlEncode (enc : Char → Option (List Nat)) (s : Str) : List Nat :=
  s.flatMap (fun ch => match enc ch with
    | some b => b
    | none => (lit "&#" ++ Nat.toDigits 10 ch.toNat ++ [';']).map Char.toNat)

/-- `HTMLCalendar._format_html_page`, Lib/calendar.py:577-603. `lookup` is the codec registry
(`codecs.lookup`, which raises `LookupError` for an unknown name). The year is formatted into the
title before the text is encoded. -/
def HC.formatHtmlPage (lookup : Str → Py (Char → Option (List Nat))) (theyear : Int) (content : Str)
    (css encoding : Option Str) : Py (List Nat) := do
  let encoding := encoding.getD (lit "utf-8")
  let y ← reprInt theyear
  let enc ← lookup encoding
  return xmlEncode enc (htmlPageText y encoding css content)

/-- `HTMLCalendar.formatyearpage`, Lib/calendar.py:605-610. -/
def HC.formatyearpage (S : HtmlM) (theyear width : Int) (css encoding : Option Str) : Py (List Nat) := do
  let content ← S.formatyear theyear width
  S.formatHtmlPage theyear content css encoding

/-- `HTMLCalendar.formatmonthpage`, Lib/calendar.py:612-617. -/
def HC.formatmonthpage (S : HtmlM) (theyear themonth : Int) (css encoding : Option Str) : Py (List Nat) := do
  let content ← S.formatmonth theyear themonth true
  S.formatHtmlPage theyear content css encoding

/-- The codecs the difftest passes, as `lookup`. -/
def codecLookup (name : Str) : Py (Char → Option (List Nat)) := do
  let k ← codecOf name
  return fun ch => if ch.toNat < k.limit then some (encodeChar k ch) else none

/-- An `HTMLCalendar` instance. -/
def htmlCal (N : Names) (A : HtmlAttrs) (cal : Calendar) (lookup : Str → Py (Char → Option (List Nat))) :
    HtmlM :=
  let S0 : HtmlM := {
    attrs := A, formatday := HC.formatday A, formatweekday := HC.formatweekday N A,
    formatmonthname := HC.formatmonthname N A, iterweekdays := calIterweekdays cal,
    monthdays2calendar := calMonthdays2 cal, formatHtmlPage := HC.formatHtmlPage lookup,
    formatweek := fun _ => .ok [], formatweekheader := .ok [], formatmonth := fun _ _ _ => .ok [],
    formatyear := fun _ _ => .ok [] }
  let S1 := { S0 with formatweek := HC.formatweek S0, formatweekheader := HC.formatweekheader S0 }
  let S2 := { S1 with formatmonth := HC.formatmonth S1 }
  { S2 with formatyear := HC.formatyear S2 }

theorem htmlCal_fix (N : Names) (A : HtmlAttrs) (cal : Calendar) (lookup : Str → Py (Char → Option (List Nat))) :
    let S := htmlCal N A cal lookup
    S.attrs = A ∧ S.formatday = HC.formatday A ∧ S.formatweekday = HC.formatweekday N A ∧
    S.formatmonthname = HC.formatmonthname N A ∧ S.iterweekdays = calIterweekdays cal ∧
    S.monthdays2calendar = calMonthdays2 cal ∧ S.formatHtmlPage = HC.formatHtmlPage lookup ∧
    S.formatweek = HC.formatweek S ∧ S.formatweekheader = HC.formatweekheader S ∧
    S.formatmonth = HC.formatmonth S ∧ S.formatyear = HC.formatyear S :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## class _CLIDemoCalendar, Lib/calendar.py:684-820 -/

/-- `_CLIDemoCalendar._get_theme`, Lib/calendar.py:689-692, with `_colorize.get_theme`,
Lib/_colorize.py:614-635: the calendar section of the theme set by `set_theme` when
`can_colorize(file=sys.stdout)`, and the all-empty `theme_no_color` otherwise. -/
def DC.getTheme (canColorize : Bool) (current : Ansi) : Ansi :=
  if canColorize then current else ⟨[], [], [], []⟩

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
  let highlightDay := match S.highlightDay with
    | some (y, m, d) => if y = theyear ∧ m = themonth then some d else none
    | none => none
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

/-- A `_CLIDemoCalendar(highlight_day=hl)` instance with first weekday `cal`, under the locale
table `N`, whose `_get_theme()` gives `A`. `super()` is `TextCalendar`, whose
`formatweekheader` runs on this instance with `TextCalendar.formatweekday`. -/
def demoCal (A : Ansi) (N : Names) (cal : Calendar) (hl : Highlight) : DemoM :=
  let S0 : DemoM := {
    highlightDay := hl, getTheme := .ok A, monthdays2calendar := calMonthdays2 cal,
    yeardays2calendar := calYeardays2 cal, formatday := fun _ _ _ _ => .ok [],
    formatweek := fun _ _ _ => .ok [], formatweekheader := fun _ => .ok [],
    formatmonthname := fun _ _ _ _ => .ok [] }
  let T := textCal N cal
  let S1 := { S0 with formatday := DC.formatday S0 }
  { S1 with
    formatweek := DC.formatweek S1
    formatweekheader := DC.formatweekheader (TC.formatweekheader T) S1
    formatmonthname := DC.formatmonthname (TC.formatmonthname N) S1 }

theorem demoCal_fix (A : Ansi) (N : Names) (cal : Calendar) (hl : Highlight) :
    let S := demoCal A N cal hl
    S.highlightDay = hl ∧ S.getTheme = .ok A ∧ S.formatday = DC.formatday S ∧
    S.formatweek = DC.formatweek S ∧
    S.formatweekheader = DC.formatweekheader (TC.formatweekheader (textCal N cal)) S ∧
    S.formatmonthname = DC.formatmonthname (TC.formatmonthname N) S ∧
    S.monthdays2calendar = calMonthdays2 cal ∧ S.yeardays2calendar = calYeardays2 cal :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end PyLean.CoreLibs.CalStat
