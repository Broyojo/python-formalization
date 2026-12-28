import PyLean.Registry
import PyLean.CoreLibs.CalStat.CalHtmlProps
import PyLean.CoreLibs.CalStat.CalMain
import PyLean.CoreLibs.CalStat.CalCmd
import PyLean.CoreLibs.CalStat.CalCalls
import PyLean.CoreLibs.CalStat.CalLog
import PyLean.CoreLibs.CalStat.CalObjWrong

/-! Registry entries for `Lib/calendar.py`. -/

namespace PyLean.CoreLibs.CalStat

open PyLean.Registry

private def cal (id : String) (fns : List String) (st src : String) (p t : Lean.Name) : Entry :=
  { id := "calstat-calendar-" ++ id, pyFile := "calendar.py", pyFns := fns, statement := st,
    source := src, status := .proven, prop := p, thm := some t }

def calendarEntries : List Entry := [
  cal "exception-objects" ["IllegalMonthError.__init__", "IllegalMonthError.__str__", "IllegalWeekdayError.__init__",
      "IllegalWeekdayError.__str__", "_validate_month"]
    "For any object, IllegalMonthError(x) and IllegalWeekdayError(x) keep x as .month / .weekday, and str() is the message around repr(x), an exception of repr() included; a tuple is the argument list of %, so only one of length 1 formats, the others being TypeErrors; before __init__ the attribute is missing. _validate_month raises for ints outside 1..12 exactly, with .month the int and the message, or the int-to-str ValueError past 4300 digits. Scope: strings hold no lone surrogates."
    "Lib/calendar.py:33-44, :182-184; Doc/library/calendar.rst (IllegalMonthError.month)" ``ExcObjects ``excObjects_proven,
  cal "setfirstweekday-exact" ["setfirstweekday"]
    "Module setfirstweekday stores 0..6 in the module's calendar and firstweekday() gives it back; any other int raises IllegalWeekdayError with .weekday that int and the message (the digit-limit ValueError past 4300 digits), and the calendar keeps its first weekday."
    "Lib/calendar.py:834-837" ``SetfirstweekdayExact ``setfirstweekdayExact_proven,
  cal "module-getattr-exact" ["__getattr__"]
    "calendar.January and calendar.February make one call warnings.warn with the exact text, DeprecationWarning and stacklevel 2, then are 1 and 2; when that call raises, its exception is the outcome; any other name makes no call and is an AttributeError with the module's name. Scope: strings hold no lone surrogates."
    "Lib/calendar.py:47-57" ``ModuleGetattrExact ``moduleGetattrExact_proven,
  cal "localized-exact" ["_localized_month.__init__", "_localized_month.__getitem__", "_localized_month.__len__",
      "_localized_day.__init__", "_localized_day.__getitem__", "_localized_day.__len__"]
    "For any format and any strftime, which may raise, _localized_month(fmt) and _localized_day(fmt) act as read-only lists of len(x) = 13 and 7 entries computed at each use from the format: entry 0 of a month table is '', entry k is strftime of the first of month k of 2001, entry k of a day table strftime of January k+1, 2001, which is weekday k; negative indices count from the end, others are IndexErrors (with the cannot-fit text outside Py_ssize_t), slices give the entries of range(*slice.indices(n)) in order with the first exception, a zero step is a ValueError, __index__ is used and its exception kept, other objects are TypeErrors; without __init__ an index in range is an AttributeError. Scope: strings hold no lone surrogates."
    "Lib/calendar.py:97-132" ``LocalizedExact ``localizedExact_proven,
  cal "weekday-exact" ["weekday"]
    "For all ints, weekday(y, m, d) is the number of days since Monday, January 1, 2001, mod 7 (Monday is 0) for a valid month and day of any int year; a month or day outside a C int is an OverflowError, then a month outside 1..12 and then a day outside the month are date's ValueErrors, naming the substituted year."
    "Lib/calendar.py:175-179; docstring of weekday" ``WeekdayExact ``weekdayExact_proven,
  cal "calendar-init-exact" ["Calendar.__init__", "Calendar.getfirstweekday", "Calendar.setfirstweekday"]
    "Calendar.__init__ stores any object as it is under _firstweekday through the property, 0 by default, and changes nothing else; firstweekday is the int mod 7 and an AttributeError before __init__; the argument binds by position or by name, not both, and a second positional or an unknown keyword is a TypeError. Scope: strings hold no lone surrogates."
    "Lib/calendar.py:219-228" ``CalendarInitExact ``calendarInitExact_proven,
  cal "iterweekdays-exact" ["Calendar.iterweekdays"]
    "For any self.firstweekday, iterweekdays yields exactly seven items, the j-th (firstweekday + j) % 7; an exception of the property comes out of the first next()."
    "Lib/calendar.py:230-236" ``IterweekdaysExact ``iterweekdaysExact_proven,
  cal "itermonthdays-exact" ["Calendar.itermonthdays", "Calendar.itermonthdays3"]
    "For all ints. itermonthdays, for any state of self.firstweekday, which may be set or start to raise between any two next() calls: a month outside 1..12 is an IllegalMonthError from the first next(), before the property is read; otherwise the first next() reads it (a), then come B = (weekday(y, m, 1) - a) % 7 zeros and the days 1..n; the next() after them reads it again (b): its exception ends the iteration there, else (b - weekday(y, m, 1) - n) % 7 zeros more, whole weeks when b = a. itermonthdays3, whose two reads are both in its first next() and are taken to give the same: the same IllegalMonthError, whole weeks with B days before the month, and, assuming a first weekday in 0..6 (what Calendar's own property gives; an override may give another int), its j-th item is the valid date j - B days after the first."
    "Lib/calendar.py:247-257, :267-283" ``ItermonthdaysExact ``itermonthdaysExact_proven,
  cal "itermonthdays2-exact" ["Calendar.itermonthdays2"]
    "For any self, itermonthdays2 yields the items of self.itermonthdays(y, m), the j-th with (self.firstweekday + j) % 7, and ends as that iterator ends, exception included; for a Calendar a month outside 1..12 is an IllegalMonthError."
    "Lib/calendar.py:259-265" ``Itermonthdays2Exact ``itermonthdays2Exact_proven,
  cal "itermonthdays4-exact" ["Calendar.itermonthdays4"]
    "For any self and any state of self.firstweekday, which may be set or start to raise between any two next() calls: itermonthdays4 yields the triples of self.itermonthdays3(y, m), the j-th with (f + j) % 7, f being self.firstweekday as read for that item; a read that raises at item k ends the iteration there, after k items; else it ends as that iterator ends, exception included; for a Calendar a month outside 1..12 is an IllegalMonthError."
    "Lib/calendar.py:285-291" ``Itermonthdays4Exact ``itermonthdays4Exact_proven,
  cal "itermonthdates-exact" ["Calendar.itermonthdates"]
    "For any self, itermonthdates yields the triples of self.itermonthdays3(y, m) as dates up to the first that is no date, whose exception ends it, else ends as that iterator ends; for a Calendar it is the dates before the first year outside 1..9999, then date's ValueError for that year (OverflowError outside a C int), and IllegalMonthError for a month outside 1..12."
    "Lib/calendar.py:238-245" ``ItermonthdatesExact ``itermonthdatesExact_proven,
  cal "month-matrices-exact" ["Calendar.monthdatescalendar", "Calendar.monthdays2calendar", "Calendar.monthdayscalendar"]
    "For any self, the month matrices are the rows of seven of list(self.itermonthdates(y, m)), itermonthdays2 and itermonthdays, or the exception of the call or the iteration; for a Calendar a month outside 1..12 is an IllegalMonthError, and monthdatescalendar raises what itermonthdates ends with."
    "Lib/calendar.py:293-317" ``MonthMatricesExact ``monthMatricesExact_proven,
  cal "year-matrices-exact" ["Calendar.yeardatescalendar", "Calendar.yeardays2calendar", "Calendar.yeardayscalendar"]
    "For any self, the first of the months 1..12 whose self.month...calendar(year, m) raises gives the outcome, whatever the width; otherwise width 0 is range()'s ValueError, a negative width gives [], and a positive one the rows of width months from January to December."
    "Lib/calendar.py:319-346" ``YearMatricesExact ``yearMatricesExact_proven,
  cal "timegm-exact" ["timegm"]
    "For a tuple of ints of any length, timegm is a ValueError of unpacking under 6 items and ignores those from the 7th on; a year or month outside a C int is an OverflowError, then a year outside 1..9999 and a month outside 1..12 are date's ValueErrors; otherwise it is ((days from 1970-01-01 to the first of the month) + day - 1)*86400 + h*3600 + m*60 + s for any int day, hour, minute and second."
    "Lib/calendar.py:869-876" ``TimegmExact ``timegmExact_proven,
  cal "different-locale-exact" ["different_locale.__init__", "different_locale.__enter__", "different_locale.__exit__"]
    "different_locale(l) keeps l and no old locale; __enter__ remembers LC_TIME and sets l, whose exception leaves LC_TIME alone; __exit__ sets the remembered name, or without one changes nothing. For any body, which may set LC_TIME itself and raise, the with statement has the body's outcome and LC_TIME is what it was before; a locale that cannot be set skips the body. Entering one object again inside its own with leaves LC_TIME at the target. Scope: strings hold no lone surrogates."
    "Lib/calendar.py:620-630; Doc/library/locale.rst (setlocale returns a name it accepts back)" ``DifferentLocaleExact
    ``differentLocaleExact_proven,
  cal "get-default-locale-exact" ["_get_default_locale"]
    "_get_default_locale is LC_TIME when that is not 'C', else the name of the user's locale with LC_TIME set back to 'C'; a user locale that cannot be set is its locale.Error, LC_TIME unchanged. Scope: strings hold no lone surrogates."
    "Lib/calendar.py:633-640" ``GetDefaultLocaleExact ``getDefaultLocaleExact_proven,
  cal "locale-init-exact" ["LocaleTextCalendar.__init__", "LocaleHTMLCalendar.__init__"]
    "Both constructors store the first weekday as given (0 by default) and the locale as given; for None (the default) it is LC_TIME, or the user's locale when that is 'C', and that locale's exception is the outcome; LC_TIME is left as it was. Scope: strings hold no lone surrogates."
    "Lib/calendar.py:649-653, :669-673" ``LocaleInitExact ``localeInitExact_proven,
  cal "locale-methods-exact" ["LocaleTextCalendar.formatweekday", "LocaleTextCalendar.formatmonthname",
      "LocaleHTMLCalendar.formatweekday", "LocaleHTMLCalendar.formatmonthname"]
    "For any super() method and any self.locale ('' and None included), the four methods are super().method(...) with the same arguments run under the names of that locale, its exception included, with LC_TIME as before; a locale that cannot be set is its exception (locale.Error), and the super() method does not run. Scope: strings hold no lone surrogates."
    "Lib/calendar.py:655-661, :675-681" ``LocaleMethodsExact ``localeMethodsExact_proven,
  cal "demo-init-exact" ["_CLIDemoCalendar.__init__", "_CLIDemoLocaleCalendar.__init__"]
    "Both constructors keep highlight_day as given (None by default) and hand the other arguments, by position or name, to Calendar.__init__(firstweekday=0) and LocaleTextCalendar.__init__(firstweekday=0, locale=None), whose TypeErrors and locale exceptions are the outcome; a binding error leaves LC_TIME alone. Scope: strings hold no lone surrogates."
    "Lib/calendar.py:685-687, :824-826" ``DemoInitExact ``demoInitExact_proven,
  cal "text-formatday-exact" ["TextCalendar.formatday"]
    "TextCalendar.formatday is '' for day 0 and '%2i' % day otherwise, centred in width, with the ValueError of a day past 4300 digits; a TextCalendar finds it as self.formatday."
    "Lib/calendar.py:361-369" ``TextFormatdayExact ``textFormatdayExact_proven,
  cal "text-formatweek-exact" ["TextCalendar.formatweek", "TextCalendar.prweek"]
    "For any self.formatday, formatweek joins self.formatday(d, wd, width) of each pair with one space, the first exception or the iterator's propagating; prweek writes self.formatweek(theweek, width); for a TextCalendar the text is the centred '%2i' cells joined by spaces. Scope: strings hold no lone surrogates."
    "Lib/calendar.py:355-375" ``TextFormatweekExact ``textFormatweekExact_proven,
  cal "text-formatweekday-exact" ["TextCalendar.formatweekday"]
    "formatweekday is day_name[day] when width holds the longest name and day_abbr[day] otherwise, cut to width and centred, for any table of seven names; -7..-1 count from the end and other days raise IndexError. Scope: strings hold no lone surrogates."
    "Lib/calendar.py:377-385" ``TextFormatweekdayExact ``textFormatweekdayExact_proven,
  cal "text-formatweekheader-exact" ["TextCalendar.formatweekheader"]
    "For any self.iterweekdays and self.formatweekday, formatweekheader joins self.formatweekday(i, width) over the iterator with one space; for a TextCalendar it is the weekday names from the first weekday, cut and centred. Scope: strings hold no lone surrogates."
    "Lib/calendar.py:387-391" ``TextFormatweekheaderExact ``textFormatweekheaderExact_proven,
  cal "text-formatmonthname-exact" ["TextCalendar.formatmonthname"]
    "formatmonthname validates the month, then is standalone_month_name[month], with ' ' and repr(year) when withyear, centred in width, for any locale table; a year past 4300 digits raises ValueError. Scope: strings hold no lone surrogates."
    "Lib/calendar.py:393-402" ``TextFormatmonthnameExact ``textFormatmonthnameExact_proven,
  cal "text-formatmonth-exact" ["TextCalendar.formatmonth", "TextCalendar.prmonth"]
    "For any methods, formatmonth calls self.formatmonthname(y, m, 7*(w+1)-1), self.formatweekheader(w), self.monthdays2calendar(y, m) and self.formatweek(week, w) in order with w, l clamped, and is their stripped results each followed by l newlines; prmonth writes it; for a TextCalendar the exact text over any locale table. Scope: strings hold no lone surrogates."
    "Lib/calendar.py:404-424" ``TextFormatmonthExact ``textFormatmonthExact_proven,
  cal "text-formatyear-exact" ["TextCalendar.formatyear", "TextCalendar.pryear"]
    "For any methods, the complete log of calls formatyear makes on self, with all arguments, is exactly self.formatweekheader(w), self.yeardays2calendar(y, m), then per row i the self.formatmonthname(y, k, cw, False) of range(m*i+1, min(m*(i+1)+1, 13)) and, line by line and column by column, self.formatweek(cal[j], w), cut after the first call that raises (or at the empty-row ValueError or the iterator's exception), and nothing else; the outcome is that exception, or the centred year line and the c-spaced name, header and week lines built from the values those calls returned; the logged body's outcome is TC.formatyear; pryear writes it; for a TextCalendar the exact text. Scope: strings hold no lone surrogates."
    "Lib/calendar.py:426-466" ``TextFormatyearComplete ``textFormatyearComplete_proven,
  cal "formatstring-exact" ["formatstring", "format"]
    "formatstring centres each column of any iterable in colwidth and joins them with spacing blanks; format prints that and a newline; an exception from the iterable propagates. Scope: strings hold no lone surrogates."
    "Lib/calendar.py:854-862" ``FormatstringExact ``formatstringExact_proven,
  cal "html-formatday-exact" ["HTMLCalendar.formatday"]
    "formatday(0, wd) is the cssclass_noday cell; another day is a cell of class cssclasses[weekday] (IndexError first) with str(day), for any class attributes. Scope: strings hold no lone surrogates."
    "Lib/calendar.py:495-503" ``HtmlFormatdayExact ``htmlFormatdayExact_proven,
  cal "html-formatweek-exact" ["HTMLCalendar.formatweek"]
    "For any self.formatday, formatweek is the cells self.formatday(d, wd) in a <tr> row with the first exception or the iterator's; for an HTMLCalendar the row of day cells. Scope: strings hold no lone surrogates."
    "Lib/calendar.py:505-510" ``HtmlFormatweekExact ``htmlFormatweekExact_proven,
  cal "html-weekday-exact" ["HTMLCalendar.formatweekday", "HTMLCalendar.formatweekheader"]
    "formatweekday is a <th> of class cssclasses_weekday_head[day] holding day_abbr[day]; formatweekheader puts self.formatweekday(i) over self.iterweekdays() in a <tr> row; for an HTMLCalendar the abbreviations from the first weekday. Scope: strings hold no lone surrogates."
    "Lib/calendar.py:512-523" ``HtmlWeekdayExact ``htmlWeekdayExact_proven,
  cal "html-formatmonthname-exact" ["HTMLCalendar.formatmonthname"]
    "formatmonthname validates the month, then is the cssclass_month_head row spanning 7 columns with standalone_month_name[month] and, when withyear, ' ' and str(year). Scope: strings hold no lone surrogates."
    "Lib/calendar.py:525-534" ``HtmlFormatmonthnameExact ``htmlFormatmonthnameExact_proven,
  cal "html-formatmonth-exact" ["HTMLCalendar.formatmonth"]
    "For any methods, formatmonth is the cssclass_month table with self.formatmonthname(y, m, withyear=withyear), self.formatweekheader() and self.formatweek(week) of self.monthdays2calendar(y, m) each on its own line, with the first exception; for an HTMLCalendar the exact table. Scope: strings hold no lone surrogates."
    "Lib/calendar.py:536-553" ``HtmlFormatmonthExact ``htmlFormatmonthExact_proven,
  cal "html-formatyear-exact" ["HTMLCalendar.formatyear"]
    "For any methods, formatyear clamps width to 1, heads the cssclass_year table with a cell spanning width columns, then rows of range(i, min(i+width, 13)) holding self.formatmonth(y, m, withyear=False); the first raising self.formatmonth of months 1..12 in order gives the exception; for an HTMLCalendar the exact year table. Scope: strings hold no lone surrogates."
    "Lib/calendar.py:555-575" ``HtmlFormatyearCalls ``htmlFormatyearCalls_proven,
  cal "html-page-exact-text" ["HTMLCalendar._format_html_page", "HTMLCalendar.formatyearpage",
      "HTMLCalendar.formatmonthpage"]
    "_format_html_page is the fixed page around the content, the stylesheet line exactly when css is given, UTF-8 for None, the year before the codec lookup, encoded with xmlcharrefreplace for any stateless codec, an unencodable character becoming &#N; encoded by that same codec (EBCDIC bytes for cp037) or UnicodeEncodeError; the page methods pass self.formatyear/self.formatmonth to self._format_html_page. Scope: strings hold no lone surrogates."
    "Lib/calendar.py:577-617" ``HtmlPageExact2 ``htmlPageExact2_proven,
  cal "demo-formatday-exact" ["_CLIDemoCalendar.formatday"]
    "_CLIDemoCalendar.formatday is the text cell, wrapped in the theme's highlight and reset exactly when day == highlight_day, which alone calls self._get_theme() and gets its exception. Scope: strings hold no lone surrogates."
    "Lib/calendar.py:694-706" ``DemoFormatdayExact ``demoFormatdayExact_proven,
  cal "demo-formatweek-exact" ["_CLIDemoCalendar.formatweek"]
    "For any self.formatday, formatweek joins self.formatday(d, wd, width, highlight_day=hd) with one space; for a _CLIDemoCalendar the cells with the highlighted day coloured. Scope: strings hold no lone surrogates."
    "Lib/calendar.py:708-715" ``DemoFormatweekExact ``demoFormatweekExact_proven,
  cal "demo-head-exact" ["_CLIDemoCalendar.formatweekheader", "_CLIDemoCalendar.formatmonthname"]
    "formatweekheader wraps super().formatweekheader(width) in the weekday colour; formatmonthname colours super().formatmonthname's stripped text inside its padding for the highlighted month (replace(strip, ..., 1)) and wraps it in the header colour otherwise; exceptions of super() and _get_theme propagate. Scope: strings hold no lone surrogates."
    "Lib/calendar.py:717-742" ``DemoHeadExact ``demoHeadExact_proven,
  cal "demo-formatmonth-exact" ["_CLIDemoCalendar.formatmonth"]
    "For any methods, _CLIDemoCalendar.formatmonth is the text layout with self.formatweek(week, w, highlight_day=d) where d is highlight_day.day in its month; for a _CLIDemoCalendar the exact coloured text. Scope: strings hold no lone surrogates."
    "Lib/calendar.py:744-766" ``DemoFormatmonthExact ``demoFormatmonthExact_proven,
  cal "demo-formatyear-exact" ["_CLIDemoCalendar.formatyear"]
    "For any methods, the complete log of calls _CLIDemoCalendar.formatyear makes on self, with all arguments, is exactly self._get_theme(), self.formatweekheader(w), self.yeardays2calendar(y, m), then per row the self.formatmonthname(y, k, cw, False) of its months and, line by line and column by column, self.formatweek(cal[j], w, highlight_day=d) with d = highlight_day.day only in the column months.index(highlight_day.month), cut after the first call that raises (or at the empty-row ValueError or the iterator's exception), and nothing else; the outcome is that exception, or the year in the header colour and the rows built from the calls' values; the logged body's outcome is DC.formatyear; for a _CLIDemoCalendar the exact coloured text. Scope: strings hold no lone surrogates."
    "Lib/calendar.py:768-820" ``DemoFormatyearComplete ``demoFormatyearComplete_proven,
  cal "demo-theme-exact" ["_CLIDemoCalendar._get_theme"]
    "_get_theme is get_theme(tty_file=sys.stdout): it consults can_colorize for the sys.stdout of the call only (whatever it says of sys.stderr, without force_color or force_no_color), gives the set theme when that holds, the empty theme when it does not, and propagates its exception (a closed sys.stdout raises ValueError), which is then the outcome of _CLIDemoCalendar.formatyear; with the empty theme formatmonth and formatyear return exactly TextCalendar's text."
    "Lib/calendar.py:689-692; Lib/_colorize.py:563-604, 614-635" ``DemoThemeExact ``demoThemeExact_proven,
  cal "main-exact" ["main"]
    "After parse_args, main's writes and outcome are exact: it exits 2 for --locale without --encoding; for -t html it looks up sys.stdout.buffer.write first (its AttributeError comes before any formatting), then writes the formatyearpage/formatmonthpage bytes once with it (month 0 is the year page); otherwise it validates the month, formats _CLIDemoCalendar(highlight_day=today).formatmonth or formatyear (c and m only without a month); formatyear is an OverflowError, after _get_theme() and the year's repr, if the width colwidth*m+c*(m-1) of its first line is no Py_ssize_t, as for a very negative -m; then main looks up sys.stdout.write, and writes the text once with it, or with --encoding encodes strictly, looks up sys.stdout.buffer.write and writes the bytes once; each lookup's or write's exception is the outcome, else main returns None; --locale L uses LocaleHTMLCalendar/_CLIDemoLocaleCalendar of (L, E), which does what main does without --locale under LC_TIME set to that locale, or ends in locale.Error, writing nothing, when it cannot be set. Limits: strings hold no lone surrogates. A word with the text '==SUPPRESS==' is taken for argparse.SUPPRESS (--css ==SUPPRESS== keeps calendar.css here, and CPython, which asks for that object itself, writes the text as the css). A -w, -l, -s or -m whose text does not fit in memory (a MemoryError in CPython, or from 2**63 an OverflowError) is not modelled, except for the first line of the year page: a text comes out here."
    "Lib/calendar.py:945-993" ``MainExact ``mainExact_proven,
  cal "leapdays-count" ["leapdays", "isleap"]
    "For all ints y1 <= y2, leapdays(y1, y2) equals the number of y in range(y1, y2) with isleap(y)."
    "docstring of leapdays" ``LeapdaysCount ``leapdaysCount_proven,
  cal "isleap-cycle" ["isleap", "leapdays"]
    "isleap has period 400 and leapdays(y, y+400) == 97 for every int y."
    "invariant (Gregorian cycle)" ``IsleapCycle ``isleapCycle_proven,
  cal "weekday-cycle" ["weekday"]
    "weekday results are in 0..6, and adding any multiple of 400 to the year keeps the result, for all int years; so the substitution 2000 + year % 400 is exact."
    "invariant; calendar.py:177-178" ``WeekdayCycle ``weekdayCycle_proven,
  cal "weekday-next-day" ["weekday", "_nextmonth"]
    "Consecutive days have consecutive weekdays in every int year, also over month and year ends and across years 0 and 10000."
    "invariant" ``WeekdayNextDay ``weekdayNextDay_proven,
  cal "monthrange-spec" ["monthrange", "_monthlen", "_validate_month"]
    "For 1 <= month <= 12 and every int year, monthrange returns (weekday of the 1st, length), in 0..6 and 28..31, February has 29 days exactly in leap years, _monthlen agrees; any other month raises IllegalMonthError, whose text for a month of at most 4300 digits is the source's message."
    "docstring of monthrange" ``MonthrangeSpec ``monthrangeSpec_proven,
  cal "monthrange-chain" ["monthrange", "_nextmonth"]
    "The first weekday of the next month is (first weekday + length) % 7 for every int year."
    "invariant" ``MonthrangeChain ``monthrangeChain_proven,
  cal "prev-next-month" ["_prevmonth", "_nextmonth"]
    "_prevmonth and _nextmonth map month 1..12 into 1..12 and invert each other."
    "invariant" ``PrevNextMonth ``prevNextMonth_proven,
  cal "firstweekday-modulo" ["Calendar.getfirstweekday", "Calendar.setfirstweekday", "Calendar.iterweekdays"]
    "For every int first weekday, getfirstweekday is that int mod 7 and iterweekdays is a permutation of 0..6 starting there; fw and fw + 7 give the same week."
    "docstring of iterweekdays; calendar.py:223" ``FirstweekdayModulo ``firstweekdayModulo_proven,
  cal "itermonthdays-shape" ["Calendar.itermonthdays"]
    "itermonthdays yields 28 to 42 entries, a multiple of 7, whose non-zero entries are exactly 1..ndays, for every int year and first weekday, the first weekday not being set during the iteration."
    "docstring" ``ItermonthdaysShape ``itermonthdaysShape_proven,
  cal "itermonthdays-vs-3" ["Calendar.itermonthdays", "Calendar.itermonthdays3"]
    "itermonthdays equals itermonthdays3 with entries of adjacent months replaced by 0."
    "docstrings (method vs equivalent method)" ``ItermonthdaysVs3 ``itermonthdaysVs3_proven,
  cal "itermonthdays2-weekday" ["Calendar.itermonthdays2"]
    "Every (d, wd) of itermonthdays2 has wd in 0..6 and, for d != 0, wd == weekday(year, month, d)."
    "docstring" ``Itermonthdays2Weekday ``itermonthdays2Weekday_proven,
  cal "itermonthdays4-weekday" ["Calendar.itermonthdays4", "Calendar.itermonthdays3", "_monthlen",
      "_prevmonth"]
    "Every (y, m, d, wd) of itermonthdays4 is a valid day of a valid month with wd == weekday(y, m, d), also in the adjacent months and outside datetime's year range, the first weekday not being set during the iteration."
    "docstring: Can be used for dates outside of datetime.date range" ``Itermonthdays4Weekday
    ``itermonthdays4Weekday_proven,
  cal "itermonthdays3-consecutive" ["Calendar.itermonthdays3"]
    "itermonthdays3 yields consecutive days, in complete weeks, starting on the first weekday."
    "docstring of itermonthdates (always iterates through complete weeks)" ``Itermonthdays3Consecutive
    ``itermonthdays3Consecutive_proven,
  cal "itermonthdates-restricted" ["Calendar.itermonthdates"]
    "itermonthdates equals itermonthdays3 when all years are in 1..9999, and raises otherwise."
    "Doc/library/calendar.rst (not restricted by the datetime.date range)" ``ItermonthdatesRestricted
    ``itermonthdatesRestricted_proven,
  cal "month-matrices" ["Calendar.monthdayscalendar", "Calendar.monthdays2calendar"]
    "Month matrices have 4 to 6 weeks of exactly 7 entries and flatten to the iterators."
    "docstrings" ``MonthMatrices ``monthMatrices_proven,
  cal "month-dates-matrix" ["Calendar.monthdatescalendar"]
    "When it succeeds, monthdatescalendar has 4 to 6 weeks of 7 dates that flatten to itermonthdates."
    "docstring" ``MonthDatesMatrix ``monthDatesMatrix_proven,
  cal "year-matrices" ["Calendar.yeardatescalendar", "Calendar.yeardays2calendar",
      "Calendar.yeardayscalendar"]
    "Year matrices are rows of at most width months that flatten to January..December; width 0 raises ValueError from range(), a negative width gives no rows."
    "docstrings" ``YearMatrices ``yearMatrices_proven,
  cal "timegm-ordinal" ["timegm"]
    "timegm(1970, 1, 1, 0, 0, 0) == 0, and for a valid date timegm is (toordinal - epoch)*86400 + h*3600 + m*60 + s."
    "docstring; Doc/library/calendar.rst" ``TimegmOrdinal ``timegmOrdinal_proven,
  cal "timegm-roundtrip" ["timegm"]
    "For t >= 0 up to the end of year 9999, converting t to a date with date.fromordinal and a time of day, and calling timegm, gives t back."
    "Doc/library/calendar.rst (inverse of gmtime)" ``TimegmRoundtrip ``timegmRoundtrip_proven,
  cal "text-week-width" ["TextCalendar.formatday", "TextCalendar.formatweek", "TextCalendar.prweek"]
    "A week of n day numbers below 100 formats to exactly n*w + n-1 characters for w >= 2; prweek prints it."
    "invariant (columns line up)" ``TextWeekWidth ``textWeekWidth_proven,
  cal "text-header-width" ["TextCalendar.formatweekday", "TextCalendar.formatweekheader"]
    "For every first weekday and any locale table of seven names, formatweekheader(w) succeeds and has 7*w + 6 characters."
    "invariant (columns line up)" ``TextHeaderWidth ``textHeaderWidth_proven,
  cal "formatstring-width" ["formatstring", "format"]
    "n columns no wider than colwidth give n*colwidth + (n-1)*spacing characters; format prints that and a newline."
    "docstring of formatstring" ``FormatstringWidth ``formatstringWidth_proven,
  cal "formatmonth-lines" ["TextCalendar.formatmonth", "TextCalendar.prmonth"]
    "formatmonth has a title line, a header line and one line per week, each followed by max(1, l) newlines; prmonth prints the same text."
    "docstring" ``FormatmonthLines ``formatmonthLines_proven,
  cal "formatmonthname" ["TextCalendar.formatmonthname", "HTMLCalendar.formatmonthname"]
    "Both formatmonthname raise IllegalMonthError for a month outside 1..12, including 0; a valid month gives the centred name."
    "calendar.py:397, :529" ``FormatmonthnameSpec ``formatmonthnameSpec_proven,
  cal "formatyear-lines" ["TextCalendar.formatyear", "TextCalendar.pryear"]
    "For m >= 1, formatyear has a title block and, per month row, a blank block, a names line, a header line and height week lines, each followed by max(1, l) newlines; pryear prints the same."
    "docstring" ``FormatyearLines ``formatyearLines_proven,
  cal "text-year-months" ["TextCalendar.formatyear"]
    "For every m >= 1 the months computed for row i at calendar.py:441 are the months yeardays2calendar lays out in row i."
    "invariant" ``TextYearMonths ``textYearMonths_proven,
  cal "formatyear-month-count" ["TextCalendar.formatyear", "HTMLCalendar.formatyear"]
    "TextCalendar.formatyear with m == 0 raises the ValueError of range(); HTMLCalendar.formatyear with width <= 0 behaves as width 1."
    "calendar.py:561, :565; actual behaviour of the two clamps" ``FormatyearMonthCount
    ``formatyearMonthCount_proven,
  cal "demo-colours" ["_CLIDemoCalendar.formatday", "_CLIDemoCalendar.formatweekheader",
      "_CLIDemoCalendar.formatmonthname"]
    "For any theme, the highlighted day is wrapped and no other; the week header is wrapped in weekday; a month name is wrapped in header, or for the highlighted month its stripped text in highlight, inside the padding; and the failure of the plain formatter is the outcome."
    "Lib/calendar.py:693-742" ``DemoColours ``demoColours_proven,
  cal "demo-week-exact" ["_CLIDemoCalendar.formatweek", "TextCalendar.formatday", "TextCalendar.formatweek"]
    "A week of _CLIDemoCalendar is the cells of TextCalendar joined by one space, with the highlighted day wrapped and no other."
    "Lib/calendar.py:361-375, :693-715" ``DemoWeekExact ``demoWeekExact_proven,
  cal "text-weekday-exact" ["TextCalendar.formatweekday"]
    "formatweekday is the full name when width holds the longest one, the abbreviation otherwise, cut to width and centred, for any table of seven names."
    "Lib/calendar.py:377-385" ``TextWeekdayExact ``textWeekdayExact_proven,
  cal "monthname-exact" ["TextCalendar.formatmonthname", "HTMLCalendar.formatmonthname"]
    "Both formatmonthname use the standalone name of that month, with the year when asked; the text one centres it and the HTML one puts it in the month heading."
    "Lib/calendar.py:393-402, :525-534" ``MonthNameExact ``monthNameExact_proven,
  cal "html-cells-exact" ["HTMLCalendar.formatday", "HTMLCalendar.formatweek", "HTMLCalendar.formatweekday",
      "HTMLCalendar.formatweekheader"]
    "A day outside the month is the noday cell, a day is a cell with the class of its weekday and its number, a weekday past the table is an IndexError, a week is its cells in order and the header is the abbreviations in the order of iterweekdays."
    "Lib/calendar.py:495-523" ``HtmlCellsExact ``htmlCellsExact_proven,
  cal "html-month-exact" ["HTMLCalendar.formatmonth"]
    "formatmonth is the table, its name row, its header row and the rows of monthdays2calendar, each on a line of its own, and the first failure in that order."
    "Lib/calendar.py:536-553" ``HtmlMonthExact ``htmlMonthExact_proven,
  cal "html-year-exact" ["HTMLCalendar.formatyear"]
    "formatyear counts a width below one as one, its heading spans that many columns, and each row holds the month tables without the year."
    "Lib/calendar.py:555-575" ``HtmlYearExact ``htmlYearExact_proven,
  cal "html-page-exact" ["HTMLCalendar._format_html_page", "HTMLCalendar.formatyearpage", "HTMLCalendar.formatmonthpage"]
    "The content sits in the body of the page, the stylesheet line is there exactly when css is given, None means UTF-8, an unknown encoding is a LookupError, and a failed content comes first."
    "Lib/calendar.py:577-617" ``HtmlPageExact ``htmlPageExact_proven,
  cal "demo-is-text" ["_CLIDemoCalendar.formatweek", "_CLIDemoCalendar.formatmonth"]
    "Without a highlighted day in view, or with colours off, _CLIDemoCalendar returns exactly what TextCalendar returns."
    "twin: subclass vs base class" ``DemoIsText ``demoIsText_proven,
  cal "demo-year-column" []
    "In a row of distinct months, formatweek gets the highlighted day exactly in the column of the highlighted month."
    "calendar.py:795-817" ``DemoYearColumn ``demoYearColumn_proven,
  cal "html-month-lines" ["HTMLCalendar.formatday", "HTMLCalendar.formatweek",
      "HTMLCalendar.formatweekday", "HTMLCalendar.formatweekheader", "HTMLCalendar.formatmonth"]
    "formatmonth succeeds for every year and first weekday and has one line each for the table tag, the name row, the header row, each week and the closing tag."
    "docstring" ``HtmlMonthLines ``htmlMonthLines_proven,
  cal "html-year-months" ["HTMLCalendar.formatyear"]
    "For every width >= 1 the rows of formatyear hold January..December exactly once, at most width per row."
    "docstring; calendar.py:565-567" ``HtmlYearMonths ``htmlYearMonths_proven,
  cal "xmlcharref-ascii" ["HTMLCalendar.formatyearpage"]
    "encode(ascii, xmlcharrefreplace) gives only ASCII and leaves ASCII unchanged, so formatyearpage(encoding='ascii') is pure ASCII for every css."
    "calendar.py:603" ``XmlcharrefAscii ``xmlcharrefAscii_proven,
  cal "different-locale-restores" ["different_locale.__enter__"]
    "If the locale can be set, the body runs under it and LC_TIME is restored afterwards, also after an exception in the body; otherwise locale.Error is raised and nothing changed."
    "with-statement contract" ``DifferentLocaleRestores ``differentLocaleRestores_proven,
  cal "main-checks" ["main"]
    "main exits with status 2 for --locale without --encoding and for a month with -t html, and raises IllegalMonthError for a bad month in text mode."
    "calendar.py:945-982" ``MainChecks ``mainChecks_proven,
  cal "main-month-output" ["main"]
    "python -m calendar YEAR MONTH prints _CLIDemoCalendar.formatmonth; for another month than today's, that is TextCalendar.formatmonth."
    "calendar.py:983-993" ``MainMonthOutput ``mainMonthOutput_proven,
  cal "main-cmd" ["main"]
    "main(args), the whole body, for any args (None is sys.argv[1:]), terminal, sys.stdout, locales, codecs and day: the parser reads the words; a line that it refuses prints the usage and 'prog: error: ' with the message to stderr and exits with 2, -h or --help prints the help and exits with 0, and nothing goes to sys.stdout by main. A locale without an encoding, or with an empty one, is refused in the same way with 'if --locale is specified --encoding is required'. Else what is written and the outcome are those of the body with the options read (calstat-calendar-main-exact says them). No other function has these outcomes. The options: without words this year as text, 2 columns for a day, 1 line for a week, 6 spaces between months, 3 months in a row, weeks from Monday, css calendar.css, no locale, no encoding. The first word is the year and the second the month, as int() reads them, else 'argument year: invalid int value: ' and the repr; a third is refused as 'unrecognized arguments: '. -w -l -s -m -f (--width --lines --spacing --months --first-weekday) set int(N), -c -L -e (--css --locale --encoding) set the text, each also as --name=N, and nothing else. -t or --type is text or html; another word is refused with 'invalid choice', the near match if difflib has one, and the two choices. Limits: strings hold no lone surrogates. A word with the text '==SUPPRESS==' is taken for argparse.SUPPRESS (--css ==SUPPRESS== keeps calendar.css here, and CPython, which asks for that object itself, writes the text as the css). A -w, -l, -s or -m whose text does not fit in memory (a MemoryError in CPython, or from 2**63 an OverflowError) is not modelled, except for the first line of the year page: a text comes out here."
    "Lib/calendar.py:879-993; Lib/argparse.py:2148-2504" ``CalArgs.CalCmdLaw ``CalArgs.calCmdLaw_proven,
  cal "main-cmd-wrong" ["main"]
    "Not main(args): 4 months in a row by default, the words read as the month first, a locale without an encoding accepted, args not used, any --type accepted, exit status 1 for an exception of the body, a very negative -m accepted."
    "Lib/calendar.py:879-948" ``CalArgs.CalCmdWrong ``CalArgs.calCmdWrong_proven
]

end PyLean.CoreLibs.CalStat
