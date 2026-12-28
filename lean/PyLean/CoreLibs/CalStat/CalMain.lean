import PyLean.CoreLibs.CalStat.CalDemoProps

/-!
`calendar.main` (Lib/calendar.py:879-993) after `parser.parse_args(args)` (:943). `argparse` is
another module: `o : Options` is the namespace it returns, whose defaults are those the parser
declares at :884-941 (the difftest drives the real parser). The calendars are the classes of this
model: `_CLIDemoCalendar(highlight_day=today)` whose `_get_theme()` is `DC.getTheme cenv sys`,
`HTMLCalendar()` with the class attributes of Lib/calendar.py:474-493, and for `--locale`
`LocaleHTMLCalendar(locale=(locale, encoding))` and `_CLIDemoLocaleCalendar(highlight_day=today,
locale=(locale, encoding))`. `e` is the process `LC_TIME` state: the plain calendars read the names
of `e.current`, the locale ones switch to `locName L E` around each name, where `locName` is
`locale.normalize(locale._build_localename((L, E)))`, what `locale.setlocale` makes of the tuple
(Lib/locale.py, another module). `lookup` is the codec registry.
-/

namespace PyLean.CoreLibs.CalStat

open PyLean PyLean.Datetime

/-- `result.encode(encoding)` with the `strict` handler: `UnicodeEncodeError` at the first
character the codec cannot encode, otherwise the bytes of each character. -/
def encodeStrictL (lookup : Str → Py (Char → Option (List Nat))) (encoding s : Str) : Py (List Nat) := do
  let f ← lookup encoding
  match s.find? (fun ch => (f ch).isNone) with
  | some _ => .error (.named "UnicodeEncodeError" "~unencodable")
  | none => return s.flatMap (fun ch => (f ch).getD [])

/-- What `main` does with `sys.stdout` (Lib/calendar.py:962 and :989-993), as the exception each
step raises (`none` when it succeeds): the attribute lookups `sys.stdout.buffer` (`AttributeError`
for a text stream without one, such as `io.StringIO`, or for `sys.stdout = None`), `.write` on that
buffer, and `sys.stdout.write`; and the calls `sys.stdout.buffer.write(b)` and
`sys.stdout.write(s)`, whose return values `main` discards. This is the same `sys.stdout` whose
`can_colorize` outcome `ColorEnv` gives for `_get_theme()`; the two records describe different
operations on it. -/
structure StdoutOps where
  buffer : Option PyExc
  bufferWrite : Option PyExc
  write : Option PyExc
  writeBytes : List Nat → Option PyExc
  writeText : Str → Option PyExc

/-- A step that raises `e`, or succeeds with `None`. -/
def raiseOpt : Option PyExc → Py Unit
  | some e => .error e
  | none => .ok ()

/-- `sys.stdout.buffer.write` as a value (`write = sys.stdout.buffer.write`): the two lookups. -/
def StdoutOps.bufferWriteLookup (so : StdoutOps) : Py Unit := do
  raiseOpt so.buffer
  raiseOpt so.bufferWrite

/-- The width `colwidth*m+c*(m-1)` of the line with the year (Lib/calendar.py:779) is no `Py_ssize_t`. -/
def YearWide (w c m : Int) : Prop :=
  let k := ((max 2 w + 1) * 7 - 1) * m + max 2 c * (m - 1)
  k < -2 ^ 63 ∨ 2 ^ 63 ≤ k
instance (w c m : Int) : Decidable (YearWide w c m) := by unfold YearWide; infer_instance
def tooWide : PyExc := .overflowError "Python int too large to convert to C ssize_t"
/-- `formatyear` as `main` calls it, with the C type of `str.center`: after `_get_theme()` and `repr(theyear)`, a width that is no `Py_ssize_t` is an OverflowError; it is negative for a very negative -m. (`DC.formatyear` alone has unbounded widths.) -/
def yearText (S : DemoM) (y w l c m : Int) : Py Str :=
  if YearWide w c m then do
    let _ ← S.getTheme
    let _ ← reprInt y
    throw tooWide
  else DC.formatyear S y w l c m

/-- `main` from Lib/calendar.py:945 on, given the parsed options `o` and `today = date.today()`:
the writes it makes to `sys.stdout` (each with its argument; `.text s` is `sys.stdout.write(s)`,
`.bytes b` is `sys.stdout.buffer.write(b)`) and its outcome, `None` (it has no `return`) or the
exception. -/
def mainBody {F : Type} (cenv : ColorEnv F) (sys : SysFiles F) (so : StdoutOps) (e : LocaleEnv)
    (locName : Str → Str → String) (lookup : Str → Py (Char → Option (List Nat))) (today : Date)
    (o : Options) : Logged MainOut Unit := do
  if strTruthy o.locale && !strTruthy o.encoding then Logged.lift (throw parserError)
  let loc := locName (o.locale.getD []) (o.encoding.getD [])
  let cal : Calendar := (Calendar.mk 0).setfirstweekday o.firstWeekday
  if o.type = lit "html" then
    let H := if strTruthy o.locale then locHtmlCal e loc htmlDefaults cal lookup
      else htmlCal (e.names e.current) htmlDefaults cal lookup
    let encoding := o.encoding.getD (lit "utf-8")
    Logged.lift so.bufferWriteLookup
    let page ← Logged.lift (match o.year with
      | none => HC.formatyearpage H today.1 3 (some o.css) (some encoding)
      | some y =>
        match o.month with
        | some mo =>
          if mo != 0 then HC.formatmonthpage H y mo (some o.css) (some encoding)
          else HC.formatyearpage H y 3 (some o.css) (some encoding)
        | none => HC.formatyearpage H y 3 (some o.css) (some encoding))
    Logged.call (.bytes page) (raiseOpt (so.writeBytes page))
  else
    let D := if strTruthy o.locale then locDemoCal (DC.getTheme cenv sys) e loc cal (some today)
      else demoCalT (DC.getTheme cenv sys) (e.names e.current) cal (some today)
    match o.month with
    | some mo => Logged.lift (validateMonth mo)
    | none => pure ()
    let result ← Logged.lift (match o.year, o.month with
      | none, some _ => yearText D today.1 o.width o.lines 6 3
      | none, none => yearText D today.1 o.width o.lines o.spacing o.months
      | some y, none => yearText D y o.width o.lines o.spacing o.months
      | some y, some mo => DC.formatmonth D y mo o.width o.lines)
    Logged.lift (raiseOpt so.write)
    if strTruthy o.encoding then
      let b ← Logged.lift (encodeStrictL lookup (o.encoding.getD []) result)
      Logged.lift so.bufferWriteLookup
      Logged.call (.bytes b) (raiseOpt (so.writeBytes b))
    else
      Logged.call (.text result) (raiseOpt (so.writeText result))

/-- `x`, then `k` on its value, adding no event: what `Logged.lift x >>= k` is. -/
def thenL {ε α β : Type} (x : Py α) (k : α → List ε × Py β) : List ε × Py β :=
  match x with
  | .error e => ([], .error e)
  | .ok v => k v

theorem Logged.lift_bind {ε α β : Type} (x : Py α) (f : α → Logged ε β) :
    (Logged.lift x >>= f) = thenL x f := by
  cases x with
  | error e => rfl
  | ok v => rfl

theorem Logged.pure_bind {ε α β : Type} (v : α) (f : α → Logged ε β) :
    ((pure v : Logged ε α) >>= f) = f v := rfl

/-! ## The locale calendars in a sane `LC_TIME` state -/

/-- The current `LC_TIME` is a locale name that `setlocale` accepts (what `setlocale(LC_TIME, None)`
returns): a type invariant of the process state. -/
def LocaleEnv.Sane (e : LocaleEnv) : Prop := e.current ≠ "" ∧ e.supported e.current = true

/-- `locale.Error('unsupported locale setting')`. -/
def localeErr : PyExc := .named "Error" "unsupported locale setting"

theorem inLocale_ok {α : Type} (e : LocaleEnv) (t : String) (body : Names → Py α) (he : e.Sane)
    (ht : t ≠ "") (hs : e.supported t = true) : inLocale e t body = body (e.names t) := by
  obtain ⟨hc, hcs⟩ := he
  simp [inLocale, withDifferentLocale, setlocale, ht, hs, hc, hcs]

theorem inLocale_err {α : Type} (e : LocaleEnv) (t : String) (body : Names → Py α) (ht : t ≠ "")
    (hs : e.supported t = false) : inLocale e t body = .error localeErr := by
  simp [inLocale, withDifferentLocale, setlocale, ht, hs, localeErr]

theorem locHtmlCal_ok (e : LocaleEnv) (t : String) (A : HtmlAttrs) (cal : Calendar)
    (lookup : Str → Py (Char → Option (List Nat))) (he : e.Sane) (ht : t ≠ "") (hs : e.supported t = true) :
    locHtmlCal e t A cal lookup = htmlCal (e.names t) A cal lookup := by
  simp only [locHtmlCal, inLocale_ok e t _ he ht hs]
  rfl

theorem locDemoCal_ok (A : Py Ansi) (e : LocaleEnv) (t : String) (cal : Calendar) (hl : Highlight)
    (he : e.Sane) (ht : t ≠ "") (hs : e.supported t = true) :
    locDemoCal A e t cal hl = demoCalT A (e.names t) cal hl := by
  simp only [locDemoCal, inLocale_ok e t _ he ht hs]
  rfl

theorem iterweekdays_cons (cal : Calendar) : ∃ x rest, cal.iterweekdays = x :: rest := by
  unfold Calendar.iterweekdays rangeI
  have h : (cal.firstweekday + 7 - cal.firstweekday).toNat = 6 + 1 := by omega
  rw [h, List.range_succ_eq_map]
  exact ⟨_, _, rfl⟩

/-- With a locale that cannot be set, every page `LocaleHTMLCalendar` makes fails with `locale.Error`
at its first name, the month name of January (or of the month). -/
theorem locHtml_pages_err (e : LocaleEnv) (t : String) (A : HtmlAttrs) (cal : Calendar)
    (lookup : Str → Py (Char → Option (List Nat))) (ht : t ≠ "") (hs : e.supported t = false)
    (css enc : Option Str) :
    (∀ y, ReprOk y → HC.formatyearpage (locHtmlCal e t A cal lookup) y 3 css enc = .error localeErr) ∧
    (∀ y m, HC.formatmonthpage (locHtmlCal e t A cal lookup) y m css enc = .error localeErr) := by
  have hm : ∀ y m wy, (locHtmlCal e t A cal lookup).formatmonth y m wy = .error localeErr := by
    intro y m wy
    have h1 : (locHtmlCal e t A cal lookup).formatmonth y m wy = HC.formatmonth (locHtmlCal e t A cal lookup) y m wy := rfl
    have h2 : (locHtmlCal e t A cal lookup).formatmonthname y m wy = .error localeErr := by
      simp only [locHtmlCal, htmlCalWith]
      exact inLocale_err e t _ ht hs
    rw [h1]
    exact (htmlFormatmonthExact_proven.1 _ y m wy).1 _ h2
  refine ⟨fun y hy => ?_, fun y m => ?_⟩
  · have h1 : (locHtmlCal e t A cal lookup).formatyear y 3 = HC.formatyear (locHtmlCal e t A cal lookup) y 3 := rfl
    have h3 : ReprOk (max 3 1) := by unfold ReprOk; decide
    have h2 := (htmlFormatyearExact_proven.1 (locHtmlCal e t A cal lookup) y 3).2.2.2 h3 hy _ (hm y 1 false)
    simp only [HC.formatyearpage, h1, h2, bind, Except.bind]
  · simp only [HC.formatmonthpage, hm y m true, bind, Except.bind]

/-- With a locale that cannot be set, `_CLIDemoLocaleCalendar.formatmonth` fails with `locale.Error`
at the month name, and `formatyear` with the exception of `self._get_theme()`, its first call, or
else with `locale.Error` at the first weekday name of the header. -/
theorem locDemo_err (A : Py Ansi) (e : LocaleEnv) (t : String) (cal : Calendar) (hl : Highlight)
    (ht : t ≠ "") (hs : e.supported t = false) :
    (∀ y m w l, DC.formatmonth (locDemoCal A e t cal hl) y m w l = .error localeErr) ∧
    (∀ y w l c m, ReprOk y → DC.formatyear (locDemoCal A e t cal hl) y w l c m =
      (match A with
       | .error x => .error x
       | .ok _ => .error localeErr)) := by
  have hn : ∀ y m w wy, (locDemoCal A e t cal hl).formatmonthname y m w wy = .error localeErr := by
    intro y m w wy
    simp only [locDemoCal, demoCalWith]
    exact inLocale_err e t _ ht hs
  refine ⟨fun y m w l => ?_, fun y w l c m hy => ?_⟩
  · simp only [DC.formatmonth, hn, bind, Except.bind]
  · cases A with
    | error x =>
      have hg : (locDemoCal (.error x) e t cal hl).getTheme = .error x := rfl
      exact (demoFormatyearExact_proven.1 (locDemoCal (.error x) e t cal hl) y w l c m).1 x hg
    | ok a =>
      have hn : ∀ y m w wy, (locDemoCal (.ok a) e t cal hl).formatmonthname y m w wy = .error localeErr := by
        intro y m w wy
        simp only [locDemoCal, demoCalWith]
        exact inLocale_err e t _ ht hs
      have hg : (locDemoCal (.ok a) e t cal hl).getTheme = .ok a := rfl
      have hh : (locDemoCal (.ok a) e t cal hl).formatweekheader (max 2 w) = .error localeErr := by
        obtain ⟨x, rest, hx⟩ := iterweekdays_cons cal
        simp only [locDemoCal, demoCalWith, textCalWith, DC.formatweekheader, TC.formatweekheader, calIterweekdays,
          Gen.mapM, Gen.ofList, hx, List.mapM_cons, inLocale_err e t _ ht hs, bind, Except.bind]
      exact (demoFormatyearExact_proven.1 (locDemoCal (.ok a) e t cal hl) y w l c m).2.2.1 a hg hy _ hh

/-- `main` after parsing, with every write it makes and its outcome: `--locale` without
`--encoding` exits through `parser.error` (`SystemExit(2)`, writing argparse's usage to stderr)
before anything else. With `-t html` it first looks up `sys.stdout.buffer.write` (a `sys.stdout`
without `buffer` raises there, before any formatting), then writes once, with
`sys.stdout.buffer.write`, the bytes of `formatyearpage(year, css=..., encoding=...)` (today's year
without a year argument, also for month 0) or `formatmonthpage(year, month, ...)` for a non-zero
month, with UTF-8 when no encoding is given, on an `HTMLCalendar` whose first weekday is `-f`, or a
`LocaleHTMLCalendar` of `(locale, encoding)` with `--locale`. Otherwise a month is validated first
(`IllegalMonthError`), then it is `_CLIDemoCalendar(highlight_day=today)` (or
`_CLIDemoLocaleCalendar` of `(locale, encoding)` with `--locale`) with first weekday `-f` and the
theme `_get_theme()`: `formatmonth(year, month, w, l)` for a month, `formatyear(year or today's
year, w, l, c=-s, m=-m)` without one, an OverflowError if the width of its first line is no `Py_ssize_t`; then `sys.stdout.write` is looked up, and the text is written
once with it, or, with `--encoding`, encoded strictly, `sys.stdout.buffer.write` looked up, and the
bytes written once with that. Each lookup's or write's exception is the outcome; otherwise `main`
returns `None` (it has no `return`). Nothing else is written.

`--locale L --encoding E` makes the names those of the locale `locName L E`: when `LC_TIME` can be
set to it, `main` does exactly what it does without `--locale` with `LC_TIME` already set to that
locale; when it cannot, the outcome is `locale.Error` with nothing written (for a valid month and a
year below the 4300-digit limit), after the `sys.stdout.buffer.write` lookup for `-t html` and the
`_get_theme()` call of `formatyear`. -/
theorem yearText_err (A : Py Ansi) (e : LocaleEnv) (t : String) (cal : Calendar) (hl : Highlight) (ht : t ≠ "") (hs : e.supported t = false) (y w l c m : Int) (hy : ReprOk y) :
    yearText (locDemoCal A e t cal hl) y w l c m = (match A with | .error x => .error x | .ok _ => .error (if YearWide w c m then tooWide else localeErr)) := by
  unfold yearText
  split
  · obtain ⟨s, h, _⟩ := reprInt_ok y hy
    rw [h]
    cases A <;> rfl
  · rw [(locDemo_err A e t cal hl ht hs).2 _ _ _ _ _ hy]

def MainExact : Prop :=
  ∀ (F : Type) (cenv : ColorEnv F) (sys : SysFiles F) (so : StdoutOps) (e : LocaleEnv)
    (locName : Str → Str → String) (lookup : Str → Py (Char → Option (List Nat))) (today : Date) (o : Options),
    let cal : Calendar := ⟨o.firstWeekday⟩
    let loc := locName (o.locale.getD []) (o.encoding.getD [])
    let H := if strTruthy o.locale then locHtmlCal e loc htmlDefaults cal lookup
      else htmlCal (e.names e.current) htmlDefaults cal lookup
    let D := if strTruthy o.locale then locDemoCal (DC.getTheme cenv sys) e loc cal (some today)
      else demoCalT (DC.getTheme cenv sys) (e.names e.current) cal (some today)
    let enc := o.encoding.getD (lit "utf-8")
    let run := mainBody cenv sys so e locName lookup today
    let writePage := fun (page : Py (List Nat)) => thenL so.bufferWriteLookup (fun _ =>
      thenL page (fun b => ([MainOut.bytes b], raiseOpt (so.writeBytes b))))
    (strTruthy o.locale = true → strTruthy o.encoding = false → run o = ([], .error parserError)) ∧
    (¬(strTruthy o.locale = true ∧ strTruthy o.encoding = false) → o.type = lit "html" →
      (o.year = none → run o = writePage (HC.formatyearpage H today.1 3 (some o.css) (some enc))) ∧
      (∀ y mo, o.year = some y → o.month = some mo → mo ≠ 0 → run o =
        writePage (HC.formatmonthpage H y mo (some o.css) (some enc))) ∧
      (∀ y, o.year = some y → (o.month = none ∨ o.month = some 0) → run o =
        writePage (HC.formatyearpage H y 3 (some o.css) (some enc)))) ∧
    (¬(strTruthy o.locale = true ∧ strTruthy o.encoding = false) → o.type ≠ lit "html" →
      (∀ mo, o.month = some mo → ¬(1 ≤ mo ∧ mo ≤ 12) → run o = ([], .error (illegalMonth mo))) ∧
      ((∀ mo, o.month = some mo → 1 ≤ mo ∧ mo ≤ 12) →
        run o = thenL (match o.year, o.month with
            | none, some _ => yearText D today.1 o.width o.lines 6 3
            | none, none => yearText D today.1 o.width o.lines o.spacing o.months
            | some y, none => yearText D y o.width o.lines o.spacing o.months
            | some y, some mo => DC.formatmonth D y mo o.width o.lines) (fun s =>
          thenL (raiseOpt so.write) (fun _ =>
            if strTruthy o.encoding then
              thenL (encodeStrictL lookup (o.encoding.getD []) s) (fun b =>
                thenL so.bufferWriteLookup (fun _ => ([MainOut.bytes b], raiseOpt (so.writeBytes b))))
            else ([MainOut.text s], raiseOpt (so.writeText s)))))) ∧
    (∀ L E, o.locale = some L → o.encoding = some E → L ≠ [] → E ≠ [] → e.Sane → locName L E ≠ "" →
      (e.supported (locName L E) = true →
        run o = mainBody cenv sys so { e with current := locName L E } locName lookup today { o with locale := none }) ∧
      (e.supported (locName L E) = false → ReprOk (o.year.getD today.1) →
        (o.type = lit "html" → run o = thenL so.bufferWriteLookup (fun _ => ([], .error localeErr))) ∧
        (o.type ≠ lit "html" → (∀ mo, o.month = some mo → 1 ≤ mo ∧ mo ≤ 12) →
          run o = (match o.year, o.month with
            | some _, some _ => ([], .error localeErr)
            | none, some _ => thenL (DC.getTheme cenv sys) (fun _ => ([], .error (if YearWide o.width 6 3 then tooWide else localeErr)))
            | _, none => thenL (DC.getTheme cenv sys) (fun _ => ([], .error (if YearWide o.width o.spacing o.months then tooWide else localeErr))))))) ∧
    -- the year page: an OverflowError if its first line is too wide for `str.center`, either way, else the text of `formatyear`
    (∀ y w l c m, (¬YearWide w c m → yearText D y w l c m = DC.formatyear D y w l c m) ∧
      (YearWide w c m → (∀ x, DC.getTheme cenv sys = .error x → yearText D y w l c m = .error x) ∧
        (∀ t, DC.getTheme cenv sys = .ok t → (ReprOk y → yearText D y w l c m = .error tooWide) ∧ (¬ReprOk y → yearText D y w l c m = .error (.valueError Fractions.limitToStrMsg)))))

theorem strTruthy_some (L : Str) (h : L ≠ []) : strTruthy (some L) = true := by
  cases L with
  | nil => exact absurd rfl h
  | cons _ _ => rfl

theorem mainExact_proven : MainExact := by
  intro F cenv sys so e locName lookup today o
  simp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h1 h2
    simp only [mainBody, h1, h2, Bool.not_false, Bool.and_self, ite_true, Logged.lift_bind]
    rfl
  · intro hne hh
    have hg : (strTruthy o.locale && !strTruthy o.encoding) = false := by
      cases h1 : strTruthy o.locale <;> cases h2 : strTruthy o.encoding <;> simp_all
    refine ⟨?_, ?_, ?_⟩
    · intro hy
      simp only [mainBody, hg, hh, hy, Bool.false_eq_true, ite_false, ite_true, Calendar.setfirstweekday,
        Logged.pure_bind, Logged.lift_bind]
      rfl
    · intro y mo hy hm h0
      simp only [mainBody, hg, hh, hy, hm, Bool.false_eq_true, ite_false, ite_true, Calendar.setfirstweekday,
        bne_iff_ne, ne_eq, h0, not_false_eq_true, Logged.pure_bind, Logged.lift_bind]
      rfl
    · intro y hy hm
      rcases hm with hm | hm
      · simp only [mainBody, hg, hh, hy, hm, Bool.false_eq_true, ite_false, ite_true, Calendar.setfirstweekday,
          Logged.pure_bind, Logged.lift_bind]
        rfl
      · simp only [mainBody, hg, hh, hy, hm, Bool.false_eq_true, ite_false, ite_true, Calendar.setfirstweekday,
          bne_self_eq_false, Logged.pure_bind, Logged.lift_bind]
        rfl
  · intro hne hh
    have hg : (strTruthy o.locale && !strTruthy o.encoding) = false := by
      cases h1 : strTruthy o.locale <;> cases h2 : strTruthy o.encoding <;> simp_all
    refine ⟨?_, ?_⟩
    · intro mo hm hbad
      simp only [mainBody, hg, hh, hm, Bool.false_eq_true, ite_false, Calendar.setfirstweekday,
        Logged.pure_bind, Logged.lift_bind, validateMonth_err mo hbad]
      rfl
    · intro hv
      cases hm : o.month with
      | none =>
        simp only [mainBody, hg, hh, hm, Bool.false_eq_true, ite_false, Calendar.setfirstweekday,
          Logged.pure_bind, Logged.lift_bind]
        cases o.year <;> rfl
      | some mo =>
        have hv' := validateMonth_ok mo (hv mo hm)
        simp only [mainBody, hg, hh, hm, hv', Bool.false_eq_true, ite_false, Calendar.setfirstweekday,
          Logged.pure_bind, Logged.lift_bind, thenL]
        cases o.year <;> rfl
  · intro L E hL hE hL0 hE0 he hn
    have tL : strTruthy (some L) = true := strTruthy_some L hL0
    have tE : strTruthy (some E) = true := strTruthy_some E hE0
    have t0 : strTruthy none = false := rfl
    refine ⟨fun hs => ?_, fun hs hy => ⟨fun hh => ?_, fun hh hv => ?_⟩⟩
    · have hH := locHtmlCal_ok e (locName L E) htmlDefaults ⟨o.firstWeekday⟩ lookup he hn hs
      have hD := locDemoCal_ok (DC.getTheme cenv sys) e (locName L E) ⟨o.firstWeekday⟩ (some today) he hn hs
      simp only [mainBody, hL, hE, tL, tE, t0, Option.getD_some, Bool.not_true, Bool.and_false, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte, Calendar.setfirstweekday, hH, hD]
    · obtain ⟨h1, h2⟩ := locHtml_pages_err e (locName L E) htmlDefaults ⟨o.firstWeekday⟩ lookup hn hs (some o.css)
        (some E)
      cases hy' : o.year with
      | none =>
        simp only [hy', Option.getD_none, Option.getD_some] at hy
        simp only [mainBody, hL, hE, tL, tE, hh, hy', Option.getD_some, Bool.not_true, Bool.and_false,
          Bool.false_eq_true, ↓reduceIte, Calendar.setfirstweekday, h1 today.1 hy, Logged.pure_bind, Logged.lift_bind]
        cases so.bufferWriteLookup <;> rfl
      | some y =>
        simp only [hy', Option.getD_none, Option.getD_some] at hy
        cases hm : o.month with
        | none =>
          simp only [mainBody, hL, hE, tL, tE, hh, hy', hm, Option.getD_some, Bool.not_true, Bool.and_false,
            Bool.false_eq_true, ↓reduceIte, Calendar.setfirstweekday, h1 y hy, Logged.pure_bind, Logged.lift_bind]
          cases so.bufferWriteLookup <;> rfl
        | some mo =>
          by_cases h0 : mo = 0
          · subst h0
            simp only [mainBody, hL, hE, tL, tE, hh, hy', hm, Option.getD_some, Bool.not_true, Bool.and_false,
              Bool.false_eq_true, ↓reduceIte, Calendar.setfirstweekday, bne_self_eq_false, h1 y hy,
              Logged.pure_bind, Logged.lift_bind]
            cases so.bufferWriteLookup <;> rfl
          · simp only [mainBody, hL, hE, tL, tE, hh, hy', hm, Option.getD_some, Bool.not_true, Bool.and_false,
              Bool.false_eq_true, ↓reduceIte, Calendar.setfirstweekday, bne_iff_ne, ne_eq, h0,
              not_false_eq_true, h2 y mo, Logged.pure_bind, Logged.lift_bind]
            cases so.bufferWriteLookup <;> rfl
    · obtain ⟨h1, h2⟩ := locDemo_err (DC.getTheme cenv sys) e (locName L E) ⟨o.firstWeekday⟩ (some today) hn hs
      have h2 := yearText_err (DC.getTheme cenv sys) e (locName L E) ⟨o.firstWeekday⟩ (some today) hn hs
      cases hm : o.month with
      | none =>
        cases hy' : o.year with
        | none =>
          simp only [hy', Option.getD_none, Option.getD_some] at hy
          simp only [mainBody, hL, hE, tL, tE, hh, hy', hm, Option.getD_some, Bool.not_true, Bool.and_false,
            Bool.false_eq_true, ↓reduceIte, Calendar.setfirstweekday, h2 _ _ _ _ _ hy, Logged.pure_bind,
            Logged.lift_bind]
          cases DC.getTheme cenv sys <;> rfl
        | some y =>
          simp only [hy', Option.getD_none, Option.getD_some] at hy
          simp only [mainBody, hL, hE, tL, tE, hh, hy', hm, Option.getD_some, Bool.not_true, Bool.and_false,
            Bool.false_eq_true, ↓reduceIte, Calendar.setfirstweekday, h2 _ _ _ _ _ hy, Logged.pure_bind,
            Logged.lift_bind]
          cases DC.getTheme cenv sys <;> rfl
      | some mo =>
        have hv' := validateMonth_ok mo (hv mo hm)
        cases hy' : o.year with
        | none =>
          simp only [hy', Option.getD_none, Option.getD_some] at hy
          simp only [mainBody, hL, hE, tL, tE, hh, hy', hm, hv', Option.getD_some, Bool.not_true, Bool.and_false,
            Bool.false_eq_true, ↓reduceIte, Calendar.setfirstweekday, h2 _ _ _ _ _ hy, Logged.pure_bind,
            Logged.lift_bind, thenL]
          cases DC.getTheme cenv sys <;> rfl
        | some y =>
          simp only [mainBody, hL, hE, tL, tE, hh, hy', hm, hv', Option.getD_some, Bool.not_true, Bool.and_false,
            Bool.false_eq_true, ↓reduceIte, Calendar.setfirstweekday, h1, Logged.pure_bind, Logged.lift_bind, thenL]
          rfl
  · intro y w l c m
    refine ⟨fun h => if_neg h, fun h => ?_⟩
    have hg : ∀ x, DC.getTheme cenv sys = x → (if strTruthy o.locale = true then locDemoCal (DC.getTheme cenv sys) e (locName (o.locale.getD []) (o.encoding.getD [])) ⟨o.firstWeekday⟩ (some today)
      else demoCalT (DC.getTheme cenv sys) (e.names e.current) ⟨o.firstWeekday⟩ (some today)).getTheme = x := by
      intro x hx; split <;> exact hx
    unfold yearText; rw [if_pos h]
    refine ⟨fun x hx => by rw [hg _ hx]; rfl, fun t ht => ⟨fun hy => ?_, fun hy => ?_⟩⟩
    · obtain ⟨s, h, _⟩ := reprInt_ok y hy
      rw [hg _ ht, h]; rfl
    · rw [hg _ ht, reprInt_err y hy]; rfl

end PyLean.CoreLibs.CalStat
