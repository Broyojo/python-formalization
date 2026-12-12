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

/-- `main` from Lib/calendar.py:945 on, given the parsed options `o` and `today = date.today()`. -/
def mainBody {F : Type} (cenv : ColorEnv F) (sys : SysFiles F) (e : LocaleEnv) (locName : Str → Str → String)
    (lookup : Str → Py (Char → Option (List Nat))) (today : Date) (o : Options) : Py MainOut := do
  if strTruthy o.locale && !strTruthy o.encoding then throw parserError
  let loc := locName (o.locale.getD []) (o.encoding.getD [])
  let cal : Calendar := (Calendar.mk 0).setfirstweekday o.firstWeekday
  if o.type = lit "html" then
    let H := if strTruthy o.locale then locHtmlCal e loc htmlDefaults cal lookup
      else htmlCal (e.names e.current) htmlDefaults cal lookup
    let encoding := o.encoding.getD (lit "utf-8")
    match o.year with
    | none => return .bytes (← HC.formatyearpage H today.1 3 (some o.css) (some encoding))
    | some y =>
      match o.month with
      | some mo =>
        if mo != 0 then return .bytes (← HC.formatmonthpage H y mo (some o.css) (some encoding))
        else return .bytes (← HC.formatyearpage H y 3 (some o.css) (some encoding))
      | none => return .bytes (← HC.formatyearpage H y 3 (some o.css) (some encoding))
  else
    let D := if strTruthy o.locale then locDemoCal (DC.getTheme cenv sys) e loc cal (some today)
      else demoCal (DC.getTheme cenv sys) (e.names e.current) cal (some today)
    match o.month with
    | some mo => validateMonth mo
    | none => pure ()
    let result ← match o.year, o.month with
      | none, some _ => DC.formatyear D today.1 o.width o.lines 6 3
      | none, none => DC.formatyear D today.1 o.width o.lines o.spacing o.months
      | some y, none => DC.formatyear D y o.width o.lines o.spacing o.months
      | some y, some mo => DC.formatmonth D y mo o.width o.lines
    if strTruthy o.encoding then return .bytes (← encodeStrictL lookup (o.encoding.getD []) result)
    return .text result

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

theorem locDemoCal_ok (A : Ansi) (e : LocaleEnv) (t : String) (cal : Calendar) (hl : Highlight)
    (he : e.Sane) (ht : t ≠ "") (hs : e.supported t = true) :
    locDemoCal A e t cal hl = demoCal A (e.names t) cal hl := by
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
at the month name and `formatyear` at the first weekday name of the header. -/
theorem locDemo_err (A : Ansi) (e : LocaleEnv) (t : String) (cal : Calendar) (hl : Highlight)
    (ht : t ≠ "") (hs : e.supported t = false) :
    (∀ y m w l, DC.formatmonth (locDemoCal A e t cal hl) y m w l = .error localeErr) ∧
    (∀ y w l c m, ReprOk y → DC.formatyear (locDemoCal A e t cal hl) y w l c m = .error localeErr) := by
  have hn : ∀ y m w wy, (locDemoCal A e t cal hl).formatmonthname y m w wy = .error localeErr := by
    intro y m w wy
    simp only [locDemoCal, demoCalWith]
    exact inLocale_err e t _ ht hs
  refine ⟨fun y m w l => ?_, fun y w l c m hy => ?_⟩
  · simp only [DC.formatmonth, hn, bind, Except.bind]
  · have hh : (locDemoCal A e t cal hl).formatweekheader (max 2 w) = .error localeErr := by
      obtain ⟨x, rest, hx⟩ := iterweekdays_cons cal
      simp only [locDemoCal, demoCalWith, textCalWith, DC.formatweekheader, TC.formatweekheader, calIterweekdays,
        Gen.mapM, Gen.ofList, hx, List.mapM_cons, inLocale_err e t _ ht hs, bind, Except.bind]
    exact (demoFormatyearExact_proven.1 (locDemoCal A e t cal hl) y w l c m).2.2.1 A rfl hy _ hh

/-- `main` after parsing: `--locale` without `--encoding` exits through `parser.error` (status 2)
before anything else. With `-t html` it writes the bytes of `formatyearpage(year, css=..., encoding=...)`
(today's year without a year argument, also for month 0) or `formatmonthpage(year, month, ...)`
for a non-zero month, with UTF-8 when no encoding is given, on an `HTMLCalendar` whose first
weekday is `-f`, or a `LocaleHTMLCalendar` of `(locale, encoding)` with `--locale`. Otherwise a
month is validated first (`IllegalMonthError`), then it is `_CLIDemoCalendar(highlight_day=today)`
(or `_CLIDemoLocaleCalendar` of `(locale, encoding)` with `--locale`) with first weekday `-f` and
the theme `_get_theme()`: `formatmonth(year, month, w, l)` for a month, `formatyear(year or today's
year, w, l, c=-s, m=-m)` without one; the text is written as is, or encoded strictly when
`--encoding` is given.

`--locale L --encoding E` makes the names those of the locale `locName L E`: when `LC_TIME` can be
set to it, `main` writes exactly what it writes without `--locale` with `LC_TIME` already set to
that locale; when it cannot, the output is `locale.Error` (for a valid month and a year below the
4300-digit limit). -/
def MainExact : Prop :=
  ∀ (F : Type) (cenv : ColorEnv F) (sys : SysFiles F) (e : LocaleEnv) (locName : Str → Str → String)
    (lookup : Str → Py (Char → Option (List Nat))) (today : Date) (o : Options),
    let cal : Calendar := ⟨o.firstWeekday⟩
    let loc := locName (o.locale.getD []) (o.encoding.getD [])
    let H := if strTruthy o.locale then locHtmlCal e loc htmlDefaults cal lookup
      else htmlCal (e.names e.current) htmlDefaults cal lookup
    let D := if strTruthy o.locale then locDemoCal (DC.getTheme cenv sys) e loc cal (some today)
      else demoCal (DC.getTheme cenv sys) (e.names e.current) cal (some today)
    let enc := o.encoding.getD (lit "utf-8")
    let run := mainBody cenv sys e locName lookup today
    (strTruthy o.locale = true → strTruthy o.encoding = false → run o = .error parserError) ∧
    (¬(strTruthy o.locale = true ∧ strTruthy o.encoding = false) → o.type = lit "html" →
      (o.year = none → run o = (HC.formatyearpage H today.1 3 (some o.css) (some enc)).map .bytes) ∧
      (∀ y mo, o.year = some y → o.month = some mo → mo ≠ 0 → run o =
        (HC.formatmonthpage H y mo (some o.css) (some enc)).map .bytes) ∧
      (∀ y, o.year = some y → (o.month = none ∨ o.month = some 0) → run o =
        (HC.formatyearpage H y 3 (some o.css) (some enc)).map .bytes)) ∧
    (¬(strTruthy o.locale = true ∧ strTruthy o.encoding = false) → o.type ≠ lit "html" →
      (∀ mo, o.month = some mo → ¬(1 ≤ mo ∧ mo ≤ 12) → run o = .error (illegalMonth mo)) ∧
      (∀ r, (match o.year, o.month with
          | none, some _ => DC.formatyear D today.1 o.width o.lines 6 3
          | none, none => DC.formatyear D today.1 o.width o.lines o.spacing o.months
          | some y, none => DC.formatyear D y o.width o.lines o.spacing o.months
          | some y, some mo => DC.formatmonth D y mo o.width o.lines) = r →
        (∀ mo, o.month = some mo → 1 ≤ mo ∧ mo ≤ 12) →
        run o = (do
          let s ← r
          if strTruthy o.encoding then return .bytes (← encodeStrictL lookup (o.encoding.getD []) s)
          return .text s))) ∧
    (∀ L E, o.locale = some L → o.encoding = some E → L ≠ [] → E ≠ [] → e.Sane → locName L E ≠ "" →
      (e.supported (locName L E) = true →
        run o = mainBody cenv sys { e with current := locName L E } locName lookup today { o with locale := none }) ∧
      (e.supported (locName L E) = false → ReprOk (o.year.getD today.1) →
        (o.type = lit "html" → run o = .error localeErr) ∧
        (o.type ≠ lit "html" → (∀ mo, o.month = some mo → 1 ≤ mo ∧ mo ≤ 12) → run o = .error localeErr)))

theorem strTruthy_some (L : Str) (h : L ≠ []) : strTruthy (some L) = true := by
  cases L with
  | nil => exact absurd rfl h
  | cons _ _ => rfl

theorem mainExact_proven : MainExact := by
  intro F cenv sys e locName lookup today o
  simp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h1 h2
    simp [mainBody, h1, h2, throw, throwThe, MonadExceptOf.throw]
    rfl
  · intro hne hh
    have hg : (strTruthy o.locale && !strTruthy o.encoding) = false := by
      cases h1 : strTruthy o.locale <;> cases h2 : strTruthy o.encoding <;> simp_all
    refine ⟨?_, ?_, ?_⟩
    · intro hy
      simp only [mainBody, hg, hh, hy, Bool.false_eq_true, ite_false, ite_true, Calendar.setfirstweekday]
      cases HC.formatyearpage _ today.1 3 (some o.css) (some (o.encoding.getD (lit "utf-8"))) <;> rfl
    · intro y mo hy hm h0
      simp only [mainBody, hg, hh, hy, hm, Bool.false_eq_true, ite_false, ite_true, Calendar.setfirstweekday,
        bne_iff_ne, ne_eq, h0, not_false_eq_true]
      cases HC.formatmonthpage _ y mo (some o.css) (some (o.encoding.getD (lit "utf-8"))) <;> rfl
    · intro y hy hm
      rcases hm with hm | hm
      · simp only [mainBody, hg, hh, hy, hm, Bool.false_eq_true, ite_false, ite_true, Calendar.setfirstweekday]
        cases HC.formatyearpage _ y 3 (some o.css) (some (o.encoding.getD (lit "utf-8"))) <;> rfl
      · simp only [mainBody, hg, hh, hy, hm, Bool.false_eq_true, ite_false, ite_true, Calendar.setfirstweekday,
          bne_self_eq_false]
        cases HC.formatyearpage _ y 3 (some o.css) (some (o.encoding.getD (lit "utf-8"))) <;> rfl
  · intro hne hh
    have hg : (strTruthy o.locale && !strTruthy o.encoding) = false := by
      cases h1 : strTruthy o.locale <;> cases h2 : strTruthy o.encoding <;> simp_all
    refine ⟨?_, ?_⟩
    · intro mo hm hbad
      simp [mainBody, hg, hh, hm, validateMonth_err mo hbad, bind, Except.bind]
    · intro r hr hv
      cases hm : o.month with
      | none =>
        simp only [hm] at hr
        simp only [mainBody, hg, hh, hm, Bool.false_eq_true, ite_false, Calendar.setfirstweekday, bind, Except.bind,
          pure, Except.pure]
        rw [← hr]
        cases o.year <;> rfl
      | some mo =>
        simp only [hm] at hr
        have hv' := validateMonth_ok mo (hv mo hm)
        simp only [mainBody, hg, hh, hm, hv', Bool.false_eq_true, ite_false, Calendar.setfirstweekday, bind,
          Except.bind, pure, Except.pure]
        rw [← hr]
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
          Bool.false_eq_true, ↓reduceIte, Calendar.setfirstweekday, h1 today.1 hy, bind, Except.bind]
      | some y =>
        simp only [hy', Option.getD_none, Option.getD_some] at hy
        cases hm : o.month with
        | none =>
          simp only [mainBody, hL, hE, tL, tE, hh, hy', hm, Option.getD_some, Bool.not_true, Bool.and_false,
            Bool.false_eq_true, ↓reduceIte, Calendar.setfirstweekday, h1 y hy, bind, Except.bind]
        | some mo =>
          by_cases h0 : mo = 0
          · subst h0
            simp only [mainBody, hL, hE, tL, tE, hh, hy', hm, Option.getD_some, Bool.not_true, Bool.and_false,
              Bool.false_eq_true, ↓reduceIte, Calendar.setfirstweekday, bne_self_eq_false, h1 y hy, bind, Except.bind]
          · simp only [mainBody, hL, hE, tL, tE, hh, hy', hm, Option.getD_some, Bool.not_true, Bool.and_false,
              Bool.false_eq_true, ↓reduceIte, Calendar.setfirstweekday, bne_iff_ne, ne_eq, h0,
              not_false_eq_true, h2 y mo, bind, Except.bind]
    · obtain ⟨h1, h2⟩ := locDemo_err (DC.getTheme cenv sys) e (locName L E) ⟨o.firstWeekday⟩ (some today) hn hs
      cases hm : o.month with
      | none =>
        cases hy' : o.year with
        | none =>
          simp only [hy', Option.getD_none, Option.getD_some] at hy
          simp only [mainBody, hL, hE, tL, tE, hh, hy', hm, Option.getD_some, Bool.not_true, Bool.and_false,
            Bool.false_eq_true, ↓reduceIte, Calendar.setfirstweekday, h2 _ _ _ _ _ hy, bind, Except.bind, pure,
            Except.pure]
        | some y =>
          simp only [hy', Option.getD_none, Option.getD_some] at hy
          simp only [mainBody, hL, hE, tL, tE, hh, hy', hm, Option.getD_some, Bool.not_true, Bool.and_false,
            Bool.false_eq_true, ↓reduceIte, Calendar.setfirstweekday, h2 _ _ _ _ _ hy, bind, Except.bind, pure,
            Except.pure]
      | some mo =>
        have hv' := validateMonth_ok mo (hv mo hm)
        cases hy' : o.year with
        | none =>
          simp only [hy', Option.getD_none, Option.getD_some] at hy
          simp only [mainBody, hL, hE, tL, tE, hh, hy', hm, hv', Option.getD_some, Bool.not_true, Bool.and_false,
            Bool.false_eq_true, ↓reduceIte, Calendar.setfirstweekday, h2 _ _ _ _ _ hy, bind, Except.bind, pure,
            Except.pure]
        | some y =>
          simp only [mainBody, hL, hE, tL, tE, hh, hy', hm, hv', Option.getD_some, Bool.not_true, Bool.and_false,
            Bool.false_eq_true, ↓reduceIte, Calendar.setfirstweekday, h1, bind, Except.bind, pure, Except.pure]

end PyLean.CoreLibs.CalStat
