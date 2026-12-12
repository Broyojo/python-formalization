import PyLean.CoreLibs.CalStat.CalDemoProps

/-!
`calendar.main` (Lib/calendar.py:879-993) after `parser.parse_args(args)` (:943). `argparse` is
another module: `o : Options` is the namespace it returns, whose defaults are those the parser
declares at :884-941 (the difftest drives the real parser). The calendars are the classes of this
model: `_CLIDemoCalendar(highlight_day=today)` with theme `A`, `HTMLCalendar()` with the class
attributes of Lib/calendar.py:474-493, and for `--locale` their locale subclasses, whose names are
the table `N` of that locale (`different_locale` restores `LC_TIME` after each name; a locale that
cannot be set is out of scope here, see `LocaleCalendarMethods`). `lookup` is the codec registry.
-/

namespace PyLean.CoreLibs.CalStat

open PyLean PyLean.Datetime

/-- `result.encode(encoding)` with the `strict` handler: `UnicodeEncodeError` at the first
character the codec cannot encode. -/
def encodeStrictL (lookup : Str → Py (Char → Option (List Nat))) (encoding s : Str) : Py (List Nat) := do
  let f ← lookup encoding
  match s.find? (fun ch => (f ch).isNone) with
  | some _ => .error (.named "UnicodeEncodeError" "~unencodable")
  | none => return xmlEncode f s

/-- `main` from Lib/calendar.py:945 on, given the parsed options `o` and `today = date.today()`. -/
def mainBody (A : Ansi) (N : Names) (lookup : Str → Py (Char → Option (List Nat))) (today : Date) (o : Options) :
    Py MainOut := do
  if strTruthy o.locale && !strTruthy o.encoding then throw parserError
  let cal : Calendar := (Calendar.mk 0).setfirstweekday o.firstWeekday
  if o.type = lit "html" then
    let H := htmlCal N htmlDefaults cal lookup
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
    let D := demoCal A N cal (some today)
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

/-- `main` after parsing: `--locale` without `--encoding` exits through `parser.error` (status 2)
before anything else. With `-t html` it writes the bytes of `formatyearpage(year, css=..., encoding=...)`
(today's year without a year argument, also for month 0) or `formatmonthpage(year, month, ...)`
for a non-zero month, with UTF-8 when no encoding is given, on an `HTMLCalendar` whose first
weekday is `-f`. Otherwise a month is validated first (`IllegalMonthError`), then it is
`_CLIDemoCalendar(highlight_day=today)` with first weekday `-f`: `formatmonth(year, month, w, l)`
for a month, `formatyear(year or today's year, w, l, c=-s, m=-m)` without one; the text is written
as is, or encoded strictly when `--encoding` is given. -/
def MainExact : Prop :=
  ∀ (A : Ansi) (N : Names) (lookup : Str → Py (Char → Option (List Nat))) (today : Date) (o : Options),
    let cal : Calendar := ⟨o.firstWeekday⟩
    let H := htmlCal N htmlDefaults cal lookup
    let D := demoCal A N cal (some today)
    let enc := o.encoding.getD (lit "utf-8")
    (strTruthy o.locale = true → strTruthy o.encoding = false → mainBody A N lookup today o = .error parserError) ∧
    (¬(strTruthy o.locale = true ∧ strTruthy o.encoding = false) → o.type = lit "html" →
      (o.year = none → mainBody A N lookup today o =
        (HC.formatyearpage H today.1 3 (some o.css) (some enc)).map .bytes) ∧
      (∀ y mo, o.year = some y → o.month = some mo → mo ≠ 0 → mainBody A N lookup today o =
        (HC.formatmonthpage H y mo (some o.css) (some enc)).map .bytes) ∧
      (∀ y, o.year = some y → (o.month = none ∨ o.month = some 0) → mainBody A N lookup today o =
        (HC.formatyearpage H y 3 (some o.css) (some enc)).map .bytes)) ∧
    (¬(strTruthy o.locale = true ∧ strTruthy o.encoding = false) → o.type ≠ lit "html" →
      (∀ mo, o.month = some mo → ¬(1 ≤ mo ∧ mo ≤ 12) → mainBody A N lookup today o = .error (illegalMonth mo)) ∧
      (∀ r, (match o.year, o.month with
          | none, some _ => DC.formatyear D today.1 o.width o.lines 6 3
          | none, none => DC.formatyear D today.1 o.width o.lines o.spacing o.months
          | some y, none => DC.formatyear D y o.width o.lines o.spacing o.months
          | some y, some mo => DC.formatmonth D y mo o.width o.lines) = r →
        (∀ mo, o.month = some mo → 1 ≤ mo ∧ mo ≤ 12) →
        mainBody A N lookup today o = (do
          let s ← r
          if strTruthy o.encoding then return .bytes (← encodeStrictL lookup (o.encoding.getD []) s)
          return .text s)))

theorem mainExact_proven : MainExact := by
  intro A N lookup today o
  simp only
  refine ⟨?_, ?_, ?_⟩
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

end PyLean.CoreLibs.CalStat
