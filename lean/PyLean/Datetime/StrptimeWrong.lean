import PyLean.Datetime.StrptimeSpec
import PyLean.Datetime.StrptimeCoreSpec
import PyLean.Datetime.StrptimeTape

/-!
Wrong functions, each refuted by one run next to the mirror: the `_unique` theorems of `StrptimeSpec.lean`, `StrptimePatSpec.lean`
and `StrptimeCoreSpec.lean` say that a function that satisfies the statement is the mirror. The worlds are those of
`StrptimeTape.lean`.
-/

namespace PyLean.Datetime.StrpWrong

open PyLean PyLean.CoreLibs.Functools.Eff StrpTape

/-! ### `TimeRE.__seqToRE` -/

/-- Always the empty text. -/
def seqW1 (_ : List String) (_ : String) (_ : Option String) : String := ""
/-- The values in the order they came. -/
def seqW2 (xs : List String) (d : String) (alt : Option String) : String :=
  if xs.all (· == "") then "" else
    "(?P<" ++ d ++ ">" ++ "|".intercalate (xs.map reEscape) ++ (match alt with | none => "" | some a => "|" ++ a) ++ ")"
/-- `altregex` escaped like a value. -/
def seqW3 (xs : List String) (d : String) (alt : Option String) : String := seqToRE xs d (alt.map reEscape)
/-- `altregex` dropped. -/
def seqW4 (xs : List String) (d : String) (_ : Option String) : String := seqToRE xs d none
/-- Values of one length in the reverse order. -/
def seqW5 (xs : List String) (d : String) (alt : Option String) : String := seqToRE xs.reverse d alt

theorem seqW1_refuted : ¬SeqToREIs seqW1 := fun h => absurd (seqToRE_unique h ["a"] "d" none) (by decide +kernel)
theorem seqW2_refuted : ¬SeqToREIs seqW2 := fun h => absurd (seqToRE_unique h ["a", "ab"] "d" none) (by decide +kernel)
theorem seqW3_refuted : ¬SeqToREIs seqW3 := fun h => absurd (seqToRE_unique h ["a"] "d" (some "[0-9]")) (by decide +kernel)
theorem seqW4_refuted : ¬SeqToREIs seqW4 := fun h => absurd (seqToRE_unique h ["a"] "d" (some "[0-9]")) (by decide +kernel)
theorem seqW5_refuted : ¬SeqToREIs seqW5 := fun h => absurd (seqToRE_unique h ["a", "b"] "d" none) (by decide +kernel)

/-! ### `_calc_julian_from_U_or_W` -/

/-- One week late, which keeps the weekday. -/
def julW1 (y w d : Int) (mon : Bool) : Py Int := calcJulianFromUorW y (w + 1) d mon
/-- Week 0 taken as week 1. -/
def julW2 (y w d : Int) (mon : Bool) : Py Int := calcJulianFromUorW y (if w = 0 then 1 else w) d mon
/-- Always an exception. -/
def julW3 (_ _ _ : Int) (_ : Bool) : Py Int := .error (.valueError "")
/-- Weeks that always start on Monday. -/
def julW4 (y w d : Int) (_ : Bool) : Py Int := calcJulianFromUorW y w d true

theorem julW1_refuted : ¬JulianIs julW1 := fun h => absurd (calcJulian_unique h 2024 5 0 true) (by decide +kernel)
theorem julW2_refuted : ¬JulianIs julW2 := fun h => absurd (calcJulian_unique h 2023 0 0 true) (by decide +kernel)
theorem julW3_refuted : ¬JulianIs julW3 := fun h => absurd (calcJulian_unique h 2024 5 0 true) (by decide +kernel)
theorem julW4_refuted : ¬JulianIs julW4 := fun h => absurd (calcJulian_unique h 2024 5 0 false) (by decide +kernel)

/-! ### `_parse_tz` -/

/-- The name dropped. -/
def tzW1 (_ : Option String) (g u : Int) : Py Tz := parseTz none g u
/-- The microseconds dropped. -/
def tzW2 (n : Option String) (g _ : Int) : Py Tz := parseTz n g 0
/-- The sign dropped. -/
def tzW3 (n : Option String) (g u : Int) : Py Tz := parseTz n g.natAbs u.natAbs
/-- An empty name kept as a name. -/
def tzW4 (n : Option String) (g u : Int) : Py Tz :=
  if n = some "" ∧ g = 0 ∧ u = 0 then .ok ⟨1, .timezone ⟨0, 0, 0⟩ (some "")⟩ else parseTz n g u
/-- An offset of a day or more gives `timezone.utc`. -/
def tzW5 (n : Option String) (g u : Int) : Py Tz := match parseTz n g u with
  | .error _ => .ok tzUTC
  | r => r

/-- What is seen of a `tzinfo`. -/
def tzSeen (r : Py Tz) : List Int × List String := match r with
  | .ok ⟨i, .timezone d n⟩ => ([i, d.days, d.seconds, d.us], n.toList)
  | .ok _ => ([1], [])
  | .error _ => ([], [])

theorem tzW1_refuted : ¬ParseTzIs tzW1 := fun h =>
  absurd (congrArg tzSeen (parseTz_unique h (some "CET") 3600 0)) (by decide +kernel)
theorem tzW2_refuted : ¬ParseTzIs tzW2 := fun h => absurd (congrArg tzSeen (parseTz_unique h none 3600 5)) (by decide +kernel)
theorem tzW3_refuted : ¬ParseTzIs tzW3 := fun h => absurd (congrArg tzSeen (parseTz_unique h none (-3600) 0)) (by decide +kernel)
theorem tzW4_refuted : ¬ParseTzIs tzW4 := fun h => absurd (congrArg tzSeen (parseTz_unique h (some "") 0 0)) (by decide +kernel)
theorem tzW5_refuted : ¬ParseTzIs tzW5 := fun h => absurd (congrArg tzSeen (parseTz_unique h none 86400 0)) (by decide +kernel)

/-! ### A small locale -/

/-- A locale with short lists of names. -/
def small : LocaleObj where
  lang := (some "en_US", some "UTF-8")
  tzname := ("CET", "CEST")
  daylight := 1
  v := { fWeekday := ["monday", "tuesday"], aWeekday := ["mon", "tue"], fMonth := ["", "january", "february"], aMonth := ["", "jan", "feb"],
         amPm := ["am", "pm"], timezone := [["utc", "gmt", "cet"], ["cest"]], lcDateTime := "%x %X", lcDate := "%m/%d/%y",
         lcTime := "%H:%M:%S", lcTimeAmpm := "%I:%M:%S %p", altDigits := none, ambiguousTz := false }

/-- The same with a format that has an unknown directive. -/
def badLocale : LocaleObj := { small with v := { small.v with lcDate := "%Q" } }

/-- The same with another language. -/
def turkish : LocaleObj := { small with lang := (some "tr_TR", none) }

def oks (l : List Val) : List Answer := l.map fun v => ⟨.ok v, none⟩
def boom (e : PyExc) : Answer := ⟨.error e, none⟩
def tape (l : List Answer) : Tape := ⟨l, (("CET", "CEST"), 1), []⟩

def outcome {α β : Type} (f : α → β) (r : Py α) : Py β := match r with
  | .ok a => .ok (f a)
  | .error e => .error e

/-! ### `TimeRE.__init__` -/

section
variable {σ Rx : Type}

def initSeen (r : Py TimeREObj × Tape) : Py (Option String × List (Option String)) × List String :=
  (outcome (fun t => (t.locale.lang.1, ["a", "B", "x", "Q", "d"].map t.map)) r.1, r.2.log)

/-- An argument is used even when it is false. -/
def initW1 (w : SWorld σ Rx) (a : EM σ Bool × LocaleObj) : EM σ TimeREObj := timeREInit w (pure true, a.2)
/-- The full names of the weekdays for `%a`. -/
def initW2 (w : SWorld σ Rx) (a : EM σ Bool × LocaleObj) : EM σ TimeREObj := do
  let t ← timeREInit w a
  pure { t with map := fun k => t.map (if k = "a" then "A" else k) }
/-- A format of the locale that cannot be translated is left out. -/
def initW3 (w : SWorld σ Rx) (a : EM σ Bool × LocaleObj) : EM σ TimeREObj :=
  tryE (timeREInit w a) (fun e => e.className == "KeyError") (pure ⟨a.2, fun k => (timeREBase a.2.v).lookup k⟩)
/-- A key for every directive. -/
def initW4 (w : SWorld σ Rx) (a : EM σ Bool × LocaleObj) : EM σ TimeREObj := do
  let t ← timeREInit w a
  pure { t with map := fun k => some ((t.map k).getD "") }

theorem initW1_refuted : ¬InitIs initW1 := fun h =>
  absurd (congrArg initSeen (init_unique h world (truth, small) (tape (oks [.bool false, .locale turkish])))) (by decide +kernel)
theorem initW2_refuted : ¬InitIs initW2 := fun h =>
  absurd (congrArg initSeen (init_unique h world (truth, small) (tape (oks [.bool true])))) (by decide +kernel)
theorem initW3_refuted : ¬InitIs initW3 := fun h =>
  absurd (congrArg initSeen (init_unique h world (truth, badLocale) (tape (oks [.bool true])))) (by decide +kernel)
theorem initW4_refuted : ¬InitIs initW4 := fun h =>
  absurd (congrArg initSeen (init_unique h world (truth, small) (tape (oks [.bool true])))) (by decide +kernel)

/-! ### `TimeRE.pattern` and `TimeRE.compile` -/

/-- A dict with a few directives. -/
def few : String → Option String
  | "d" | "e" => some "D"
  | "Y" => some "Y"
  | _ => none

def runSeen {α : Type} (r : Py α × Tape) : Py α × List String := (r.1, r.2.log)

/-- Always the empty text. -/
def patW1 (_ : SWorld σ Rx) (_ : String → Option String) (_ : String) : EM σ String := pure ""
/-- No warning for `%e`. -/
def patW2 (w : SWorld σ Rx) (m : String → Option String) (f : String) : EM σ String := patternE { w with warn := fun _ => pure () } m f
/-- The warning also with a year. -/
def patW3 (w : SWorld σ Rx) (m : String → Option String) (f : String) : EM σ String := do
  let p ← patternE w m f
  if f = "%Y %e" then w.warn eWithoutYearMsg
  pure p
/-- The `KeyError` turned into a `ValueError`. -/
def patW4 (w : SWorld σ Rx) (m : String → Option String) (f : String) : EM σ String :=
  tryE (patternE w m f) (fun e => e.className == "KeyError") (raise (.valueError "bad directive"))
/-- An unknown directive stays as it is. -/
def patW5 (w : SWorld σ Rx) (m : String → Option String) (f : String) : EM σ String :=
  patternE w (fun k => some ((m k).getD ("%" ++ k))) f
/-- An exception of the warning is dropped. -/
def patW6 (w : SWorld σ Rx) (m : String → Option String) (f : String) : EM σ String :=
  patternE { w with warn := fun t => tryE (w.warn t) (fun _ => true) (pure ()) } m f

theorem patW1_refuted : ¬PatternIs patW1 := fun h =>
  absurd (congrArg runSeen (pattern_unique h world few "%d. %Y" (tape []))) (by decide +kernel)
theorem patW2_refuted : ¬PatternIs patW2 := fun h =>
  absurd (congrArg runSeen (pattern_unique h world few "%e" (tape (oks [.unit])))) (by decide +kernel)
theorem patW3_refuted : ¬PatternIs patW3 := fun h =>
  absurd (congrArg runSeen (pattern_unique h world few "%Y %e" (tape (oks [.unit])))) (by decide +kernel)
theorem patW4_refuted : ¬PatternIs patW4 := fun h =>
  absurd (congrArg runSeen (pattern_unique h world few "%Q" (tape []))) (by decide +kernel)
theorem patW5_refuted : ¬PatternIs patW5 := fun h =>
  absurd (congrArg runSeen (pattern_unique h world few "%Q" (tape []))) (by decide +kernel)
theorem patW6_refuted : ¬PatternIs patW6 := fun h =>
  absurd (congrArg runSeen (pattern_unique h world few "%e" (tape [boom (.named "DeprecationWarning" "")]))) (by decide +kernel)

/-- No flag. -/
def compW1 (w : SWorld σ Rx) (m : String → Option String) (f : String) : EM σ Rx := do w.reCompile (← patternE w m f) 0
/-- A bad format gives only a `ValueError`. -/
def compW2 (w : SWorld σ Rx) (m : String → Option String) (f : String) : EM σ Rx :=
  tryE (compileE w m f) (fun e => e.className != "ValueError") (raise (.valueError "bad format"))
/-- The format itself compiled. -/
def compW3 (w : SWorld σ Rx) (_ : String → Option String) (f : String) : EM σ Rx := w.reCompile f 2
/-- Compiled twice. -/
def compW4 (w : SWorld σ Rx) (m : String → Option String) (f : String) : EM σ Rx := do
  let _ ← compileE w m f
  compileE w m f

theorem compW1_refuted : ¬CompileIs compW1 := fun h =>
  absurd (congrArg runSeen (compile_unique h world few "%Y" (tape (oks [.regex 1])))) (by decide +kernel)
theorem compW2_refuted : ¬CompileIs compW2 := fun h =>
  absurd (congrArg runSeen (compile_unique h world few "%Y %Y" (tape [boom (.named "PatternError" "")]))) (by decide +kernel)
theorem compW3_refuted : ¬CompileIs compW3 := fun h =>
  absurd (congrArg runSeen (compile_unique h world few "%Y" (tape (oks [.regex 1])))) (by decide +kernel)
theorem compW4_refuted : ¬CompileIs compW4 := fun h =>
  absurd (congrArg runSeen (compile_unique h world few "%Y" (tape (oks [.regex 1, .regex 2])))) (by decide +kernel)

/-! ### `_strptime` after the match -/

/-- A missing year is 1970. -/
def coreW1 (lt : LocaleTimeV) (found : StrpFound) : Py StrpResult :=
  outcome (fun r => if (found.map (·.1)).any (["Y", "y", "G"].contains ·) then r else { r with year := 1970 }) (strptimeCore lt found)
/-- February 29 without a year stays in 1904. -/
def coreW2 (lt : LocaleTimeV) (found : StrpFound) : Py StrpResult :=
  outcome (fun r => if r.year = 1900 ∧ r.month = 2 ∧ r.day = 29 then { r with year := 1904 } else r) (strptimeCore lt found)
/-- `%G` with `%j` is not refused: the day of the year is dropped. -/
def coreW3 (lt : LocaleTimeV) (found : StrpFound) : Py StrpResult :=
  strptimeCore lt (if (found.lookup "G").isSome then found.filter (·.1 != "j") else found)
/-- `%U` taken as `%W`. -/
def coreW4 (lt : LocaleTimeV) (found : StrpFound) : Py StrpResult :=
  strptimeCore lt (found.map fun p => if p.1 = "U" then ("W", p.2) else p)
/-- The weekday always computed from the date. -/
def coreW5 (lt : LocaleTimeV) (found : StrpFound) : Py StrpResult :=
  outcome (fun r => { r with weekday := dateWeekdayC r.year r.month r.day }) (strptimeCore lt found)
/-- `%C` ignored. -/
def coreW6 (lt : LocaleTimeV) (found : StrpFound) : Py StrpResult := strptimeCore lt (found.filter (·.1 != "C"))
/-- The sign of the offset ignored. -/
def coreW7 (lt : LocaleTimeV) (found : StrpFound) : Py StrpResult :=
  outcome (fun r => { r with gmtoff := r.gmtoff.map fun n => (n.natAbs : Int) }) (strptimeCore lt found)

theorem coreW1_refuted : ¬CoreIs coreW1 := fun h =>
  absurd (core_unique h small.v [("H", some "12")]) (by decide +kernel)
theorem coreW2_refuted : ¬CoreIs coreW2 := fun h =>
  absurd (core_unique h small.v [("m", some "2"), ("d", some "29")]) (by decide +kernel)
theorem coreW3_refuted : ¬CoreIs coreW3 := fun h =>
  absurd (core_unique h small.v [("G", some "2020"), ("V", some "10"), ("u", some "1"), ("j", some "9")]) (by decide +kernel)
theorem coreW4_refuted : ¬CoreIs coreW4 := fun h =>
  absurd (core_unique h small.v [("Y", some "2020"), ("U", some "10"), ("w", some "0")]) (by decide +kernel)
theorem coreW5_refuted : ¬CoreIs coreW5 := fun h =>
  absurd (core_unique h small.v [("Y", some "2020"), ("a", some "Tue")]) (by decide +kernel)
theorem coreW6_refuted : ¬CoreIs coreW6 := fun h =>
  absurd (core_unique h small.v [("C", some "18"), ("y", some "68")]) (by decide +kernel)
theorem coreW7_refuted : ¬CoreIs coreW7 := fun h =>
  absurd (core_unique h small.v [("z", some "-0130")]) (by decide +kernel)

/-! ### The whole call -/

def callSeen (r : Py StrpResult × (StrpGlobals Nat × Tape)) :
    Py StrpResult × Option String × List (String × Nat) × List String :=
  (r.1, r.2.1.timeRE.locale.lang.1, r.2.1.regexes, r.2.2.log)

/-- The globals with a few directives and the cache `l`. -/
def globals (l : List (String × Nat)) : StrpGlobals Nat := ⟨⟨small, few⟩, l⟩

def english : Val := .lang (some "en_US", some "UTF-8")
def noGroups : Val := .found (some ⟨1, []⟩)
def six : List (String × Nat) := [("a", 1), ("b", 2), ("c", 3), ("e", 4), ("f", 5), ("g", 6)]

/-- A change of the locale is not seen. -/
def callW1 (w : SWorld σ Rx) (d f : StrArg) : EM (StrpGlobals Rx × σ) StrpResult := fun s =>
  let l := s.1.timeRE.locale
  strptimeE { w with getlang := do let _ ← w.getlang; pure l.lang } d f s
/-- The cache is never used. -/
def callW2 (w : SWorld σ Rx) (d f : StrArg) : EM (StrpGlobals Rx × σ) StrpResult := fun s =>
  strptimeE w d f (⟨s.1.timeRE, []⟩, s.2)
/-- A full cache loses only its oldest entry. -/
def callW3 (w : SWorld σ Rx) (d f : StrArg) : EM (StrpGlobals Rx × σ) StrpResult := fun s =>
  strptimeE w d f (⟨s.1.timeRE, if s.1.regexes.length > 5 then s.1.regexes.drop 1 else s.1.regexes⟩, s.2)
/-- Every exception of `compile` is a `ValueError`. -/
def callW4 (w : SWorld σ Rx) (d f : StrArg) : EM (StrpGlobals Rx × σ) StrpResult :=
  tryE (strptimeE w d f) (fun e => e.className == "PatternError") (raise (.valueError "bad format"))
/-- The format is checked before the text. -/
def callW5 (w : SWorld σ Rx) (d f : StrArg) : EM (StrpGlobals Rx × σ) StrpResult := match f with
  | .other c => raise (.typeError s!"strptime() argument 1 must be str, not {c}")
  | f => strptimeE w d f
/-- What follows the match is ignored. -/
def callW6 (w : SWorld σ Rx) (d f : StrArg) : EM (StrpGlobals Rx × σ) StrpResult :=
  strptimeE { w with rxMatch := fun r t => do
    let m ← w.rxMatch r t
    pure (m.map fun m => { m with endPos := t.length }) } d f

theorem callW1_refuted : ¬StrptimeIs callW1 := fun h =>
  absurd (congrArg callSeen (strptime_unique h world (.str "a") (.str "a")
    (globals [("a", 1)], tape (oks [.lang (some "tr_TR", none), .locale turkish, .regex 7, noGroups])))) (by decide +kernel)
theorem callW2_refuted : ¬StrptimeIs callW2 := fun h =>
  absurd (congrArg callSeen (strptime_unique h world (.str "a") (.str "a")
    (globals [("a", 1)], tape (oks [english, noGroups])))) (by decide +kernel)
theorem callW3_refuted : ¬StrptimeIs callW3 := fun h =>
  absurd (congrArg callSeen (strptime_unique h world (.str "b") (.str "b")
    (globals six, tape (oks [english, .regex 7, noGroups])))) (by decide +kernel)
theorem callW4_refuted : ¬StrptimeIs callW4 := fun h =>
  absurd (congrArg callSeen (strptime_unique h world (.str "2020 2020") (.str "%Y %Y")
    (globals [], tape (oks [english] ++ [boom (.named "PatternError" "")])))) (by decide +kernel)
theorem callW5_refuted : ¬StrptimeIs callW5 := fun h =>
  absurd (congrArg callSeen (strptime_unique h world (.other "<class 'int'>") (.other "<class 'bytes'>")
    (globals [], tape []))) (by decide +kernel)
theorem callW6_refuted : ¬StrptimeIs callW6 := fun h =>
  absurd (congrArg callSeen (strptime_unique h world (.str "ab") (.str "a")
    (globals [("a", 1)], tape (oks [english, noGroups])))) (by decide +kernel)

end

end PyLean.Datetime.StrpWrong
