import PyLean.DiffCore
import PyLean.CoreLibs.CalStat.CalMain

/-! Differential-test dispatch for the `calendar` half of the area. -/

namespace PyLean.CoreLibs.CalStat

open Lean PyLean PyLean.Diff

def encS (s : Str) : Json := toJson (String.ofList s)
def encIL (l : List Int) : Json := Json.arr (l.map toJson).toArray
def encDate (d : Date) : Json := encIL [d.1, d.2.1, d.2.2]
def encPair (p : Int × Int) : Json := encIL [p.1, p.2]
def encL {α : Type} (f : α → Json) (l : List α) : Json := Json.arr (l.map f).toArray
/-- Bytes as lowercase hex, as Python's `bytes.hex()` (raw bytes such as 0x85 would break the line protocol). -/
def encBytes (b : List Nat) : Json :=
  let hex (n : Nat) : Char := "0123456789abcdef".toList.getD n '0'
  toJson (String.ofList (b.flatMap (fun x => [hex (x / 16 % 16), hex (x % 16)])))

def getS (j : Json) (k : String) : Except String Str := do return (← getStr j k).toList
def getIL (j : Json) (k : String) : Except String (List Int) := do
  let a ← (← field j k).getArr?
  a.toList.mapM (fun x => x.getInt?)
def getOptS (j : Json) (k : String) : Except String (Option Str) :=
  match j.getObjVal? k with
  | .ok .null | .error _ => .ok none
  | .ok v => do return some (← v.getStr?).toList
def getWeek (j : Json) (k : String) : Except String (List (Int × Int)) := do
  let a ← (← field j k).getArr?
  a.toList.mapM (fun p => do
    let x ← p.getArr?
    return (← (x[0]!).getInt?, ← (x[1]!).getInt?))
def getSL (j : Json) (k : String) : Except String (List Str) := do
  let a ← (← field j k).getArr?
  a.toList.mapM (fun x => do return (← x.getStr?).toList)

def getTable (j : Json) : Except String (List Str) := do
  let t ← getStr j "table"
  return match t with
    | "day_name" => cNames.dayName
    | "day_abbr" => cNames.dayAbbr
    | "month_name" => localizedMonthList cNames.monthName
    | _ => localizedMonthList cNames.monthAbbr

def testEnv (cur user : String) : LocaleEnv where
  current := cur
  userDefault := user
  supported := fun l => l == "C" || l == "C.utf8"
  names := fun _ => cNames

/-- The `LC_TIME` state of the difftest's `main` cases: `C`, with the C names everywhere. -/
def mainEnv : LocaleEnv where
  current := "C"
  userDefault := "C"
  supported := fun l => l == "C" || l == "C.utf8" || l == "C.UTF-8"
  names := fun _ => cNames

/-- `locale.normalize(locale._build_localename((L, E)))` for the names the difftest passes
(Lib/locale.py), checked on 3.15.2. -/
def testLocName (L E : Str) : String :=
  match String.ofList L, String.ofList E with
  | "C", "utf-8" => "C.UTF-8"
  | "C", "ascii" => "C"
  | "C", "latin-1" => "C.ISO8859-1"
  | l, e => l ++ "." ++ e

def testAnsi : Ansi := ⟨lit "\x1b[1m", lit "\x1b[30m\x1b[43m", lit "\x1b[36m", lit "\x1b[0m"⟩

def getHl (j : Json) : Except String Highlight := do
  match j.getObjVal? "hl" with
  | .ok .null | .error _ => return none
  | .ok _ =>
    let l ← getIL j "hl"
    return some (l[0]!, l[1]!, l[2]!)

def encMain : MainOut → Json
  | .text s => encBytes (s.flatMap utf8Bytes)
  | .bytes b => encBytes b

def getOptions (j : Json) : Except String Options := do
  return {
    width := ← getInt j "width", lines := ← getInt j "lines", spacing := ← getInt j "spacing",
    months := ← getInt j "months", css := ← getS j "css", locale := ← getOptS j "locale",
    encoding := ← getOptS j "encoding", type := ← getS j "type",
    firstWeekday := ← getInt j "fw", year := ← getOptInt j "year", month := ← getOptInt j "month" }


/-- A week, or with `"fail": k` a generator that yields the first `k` pairs and raises `ValueError('boom')`. -/
def getGenWeek (j : Json) : Except String (Gen (Int × Int)) := do
  let wk ← getWeek j "week"
  match j.getObjVal? "fail" with
  | .ok .null | .error _ => return Gen.ofList wk
  | .ok v =>
    let k ← v.getNat?
    return ⟨wk.take k, some (.valueError "boom")⟩

def getGenS (j : Json) (key : String) : Except String (Gen Str) := do
  let cols ← getSL j key
  match j.getObjVal? "fail" with
  | .ok .null | .error _ => return Gen.ofList cols
  | .ok v =>
    let k ← v.getNat?
    return ⟨cols.take k, some (.valueError "boom")⟩

def getDay (j : Json) : Except String Int :=
  match j.getObjVal? "dexp" with
  | .ok v => do return 10 ^ (← v.getNat?)
  | .error _ => getInt j "d"

def tagI (i : Int) : Str := (toString i).toList
def tagB (b : Bool) : Str := lit (if b then "True" else "False")

/-- The overrides of the difftest's `TextCalendar` subclass. -/
def subFd (d wd w : Int) : Py Str := .ok (lit "<" ++ tagI d ++ lit "|" ++ tagI wd ++ lit "|" ++ tagI w ++ lit ">")
def subFwd (d w : Int) : Py Str := .ok (lit "[" ++ tagI d ++ lit ":" ++ tagI w ++ lit "]")
def subFmn (y m w : Int) (wy : Bool) : Py Str :=
  .ok (lit "{" ++ tagI y ++ lit "," ++ tagI m ++ lit "," ++ tagI w ++ lit "," ++ tagB wy ++ lit "}")

def textCalSub (cal : Calendar) : TextM :=
  let S0 : TextM := {
    formatday := subFd, formatweekday := subFwd, formatmonthname := subFmn, iterweekdays := calIterweekdays cal,
    monthdays2calendar := calMonthdays2 cal, yeardays2calendar := calYeardays2 cal,
    formatweek := fun _ _ => .ok [], formatweekheader := fun _ => .ok [],
    formatmonth := fun _ _ _ _ => .ok [], formatyear := fun _ _ _ _ _ => .ok [] }
  let S1 := { S0 with formatweek := TC.formatweek S0, formatweekheader := TC.formatweekheader S0 }
  { S1 with formatmonth := TC.formatmonth S1, formatyear := TC.formatyear S1 }

/-- The class attributes of the difftest's `HTMLCalendar` subclass. -/
def subAttrs : HtmlAttrs :=
  ⟨["c0", "c1", "c2", "c3", "c4", "c5", "c6"].map String.toList, ["h0", "h1", "h2", "h3", "h4", "h5", "h6"].map String.toList,
    lit "ND", lit "MH", lit "M", lit "YH", lit "Y"⟩

/-- The difftest's `HTMLCalendar` subclass that overrides `formatday`, `formatweekday`, `formatmonthname`. -/
def htmlCalSub (cal : Calendar) : HtmlM :=
  let S0 : HtmlM := {
    attrs := subAttrs, formatday := fun d wd => .ok (lit "<" ++ tagI d ++ lit "|" ++ tagI wd ++ lit ">"),
    formatweekday := fun d => .ok (lit "[" ++ tagI d ++ lit "]"),
    formatmonthname := fun y m wy => .ok (lit "{" ++ tagI y ++ lit "," ++ tagI m ++ lit "," ++ tagB wy ++ lit "}"),
    iterweekdays := calIterweekdays cal, monthdays2calendar := calMonthdays2 cal,
    formatHtmlPage := HC.formatHtmlPage codecLookup, formatweek := fun _ => .ok [], formatweekheader := .ok [],
    formatmonth := fun _ _ _ => .ok [], formatyear := fun _ _ => .ok [] }
  let S1 := { S0 with formatweek := HC.formatweek S0, formatweekheader := HC.formatweekheader S0 }
  let S2 := { S1 with formatmonth := HC.formatmonth S1 }
  { S2 with formatyear := HC.formatyear S2 }

/-- The difftest's failing overrides: `formatweek` raises `ValueError("d" + days)` for a week
holding day `fd`, `yeardays2calendar` inserts an empty row at `ins` when `0 <= ins <= len(rows)`. -/
def failWeekErr (fd : Int) (wk : List (Int × Int)) : Option PyExc :=
  if wk.any (fun p => p.1 == fd) then
    some (.valueError (String.ofList (lit "d" ++ join [','] (wk.map (fun p => tagI p.1)))))
  else none

def insertEmpty {α : Type} (ins : Int) (l : List (List α)) : List (List α) :=
  if 0 ≤ ins ∧ ins.toNat ≤ l.length then l.take ins.toNat ++ [[]] ++ l.drop ins.toNat else l

def failRows (ins : Int) (r : Py (Gen (List (List (Gen (Int × Int)))))) : Py (Gen (List (List (Gen (Int × Int))))) :=
  r.map (fun g => ⟨insertEmpty ins g.items, g.stop⟩)

def mErr (m : Int) : PyExc := .valueError (String.ofList (lit "m" ++ tagI m))

def textCalFail (cal : Calendar) (fm fd ins : Int) : TextM :=
  let S0 := textCal cNames cal
  let S1 := { S0 with
    formatmonthname := fun y m w wy =>
      if m = fm then .error (mErr m) else TC.formatmonthname cNames y m w wy
    formatweek := fun wk w => match failWeekErr fd wk.items with
      | some e => .error e
      | none => TC.formatweek S0 (Gen.ofList wk.items) w
    yeardays2calendar := fun y m => failRows ins (calYeardays2 cal y m) }
  { S1 with formatyear := TC.formatyear S1 }

def demoCalFail (cal : Calendar) (hl : Highlight) (fm fd ins : Int) : DemoM :=
  let S := demoCal testAnsi cNames cal hl
  { S with
    formatmonthname := fun y m w wy =>
      if m = fm then .error (mErr m) else S.formatmonthname y m w wy
    formatweek := fun wk w hd => match failWeekErr fd wk.items with
      | some e => .error e
      | none => S.formatweek (Gen.ofList wk.items) w hd
    yeardays2calendar := fun y m => failRows ins (calYeardays2 cal y m) }

def htmlCalFail (cal : Calendar) (fails : List Int) : HtmlM :=
  let S := htmlCal cNames htmlDefaults cal codecLookup
  { S with formatmonth := fun y m wy => if m ∈ fails then .error (mErr m) else S.formatmonth y m wy }

def encAnsi (a : Ansi) : Json := Json.arr #[encS a.header, encS a.highlight, encS a.weekday, encS a.reset]

def encOptInt : Option Int → Json
  | some d => toJson d
  | none => Json.null

def encTCall : TCall → Json
  | .formatweekheader w => Json.arr #[toJson "fwh", toJson w]
  | .yeardays2calendar y m => Json.arr #[toJson "ydc", toJson y, toJson m]
  | .formatmonthname y k w wy => Json.arr #[toJson "fmn", toJson y, toJson k, toJson w, toJson wy]
  | .formatweek wk w => Json.arr #[toJson "fw", encL encPair wk.items, toJson w]

def encDCall : DCall → Json
  | .getTheme => Json.arr #[toJson "gt"]
  | .formatweekheader w => Json.arr #[toJson "fwh", toJson w]
  | .yeardays2calendar y m => Json.arr #[toJson "ydc", toJson y, toJson m]
  | .formatmonthname y k w wy => Json.arr #[toJson "fmn", toJson y, toJson k, toJson w, toJson wy]
  | .formatweek wk w hd => Json.arr #[toJson "fw", encL encPair wk.items, toJson w, encOptInt hd]

/-- A recorded call log and the outcome. -/
def encLogged {ε α : Type} (encE : ε → Json) (enc : α → Json) (x : Logged ε α) : Json :=
  Json.mkObj [("log", encL encE x.1), ("r", encPy enc x.2)]

/-- `main`'s writes and outcome; a message the model does not render is `~`. -/
def encMainLog (x : Logged MainOut Unit) : Json :=
  let log := encL (fun w => match w with
    | .text s => Json.arr #[toJson "t", encBytes (s.flatMap utf8Bytes)]
    | .bytes b => Json.arr #[toJson "b", encBytes b]) x.1
  match x.2 with
  | .ok () => Json.mkObj [("log", log), ("ret", Json.null)]
  | .error e => Json.mkObj [("log", log), ("exc", toJson e.className),
      ("msg", toJson (if e.message.startsWith "~" then "~" else e.message))]

/-- The `sys.stdout` of a `main` case: `nobuf` has no `buffer`, `nowrite` no `write`, and with
`wfail` both `write` methods raise `OSError('wfail')` after recording the write. -/
def testStdout (nobuf nowrite wfail : Bool) : StdoutOps where
  buffer := if nobuf then some (.named "AttributeError" "nobuf") else none
  bufferWrite := none
  write := if nowrite then some (.named "AttributeError" "nowrite") else none
  writeBytes := fun _ => if wfail then some (.named "OSError" "wfail") else none
  writeText := fun _ => if wfail then some (.named "OSError" "wfail") else none

/-- What the stubbed `can_colorize` returns for a file: `true`, `false`, or `"raise"` for
`ValueError('I/O operation on closed file.')`. -/
def getColor (j : Json) (k : String) : Except String (Py Bool) := do
  match (← field j k) with
  | .bool b => return .ok b
  | _ => return .error (.valueError "I/O operation on closed file.")

/-- `calendar` cases. `none` for a name that is not a calendar function. -/
def runCal (fn : String) (j : Json) : Option (Except String Json) :=
  let cal : Except String Calendar := do return ⟨← getInt j "fw"⟩
  match fn with
  | "isleap" => some do return toJson (isleap (← getInt j "y"))
  | "leapdays" => some do return toJson (leapdays (← getInt j "a") (← getInt j "b"))
  | "weekday" => some do return encPy toJson (weekday (← getInt j "y") (← getInt j "m") (← getInt j "d"))
  | "monthrange" => some do return encPy encPair (monthrange (← getInt j "y") (← getInt j "m"))
  | "_monthlen" => some do return encPy toJson (monthlen (← getInt j "y") (← getInt j "m"))
  | "_prevmonth" => some do return encPair (prevmonth (← getInt j "y") (← getInt j "m"))
  | "_nextmonth" => some do return encPair (nextmonth (← getInt j "y") (← getInt j "m"))
  | "getfirstweekday" => some do return toJson (← cal).firstweekday
  | "iterweekdays" => some do return encIL (← cal).iterweekdays
  | "itermonthdates" => some do
    return encPy (encL encDate) ((← cal).itermonthdates (← getInt j "y") (← getInt j "m"))
  | "itermonthdays" => some do
    return encPy encIL ((← cal).itermonthdays (← getInt j "y") (← getInt j "m"))
  | "itermonthdays2" => some do
    return encPy (encL encPair) ((← cal).itermonthdays2 (← getInt j "y") (← getInt j "m"))
  | "itermonthdays3" => some do
    return encPy (encL encDate) ((← cal).itermonthdays3 (← getInt j "y") (← getInt j "m"))
  | "itermonthdays4" => some do
    return encPy (encL (fun t => encIL [t.1, t.2.1, t.2.2.1, t.2.2.2]))
      ((← cal).itermonthdays4 (← getInt j "y") (← getInt j "m"))
  | "monthdatescalendar" => some do
    return encPy (encL (encL encDate)) ((← cal).monthdatescalendar (← getInt j "y") (← getInt j "m"))
  | "monthdays2calendar" => some do
    return encPy (encL (encL encPair)) ((← cal).monthdays2calendar (← getInt j "y") (← getInt j "m"))
  | "monthdayscalendar" => some do
    return encPy (encL encIL) ((← cal).monthdayscalendar (← getInt j "y") (← getInt j "m"))
  | "yeardatescalendar" => some do
    return encPy (encL (encL (encL (encL encDate))))
      ((← cal).yeardatescalendar (← getInt j "y") (← getInt j "width"))
  | "yeardays2calendar" => some do
    return encPy (encL (encL (encL (encL encPair))))
      ((← cal).yeardays2calendar (← getInt j "y") (← getInt j "width"))
  | "yeardayscalendar" => some do
    return encPy (encL (encL (encL encIL)))
      ((← cal).yeardayscalendar (← getInt j "y") (← getInt j "width"))
  | "setfirstweekday" => some do
    return encPy (fun c => toJson c.firstweekday) (setfirstweekdayModule ⟨0⟩ (← getInt j "fw"))
  | "exc_month" => some do return Json.mkObj [("msg", toJson (illegalMonth (← getInt j "m")).message)]
  | "exc_weekday" => some do return Json.mkObj [("msg", toJson (illegalWeekday (← getInt j "m")).message)]
  | "__getattr__" => some do
    return encPy (fun p => Json.arr #[toJson p.1, toJson p.2]) (moduleGetattr (← getStr j "name"))
  | "loc_get" => some do
    return encPy encS (localizedGet (← getTable j) (← getInt j "i"))
  | "loc_slice" => some do
    return encPy (encL encS) (localizedSlice (← getTable j) (← getOptInt j "start") (← getOptInt j "stop") (← getInt j "step"))
  | "loc_len" => some do
    return toJson (if (← getStr j "table").startsWith "month" then localizedMonthLen else localizedDayLen)
  | "formatstring" => some do
    return encPy encS (formatstringG (← getGenS j "cols") (← getInt j "colwidth") (← getInt j "spacing"))
  | "format" => some do
    return encPy encS (formatG (← getGenS j "cols") (← getInt j "colwidth") (← getInt j "spacing"))
  | "timegm" => some do
    let t ← getIL j "t"
    return encPy toJson (timegm t[0]! t[1]! t[2]! t[3]! t[4]! t[5]!)
  | "t.formatday" => some do
    return encPy encS ((textCal cNames (← cal)).formatday (← getDay j) (← getInt j "wd") (← getInt j "width"))
  | "t.formatweek" => some do
    return encPy encS ((textCal cNames (← cal)).formatweek (← getGenWeek j) (← getInt j "width"))
  | "t.prweek" => some do return encPy encS (TC.prweek (textCal cNames (← cal)) (← getGenWeek j) (← getInt j "width"))
  | "t.formatweekday" => some do
    return encPy encS ((textCal cNames (← cal)).formatweekday (← getInt j "d") (← getInt j "width"))
  | "t.formatweekheader" => some do return encPy encS ((textCal cNames (← cal)).formatweekheader (← getInt j "width"))
  | "t.formatmonthname" => some do
    return encPy encS ((textCal cNames (← cal)).formatmonthname (← getInt j "y") (← getInt j "m") (← getInt j "width") (← getBool j "withyear"))
  | "t.formatmonth" => some do
    return encPy encS ((textCal cNames (← cal)).formatmonth (← getInt j "y") (← getInt j "m") (← getInt j "w") (← getInt j "l"))
  | "t.prmonth" => some do
    return encPy encS (TC.prmonth (textCal cNames (← cal)) (← getInt j "y") (← getInt j "m") (← getInt j "w") (← getInt j "l"))
  | "t.formatyear" => some do
    return encPy encS ((textCal cNames (← cal)).formatyear (← getInt j "y") (← getInt j "w") (← getInt j "l") (← getInt j "c") (← getInt j "m"))
  | "t.pryear" => some do
    return encPy encS (TC.pryear (textCal cNames (← cal)) (← getInt j "y") (← getInt j "w") (← getInt j "l") (← getInt j "c") (← getInt j "m"))
  | "ts.formatweek" => some do return encPy encS ((textCalSub (← cal)).formatweek (← getGenWeek j) (← getInt j "width"))
  | "ts.formatweekheader" => some do return encPy encS ((textCalSub (← cal)).formatweekheader (← getInt j "width"))
  | "ts.formatmonth" => some do
    return encPy encS ((textCalSub (← cal)).formatmonth (← getInt j "y") (← getInt j "m") (← getInt j "w") (← getInt j "l"))
  | "ts.formatyear" => some do
    return encPy encS ((textCalSub (← cal)).formatyear (← getInt j "y") (← getInt j "w") (← getInt j "l") (← getInt j "c") (← getInt j "m"))
  | "h.formatday" => some do
    return encPy encS ((htmlCal cNames htmlDefaults (← cal) codecLookup).formatday (← getDay j) (← getInt j "wd"))
  | "h.formatweek" => some do return encPy encS ((htmlCal cNames htmlDefaults (← cal) codecLookup).formatweek (← getGenWeek j))
  | "h.formatweekday" => some do
    return encPy encS ((htmlCal cNames htmlDefaults (← cal) codecLookup).formatweekday (← getInt j "d"))
  | "h.formatweekheader" => some do return encPy encS (htmlCal cNames htmlDefaults (← cal) codecLookup).formatweekheader
  | "h.formatmonthname" => some do
    return encPy encS ((htmlCal cNames htmlDefaults (← cal) codecLookup).formatmonthname (← getInt j "y") (← getInt j "m") (← getBool j "withyear"))
  | "h.formatmonth" => some do
    return encPy encS ((htmlCal cNames htmlDefaults (← cal) codecLookup).formatmonth (← getInt j "y") (← getInt j "m") (← getBool j "withyear"))
  | "h.formatyear" => some do
    return encPy encS ((htmlCal cNames htmlDefaults (← cal) codecLookup).formatyear (← getInt j "y") (← getInt j "width"))
  | "h.formatmonthpage" => some do
    return encPy encBytes (HC.formatmonthpage (htmlCal cNames htmlDefaults (← cal) codecLookup) (← getInt j "y") (← getInt j "m") (← getOptS j "css") (← getOptS j "encoding"))
  | "h.formatyearpage" => some do
    return encPy encBytes (HC.formatyearpage (htmlCal cNames htmlDefaults (← cal) codecLookup) (← getInt j "y") (← getInt j "width") (← getOptS j "css") (← getOptS j "encoding"))
  | "ha.formatday" => some do
    return encPy encS ((htmlCal cNames subAttrs (← cal) codecLookup).formatday (← getDay j) (← getInt j "wd"))
  | "ha.formatweekday" => some do
    return encPy encS ((htmlCal cNames subAttrs (← cal) codecLookup).formatweekday (← getInt j "d"))
  | "ha.formatmonthname" => some do
    return encPy encS ((htmlCal cNames subAttrs (← cal) codecLookup).formatmonthname (← getInt j "y") (← getInt j "m") (← getBool j "withyear"))
  | "ha.formatmonth" => some do
    return encPy encS ((htmlCal cNames subAttrs (← cal) codecLookup).formatmonth (← getInt j "y") (← getInt j "m") (← getBool j "withyear"))
  | "ha.formatyear" => some do
    return encPy encS ((htmlCal cNames subAttrs (← cal) codecLookup).formatyear (← getInt j "y") (← getInt j "width"))
  | "hs.formatweek" => some do return encPy encS ((htmlCalSub (← cal)).formatweek (← getGenWeek j))
  | "hs.formatweekheader" => some do return encPy encS (htmlCalSub (← cal)).formatweekheader
  | "hs.formatmonth" => some do
    return encPy encS ((htmlCalSub (← cal)).formatmonth (← getInt j "y") (← getInt j "m") (← getBool j "withyear"))
  | "tf.formatyear" => some do
    return encLogged encTCall encS (TC.formatyearL (textCalFail (← cal) (← getInt j "fm") (← getInt j "fd") (← getInt j "ins"))
      (← getInt j "y") (← getInt j "w") (← getInt j "l") (← getInt j "c") (← getInt j "m"))
  | "df.formatyear" => some do
    return encLogged encDCall encS (DC.formatyearL (demoCalFail (← cal) (← getHl j) (← getInt j "fm") (← getInt j "fd") (← getInt j "ins"))
      (← getInt j "y") (← getInt j "w") (← getInt j "l") (← getInt j "c") (← getInt j "m"))
  | "hf.formatyear" => some do
    return encPy encS (HC.formatyear (htmlCalFail (← cal) (← getIL j "fails")) (← getInt j "y") (← getInt j "width"))
  | "hs.formatyear" => some do return encPy encS ((htmlCalSub (← cal)).formatyear (← getInt j "y") (← getInt j "width"))
  | "l.default" => some do
    return encPy toJson (getDefaultLocale (testEnv (← getStr j "cur") (← getStr j "user")))
  | "l.init" => some do
    let loc := (← getOptS j "locale").map String.ofList
    return encPy toJson (initLocale (testEnv (← getStr j "cur") (← getStr j "user")) loc)
  | "l.enter_exit" => some do
    let (r, e) := withDifferentLocale (testEnv (← getStr j "cur") (← getStr j "user")) (← getStr j "locale")
      (fun e' => .ok e'.current)
    return encPy (fun s => Json.arr #[toJson s, toJson e.current]) r
  | "lt.formatweekday" => some do
    let e := testEnv "C" "C"
    return encPy encS (ltFormatweekday e (← getStr j "locale") (← getInt j "d") (← getInt j "width")).1
  | "lt.formatmonthname" => some do
    let e := testEnv "C" "C"
    return encPy encS (ltFormatmonthname e (← getStr j "locale") (← getInt j "y") (← getInt j "m") (← getInt j "width") (← getBool j "withyear")).1
  | "lh.formatweekday" => some do
    let e := testEnv "C" "C"
    return encPy encS (lhFormatweekday e (← getStr j "locale") (← getInt j "d")).1
  | "lh.formatmonthname" => some do
    let e := testEnv "C" "C"
    return encPy encS (lhFormatmonthname e (← getStr j "locale") (← getInt j "y") (← getInt j "m") (← getBool j "withyear")).1
  | "d.formatday" => some do
    return encPy encS ((demoCal testAnsi cNames (← cal) none).formatday (← getDay j) (← getInt j "wd") (← getInt j "width") (← getOptInt j "hd"))
  | "d.formatweek" => some do
    return encPy encS ((demoCal testAnsi cNames (← cal) none).formatweek (← getGenWeek j) (← getInt j "width") (← getOptInt j "hd"))
  | "d.formatweekheader" => some do
    return encPy encS ((demoCal testAnsi cNames (← cal) none).formatweekheader (← getInt j "width"))
  | "d.formatmonthname" => some do
    return encPy encS ((demoCal testAnsi cNames (← cal) (← getHl j)).formatmonthname (← getInt j "y") (← getInt j "m") (← getInt j "width") (← getBool j "withyear"))
  | "d.formatmonth" => some do
    return encPy encS (DC.formatmonth (demoCal testAnsi cNames (← cal) (← getHl j)) (← getInt j "y") (← getInt j "m") (← getInt j "w") (← getInt j "l"))
  | "d.formatyear" => some do
    return encPy encS (DC.formatyear (demoCal testAnsi cNames (← cal) (← getHl j)) (← getInt j "y") (← getInt j "w") (← getInt j "l") (← getInt j "c") (← getInt j "m"))
  | "d.get_theme" => some do
    let out ← getColor j "out"
    let err ← getColor j "err"
    -- file objects: `true` is `sys.stdout`, `false` is `sys.stderr`
    return encPy encAnsi (DC.getTheme ⟨fun f => if f then out else err, testAnsi⟩ ⟨true, false⟩)
  | "main" => some do
    let t ← getIL j "today"
    let gt ← getBool j "gtfail"
    let cenv : ColorEnv Bool := ⟨fun _ => if gt then .error (.valueError "I/O operation on closed file.") else .ok true,
      testAnsi⟩
    return Json.mkObj [("ok", encMainLog (mainBody cenv ⟨true, false⟩
      (testStdout (← getBool j "nobuf") (← getBool j "nowrite") (← getBool j "wfail")) mainEnv testLocName
      codecLookup (t[0]!, t[1]!, t[2]!) (← getOptions j)))]
  | _ => none

end PyLean.CoreLibs.CalStat
