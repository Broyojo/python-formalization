import PyLean.DiffCore
import PyLean.CoreLibs.CalStat.CalObj
import PyLean.CoreLibs.CalStat.CalCmd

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

/-! ### The cases `o.*`, of `CalObj.lean` -/

/-- A nested outcome; a message the model does not render is `~`. -/
def encR {α : Type} (enc : α → Json) : Py α → Json
  | .ok v => Json.mkObj [("ok", enc v)]
  | .error e => Json.mkObj [("exc", toJson e.className), ("msg", toJson (if e.message.startsWith "~" then "~" else e.message))]

def jn (j : Json) (k : String) : Json := (j.getObjVal? k).toOption.getD .null

/-- `{"ok": repr}` or `{"exc": message}`, a `ValueError`. -/
def getRep (j : Json) : Except String (Py Str) :=
  match j.getObjVal? "exc" with
  | .ok e => do return .error (.valueError (← e.getStr?))
  | .error _ => do return .ok (← getS j "ok")

def getBigInt (j : Json) : Except String Int := do
  match jn j "big" with
  | .null => getInt j "m"
  | b =>
    let a ← b.getArr?
    return (if (← a[0]!.getInt?) > 0 then 1 else -1) * 10 ^ (← a[1]!.getNat?)

def getCVal : Json → Except String CVal
  | .null => .ok .none
  | v => do
    let a ← v.getArr?
    match ← a[0]!.getStr? with
    | "i" => return .int (← a[1]!.getInt?)
    | "s" => return .str (← a[1]!.getStr?)
    | "p" =>
      let o (x : Json) : Except String (Option String) := if x.isNull then .ok none else some <$> x.getStr?
      return .pair (← o a[1]!) (← o a[2]!)
    | _ => return .date (← a[1]!.getInt?, ← a[2]!.getInt?, ← a[3]!.getInt?)

def encCVal : CVal → Json
  | .none => .null
  | .int i => Json.arr #[toJson "i", toJson i]
  | .str s => Json.arr #[toJson "s", toJson s]
  | .pair a b => Json.arr #[toJson "p", toJson a, toJson b]
  | .date d => Json.arr #[toJson "d", toJson d.1, toJson d.2.1, toJson d.2.2]

def encInst (i : CalInst) : Json :=
  let f (k : String) : Option CVal → Json
    | none => .null
    | some v => Json.arr #[toJson k, encCVal v]
  Json.arr #[f "_firstweekday" i.firstweekday, f "locale" i.locale, f "highlight_day" i.highlightDay]

def getEnv (j : Json) : Except String (LocSys × String) := do
  let e ← field j "env"
  return ({ set := fun s => match (jn e "set").getObjVal? s with
              | .ok (.str t) => .ok t
              | _ => .error localeErr
            build := fun a b =>
              let k := a.getD "None" ++ "|" ++ b.getD "None"
              match (jn e "build").getObjVal? k with
              | .ok (.str t) => .ok t
              | _ => .error (.typeError ("build " ++ k))
            names := fun c => { cNames with dayName := [c.toList] } }, ← getStr e "cur")

/-- glibc's locales on the build machine, for the names the difftest passes. -/
def realSys (user : String) : LocSys where
  set := fun s =>
    let s := if s = "" then user else s
    if s ∈ ["C", "C.utf8", "en_US.utf8", "C.UTF-8", "en_US.UTF-8"] then .ok s else .error localeErr
  build := fun a b => .ok (match b with
    | none => a.getD "C"
    | some b => a.getD "C" ++ "." ++ b)
  names := fun _ => cNames

def getKw (j : Json) : Except String (List CVal × List (String × CVal)) := do
  let pos ← (← (← field j "pos").getArr?).toList.mapM getCVal
  let kw ← (← (← field j "kw").getArr?).toList.mapM (fun p => do
    let p ← p.getArr?
    return (← p[0]!.getStr?, ← getCVal p[1]!))
  return (pos, kw)

def encGen {α : Type} (enc : α → Json) (g : Gen α) : Json :=
  Json.mkObj [("items", encL enc g.items), ("stop", match g.stop with
    | none => .null
    | some e => Json.arr #[toJson e.className, toJson e.message])]

def encQuad (t : Int × Int × Int × Int) : Json := encIL [t.1, t.2.1, t.2.2.1, t.2.2.2]

def toDate (l : List Int) : Date := (l.getD 0 0, l.getD 1 0, l.getD 2 0)

/-- The iterator of an overridden method: `none` when the case has none. -/
def getSrc {α : Type} (j : Json) (conv : Json → Except String α) : Except String (Option (Py (Gen α))) := do
  match jn j "src" with
  | .null => return none
  | s =>
    if ← getBool s "call" then return some (.error (.valueError "call"))
    let items ← (← (← field s "items").getArr?).toList.mapM conv
    return some (.ok ⟨items, match jn s "stop" with | .str e => some (.valueError e) | _ => none⟩)

def jInt (x : Json) : Except String Int := x.getInt?
def jDate (x : Json) : Except String Date := do return toDate (← (← x.getArr?).toList.mapM jInt)
def jPair (x : Json) : Except String (Int × Int) := do
  let d ← jDate x
  return (d.1, d.2.1)

def getFwx (j : Json) : Except String (Py Int) := do
  let x ← field j "fwx"
  match x.getObjVal? "exc" with
  | .ok e => return .error (.valueError (← e.getStr?))
  | .error _ =>
    let v ← getInt x "ok"
    return .ok (if (jn j "src").isNull then v % 7 else v)

/-- `self.firstweekday` as the case changes it: `fwx`, and `then.fwx` once `then.at` items have been yielded. -/
def getFwAt (j : Json) : Except String FwAt := do
  let a ← getFwx j
  match jn j "then" with
  | .null => return fun _ => a
  | t =>
    let b ← getFwx (Json.mkObj [("fwx", ← field t "fwx"), ("src", jn j "src")])
    let n := (← getInt t "at").toNat
    return fun k => if k < n then a else b

def encIter (j : Json) : Except String Json := do
  let S := tieCal (← getFwx j)
  let fw ← getFwAt j
  let y ← getInt j "y"
  let m ← getInt j "m"
  match ← getStr j "meth" with
  | "iterweekdays" => return encGen toJson (CB.iterweekdays S)
  | "itermonthdays" => return encGen toJson (CB.itermonthdays fw y m)
  | "itermonthdays3" => return encGen encDate (CB.itermonthdays3 S y m)
  | "itermonthdays2" =>
    let S := match ← getSrc j jInt with | none => S | some g => { S with itermonthdays := fun _ _ => g }
    return encGen encPair (CB.itermonthdays2 S y m)
  | "itermonthdays4" =>
    let S := match ← getSrc j jDate with | none => S | some g => { S with itermonthdays3 := fun _ _ => g }
    return encGen encQuad (CB.itermonthdays4 S fw y m)
  | "itermonthdates" =>
    let S := match ← getSrc j jDate with | none => S | some g => { S with itermonthdays3 := fun _ _ => g }
    return encGen encDate (CB.itermonthdates S y m)
  | "monthdatescalendar" =>
    let S := match ← getSrc j jDate with | none => S | some g => { S with itermonthdates := fun _ _ => g }
    return Json.arr #[encR (encL (encL encDate)) (CB.monthdatescalendar S y m)]
  | "monthdays2calendar" =>
    let S := match ← getSrc j jPair with | none => S | some g => { S with itermonthdays2 := fun _ _ => g }
    return Json.arr #[encR (encL (encL encPair)) (CB.monthdays2calendar S y m)]
  | _ =>
    let S := match ← getSrc j jInt with | none => S | some g => { S with itermonthdays := fun _ _ => g }
    return Json.arr #[encR (encL (encL toJson)) (CB.monthdayscalendar S y m)]

def runDl (j : Json) : Except String Json := do
  let (E, cur) ← getEnv j
  let d := DiffLoc.init (← getCVal (jn j "loc"))
  let to ← getCVal (jn j "to")
  let raise ← getBool j "raise"
  let body : DiffLoc → String → Py String × DiffLoc × String := fun d seen =>
    let (r, c) := if to = .none then (.ok "", seen) else E.setlocale to seen
    match r with
    | .error e => (.error e, d, c)
    | .ok _ => (if raise then .error (.valueError ("body " ++ seen)) else .ok seen, d, c)
  let out (r : Json) (d : DiffLoc) (c : String) : Json := Json.arr #[r, toJson d.oldlocale, encCVal d.locale, toJson c]
  match ← getStr j "op" with
  | "enter" => let (r, d, c) := d.enter E cur; return out (encR (fun _ => .null) r) d c
  | "exit" => let (r, c) := d.exit E cur; return out (encR (fun _ => .null) r) d c
  | "run" => let (r, d, c) := d.run E cur body; return out (encR toJson r) d c
  | "nested" =>
    let (r, d, c) := d.run E cur (fun d c => d.run E c body)
    return out (encR toJson r) d c
  | _ =>
    let (r1, d, c) := d.run E cur body
    let (r2, d, c) := d.run E c body
    return out (Json.arr #[encR toJson r1, encR toJson r2]) d c

def runTab (j : Json) : Except String Json := do
  let month := (← getStr j "tab") == "month"
  let fmt ← getS j "fmt"
  let bad ← getIL j "bad"
  let stub ← getBool j "stub"
  let two (n : Int) : Str := if n < 10 then '0' :: tagI n else tagI n
  -- `strftime` under the C locale for the directives the difftest uses, or the stub
  let rec real (d : Date) : Str → Str
    | '%' :: 'B' :: r => cNames.monthName.getD (d.2.1 - 1).toNat [] ++ real d r
    | '%' :: 'b' :: r => cNames.monthAbbr.getD (d.2.1 - 1).toNat [] ++ real d r
    | '%' :: 'A' :: r => cNames.dayName.getD (wk d.1 d.2.1 d.2.2).toNat [] ++ real d r
    | '%' :: 'a' :: r => cNames.dayAbbr.getD (wk d.1 d.2.1 d.2.2).toNat [] ++ real d r
    | '%' :: 'd' :: r => two d.2.2 ++ real d r
    | '%' :: 'm' :: r => two d.2.1 ++ real d r
    | '%' :: 'Y' :: r => tagI d.1 ++ real d r
    | c :: r => c :: real d r
    | [] => []
  let strf (d : Date) (f : Str) : Py Str :=
    if stub then
      let k := if month then d.2.1 else d.2.2
      if k ∈ bad then .error (.valueError s!"strf{k}")
      else .ok (tagI d.1 ++ ['-'] ++ tagI d.2.1 ++ ['-'] ++ tagI d.2.2 ++ [':'] ++ f)
    else .ok (real d f)
  let i ← match ← getStr j "ik" with
    | "int" => do pure (SubIdx.int (← getInt j "i"))
    | "slice" => do pure (SubIdx.slice (← getOptInt j "start") (← getOptInt j "stop") (← getOptInt j "step"))
    | "index" => do pure (SubIdx.index "calstat_Idx" (.ok (← getInt j "i")))
    | "indexexc" => pure (SubIdx.index "calstat_Idx" (.error (.valueError "index")))
    | _ => do pure (SubIdx.other (← getStr j "tn"))
  let init ← getBool j "init"
  let enc : Str ⊕ List Str → Json
    | .inl s => encS s
    | .inr l => encL encS l
  let t := LocTab.new
  return if month then
    let t := if init then t.initMonth fmt else t
    Json.arr #[toJson t.lenMonth, encR enc (t.getMonth strf i)]
  else
    let t := if init then t.initDay fmt else t
    Json.arr #[toJson t.lenDay, encR enc (t.getDay strf i)]

def runObj (fn : String) (j : Json) : Except String Json := do
  let pair (r : Json) (c : String) : Json := Json.arr #[r, toJson c]
  match fn with
  | "exc" =>
    let month := (← getStr j "cls") == "month"
    let str (e : ExcObj PctArg) : Json :=
      Json.arr #[toJson e.attr.isSome, encR encS (if month then IllegalMonthError.str id e else IllegalWeekdayError.str id e)]
    let mk (x : PctArg) : Json := str (if month then IllegalMonthError.init .new x else IllegalWeekdayError.init .new x)
    match ← getStr j "k" with
    | "new" => return str .new
    | "int" => return mk (intView (← getBigInt j))
    | "obj" => return mk (.obj (← getRep (← field j "r")))
    | _ => return mk (.tuple (← (← (← field j "rs").getArr?).toList.mapM getRep))
  | "validate" =>
    let m ← getBigInt j
    match validateMonthObj m with
    | .ok () => return Json.arr #[toJson "none", .null]
    | .error e => return Json.arr #[toJson (decide (e.attr = some m)), encR encS (IllegalMonthError.str intView e)]
  | "setfw" =>
    let m ← getBigInt j
    let (r, c) := setfirstweekdayModule ⟨← getInt j "c0"⟩ m
    let r := match r with
      | .ok () => Json.arr #[toJson "none", .null]
      | .error e => Json.arr #[toJson (decide (e.attr = some m)), encR encS (IllegalWeekdayError.str intView e)]
    return Json.arr #[r, toJson c.raw]
  | "getattr" =>
    let raise ← getBool j "raise"
    let x := moduleGetattr "calendar" (fun w => if raise then .error (.named w.category w.message) else .ok ()) (← getStr j "name")
    return Json.arr #[encL (fun w => Json.arr #[toJson w.message, toJson w.category, toJson w.stacklevel]) x.1, encR toJson x.2]
  | "tab" => runTab j
  | "iter" | "mat" => encIter j
  | "year" =>
    let bad ← getIL j "bad"
    let y ← getInt j "y"
    let w ← getInt j "width"
    let f (_ m : Int) : Py Int := if m ∈ bad then .error (.valueError s!"m{m}") else .ok m
    let S := tieCal (.ok 0)
    let e1 (x : List (List (List (List Int)))) : Json := encL (encL (encL encIL)) x
    let r : Json := match ← getStr j "meth" with
    | "yeardatescalendar" =>
      encR (fun x => e1 (x.map (·.map (·.map (·.map (·.1))))))
        (CB.yeardatescalendar { S with monthdatescalendar := fun y m => (f y m).map (fun m => [[(m, 0, 0)]]) } y w)
    | "yeardays2calendar" =>
      encR (fun x => e1 (x.map (·.map (·.map (·.map (·.1))))))
        (CB.yeardays2calendar { S with monthdays2calendar := fun y m => (f y m).map (fun m => [[(m, 0)]]) } y w)
    | _ => encR e1 (CB.yeardayscalendar { S with monthdayscalendar := fun y m => (f y m).map (fun m => [[m]]) } y w)
    return Json.arr #[r]
  | "init" => do
    let (pos, kw) ← getKw j
    if (← getStr j "cls") == "cal" then return Json.arr #[encR encInst (CalInst.new.initCall pos kw)]
    let hd ← getCVal (jn j "hd")
    return Json.arr #[encR encInst (if ← getBool j "hdgiven" then CalInst.new.demoInit hd pos kw else CalInst.new.demoInit (kwargs := kw))]
  | "demolocale" =>
    let (E, cur) ← getEnv j
    let (pos, kw) ← getKw j
    let hd ← getCVal (jn j "hd")
    let (r, c) := if ← getBool j "hdgiven" then CalInst.new.demoLocaleInit E hd pos kw cur
      else CalInst.new.demoLocaleInit E (kwargs := kw) (cur := cur)
    return pair (encR encInst r) c
  | "locinit" =>
    let (E, cur) ← getEnv j
    let fw ← getCVal (jn j "fwv")
    let loc ← getCVal (jn j "loc")
    let (r, c) := match (← getStr j "cls") == "text", ← getNat j "n" with
      | true, 0 => CalInst.new.localeTextInit E (cur := cur)
      | true, 1 => CalInst.new.localeTextInit E fw (cur := cur)
      | true, _ => CalInst.new.localeTextInit E fw loc cur
      | false, 0 => CalInst.new.localeHtmlInit E (cur := cur)
      | false, 1 => CalInst.new.localeHtmlInit E fw (cur := cur)
      | false, _ => CalInst.new.localeHtmlInit E fw loc cur
    return pair (encR encInst r) c
  | "method" =>
    let (E, cur) ← getEnv j
    let loc ← getCVal (jn j "loc")
    let self : CalInst := { locale := if ← getBool j "noloc" then none else some loc }
    let y ← getInt j "y"
    let m ← getInt j "m"
    let w ← getInt j "width"
    let wy := (jn j "wy").getBool?.toOption
    let sup (N : Names) (k : Int) (l : List Str) : Py Str :=
      let c := N.dayName.headD []
      if k = 13 then .error (.valueError (String.ofList (lit "sup " ++ c))) else .ok (join ['|'] (c :: l))
    let sTm := fun N y m w b => sup N m [tagI y, tagI m, tagI w, tagB b]
    let sHm := fun N y m b => sup N m [tagI y, tagI m, tagB b]
    let (r, c) := match (← getStr j "cls") == "text", (← getStr j "meth") == "wd", wy with
      | true, true, _ => LTC.formatweekday E (fun N d w => sup N d [tagI d, tagI w]) self m w cur
      | true, false, some b => LTC.formatmonthname E sTm self y m w b cur
      | true, false, none => LTC.formatmonthname E sTm self y m w (cur := cur)
      | false, true, _ => LHC.formatweekday E (fun N d => sup N d [tagI d]) self m cur
      | false, false, some b => LHC.formatmonthname E sHm self y m b cur
      | false, false, none => LHC.formatmonthname E sHm self y m (cur := cur)
    return pair (encR encS r) c
  | "default" =>
    let (E, cur) ← getEnv j
    let (r, c) := getDefaultLocale E cur
    return pair (encR toJson r) c
  | "dl" => runDl j
  | "real" =>
    let E := realSys (← getStr j "user")
    let cur ← getStr j "cur"
    let loc ← getCVal (jn j "loc")
    match ← getStr j "op" with
    | "default" => let (r, c) := getDefaultLocale E cur; return pair (encR toJson r) c
    | "run" =>
      let (r, _, c) := (DiffLoc.init loc).run E cur (fun d c => (.ok c, d, c))
      return pair (encR toJson r) c
    | "text" => let (r, c) := CalInst.new.localeTextInit E (.int 3) loc cur; return pair (encR encInst r) c
    | _ => let (r, c) := CalInst.new.localeHtmlInit E (.int 3) loc cur; return pair (encR encInst r) c
  | _ => .error s!"unknown {fn}"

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
  | "loc_get" => some do
    return encPy encS (localizedGet (← getTable j) (← getInt j "i"))
  | "formatstring" => some do
    return encPy encS (formatstringG (← getGenS j "cols") (← getInt j "colwidth") (← getInt j "spacing"))
  | "format" => some do
    return encPy encS (formatG (← getGenS j "cols") (← getInt j "colwidth") (← getInt j "spacing"))
  | "timegm" => some do
    let t ← getIL j "t"
    return encPy toJson (timegmTuple t)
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
  -- `main(args)`: the ints and the hints of difflib are tables of the case
  | "cmd" => some do
    let t ← getIL j "today"
    let gt ← getBool j "gtfail"
    let W : CalArgs.Env Bool := {
      cenv := ⟨fun _ => if gt then .error (.valueError "I/O operation on closed file.") else .ok true, testAnsi⟩, sys := ⟨true, false⟩,
      out := testStdout (← getBool j "nobuf") (← getBool j "nowrite") (← getBool j "wfail"), locale := mainEnv, locName := testLocName, lookup := codecLookup,
      today := (t[0]!, t[1]!, t[2]!) }
    let words (k : String) : Except String (List (List Nat)) := do (← (← field j k).getArr?).toList.mapM fun a => do (← a.getArr?).toList.mapM fun c => c.getNat?
    let argv ← words "argv"
    let intv ← getIL j "intv"
    let ints := (← words "intk").zip intv
    let hints := (← words "hintk").zip (← words "hintv")
    let sys ← getBool j "none"
    let r := CalArgs.main (CalArgs.shell (if sys then argv else []) (fun s => ints.lookup s) (fun s _ => hints.lookup s)) W (if sys then none else some argv) []
    let enc := encMainLog (r.1, match r.2.1 with | .ok _ => .ok () | .error (.user (.exn e)) => .error e | .error (.exit n) => .error (.named "SystemExit" (toString n)) | .error _ => .error (.typeError "bad"))
    return Json.mkObj [("ok", Json.arr #[enc, Json.arr (r.2.2.map fun m => Json.arr (m.map fun c => toJson c).toArray).toArray])]
  | _ => if fn.startsWith "o." then some (runObj ((fn.drop 2).toString) j) else none

end PyLean.CoreLibs.CalStat
