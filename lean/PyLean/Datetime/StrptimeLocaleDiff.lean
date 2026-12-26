import PyLean.Datetime.StrptimeLocale
import PyLean.Datetime.DiffObj
import PyLean.Datetime.StrptimeWholeDiff

/-!
Differential-testing handler for `LocaleTime`, `_findall`, `_fixmonths` and `_strptime_time`
(`difftest/datetime_strptime_diff.py`, `fn` prefixed `slt_`). Strings are lists of code points.
The environment travels as tables: the `time.strftime` calls `LocaleTime` made (format, tuple,
result), the `calendar` names by index, the `_getlang()` results in call order, the `tzset`
outcome, the two readings of `time.tzname`/`time.daylight`, and the frozenset orders of the
process. A call outside the tables is a harness error, so it shows as a mismatch.
-/

namespace PyLean.Datetime.StrpLoc

open Lean PyLean PyLean.Diff

def decS (j : Json) : Except String S := do
  (← j.getArr?).toList.mapM (·.getNat?)

def decSList (j : Json) : Except String (List S) := do
  (← j.getArr?).toList.mapM decS

def decExc (j : Json) : Except String PyExc := do
  let cls ← getStr j "exc"
  let msg ← getStr j "msg"
  return match cls with
    | "ValueError" => .valueError msg
    | "TypeError" => .typeError msg
    | "IndexError" => .indexError msg
    | "KeyError" => .keyError msg
    | "OverflowError" => .overflowError msg
    | c => .named c msg

/-- `{"ok": v}` or `{"exc": cls, "msg": m}`. -/
def decRes {α : Type} (dec : Json → Except String α) (j : Json) : Except String (Py α) :=
  match j.getObjVal? "ok" with
  | .ok v => (.ok : α → Py α) <$> dec v
  | .error _ => (.error : PyExc → Py α) <$> decExc j

def missing {α : Type} (what : String) : Py α := .error (.named "HarnessMissing" what)

def decOptS (j : Json) : Except String (Option S) :=
  match j with
  | .null => .ok none
  | v => some <$> decS v

def decPair (j : Json) : Except String (S × S) := do
  let a ← j.getArr?
  return (← decS (a.getD 0 .null), ← decS (a.getD 1 .null))

def decEnv (j : Json) : Except String Env := do
  let sf ← (← (← field j "sf").getArr?).toList.mapM fun e => do
    let a ← e.getArr?
    let f ← decS (a.getD 0 .null)
    let tt ← (← (a.getD 1 .null).getArr?).toList.mapM (·.getInt?)
    let r ← decRes decS (a.getD 2 .null)
    return (f, tt, r)
  let names (k : String) : Except String (List (Py S)) := do
    (← (← field j k).getArr?).toList.mapM (decRes decS)
  let da ← names "da"; let dn ← names "dn"; let ma ← names "ma"; let mn ← names "mn"
  let lang ← (← (← field j "lang").getArr?).toList.mapM (decRes fun v => do
    let a ← v.getArr?
    return (← decOptS (a.getD 0 .null), ← decOptS (a.getD 1 .null)))
  let tzset ← decRes (fun _ => .ok ()) (← field j "tzset")
  let orders ← (← (← field j "orders").getArr?).toList.mapM decSList
  return {
    strftime := fun f tt => match sf.find? (fun e => e.1 == f && e.2.1 == tt) with
      | some e => e.2.2
      | none => missing s!"strftime {f} {tt}"
    dayAbbr := fun i => da.getD i (missing "day_abbr")
    dayName := fun i => dn.getD i (missing "day_name")
    monthAbbr := fun i => ma.getD i (missing "month_abbr")
    monthName := fun i => mn.getD i (missing "month_name")
    getlang := fun i => lang.getD i (missing "getlang")
    tzset := tzset
    tzname0 := ← decPair (← field j "tz0")
    daylight0 := ← getInt j "dl0"
    tzname1 := ← decPair (← field j "tz1")
    daylight1 := ← getInt j "dl1"
    setOrder := fun xs => match orders.find? (fun o => o.isPerm xs) with
      | some o => o
      | none => xs }

def encS (s : S) : Json := toJson s
def encSList (xs : List S) : Json := Json.arr (xs.map encS).toArray

def encAlt : Alt → Json
  | .tup xs => Json.mkObj [("t", "tup"), ("v", encSList xs)]
  | .lst xs => Json.mkObj [("t", "lst"), ("v", encSList xs)]
  | .none => Json.mkObj [("t", "none")]

def encTzOut (t : TzOut) : Json :=
  Json.arr #[encS t.tzname.1, encS t.tzname.2, toJson t.daylight, encSList t.noSaving, encSList t.hasSaving]

def encDT (d : DTOut) : Json := Json.arr #[encS d.dateTime, encS d.date, encS d.time, encS d.timeAmpm]

def encOptS : Option S → Json
  | none => Json.null
  | some s => encS s

def encLT (l : LT) : Json :=
  Json.mkObj [("lang", Json.arr #[encOptS l.lang.1, encOptS l.lang.2]), ("aw", encSList l.aWeekday),
    ("fw", encSList l.fWeekday), ("am", encSList l.aMonth), ("fm", encSList l.fMonth),
    ("ap", encSList l.amPm), ("alt", encAlt l.alt), ("tz", encTzOut l.tz), ("dt", encDT l.dt)]

def decAlt (j : Json) : Except String Alt := do
  match ← getStr j "t" with
  | "tup" => .tup <$> decSList (← field j "v")
  | "lst" => .lst <$> decSList (← field j "v")
  | _ => pure .none

def encFmt : Option (List S × S) → Json
  | none => Json.null
  | some (l, f) => Json.arr #[encSList l, encS f]

def encItem : TItem → Json
  | .int v => toJson v
  | .str s => toJson s
  | .none => Json.null

def runSlt (fn : String) (j : Json) : Except String Json := do
  match fn with
  | "slt_findall" => return encPy toJson (findallPy (← decS (← field j "h")) (← decS (← field j "n")))
  | "slt_fix" => return encPy encSList (fixMonthsPy (← decSList (← field j "months")))
  | "slt_init" => return encPy encLT (initLT (← decEnv (← field j "env")))
  | "slt_weekday" => return encPy (fun p => Json.arr #[encSList p.1, encSList p.2]) (calcWeekday (← decEnv (← field j "env")))
  | "slt_month" => return encPy (fun p => Json.arr #[encSList p.1, encSList p.2]) (calcMonth (← decEnv (← field j "env")))
  | "slt_ampm" => return encPy encSList (calcAmPm (← decEnv (← field j "env")))
  | "slt_alt" => return encPy encAlt (calcAltDigits (← decEnv (← field j "env")))
  | "slt_tz" => return encPy encTzOut (calcTimezone (← decEnv (← field j "env")))
  | "slt_fmt_month" =>
    let env ← decEnv (← field j "env")
    return encPy encFmt (findMonthFormat env (← decSList (← field j "f")) (← decSList (← field j "a")) (← decS (← field j "d")))
  | "slt_fmt_weekday" =>
    let env ← decEnv (← field j "env")
    return encPy encFmt (findWeekdayFormat env (← decSList (← field j "f")) (← decSList (← field j "a")) (← decS (← field j "d")))
  | "slt_dt" =>
    let env ← decEnv (← field j "env")
    let fw ← decSList (← field j "fw"); let aw ← decSList (← field j "aw")
    let fm ← decSList (← field j "fm"); let am ← decSList (← field j "am")
    let ap ← decSList (← field j "ap"); let alt ← decAlt (← field j "alt")
    let tz ← (← (← field j "tz").getArr?).toList.mapM decSList
    let st : DTIn := ⟨fw, aw, fm, am, ap, alt, tz⟩
    return encPy encDT (calcDateTime env st)
  | "slt_struct" =>
    let lt ← decLocale (← field j "lt"); let found ← decFound (← field j "found")
    let colonZ : Option (Option String) := found.lookup "colon_z"
    let data ← (← (← field j "data").getArr?).toList.mapM fun x => do return Char.ofNat (← x.getNat?)
    return encPy (fun xs => Json.arr (xs.map encItem).toArray)
      (strptimeTimeStruct lt data (← getNat j "end") found colonZ)
  | "slt_whole" => return Json.mkObj [("ok", ← StrpTape.runWhole j)]
  | "slt_seq" =>
    return Json.mkObj [("ok", toJson (seqToRE (← getStrList (← field j "xs")) (← getStr j "d")
      (← match ← field j "alt" with
        | .null => pure none
        | a => some <$> a.getStr?)))]
  | "slt_julian" => return encPy toJson (calcJulianFromUorW (← getInt j "y") (← getInt j "w") (← getInt j "d") (← getBool j "mon"))
  | "slt_parse_tz" =>
    let name ← match ← field j "name" with
      | .null => pure none
      | a => some <$> a.getStr?
    return encPy encTzFull (parseTz name (← getInt j "g") (← getInt j "u"))
  | other => throw s!"unknown fn {other}"

end PyLean.Datetime.StrpLoc
