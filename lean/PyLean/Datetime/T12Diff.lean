import PyLean.DiffCore
import PyLean.Datetime.T12A
import PyLean.Datetime.T12B
import PyLean.Datetime.ClsRows
import PyLean.Datetime.TimeProps
import PyLean.Binary64.Dtoa
import PyLean.Datetime.T12C
import PyLean.Datetime.T12E

/-!
Differential-testing handler for the `Lib/_pydatetime.py` rows of `T12*` (`"fn": "t12_..."`),
used by difftest/datetime_t12_diff.py. A fallible callback outcome travels as `["ok", v]` or
`["raise", "<class>", "<message>"]`; a float as its IEEE bits.
-/

namespace PyLean.Datetime.T12

open Lean PyLean PyLean.Diff PyLean.Binary64 PyLean.Datetime

/-- `["ok", v]` decoded by `dec`, or `["raise", cls, msg]`. -/
def getOutcome {α : Type} (j : Json) (dec : Json → Except String α) : Except String (Py α) := do
  let tag ← (← j.getArrVal? 0).getStr?
  if tag = "ok" then return .ok (← dec (← j.getArrVal? 1))
  else
    let cls ← (← j.getArrVal? 1).getStr?
    let msg ← (← j.getArrVal? 2).getStr?
    -- `OverflowError` is a constructor of its own: C's `_PyLong_AsTime_t` matches it
    return .error (if cls = "OverflowError" then .overflowError msg else .named cls msg)

def getIntJ (j : Json) : Except String Int := j.getInt?
def getStrJ (j : Json) : Except String String := j.getStr?

def getDeltaJ (j : Json) : Except String Delta := do
  return ⟨← (← j.getArrVal? 0).getInt?, ← (← j.getArrVal? 1).getInt?, ← (← j.getArrVal? 2).getInt?⟩

/-- A property value: `["i", n]` or `["f", bits]`. -/
def getNum (j : Json) : Except String Num := do
  let tag ← (← j.getArrVal? 0).getStr?
  if tag = "i" then return .int (← (← j.getArrVal? 1).getInt?)
  else return .float (F64.ofBits (← (← j.getArrVal? 1).getNat?))

def encF64 (x : F64) : Json :=
  match float_repr x with
  | some cs => toJson (String.ofList (cs.map Char.ofNat))
  | none => toJson "?"

def encReduced (r : Reduced Int) : Json :=
  let enc : RObj Int → Json
    | .item a => Json.arr #[toJson "item", toJson a]
    | .tuple l => Json.arr #[toJson "tuple", toJson l]
    | .self_ => Json.arr #[toJson "self"]
  Json.arr #[toJson r.1, Json.arr (r.2.map enc).toArray]

/-- A `utcoffset()`/`dst()` outcome: `["ok", null]`, `["ok", us]` (a timedelta of that many
microseconds) or a raise. -/
def getOffRet (j : Json) : Except String (Py OffRet) :=
  getOutcome j fun v => match v with
    | .null => pure .none
    | v => do return .delta (isoDeltaOfUs (← v.getInt?))

/-- A `tzname()` outcome: `["ok", null]`, `["ok", "s"]`, `["ok", 5]` (an int) or a raise. -/
def getNameRet (j : Json) : Except String (Py NameRet) :=
  getOutcome j fun v => match v with
    | .null => pure .none
    | .str s => pure (.str s)
    | _ => pure (.other "int")

/-- The `tzinfo` of a case: `null`, `["tz", offset_us, name]` (a `timezone`) or
`["custom", utcoffset, dst, tzname]` (a subclass whose methods ignore their argument). -/
def getTzSpec (j : Json) : Except String (TzEnv × Option Tz) := do
  match j with
  | .null => return (emptyEnv, none)
  | _ =>
    let tag ← (← j.getArrVal? 0).getStr?
    if tag = "tz" then
      let off ← (← j.getArrVal? 1).getInt?
      let name : Option String := ((← j.getArrVal? 2).getStr?).toOption
      return (emptyEnv, some ⟨1, .timezone (isoDeltaOfUs off) name⟩)
    else
      let u ← getOffRet (← j.getArrVal? 1)
      let d ← getOffRet (← j.getArrVal? 2)
      let n ← getNameRet (← j.getArrVal? 3)
      return (⟨fun _ _ => u, fun _ _ => d, fun _ _ => n, fun _ => "C"⟩, some ⟨2, .custom 1⟩)

/-- The difftest's stand-in for the C library's `strftime`: the real `%G` answer for `"%G"`,
`ValueError('fake')` for a format holding `!`, else `LIB(<format>)` and the tuple. -/
def fakeLib (gyear : Int) : StrfLib := fun nf tt =>
  if nf = "%G".toList then .ok (toString gyear)
  else if '!' ∈ nf then .error (.named "ValueError" "fake")
  else .ok ("LIB(" ++ String.ofList nf ++ ")" ++ ",".intercalate (tt.map toString))

def getTuple (j : Json) : Except String TimeTuple := do (← j.getArr?).toList.mapM getIntJ

/-- The difftest's C library (glibc: `EOVERFLOW` when `tm_year` does not fit an `int`): UTC `gmtime`, and a `localtime` with one transition at `t0` from
offset `o1` to `o2` (the generated TZif file). `warn`: `"error"` raises the warning,
`"record"` reports its frame and text as `RuntimeError` (the harness does the same). -/
def tsEnvOf (j : Json) : Except String TsEnv := do
  let z ← (← field j "zone").getArr?
  let o1 ← z[0]!.getInt?
  let o2 ← z[1]!.getInt?
  let t0 ← z[2]!.getInt?
  let leap := (z[3]?.bind fun v => (v.getInt?).toOption).getD 0
  let mode ← (← field j "warn").getStr?
  let warn : String → Int → Py Unit := fun msg k =>
    if mode = "error" then .error (.named "DeprecationWarning" msg)
    else .error (.named "RuntimeError" s!"{k}:{msg}")
  if leap = 1 then
    -- the leap-second zone: one leap record at 78796800 (glibc applies it to gmtime too)
    let f : Int → Py (List Int) := fun n =>
      if n = 78796800 then .ok [1972, 6, 30, 23, 59, 60] else glibcGm (if n > 78796800 then n - 1 else n)
    return ⟨f, f, warn⟩
  return ⟨glibcGm, fun n => glibcGm (n + if n < t0 then o1 else o2), warn⟩

/-- A `__float__`/`__index__` result: `["exact", v]`, `["sub", v, type]` or `["wrong", type]`. -/
def getDunRes {α : Type} (dec : Json → Except String α) (j : Json) : Except String (DunRes α) := do
  let tag ← (← j.getArrVal? 0).getStr?
  if tag = "exact" then return .exact (← dec (← j.getArrVal? 1))
  else if tag = "sub" then return .sub (← dec (← j.getArrVal? 1)) (← (← j.getArrVal? 2).getStr?)
  else return .wrong (← (← j.getArrVal? 1).getStr?)

def getF64J (j : Json) : Except String F64 := do return F64.ofBits (← j.getNat?)

/-- A timestamp: `["i", n]`, `["f", bits]`, `["o", type]` (no `__float__`/`__index__`) or
`["o", tp_name, qualified name, __float__ outcome or null, __index__ outcome or null]`. -/
def getTs (j : Json) : Except String TsArg := do
  let tag ← (← j.getArrVal? 0).getStr?
  if tag = "i" then return .int (← (← j.getArrVal? 1).getInt?)
  else if tag = "f" then return .float (F64.ofBits (← (← j.getArrVal? 1).getNat?))
  else
    let a ← j.getArr?
    if a.size = 2 then return .other (← (← j.getArrVal? 1).getStr?)
    let flt : Option (Py (DunRes F64)) ← match ← j.getArrVal? 3 with
      | .null => pure none
      | v => some <$> getOutcome v (getDunRes getF64J)
    let idx : Option (Py (DunRes Int)) ← match ← j.getArrVal? 4 with
      | .null => pure none
      | v => some <$> getOutcome v (getDunRes getIntJ)
    return .obj (← (← j.getArrVal? 1).getStr?) (← (← j.getArrVal? 2).getStr?) flt idx

def encDT (x : DT) : Json :=
  Json.arr #[toJson x.y, toJson x.m, toJson x.d, toJson x.h, toJson x.mi, toJson x.s, toJson x.us, toJson x.fold]

/-- A `timedelta` argument: `["i", n]`, `["f", bits]` or `["o", type name]`. -/
def getTdArg (j : Json) : Except String TdNum := do
  let tag ← (← j.getArrVal? 0).getStr?
  if tag = "i" then return .int (← (← j.getArrVal? 1).getInt?)
  else if tag = "f" then return .float (F64.ofBits (← (← j.getArrVal? 1).getNat?))
  else return .other (← (← j.getArrVal? 1).getStr?)

def runT12 (fn : String) (j : Json) : Except String Json := do
  let isC := (j.getObjValAs? String "impl").toOption == some "c"
  match fn with
  | "t12_td" =>
    let a ← (← field j "args").getArr?
    let args ← a.toList.mapM fun x => match x with
      | .null => pure none
      | v => some <$> getTdArg v
    let g (i : Nat) : Option TdNum := args.getD i none
    let p (i : Nat) : TdNum := (g i).getD (.int 0)
    let r := if isC then deltaNumC (g 0) (g 1) (g 2) (g 3) (g 4) (g 5) (g 6)
      else deltaNumPy (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6)
    return encPy (fun (d : Delta) => Json.arr #[toJson d.days, toJson d.seconds, toJson d.us]) r
  | "t12_total" =>
    let t ← getDeltaJ (← field j "td")
    if isC then return encPy encF64 (totalSecondsC t)
    let prop (key : String) (v : Num) : Except String (Py Num) := do
      match (← field j key) with
      | .null => return .ok v
      | o => getOutcome o getNum
    let p : TdProps := ⟨← prop "p_days" (.int t.days), ← prop "p_seconds" (.int t.seconds),
      ← prop "p_us" (.int t.us)⟩
    return encPy encF64 (totalSecondsPy p)
  | "t12_isored" =>
    let items ← (← field j "items").getArr?
    let items ← items.toList.mapM getIntJ
    if isC then
      return encPy encReduced (isoReduceC (items.getD 0 0) (items.getD 1 0) (items.getD 2 0))
    let t : Py (List Int) ← match (← field j "iter") with
      | .null => pure (.ok items)
      | o => getOutcome o (fun a => do (← a.getArr?).toList.mapM getIntJ)
    return encPy encReduced (isoReducePy t)
  | "t12_tzsub" =>
    let sn ← (← field j "setnames").getArr?
    let sn ← sn.toList.mapM (fun s => match s with
      | .null => pure none
      | o => some <$> getOutcome o (fun _ => pure ()))
    let kw ← (← field j "kw").getArr?
    let kw ← kw.toList.mapM getStrJ
    let r := if isC then classStmtTzC sn kw else classStmtTzPy sn kw
    return encPy (fun _ => Json.null) r
  | "t12_tzrepr" =>
    let isUtc ← getBool j "is_utc"
    let off ← getDeltaJ (← field j "offset")
    let offRepr : Py String ← match (← field j "off_repr") with
      | .null => pure (.ok off.repr)
      | o => getOutcome o getStrJ
    let name : Option (Py String) ← match (← field j "name") with
      | .null => pure none
      | n => do
        let s ← n.getStr?
        match (← field j "name_repr") with
        | .null => pure (some (.ok (strRepr s)))
        | o => some <$> getOutcome o getStrJ
    let module := (j.getObjValAs? String "module").toOption.getD "datetime"
    let r := if isC then tzReprC isUtc offRepr name
      else tzReprPy ⟨isUtc, module, "timezone", offRepr, name⟩
    return encPy (fun s => toJson s) r
  | "t12_dstrf" =>
    let v ← (← field j "v").getArr?
    let v ← v.toList.mapM getIntJ
    let (env, tz) ← getTzSpec (← field j "tz")
    let fmt := (← getStr j "fmt").toList
    let gyear ← getInt j "gyear"
    let norm ← getBool j "norm"
    let s : DSelf := if (← getStr j "kind") = "date" then .date (v.getD 0 1) (v.getD 1 1) (v.getD 2 1)
      else .dt ⟨v.getD 0 1, v.getD 1 1, v.getD 2 1, v.getD 3 0, v.getD 4 0, v.getD 5 0, v.getD 6 0, 0, tz⟩
    let tt : Py TimeTuple ← match (← field j "tt_override") with
      | .null => pure (if isC then
          (match s with
           | .date y m d => .ok (dateTimetupleC y m d)
           | .dt x => dtTimetupleC env x)
          else s.timetuplePy env)
      | o => getOutcome o getTuple
    let r := if isC then dateStrftimeWholeC env (fakeLib gyear) s tt fmt gyear norm
      else dateStrftimeWholePy env (fakeLib gyear) s tt fmt gyear norm
    return encPy (fun s => toJson s) r
  | "t12_tstrf" =>
    let v ← (← field j "v").getArr?
    let v ← v.toList.mapM getIntJ
    let (env, tz) ← getTzSpec (← field j "tz")
    let fmt := (← getStr j "fmt").toList
    let gyear ← getInt j "gyear"
    let norm ← getBool j "norm"
    let t : TM := ⟨v.getD 0 0, v.getD 1 0, v.getD 2 0, v.getD 3 0, 0, tz⟩
    let r := if isC then timeStrftimeWholeC env (fakeLib gyear) t fmt gyear norm
      else timeStrftimeWholePy env (fakeLib gyear) t fmt gyear norm
    return encPy (fun s => toJson s) r
  | "t12_fromutc" =>
    let u ← getOffRet (← field j "u")
    let d0 ← getOffRet (← field j "d0")
    let d1 ← getOffRet (← field j "d1")
    let cb : FuCalls := ⟨fun _ => u, fun n _ => if n = 0 then d0 else d1⟩
    let arg : FuArg ← match (← field j "v") with
      | .null => pure .other
      | va => do
        let v ← (← va.getArr?).toList.mapM getIntJ
        let own ← getBool j "own"
        pure (.dt ⟨v.getD 0 1, v.getD 1 1, v.getD 2 1, v.getD 3 0, v.getD 4 0, v.getD 5 0, v.getD 6 0,
          v.getD 7 0, some ⟨if own then 5 else 6, .custom 0⟩⟩)
    let r := if isC then fromutcC cb 5 arg else fromutcPy cb 5 arg
    return encPy (fun x : DT => Json.arr #[toJson x.y, toJson x.m, toJson x.d, toJson x.h, toJson x.mi,
      toJson x.s, toJson x.us, toJson x.fold]) r
  | "t12_fromts" =>
    let env ← tsEnvOf j
    let t ← getTs (← field j "tsm")
    let fu ← getOutcome (← field j "fu") fun _ => pure ()
    let fromutc : DT → Py DT := fun x => do fu; return x
    let kind ← (← field j "kind").getStr?
    let tzj ← field j "tz"
    let tzs : Option String := (tzj.getStr?).toOption
    let tz : TzArg := match tzs with
      | none => .none_
      | some "tz" => .tz 7
      | some ty => .other ty
    let r := if kind = "utc" then
        (if isC then utcfromtimestampC env t else utcfromtimestampPy env fromutc t)
      else if isC then fromtimestampC env fromutc t tz else fromtimestampPy env fromutc t tz
    return encPy encDT r
  | "t12_tstamp" =>
    let env ← tsEnvOf j
    let v ← (← (← field j "v").getArr?).toList.mapM getIntJ
    let (tzenv, tz) ← getTzSpec (← field j "tz")
    let self : DT := ⟨v.getD 0 1, v.getD 1 1, v.getD 2 1, v.getD 3 0, v.getD 4 0, v.getD 5 0, v.getD 6 0,
      v.getD 7 0, tz⟩
    let r := if isC then timestampC tzenv env self else timestampPy tzenv env self
    return encPy encF64 r
  | _ => throw s!"unknown fn {fn}"

end PyLean.Datetime.T12
