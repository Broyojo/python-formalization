import PyLean.Datetime.T12Diff
import PyLean.Datetime.T13A
import PyLean.Datetime.T13C
import PyLean.Datetime.T14Fromutc

/-!
Differential-testing handler for `T13A`/`T13C` (`"fn": "t13_..."`), used by
difftest/datetime_diff.py: `timedelta / timedelta`, the `%f` and `%Z` replacements of
`strftime`, and the `tzinfo` getters. Outcomes travel as in `T12Diff`.
-/

namespace PyLean.Datetime.T12

open Lean PyLean PyLean.Diff PyLean.Binary64 PyLean.Datetime

/-- A `str.replace` outcome: `["ok", "s"]`, `["ok", 5]` (another type) or a raise. -/
def getReplObj (j : Json) : Except String (Py ReplObj) :=
  getOutcome j fun v => match v.getStr? with
    | .ok s => pure (.str s.toList)
    | .error _ => pure (.other "int")

/-- A `tzname()` result: `null`, `["str", s]`, `["sub", s, repl]` (`repl` null: inherited
`replace`), `["int"]`. -/
def getTznameObj (j : Json) : Except String TznameObj := do
  match j with
  | .null => return .none
  | _ =>
    let tag ← (← j.getArrVal? 0).getStr?
    if tag = "str" then return .str (← (← j.getArrVal? 1).getStr?).toList
    else if tag = "sub" then
      let s := (← (← j.getArrVal? 1).getStr?).toList
      match (← j.getArrVal? 2) with
      | .null => return .strSub s none
      | r => return .strSub s (some (← getReplObj r))
    else return .other "int"

def runT13 (fn : String) (j : Json) : Except String Json := do
  let isC := (j.getObjValAs? String "impl").toOption == some "c"
  match fn with
  | "t13_truediv" =>
    let a ← getDeltaJ (← field j "a")
    let b ← getDeltaJ (← field j "b")
    if isC then return encPy encF64 (truedivDeltaC a b)
    let ov (key : String) (t : Delta) : Except String (Py Int) := do
      match (← field j key) with
      | .null => return .ok t.toUs
      | o => getOutcome o getIntJ
    return encPy encF64 (truedivDeltaPy (← ov "a_us" a) (← ov "b_us" b))
  | "t13_freplace" =>
    let kind ← getStr j "kind"
    let us ← getInt j "us"
    let obj : StrfObj := if kind = "date" then .date
      else if kind = "time" then .time ⟨0, 0, 0, us, 0, none⟩
      else .dt ⟨2020, 1, 1, 0, 0, 0, us, 0, none⟩
    if isC then return Json.mkObj [("ok", toJson (String.ofList (makeFreplacementViewC obj.fView)))]
    let ov : Option (Py Int) ← match (← field j "ov") with
      | .null => pure none
      | o => some <$> getOutcome o getIntJ
    return encPy (fun cs => toJson (String.ofList cs)) (freplacePy ⟨obj, ov⟩)
  | "t13_zrepl" =>
    let aware ← getBool j "aware"
    let call : Py TznameObj ← getOutcome (← field j "tzname") getTznameObj
    let view : TzMemberView := ⟨false, true, aware, if aware then some tzUTC else none⟩
    if isC then
      return encPy (fun cs => toJson (String.ofList cs)) (makeZreplacementObjC view (fun _ => call))
    -- `_wrap_strftime` with the format `'%Z'`: `""` without a tzinfo (`time.tzname()` is `None`),
    -- else the replacement, a non-`str` one rejected by `"".join` (`TypeError`).
    if !aware then return Json.mkObj [("ok", toJson "")]
    let r : Py String := match ZreplPy call with
      | .ok (.str s) => .ok (String.ofList s)
      | .ok (.other ty) => .error (PyExc.typeError s!"~sequence item 0: expected str instance, {ty} found")
      | .error e => .error e
    return encPy (fun (s : String) => toJson s) r
  | "t13_tzget" =>
    let tz : Option Tz := match (j.getObjValAs? Int "tz").toOption with
      | some o => some ⟨1, .timezone (isoDeltaOfUs o) none⟩
      | none => none
    let r := if isC then tzinfoGetC (tzSlotOf tz none).1 (tzSlotOf tz none).2 else tzinfoGetPy tz
    return Json.mkObj [("ok", match r with
      | none => Json.null
      | some t => match t.kind with
        | .timezone d _ => toJson d.toUs
        | _ => Json.null)]
  | "t13_fromutc_sub" =>
    -- `tzinfo.fromutc` in C on a `datetime` or subclass instance (`fromutcObjC`)
    let u ← getOffRet (← field j "u")
    let d0 ← getOffRet (← field j "d0")
    let d1 ← getOffRet (← field j "d1")
    let cb : FuObjCalls := ⟨fun _ => u, fun n _ => if n = 0 then d0 else d1⟩
    let v ← (← (← field j "v").getArr?).toList.mapM getIntJ
    let own ← getBool j "own"
    let dt : DT := ⟨v.getD 0 1, v.getD 1 1, v.getD 2 1, v.getD 3 0, v.getD 4 0, v.getD 5 0, v.getD 6 0,
      v.getD 7 0, some ⟨if own then 5 else 6, .custom 0⟩⟩
    let sub ← getStr j "sub"
    -- a subclass that keeps `datetime.__new__`: `datetime_new` on the arguments
    let plain : SubCall DtAny := fun args kw => match args with
      | [.int y, .int m, .int d, .int h, .int mi, .int s, .int us, tz] =>
        (DtAny.dt 1 ·) <$> datetimeDatetimeImplC y m d h mi s us tz (kw.getD 0)
      | _ => .error .modelFuel
    let ctor : Py Unit ← match (j.getObjVal? "ctor").toOption with
      | some o => getOutcome o fun _ => pure ()
      | none => pure (.ok ())
    let cls : DtType :=
      if sub = "exact" then .base
      else if sub = "str" then .sub 0 (fun _ _ => .ok (.other "str"))
      else if sub = "swap" then .sub 0 (fun _ _ => .ok (.dt 0 ⟨1999, 5, 5, 3, 0, 0, 0, 0, none⟩))
      else if sub = "raise" then .sub 0 (fun _ _ => match ctor with
        | .error e => .error e
        | .ok _ => .ok (.other "NoneType"))
      else .sub 0 plain
    let tyOf : Nat → DtType := fun n => if n = 0 then .base else cls
    match fromutcObjC cb tyOf 5 (.dt cls dt) with
    | none => throw "undefined: the second addition reads a non-datetime"
    | some r =>
      return encPy (fun x : DtAny => match x with
        | .dt ty x => Json.arr #[toJson (if ty = 0 then "datetime" else "D"), toJson x.y, toJson x.m,
            toJson x.d, toJson x.h, toJson x.mi, toJson x.s, toJson x.us, toJson x.fold,
            toJson x.tz.isSome]
        | .other ty => Json.arr #[toJson ty]) r
  | _ => throw s!"unknown fn {fn}"

end PyLean.Datetime.T12
