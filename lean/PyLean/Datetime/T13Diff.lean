import PyLean.Datetime.T12Diff
import PyLean.Datetime.T13A
import PyLean.Datetime.T13C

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
  | _ => throw s!"unknown fn {fn}"

end PyLean.Datetime.T12
