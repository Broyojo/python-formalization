import PyLean.DiffCore
import PyLean.Datetime.T12A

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
  else return .error (.named (← (← j.getArrVal? 1).getStr?) (← (← j.getArrVal? 2).getStr?))

def getIntJ (j : Json) : Except String Int := j.getInt?
def getStrJ (j : Json) : Except String String := j.getStr?

def getDeltaJ (j : Json) : Except String Delta := do
  return ⟨← (← j.getArrVal? 0).getInt?, ← (← j.getArrVal? 1).getInt?, ← (← j.getArrVal? 2).getInt?⟩

/-- A property value: `["i", n]` or `["f", bits]`. -/
def getNum (j : Json) : Except String Num := do
  let tag ← (← j.getArrVal? 0).getStr?
  if tag = "i" then return .int (← (← j.getArrVal? 1).getInt?)
  else return .float (F64.ofBits (← (← j.getArrVal? 1).getNat?))

def encF64 (x : F64) : Json := toJson x.bits

def encReduced (r : Reduced Int) : Json :=
  let enc : RObj Int → Json
    | .item a => Json.arr #[toJson "item", toJson a]
    | .tuple l => Json.arr #[toJson "tuple", toJson l]
    | .self_ => Json.arr #[toJson "self"]
  Json.arr #[toJson r.1, Json.arr (r.2.map enc).toArray]

def runT12 (fn : String) (j : Json) : Except String Json := do
  let isC := (j.getObjValAs? String "impl").toOption == some "c"
  match fn with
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
  | _ => throw s!"unknown fn {fn}"

end PyLean.Datetime.T12
