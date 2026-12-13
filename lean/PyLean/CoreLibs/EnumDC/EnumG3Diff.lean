import PyLean.CoreLibs.EnumDC.EnumG2Diff
import PyLean.CoreLibs.EnumDC.EnumG3

/-! Differential-testing cases `enumdc.e3_*` for `EnumG3.lean`. -/

namespace PyLean.CoreLibs.EnumDC

open Lean PyLean PyLean.Diff

/-- The exception classes of the group-3 cases: `enumdc_E3AE` is a subclass of `AttributeError`. -/
def e3Parent : String → List String
  | "enumdc_E3AE" => ["AttributeError"]
  | c => builtinParent c

/-- A table entry `["ok", o]` or `["exc", cls, msg]`. -/
def decOkExc (t : Json) : Except String (Except (String × String) Nat) := do
  let a ← t.getArr?
  match ← (a.getD 0 .null).getStr? with
  | "ok" => pure (.ok (← (a.getD 1 .null).getNat?))
  | _ => pure (.error (← (a.getD 1 .null).getStr?, ← (a.getD 2 .null).getStr?))

def natPairs (j : Json) : Except String (List (Nat × Nat)) := do
  (← j.getArr?).toList.mapM fun p => do pure (← (← p.getArrVal? 0).getNat?, ← (← p.getArrVal? 1).getNat?)

def runE3 (fn : String) (j : Json) : Except String Json := do
  match fn with
  | "e3_prep" =>
    let (g, rp, _) ← decCG j
    let bases ← natsOf (← field j "bases")
    let objC ← getNat j "object"
    let enumC ← getNat j "enum"
    let noneEnum ← getBool j "none"
    let gat ← (← (← field j "gat").getArr?).toList.mapM decOkExc
    let sm ← natPairs (← field j "sm")
    let P : PrepEnv Unit Nat Nat :=
      { getattrC := fun c _ => match gat.getD c (.error ("AttributeError", "x")) with
          | .ok o => pure o
          | .error (k, m) => throw (.named k m),
        noneO := 0, isNoneC := fun c => noneEnum && c == enumC,
        asSM := fun o => (sm.find? (·.1 == o)).map (·.2), excParent := e3Parent }
    let r := runS (enumPrepareG g (fun c => pure (rp c)) (fun _ => pure "?".toList) objC enumC P "N".toList bases)
    pure (encPy (fun (d : EnumDictO Nat) => toJson [
      toJson (d.items.map fun p => toJson [toJson (String.ofList p.1), toJson p.2]),
      (match d.gen with | some o => toJson o | none => toJson "absent"),
      toJson ((d.clsName.getD []).asString), toJson (d.memberNames.map String.ofList), toJson d.lastValues.length,
      toJson (d.ignore.map String.ofList), toJson d.autoCalled]) r)
  | _ => throw s!"unknown fn enumdc.{fn}"

end PyLean.CoreLibs.EnumDC
