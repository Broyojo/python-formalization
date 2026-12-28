import PyLean.DiffCore
import PyLean.AsyncioFut.CAll

/-! Handler for `"mod": "asynciofut", "fn": "call"`: `CAll.allTasks` in a world given by tables; the state is the log of the calls and the exact tasks that a call has finished. See `difftest/asyncio_all_diff.py`. -/

namespace PyLean.AsyncioFut.CAll.Diff

open Lean PyLean.Diff PyLean.AsyncioFut.CAll

def nats (j : Json) : Except String (List Nat) := do (← j.getArr?).toList.mapM (·.getNat?)
def fld (j : Json) (k : String) : Json := (j.getObjVal? k).toOption.getD .null
abbrev W := List String × List Nat

def callCase (j : Json) : Except String Json := do
  let objs := (← (← j.getObjVal? "objs").getArr?)
  let o := fun (t : Nat) => objs.getD t .null
  let act := fun (n : String) (t : Nat) (w : W) => ((w.1 ++ [n ++ toString t], match (fld (fld (o t) n) "fin").getNat?.toOption with | some k => k :: w.2 | none => w.2) : W)
  let V : Env W Nat := {
    exact := fun t => (fld (o t) "k").getStr?.toOption == some "exact"
    pending := fun w t => !w.2.contains t
    loopOf := fun _ t => (fld (o t) "loop").getNat?.toOption.getD 0
    done := fun t w => (match (fld (fld (o t) "d") "r").getStr?.toOption with | some "yes" => .ok .yes | some "truthy" => .ok .truthy | some "falsy" => .ok .falsy | _ => .error (100 + t), act "d" t w)
    getLoop := fun t w => (match (fld (fld (o t) "l") "r").getNat?.toOption with | some l => .ok l | none => .error (200 + t), act "l" t w)
    hash := fun t w => (if (fld (fld (o t) "h") "r").getNat?.toOption == some 0 then .ok () else .error (300 + t), act "h" t w)
    running := fun _ => (fld j "running").getNat?.toOption
    eager := fun _ => ((fld j "eager") |> nats).toOption.getD []
    weak := fun _ => ((fld j "weak") |> nats).toOption.getD []
    own := fun _ => ((fld j "own") |> nats).toOption.getD []
    interp := fun _ => ((fld j "dead") |> nats).toOption.getD []
    threads := fun _ => [((fld j "other") |> nats).toOption.getD [], ((fld j "own") |> nats).toOption.getD []] }
  let r := allTasks V (fld j "arg").getNat?.toOption ([], [])
  let res := match r.1 with
    | .ok s => Json.arr #["ok", toJson (s.mergeSort (· ≤ ·))]
    | .error .noLoop => Json.arr #["noloop"]
    | .error (.raised e) => Json.arr #["exc", toJson e]
  return Json.mkObj [("ok", Json.arr #[res, toJson r.2.1])]

end PyLean.AsyncioFut.CAll.Diff
