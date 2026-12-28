import PyLean.DiffCore
import PyLean.CoreLibs.EnumDC.EnumMend

/-! Handler of `enumdc.mend_names`, for difftest/mend3_enum_diff.py: `E[name]` and `len(E)` for a class statement whose lines are plain. -/

namespace PyLean.CoreLibs.EnumDC.Mend

open Lean PyLean PyLean.CoreLibs.EnumDC

def valueOf (j : Json) : Except String EV := do
  match j with
  | .str s => return .atom (.str s)
  | .arr a => return .tup (← a.toList.mapM fun x => do return .int (← x.getInt?))
  | _ =>
    if let .ok i := j.getInt? then return .atom (.int i)
    if let .ok i := j.getObjVal? "obj" then return .atom (.obj (← i.getNat?))
    if let .ok i := j.getObjVal? "list" then return .atom (.list (← i.getNat?))
    if let .ok i := j.getObjVal? "nonmember" then return .nonmember (.atom (.int (← i.getInt?)))
    return .descr 0

/-- `"not plain"`, or the length and for each key the name of the member or the class of the exception. -/
def runNames (j : Json) : Except String Json := do
  let cls := (← (← j.getObjVal? "cls").getStr?).toList
  let body ← (← (← j.getObjVal? "body").getArr?).toList.mapM fun p => do
    let a ← p.getArr?
    return ((← (a.getD 0 .null).getStr?).toList, ← valueOf (a.getD 1 .null))
  if !(decide (body.map Prod.fst).Nodup && body.all fun p => PlainName cls p.1 && plainValue p.2) then return Json.mkObj [("ok", "not plain")]
  let keys ← (← (← j.getObjVal? "keys").getArr?).toList.mapM fun k => do return (← k.getStr?).toList
  match ({} : EClass).build body with
  | .error e => return Json.mkObj [("exc", e.className)]
  | .ok c => return Json.mkObj [("ok", Json.arr #[toJson c.len, Json.arr (keys.map fun k => match c.getItem k with
      | .ok m => toJson ["ok", String.ofList m]
      | .error e => toJson [e.className, String.ofList k]).toArray])]

end PyLean.CoreLibs.EnumDC.Mend
