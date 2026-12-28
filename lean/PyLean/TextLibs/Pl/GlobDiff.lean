import PyLean.DiffCore
import PyLean.TextLibs.Pl.GlobTree

/-! `plg.glob` difftest cases, see difftest/textlibs_pathglob.py -/

namespace PyLean.TextLibs.PlGlob

open Lean PyLean PyLean.Diff

def natsOf (j : Json) : Except String T := do (← j.getArr?).toList.mapM (·.getNat?)
def kindOf (j : Json) : Except String Kind := do
  let a ← j.getArr?
  match a.getD 0 .null with
  | .str "d" =>
    let kids ← (← (a.getD 3 .null).getArr?).toList.mapM fun k => do let k ← k.getArr?; pure (← natsOf (k.getD 0 .null), ← (k.getD 1 .null).getNat?)
    return .dir (← (a.getD 1 .null).getBool?) (← (a.getD 2 .null).getBool?) kids (← (a.getD 4 .null).getNat?)
  | .str "l" => return .link (a.getD 1 .null).getNat?.toOption
  | _ => return .file
def runG (j : Json) : Except String Json := do
  let nodes := (← (← (← field j "nodes").getArr?).toList.mapM kindOf).toArray
  let fs : FS := ⟨fun i => nodes.getD i .file, ← (← field j "root").getNat?, ← (← field j "cwd").getNat?⟩
  let c := match ← field j "case" with | .bool b => some b | _ => none
  match pathGlob 100000 fs (← natsOf (← field j "self")) (← natsOf (← field j "pat")) c (← (← field j "links").getBool?) with
  | .error (c, m) => return Json.mkObj [("exc", toJson c), ("msg", Json.arr (m.map toJson).toArray)]
  | .ok none => return toJson "fuel"
  | .ok (some l) => return Json.mkObj [("ok", Json.arr (l.map fun p => Json.arr (p.map toJson).toArray).toArray)]
end PyLean.TextLibs.PlGlob
