import PyLean.TextLibs.Sh.Diff
import PyLean.CoreLibs.EmailRest.MsgWorld

/-! `emailrest.*` difftest cases, see difftest/corelibs_emailrest.py -/

namespace PyLean.CoreLibs.EmailRest

open Lean PyLean PyLean.Diff
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (cs)

def jT (t : T) : Json := .str (String.ofList (t.map Char.ofNat))
partial def jV : Val → Json
  | .str t => jT t
  | .lst l => .arr (l.map jV).toArray
  | v => match unref v with | some i => toJson i | none => .null
def jM (m : Msg) : Json := .arr #[match m.unix with | some t => jT t | none => .null, .arr (m.heads.map fun p => .arr #[jT p.1, jT p.2]).toArray, jV m.payload, jV m.pre, jV m.epi, .arr (m.defects.map fun d => .arr #[.str d.1, jT d.2]).toArray, jT m.dtype]
def strs (j : Json) (k : String) : Except String (List T) := do (← (← field j k).getArr?).toList.mapM fun x => do return cs (← x.getStr?)
def handler : Handler := fun fn j => match fn with
  | "parsed" => some do
    match parsed simpleKinds 400 8 (← strs j "pieces") with
    | some l => return Json.mkObj [("ok", .arr (l.map jM).toArray)]
    | none => return Json.mkObj [("exc", "none"), ("msg", "")]
  | "params" => some do
    let l ← strs j "sets"
    let rec two : List T → List (T × T) | a :: b :: r => (a, b) :: two r | _ => []
    match writeRead 400 (two l) (cs (← getStr j "name")) with
    | .ok v => return Json.mkObj [("ok", jV v)]
    | .error _ => return Json.mkObj [("exc", "none"), ("msg", "")]
  | _ => none
end PyLean.CoreLibs.EmailRest
