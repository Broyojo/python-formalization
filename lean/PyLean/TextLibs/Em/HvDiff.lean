import PyLean.TextLibs.EmailDiff
import PyLean.TextLibs.Em.HvMsg

/-! `emh.*` difftest cases, see difftest/textlibs_email_hv.py -/

namespace PyLean.TextLibs.Email

open Lean PyLean PyLean.Diff

def kvJ : KV → Json
  | .defs l => Json.arr (l.map defectJ).toArray
  | .tree t => tokJ t
  | .text s => strJ s
  | .num (some a) => avJ a
  | _ => Json.null
def kwJ (k : Kw) : Json := Json.mkObj [("ok", Json.arr #[Json.arr (k.1.map fun x => Json.arr #[toJson x.1, kvJ x.2]).toArray, match k.2 with | some e => excJ e | none => Json.null])]
def runHv (fn : String) (j : Json) : Except String Json := do
  let cfg ← cfgJ j
  let v ← natsJ (← field j "v")
  let n := 8 * v.length + 64
  let d0 := (← (← (← field j "d0").getArr?).toList.mapM natsJ).map fun m => (⟨"HeaderDefect", m⟩ : Defect)
  match fn with
  | "emh.mv" => return kwJ (mvParse cfg n v d0)
  | "emh.un" => return kwJ (unstrParse cfg n v d0)
  | "emh.cte" => return kwJ (cteParse cfg n v d0)
  | "emh.mid" => return kwJ (midParse cfg n v d0)
  | "emh.ref" => return kwJ (refParse cfg n v d0)
  | _ => throw "unknown"
end PyLean.TextLibs.Email
