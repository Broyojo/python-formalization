import PyLean.CoreLibs.Gta.Diff
import PyLean.CoreLibs.Smb.Real

/-! Difftest of Smb, difftest/corelibs_smb.py: the answer, the bytes of the object behind its head, the exception that is set, and what was called -/

namespace PyLean.CoreLibs.Smb.Diff

open Lean PyLean PyLean.Diff
open PyLean.CoreLibs.Gta.Real PyLean.CoreLibs.Gta.Diff

def show_ (n : Nat) : Smb.Val Gta.Real.O → String
  | .int i => s!"int {i}" | .bool b => s!"bool {b}" | .float x => s!"float {x.bits}" | .str t => s!"str {t.map Char.toNat}" | .obj o => showO n o
def step (G : Cfg) (strs : List Gta.B) (tab : List Gta.Real.Val) (o : Json) : X String := do
  let g (k : String) : Json := (o.getObjVal? k).toOption.getD .null
  let n (k : String) : X Nat := (g k).getNat?
  match ← (g "op").getStr? with
  | "ncmp" => return s!"{mystrnicmp_ (← nats (g "a")) (← nats (g "b")) (← int? (g "size"))}"
  | "icmp" => return s!"{mystricmp_ (← nats (g "a")) (← nats (g "b"))}"
  | op =>
    let W := Smb.Real.world G strs
    let s : Gta.Real.R := { cur := (← orNull Json.getNat? (g "cur")).map .out, mem := [(0, .room (← nats (g "mem")))], out := { tab := tab } }
    let ob : Ob Gta.Real.O := ⟨← n "self", ← n "size", ← n "item"⟩
    let m : Member := ⟨← text (g "name"), ← n "type", ← n "offset", ← n "flags"⟩
    let fin (r : String) (s : Gta.Real.R) : String := s!"{r} {(raw s).drop 24} {exc s.cur} {s.out.log.reverse}"
    if op = "get" then
      let (r, s) := getOne_ W ob m s
      return fin (match r with | none => "NULL" | some v => show_ tab.length v) s
    else if op = "set" then
      let (r, s) := setOne_ W ob m (← orNull Json.getNat? (g "v")) s
      return fin (if r then "0" else "-1") s
    else throw op
def go (j : Json) : X Json := do
  let arr (k : String) : X (List Json) := do return (← (← j.getObjVal? k).getArr?).toList
  let G : Cfg := { names := ← (← arr "names").mapM text, error := ← (← j.getObjVal? "error").getBool? }
  let tab ← (← arr "vals").mapM val
  let strs ← (← arr "strs").mapM nats
  return Json.mkObj [("ok", .arr ((← (← arr "ops").mapM (step G strs tab)).toArray.map .str))]
def handler : Handler := fun fn j => if fn = "run" then some (go j) else none
end PyLean.CoreLibs.Smb.Diff
