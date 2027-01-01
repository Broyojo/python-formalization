import PyLean.DiffCore
import PyLean.CoreLibs.Cdl.Model

/-! Difftest of Cdl, in difftest/corelibs_cmk.py -/

namespace PyLean.CoreLibs.Cdl.Diff
open Lean PyLean PyLean.Diff
/-- What is told: each call. The fields go by their names. -/
def go (fn : String) (j : Json) : Except String Json := do
  if fn ≠ "dealloc" then throw "?"
  let strs (k : String) : Except String (List String) := do (← (← j.getObjVal? k).getArr?).toList.mapM (·.getStr?)
  let extra ← match ← j.getObjVal? "extra" with | .null => pure none | x => some <$> (← x.getArr?).toList.mapM (·.getNat?)
  let funcs ← (← (← j.getObjVal? "funcs").getArr?).mapM (·.getBool?)
  let keep ← (← j.getObjVal? "keep").getBool?
  let weak ← strs "weak"
  let seen ← strs "seen"
  let late ← (← j.getObjVal? "late").getBool?
  let W : World String Nat Nat (Array String) := {
    destroy := fun g co s => ({ co with weak := co.weak || late }, if keep then 2 else 1, s.push s!"destroy {g}")
    clearVersion := fun _ s => s
    freefunc := fun i _ => if funcs.getD i false then some i else none
    free := fun f x s => s.push s!"free {f} {x}"
    drop := fun o s => if seen.contains o then s.push o else s
    clearWeak := fun s => weak.foldl Array.push (if late then s.push "late" else s) }
  let co : Co String Nat := { version := 0, extra := extra, consts := some "consts", names := some "names", lnames := some "lnames", lkinds := some "lkinds", filename := some "filename", name := some "name", qualname := some "qualname"
                              linetable := some "linetable", exctable := some "exctable", cached := if ← (← j.getObjVal? "cached").getBool? then some (some "code", some "cellvars", none, some "varnames") else none, weak := weak ≠ [] }
  let r := dealloc_ W co 0 #[]
  return Json.mkObj [("ok", .arr ((#[if r.1 then "gone" else "kept"] ++ r.2.2 ++ #[toString r.2.1]).map .str))]
def handler : Handler := fun fn j => some (go fn j)
end PyLean.CoreLibs.Cdl.Diff
