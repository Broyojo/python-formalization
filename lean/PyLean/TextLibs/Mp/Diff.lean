import PyLean.TextLibs.Pm.Diff
import PyLean.TextLibs.Mp.Result

/-! `mp.` difftest cases, see difftest/textlibs_mppool.py; as Gw/Diff.lean. The op is the name of the function in Lib/multiprocessing/pool.py. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Mp

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T ri ro rl rn rb jo jl ji jn)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sv
def pop (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let l ← left j
  match s, args, l with
  | "ApplyResult.__init__", [a, b, c], _ => return arInit a b c
  | "ApplyResult.ready", _, _ => return arReady
  | "ApplyResult.successful", _, _ => return arSuccessful
  | "ApplyResult.wait", _, [a] => return arWait a
  | "ApplyResult.get", _, [a] => return arGet a
  | "ApplyResult._set", [a, b], _ => return arSet a b
  | "MapResult.__init__", [a, b, c, d, e], _ => return mrInit a b c d e
  | "MapResult._set", [a, b], _ => return mrSet a b
  | "IMapIterator.__init__", [a], _ => return imInit a
  | "IMapIterator.__iter__", _, _ => return imIter
  | "IMapIterator.next", _, [a] => return imNext a
  | "IMapIterator._set", [a, b], _ => return imSet 2000 a b
  | "IMapIterator._set_length", [a], _ => return imLen a
  | "IMapUnorderedIterator._set", [a, b], _ => return iuSet a b
  | _, _, _ => throw s
def run (_ : String) (j : Json) : Except String Json := do
  let attrs ← rl rat (← Diff.field j "attrs")
  let script ← rl rans (← Diff.field j "script")
  let op ← pop j (← (← Diff.field j "op").getStr?) (← rl rv (← Diff.field j "args"))
  let (r, s) := op (world script.toArray []) { attrs := fun n => attrs.lookup n }
  let names ← rl rt (← Diff.field j "names")
  return Json.mkObj [("ok", jl [match r with | .ok v => jl [toJson "ok", jv v] | .error e => jxs e, jl (s.log.map jcall), jl (names.map fun n => jo (fun v => jl [jv v]) (s.attrs n))])]
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Mp
