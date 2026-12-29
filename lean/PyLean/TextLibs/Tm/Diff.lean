import PyLean.TextLibs.Tm.Snap
import PyLean.TextLibs.Hs.Diff

/-! Handler for the cases of difftest/textlibs_tracemalloc.py -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Tm

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T ri ro rl rn rb jo jl ji jn)

def top (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let l ← left j
  let x := fun i => sixth l i
  match s, args with
  | "statHash", [o] => return statHash o
  | "statRepr", [o] => return statRepr (← kindsOf j, o)
  | "statStr", [o] => return statStr (← kindsOf j, o)
  | "statKey", [o] => return statKey o
  | "diffHash", [o] => return diffHash o
  | "diffStr", [o] => return diffStr (← kindsOf j, o)
  | "diffRepr", [o] => return diffRepr (← kindsOf j, o)
  | "diffKey", [o] => return diffKey o
  | "frameFile", [o] => return frameFile o
  | "frameLine", [o] => return frameLine o
  | "frameHash", [o] => return frameHash o
  | "frameStr", [o] => return frameStr o
  | "frameRepr", [o] => return frameRepr o
  | "tbTotal", [o] => return tbTotal o
  | "tbLen", [o] => return tbLen o
  | "tbHash", [o] => return tbHash o
  | "tbStr", [o] => return tbStr o
  | "tbRepr", [o] => return tbRepr o
  | "objTb", [o] => return objTb o
  | "trDomain", [o] => return trDomain o
  | "trSize", [o] => return trSize o
  | "trTb", [o] => return trTb o
  | "trHash", [o] => return trHash o
  | "trStr", [o] => return trStr o
  | "trRepr", [o] => return trRepr o
  | "tsLen", [o] => return tsLen o
  | "tsRepr", [o] => return tsRepr o
  | "formatSize", [a, b] => return formatSize (a, b)
  | "statEq", [a, b] => return statEq (a, b)
  | "diffEq", [a, b] => return diffEq (a, b)
  | "compareStats", [a, b] => return compareStats (a, b)
  | "frameInit", [a, b] => return frameInit (a, b)
  | "frameEq", [a, b] => return frameEq (a, b)
  | "frameLt", [a, b] => return frameLt (a, b)
  | "tbItem", [a, b] => return tbItem (← kindsOf j, a, b)
  | "tbHas", [a, b] => return tbHas (a, b)
  | "tbEq", [a, b] => return tbEq (a, b)
  | "tbLt", [a, b] => return tbLt (a, b)
  | "trInit", [a, b] => return trInit (a, b)
  | "trEq", [a, b] => return trEq (a, b)
  | "tsInit", [a, b] => return tsInit (a, b)
  | "tsItem", [a, b] => return tsItem (← kindsOf j, a, b)
  | "tsHas", [a, b] => return tsHas (a, b)
  | "tsEq", [a, b] => return tsEq (a, b)
  | "statInit", [o, a, b, c] => return statInit (o, a, b, c)
  | "diffInit", [o, a, b, c, d, e] => return diffInit (o, ⟨a, b, c, d, e⟩)
  | "tbInit", [o, a] => return tbInit (o, a, x 0)
  | "tbFormat", [o] => return tbFormat (o, x 0, x 1)
  | "normName", [f] => return normName f
  | "baseInit", [o, a] => return baseInit (o, a)
  | "baseMatch", [o, a] => return baseMatch (o, a)
  | "filterInit", [o, a, b] => return filterInit (o, { inclusive := a, pattern := b, lineno := x 0, frames := x 1, domain := x 2 })
  | "filterPattern", [o] => return filterPattern o
  | "matchImpl", [o, a, b] => return matchImpl (o, a, b)
  | "matchFrame", [o, a, b] => return matchFrame (o, a, b)
  | "matchTb", [o, a] => return matchTb (o, a)
  | "filterMatch", [o, a] => return filterMatch (o, a)
  | "domInit", [o, a, b] => return domInit (o, a, b)
  | "domGet", [o] => return domGet o
  | "domMatch", [o, a] => return domMatch (o, a)
  | "snapInit", [o, a, b] => return snapInit (o, a, b)
  | "dump", [o, f] => return dump (o, f)
  | "load", [f] => return load f
  | "filterTrace", [o, a, b, c] => return filterTrace (o, a, b, c)
  | "filterTraces", [o, f] => return filterTraces (← kindsOf j, o, f)
  | "groupBy", [o, a, b] => return groupBy (← kindsOf j, o, a, b)
  | "statistics", [o, a] => return statistics (o, a, x 0)
  | "compareTo", [o, a, b] => return compareTo (o, a, b, x 0)
  | "takeSnapshot", [] => return takeSnapshot ()
  | s, _ => throw s
def run (_ : String) (j : Json) : Except String Json := do
  let attrs ← rl rat (← field j "attrs")
  let script ← rl rans (← field j "script")
  let op ← top j (← (← field j "op").getStr?) (← rl rv (← field j "args"))
  let (r, s) := op (world script.toArray []) { attrs := fun n => attrs.lookup n }
  let names ← rl rt (← field j "names")
  return Json.mkObj [("ok", jl [match r with | .ok v => jl [toJson "ok", jv v] | .error e => jx e, jl (s.log.map jcall), jl (names.map fun n => jo (fun v => jl [jv v]) (s.attrs n))])]
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Tm
