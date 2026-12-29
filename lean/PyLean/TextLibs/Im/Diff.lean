import PyLean.TextLibs.Xs.Diff
import PyLean.TextLibs.Im.Dates

/-! `im.` difftest cases, see difftest/textlibs_imaplib.py; as Xs/Diff.lean -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T ri ro rl rn rb jo jl ji jn)
def rop (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let l ← left j
  match s, args, l with
  | "parenDepth", [d], [n] => return parenDepth d (dflt n (.int 0))
  | "atom", [a], _ | "sequenceSet", [a], _ => return same a
  | "setQuote", [a], _ => return setQuote a
  | "fetchParts", [a], _ => return fetchParts a
  | "quote", [a], _ => return quote a
  | "astring", [a], _ => return astring a
  | "listMailbox", [a], _ => return listMailbox a
  | "authInit", [m], _ => return authInit m
  | "authProcess", [d], _ => return authProcess d
  | "authEncode", [i], _ => return authEncode 60 i
  | "authDecode", [i], _ => return authDecode i
  | "internaldate", [r], _ => return internaldate r
  | "int2AP", [n], _ => return int2AP n
  | "parseFlags", [r], _ => return parseFlags r
  | "time2", [d], _ => return time2Internaldate 60 d
  | "getattr", [n], _ => return moduleGetattr n
  | _, _, _ => throw s
def run (_ : String) (j : Json) : Except String Json := do
  let attrs ← rl rat (← field j "attrs")
  let script ← rl rans (← field j "script")
  let op ← rop j (← (← field j "op").getStr?) (← rl rv (← field j "args"))
  let (r, s) := op (world script.toArray []) { attrs := fun n => attrs.lookup n }
  let names ← rl rt (← field j "names")
  return Json.mkObj [("ok", jl [match r with | .ok v => jl [toJson "ok", jv v] | .error e => jxs e, jl (s.log.map jcall), jl (names.map fun n => jo (fun v => jl [jv v]) (s.attrs n))])]
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im
