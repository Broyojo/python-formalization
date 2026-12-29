import PyLean.TextLibs.Im.Diff
import PyLean.TextLibs.Sv.Shelf

/-! `sv.` difftest cases, see difftest/textlibs_shelve.py; as Im/Diff.lean -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sv

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T ri ro rl rn rb jo jl ji jn)
def rop (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let l ← left j
  match s, args, l with
  | "closed", a, _ => return closed a
  | "closedRepr", _, _ => return closedRepr
  | "enter", _, _ => return shelfEnter
  | "init", [d], [p, w, k, a, b] => return shelfInit d (dflt p .none) (dflt w (.bool false)) (dflt k (st "utf-8")) (dflt a .none) (dflt b .none)
  | "iter", _, _ => return shelfIter 60
  | "len", _, _ => return shelfLen
  | "contains", [k], _ => return inDict k
  | "get", [k], [d] => return shelfGet k (dflt d .none)
  | "getitem", [k], _ => return getItem k
  | "setitem", [k, v], _ => return setItem k v
  | "delitem", [k], _ => return delItem k
  | "exit", [a, b, c], _ => return shelfExit a b c
  | "close", _, _ => return shelfClose
  | "del", _, _ => return shelfDel
  | "sync", _, _ => return shelfSync
  | "reorganize", _, _ => return reorganize
  | "set_location", [k], _ => return record "set_location" [k]
  | "record", [.str t], _ => return record (toS t) []
  | "fileInit", [n], [f, p, w, a, b] => return fileInit n (dflt f (st "c")) (dflt p .none) (dflt w (.bool false)) (dflt a .none) (dflt b .none)
  | "clear", _, _ => return shelfClear
  | "open", [n], [f, p, w, a, b] => return openShelf n (dflt f (st "c")) (dflt p .none) (dflt w (.bool false)) (dflt a .none) (dflt b .none)
  | _, _, _ => throw s
where toS (t : T) : String := String.ofList (t.map Char.ofNat)
def run (_ : String) (j : Json) : Except String Json := do
  let attrs ← rl rat (← field j "attrs")
  let script ← rl rans (← field j "script")
  let op ← rop j (← (← field j "op").getStr?) (← rl rv (← field j "args"))
  let (r, s) := op (world script.toArray []) { attrs := fun n => attrs.lookup n }
  let names ← rl rt (← field j "names")
  return Json.mkObj [("ok", jl [match r with | .ok v => jl [toJson "ok", jv v] | .error e => jxs e, jl (s.log.map jcall), jl (names.map fun n => jo (fun v => jl [jv v]) (s.attrs n))])]
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sv
