import PyLean.TextLibs.Pm.Diff
import PyLean.TextLibs.Tn.Space

/-! `tn.` difftest cases, see difftest/textlibs_tabnanny.py; as Gw/Diff.lean. The op is the name of the function in Lib/tabnanny.py. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Tn

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T ri ro rl rn rb jo jl ji jn)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sv
def pop (s : String) (args : List V) : Except String (M V) :=
  match s, args with
  | "errprint", l => return errprint l
  | "main", _ => return mainT 5000
  | "nag.__init__", [a, b, c] => return nagInit a b c
  | "get_lineno", _ => return getLineno
  | "get_msg", _ => return getMsg
  | "get_line", _ => return getLine
  | "check", [a] => return checkT 5000 a
  | "__init__", [a] => return spaceInit 5000 a
  | "longest_run_of_spaces", _ => return longest
  | "indent_level", [a] => return level a
  | "equal", [a] => return equal a
  | "not_equal_witness", [a] => return notEqualW a
  | "less", [a] => return less a
  | "not_less_witness", [a] => return notLessW a
  | "format_witnesses", [a] => return witnesses 5000 a
  | "process_tokens", [a] => return process a
  | "_process_tokens", [a] => return processAll 5000 a
  | "__getattr__", [a] => return getattr a
  | _, _ => throw s
def run (_ : String) (j : Json) : Except String Json := do
  let attrs ← rl rat (← Diff.field j "attrs")
  let script ← rl rans (← Diff.field j "script")
  let op ← pop (← (← Diff.field j "op").getStr?) (← rl rv (← Diff.field j "args"))
  let (r, s) := op (world script.toArray []) { attrs := fun n => attrs.lookup n }
  let names ← rl rt (← Diff.field j "names")
  return Json.mkObj [("ok", jl [match r with | .ok v => jl [toJson "ok", jv v] | .error e => jxs e, jl (s.log.map jcall), jl (names.map fun n => jo (fun v => jl [jv v]) (s.attrs n))])]
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Tn
