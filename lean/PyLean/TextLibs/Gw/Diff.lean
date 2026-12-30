import PyLean.TextLibs.Pm.Diff
import PyLean.TextLibs.Gw.Body

/-! `gw.` difftest cases, see difftest/textlibs_getpass.py; as Pm/Diff.lean. The op is the name of the function in Lib/getpass.py. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Gw

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T ri ro rl rn rb jo jl ji jn)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sv
def pop (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let l ← left j
  match s, args, l with
  | "_get_terminal_ctrl_chars", [a], _ => return ctrlChars a
  | "unix_getpass", _, [a, b, c] => return unixGet a b c
  | "win_getpass", _, [a, b, c] => return winGet 2000 a b c
  | "fallback_getpass", _, [a, b, c] => return fallback a b c
  | "_check_echo_char", [a], _ => return checkEcho a
  | "_raw_input", _, [a, b, c, d, e] => return rawInput a b c d e
  | "_readline_with_echo_char", [a, b, c], [d, e] => return echoLine a b c d e
  | "__init__", [a, b, c], [d] => return edInit a b c d
  | "refresh_display", _, [a] => return refresh a
  | "insert_char", [a], _ => return insertChar a
  | "is_eol", [a], _ => return isEol a
  | "is_eof", [a], _ => return isEof a
  | "handle_move_start", _, _ => return moveStart
  | "handle_move_end", _, _ => return moveEnd
  | "handle_erase", _, _ => return erase
  | "handle_kill_line", _, _ => return killLine
  | "handle_kill_forward", _, _ => return killForward
  | "handle_erase_word", _, _ => return eraseWord 2000
  | "handle_literal_next", _, _ => return literalNext
  | "handle_eof", _, _ => return pressEof
  | "handle_interrupt", _, _ => return halt
  | "handle_nop", _, _ => return nop
  | "handle", [a], _ => return handle a
  | "readline", [a], _ => return readLine 2000 a
  | "getuser", _, _ => return getUser
  | _, _, _ => throw s
def run (_ : String) (j : Json) : Except String Json := do
  let attrs ← rl rat (← Diff.field j "attrs")
  let script ← rl rans (← Diff.field j "script")
  let op ← pop j (← (← Diff.field j "op").getStr?) (← rl rv (← Diff.field j "args"))
  let (r, s) := op (world script.toArray []) { attrs := fun n => attrs.lookup n }
  let names ← rl rt (← Diff.field j "names")
  return Json.mkObj [("ok", jl [match r with | .ok v => jl [toJson "ok", jv v] | .error e => jxs e, jl (s.log.map jcall), jl (names.map fun n => jo (fun v => jl [jv v]) (s.attrs n))])]
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Gw
