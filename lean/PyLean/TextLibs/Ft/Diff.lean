import PyLean.TextLibs.Im.Diff
import PyLean.TextLibs.Ft.Move

/-! `ft.` difftest cases, see difftest/textlibs_ftplib.py; as Im/Diff.lean -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T ri ro rl rn rb jo jl ji jn)
def rop (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let l ← left j
  match s, args, l with
  | "login", _, [u, p, a] => return login (dflt u (st "")) (dflt p (st "")) (dflt a (st ""))
  | "makepasv", _, _ => return makePasv
  | "transfercmd", [c], [r] => return transferCmd c (dflt r .none)
  | "enter", _, _ => return (return cls "self")
  | "exit", a, _ => return ftpExit a
  | "getwelcome", _, _ => return ftpWelcome
  | "setdebug", [v], _ => return setTo "debugging" v
  | "setpasv", [v], _ => return setTo "passiveserver" v
  | "sanitize", [v], _ => return sanitize v
  | "putline", [v], _ => return ftpPut v
  | "putcmd", [v], _ => return ftpCmd v
  | "getline", _, _ => return ftpLine
  | "getmultiline", _, _ => return getMulti 60
  | "getresp", _, _ => return ftpResp
  | "voidresp", _, _ => return voidResp
  | "abort", _, _ => return ftpAbort
  | "sendcmd", [v], _ => return putThen "self.getresp" v
  | "voidcmd", [v], _ => return putThen "self.voidresp" v
  | "acct", [v], _ => return plus "self.voidcmd" "ACCT " v
  | "rmd", [v], _ => return plus "self.voidcmd" "RMD " v
  | "rename", [a, b], _ => return rename a b
  | "delete", [v], _ => return delete v
  | "cwd", [v], _ => return cwd v
  | "size", [v], _ => return sizeC v
  | "mkd", [v], _ => return mkd v
  | "pwd", _, _ => return pwd
  | "quit", _, _ => return ftpQuit
  | "close", _, _ => return ftpClose
  | "parse150", [v], _ => return parse150 v
  | "parse227", [v], _ => return parse227 v
  | "parse229", [v, p], _ => return parse229 v p
  | "parse257", [v], _ => return parse257 v
  | "printLine", [v], _ => return printLine v
  | _, _, _ => throw s
def run (_ : String) (j : Json) : Except String Json := do
  let attrs ← rl rat (← field j "attrs")
  let script ← rl rans (← field j "script")
  let op ← rop j (← (← field j "op").getStr?) (← rl rv (← field j "args"))
  let (r, s) := op (world script.toArray []) { attrs := fun n => attrs.lookup n }
  let names ← rl rt (← field j "names")
  return Json.mkObj [("ok", jl [match r with | .ok v => jl [toJson "ok", jv v] | .error e => jxs e, jl (s.log.map jcall), jl (names.map fun n => jo (fun v => jl [jv v]) (s.attrs n))])]
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft
