import PyLean.TextLibs.Im.Diff
import PyLean.TextLibs.Po.Wire

/-! `po.` difftest cases, see difftest/textlibs_poplib.py; as Im/Diff.lean -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Po

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T ri ro rl rn rb jo jl ji jn)
def rop (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let l ← left j
  match s, args, l with
  | "init", [h], [p, t] => return popInit h (dflt p (.int 110)) (dflt t anyTime)
  | "socket", [t], _ => return popSocket t
  | "putline", [l], _ => return putLine l
  | "putcmd", [l], _ => return putCmd l
  | "getline", _, _ => return getLineP
  | "getresp", _, _ => return getResp
  | "getlong", _, _ => return getLong 60
  | "shortcmd", [l], _ => return shortCmd l
  | "longcmd", [l], _ => return longCmd l
  | "getwelcome", _, _ => return getWelcome
  | "setdebug", [l], _ => return setDebug l
  | "user", [u], _ => return withOne "self._shortcmd" "USER " u
  | "pass", [u], _ => return withOne "self._shortcmd" "PASS " u
  | "stat", _, _ => return stat
  | "list", _, [w] => return listing "LIST" (dflt w .none)
  | "retr", [u], _ => return withOne "self._longcmd" "RETR " u
  | "dele", [u], _ => return withOne "self._shortcmd" "DELE " u
  | "noop", _, _ => return plainShort "NOOP"
  | "rset", _, _ => return plainShort "RSET"
  | "quit", _, _ => return quit
  | "close", _, _ => return popClose
  | "rpop", [u], _ => return withOne "self._shortcmd" "RPOP " u
  | "apop", [u, p], _ => return apop u p
  | "top", [a, b], _ => return withTwo "self._longcmd" "TOP " a b
  | "uidl", _, [w] => return listing "UIDL" (dflt w .none)
  | "utf8", _, _ => return plainShort "UTF8"
  | "capa", _, _ => return capa 60
  | "stls", _, [c] => return stls (dflt c .none)
  | "sslInit", [h], [p, t, c] => return sslPop h (dflt p (.int 995)) (dflt t anyTime) (dflt c .none)
  | "sslSocket", [t], _ => return sslPopSocket t
  | "sslStls", _, [c] => return sslStls c
  | _, _, _ => throw s
def run (_ : String) (j : Json) : Except String Json := do
  let attrs ← rl rat (← field j "attrs")
  let script ← rl rans (← field j "script")
  let op ← rop j (← (← field j "op").getStr?) (← rl rv (← field j "args"))
  let (r, s) := op (world script.toArray []) { attrs := fun n => attrs.lookup n }
  let names ← rl rt (← field j "names")
  return Json.mkObj [("ok", jl [match r with | .ok v => jl [toJson "ok", jv v] | .error e => jxs e, jl (s.log.map jcall), jl (names.map fun n => jo (fun v => jl [jv v]) (s.attrs n))])]
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Po
