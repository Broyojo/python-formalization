import PyLean.TextLibs.Sk.Send
import PyLean.TextLibs.Fi.Diff

/-! Handler for the cases of difftest/textlibs_socket.py -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T ri ro rl rn rb jo jl ji jn)

/-- The numbers of Linux -/
def linux : Plat := fun n => [("AF_INET", (2 : Int)), ("AF_INET6", 10), ("AF_UNIX", 1), ("SOCK_STREAM", 1), ("SOCK_DGRAM", 2), ("EAGAIN", 11), ("EWOULDBLOCK", 11), ("SOL_SOCKET", 1), ("SCM_RIGHTS", 1), ("INADDR_ANY", 0), ("IPPROTO_IPV6", 41), ("IPV6_V6ONLY", 26), ("SO_REUSEADDR", 2), ("SO_REUSEPORT", 15)].lookup (toS n)
def tr (v : V) : Bool := v.tru
def kop (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let l ← left j
  let x := fun i => sixth l i
  match s, args with
  | "converterM", [v, c] => return converterM (v, c)
  | "initM", [o] => return initM (linux, o, ⟨x 0, x 1, x 2, x 3⟩)
  | "enterM", [o] => return Fi.itself o
  | "exitM", o :: l => return exitM (o, l)
  | "pickleM", [o] => return pickleM o
  | "dupM", [o] => return dupM o
  | "acceptM", [o] => return acceptM o
  | "useSendfile", [o, f] => return useSendfile (o, ⟨f, x 0, x 1⟩)
  | "sendfileM", [o, f] => return sendfileM (o, ⟨f, x 0, x 1⟩)
  | "decref", [o] => return decref (linux, o)
  | "realClose", [o] => return realClose (o, x 0)
  | "closeM", [o] => return closeM (linux, o)
  | "detachM", [o] => return detachM o
  | "familyM", [o] => return enumOf "family" "AddressFamily" o
  | "typeM", [o] => return enumOf "type" "SocketKind" o
  | "getInh", [o] => return getInh o
  | "setInh", [o, v] => return setInh (o, v)
  | "fromfdM", [a, b, c] => return fromfdM ((a, b, c), x 0)
  | "sendFds", [a, b, c] => return sendFds ((a, b, c), x 0, x 1)
  | "infoM", [a, b] => return infoM ⟨a, b, x 0, x 1, x 2, x 3⟩
  | "ioInit", [o, a, m] => return ioInit (← kindsOf j, o, a, m)
  | "readintoM", [o, b] => return readintoM (linux, o, b)
  | "writeM", [o, b] => return writeM (linux, o, b)
  | "readable", [o] => return readable o
  | "writable", [o] => return writable o
  | "seekable", [o] => return seekable o
  | "filenoM", [o] => return filenoM o
  | "nameM", [o] => return nameM o
  | "modeM", [o] => return modeM o
  | "ioClose", [o] => return ioClose o
  | "fromshareM", [i] => return fromshareM i
  | "sockRepr", [o] => return sockRepr (linux, ← kindsOf j, o)
  | "makefileM", [o] => return makefileM (linux, ← kindsOf j, o, ⟨x 0, x 1, x 2, x 3, x 4⟩)
  | "checkM", [o, f, a, c] => return checkM (linux, ← kindsOf j, o, f, a, c)
  | "noSendfile", o :: _ => return noSendfile (o, ⟨.none, x 0, x 1⟩)
  | "recvFds", [a, b, c] => return recvFds (linux, (a, b, c), x 0)
  | "fallback", [w] => return fallback (linux, tr w, ⟨x 0, x 1, x 2⟩)
  | "socketpairM", [u] => return socketpairM (fun n => if n = cs "AF_UNIX" ∧ tr u = false then none else linux n, ⟨x 0, x 1, x 2⟩)
  | "fqdnM", [] => return fqdnM (← kindsOf j, x 0)
  | "connectM", [a] => return connectM ⟨a, x 0, x 1, x 2⟩
  | "dualM", [a, b, c, d, e, f] => return dualM (linux, ⟨tr a, tr b, tr c, tr d, tr e, tr f⟩)
  | "serverM", [h, a] => match (inner h).members with
    | some [i, p, o, r, d, w] => return serverM (linux, ⟨tr i, tr p, tr o, tr r, tr d, tr w⟩, ⟨a, x 0, x 1, x 2, x 3⟩)
    | _ => throw "serverM"
  | "useSend", [o, f] => return total (useSend (linux, ← kindsOf j, ⟨o, f, x 0, x 1⟩) 400)
  | "zeroCopy", [o, z, g, f] => return total (zeroCopy (linux, ← kindsOf j, ⟨⟨o, f, x 0, x 1⟩, z, g⟩) 400)
  | s, _ => throw s
def run (_ : String) (j : Json) : Except String Json := do
  let script ← rl rans (← field j "script")
  let op ← kop j (← (← field j "op").getStr?) (← rl rv (← field j "args"))
  let (r, s) := op (world script.toArray []) { attrs := fun _ => none }
  return Json.mkObj [("ok", jl [match r with | .ok v => jl [toJson "ok", jv v] | .error e => jx e, jl (s.log.map jcall), jl []])]
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk
