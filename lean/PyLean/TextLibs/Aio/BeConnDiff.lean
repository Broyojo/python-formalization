import PyLean.TextLibs.Aio.BeConn
import PyLean.TextLibs.Sk.Diff

/-! Handler for the cases of difftest/textlibs_aioconn.py -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli

/-- Lib/asyncio/base_events.py, the connections; `x i` is the i-th argument that may be left out. -/
def kopConn (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let o ← left j
  let x := fun i => sixth o i
  let go := fun p : L V => (return total fun w s => p.run 3000 w s : Except String (M V))
  let co := fun (n : String) (b : Bool) (p : L V) => go (coF ("BaseEventLoop." ++ n) id (fun _ : Unit => p) ((), b))
  match s, args with
  | "acnDebug", [o, h, p, f, t, q, g] => go (cnDebug ⟨o, h, p, f, t, q, g⟩)
  | "acnInfo", [o, .bool b, h, p] => co "getaddrinfo" b (cnInfo ⟨o, h, p, x 0, x 1, x 2, x 3⟩)
  | "acnName", [o, .bool b, a] => co "getnameinfo" b (cnName (o, a, x 0))
  | "acnResolve", [o, .bool b, a, l] => co "_ensure_resolved" b (cnResolve ⟨o, a, x 0, x 1, x 2, x 3, l⟩)
  | "acnServeInfo", [o, .bool b, h, p, f, g] => co "_create_server_getaddrinfo" b (cnServeInfo (o, h, p, f, g))
  | "acnSockSend", [o, .bool b, k, f] => co "sock_sendfile" b (cnSockSend ⟨o, k, f, x 0, x 1, x 2⟩)
  | "acnSockNative", [o, .bool b, k, f, z, c] => co "_sock_sendfile_native" b (cnSockNative (o, k, f, z, c))
  | "acnCheck", [o, k, f, z, c] => go (cnCheck (o, k, f, z, c))
  | "acnSend", [o, .bool b, k, f] => co "sendfile" b (cnSend ⟨o, k, f, x 0, x 1, x 2⟩)
  | "acnNative", [o, .bool b, k, f, z, c] => co "_sendfile_native" b (cnNative (o, k, f, z, c))
  | "acnWire", [o, .bool b, k, f, l, h] => co "_create_connection_transport" b (cnWire ⟨o, k, f, l, h, x 0, x 1, x 2, x 3⟩)
  | "acnTls", [o, .bool b, t, p, c, .bool m] => co "start_tls" b (cnTls (⟨o, t, p, c, x 0, x 1, x 2, x 3⟩, m))
  | "acnAccept", [o, .bool b, f, k] => co "connect_accepted_socket" b (cnAccept ⟨o, f, k, x 0, x 1, x 2⟩)
  | "acnRead", [o, .bool b, f, p] => co "connect_read_pipe" b (cnPipe "_make_read_pipe_transport" "Read pipe %r connected: (%r, %r)" (o, f, p))
  | "acnWrite", [o, .bool b, f, p] => co "connect_write_pipe" b (cnPipe "_make_write_pipe_transport" "Write pipe %r connected: (%r, %r)" (o, f, p))
  | "acnLog", [o, m, i, u, e] => go (cnLog (o, m, i, u, e))
  | "acnShell", [o, .bool b, f, c, k] => match (pairsIn k).bind textKeys with | some k => co "subprocess_shell" b (cnShell ⟨o, f, c, [], x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, x 8, k⟩) | none => throw s
  | "acnExec", [o, .bool b, f, c, a, k] => match (pairsIn k).bind textKeys with | some k => co "subprocess_exec" b (cnExec ⟨o, f, c, a.members.getD [], x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, x 8, k⟩) | none => throw s
  | s, _ => throw s
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
