import PyLean.TextLibs.Aio.ProLoop
import PyLean.TextLibs.Aio.SslDiff

/-! Handler for the cases of difftest/textlibs_aioproactor.py -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli

/-- Lib/asyncio/proactor_events.py; `x i` is the i-th argument that may be left out. The class of each object of the test is called AnObject. -/
def kopPro (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let o ← left j
  let x := fun i => sixth o i
  let go := fun p : L V => (return total fun w s => p.run 3000 w s : Except String (M V))
  let co := fun (n : String) (b : Bool) (p : L V) => go (coF ("BaseProactorEventLoop." ++ n) id (fun _ : Unit => p) ((), b))
  let n := cs "AnObject"
  match s, args with
  | "apbExtra", [o, q] => go (qbExtra (o, q))
  | "apbInit", [o, l, q, p] => go (qbInit ⟨o, l, q, p, x 0, x 1, x 2⟩)
  | "apbRepr", [o] => go (qbRepr o)
  | "apbPipe", [o, q] => go (qbPipe (o, q))
  | "apbSetProto", [o, p] => go (qbSetProto (o, p))
  | "apbGetProto", [o] => go (qbField "_protocol" o)
  | "apbClosing", [o] => go (qbField "_closing" o)
  | "apbClose", [o] => go (qbClose o)
  | "apbDel", [o] => go (qbDel (o, x 0))
  | "apbFatal", [o, e] => match asX e with | some e => go (qbFatal (o, e, x 0)) | none => throw s
  | "apbForce", [o, e] => go (qbForce (o, e))
  | "apbLost", [o, e] => go (qbLost (o, e))
  | "apbSize", [o] => go (qbSize o)
  | "aprInit", [o, l, q, p] => go (qrInit ⟨⟨o, l, q, p, x 0, x 1, x 2⟩, x 3⟩)
  | "aprReading", [o] => go (qrReading o)
  | "aprPause", [o] => go (qrPause o)
  | "aprResume", [o] => go (qrResume o)
  | "aprEof", [o] => go (qrEof o)
  | "aprData", [o, d, k] => go (qrData ⟨o, d, k⟩)
  | "aprLoop", [o] => go (qrLoop (o, x 0))
  | "apwWrite", [o, d] => go (qwWrite ⟨o, d, n⟩)
  | "apwLoop", [o] => go (qwLoop (o, x 0, x 1))
  | "apwCan", [o] => go (qwTrue o)
  | "apwEof", [o] => go (qwClose o)
  | "apwAbort", [o] => go (qwAbort o)
  | "apwMake", [o] => go (qwMake o)
  | "apwReset", [o] => go (qwReset o)
  | "apwInit", [o, l, q, p] => go (qwInit ⟨o, l, q, p, x 0, x 1, x 2⟩)
  | "apwClosed", [o, f] => go (qwClosed (o, f))
  | "apsFalse", [o] => go (qsFalse o)
  | "apsNever", [o] => go (qsNever o)
  | "apsInit", [o, l, q, p] => go (qsInit ⟨o, l, q, p, x 0, x 1, x 2⟩)
  | "apsExtra", [o, q] => go (qsExtra (o, q))
  | "apsEof", [o] => go (qsEof o)
  | "apgInit", [o, l, q, p] => go (qgInit ⟨o, l, q, p, x 0, x 1, x 2⟩)
  | "apgSize", [o] => go (qbField "_buffer_size" o)
  | "apgForce", [o, e] => go (qgForce (o, e))
  | "apgSend", [o, d] => go (qgSend ⟨o, d, x 0, cs "<class 'AnObject'>"⟩)
  | "apgWrite", [o] => go (qgWrite (o, x 0))
  | "apgNext", [o] => go (qgNext o)
  | "apgLoop", [o] => go (qgLoop (o, x 0))
  | "aplInit", [o, p] => go (qlInit (o, p))
  | "aplClose", [o] => go (qlClose o)
  | "aplPipeEnd", [o] => go (qlPipeEnd o)
  | "aplPipe", [o] => go (qlPipe o)
  | "aplSelf", [o] => go (qlSelf (o, x 0))
  | "aplWake", [o] => go (qlWake o)
  | "aplEvents", [o, l] => go (qlEvents (o, l))
  | "aplSock", [o, q, p] => go (qlSocket ⟨o, q, p, x 0, x 1, x 2, x 3⟩)
  | "aplTls", [o, q, p, c] => go (qlTls ⟨o, q, p, c, x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7⟩)
  | "aplGram", [o, q, p] => go (qlGram ⟨o, q, p, x 0, x 1, x 2⟩)
  | "aplDuplex", [o, q, p] => go (qlPipeOf "_ProactorDuplexPipeTransport" ⟨o, q, p, x 0, x 1⟩)
  | "aplRead", [o, q, p] => go (qlPipeOf "_ProactorReadPipeTransport" ⟨o, q, p, x 0, x 1⟩)
  | "aplWrite", [o, q, p] => go (qlPipeOf "_ProactorWritePipeTransport" ⟨o, q, p, x 0, x 1⟩)
  | "apk_sock_recv", [o, .bool b, q, d] => co "sock_recv" b (qlRecv (o, q, d))
  | "apk_sock_recv_into", [o, .bool b, q, d] => co "sock_recv_into" b (qlInto (o, q, d))
  | "apk_sock_recvfrom", [o, .bool b, q, d] => co "sock_recvfrom" b (qlFrom (o, q, d))
  | "apkFrom", [o, .bool b, q, d] => co "sock_recvfrom_into" b (qlFromInto ⟨o, q, d, x 0⟩)
  | "apk_sock_sendall", [o, .bool b, q, d] => co "sock_sendall" b (qlSend (o, q, d))
  | "apk_sock_sendto", [o, .bool b, q, d, t] => co "sock_sendto" b (qlSendTo (o, q, d, t))
  | "apk_sock_connect", [o, .bool b, q, t] => co "sock_connect" b (qlConnect (o, q, t))
  | "apk_sock_accept", [o, .bool b, q] => co "sock_accept" b (qlAccept (o, q))
  | "apkFile", [o, .bool b, q, f, .int k, c] => co "_sock_sendfile_native" b (qlFile ⟨o, q, f, k, match c with | .int i => some i | _ => none⟩)
  | "apkNative", [o, .bool b, t, f, p, c] => co "_sendfile_native" b (qlNative ⟨o, t, f, p, c⟩)
  | "apvServe", [o, f, q] => go (qlServe ⟨o, f, q, x 0, x 1, x 2, x 3, x 4, x 5⟩)
  | "apvLoop", [o, f, q, z, g, i, j] => go (qlLoop ⟨o, f, q, z, g, i, j⟩ (x 0))
  | "apvStopAll", [o] => go (qlStopAll o)
  | "apvStop", [o, q] => go (qlStop (o, q))
  | s, _ => throw s
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
