import PyLean.TextLibs.Aio.SelTrans
import PyLean.TextLibs.Aio.SubprocDiff

/-! Handler for the cases of difftest/textlibs_aioselect.py -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli

/-- Lib/asyncio/selector_events.py: the event loop; `x i` is the i-th argument that may be left out. -/
def kopSelect (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let o ← left j
  let x := fun i => sixth o i
  let go := fun p : L V => (return total fun w s => p.run 3000 w s : Except String (M V))
  let co := fun (n : String) (b : Bool) (p : L V) => go (coF ("BaseSelectorEventLoop." ++ n) id (fun _ : Unit => p) ((), b))
  let l := fun v : V => v.members.getD []
  match s, args with
  | "aslTest", [p, f, e] => go (slTest (p, f, e))
  | "aslEnsure", [o, f] => go (slEnsure (o, f))
  | "aslAddR", [o, f, c, a] => go (slAdd true ⟨o, f, c, l a, x 0⟩)
  | "aslAddW", [o, f, c, a] => go (slAdd false ⟨o, f, c, l a, x 0⟩)
  | "aslRemoveR", [o, f] => go (slRemove true (o, f))
  | "aslRemoveW", [o, f] => go (slRemove false (o, f))
  | "aslAddPubR", [o, f, c, a] => go (slAddPub true ⟨o, f, c, l a, none⟩)
  | "aslAddPubW", [o, f, c, a] => go (slAddPub false ⟨o, f, c, l a, none⟩)
  | "aslRemovePubR", [o, f] => go (slRemovePub true (o, f))
  | "aslRemovePubW", [o, f] => go (slRemovePub false (o, f))
  | "aslEvents", [o, e] => go (slEvents (o, e))
  | "aslStop", [o, q] => go (slStop (o, q))
  | "aslInit", [o] => go (slInit (o, x 0))
  | "aslClose", [o] => go (slClose o)
  | "aslPipeEnd", [o] => go (slPipeEnd o)
  | "aslPipe", [o] => go (slPipe o)
  | "aslData", [o, d] => go (slData (o, d))
  | "aslRead", [o] => go (slReadAll o)
  | "aslWrite", [o] => go (slWrite o)
  | "ass_sock_recv", [o, .bool b, q, n] => co "sock_recv" b (ssOne true "recv" "_sock_recv" (o, q, [n]))
  | "ass_sock_recv_into", [o, .bool b, q, n] => co "sock_recv_into" b (ssOne true "recv_into" "_sock_recv_into" (o, q, [n]))
  | "ass_sock_recvfrom", [o, .bool b, q, n] => co "sock_recvfrom" b (ssOne true "recvfrom" "_sock_recvfrom" (o, q, [n]))
  | "ass_sock_sendto", [o, .bool b, q, d, t] => co "sock_sendto" b (ssOne false "sendto" "_sock_sendto" (o, q, [d, t]))
  | "assFrom", [o, .bool b, q, d] => co "sock_recvfrom_into" b (ssFrom (o, q, d, x 0))
  | "ass__sock_recv", [_, f, q, n] => go (ssStep "recv" (f, q, [n]))
  | "ass__sock_recv_into", [_, f, q, n] => go (ssStep "recv_into" (f, q, [n]))
  | "ass__sock_recvfrom", [_, f, q, n] => go (ssStep "recvfrom" (f, q, [n]))
  | "ass__sock_recvfrom_into", [_, f, q, d, n] => go (ssStep "recvfrom_into" (f, q, [d, n]))
  | "ass__sock_sendto", [_, f, q, d, t] => go (ssSendTo (f, q, d, t))
  | "assDoneR", [o, n, f] => go (ssDone true (o, n, f, x 0))
  | "assDoneW", [o, n, f] => go (ssDone false (o, n, f, x 0))
  | "assSendAll", [o, .bool b, q, d] => co "sock_sendall" b (ssSendAll (o, q, d))
  | "assSendMore", [o, f, q, v, p] => go (ssSendMore ⟨o, f, q, v, p⟩)
  | "assConnect", [o, .bool b, q, t] => co "sock_connect" b (ssConnect (o, q, t))
  | "assConnectNow", [o, f, q, t] => go (ssConnectNow (o, f, q, t))
  | "assConnected", [_, f, q, t] => go (ssConnected (f, q, t))
  | "assAccept", [o, .bool b, q] => co "sock_accept" b (ssAccept (o, q))
  | "assAcceptNow", [o, f, q] => go (ssAcceptNow (o, f, q))
  | "assNative", [o, .bool b, t, f, p, n] => co "_sendfile_native" b (ssNative ⟨o, t, f, p, n⟩)
  | "astInit", [o, l, q, p] => go (stInit ⟨o, l, q, p, x 0, x 1, x 2⟩)
  | "astRepr", [o] => go (stRepr o)
  | "astAbort", [o] => go (stAbort o)
  | "astSetProto", [o, p] => go (stSetProto (o, p))
  | "astReading", [o] => go (stReading o)
  | "astPause", [o] => go (stPause o)
  | "astResume", [o] => go (stResume o)
  | "astClose", [o] => go (stClose o)
  | "astDel", [o] => go (stDel (o, x 0))
  | "astFatal", [o, e] => match asX e with | some e => go (stFatal (o, e, x 0)) | none => throw s
  | "astForce", [o, e] => go (stForce (o, e))
  | "astGone", [o, e] => go (stGone (o, e))
  | "astAddR", [o, f, c, a] => go (stAddRead ⟨o, f, c, l a⟩)
  | "astAddW", [o, f, c, a] => go (stAddWrite ⟨o, f, c, l a⟩)
  | "astSoon", [o, c, a] => go (stSoon (o, c, l a))
  | s, [o] => if s.startsWith "astField" then go (stField (s.drop 8).toString o) else throw s
  | s, _ => throw s
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
