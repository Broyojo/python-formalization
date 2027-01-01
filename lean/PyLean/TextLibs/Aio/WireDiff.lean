import PyLean.TextLibs.Aio.SelServe
import PyLean.TextLibs.Aio.SelGram
import PyLean.TextLibs.Aio.SelDiff

/-! Handler for the cases of difftest/textlibs_aiowire.py -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli

/-- Lib/asyncio/selector_events.py: accept and the transports; `x i` is the i-th argument that may be left out. The class of each object of the test is called AnObject. -/
def kopWire (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let o ← left j
  let x := fun i => sixth o i
  let go := fun p : L V => (return total fun w s => p.run 3000 w s : Except String (M V))
  let n := cs "AnObject"
  match s, args with
  | "akvSock", [o, q, p] => go (svSock ⟨o, q, p, x 0, x 1, x 2, x 3⟩)
  | "akvTls", [o, q, p, c] => go (svTls ⟨o, q, p, c, x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7⟩)
  | "akvGram", [o, q, p] => go (svGram ⟨o, q, p, x 0, x 1, x 2⟩)
  | "akvStart", [o, f, q] => go (svHear ⟨o, f, q, x 0, x 1, x 2, x 3, x 4, x 5⟩)
  | "akvAccept", [o, f, q] => go (svAccept ⟨o, f, q, x 0, x 1, x 2, x 3, x 4, x 5⟩)
  | "akvTwo", [o, .bool b, f, c, e] => go (coF "BaseSelectorEventLoop._accept_connection2" id (fun _ : Unit => svTwo ⟨o, f, c, e, x 0, x 1, x 2, x 3, x 4⟩) ((), b))
  | "akwInit", [o, l, q, p] => go (swInit ⟨o, l, q, p, x 0, x 1, x 2, x 3⟩)
  | "akwSetProto", [o, p] => go (swSetProto (o, p))
  | "akwOne__read_ready", [o] => go (swReady o)
  | "akwOne__get_sendmsg_buffer", [o] => go (swParts o)
  | "akwOne_can_write_eof", [o] => go (swCan o)
  | "akwOne__reset_empty_waiter", [o] => go (swReset o)
  | "akwInto", [o] => go (swInto o)
  | "akwRead", [o] => go (swRead o)
  | "akwEof", [o] => go (swEof o)
  | "akwWrite", [o, d] => go (swWrite n (o, d))
  | "akwSendMsg", [o] => go (swSendMsg o)
  | "akwTrim", [o, k] => go (swTrim (o, k))
  | "akwSend", [o] => go (swSend o)
  | "akwWriteEof", [o] => go (swWriteEof o)
  | "akwLines", [o, l] => go (swLines (o, l))
  | "akwGone", [o, e] => go (swGone (o, e))
  | "akwMake", [o] => go (swMakeWaiter o)
  | "akwClose", [o] => go (swClose o)
  | "akgInit", [o, l, q, p] => go (sgInit ⟨o, l, q, p, x 0, x 1, x 2⟩)
  | "akgSize", [o] => go (stField "_buffer_size" o)
  | "akgRead", [o] => go (sgRead o)
  | "akgSend", [o, d] => go (sgSend n (o, d, x 0))
  | "akgNext", [o] => go (sgNext o)
  | s, _ => throw s
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
