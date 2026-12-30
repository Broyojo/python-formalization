import PyLean.TextLibs.Cn.SockDiff
import PyLean.TextLibs.Sk.Diff

/-! Handler for the cases of difftest/textlibs_mpconnection.py -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli

/-- Lib/multiprocessing/connection.py; `x i` is the i-th argument that may be left out. -/
def kopCn (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let o ← left j
  let x := fun i => sixth o i
  let go := fun p : L V => (return total fun w s => p.run 2000 w s : Except String (M V))
  match s, args with
  | "initTimeout", [] => go (initTimeout (x 0))
  | "checkTimeout", [a] => go (checkTimeout a)
  | "anyAddress", [a] => go (anyAddress a)
  | "checkFamily", [a] => go (checkFamily a)
  | "addressType", [a, .bool b] => go (addressType (a, b))
  | "connInit", [a, h] => go (connInit ⟨a, h, x 0, x 1⟩)
  | "connDel", [a] => go (connDel a)
  | "checkClosed", [a] => go (checkClosed a)
  | "checkReadable", [a] => go (checkReadable a)
  | "checkWritable", [a] => go (checkWritable a)
  | "badLength", [a] => go (badLength a)
  | "closedP", [a] => go (closedP a)
  | "readableP", [a] => go (flagP "_readable" a)
  | "writableP", [a] => go (flagP "_writable" a)
  | "filenoM", [a] => go (filenoM a)
  | "closeC", [a] => go (closeC a)
  | "detachC", [a] => go (detachC a)
  | "sendBytes", [a, b] => go (sendBytes ⟨a, b, x 0, x 1⟩)
  | "sendC", [a, b] => go (sendC (a, b))
  | "recvBytes", [a] => go (recvBytes (a, x 0))
  | "recvInto", [a, b] => go (recvInto (a, b, x 0))
  | "recvC", [a] => go (recvC a)
  | "pollC", [a] => go (pollC (a, x 0))
  | "enterC", [a] => go (enterC a)
  | "exitC", [a, b, c, d] => go (exitC (a, b, c, d))
  | "shutC", [a] => go (shutC "os.close" (a, x 0))
  | "shutW", [a] => go (shutC "_multiprocessing.closesocket" (a, x 0))
  | "sendAll", [a, b] => go (sendAll ⟨a, b, x 0⟩)
  | "recvAll", [a, .int n] => go (recvAll ⟨a, n, x 0⟩)
  | "frameOut", [a, b] => go (frameOut (a, b))
  | "frameIn", [a] => go (frameIn (a, x 0))
  | "pollW", [a, b] => go (pollW (a, b))
  | s, _ => kopSock j s args
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn
