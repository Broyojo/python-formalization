import PyLean.TextLibs.Aio.ReadsRun
import PyLean.TextLibs.Aio.Flow
import PyLean.TextLibs.Sk.Diff

/-! Handler for the cases of difftest/textlibs_aiostreams.py -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli

/-- The three ends of a read, as the test writes them down -/
def Out.toV : Out → V
  | .val v => v
  | .short t b n => V.list [.str (cs "IncompleteReadError"), .str t, bytesV b, n]
  | .over t n => V.list [.str (cs "LimitOverrunError"), .str t, .int n]
/-- Lib/asyncio/streams.py; `x i` is the i-th argument that may be left out. -/
def kopStreams (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let o ← left j
  let x := fun i => sixth o i
  let go := fun p : L V => (return total fun w s => p.run 3000 w s : Except String (M V))
  let out := fun p : L Out => go (do let r ← p; return r.toV)
  match s, args with
  | "asrInit", [_] => go (readerInit ⟨x 0, x 1⟩)
  | "asrRepr", [_] => go (readerRepr ())
  | "asrException", [_] => go (readerExc ())
  | "asrSetException", [_, e] => go (setExc e)
  | "asrWakeup", [_] => go (wakeUp ())
  | "asrSetTransport", [_, t] => go (setTrans t)
  | "asrReplaceTransport", [_, t] => go (newTrans t)
  | "asrResume", [_] => go (mayResume [])
  | "asrFeedEof", [_] => go (feedEof ())
  | "asrAtEof", [_] => go (atEof ())
  | "asrFeedData", [_, d, .str n, .bool b] => go (feedData ⟨d, fun _ => n, b⟩)
  | "asrWait", [_, n, .bool b] => go (coF "StreamReader._wait_for_data" id waitData (n, b))
  | "asrReadline", [_, .bool b] => out (coF "StreamReader.readline" Out.val readLine ((), b))
  | "asrReaduntil", [_, .bool b] => out (coF "StreamReader.readuntil" Out.val readUntil (x 0, b))
  | "asrRead", [_, .bool b] => out (coF "StreamReader.read" Out.val readR (x 0, b))
  | "asrReadexactly", [_, n, .bool b] => out (coF "StreamReader.readexactly" Out.val readExactly (n, b))
  | "asrAiter", [v] => go (aiter v)
  | "asrAnext", [_, .bool b] => out (coF "StreamReader.__anext__" Out.val anext ((), b))
  | "asfInit", [a] => go (flowMix (a, x 0))
  | "asfPause", [a] => go (pauseW a)
  | "asfResume", [a] => go (resumeW a)
  | "asfLost", [a, e] => go (flowLostA (a, e))
  | "asfDrain", [a, .bool b] => go (coF "FlowControlMixin._drain_helper" id drainHelp (a, b))
  | "asfWaiter", [a, v] => go (noWaiter (a, v))
  | "aspInit", [a, r] => go (protoInit ⟨a, r, x 0, x 1⟩)
  | "aspReader", [a] => go (theReader a)
  | "aspReplace", [a, t] => go (newTransP (a, t))
  | "aspMade", [a, t] => go (connMade (a, t))
  | "aspCallback", [a, t, k] => go (doneCb (a, t, k))
  | "aspLost", [a, e] => go (connLost (a, e))
  | "aspData", [a, d] => go (dataIn (a, d))
  | "aspEof", [a] => go (eofIn a)
  | "aspWaiter", [a, v] => go (closeW (a, v))
  | "aspDel", [a] => go (delP a)
  | "aswInit", [a, t, p, r, l] => go (writerInit ⟨a, t, p, r, l⟩)
  | "aswRepr", [a] => go (writerRepr a)
  | "aswTransport", [a] => go (readOf "_transport" a)
  | "aswWrite", [a, d] => go (writeT "write" (a, d))
  | "aswWritelines", [a, d] => go (writeT "writelines" (a, d))
  | "aswWriteEof", [a] => go (askT "write_eof" [] a)
  | "aswCanWriteEof", [a] => go (askT "can_write_eof" [] a)
  | "aswClose", [a] => go (askT "close" [] a)
  | "aswIsClosing", [a] => go (askT "is_closing" [] a)
  | "aswExtra", [a, n] => go (extraW (a, n, x 0))
  | "aswWaitClosed", [a, .bool b] => go (coF "StreamWriter.wait_closed" id waitClosed (a, b))
  | "aswDrain", [a, .bool b] => go (coF "StreamWriter.drain" id drainW (a, b))
  | "aswStartTls", [a, c, .bool b] => go (coF "StreamWriter.start_tls" id startTls (⟨a, c, x 0, x 1, x 2⟩, b))
  | "aswDel", [a] => go (delW (a, x 0))
  | "asoOpen", [k, .bool b] => match (pairsIn k).bind textKeys with
    | some k => go (coF "open_connection" id openConn ((x 0, x 1, x 2, k), b))
    | none => throw s
  | "asoOpenUnix", [k, .bool b] => match (pairsIn k).bind textKeys with
    | some k => go (coF "open_unix_connection" id openUnix ((x 0, x 1, k), b))
    | none => throw s
  | "asoLambda", [p] => go (lamP p)
  | "asoStart", [c, k, .bool b] => match (pairsIn k).bind textKeys with
    | some k => go (coF "start_server" id startServer ((c, x 0, x 1, x 2, k), b))
    | none => throw s
  | "asoStartUnix", [c, k, .bool b] => match (pairsIn k).bind textKeys with
    | some k => go (coF "start_unix_server" id startUnix ((c, x 0, x 1, k), b))
    | none => throw s
  | "asoFactory", [c, m, l] => go (factoryP (c, m, l))
  | s, _ => throw s
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
