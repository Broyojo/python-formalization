import PyLean.TextLibs.Aio.Trans
import PyLean.TextLibs.Sk.Diff

/-! Handler for the cases of difftest/textlibs_aiotransports.py -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli

/-- Lib/asyncio/transports.py; `x i` is the i-th argument that may be left out. -/
def kopTrans (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let o ← left j
  let x := fun i => sixth o i
  let go := fun p : L V => (return total fun w s => p.run 3000 w s : Except String (M V))
  match s, args with
  | "aioIsClosing", [a] => go (isClosing a)
  | "aioCloseT", [a] => go (closeT a)
  | "aioSetProtocol", [a, b] => go (setProtocol (a, b))
  | "aioGetProtocol", [a] => go (getProtocol a)
  | "aioIsReading", [a] => go (isReading a)
  | "aioPauseReading", [a] => go (pauseReading a)
  | "aioResumeReading", [a] => go (resumeReading a)
  | "aioSetLimitsW", [a] => go (setLimitsW (a, x 0, x 1))
  | "aioBufferSizeW", [a] => go (bufferSizeW a)
  | "aioGetLimitsW", [a] => go (getLimitsW a)
  | "aioWriteW", [a, b] => go (writeW (a, b))
  | "aioWriteEof", [a] => go (writeEof a)
  | "aioCanWriteEof", [a] => go (canWriteEof a)
  | "aioAbortW", [a] => go (abortW a)
  | "aioSendtoD", [a, b] => go (sendtoD (a, b, x 0))
  | "aioAbortD", [a] => go (abortD a)
  | "aioGetPid", [a] => go (getPid a)
  | "aioGetReturncode", [a] => go (getReturncode a)
  | "aioGetPipe", [a, b] => go (getPipe (a, b))
  | "aioSendSignal", [a, b] => go (sendSignal (a, b))
  | "aioTerminateS", [a] => go (terminateS a)
  | "aioKillS", [a] => go (killS a)
  | "aioBufferSizeF", [a] => go (bufferSizeF a)
  | "aioTransInit", [a] => go (transInit (a, x 0))
  | "aioGetExtra", [a, b] => go (getExtra (a, b, x 0))
  | "aioWriteLines", [a, b, .str t] => go (writeLines ⟨a, b, fun _ => t⟩)
  | "aioFlowInit", [a] => go (flowInit (a, x 0, x 1))
  | "aioPauseMaybe", [a] => go (pauseMaybe a)
  | "aioResumeMaybe", [a] => go (resumeMaybe a)
  | "aioGetLimits", [a] => go (getLimits a)
  | "aioSetLimits", [a] => go (setLimits (a, x 0, x 1))
  | "aioSetLimitsF", [a] => go (setLimitsF (a, x 0, x 1))
  | s, _ => throw s
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
