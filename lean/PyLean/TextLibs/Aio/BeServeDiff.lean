import PyLean.TextLibs.Aio.BeAddr
import PyLean.TextLibs.Sk.Diff

/-! Handler for the cases of difftest/textlibs_aioserve.py -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli

/-- Lib/asyncio/base_events.py, the functions of the module, _SendfileFallbackProtocol and Server; `x i` is the i-th argument that may be left out. -/
def kopServe (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let o ← left j
  let x := fun i => sixth o i
  let go := fun p : L V => (return total fun w s => p.run 3000 w s : Except String (M V))
  match s, args with
  | "abvHandle", [a] => go (bvHandle a)
  | "abvPipe", [a] => go (bvPipe a)
  | "abvPort", [a] => go (bvPort a)
  | "abvDone", [a] => go (bvDone a)
  | "abvDelay", [a] => go (bvDelay a)
  | "abvNoDelay", [a] => go (bvNoDelay a)
  | "abvSsl", [a, .bool b] => go (bvSsl (a, b))
  | "abvAddr", [h, p, f, t, q, .bool b] => go (avInfo ⟨h, p, f, t, q, x 0, x 1, b⟩)
  | "abvMix", [a] => go (avMix (a, x 0))
  | "asnMake", [a, b] => go (sfMake (a, b))
  | "asnDrain", [a, .bool b] => go (coF "_SendfileFallbackProtocol.drain" id sfDrain (a, b))
  | "asnMade", [a, b] => go (sfMade (a, b))
  | "asnLost", [a, b] => go (sfLost (a, b))
  | "asnPause", [a] => go (sfPause a)
  | "asnResume", [a] => go (sfResume a)
  | "asnData", [a, b] => go (sfData (a, some b))
  | "asnEof", [a] => go (sfData (a, none))
  | "asnRestore", [a, .bool b] => go (coF "_SendfileFallbackProtocol.restore" id sfRestore (a, b))
  | "asvMake", [a, l, k, f, c, b, h] => go (svMake ⟨a, l, k, f, c, b, h, x 0⟩)
  | "asvShow", [a] => go (svShow a)
  | "asvAttach", [a, b] => go (svAttach (a, b))
  | "asvDetach", [a, b] => go (svDetach (a, b))
  | "asvWake", [a] => go (svWake a)
  | "asvStart", [a] => go (svStart a)
  | "asvLoop", [a] => go (readOf "_loop" a)
  | "asvServing", [a] => go (readOf "_serving" a)
  | "asvSocks", [a] => go (svSocks a)
  | "asvClose", [a] => go (svClose a)
  | "asvCloseAll", [a] => go (svCloseAll a)
  | "asvAbortAll", [a] => go (svAbortAll a)
  | "asvBegin", [a, .bool b] => go (coF "Server.start_serving" id svBegin (a, b))
  | "asvForever", [a, .bool b] => go (coF "Server.serve_forever" id svForever (a, b))
  | "asvWait", [a, .bool b] => go (coF "Server.wait_closed" id svWait (a, b))
  | s, _ => throw s
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
