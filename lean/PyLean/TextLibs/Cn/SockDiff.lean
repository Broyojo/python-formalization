import PyLean.TextLibs.Cn.Xml
import PyLean.TextLibs.Esf.Diff
import PyLean.TextLibs.Pos.Diff
import PyLean.TextLibs.Tmt.Diff
import PyLean.TextLibs.Hsl.Diff
import PyLean.TextLibs.Asl.Diff
import PyLean.TextLibs.Ptm.Diff
import PyLean.TextLibs.Pya.Diff
import PyLean.TextLibs.Rlc.Diff
import PyLean.TextLibs.Clz.Diff
import PyLean.TextLibs.Txp.Diff
import PyLean.TextLibs.Scm.Diff
import PyLean.TextLibs.Cip.Diff
import PyLean.TextLibs.Fip.Diff
import PyLean.TextLibs.Cii.Diff
import PyLean.TextLibs.Ciq.Diff
import PyLean.TextLibs.Tmm.Diff
import PyLean.TextLibs.Pyk.Diff
import PyLean.TextLibs.Pyc.Diff
import PyLean.TextLibs.Lcl.Diff
import PyLean.TextLibs.Ctp.Diff
import PyLean.TextLibs.Cn.PipeConn
import PyLean.TextLibs.Sy.Diff
import PyLean.TextLibs.Cx.Diff
import PyLean.TextLibs.Pr.Diff
import PyLean.TextLibs.Du.Diff
import PyLean.TextLibs.Aio.TransDiff
import PyLean.TextLibs.Aio.EventsDiff
import PyLean.TextLibs.Aio.StreamsDiff
import PyLean.TextLibs.Aio.ScopesDiff
import PyLean.TextLibs.Aio.SmallDiff
import PyLean.TextLibs.Aio.CallGraphDiff
import PyLean.TextLibs.Aio.BeDiff
import PyLean.TextLibs.Aio.BeServeDiff
import PyLean.TextLibs.Aio.BeConnDiff
import PyLean.TextLibs.Aio.BeDialDiff
import PyLean.TextLibs.Aio.StagDiff
import PyLean.TextLibs.Aio.UnixDiff
import PyLean.TextLibs.Aio.SslDiff
import PyLean.TextLibs.Aio.ReplMainDiff
import PyLean.TextLibs.Aio.ToolsDiff
import PyLean.TextLibs.Aio.ProDiff
import PyLean.TextLibs.Tls.Diff
import PyLean.TextLibs.Ctu.Diff
import PyLean.TextLibs.Lzb.Diff
import PyLean.TextLibs.Zco.Diff
import PyLean.TextLibs.Hma.Diff
import PyLean.TextLibs.Cod.Diff
import PyLean.TextLibs.Cpr.Diff
import PyLean.TextLibs.Sgn.Diff
import PyLean.TextLibs.Asc.Diff

/-! Handler for the cases of difftest/textlibs_mpsockets.py -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli

/-- The rest of Lib/multiprocessing/connection.py; `x i` is the i-th argument that may be left out. -/
def kopSock (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let o ← left j
  let x := fun i => sixth o i
  let go := fun p : L V => (return total fun w s => p.run 2000 w s : Except String (M V))
  match s, args with
  | "listenInit", [a] => go (listenInit ⟨a, x 0, x 1, x 2, x 3⟩)
  | "listenAccept", [a] => go (listenAccept a)
  | "listenClose", [a] => go (listenClose a)
  | "belowAddress", [a] => go (belowP "_address" a)
  | "belowLast", [a] => go (belowP "_last_accepted" a)
  | "listenEnter", [a] => go (listenEnter a)
  | "listenExit", [a, b, c, d] => go (listenExit (a, b, c, d))
  | "clientM", [a] => go (clientM ⟨a, x 0, x 1⟩)
  | "pipeM", [] => go (pipeM (x 0))
  | "pipeW", [] => go (pipeW (x 0))
  | "sockInit", [a, b, c] => go (sockInit ⟨a, b, c, x 0⟩)
  | "sockAccept", [a] => go (sockAccept a)
  | "sockClose", [a] => go (sockClose a)
  | "sockClient", [a] => go (sockClient a)
  | "pipeClose", [a] => go (pipeClose (a, x 0))
  | "pipeSend", [a, b] => go (pipeSend (a, b))
  | "pipeRecv", [a] => go (pipeRecv (a, x 0))
  | "pipePoll", [a, b] => go (pipePoll (a, b))
  | "moreData", [a, b, c] => go (moreData (a, b, c))
  | "wrapInit", [a, b, c, d] => go (wrapInit (a, b, c, d))
  | "wrapSend", [a, b] => go (wrapSend (a, b))
  | "wrapRecv", [a] => go (wrapRecv a)
  | "xmlDumps", [a] => go (xmlDumps a)
  | "xmlLoads", [a] => go (xmlLoads a)
  | "xmlAccept", [a] => go (xmlAccept a)
  | "xmlClient", [a, k] => go (xmlClient (a.members.getD [], names' k))
  | "waitM", [a] => go (waitM (a, x 0))
  | "reduceConn", [a] => go (reduceConn a)
  | "rebuildConn", [a, b, c] => go (rebuildConn (a, b, c))
  | s, _ => match Sy.kopSync j s args with | .ok m => return m | .error _ => match Sy.Cx.kopContext j s args with | .ok m => return m | .error _ => match Sy.Pr.kopProcess j s args with | .ok m => return m | .error _ => match Sy.Du.kopDummy j s args with | .ok m => return m | .error _ => match Sy.Aio.kopTrans j s args with | .ok m => return m | .error _ => match Sy.Aio.kopEvents j s args with | .ok m => return m | .error _ => match Sy.Aio.kopStreams j s args with | .ok m => return m | .error _ => match Sy.Aio.kopScopes j s args with | .ok m => return m | .error _ => match Sy.Aio.kopSmall j s args with | .ok m => return m | .error _ => match Sy.Aio.kopGraph j s args with | .ok m => return m | .error _ => match Sy.Aio.kopBase j s args with | .ok m => return m | .error _ => match Sy.Aio.kopServe j s args with | .ok m => return m | .error _ => match Sy.Aio.kopConn j s args with | .ok m => return m | .error _ => match Sy.Aio.kopDial j s args with | .ok m => return m | .error _ => match Sy.Aio.kopStag j s args with | .ok m => return m | .error _ => match Sy.Aio.kopSubproc j s args with | .ok m => return m | .error _ => (match Sy.Aio.kopSelect j s args with | .ok m => .ok m | .error _ => (match Sy.Aio.kopWire j s args with | .ok m => return m | .error _ => (match Sy.Aio.kopUnix j s args with | .ok m => .ok m | .error _ => (match Sy.Aio.kopSsl j s args with | .ok m => .ok m | .error _ => (match Sy.Aio.kopRepl j s args with | .ok m => .ok m | .error _ => (match Sy.Aio.kopTools j s args with | .ok m => .ok m | .error _ => (match Sy.Aio.kopPro j s args with | .ok m => .ok m | .error _ => (match Sy.Aio.kopTls j s args with | .ok m => .ok m | .error _ => (match Sy.Aio.kopDbm j s args with | .ok m => .ok m | .error _ => (match Sy.Aio.kopCompile j s args with | .ok m => .ok m | .error _ => match Sy.Aio.kopTypes j s args with | .ok m => .ok m | .error _ => match Sy.Aio.kopUtil j s args with | .ok m => .ok m | .error _ => match Sy.Aio.kopLzb j s args with | .ok m => .ok m | .error _ => match Sy.Aio.kopBom j s args with | .ok m => .ok m | .error _ => match Sy.Aio.kopZco j s args with | .ok m => .ok m | .error _ => match Sy.Aio.kopHma j s args with | .ok m => .ok m | .error _ => match Sy.Aio.kopCod j s args with | .ok m => .ok m | .error _ => match Sy.Aio.kopCpr j s args with | .ok m => .ok m | .error _ => match Sy.Aio.kopSgn j s args with | .ok m => .ok m | .error _ => match Sy.Aio.kopAsc j s args with | .ok m => .ok m | .error _ => match Sy.Aio.kopEsf j s args with | .ok m => .ok m | .error _ => match Sy.Aio.kopCtp j s args with | .ok m => .ok m | .error _ => match Sy.Aio.kopPos j s args with | .ok m => .ok m | .error _ => match Sy.Aio.kopTmt j s args with | .ok m => .ok m | .error _ => match Sy.Aio.kopSiteCode j s args with | .ok m => .ok m | .error _ => match Sy.Aio.kopLcl j s args with | .ok m => .ok m | .error _ => match Sy.Aio.kopAsl j s args with | .ok m => .ok m | .error _ => match Sy.Aio.kopPtm j s args with | .ok m => .ok m | .error _ => match Sy.Aio.kopPya j s args with | .ok m => .ok m | .error _ => match Sy.Aio.kopRlc j s args with | .ok m => .ok m | .error _ => match Sy.Aio.kopClz j s args with | .ok m => .ok m | .error _ => match Sy.Aio.kopTxp j s args with | .ok m => .ok m | .error _ => match Sy.Aio.kopScm j s args with | .ok m => .ok m | .error _ => match Sy.Aio.kopCip j s args with | .ok m => .ok m | .error _ => match Sy.Aio.kopFip j s args with | .ok m => .ok m | .error _ => match Sy.Aio.kopCii j s args with | .ok m => .ok m | .error _ => match Sy.Aio.kopCiq j s args with | .ok m => .ok m | .error _ => match Sy.Aio.kopTmm j s args with | .ok m => .ok m | .error _ => match Sy.Aio.kopPyk j s args with | .ok m => .ok m | .error _ => Sy.Aio.kopPyc j s args))))))))))
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn
