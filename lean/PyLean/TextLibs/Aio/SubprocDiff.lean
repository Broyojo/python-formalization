import PyLean.TextLibs.Aio.BaseSub
import PyLean.TextLibs.Sk.Diff

/-! Handler for the cases of difftest/textlibs_aiosubproc.py -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli

/-- Lib/asyncio/subprocess.py and base_subprocess.py; `x i` is the i-th argument that may be left out. -/
def kopSubproc (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let o ← left j
  let x := fun i => sixth o i
  let go := fun p : L V => (return total fun w s => p.run 3000 w s : Except String (M V))
  let co := fun (n : String) (b : Bool) (p : L V) => go (coF n id (fun _ : Unit => p) ((), b))
  let child := fun (c : List V) (k : V) => (⟨c, x 0, x 1, x 2, x 3, names' k⟩ : ChildBy)
  match s, args with
  | "spcInit", [o, l, p] => go (spInit (o, l, p))
  | "spcRepr", [o] => go (spRepr o)
  | "spcMade", [o, t] => go (spMade (o, t))
  | "spcData", [o, f, d] => go (spData (o, f, d))
  | "spcLost", [o, f, e] => go (spLost (o, f, e))
  | "spcExited", [o] => go (spExited o)
  | "spcMaybe", [o] => go (spMaybe o)
  | "spcWaiter", [o, t] => go (spWaiter (o, t))
  | "spcInit2", [o, t, p, l] => go (prInit (o, t, p, l))
  | "spcShow", [o] => go (prRepr o)
  | "spcCode", [o] => go (prCode o)
  | "spcWait", [o, .bool b] => co "Process.wait" b (prWait o)
  | "spcSignal", [o, k] => go (prSignal (o, k))
  | "spcTerm", [o] => go (prTerm o)
  | "spcKill", [o] => go (prKill o)
  | "spcFeed", [o, .bool b, d] => co "Process._feed_stdin" b (prFeed (o, d))
  | "spcNoop", [o, .bool b] => co "Process._noop" b (prNoop o)
  | "spcRead", [o, .bool b, k] => co "Process._read_stream" b (prRead (o, k))
  | "spcComm", [o, .bool b] => co "Process.communicate" b (prComm (o, x 0))
  | "spcShell", [.bool b, c, k] => co "create_subprocess_shell" b (spChild "subprocess_shell" (child [c] k))
  | "spcExec", [.bool b, c, a, k] => co "create_subprocess_exec" b (spChild "subprocess_exec" (child (c :: a.members.getD []) k))
  | "spcMake", [l, o] => go (spMake (l, o))
  | "abpInit", [o, l, p, a, sh, i, u, e, n, k] => go (bsInit ⟨o, l, p, a, sh, i, u, e, n, x 0, x 1, names' k⟩)
  | "abpRepr", [o] => go (bsRepr o)
  | "abpStart", [o, a, sh, i, u, e, n, k] => go (bsStart ⟨o, .none, .none, a, sh, i, u, e, n, none, none, names' k⟩)
  | "abpSetProto", [o, p] => go (bsSetProto (o, p))
  | "abpClose", [o] => go (bsClose o)
  | "abpDel", [o] => go (bsDel (o, x 0))
  | "abpPipeT", [o, k] => go (bsPipeT (o, k))
  | "abpCheck", [o] => go (bsCheck o)
  | "abpSignal", [o, k] => go (bsSignal (o, k))
  | "abpTerm", [o] => go (bsSend 15 o)
  | "abpKill", [o] => go (bsSend 9 o)
  | "abpPipes", [o, .bool b, w] => co "BaseSubprocessTransport._connect_pipes" b (bsPipes (o, w))
  | "abpProto", [.str c, o, .int k] => go (bsProto (String.ofList (c.map Char.ofNat), o, k))
  | "abpCall", [o, c, a] => go (bsCall (o, c, a.members.getD []))
  | "abpLost", [o, k, e] => go (bsLost (o, k, e))
  | "abpData", [o, k, d] => go (bsData (o, k, d))
  | "abpExited", [o, r] => go (bsExited (o, r))
  | "abpWait", [o, .bool b] => co "BaseSubprocessTransport._wait" b (bsWait o)
  | "abpFinish", [o] => go (bsFinish o)
  | "abpGone", [o, e] => go (bsGone (o, e))
  | "awpInit", [o, p, k] => go (wpInit (o, p, k))
  | "awpMade", [o, t] => go (wpMade (o, t))
  | "awpRepr", [o] => go (wpRepr o)
  | "awpLost", [o, e] => go (wpLost (o, e))
  | "awpPause", [o] => go (wpFlow "pause_writing" o)
  | "awpResume", [o] => go (wpFlow "resume_writing" o)
  | "awpData", [o, d] => go (rpData (o, d))
  | s, [o] => if s.startsWith "abpField" then go (bsField (s.drop 8).toString o) else throw s
  | s, _ => throw s
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
