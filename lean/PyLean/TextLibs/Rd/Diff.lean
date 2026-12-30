import PyLean.TextLibs.Rd.Share
import PyLean.TextLibs.Rd.Reduce
import PyLean.TextLibs.Sk.Diff

/-! Handler for the cases of difftest/textlibs_mpreduction.py -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Rd

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli

/-- Lib/multiprocessing/resource_sharer.py and reduction.py; `x i` is the i-th argument that may be left out. -/
def kopRd (j : Json) (s : String) (args : List V) : Except String (Option (M V)) := do
  let o ← left j
  let x := fun i => sixth o i
  let go := fun p : L V => (return some (total fun w s => p.run 1000 w s) : Except String (Option (M V)))
  match s, args with
  | "shDupInit", [a, f] => go (dupInit (a, f))
  | "shDupSend", [n, c, p] => go (dupSend (n, c, p))
  | "shDupClose", [n] => go (dupClose n)
  | "shDupDetach", [a] => go (dupDetach a)
  | "shInit", [a] => go (sharerInit a)
  | "shRegister", [a, f, g] => go (sharerRegister (a, f, g))
  | "shGet", [i] => go (getConnection i)
  | "shStop", [a] => go (sharerStop (a, x 0))
  | "shAfterfork", [a] => go (sharerAfterfork a)
  | "shStart", [a] => go (sharerStart a)
  | "shServe", [a, .bool m] => go (sharerServe (m, a))
  | "rdPickInit", a :: l => go (pickInit (a, l))
  | "rdPickRegister", [c, t, f] => go (pickRegister (c, t, f))
  | "rdPickDumps", [c, v] => go (pickDumps (c, v, x 0))
  | "rdDump", [v, f] => go (dumpF (v, f, x 0))
  | "rdSendfds", [k, l] => go (sendfds (k, l))
  | "rdRecvfds", [k, n] => go (recvfds (k, n))
  | "rdSendHandle", [c, h, p] => go (sendHandle (c, h, p))
  | "rdRecvHandle", [c] => go (recvHandle c)
  | "rdDupFd", [f, .bool h] => go (dupFd (h, f))
  | "rdMethod", [m] => go (reduceMethod m)
  | "rdCf", [m] => go (cF m)
  | "rdDescriptor", [m] => go (reduceDescriptor m)
  | "rdPartial", [m] => go (reducePartial m)
  | "rdRebuildPartial", [f, a, k] => go (rebuildPartial (f, a, k))
  | "rdSocket", [m] => go (reduceSocket m)
  | "rdRebuildSocket", [d, f, t, p] => go (rebuildSocket (d, f, t, p))
  | "rdAbstract", a :: l => go (abstractInit (a, l))
  | _, _ => return none
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Rd
