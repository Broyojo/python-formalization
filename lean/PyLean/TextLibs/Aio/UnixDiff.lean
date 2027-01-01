import PyLean.TextLibs.Aio.UnixSend
import PyLean.TextLibs.Aio.UnixKids
import PyLean.TextLibs.Aio.WireDiff

/-! Handler for the cases of difftest/textlibs_aiounix.py -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli

/-- Lib/asyncio/unix_events.py; `x i` is the i-th argument that may be left out. The class of each object of the test is called AnObject. -/
def kopUnix (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let o ← left j
  let x := fun i => sixth o i
  let go := fun p : L V => (return total fun w s => p.run 3000 w s : Except String (M V))
  let wait := fun (n : String) (b : Bool) (p : L V) => go (coF n id (fun _ : Unit => p) ((), b))
  let hurt := fun (v : V) (f : X → L V) => match asX v with | some e => go (f e) | none => (throw s : Except String (M V))
  let l := fun v : V => v.members.getD []
  match s, args with
  | "augNoop", [a, b] => go (usgNoop (a, b))
  | "augCode", [v] => go (usgCode v)
  | "augCan", [] => go (usgCan ())
  | "augInit", [o] => go (usgInit (o, x 0))
  | "augClose", [o] => go (usgClose o)
  | "augData", [o, d] => go (usgData (o, d))
  | "augCheck", [o, v] => go (usgCheck (o, v))
  | "augAdd", [o, v, c, a] => go (usgAdd ⟨o, v, c, l a⟩)
  | "augHandle", [o, v] => go (usgHandle (o, v))
  | "augRemove", [o, v] => go (usgRemove (o, v))
  | "augPipeR", [o, q, p] => go (usgPipe "_UnixReadPipeTransport" ⟨o, q, p, x 0, x 1⟩)
  | "augPipeW", [o, q, p] => go (usgPipe "_UnixWritePipeTransport" ⟨o, q, p, x 0, x 1⟩)
  | "aucDial", [o, .bool b, f] => wait "_UnixSelectorEventLoop.create_unix_connection" b (ucDial ⟨o, f, x 0, x 1, x 2, x 3, x 4, x 5⟩)
  | "aucHost", [o, .bool b, f] => wait "_UnixSelectorEventLoop.create_unix_server" b (ucHear ⟨o, f, x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7⟩)
  | "aucStop", [o, q] => go (ucStop (o, q))
  | "ausNative", [o, .bool b, q, f, i, c] => wait "_UnixSelectorEventLoop._sock_sendfile_native" b (ufSend ⟨o, q, f, i, c⟩)
  | "ausStep", [o, f, r, q, n, i, c, k, t] => go (ufStep ⟨o, f, r, q, n, i, c, k, t⟩)
  | "ausPlace", [o, n, i] => go (ufPlace (o, n, i))
  | "ausWatch", [o, f, q] => go (ufWatch (o, f, q))
  | "ausCb", [o, q, f] => go (ufCb (o, q, f))
  | "aurInit", [o, l, q, p] => go (urInit ⟨o, l, q, p, x 0, x 1⟩)
  | "aurAdd", [o, n, c] => go (urAdd (o, n, c))
  | "aurReading", [o] => go (urReading o)
  | "aurRepr", [o] => go (urRepr o)
  | "aurReady", [o] => go (urReady o)
  | "aurPause", [o] => go (urPause o)
  | "aurResume", [o] => go (urResume o)
  | "aurSetProto", [o, p] => go (urSetProto (o, p))
  | "aurField_protocol", [o] => go (stField "_protocol" o)
  | "aurField_closing", [o] => go (stField "_closing" o)
  | "aurClose", [o] => go (urClose o)
  | "aurDel", [o] => go (urDel (o, x 0))
  | "aurFatal", [o, e] => hurt e fun e => urFatal (o, e, x 0)
  | "aurShut", [o, e] => go (urShut (o, e))
  | "aurGone", [o, e] => go (urGone (o, e))
  | "auwInit", [o, l, q, p] => go (uwInit ⟨o, l, q, p, x 0, x 1⟩)
  | "auwRepr", [o] => go (uwRepr o)
  | "auwSize", [o] => go (uwSize o)
  | "auwReady", [o] => go (uwReady o)
  | "auwWrite", [o, d] => go (uwWrite (o, d))
  | "auwNext", [o] => go (uwNext o)
  | "auwCan", [o] => go (uwCan o)
  | "auwEof", [o] => go (uwEof o)
  | "auwSetProto", [o, p] => go (urSetProto (o, p))
  | "auwField_protocol", [o] => go (stField "_protocol" o)
  | "auwField_closing", [o] => go (stField "_closing" o)
  | "auwClose", [o] => go (uwClose o)
  | "auwDel", [o] => go (urDel (o, x 0))
  | "auwAbort", [o] => go (uwAbort o)
  | "auwFatal", [o, e] => hurt e fun e => uwFatal (o, e, x 0)
  | "auwShut", [o] => go (uwShut (o, x 0))
  | "auwGone", [o, e] => go (urGone (o, e))
  | "aukMake", [o, .bool b, p, a, h, i, u, e, z, k] => wait "_UnixSelectorEventLoop._make_subprocess_transport" b (ukMake ⟨o, p, a, h, i, u, e, z, x 0, names' k⟩)
  | "aukTell", [o, p, r, t] => go (ukTell (o, p, r, t))
  | "aukStart", [o, a, h, i, u, e, z, k] => go (ukStart ⟨o, .none, a, h, i, u, e, z, none, names' k⟩)
  | "aukAdd", [o, p, c, a] => go (ukAdd ⟨o, p, c, l a⟩)
  | "aukWait", [o, p, d, c, a] => go (ukWait ⟨o, p, d, c, a⟩)
  | "aukInit", [o] => go (ukInit o)
  | "aukDel", [o] => go (ukDel (o, x 0))
  | "aukThread", [o, p, c, a] => go (ukThread ⟨o, p, c, l a⟩)
  | "aukRun", [o, q, p, c, a] => go (ukRun ⟨o, q, p, c, a⟩)
  | "aukNotify", [o, q, p, c, a] => go (ukNotify ⟨o, q, p, c, a⟩)
  | "aukReap", [o, q, p] => go (ukReap (o, q, p))
  | s, _ => throw s
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
