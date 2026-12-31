import PyLean.TextLibs.Aio.BeBind
import PyLean.TextLibs.Sk.Diff

/-! Handler for the cases of difftest/textlibs_aiodial.py -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli

/-- What stands in the list my_exceptions behind a call of _connect_sock(), however it ends -/
def keptBy (a : DialBy) : L V := do
  let _ ← tryL (cdConnect a) ["BaseException"]
  let c ← lift (fun _ s => (.ok ((s.attrs (cs "my_exceptions")).bind lstIn), s) : M (Option (List V)))
  return match c with | some l => V.list l | none => .none
/-- Lib/asyncio/base_events.py, the sockets of the connections; `x i` is the i-th argument that may be left out. -/
def kopDial (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let o ← left j
  let x := fun i => sixth o i
  let go := fun p : L V => (return total fun w s => p.run 3000 w s : Except String (M V))
  let co := fun (n : String) (b : Bool) (p : L V) => go (coF ("BaseEventLoop." ++ n) id (fun _ : Unit => p) ((), b))
  match s, args with
  | "adlConnect", [o, .bool b, e, i] => co "_connect_sock" b (cdConnect ⟨o, e, i, x 0⟩)
  | "adlKept", [o, e, i] => go (keptBy ⟨o, e, i, x 0⟩)
  | "adlOneOf", [o, a, l] => go (do let _ ← lift (newCell "exceptions"); cdOneOf (o, a, l))
  | "adlOpen", [o, .bool b, f] => co "create_connection" b (cdOpen ⟨o, f, x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, x 8, x 9, x 10, x 11, x 12, x 13⟩)
  | "adlServe", [o, .bool b, f, .bool six, .bool px] => co "create_server" b (cbServe ⟨o, f, x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, x 8, x 9, x 10, x 11, x 12, six, px⟩)
  | "adlGram", [o, .bool b, f] => co "create_datagram_endpoint" b (cgOpen ⟨o, f, x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7⟩)
  | "adlSock", [o, .bool b, k, f, z, c] => co "_sock_sendfile_fallback" b (ckSock ⟨o, k, f, z, c⟩)
  | "adlWire", [o, .bool b, k, f, z, c] => co "_sendfile_fallback" b (ckWire ⟨o, k, f, z, c⟩)
  | s, _ => throw s
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
