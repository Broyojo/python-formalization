import PyLean.TextLibs.Aio.Runners
import PyLean.TextLibs.Aio.WrongEvents

/-! Lib/asyncio/timeouts.py: what the wrong functions are tried on -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- None -/
abbrev nn : A := ok
def sA (n : String) : A := .ok (stT n)
def canc : A := err "CancelledError" ["BaseException"]
def cancV : V := excObj (builtinX "CancelledError" ["BaseException"] (cs "x"))
def oseV : V := excObj (builtinX "OSError" [] (cs "x"))

def oseE : ExitArgs × Bool := (⟨me1, cls "OSError", oseV, .none⟩, true)
def exT (e : V := .obj 6) (k : String := "CancelledError") (aw : Bool := true) : ExitArgs × Bool := (⟨me1, cls k, e, .none⟩, aw)
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
