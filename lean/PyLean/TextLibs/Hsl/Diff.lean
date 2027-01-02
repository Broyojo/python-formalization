import PyLean.TextLibs.Sbi.Model
import PyLean.TextLibs.Cop.Model
import PyLean.TextLibs.Hst.Model
import PyLean.TextLibs.Hsl.Model
import PyLean.TextLibs.Tmt.Diff

/-! Handler for the cases of difftest/textlibs_sitecodehash.py: Lib/_sitebuiltins.py, Lib/codeop.py, Lib/http/__init__.py and Lib/hashlib.py -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- `x i` is the i-th argument that may be left out. -/
def kopSiteCode (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let o ← left j
  let x := fun i => sixth o i
  let go := fun p : L V => (return total fun w s => p.run 3000 w s : Except String (M V))
  let l := fun v : V => v.members.getD []
  match s, args with
  | "SB.make", [o, n, e] => go (sbiMake (o, n, e))
  | "SB.repr", [o] => go (sbiRepr o)
  | "SB.exit", [o] => go (sbiExit (o, x 0))
  | "SB.printer", [o, n, d] => go (sbiPrinter ⟨o, n, d, x 0, x 1⟩)
  | "SB.setup", [o] => go (sbiSetup o)
  | "SB.show", [o] => go (sbiShow o)
  | "SB.call", [o] => go (sbiCall o)
  | "SB.helper", [o] => go (sbiHelper o)
  | "SB.help", [a, k] => go (sbiHelp (l a, ctpNames k))
  | "CO.maybe", [c, t, f, m, g] => go (copMaybe ⟨c, t, f, m, g⟩)
  | "CO.plain", [t, f, m] => go (copPlain ⟨t, f, m, x 0, x 1⟩)
  | "CO.command", [t] => go (copCommand ⟨t, x 0, x 1, x 2⟩)
  | "CO.init", [o] => go (copInit o)
  | "CO.call", [o, t, f, m, k] => go (copCall ⟨o, t, f, m, x 0, ctpNames k⟩)
  | "CO.make", [o] => go (copMake o)
  | "CO.ask", [o, t] => go (copAsk ⟨o, t, x 0, x 1⟩)
  | "HS.status", [c, v, p] => go (hstStatus ⟨c, v, p, x 0⟩)
  | "HS.1", [.int n] => go (hstInformational n)
  | "HS.2", [.int n] => go (hstSuccess n)
  | "HS.3", [.int n] => go (hstRedirection n)
  | "HS.4", [.int n] => go (hstClient n)
  | "HS.5", [.int n] => go (hstServer n)
  | "HS.method", [c, v, d] => go (hstMethod (c, v, d))
  | "HS.repr", [o] => go (hstRepr o)
  | "HL.builtin", [n] => go (hslBuiltin n)
  | "HL.open", [.str n] => go (hslOpen (toS n))
  | "HL.py", [n, a, k] => go (hslNew ⟨n, l a, ctpNames k⟩)
  | "HL.new", [n, a, k] => go (hslHashNew ⟨n, l a, ctpNames k⟩)
  | "HL.file", [f, d] => go (hslFile ⟨f, d, x 0⟩)
  | _, _ => throw s

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
