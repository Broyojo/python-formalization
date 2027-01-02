import PyLean.TextLibs.Cod.Model
import PyLean.TextLibs.Hma.Diff

/-! Handler for the cases of difftest/textlibs_codemod.py -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- Lib/code.py; `x i` is the i-th argument that may be left out. -/
def kopCod (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let o ← left j
  let x := fun i => sixth o i
  let go := fun p : L V => (return total fun w s => p.run 3000 w s : Except String (M V))
  if !s.startsWith "K." then throw s else
  match (s.drop 2).toString, args with
  | "init", [o] => go (codInit (o, x 0))
  | "source", [o, t] => go (codSource ⟨o, t, x 0, x 1⟩)
  | "run", [o, c] => go (codRun (o, c))
  | "syntax", [o] => go (codSyntax ⟨o, x 0, match x 1 with | some v => [(cs "source", v)] | none => []⟩)
  | "trace", [o] => go (codTrace o)
  | "show", [o, t, v, b, .str c] => go (codShow ⟨o, t, v, b, c⟩)
  | "format", [o, t, v, b] => go (codFormat ⟨o, t, v, b⟩)
  | "write", [o, d] => go (codWrite (o, d))
  | "make", [o] => go (codMake ⟨o, x 0, x 1, x 2⟩)
  | "reset", [o] => go (codReset o)
  | "talk", [o] => go (codTalk ⟨o, x 0, x 1⟩)
  | "push", [o, l] => go (codPush ⟨o, l, x 0, x 1⟩)
  | "input", [o] => go (codInput (o, x 0))
  | "quitter", [o, n] => go (codQuitter (o, n))
  | "repr", [o] => go (codRepr o)
  | "call", [o] => go (codCall (o, x 0))
  | "top", [] => go (codTop ⟨x 0, x 1, x 2, x 3, x 4⟩)
  | _, _ => throw s

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
