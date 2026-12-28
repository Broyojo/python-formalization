import Lean

/-! The rules that run a body in the world of `Val.lean`: one for each line of a table. The pattern is that of CoreLibs/ValMod. -/

namespace PyLean.TextLibs.Rt
open Lean Meta Elab

register_simp_attr rrun

/-- `rtable t`: each line of the table `t` is a rule. -/
elab "rtable " n:ident : command => Command.liftTermElabM do
  let c ← realizeGlobalConstNoOverloadWithInfo n
  let some l ← getEqnsFor? c | throwError "no equations"
  for e in l do Attribute.add e `rrun (← `(attr| rrun))
end PyLean.TextLibs.Rt
