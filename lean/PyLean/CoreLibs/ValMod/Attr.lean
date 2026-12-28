import Lean

/-! The rules that run a body in a world of values: a rule for each line of a table -/

namespace PyLean.CoreLibs.ValMod
open Lean Meta Elab

register_simp_attr vrun

/-- `table t`: each line of the table `t` is a rule. A step for which no line is known to hold stays as it is. -/
elab "table " n:ident : command => Command.liftTermElabM do
  let c ← realizeGlobalConstNoOverloadWithInfo n
  let some l ← getEqnsFor? c | throwError "no equations"
  for e in l do Attribute.add e `vrun (← `(attr| vrun))
end PyLean.CoreLibs.ValMod
