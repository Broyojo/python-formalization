import PyLean.CoreLibs.ValMod.Base
/-! The tactic that runs a body in the world of values -/
namespace PyLean.CoreLibs.ValMod
open PyLean.CoreLibs.Cli (raise cs bind_run pure_run raise_run)
/-- Runs the steps of a body one after the other; the rest is about values. -/
macro "run" "[" l:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [vrun, ↓bind_run, ↓pure_run, ↓raise_run, ↓ite_run, ↓catchX_run, ↓NetMod.joined, NetMod.unp, ↓PyLean.TextLibs.Sh.do_, look, also, alsoT, Option.getD_some, Option.getD_none, List.getD_cons_zero, List.getD_cons_succ, List.length_cons, List.length_nil, String.reduceEq, reduceCtorEq, false_implies, implies_true, forall_const, List.cons.injEq, and_false, false_and, reduceIte, Bool.not_true, Bool.not_false, Bool.true_eq_false, Bool.false_eq_true, Nat.reduceAdd, Nat.reduceEqDiff, Nat.zero_add, $l,*])
/-- The same twice, for a body with steps whose result is known only after others -/
macro "run2" "[" l:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (run [$l,*]; try run [$l,*]))
/-- The same in a hypothesis -/
macro "run" "[" l:Lean.Parser.Tactic.simpLemma,* "]" "at" h:ident : tactic =>
  `(tactic| simp only [vrun, ↓bind_run, ↓pure_run, ↓raise_run, ↓ite_run, ↓catchX_run, ↓NetMod.joined, NetMod.unp, ↓PyLean.TextLibs.Sh.do_, look, also, alsoT, Option.getD_some, Option.getD_none, List.getD_cons_zero, List.getD_cons_succ, List.length_cons, List.length_nil, String.reduceEq, reduceCtorEq, false_implies, implies_true, forall_const, List.cons.injEq, and_false, false_and, reduceIte, Bool.not_true, Bool.not_false, Bool.true_eq_false, Bool.false_eq_true, Nat.reduceAdd, Nat.reduceEqDiff, Nat.zero_add, $l,*] at $h:ident)
end PyLean.CoreLibs.ValMod
