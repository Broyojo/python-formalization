import PyLean.TextLibs.Rt.Val
import PyLean.TextLibs.Pl.Base

/-! The tactic that runs a body in the world of values -/

namespace PyLean.TextLibs.Rt
open PyLean.CoreLibs.Cli (raise tryX cs bind_run pure_run raise_run)
theorem getD_l0 {α : Type} (x : α) (l : List α) (d : α) : (x :: l).getD 0 d = x := rfl
/-- Runs the steps of a body one after the other; the rest is about values. -/
macro "run" "[" l:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [rrun, ↓bind_run, ↓pure_run, ↓raise_run, ↓ite_run, ↓PyLean.TextLibs.Sh.do_, PyLean.TextLibs.Sh.asks, PyLean.TextLibs.Sh.fail, PyLean.TextLibs.Sh.World.s, look, also, alsoT, Option.getD_some, Option.getD_none, String.reduceEq, reduceCtorEq, false_implies, implies_true, forall_const, List.cons.injEq, and_false, false_and, and_true, true_and, reduceIte, Bool.not_true, Bool.not_false, Bool.true_eq_false, Bool.false_eq_true, Nat.reduceAdd, Nat.reduceEqDiff, Nat.zero_add, $l,*])
end PyLean.TextLibs.Rt
