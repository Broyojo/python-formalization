import PyLean.TextLibs.Sh.Base

/-!
The words of the statements about Lib/pathlib/__init__.py, CPython 3.15.2, over the world of steps of Sh/Base.lean. In a statement `s` is the state before the next step, `k` what holds after the function has given a
value, and `h` what holds after it has raised.
-/

namespace PyLean.TextLibs.Pl

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (raise tryX Tries cs)

/-- A text of the source -/
abbrev _root_.PyLean.TextLibs.Sh.World.s {U O : Type} (W : World U O) (x : String) : O := W.str (cs x)
/-- `after x := m; p`: the step `m` is made; if it raises, that is the outcome, and after its value `x` comes `p`. -/
macro "after " x:ident " := " m:term "; " p:term : term => `(Go $(Lean.mkIdent `h) $m $(Lean.mkIdent `s) fun $x $(Lean.mkIdent `s) => $p)
/-- The same for a step whose value is not used -/
macro "then! " m:term "; " p:term : term => `(Go $(Lean.mkIdent `h) $m $(Lean.mkIdent `s) fun _ $(Lean.mkIdent `s) => $p)
/-- The truth of what a call gives -/
macro "ask " x:ident " := " n:term:max a:term "; " p:term : term => `(Asks $(Lean.mkIdent `W) $(Lean.mkIdent `h) $n $a $(Lean.mkIdent `s) fun $x $(Lean.mkIdent `s) => $p)
/-- `after x := m except C as e => g; p`: an exception of the class `C` goes to `g`. -/
macro "after " x:ident " := " m:term " except " c:term " as " e:ident " => " g:term "; " p:term : term =>
  `(Go (Exc $(Lean.mkIdent `W) $c (fun $e $(Lean.mkIdent `s) => $g) $(Lean.mkIdent `h)) $m $(Lean.mkIdent `s) fun $x $(Lean.mkIdent `s) => $p)
/-- The function gives `v`. -/
macro "gives " v:term:max : term => `($(Lean.mkIdent `k) $v $(Lean.mkIdent `s))
/-- The function raises the class with the text. -/
macro "raises " c:term:max t:term:max : term => `(Fail $(Lean.mkIdent `W) $(Lean.mkIdent `h) $c $t $(Lean.mkIdent `s))
/-- The one proof: both sides are the same steps. -/
macro "same_steps " f:ident g:ident "[" l:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (intro a s R; rw [run_iff]; repeat (cases ‹_ × _›)
             unfold $f $g; push [ite_true, ite_false, eq_self, Bool.false_eq_true, Bool.true_eq_false, $l,*]))
end PyLean.TextLibs.Pl
