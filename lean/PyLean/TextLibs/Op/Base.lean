import PyLean.TextLibs.Pl.Base

/-!
The words for Lib/optparse.py, CPython 3.15.2, over the world of steps of Sh/Base.lean. `gettext` is the module's name `_`. `fmt % x` is a step where the right side is not a tuple written there, or the format has `*` or `%x`; the compiler
makes `'...%s...' % (a, b)` into the texts of `a` and `b`, each taken before the next is looked at. A loop over a list of an object asks an iterator for each item when the pass before has ended, so a pass that changes the list is
seen by the next one. A new empty list or dict that others get to see is a step, `[]` or `{}`, that gives the object.
-/

namespace PyLean.TextLibs.Op

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (raise tryX Tries tries_congr cs)

section
variable {U O α β : Type} (W : World U O)

/-- `fmt % x` -/
def fmt (t : String) (x : O) : M U O O := W.call "_ % _" [W.s t, x]
/-- `sep.join(l)` -/
def join (t : String) (x : O) : M U O O := W.call "_.join(_)" [W.s t, x]
/-- `gettext(text)` -/
def tr (t : String) : M U O O := W.call "gettext(_)" [W.s t]
/-- `x in (a, b, ...)` for a tuple of texts that is written there -/
def oneOf (x : O) (l : List String) : M U O Bool := do
  let r ← seekX (fun (_ : Unit) t => do if (← W.test "_ == _" [x, W.s t]) = true then return .inr () else return .inl ()) l ()
  return r.isSome
/-- `for x in o:` with at most `n` passes -/
def over (n : Nat) (o : O) (b : β) (body : β → O → M U O β) : M U O β := do forX W body (← W.call "iter(_)" [o]) n b

/-- One of the texts is equal to `x`; they are compared from the left, and the first that is ends the search. -/
def OneOf (h : O → U → Prop) (x : O) (l : List String) (s : U) (k : Bool → U → Prop) : Prop :=
  Seek (fun (_ : Unit) t s k => Go h (W.test "_ == _" [x, W.s t]) s fun b s => if b = true then k (.inr ()) s else k (.inl ()) s) l () s fun r s => k r.isSome s
theorem oneOf_is {h : O → U → Prop} {x : O} {l : List String} {s : U} {k : Bool → U → Prop} : Tries (oneOf W x l s) k h ↔ OneOf W h x l s k := by
  unfold oneOf OneOf; push []; symm; apply seek_iff; intro _ _ _ _; push []
/-- The iterator of `o` is asked for, and then for each item when the pass before has ended. -/
def Over (h : O → U → Prop) (n : Nat) (o : O) (b : β) (step : β → O → U → (β → U → Prop) → Prop) (s : U) (k : β → U → Prop) : Prop := Go h (W.call "iter(_)" [o]) s fun it s => For W h step it n b s k
theorem over_is {h : O → U → Prop} {n : Nat} {o : O} {b : β} {body : β → O → M U O β} {s : U} {k : β → U → Prop} :
    Tries (over W n o b body s) k h ↔ Over W h n o b (fun b x s k => Tries (body b x s) k h) s k := by
  unfold over Over; push []; refine tries_congr (fun it s => ?_) fun _ _ => Iff.rfl
  symm; apply for_iff; intro _ _ _ _; exact Iff.rfl
theorem over_congr {h : O → U → Prop} {n : Nat} {o : O} {b : β} {step : β → O → U → (β → U → Prop) → Prop} {s : U} {k k' : β → U → Prop} (H : ∀ b s, k b s ↔ k' b s) : Over W h n o b step s k ↔ Over W h n o b step s k' := by
  have : k = k' := funext fun b => funext fun s => propext (H b s)
  rw [this]
end
/-- `raise C(m, self)` -/
abbrev RaiseIt {U O : Type} (W : World U O) (h : O → U → Prop) (c : String) (m self : O) (s : U) : Prop := h (W.exc c [m, self]) s
/-- `raise C(text % x)`; `raise OptionError(text % x, self)` -/
abbrev RaiseF {U O : Type} (W : World U O) (h : O → U → Prop) (c t : String) (x : O) (s : U) : Prop := Go h (W.call "_ % _" [W.str (cs t), x]) s fun m s => h (W.exc c [m]) s
abbrev BadOpt {U O : Type} (W : World U O) (h : O → U → Prop) (self : O) (t : String) (x : O) (s : U) : Prop := Go h (W.call "_ % _" [W.str (cs t), x]) s fun m s => h (W.exc "OptionError" [m, self]) s
macro "with " x:ident " := " m:term:max b:term:max "; " p:term : term => `($m $b $(Lean.mkIdent `s) fun $x $(Lean.mkIdent `s) => $p)
/-- Goes on to the end where the two sides divide the cases in another order -/
macro "steps" : tactic => `(tactic| repeat' (first | contradiction | with_reducible rfl | nx | split | rfl))
/-- Both sides are the same steps, with the loops. -/
macro "same_op " f:ident g:ident "[" l:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (intro a s R; rw [run_iff]; repeat (cases ‹_ × _›)
             unfold $f $g; push [ite_true, ite_false, eq_self, Bool.false_eq_true, Bool.true_eq_false, oneOf_is, over_is, fmt, join, tr, RaiseIt, RaiseF, BadOpt, $l,*]))
end PyLean.TextLibs.Op
