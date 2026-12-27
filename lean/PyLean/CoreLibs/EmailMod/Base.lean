import PyLean.TextLibs.Lg.Base

/-!
The words for Lib/email, CPython 3.15.2, over the world of steps of TextLibs/Sh/Base.lean. What a body does not compute itself is a step: a call, an attribute, an operator, the truth or the text of an object that comes from outside. A step can give any object, raise any
exception and change everything.

What is the same in all files of this directory: `**kw` of a definition is the list of its names and values, in order, and the names are texts; `f(**kw)` for such a list has `**_` in the text of the step. A list that a body makes and nobody else sees is a list of the model. `x.name(args)` is one step, so the
attribute is looked up after the arguments are known. `==`, `<` and `in` where only the truth is used are one step too. `yield x` is the step `yield _`: the caller may do anything before the function goes on, and an exception of the step is what `throw` or `close` puts in. The body of a generator begins
when its first item is asked for.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.EmailMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Lg (orV onAll tries_onAll while_is)
open PyLean.TextLibs.Op (fmt join over over_is Over)
open PyLean.CoreLibs.Cli (raise tryX finallyX Tries tries_congr cs)

section
variable {U O α β γ : Type} (W : World U O)

/-- `for x in o:` with at most `n` passes; a pass can end the loop with a value, and `fin` is the value at the end of the iterator. -/
def overE (n : Nat) (o : O) (b : β) (body : β → O → M U O (β ⊕ γ)) (fin : β → γ) : M U O γ := do
  let it ← W.call "iter(_)" [o]
  whileX W (fun b => do
    match ← W.next it with
    | some x => body b x
    | none => return .inr (fin b)) n b
def OverE (h : O → U → Prop) (n : Nat) (o : O) (b : β) (step : β → O → U → (β ⊕ γ → U → Prop) → Prop) (fin : β → γ) (s : U) (k : γ → U → Prop) : Prop :=
  Go h (W.call "iter(_)" [o]) s fun it s => While W h (fun b s k => Go h (W.next it) s fun x s => match x with | some x => step b x s k | none => k (.inr (fin b)) s) n b s k
theorem overE_is {h : O → U → Prop} {n : Nat} {o : O} {b : β} {body : β → O → M U O (β ⊕ γ)} {fin : β → γ} {s : U} {k : γ → U → Prop} :
    Tries (overE W n o b body fin s) k h ↔ OverE W h n o b (fun b x s k => Tries (body b x s) k h) fin s k := by
  unfold overE OverE; push []; refine tries_congr (fun it s => ?_) fun _ _ => Iff.rfl
  symm; apply while_iff; intro b s k; push []; refine tries_congr (fun x s => ?_) fun _ _ => Iff.rfl
  cases x with
  | none => push []
  | some x => exact Iff.rfl
theorem each_is {h : O → U → Prop} {body : β → γ → M U O β} {l : List γ} {b : β} {s : U} {k : β → U → Prop} : Tries (eachX body l b s) k h ↔ Each (fun b x s k => Tries (body b x s) k h) l b s k :=
  (each_iff (fun _ _ _ _ => Iff.rfl) l b s k).symm
/-- `any(p(x) for x in o)` -/
def anyIn (n : Nat) (o : O) (p : O → M U O Bool) : M U O Bool := overE W n o () (fun _ x => do if (← p x) = true then return .inr true else return .inl ()) fun _ => false
/-- The items are asked for one after the other, until `p` holds for one. -/
abbrev AnyIn (h : O → U → Prop) (n : Nat) (o : O) (p : O → U → (Bool → U → Prop) → Prop) (s : U) (k : Bool → U → Prop) : Prop :=
  OverE W h n o () (fun _ x s k => p x s fun b s => if b = true then k (.inr true) s else k (.inl ()) s) (fun _ => false) s k
/-- `a and b`, `a or b` where only the truth is used -/
def andB (a b : M U O Bool) : M U O Bool := do if (← a) = true then b else return false
def orB (a b : M U O Bool) : M U O Bool := do if (← a) = true then return true else b
/-- `l[i]` -/
def idx (l i : O) : M U O O := W.call "_[_]" [l, i]
abbrev Idx (h : O → U → Prop) (l i : O) (s : U) (k : O → U → Prop) : Prop := Go h (W.call "_[_]" [l, i]) s k
/-- `x + y` -/
def add (x y : O) : M U O O := W.call "_ + _" [x, y]
abbrev Add (h : O → U → Prop) (x y : O) (s : U) (k : O → U → Prop) : Prop := Go h (W.call "_ + _" [x, y]) s k
/-- `raise TypeError(...)` with a message that is an object -/
def failO (c : String) (m : O) : M U O α := raise (W.exc c [m])
end
/-- Both sides are the same steps, with the loops. -/
macro "same_e " f:ident g:ident "[" l:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (intro a s R; rw [run_iff]; repeat (cases ‹_ × _›)
             unfold $f $g; push [ite_true, ite_false, eq_self, Bool.false_eq_true, Bool.true_eq_false, over_is, overE_is, each_is, while_is, fmt, join, andB, orB, orV, tries_onAll, idx, Idx, add, Add, failO, anyIn, AnyIn, ExcAny, $l,*]))
/-- The same for a part of a body -/
macro "part_e " f:ident g:ident "[" l:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (unfold $f $g; push [ite_true, ite_false, eq_self, Bool.false_eq_true, Bool.true_eq_false, over_is, overE_is, each_is, while_is, fmt, join, andB, orB, orV, tries_onAll, idx, Idx, add, Add, failO, anyIn, AnyIn, ExcAny, $l,*]))
end PyLean.CoreLibs.EmailMod
