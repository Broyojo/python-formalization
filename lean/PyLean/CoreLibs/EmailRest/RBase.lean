import PyLean.CoreLibs.EmailMod.Base

/-! More words for the bodies of Lib/email: two `except` clauses of which the second has more classes, and `a, b, c, d, e = x`. -/

set_option linter.unusedVariables false

namespace PyLean.CoreLibs.EmailRest

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (raise tryX Tries tries_ok tries_error cs)

section
variable {U O α : Type}

/-- `except c as e: g` and `except (l...) as e: g'` -/
def onThen (W : World U O) (c : String) (g : O → M U O α) (l : List String) (g' : O → M U O α) (e : O) : Option (M U O α) := if W.isExc c e = true then some (g e) else onAny W l g' e
theorem tries_onThen {W : World U O} {c : String} {l : List String} {g g' : O → M U O α} {m : M U O α} {s : U} {k : α → U → Prop} {h : O → U → Prop} :
    Tries (tryX m (onThen W c g l g') s) k h ↔ Tries (m s) k fun e s => if W.isExc c e = true then Tries (g e s) k h else if l.any (W.isExc · e) = true then Tries (g' e s) k h else h e s := by
  unfold tryX onThen onAny
  rcases m s with ⟨e | a, s1⟩
  · rw [tries_error]; dsimp only; by_cases x : W.isExc c e = true
    · rw [ite_eq_left x, ite_eq_left x]
    · rw [ite_eq_right x, ite_eq_right x]; by_cases x : l.any (W.isExc · e) = true
      · rw [ite_eq_left x, ite_eq_left x]
      · rw [ite_eq_right x, ite_eq_right x]; exact tries_error _ _ _ _
  · dsimp only; rw [tries_ok, tries_ok]
/-- `a, b, c, d, e = x`: all items are asked for; another number of them is a ValueError with the two numbers. -/
def five (W : World U O) (x : O) : M U O (O × O × O × O × O) := do
  match ← W.items x with
  | [a, b, c, d, e] => return (a, b, c, d, e)
  | l => raise (W.exc "ValueError" [W.s (if l.length < 5 then s!"not enough values to unpack (expected 5, got {l.length})" else s!"too many values to unpack (expected 5, got {l.length})")])
end
end PyLean.CoreLibs.EmailRest
