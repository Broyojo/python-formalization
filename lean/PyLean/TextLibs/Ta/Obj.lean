import PyLean.TextLibs.Ta.NumSpec
import PyLean.TextLibs.Ta.CopySpec

/-!
Methods of an object: the state is the attributes `C` of the object next to everything outside. Statements about them follow the outcome from step to step, as in Sh/Base.lean.
-/

set_option linter.unusedVariables false
namespace PyLean.TextLibs.Ta

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)
open PyLean.TextLibs.Sh (Only Go Ret Err run_iff tries_bind tries_pure tries_raise tries_ite tries_finally)

section
variable {U C α β : Type} {k : α → C × U → Prop} {h : PyExc → C × U → Prop} {s : C × U}
/-- A step outside: the attributes stay as they are. -/
abbrev Out (h : PyExc → C × U → Prop) (m : M U α) (s : C × U) (k : α → C × U → Prop) : Prop := Tries (m s.2) (fun a u => k a (s.1, u)) fun e u => h e (s.1, u)
theorem tries_low {m : M U α} : Tries (low m s) k h ↔ Out h m s k := by
  unfold low Out; rcases m s.2 with ⟨e | a, u⟩
  · rw [tries_error, tries_error]
  · rw [tries_ok, tries_ok]
theorem tries_self {k : C → C × U → Prop} : Tries (self_ s) k h ↔ k s.1 s := tries_ok _ _ _ _
theorem tries_set {f : C → C} {k : Unit → C × U → Prop} : Tries (set_ f s) k h ↔ k () (f s.1, s.2) := tries_ok _ _ _ _
/-- The value of an expression, or its exception; nothing changes. -/
def Val {U : Type} (h : PyExc → U → Prop) (x : Py α) (s : U) (k : α → U → Prop) : Prop := match x with | .ok a => k a s | .error e => h e s
theorem tries_lift {U : Type} {x : Py α} {k : α → U → Prop} {h : PyExc → U → Prop} {s : U} : Tries (lift x s) k h ↔ Val h x s k := by
  unfold lift Val; cases x with
  | ok a => exact tries_ok _ _ _ _
  | error e => exact tries_error _ _ _ _
theorem val_congr {U : Type} {x : Py α} {k k' : α → U → Prop} {h h' : PyExc → U → Prop} {s : U} (hk : ∀ a s, k a s ↔ k' a s) (hh : ∀ e s, h e s ↔ h' e s) : Val h x s k ↔ Val h' x s k' := by
  cases x with
  | ok a => exact hk _ _
  | error e => exact hh _ _
/-- `try: m except: ...`, where the handler is chosen by the exception -/
theorem tries_try {U : Type} {m : M U α} {g : PyExc → Option (M U α)} {k : α → U → Prop} {h : PyExc → U → Prop} {s : U} : Tries (tryX m g s) k h ↔ Tries (m s) k fun e s => match g e with | some c => Tries (c s) k h | none => h e s := by
  unfold tryX; rcases m s with ⟨e | a, s1⟩
  · dsimp only; rw [tries_error]; cases g e with
    | none => exact tries_error _ _ _ _
    | some c => rfl
  · dsimp only; rw [tries_ok, tries_ok]
end
macro "pushO" "[" l:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [tries_bind, tries_pure, tries_raise, tries_ite, tries_finally, tries_try, tries_low, tries_self, tries_set, tries_lift, Go, Out, $l,*])
macro "fit" : tactic => `(tactic| repeat' first
  | exact Iff.rfl
  | refine tries_congr (fun _ _ => ?_) fun _ _ => ?_
  | refine val_congr (fun _ _ => ?_) fun _ _ => ?_
  | refine ite_iff ?_ ?_)

/-! ### Loops -/

section
variable {S β γ : Type}
/-- At most `n` passes; a pass gives new variables, or ends the loop. A loop that still runs then has no outcome of Python. -/
def loopM (body : β → M S (β ⊕ γ)) : Nat → β → M S γ
  | 0, _ => raise .modelFuel
  | n + 1, b => do
    match ← body b with
    | .inl b => loopM body n b
    | .inr c => pure c
/-- Each pass begins when the one before has ended, with the variables that it left. -/
def Loop (h : PyExc → S → Prop) (step : β → S → (β ⊕ γ → S → Prop) → Prop) : Nat → β → S → (γ → S → Prop) → Prop
  | 0, _, s, _ => h .modelFuel s
  | n + 1, b, s, k => step b s fun x s => match x with
    | .inl b => Loop h step n b s k
    | .inr c => k c s
theorem loop_iff {body : β → M S (β ⊕ γ)} {step : β → S → (β ⊕ γ → S → Prop) → Prop} {h : PyExc → S → Prop} (H : ∀ b s k, step b s k ↔ Tries (body b s) k h) :
    ∀ n b s k, Loop h step n b s k ↔ Tries (loopM body n b s) k h
  | 0, b, s, k => by simp only [Loop, loopM, tries_raise]
  | n + 1, b, s, k => by
    unfold Loop loopM; rw [tries_bind, H]; refine tries_congr (fun x s => ?_) fun _ _ => Iff.rfl
    cases x with
    | inl b => exact loop_iff H n b s k
    | inr c => simp only [tries_pure]
end
end PyLean.TextLibs.Ta
