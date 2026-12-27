import PyLean.TextLibs.Hp.Parser

/-!
How the statements about the bodies are written: `Then (step) R fun a s => ...` says that an exception of the step is the outcome `R`, with the
state the step left, and that after a value `a` the rest holds in the new state. No step is assumed to succeed, to keep the state, or to give the
same answer twice. Each statement holds of exactly one outcome.
-/

namespace PyLean.TextLibs.Hp

open PyLean PyLean.CoreLibs.Cli


section
variable {U α β γ : Type}

/-- The outcome of a method. -/
abbrev Res (U α : Type) := Out PyExc (PS U) α
/-- It returns `a`; it raises `e`. -/
def Ret (R : Res U α) (a : α) (s : PS U) : Prop := R = (.ok a, s)
def Err (R : Res U α) (e : PyExc) (s : PS U) : Prop := R = (.error e, s)
/-- `AssertionError(m)` -/
def Assert (R : Res U α) (m : String) (s : PS U) : Prop := R = (.error (.assertionError m), s)

/-- `f` is the only function with these outcomes. -/
def Only {A : Type} (Steps : A → PS U → Res U α → Prop) (f : A → M U α) : Prop := ∀ a s R, Steps a s R ↔ R = f a s

theorem Only.unique {A : Type} {Steps : A → PS U → Res U α → Prop} {f g : A → M U α} (hf : Only Steps f) (hg : ∀ a s, Steps a s (g a s)) : g = f := by
  funext a s; exact (hf a s _).1 (hg a s)

theorem then_get (f : PS U → α) (s : PS U) (R : Res U β) (k : α → PS U → Prop) : Then (get f s) R k ↔ k (f s) s := then_ok _ _ _ _
theorem then_put (f : PS U → PS U) (s : PS U) (R : Res U β) (k : Unit → PS U → Prop) : Then (put f s) R k ↔ k () (f s) := then_ok _ _ _ _
theorem then_assert (m : String) (s : PS U) (R : Res U β) (k : α → PS U → Prop) :
    Then ((assertErr m : M U α) s) R k ↔ R = (.error (.assertionError m), s) := then_error _ _ _ _

/-- The next step is a loop of at most `n` passes from the variables `b`; a pass goes on in `again` or leaves in `k`. A loop that still runs after
them is left open: `modelFuel` is no outcome of Python. -/
def LoopThen (step : β → PS U → (β → PS U → Prop) → (α → PS U → Prop) → Prop) (R : Res U γ) (k : α → PS U → Prop) : Nat → β → PS U → Prop
  | 0, _, s => R = (.error .modelFuel, s)
  | n + 1, b, s => step b s (LoopThen step R k n) k
def onward (again : β → PS U → Prop) (k : α → PS U → Prop) : β ⊕ α → PS U → Prop
  | .inl b, s => again b s
  | .inr a, s => k a s

theorem loop_iff {pass : β → M U (β ⊕ α)} {step : β → PS U → (β → PS U → Prop) → (α → PS U → Prop) → Prop} {R : Res U γ} {k : α → PS U → Prop}
    (h : ∀ b s again, step b s again k ↔ Then (pass b s) R (onward again k)) :
    ∀ (n : Nat) (b : β) (s : PS U), LoopThen step R k n b s ↔ Then (whileX pass n b s) R k
  | 0, b, s => by simp only [LoopThen, whileX, then_raise]
  | n + 1, b, s => by
    simp only [LoopThen, whileX, then_bind, h]
    refine then_congr fun r s => ?_
    cases r with
    | inl b => exact loop_iff h n b s
    | inr a => simp only [onward, then_pure]

theorem onward_inl (b : β) (s : PS U) (again : β → PS U → Prop) (k : α → PS U → Prop) : onward again k (.inl b) s ↔ again b s := Iff.rfl
theorem onward_inr (a : α) (s : PS U) (again : β → PS U → Prop) (k : α → PS U → Prop) : onward again k (.inr a) s ↔ k a s := Iff.rfl

theorem then_dite {c : Prop} [Decidable c] (a b : M U α) (s : PS U) (R : Res U β) (k : α → PS U → Prop) :
    Then ((if c then a else b) s) R k ↔ if c then Then (a s) R k else Then (b s) R k := then_ite c a b s R k
end

/-- Pushes `Then` through a body. -/
macro "steps" "[" l:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| try simp only [then_bind, then_ite, then_pure, then_get, then_put, then_assert, then_raise, onward_inl, onward_inr, Ret, Err, Assert, $l,*])
/-- The cases of a `match` on both sides. -/
macro "both" : tactic => `(tactic| first | exact Iff.rfl | (split <;> first | exact Iff.rfl | simp_all))

end PyLean.TextLibs.Hp
