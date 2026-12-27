import PyLean.JsonMod.AnyProg

/-!
What the bodies of Lib/genericpath.py and Lib/http/cookies.py need of a world of arbitrary objects in addition to JsonMod/AnyProg.lean, and
the form of a statement about a body: `Is S f` says that every outcome of `f` is one that the steps `S` describe.
-/

namespace PyLean.TextLibs.Gp

open PyLean PyLean.JsonMod PyLean.JsonMod.Any
open PyLean.JsonMod.DecObj (JM Exn Out Then raise lift bind_run pure_run raise_run ite_run)

structure XWorld (σ O : Type) extends OWorld σ O where
  /-- Any other operation, by its name: `"!="`, `"<"`, `">"`, `"+="`, `"repr"`, ... -/
  prim : String → List O → JM σ O O
  /-- `C(msg)` for an exception class `C`. -/
  exc : String → PStr → Exn O
  /-- `a, b, ... = o` with `n` names. -/
  unpack : (n : Nat) → O → JM σ O (Fin n → O)

/-- A body whose arguments are `A O`. -/
abbrev Fn (A : Type → Type) := {σ O : Type} → XWorld σ O → A O → JM σ O O
abbrev Steps (A : Type → Type) := {σ O : Type} → XWorld σ O → A O → σ → Out σ O O → Prop

def Is {A : Type → Type} (S : Steps A) (f : Fn A) : Prop := ∀ (σ O : Type) (W : XWorld σ O) (a : A O) (s : σ), S W a s (f W a s)

/-- The steps leave one outcome, that of `p`. -/
def Fixes {A : Type → Type} (S : Steps A) (p : Fn A) : Prop :=
  ∀ (σ O : Type) (W : XWorld σ O) (a : A O) (s : σ) (R : Out σ O O), S W a s R ↔ R = p W a s

theorem Fixes.is {A : Type → Type} {S : Steps A} {p : Fn A} (h : Fixes S p) : Is S p := fun σ O W a s => (h σ O W a s _).2 rfl
theorem Fixes.unique {A : Type → Type} {S : Steps A} {p f : Fn A} (h : Fixes S p) (hf : Is S f) {σ O : Type} (W : XWorld σ O) (a : A O) (s : σ) :
    f W a s = p W a s := (h σ O W a s _).1 (hf σ O W a s)

/-- `S` leaves one outcome, and `p` has it. -/
def Exact {A : Type → Type} (S : Steps A) (p : Fn A) : Prop := Is S p ∧ ∀ f : Fn A, Is S f → ∀ (σ O : Type) (W : XWorld σ O) (a : A O) (s : σ), f W a s = p W a s

theorem Fixes.exact {A : Type → Type} {S : Steps A} {p : Fn A} (h : Fixes S p) : Exact S p := ⟨h.is, fun _ hf _ _ W a s => h.unique hf W a s⟩

section
variable {σ O α β : Type}

/-- `if`: the truth of an object. -/
def TruthThen (W : XWorld σ O) (r : Out σ O O) (R : Out σ O β) (k : Bool → σ → Prop) : Prop := Then r R fun x s => Then (W.truth x s) R k

theorem option_match {x : Option α} {P : Prop} {Q : α → Prop} : (match x with | none => P | some a => Q a) ↔ (x = none → P) ∧ ∀ a, x = some a → Q a := by
  cases x <;> simp

end
end PyLean.TextLibs.Gp
