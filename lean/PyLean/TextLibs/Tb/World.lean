import PyLean.CoreLibs.Cli.Steps
import PyLean.Core

/-!
The world of the bodies of Lib/traceback.py, CPython 3.15.2. `O` is the type of all objects and `U` that of everything that can change. What a body
does not compute itself is a step of the world, which can give any object, raise any exception, change everything, and do otherwise the next time:
reading an attribute, a call, an operator, `str()` of an object in a text. A step carries the source text of the call, with `_` for each argument
by position and the names of the keywords, and the arguments in this order.
-/

namespace PyLean.TextLibs.Tb

open PyLean PyLean.CoreLibs.Cli

abbrev T := List Nat
abbrev M (U α : Type) := XM PyExc U α

structure World (U O : Type) where
  none : O
  bool : Bool → O
  int : Int → O
  str : T → O
  tup : List O → O
  lst : List O → O
  /-- `type(o)`, which runs nothing. -/
  typ : O → O
  /-- The globals `_sentinel`, `BUILTIN_EXCEPTION_LIMIT` and `NotImplemented`. -/
  sentinel : O
  builtinLimit : O
  notImplemented : O
  isNone : O → Bool
  /-- `a is b` -/
  same : O → O → Bool
  same_eq : ∀ a b, same a b = true ↔ a = b
  /-- `o.name`, and `o.name = v` -/
  attr : String → O → M U O
  setattr : String → O → O → M U Unit
  /-- Any other call, operator, or global. -/
  call : String → List O → M U O
  /-- A call that always gives an int: `len`, `_levenshtein_distance`. -/
  num : String → List O → M U Int
  /-- One of which only the truth is used: `isinstance`, `hasattr`, comparisons in an `if`. -/
  test : String → List O → M U Bool
  /-- The truth of `o` -/
  truth : O → M U Bool
  /-- What a format string or `str.format` writes for `o`. -/
  text : O → M U T
  /-- The next item of an iterator, or its end. -/
  next : O → M U (Option O)
  /-- `a, b = o` -/
  pair : O → M U (O × O)
  /-- `a, b, c = o`; `a, b, c, d = o` -/
  triple : O → M U (O × O × O)
  quad : O → M U (O × O × O × O)
  /-- `except <class>` -/
  isExc : String → PyExc → Bool

section
variable {U O α β γ : Type}

abbrev Res (U α : Type) := Out PyExc U α
def Ret (R : Res U α) (a : α) (s : U) : Prop := R = (.ok a, s)
def Err (R : Res U α) (e : PyExc) (s : U) : Prop := R = (.error e, s)
/-- `f` is the only function with these outcomes. -/
def Only {A : Type} (Steps : A → U → Res U α → Prop) (f : A → M U α) : Prop := ∀ a s R, Steps a s R ↔ R = f a s
theorem Only.unique {A : Type} {Steps : A → U → Res U α → Prop} {f g : A → M U α} (h : Only Steps f) (h' : Only Steps g) : f = g := by
  funext a s; exact (h' a s _).1 ((h a s _).2 rfl)
/-- A function that differs somewhere does not fulfil the statement. -/
theorem Only.wrong {A : Type} {Steps : A → U → Res U α → Prop} {f g : A → M U α} (h : Only Steps f) (a : A) (s : U) (hne : g a s ≠ f a s) : ¬Only Steps g :=
  fun h' => hne (by rw [h.unique h'])

theorem World.sentinel_eq (W : World U O) {a b c : O} (h : W.same a c = true) (h' : W.same b c = true) : W.same a b = true := by
  rw [W.same_eq] at *; rw [h, h']
/-- Two steps in one `try`. -/
theorem tries_bind (m : M U α) (f : α → M U β) (s : U) (k : β → U → Prop) (h : PyExc → U → Prop) :
    Tries ((m >>= f) s) k h ↔ Tries (m s) (fun a s => Tries (f a s) k h) h := by
  rw [bind_run]
  rcases m s with ⟨e | a, s1⟩
  · dsimp only; rw [tries_error, tries_error]
  · dsimp only; rw [tries_ok]
theorem tries_pure (a : α) (s : U) (k : α → U → Prop) (h : PyExc → U → Prop) : Tries ((pure a : M U α) s) k h ↔ k a s := tries_ok _ _ _ _

/-! ### Loops -/

/-- `for x in it:` for an iterator `it`, with the variables `b`, at most `n` items; `modelFuel` is no outcome of Python. -/
def forX (W : World U O) (body : β → O → M U β) (it : O) : Nat → β → M U β
  | 0, _ => raise .modelFuel
  | n + 1, b => do
    match ← W.next it with
    | some x => do let b ← body b x; forX W body it n b
    | none => pure b
/-- Each item is asked for when the pass before has ended, and `step` says what a pass does. -/
def ForThen (W : World U O) (R : Res U α) (step : β → O → U → (β → U → Prop) → Prop) (it : O) (k : β → U → Prop) : Nat → β → U → Prop
  | 0, _, s => Err R .modelFuel s
  | n + 1, b, s => Then (W.next it s) R fun x s => match x with
    | some x => step b x s fun b s => ForThen W R step it k n b s
    | none => k b s
theorem for_iff (W : World U O) (R : Res U α) {step : β → O → U → (β → U → Prop) → Prop} {body : β → O → M U β} (h : ∀ b x s k, step b x s k ↔ Then (body b x s) R k) (it : O)
    (k : β → U → Prop) : ∀ n b s, Then (forX W body it n b s) R k ↔ ForThen W R step it k n b s
  | 0, b, s => by simp only [forX, ForThen, then_raise, Err]
  | n + 1, b, s => by
    simp only [forX, ForThen, then_bind]
    refine then_congr fun x s => ?_
    cases x with
    | none => exact then_pure _ _ _ _
    | some x => dsimp only; rw [then_bind, h]; exact then_congr fun b s => for_iff W R h it k n b s
/-- `while`: a pass gives new variables, or ends the loop. -/
def whileX (body : β → M U (β ⊕ γ)) : Nat → β → M U γ
  | 0, _ => raise .modelFuel
  | n + 1, b => do
    match ← body b with
    | .inl b => whileX body n b
    | .inr c => pure c
def WhileThen (R : Res U α) (step : β → U → (β ⊕ γ → U → Prop) → Prop) (k : γ → U → Prop) : Nat → β → U → Prop
  | 0, _, s => Err R .modelFuel s
  | n + 1, b, s => step b s fun x s => match x with
    | .inl b => WhileThen R step k n b s
    | .inr c => k c s
theorem while_iff (R : Res U α) {step : β → U → (β ⊕ γ → U → Prop) → Prop} {body : β → M U (β ⊕ γ)} (h : ∀ b s k, step b s k ↔ Then (body b s) R k)
    (k : γ → U → Prop) : ∀ n b s, Then (whileX body n b s) R k ↔ WhileThen R step k n b s
  | 0, b, s => by simp only [whileX, WhileThen, then_raise, Err]
  | n + 1, b, s => by
    simp only [whileX, WhileThen, then_bind, h]
    refine then_congr fun x s => ?_
    cases x with
    | inl b => exact while_iff R h k n b s
    | inr c => exact then_pure _ _ _ _

/-- The items of a list, one pass for each. -/
def eachX (body : β → γ → M U β) : List γ → β → M U β
  | [], b => pure b
  | x :: r, b => do let b ← body b x; eachX body r b
end

theorem then_run {m : M U α} {R : Res U α} {s : U} : R = m s ↔ Then (m s) R fun a s => R = (.ok a, s) := (then_last _ _).symm
theorem then_match_bool {b : Bool} {x y : M U α} {s : U} {R : Res U β} {k : α → U → Prop} :
    Then ((if b = true then x else y) s) R k ↔ if b = true then Then (x s) R k else Then (y s) R k := then_ite _ _ _ _ _ _

/-- Pushes `Then` through a body. -/
macro "steps" "[" l:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [then_bind, then_ite, then_pure, then_raise, Ret, Err, $l,*])

/-- A keyword or an argument that may be left out: the default takes its place. -/
abbrev Opt (O : Type) := Option O
end PyLean.TextLibs.Tb
