import PyLean.JsonMod.DecObjSpec

/-!
Bodies written in Python as programs over arbitrary objects: the part that several of them share (Lib/json/scanner.py,
Lib/json/tool.py, `Scanner` of Lib/re/__init__.py, `PatternError`, Lib/ast.py, Lib/_ast_unparse.py).

An object is a value of any type `O`, and an `OWorld σ O` says what the operations on one do. Each is any function of the
state `σ`: it can raise any exception, change anything, and answer differently the next time (`JM` and `Exn` of
DecObj.lean). A statement about a body follows its outcome `R` from step to step: `Then (step) R fun a s => ...` says that
an exception of the step is `R`, with the state the step left, and that after a value `a` the rest holds. Such a statement
holds of exactly one outcome.
-/

namespace PyLean.JsonMod.Any

open PyLean PyLean.JsonMod
open PyLean.JsonMod.DecObj (JM Exn Out Then raise lift bind_run pure_run raise_run ite_run)

section
variable {σ O α β γ : Type}

/-! ### Reading a program as steps -/

theorem then_ok (a : α) (s : σ) (R : Out σ O β) (k : α → σ → Prop) : Then ((.ok a, s) : Out σ O α) R k ↔ k a s := by
  refine ⟨fun h => h.2 a s rfl, fun h => ⟨fun e s' he => ?_, fun b s' hb => ?_⟩⟩
  · simp at he
  · simp only [Prod.mk.injEq, Except.ok.injEq] at hb; obtain ⟨rfl, rfl⟩ := hb; exact h

theorem then_error (e : Exn O) (s : σ) (R : Out σ O β) (k : α → σ → Prop) :
    Then ((.error e, s) : Out σ O α) R k ↔ R = (.error e, s) := by
  refine ⟨fun h => h.1 e s rfl, fun h => ⟨fun e s' he => ?_, fun b s' hb => ?_⟩⟩
  · simp only [Prod.mk.injEq, Except.error.injEq] at he; obtain ⟨rfl, rfl⟩ := he; exact h
  · simp at hb

theorem then_bind (m : JM σ O α) (f : α → JM σ O γ) (s : σ) (R : Out σ O β) (k : γ → σ → Prop) :
    Then ((m >>= f) s) R k ↔ Then (m s) R fun a s => Then (f a s) R k := by
  rw [bind_run]
  rcases m s with ⟨e | a, s1⟩
  · simp only [then_error]
  · simp only [then_ok]

theorem then_pure (a : α) (s : σ) (R : Out σ O β) (k : α → σ → Prop) : Then ((pure a : JM σ O α) s) R k ↔ k a s :=
  then_ok a s R k

theorem then_raise (e : Exn O) (s : σ) (R : Out σ O β) (k : α → σ → Prop) :
    Then ((raise e : JM σ O α) s) R k ↔ R = (.error e, s) := then_error e s R k

theorem then_ite (c : Prop) [Decidable c] (a b : JM σ O α) (s : σ) (R : Out σ O β) (k : α → σ → Prop) :
    Then ((if c then a else b) s) R k ↔ if c then Then (a s) R k else Then (b s) R k := by split <;> rfl

/-- The outcome is `R` itself: nothing follows. -/
theorem then_last (r R : Out σ O α) : Then r R (fun a s => R = (.ok a, s)) ↔ R = r := by
  rcases r with ⟨e | a, s⟩
  · exact then_error _ _ _ _
  · exact then_ok _ _ _ _

theorem then_congr {r : Out σ O α} {R : Out σ O β} {k k' : α → σ → Prop} (h : ∀ a s, k a s ↔ k' a s) :
    Then r R k ↔ Then r R k' := by
  have : k = k' := by funext a s; exact propext (h a s)
  rw [this]

/-! ### `try` -/

/-- `try: m except <p> as e: h(e)`. -/
def tryX (m : JM σ O α) (p : Exn O → Bool) (h : Exn O → JM σ O α) : JM σ O α := fun s =>
  match m s with
  | (.error e, s) => if p e then h e s else (.error e, s)
  | r => r

/-- The next step gives `r` inside `try: ... except <p> as e: ...`: a value goes to `k`, an exception that `p` holds of to
`h`, and any other is the outcome `R`. -/
def Tries (r : Out σ O α) (p : Exn O → Bool) (R : Out σ O β) (k : α → σ → Prop) (h : Exn O → σ → Prop) : Prop :=
  (∀ a s, r = (.ok a, s) → k a s) ∧
  (∀ e s, r = (.error e, s) → (p e = true → h e s) ∧ (p e = false → R = (.error e, s)))

theorem tries_ok (a : α) (s : σ) (p : Exn O → Bool) (R : Out σ O β) (k : α → σ → Prop) (h : Exn O → σ → Prop) :
    Tries (.ok a, s) p R k h ↔ k a s := by
  refine ⟨fun H => H.1 a s rfl, fun H => ⟨fun b s' hb => ?_, fun e s' he => by simp at he⟩⟩
  simp only [Prod.mk.injEq, Except.ok.injEq] at hb; obtain ⟨rfl, rfl⟩ := hb; exact H

theorem tries_error (e : Exn O) (s : σ) (p : Exn O → Bool) (R : Out σ O β) (k : α → σ → Prop) (h : Exn O → σ → Prop) :
    Tries (.error e, s) p R k h ↔ if p e then h e s else R = (.error e, s) := by
  refine ⟨fun H => ?_, fun H => ⟨fun b s' hb => by simp at hb, fun e' s' he => ?_⟩⟩
  · split
    · rename_i hp; exact (H.2 e s rfl).1 hp
    · rename_i hp; exact (H.2 e s rfl).2 (by simpa using hp)
  · simp only [Prod.mk.injEq, Except.error.injEq] at he; obtain ⟨rfl, rfl⟩ := he
    refine ⟨fun hp => by simpa [hp] using H, fun hp => by simpa [hp] using H⟩

theorem then_try (m : JM σ O α) (p : Exn O → Bool) (h : Exn O → JM σ O α) (s : σ) (R : Out σ O β) (k : α → σ → Prop) :
    Then (tryX m p h s) R k ↔ Tries (m s) p R k fun e s => Then (h e s) R k := by
  unfold tryX
  rcases m s with ⟨e | a, s1⟩
  · dsimp only
    rw [tries_error]
    split
    · rfl
    · exact then_error _ _ _ _
  · dsimp only
    rw [tries_ok, then_ok]

/-- `try: m finally: c`: the exception of `c` replaces the outcome of `m`. -/
def finallyX (m : JM σ O α) (c : JM σ O Unit) : JM σ O α := fun s =>
  match m s with
  | (r, s) => match c s with
    | (.error e, s) => (.error e, s)
    | (.ok _, s) => (r, s)

theorem then_finally (m : JM σ O α) (c : JM σ O Unit) (s : σ) (R : Out σ O β) (k : α → σ → Prop) :
    Then (finallyX m c s) R k ↔ Then (c (m s).2) R fun _ s' => Then ((m s).1, s') R k := by
  unfold finallyX
  rcases m s with ⟨r, s1⟩
  dsimp only
  rcases c s1 with ⟨e | a, s2⟩
  · simp only [then_error]
  · simp only [then_ok]

/-! ### Loops -/

/-- `while`: a pass gives the variables of the next one, or the value the loop ends with. -/
def whileX (pass : β → JM σ O (β ⊕ α)) : Nat → β → JM σ O α
  | 0, _ => raise .fuel
  | n + 1, b => do
    match ← pass b with
    | .inl b => whileX pass n b
    | .inr a => pure a

/-- The next step is a loop of at most `n` passes from the variables `b`. `step b s again k` describes a pass: it ends in
`again b' s'` to go on and in `k a s'` to leave the loop. A loop that still runs after `n` passes is left open: `Exn.fuel` is
no outcome of Python. -/
def LoopThen (step : β → σ → (β → σ → Prop) → (α → σ → Prop) → Prop) (R : Out σ O γ) (k : α → σ → Prop) :
    Nat → β → σ → Prop
  | 0, _, s => R = (.error .fuel, s)
  | n + 1, b, s => step b s (LoopThen step R k n) k

/-- After a pass: go on, or leave. -/
def onward (again : β → σ → Prop) (k : α → σ → Prop) : β ⊕ α → σ → Prop
  | .inl b, s => again b s
  | .inr a, s => k a s

/-- A loop and the description of its passes; `enc` is what the variables of the program are for those of the description. -/
theorem loop_iff {δ : Type} (enc : δ → β) {pass : β → JM σ O (β ⊕ α)}
    {step : δ → σ → (δ → σ → Prop) → (α → σ → Prop) → Prop} {R : Out σ O γ} {k : α → σ → Prop}
    (h : ∀ d s (again : β → σ → Prop), step d s (fun d => again (enc d)) k ↔ Then (pass (enc d) s) R (onward again k)) :
    ∀ (n : Nat) (d : δ) (s : σ), LoopThen step R k n d s ↔ Then (whileX pass n (enc d) s) R k
  | 0, d, s => by simp only [LoopThen, whileX, then_raise]
  | n + 1, d, s => by
    have ih : LoopThen step R k n = fun d => (fun b s => Then (whileX pass n b s) R k) (enc d) := by
      funext d s; exact propext (loop_iff enc h n d s)
    simp only [LoopThen, whileX, then_bind]
    rw [ih, h d s fun b s => Then (whileX pass n b s) R k]
    refine then_congr fun r s => ?_
    cases r with
    | inl b => rfl
    | inr a => simp only [onward, then_pure]

theorem onward_inl (b : β) (s : σ) (again : β → σ → Prop) (k : α → σ → Prop) : onward again k (.inl b) s ↔ again b s := Iff.rfl
theorem onward_inr (a : α) (s : σ) (again : β → σ → Prop) (k : α → σ → Prop) : onward again k (.inr a) s ↔ k a s := Iff.rfl

/-! ### Objects -/

/-- An operation that gives an object. -/
inductive Op where
  /-- `a == b`, `a + b` and `a - b`. -/
  | eq | add | sub
  /-- `a[b]`, and `a[b:c]` with `None` for a bound that is left out. -/
  | item | slice
  /-- `iter(a)`. -/
  | iter
  /-- `b in a`, before the truth test of what `__contains__` gives. -/
  | contains
  /-- `a.name(b, ...)`: the attribute, and then the call. The other arguments are constants or variables, so nothing runs
  between the two. -/
  | meth (name : String)
  deriving DecidableEq, Repr

/-- What the operations on objects do. -/
structure OWorld (σ O : Type) where
  none : O
  bool : Bool → O
  int : Int → O
  /-- An exact `str`. -/
  str : PStr → O
  bytes : PStr → O
  /-- A new tuple and a new list. -/
  tuple : List O → O
  list : List O → O
  /-- A global of the module, a class or another constant. -/
  glob : String → O
  isNone : O → Bool
  getattr : O → String → JM σ O O
  setattr : O → String → O → JM σ O Unit
  call : O → List O → JM σ O O
  op : Op → List O → JM σ O O
  /-- `next(o)` of a `for` loop, `none` at the end. -/
  next : O → JM σ O (Option O)
  /-- `a, b = o`. -/
  unpack2 : O → JM σ O (O × O)
  /-- The truth test of `if`, `not` and `and`. -/
  truth : O → JM σ O Bool
  /-- `isinstance(o, C)`. -/
  isinst : O → String → JM σ O Bool
  /-- `callable(o)`, which runs nothing. -/
  callable : O → σ → Bool
  /-- `'%s' % o`, and the `%d` of the `n`th argument `o` of a format. -/
  text : O → JM σ O PStr
  decimal : Nat → O → JM σ O PStr
  /-- `f"{o}"`. -/
  format : O → JM σ O PStr
  /-- `isinstance(e, C)` for a class `C` of an `except`. -/
  excIs : String → Exn O → Bool

/-- `a == b` as a condition. -/
def eqB (W : OWorld σ O) (a b : O) : JM σ O Bool := do
  let r ← W.op .eq [a, b]
  W.truth r

/-- `a == b` as a condition: the comparison, then the truth of what it gives. -/
def EqThen (W : OWorld σ O) (a b : O) (s : σ) (R : Out σ O β) (k : Bool → σ → Prop) : Prop :=
  Then (W.op .eq [a, b] s) R fun r s => Then (W.truth r s) R k

theorem eq_iff (W : OWorld σ O) (a b : O) (s : σ) (R : Out σ O β) (k : Bool → σ → Prop) :
    Then (eqB W a b s) R k ↔ EqThen W a b s R k := by
  simp only [eqB, EqThen, then_bind]

theorem eq_congr {W : OWorld σ O} {a b : O} {s : σ} {R : Out σ O β} {k k' : Bool → σ → Prop} (h : ∀ b s, k b s ↔ k' b s) :
    EqThen W a b s R k ↔ EqThen W a b s R k' := then_congr fun _ _ => then_congr h

theorem ite_iff {c : Prop} [Decidable c] {P P' Q Q' : Prop} (h : P ↔ P') (h' : Q ↔ Q') :
    (if c then P else Q) ↔ if c then P' else Q' := by split <;> assumption

theorem tries_congr {r : Out σ O α} {p : Exn O → Bool} {R : Out σ O β} {k k' : α → σ → Prop} {h h' : Exn O → σ → Prop}
    (hk : ∀ a s, k a s ↔ k' a s) (hh : ∀ e s, h e s ↔ h' e s) : Tries r p R k h ↔ Tries r p R k' h' := by
  have h1 : k = k' := by funext a s; exact propext (hk a s)
  have h2 : h = h' := by funext a s; exact propext (hh a s)
  rw [h1, h2]

theorem then_bool (b : Bool) (s : σ) (P : Bool → σ → Prop) : P b s ↔ if b = true then P true s else P false s := by
  cases b <;> simp

end
end PyLean.JsonMod.Any
