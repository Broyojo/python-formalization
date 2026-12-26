import PyLean.UnicodeObj.Repr

/-!
The `main` functions of small command line programs as programs over an arbitrary world (Lib/base64.py, Lib/quopri.py,
Lib/tokenize.py, Lib/ast.py, `_parse_args` of Lib/random.py).

`XM E σ α` is a piece of Python code: from the state `σ` of everything outside it gives a value or an exception of any type
`E`, and the state it leaves, in both cases. A statement about a body follows its outcome `R` from step to step: `Then (step)
R fun a s => ...` says that an exception of the step is `R`, with the state the step left, and that after a value `a` the
rest holds. Such a statement holds of exactly one outcome.
-/

namespace PyLean.CoreLibs.Cli

open PyLean

/-- A `str` as its code points. -/
abbrev PStr := List Nat
def cs (s : String) : PStr := s.toList.map Char.toNat

def XM (E σ α : Type) := σ → Except E α × σ

section
variable {E σ α β γ : Type}

abbrev Out (E σ α : Type) := Except E α × σ

instance : Monad (XM E σ) where
  pure a := fun s => (.ok a, s)
  bind m f := fun s => match m s with
    | (.error e, s) => (.error e, s)
    | (.ok a, s) => f a s

/-- `raise e`. -/
def raise (e : E) : XM E σ α := fun s => (.error e, s)

theorem bind_run (m : XM E σ α) (f : α → XM E σ β) (s : σ) : (m >>= f) s = match m s with
    | (.error e, s) => (.error e, s)
    | (.ok a, s) => f a s := rfl
theorem pure_run (a : α) (s : σ) : (pure a : XM E σ α) s = (.ok a, s) := rfl
theorem raise_run (e : E) (s : σ) : (raise e : XM E σ α) s = (.error e, s) := rfl

/-- `r` is the outcome of the next step of a body with the outcome `R`: an exception of it is `R`, and after a value, `k`
holds of the value and the state. -/
def Then (r : Out E σ α) (R : Out E σ β) (k : α → σ → Prop) : Prop :=
  (∀ e s, r = (.error e, s) → R = (.error e, s)) ∧ ∀ a s, r = (.ok a, s) → k a s

theorem then_ok (a : α) (s : σ) (R : Out E σ β) (k : α → σ → Prop) : Then ((.ok a, s) : Out E σ α) R k ↔ k a s := by
  refine ⟨fun h => h.2 a s rfl, fun h => ⟨fun e s' he => ?_, fun b s' hb => ?_⟩⟩
  · simp at he
  · simp only [Prod.mk.injEq, Except.ok.injEq] at hb; obtain ⟨rfl, rfl⟩ := hb; exact h

theorem then_error (e : E) (s : σ) (R : Out E σ β) (k : α → σ → Prop) :
    Then ((.error e, s) : Out E σ α) R k ↔ R = (.error e, s) := by
  refine ⟨fun h => h.1 e s rfl, fun h => ⟨fun e s' he => ?_, fun b s' hb => ?_⟩⟩
  · simp only [Prod.mk.injEq, Except.error.injEq] at he; obtain ⟨rfl, rfl⟩ := he; exact h
  · simp at hb

theorem then_bind (m : XM E σ α) (f : α → XM E σ γ) (s : σ) (R : Out E σ β) (k : γ → σ → Prop) :
    Then ((m >>= f) s) R k ↔ Then (m s) R fun a s => Then (f a s) R k := by
  rw [bind_run]
  rcases m s with ⟨e | a, s1⟩
  · simp only [then_error]
  · simp only [then_ok]

theorem then_pure (a : α) (s : σ) (R : Out E σ β) (k : α → σ → Prop) : Then ((pure a : XM E σ α) s) R k ↔ k a s :=
  then_ok a s R k

theorem then_raise (e : E) (s : σ) (R : Out E σ β) (k : α → σ → Prop) :
    Then ((raise e : XM E σ α) s) R k ↔ R = (.error e, s) := then_error e s R k

theorem then_ite (c : Prop) [Decidable c] (a b : XM E σ α) (s : σ) (R : Out E σ β) (k : α → σ → Prop) :
    Then ((if c then a else b) s) R k ↔ if c then Then (a s) R k else Then (b s) R k := by split <;> rfl

/-- The outcome is `R` itself: nothing follows. -/
theorem then_last (r R : Out E σ α) : Then r R (fun a s => R = (.ok a, s)) ↔ R = r := by
  rcases r with ⟨e | a, s⟩
  · exact then_error _ _ _ _
  · exact then_ok _ _ _ _

theorem then_congr {r : Out E σ α} {R : Out E σ β} {k k' : α → σ → Prop} (h : ∀ a s, k a s ↔ k' a s) :
    Then r R k ↔ Then r R k' := by
  have : k = k' := by funext a s; exact propext (h a s)
  rw [this]

theorem ite_iff {c : Prop} [Decidable c] {P P' Q Q' : Prop} (h : P ↔ P') (h' : Q ↔ Q') :
    (if c then P else Q) ↔ if c then P' else Q' := by split <;> assumption

/-! ### `try` -/

/-- `try: m finally: c`: an exception of `c` replaces the outcome of `m`. `with f:` is the same with `f.__exit__` for `c`,
for an `__exit__` that gives a false value, as that of a file does. -/
def finallyX (m : XM E σ α) (c : XM E σ Unit) : XM E σ α := fun s =>
  match m s with
  | (r, s) => match c s with
    | (.error e, s) => (.error e, s)
    | (.ok _, s) => (r, s)

theorem then_finally (m : XM E σ α) (c : XM E σ Unit) (s : σ) (R : Out E σ β) (k : α → σ → Prop) :
    Then (finallyX m c s) R k ↔ Then (c (m s).2) R fun _ s' => Then ((m s).1, s') R k := by
  unfold finallyX
  rcases m s with ⟨r, s1⟩
  dsimp only
  rcases c s1 with ⟨e | a, s2⟩
  · simp only [then_error]
  · simp only [then_ok]

/-- The two outcomes of a `finally`, side by side: `R1` is that of the body, and `R` is `R1` with the state that `c` left, or the
exception of `c`. -/
theorem finally_ex {m : XM E σ α} {c : XM E σ Unit} {s : σ} {R : Out E σ α} {P : Out E σ α → Prop}
    (h : ∀ R1, P R1 ↔ R1 = m s) :
    (∃ R1, P R1 ∧ Then (c R1.2) R fun _ s => R = (R1.1, s)) ↔ R = finallyX m c s := by
  have key : R = finallyX m c s ↔ Then (c (m s).2) R fun _ s' => R = ((m s).1, s') := by
    unfold finallyX
    rcases m s with ⟨r, s1⟩
    dsimp only
    rcases c s1 with ⟨e | a, s2⟩
    · simp only [then_error]
    · simp only [then_ok]
  rw [key]
  constructor
  · rintro ⟨R1, h1, h2⟩
    rw [h R1] at h1; subst h1; exact h2
  · exact fun h2 => ⟨m s, (h _).2 rfl, h2⟩

/-- `try: m except ... as e: ...`: `h e` is the handler for `e`, `none` when no `except` matches. -/
def tryX (m : XM E σ α) (h : E → Option (XM E σ α)) : XM E σ α := fun s =>
  match m s with
  | (.error e, s) => match h e with
    | some k => k s
    | none => (.error e, s)
  | r => r

/-- The step `r` inside a `try`: a value goes to `k`, an exception to `h`. -/
def Tries (r : Out E σ α) (k : α → σ → Prop) (h : E → σ → Prop) : Prop :=
  (∀ a s, r = (.ok a, s) → k a s) ∧ ∀ e s, r = (.error e, s) → h e s

theorem tries_ok (a : α) (s : σ) (k : α → σ → Prop) (h : E → σ → Prop) : Tries (.ok a, s) k h ↔ k a s := by
  refine ⟨fun H => H.1 a s rfl, fun H => ⟨fun b s' hb => ?_, fun e s' he => by simp at he⟩⟩
  simp only [Prod.mk.injEq, Except.ok.injEq] at hb; obtain ⟨rfl, rfl⟩ := hb; exact H

theorem tries_error (e : E) (s : σ) (k : α → σ → Prop) (h : E → σ → Prop) :
    Tries ((.error e, s) : Out E σ α) k h ↔ h e s := by
  refine ⟨fun H => H.2 e s rfl, fun H => ⟨fun b s' hb => by simp at hb, fun e' s' he => ?_⟩⟩
  simp only [Prod.mk.injEq, Except.error.injEq] at he; obtain ⟨rfl, rfl⟩ := he; exact H

theorem then_try (m : XM E σ α) (h : E → Option (XM E σ α)) (s : σ) (R : Out E σ β) (k : α → σ → Prop) :
    Then (tryX m h s) R k ↔ Tries (m s) k fun e s => match h e with
      | some c => Then (c s) R k
      | none => R = (.error e, s) := by
  unfold tryX
  rcases m s with ⟨e | a, s1⟩
  · dsimp only
    rw [tries_error]
    cases h e with
    | none => exact then_error _ _ _ _
    | some c => rfl
  · dsimp only
    rw [tries_ok, then_ok]

theorem tries_congr {r : Out E σ α} {k k' : α → σ → Prop} {h h' : E → σ → Prop}
    (hk : ∀ a s, k a s ↔ k' a s) (hh : ∀ e s, h e s ↔ h' e s) : Tries r k h ↔ Tries r k' h' := by
  have h1 : k = k' := by funext a s; exact propext (hk a s)
  have h2 : h = h' := by funext a s; exact propext (hh a s)
  rw [h1, h2]

/-- `x = f(m)` in a `try`, for an `f` that does nothing outside. -/
theorem tries_map (m : XM E σ α) (g : α → β) (s : σ) (k : β → σ → Prop) (h : E → σ → Prop) :
    Tries ((m >>= fun a => (pure (g a) : XM E σ β)) s) k h ↔ Tries (m s) (fun a s => k (g a) s) h := by
  rw [bind_run]
  rcases m s with ⟨e | a, s1⟩
  · dsimp only; rw [tries_error, tries_error]
  · dsimp only; rw [pure_run, tries_ok, tries_ok]

/-! ### Loops -/

/-- `for x in xs:` over a list, with the variables `b`. -/
def foldX (f : β → α → XM E σ β) : β → List α → XM E σ β
  | b, [] => pure b
  | b, x :: xs => do let b ← f b x; foldX f b xs

/-- Something happens for each item in turn, from the variables and the state the item before left. -/
def FoldThen (step : β → α → σ → (β → σ → Prop) → Prop) : β → List α → σ → (β → σ → Prop) → Prop
  | b, [], s, k => k b s
  | b, x :: xs, s, k => step b x s fun b s => FoldThen step b xs s k

theorem fold_iff {f : β → α → XM E σ β} {step : β → α → σ → (β → σ → Prop) → Prop} {R : Out E σ γ}
    (h : ∀ b x s k, step b x s k ↔ Then (f b x s) R k) :
    ∀ (xs : List α) (b : β) (s : σ) (k : β → σ → Prop), FoldThen step b xs s k ↔ Then (foldX f b xs s) R k
  | [], b, s, k => by simp only [FoldThen, foldX, then_pure]
  | x :: xs, b, s, k => by
    simp only [FoldThen, foldX, then_bind, h]
    exact then_congr fun b s => fold_iff h xs b s k

/-- `for x in it: body(x)` for an iterator, at most `n` items; a loop that still runs after them ends in `out`, which is no
outcome of Python. -/
def iterX (next : XM E σ (Option α)) (body : α → XM E σ Unit) (out : E) : Nat → XM E σ Unit
  | 0 => raise out
  | n + 1 => do
    match ← next with
    | none => pure ()
    | some a => do body a; iterX next body out n

/-- What `iterX` does: the next item is asked for only after the body of the one before. -/
def IterThen (next : XM E σ (Option α)) (body : α → XM E σ Unit) (out : E) (R : Out E σ β) (k : σ → Prop) : Nat → σ → Prop
  | 0, s => R = (.error out, s)
  | n + 1, s => Then (next s) R fun a s =>
    (a = none → k s) ∧ ∀ x, a = some x → Then (body x s) R fun _ s => IterThen next body out R k n s

theorem iter_iff (next : XM E σ (Option α)) (body : α → XM E σ Unit) (out : E) (R : Out E σ β) (k : σ → Prop) :
    ∀ (n : Nat) (s : σ), IterThen next body out R k n s ↔ Then (iterX next body out n s) R fun _ s => k s
  | 0, s => by simp only [IterThen, iterX, then_raise]
  | n + 1, s => by
    simp only [IterThen, iterX, then_bind]
    refine then_congr fun a s => ?_
    cases a with
    | none => simp [then_pure]
    | some x =>
      simp only [reduceCtorEq, false_implies, true_and, Option.some.injEq, forall_eq', then_bind]
      exact then_congr fun _ s => iter_iff next body out R k n s

end

/-! ### The world -/

/-- What the interpreter around a `main` does. Every operation is any function of the state: it can raise any exception,
change anything, and answer differently the next time. An object is a value of any type `O`. -/
structure Sys (E σ O : Type) where
  /-- An exact `str`. -/
  str : PStr → O
  /-- `sys.argv`, read again at each use, and `sys.<name>`. -/
  argv : XM E σ (List PStr)
  attr : String → XM E σ O
  /-- `sys.stdout = o`. -/
  setStdout : O → XM E σ Unit
  /-- `o.name`, `o.name()`, and `w(text)` for a `write` method. -/
  get : O → String → XM E σ O
  meth : O → String → XM E σ O
  call : O → PStr → XM E σ Unit
  truth : O → XM E σ Bool
  /-- `open(path, 'rb')`, and `f.__enter__()`, `f.__exit__(...)` for the `f` it gave. As with every file, `__enter__` gives
  `f` and `__exit__` a false value. -/
  openRb : PStr → XM E σ O
  enter : O → XM E σ Unit
  exit : O → XM E σ Unit
  /-- `print(o)`, to the `sys.stdout` of that moment. -/
  print : O → XM E σ Unit
  /-- `'%s' % o` and `'%d' % o`. -/
  text : O → XM E σ PStr
  decimal : O → XM E σ PStr
  /-- `'%s' % e`, `e.args[i]`, and `isinstance(e, C)`. -/
  excText : E → XM E σ PStr
  excArg : E → Nat → XM E σ O
  isA : String → E → Bool
  /-- `SystemExit(n)` of `sys.exit(n)`, and the `IndexError` of `sys.argv[0]`. -/
  sysExit : Int → E
  noArgv0 : E
  /-- A loop of the model that ran too long: no exception, so no `except` takes it. -/
  out : E
  out_isA : ∀ c, isA c out = false

end PyLean.CoreLibs.Cli
