import PyLean.CoreLibs.Cli.Steps
import PyLean.Core

/-!
The world of the bodies of Lib/shutil.py and Lib/tempfile.py, CPython 3.15.2. `O` is the type of all objects, exceptions included, and `U` that of everything that can change. What a body does not compute
itself is a step of the world: it can give any object, raise any exception, change everything, and do otherwise the next time. A step carries the source text of the call, with `_` for each argument by
position and the names of the keywords, and the arguments in this order.

A statement follows the outcome `R` from step to step. `Then (step) R k`: an exception of the step is `R`, and after a value `k` holds. `Tries (step) k h`: after a value `k`, after an exception `h`.
-/

namespace PyLean.TextLibs.Sh

open PyLean
open PyLean.CoreLibs.Cli (XM Out raise tryX finallyX Tries bind_run pure_run raise_run tries_ok tries_error tries_congr cs)

abbrev T := List Nat
abbrev M (U O α : Type) := XM O U α
abbrev Res (U O α : Type) := Out O U α

structure World (U O : Type) where
  none : O
  bool : Bool → O
  int : Int → O
  str : T → O
  tup : List O → O
  lst : List O → O
  /-- A function or class that the module or its imports name; a function that the body makes, by its name and what it takes from the body -/
  glob : String → O
  clo : String → List O → O
  /-- A new exception of the class with these arguments -/
  exc : String → List O → O
  isNone : O → Bool
  isNone_none : isNone none = true
  /-- `a is b`; for a text or an int, the same value -/
  same : O → O → Bool
  /-- `except <class>` -/
  isExc : String → O → Bool
  /-- `o.name`, `o.name = v` -/
  attr : String → O → M U O O
  setattr : String → O → O → M U O Unit
  /-- Any other call, operator or global; one that always gives an int; one of which only the truth is used -/
  call : String → List O → M U O O
  num : String → List O → M U O Int
  test : String → List O → M U O Bool
  /-- `f(*args, **kw)` -/
  callKw : O → List O → List (O × O) → M U O O
  /-- The truth of `o`; `str(o)` and `repr(o)` in a text; all items of `o`; `a, b = o` and `a, b, c = o` -/
  truth : O → M U O Bool
  text : O → M U O T
  repr : O → M U O T
  items : O → M U O (List O)
  pair : O → M U O (O × O)
  triple : O → M U O (O × O × O)
  /-- The next item of an iterator, or its end -/
  next : O → M U O (Option O)
  /-- A loop of the model that ran too long; no outcome of Python -/
  out : O

section
variable {U O α β γ : Type}

def Ret (R : Res U O α) (a : α) (s : U) : Prop := R = (.ok a, s)
def Err (R : Res U O α) (e : O) (s : U) : Prop := R = (.error e, s)
abbrev Then (r : Res U O α) (R : Res U O β) (k : α → U → Prop) : Prop := Tries r k (Err R)
/-- `f` is the only function with these outcomes. -/
def Only {A : Type} (Steps : A → U → Res U O α → Prop) (f : A → M U O α) : Prop := ∀ a s R, Steps a s R ↔ R = f a s
theorem Only.unique {A : Type} {Steps : A → U → Res U O α → Prop} {f g : A → M U O α} (h : Only Steps f) (h' : Only Steps g) : f = g := by
  funext a s; exact (h' a s _).1 ((h a s _).2 rfl)
/-- A function that differs somewhere does not fulfil the statement. -/
theorem Only.wrong {A : Type} {Steps : A → U → Res U O α → Prop} {f g : A → M U O α} (h : Only Steps f) (a : A) (s : U) (hne : g a s ≠ f a s) : ¬Only Steps g :=
  fun h' => hne (by rw [h.unique h'])
theorem run_iff {m : M U O α} {R : Res U O α} {s : U} : R = m s ↔ Tries (m s) (Ret R) (Err R) := by
  rcases h : m s with ⟨e | a, s1⟩
  · rw [tries_error]; rfl
  · rw [tries_ok]; rfl

/-! ### Pushing a statement through a body -/

variable {k : α → U → Prop} {h : O → U → Prop} {s : U}
theorem tries_bind {f : γ → M U O α} {m : M U O γ} : Tries ((m >>= f) s) k h ↔ Tries (m s) (fun a s => Tries (f a s) k h) h := by
  rw [bind_run]
  rcases m s with ⟨e | a, s1⟩
  · dsimp only; rw [tries_error, tries_error]
  · dsimp only; rw [tries_ok]
theorem tries_pure {a : α} : Tries ((pure a : M U O α) s) k h ↔ k a s := tries_ok _ _ _ _
theorem tries_raise {e : O} : Tries ((raise e : M U O α) s) k h ↔ h e s := tries_error _ _ _ _
theorem tries_ite {c : Prop} [Decidable c] {a b : M U O α} : Tries ((if c then a else b) s) k h ↔ if c then Tries (a s) k h else Tries (b s) k h := by split <;> rfl
/-- `except c as e:` with the handler `g e` -/
def on (W : World U O) (c : String) (g : O → M U O α) (e : O) : Option (M U O α) := if W.isExc c e = true then some (g e) else none
theorem tries_on {W : World U O} {c : String} {g : O → M U O α} {m : M U O α} : Tries (tryX m (on W c g) s) k h ↔ Tries (m s) k fun e s => if W.isExc c e = true then Tries (g e s) k h else h e s := by
  unfold tryX on
  rcases m s with ⟨e | a, s1⟩
  · rw [tries_error]; dsimp only; by_cases x : W.isExc c e = true
    · rw [ite_eq_left x, ite_eq_left x]
    · rw [ite_eq_right x, ite_eq_right x]; exact tries_error _ _ _ _
  · dsimp only; rw [tries_ok, tries_ok]
/-- Two `except` clauses -/
def on2 (W : World U O) (c : String) (g : O → M U O α) (c' : String) (g' : O → M U O α) (e : O) : Option (M U O α) := if W.isExc c e = true then some (g e) else on W c' g' e
theorem tries_on2 {W : World U O} {c c' : String} {g g' : O → M U O α} {m : M U O α} :
    Tries (tryX m (on2 W c g c' g') s) k h ↔ Tries (m s) k fun e s => if W.isExc c e = true then Tries (g e s) k h else if W.isExc c' e = true then Tries (g' e s) k h else h e s := by
  unfold tryX on2 on
  rcases m s with ⟨e | a, s1⟩
  · rw [tries_error]; dsimp only; by_cases x : W.isExc c e = true
    · rw [ite_eq_left x, ite_eq_left x]
    · rw [ite_eq_right x, ite_eq_right x]; by_cases x : W.isExc c' e = true
      · rw [ite_eq_left x, ite_eq_left x]
      · rw [ite_eq_right x, ite_eq_right x]; exact tries_error _ _ _ _
  · dsimp only; rw [tries_ok, tries_ok]
theorem tries_finally {m : M U O α} {c : M U O Unit} : Tries (finallyX m c s) k h ↔ Tries (m s) (fun a s => Tries (c s) (fun _ s => k a s) h) fun e s => Tries (c s) (fun _ s => h e s) h := by
  unfold finallyX
  rcases m s with ⟨e | a, s1⟩
  · rw [tries_error]; dsimp only; rcases c s1 with ⟨e' | a, s2⟩
    · dsimp only; rw [tries_error, tries_error]
    · dsimp only; rw [tries_error, tries_ok]
  · rw [tries_ok]; dsimp only; rcases c s1 with ⟨e' | a, s2⟩
    · dsimp only; rw [tries_error, tries_error]
    · dsimp only; rw [tries_ok, tries_ok]

/-! ### Loops -/

/-- A pass for each item of a list, with the variables `b` -/
def eachX (body : β → γ → M U O β) : List γ → β → M U O β
  | [], b => pure b
  | x :: r, b => do eachX body r (← body b x)
/-- `step b x s k`: what a pass does before `k` -/
def Each (step : β → γ → U → (β → U → Prop) → Prop) : List γ → β → U → (β → U → Prop) → Prop
  | [], b, s, k => k b s
  | x :: r, b, s, k => step b x s fun b s => Each step r b s k
theorem each_iff {body : β → γ → M U O β} {step : β → γ → U → (β → U → Prop) → Prop} {h : O → U → Prop} (H : ∀ b x s k, step b x s k ↔ Tries (body b x s) k h) :
    ∀ l b s k, Each step l b s k ↔ Tries (eachX body l b s) k h
  | [], b, s, k => by simp only [Each, eachX, tries_pure]
  | x :: r, b, s, k => by
    unfold Each eachX; rw [tries_bind, H]; exact tries_congr (fun b s => each_iff H r b s k) fun _ _ => Iff.rfl
/-- `while`: a pass gives new variables, or ends the loop. At most `n` passes. -/
def whileX (W : World U O) (body : β → M U O (β ⊕ γ)) : Nat → β → M U O γ
  | 0, _ => raise W.out
  | n + 1, b => do
    match ← body b with
    | .inl b => whileX W body n b
    | .inr c => pure c
/-- Each pass begins when the one before has ended, with the variables that it left. -/
def While (W : World U O) (h : O → U → Prop) (step : β → U → (β ⊕ γ → U → Prop) → Prop) : Nat → β → U → (γ → U → Prop) → Prop
  | 0, _, s, _ => h W.out s
  | n + 1, b, s, k => step b s fun x s => match x with
    | .inl b => While W h step n b s k
    | .inr c => k c s
theorem while_iff {W : World U O} {body : β → M U O (β ⊕ γ)} {step : β → U → (β ⊕ γ → U → Prop) → Prop} {h : O → U → Prop} (H : ∀ b s k, step b s k ↔ Tries (body b s) k h) :
    ∀ n b s k, While W h step n b s k ↔ Tries (whileX W body n b s) k h
  | 0, b, s, k => by simp only [While, whileX, tries_raise]
  | n + 1, b, s, k => by
    unfold While whileX; rw [tries_bind, H]; refine tries_congr (fun x s => ?_) fun _ _ => Iff.rfl
    cases x with
    | inl b => exact while_iff H n b s k
    | inr c => simp only [tries_pure]
/-- `for x in it:` for an iterator: each item is asked for when the pass before has ended. -/
def forX (W : World U O) (body : β → O → M U O β) (it : O) (n : Nat) (b : β) : M U O β := whileX W (fun b => do
  match ← W.next it with
  | some x => do return .inl (← body b x)
  | none => return .inr b) n b
def For (W : World U O) (h : O → U → Prop) (step : β → O → U → (β → U → Prop) → Prop) (it : O) (n : Nat) (b : β) (s : U) (k : β → U → Prop) : Prop :=
  While W h (fun b s k => Tries (W.next it s) (fun x s => match x with | some x => step b x s fun b s => k (.inl b) s | none => k (.inr b) s) h) n b s k
theorem for_iff {W : World U O} {body : β → O → M U O β} {step : β → O → U → (β → U → Prop) → Prop} {h : O → U → Prop} (H : ∀ b x s k, step b x s k ↔ Tries (body b x s) k h) (it : O) (n : Nat) (b : β) (s : U) (k : β → U → Prop) :
    For W h step it n b s k ↔ Tries (forX W body it n b s) k h := by
  refine while_iff (fun b s k => ?_) n b s k
  rw [tries_bind]; refine tries_congr (fun x s => ?_) fun _ _ => Iff.rfl
  cases x with
  | none => simp only [tries_pure]
  | some x => simp only [tries_bind, H, tries_pure]

section
variable {U O α β γ : Type}
/-- A loop that a pass can end with a value; None if no pass does -/
def seekX (body : β → γ → M U O (β ⊕ α)) : List γ → β → M U O (Option α)
  | [], _ => return none
  | x :: r, b => do
    match ← body b x with
    | .inl b => seekX body r b
    | .inr a => return some a
def Seek (step : β → γ → U → (β ⊕ α → U → Prop) → Prop) : List γ → β → U → (Option α → U → Prop) → Prop
  | [], _, s, k => k none s
  | x :: r, b, s, k => step b x s fun x s => match x with
    | .inl b => Seek step r b s k
    | .inr a => k (some a) s
theorem seek_iff {body : β → γ → M U O (β ⊕ α)} {step : β → γ → U → (β ⊕ α → U → Prop) → Prop} {h : O → U → Prop} (H : ∀ b x s k, step b x s k ↔ Tries (body b x s) k h) :
    ∀ l b s k, Seek step l b s k ↔ Tries (seekX body l b s) k h
  | [], b, s, k => by simp only [Seek, seekX, tries_pure]
  | x :: r, b, s, k => by
    unfold Seek seekX; rw [tries_bind, H]; refine tries_congr (fun x s => ?_) fun _ _ => Iff.rfl
    cases x with
    | inl b => exact seek_iff H r b s k
    | inr a => simp only [tries_pure]
/-- `except (c, ...)` -/
def onAny (W : World U O) (l : List String) (g : O → M U O α) (e : O) : Option (M U O α) := if l.any (W.isExc · e) = true then some (g e) else none
theorem tries_onAny {W : World U O} {l : List String} {g : O → M U O α} {m : M U O α} {s : U} {k : α → U → Prop} {h : O → U → Prop} :
    Tries (tryX m (onAny W l g) s) k h ↔ Tries (m s) k fun e s => if l.any (W.isExc · e) = true then Tries (g e s) k h else h e s := by
  unfold tryX onAny
  rcases m s with ⟨e | a, s1⟩
  · rw [tries_error]; dsimp only; by_cases x : l.any (W.isExc · e) = true
    · rw [ite_eq_left x, ite_eq_left x]
    · rw [ite_eq_right x, ite_eq_right x]; exact tries_error _ _ _ _
  · dsimp only; rw [tries_ok, tries_ok]
abbrev ExcAny (W : World U O) (l : List String) (g h : O → U → Prop) : O → U → Prop := fun e s => if l.any (W.isExc · e) = true then g e s else h e s
theorem excAny_eq {W : World U O} {l : List String} {g h : O → U → Prop} : ExcAny W l g h = fun e s => if l.any (W.isExc · e) = true then g e s else h e s := rfl
end

section
variable {U O α β γ : Type} {s : U} {h : O → U → Prop}
theorem each_step {body : β → γ → M U O β} {step : β → γ → U → (β → U → Prop) → Prop} {l : List γ} {b : β} {k k' : β → U → Prop} (H : ∀ b x s k, step b x s k ↔ Tries (body b x s) k h) (K : ∀ b s, k b s ↔ k' b s) :
    Each step l b s k ↔ Tries (eachX body l b s) k' h := (each_iff H l b s k).trans (tries_congr K fun _ _ => Iff.rfl)
theorem seek_step {body : β → γ → M U O (β ⊕ α)} {step : β → γ → U → (β ⊕ α → U → Prop) → Prop} {l : List γ} {b : β} {k k' : Option α → U → Prop} (H : ∀ b x s k, step b x s k ↔ Tries (body b x s) k h)
    (K : ∀ b s, k b s ↔ k' b s) : Seek step l b s k ↔ Tries (seekX body l b s) k' h := (seek_iff H l b s k).trans (tries_congr K fun _ _ => Iff.rfl)
end

/-! ### More state: a part of the world that the body itself keeps -/

/-- A step of the world does not touch the part `C`. -/
def low {C : Type} (m : M U O α) : M (U × C) O α := fun s => let r := m s.1; (r.1, (r.2, s.2))
theorem tries_low {C : Type} {m : M U O α} {s : U × C} {k : α → U × C → Prop} {h : O → U × C → Prop} : Tries (low m s) k h ↔ Tries (m s.1) (fun a u => k a (u, s.2)) fun e u => h e (u, s.2) := by
  unfold low; rcases m s.1 with ⟨e | a, s1⟩
  · dsimp only; rw [tries_error, tries_error]
  · dsimp only; rw [tries_ok, tries_ok]
def World.with (W : World U O) (C : Type) : World (U × C) O where
  none := W.none
  bool := W.bool
  int := W.int
  str := W.str
  tup := W.tup
  lst := W.lst
  glob := W.glob
  clo := W.clo
  exc := W.exc
  isNone := W.isNone
  isNone_none := W.isNone_none
  same := W.same
  isExc := W.isExc
  attr n o := low (W.attr n o)
  setattr n o v := low (W.setattr n o v)
  call n a := low (W.call n a)
  num n a := low (W.num n a)
  test n a := low (W.test n a)
  callKw f a k := low (W.callKw f a k)
  truth o := low (W.truth o)
  text o := low (W.text o)
  repr o := low (W.repr o)
  items o := low (W.items o)
  pair o := low (W.pair o)
  triple o := low (W.triple o)
  next o := low (W.next o)
  out := W.out
def getC {C : Type} : M (U × C) O C := fun s => (.ok s.2, s)
def setC {C : Type} (c : C) : M (U × C) O Unit := fun s => (.ok (), (s.1, c))
theorem tries_getC {C : Type} {s : U × C} {k : C → U × C → Prop} {h : O → U × C → Prop} : Tries (getC s) k h ↔ k s.2 s := tries_ok _ _ _ _
theorem tries_setC {C : Type} {c : C} {s : U × C} {k : Unit → U × C → Prop} {h : O → U × C → Prop} : Tries (setC c s) k h ↔ k () (s.1, c) := tries_ok _ _ _ _
end

section
variable {U O α C : Type} (W : World U O)
theorem with_none : (W.with C).none = W.none := rfl
theorem with_bool : (W.with C).bool = W.bool := rfl
theorem with_int : (W.with C).int = W.int := rfl
theorem with_str : (W.with C).str = W.str := rfl
theorem with_tup : (W.with C).tup = W.tup := rfl
theorem with_lst : (W.with C).lst = W.lst := rfl
theorem with_glob : (W.with C).glob = W.glob := rfl
theorem with_clo : (W.with C).clo = W.clo := rfl
theorem with_exc : (W.with C).exc = W.exc := rfl
theorem with_isNone : (W.with C).isNone = W.isNone := rfl
theorem with_same : (W.with C).same = W.same := rfl
theorem with_isExc : (W.with C).isExc = W.isExc := rfl
/-- `m` with the part `c` of its own, and then, in any case, `fin` with what `m` left in it -/
def within (c : C) (m : M (U × C) O α) (fin : C → M U O Unit) : M U O α := fun s =>
  match m (s, c) with
  | (.ok a, (s, c)) => finallyX (pure a) (fin c) s
  | (.error e, (s, c)) => finallyX (raise e) (fin c) s
theorem tries_within {c : C} {m : M (U × C) O α} {fin : C → M U O Unit} {s : U} {k : α → U → Prop} {h : O → U → Prop} : Tries (within c m fin s) k h ↔
    Tries (m (s, c)) (fun a s => Tries (fin s.2 s.1) (fun _ s => k a s) h) fun e s => Tries (fin s.2 s.1) (fun _ s => h e s) h := by
  unfold within; rcases m (s, c) with ⟨e | a, s, c⟩
  · dsimp only; rw [tries_finally, tries_raise, tries_error]
  · dsimp only; rw [tries_finally, tries_pure, tries_ok]
end
/-! ### Short forms of the bodies -/

section
variable {U O α : Type} (W : World U O)
def do_ (n : String) (a : List O) : M U O Unit := do let _ ← W.call n a
/-- The truth of what a call gives -/
def asks (n : String) (a : List O) : M U O Bool := do W.truth (← W.call n a)
/-- `raise C(text)` -/
def fail (c : String) (t : T) : M U O α := raise (W.exc c [W.str t])
/-- `with m as f:` for a manager whose `__exit__` gives something false, as that of a file, an archive or a memoryview does -/
def withX (m : O) (body : O → M U O α) : M U O α := do
  let f ← W.call "_.__enter__()" [m]
  finallyX (body f) (do_ W "_.__exit__()" [m])
end

section
variable {U O α : Type}
/-- After the step `m`: `k`, and after an exception of it `h` -/
abbrev Go (h : O → U → Prop) (m : M U O α) (s : U) (k : α → U → Prop) : Prop := Tries (m s) k h
/-- An exception of the class `c` goes to `g`, any other to `h`. -/
abbrev Exc (W : World U O) (c : String) (g h : O → U → Prop) : O → U → Prop := fun e s => if W.isExc c e = true then g e s else h e s
theorem exc_eq {W : World U O} {c : String} {g h : O → U → Prop} : Exc W c g h = fun e s => if W.isExc c e = true then g e s else h e s := rfl
/-- A call whose value is not used -/
abbrev Do (W : World U O) (h : O → U → Prop) (n : String) (a : List O) (s : U) (k : U → Prop) : Prop := Go h (W.call n a) s fun _ s => k s
/-- `raise C(text)` -/
abbrev Fail (W : World U O) (h : O → U → Prop) (c : String) (t : T) (s : U) : Prop := h (W.exc c [W.str t]) s
/-- The truth of what the call gives -/
abbrev Asks (W : World U O) (h : O → U → Prop) (n : String) (a : List O) (s : U) (k : Bool → U → Prop) : Prop := Go h (W.call n a) s fun x s => Go h (W.truth x) s k
/-- `with m as f:`: after the body, also after an exception of it, `__exit__` is called; an exception of that is the outcome. -/
abbrev Within (W : World U O) (h : O → U → Prop) (m : O) (s : U) (k : α → U → Prop) (body : O → U → (α → U → Prop) → (O → U → Prop) → Prop) : Prop :=
  Go h (W.call "_.__enter__()" [m]) s fun f s => body f s (fun a s => Go h (W.call "_.__exit__()" [m]) s fun _ s => k a s) fun e s => Go h (W.call "_.__exit__()" [m]) s fun _ s => h e s
end
/-- Pushes the statement through a body, and closes it if both sides are the same then. -/
macro "push" "[" l:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [tries_bind, tries_pure, tries_raise, tries_ite, tries_on, tries_on2, tries_finally, tries_onAny, excAny_eq, do_, asks, fail, withX, Go, Do, exc_eq, Fail, Asks, Within, $l,*])
/-- A loop: a pass of the body is a pass of the statement. -/
macro "loop" d:ident "[" l:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (apply while_iff; intro _ _ _; unfold $d; push [$l,*]))
macro "each" "[" l:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (apply each_iff; intro _ _ _ _; push [$l,*]))
macro "seek" "[" l:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (apply seek_iff; intro _ _ _ _; push [$l,*]))
/-- Goes to the next step -/
macro "nx" : tactic => `(tactic| refine tries_congr (fun _ _ => ?_) fun _ _ => Iff.rfl)
macro "pushV" "[" l:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| push [with_none, with_bool, with_int, with_str, with_tup, with_lst, with_glob, with_clo, with_exc, with_isNone, with_same, with_isExc, $l,*])
end PyLean.TextLibs.Sh
