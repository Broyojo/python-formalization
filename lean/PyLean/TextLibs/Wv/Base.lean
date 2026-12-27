import PyLean.TextLibs.Tb.FormatSpec

/-!
The outside of Lib/wave.py, CPython 3.15.2. `U` is everything that can change outside the objects of the module. A file is any object whose methods are steps: each can give any value of its type, so
also fewer or more bytes than asked for, raise any exception, change everything, and do otherwise the next time. The objects of the module are records of their attributes, next to `U`.
-/

namespace PyLean.TextLibs.Wv

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb

/-- `bytes`, each a number under 256 in what CPython gives; no statement needs that but the laws, which say so. -/
abbrev B := List Nat
def eof : PyExc := .named "EOFError" ""
/-- `wave.Error(m)` -/
def werr (m : String) : PyExc := .named "Error" m
def closedErr : PyExc := .valueError "I/O operation on closed file"

/-- What is read from: a file, or a chunk. -/
structure In (U : Type) where
  read : Int → M U B
  tell : M U Int
  /-- `seek(pos, whence)`, where `pos` can be None -/
  seek : Option Int → Int → M U Unit
  /-- `except OSError`, `except AttributeError`, `except struct.error`, `except EOFError` -/
  isOS : PyExc → Bool
  isAttr : PyExc → Bool
  isStruct : PyExc → Bool
  isEOF : PyExc → Bool
  os_os : isOS (.named "OSError" "cannot seek") = true
  eof_eof : isEOF eof = true
/-- A file as `wave.open` gets it, or as it opens it itself. `write` gives how many bytes it has written, which nobody looks at; `truth` is that of the object; `openF` is `builtins.open(f, mode)`,
after which the other fields are the methods of the new file; `hasMode` is `hasattr(f, 'mode')`. -/
structure Fl (U : Type) extends In U where
  openF : String → M U Unit
  write : B → M U Int
  flush : M U Unit
  close : M U Unit
  truth : M U Bool
  hasMode : M U Bool
  /-- `f.mode`: the text, and none for an object that is no str -/
  mode : M U (Option T)

section
variable {U C α β γ : Type}

/-- The outcome of an expression that changes nothing -/
def lift (x : Py α) : M U α := fun s => (x, s)
theorem lift_iff (x : Py α) (s : U) (R : Res U β) (k : α → U → Prop) : Then (lift x s) R k ↔ (∀ e, x = .error e → R = (.error e, s)) ∧ ∀ a, x = .ok a → k a s := by
  unfold lift; cases x with
  | error e => rw [then_error]; simp
  | ok a => rw [then_ok]; simp
/-- A step outside, from within a method of an object with the attributes `C` -/
def low (m : M U α) : M (C × U) α := fun s => ((m s.2).1, s.1, (m s.2).2)
def self_ : M (C × U) C := fun s => (.ok s.1, s)
def set_ (f : C → C) : M (C × U) Unit := fun s => (.ok (), f s.1, s.2)
/-- A method of another object `c`, called from outside of it: its outcome, and the object as it is then -/
def within (c : C) (m : M (C × U) α) : M U (α × C) := fun u => match m (c, u) with
  | (.ok a, c, u) => (.ok (a, c), u)
  | (.error e, _, u) => (.error e, u)

/-- `m` is the next step outside. An exception of it is the outcome, with the object as it is, and after a value `k` holds. -/
def Sub (m : M U α) (c : C) (u : U) (R : Res (C × U) β) (k : α → U → Prop) : Prop :=
  (∀ e v, m u = (.error e, v) → R = (.error e, c, v)) ∧ ∀ a v, m u = (.ok a, v) → k a v
theorem low_iff (m : M U α) (c : C) (u : U) (R : Res (C × U) β) (k : α → C × U → Prop) : Then (low m (c, u)) R k ↔ Sub m c u R fun a v => k a (c, v) := by
  unfold low Sub
  rcases h : m u with ⟨e | a, v⟩
  · simp [then_error]
  · simp [then_ok]
theorem low_iff' (m : M U α) (s : C × U) (R : Res (C × U) β) (k : α → C × U → Prop) : Then (low m s) R k ↔ Sub m s.1 s.2 R fun a v => k a (s.1, v) := low_iff m s.1 s.2 R k
theorem self_iff (s : C × U) (R : Res (C × U) β) (k : C → C × U → Prop) : Then (self_ s) R k ↔ k s.1 s := then_ok _ _ _ _
theorem set_iff (f : C → C) (s : C × U) (R : Res (C × U) β) (k : Unit → C × U → Prop) : Then (set_ f s) R k ↔ k () (f s.1, s.2) := then_ok _ _ _ _
theorem sub_congr {m : M U α} {c : C} {u : U} {R : Res (C × U) β} {k k' : α → U → Prop} (h : ∀ a v, k a v ↔ k' a v) : Sub m c u R k ↔ Sub m c u R k' := by
  have : k = k' := by funext a v; exact propext (h a v)
  rw [this]
theorem sub_bind (m : M U α) (f : α → M U γ) (c : C) (u : U) (R : Res (C × U) β) (k : γ → U → Prop) : Sub (m >>= f) c u R k ↔ Sub m c u R fun a v => Sub (f a) c v R k := by
  unfold Sub; rw [bind_run]
  rcases h : m u with ⟨e | a, v⟩ <;> simp
theorem sub_pure (a : α) (c : C) (u : U) (R : Res (C × U) β) (k : α → U → Prop) : Sub (pure a) c u R k ↔ k a u := by unfold Sub; simp [pure_run]
theorem sub_raise (e : PyExc) (c : C) (u : U) (R : Res (C × U) β) (k : α → U → Prop) : Sub (raise e) c u R k ↔ R = (.error e, c, u) := by unfold Sub; simp [raise_run]
theorem sub_ite (p : Prop) [Decidable p] (a b : M U α) (c : C) (u : U) (R : Res (C × U) β) (k : α → U → Prop) : Sub (if p then a else b) c u R k ↔ if p then Sub a c u R k else Sub b c u R k := by split <;> rfl
theorem sub_try (m : M U α) (h : PyExc → Option (M U α)) (c : C) (u : U) (R : Res (C × U) β) (k : α → U → Prop) : Sub (tryX m h) c u R k ↔ Tries (m u) k fun e v => match h e with
    | some x => Sub x c v R k
    | none => R = (.error e, c, v) := by
  unfold Sub tryX
  rcases m u with ⟨e | a, v⟩
  · rw [tries_error]; dsimp only
    cases h e <;> simp
  · rw [tries_ok]; simp
/-- The outcome of a method of another object -/
def Within (m : M (C × U) α) (c : C) (u : U) (R : Res U β) (k : α → C → U → Prop) : Prop :=
  (∀ e d v, m (c, u) = (.error e, d, v) → R = (.error e, v)) ∧ ∀ a d v, m (c, u) = (.ok a, d, v) → k a d v
theorem within_iff (m : M (C × U) α) (c : C) (u : U) (R : Res U β) (k : α × C → U → Prop) : Then (within c m u) R k ↔ Within m c u R fun a d v => k (a, d) v := by
  unfold within Within
  rcases m (c, u) with ⟨e | a, d, v⟩
  · simp only [then_error]; simp
  · simp only [then_ok]; simp
theorem within_congr {m : M (C × U) α} {c : C} {u : U} {R : Res U β} {k k' : α → C → U → Prop} (h : ∀ a d v, k a d v ↔ k' a d v) : Within m c u R k ↔ Within m c u R k' := by
  have : k = k' := by funext a d v; exact propext (h a d v)
  rw [this]
end

/-- `Then`, pushed through a method -/
macro "ways" "[" l:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [then_bind, then_ite, then_pure, then_raise, low_iff', self_iff, set_iff, sub_bind, sub_pure, sub_raise, sub_ite, within_iff, Ret, Err, $l,*])
macro "go" : tactic => `(tactic| repeat' first
  | exact Iff.rfl
  | refine sub_congr fun _ _ => ?_
  | refine within_congr fun _ _ _ => ?_
  | refine then_congr fun _ _ => ?_
  | refine tries_congr (fun _ _ => ?_) (fun _ _ => ?_)
  | refine ite_iff ?_ ?_)

/-! ### Numbers in bytes -/

/-- `n` in `k` bytes, the lowest first -/
def le : Nat → Nat → B
  | 0, _ => []
  | k + 1, n => n % 256 :: le k (n / 256)
/-- The number of bytes that are given lowest first -/
def unle : B → Nat
  | [] => 0
  | b :: r => b + 256 * unle r
theorem le_length : ∀ k n, (le k n).length = k
  | 0, _ => rfl
  | k + 1, n => by rw [le, List.length_cons, le_length]
theorem unle_le : ∀ k n, n < 256 ^ k → unle (le k n) = n
  | 0, n, h => by simp at h; subst h; rfl
  | k + 1, n, h => by
    rw [le, unle, unle_le k _ (by rw [Nat.div_lt_iff_lt_mul (by decide)]; rwa [Nat.pow_succ] at h)]; omega
/-- `d[i:i+k]` as a number, the lowest byte first, as `struct` reads it -/
def num (d : B) (i k : Nat) : Nat := unle ((d.drop i).take k)
end PyLean.TextLibs.Wv
