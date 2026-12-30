import PyLean.Core
import PyLean.Binary64.Model

/-!
Python/bltinmodule.c, CPython 3.15.2: what the models of this directory share.

An object is an element of a type `O` about which nothing is known; whatever a function asks an object for is a step of the outside
(`World`), which gets the arguments and the state, and gives an answer or an exception and a new state. The state is of any type, so it can
hold a log of all calls. A function that loops is a program with a bound for its turns (`L`); more turns do not change what it gives, and
`Gives p s y` says that it ends with `y` under some bound.
-/

namespace PyLean.CoreLibs.Blt

open PyLean.Binary64 (F64)

/-- An exception: one that the function makes itself, by class and text, or an object that the outside raised. -/
inductive Exc (E : Type) | new (cls msg : String) | out (e : E)
  deriving DecidableEq
abbrev Res (E S α : Type) := Except (Exc E) α × S
instance {F α : Type} [DecidableEq F] [DecidableEq α] : DecidableEq (Except F α)
  | .ok a, .ok b => if h : a = b then .isTrue (h ▸ rfl) else .isFalse fun e => h (Except.ok.inj e)
  | .error a, .error b => if h : a = b then .isTrue (h ▸ rfl) else .isFalse fun e => h (Except.error.inj e)
  | .ok _, .error _ => .isFalse nofun
  | .error _, .ok _ => .isFalse nofun
/-- `%.200s` of a type's name: as many whole characters as fit in n bytes of UTF-8 -/
def cutUtf8 : Nat → List Char → List Char
  | _, [] => []
  | n, c :: cs => if c.utf8Size ≤ n then c :: cutUtf8 (n - c.utf8Size) cs else []
def cut200 (s : String) : String := String.ofList (cutUtf8 200 s.toList)
/-- One step of the outside -/
abbrev Op (E S α : Type) := S → Except E α × S

structure L (E S α : Type) where
  run : Nat → S → Option (Res E S α)
  mono : ∀ {n m s y}, n ≤ m → run n s = some y → run m s = some y

variable {O E S α β γ σ : Type}

def Gives (p : L E S α) (s : S) (y : Res E S α) : Prop := ∃ n, p.run n s = some y
theorem gives_one {p : L E S α} {s y z} (h : Gives p s y) (g : Gives p s z) : y = z := by
  obtain ⟨n, h⟩ := h; obtain ⟨m, g⟩ := g
  exact Option.some.inj ((p.mono (Nat.le_max_left n m) h).symm.trans (p.mono (Nat.le_max_right n m) g))

def bindR (r : Option (Res E S α)) (k : α → S → Option (Res E S β)) : Option (Res E S β) :=
  match r with | none => none | some (.ok a, s) => k a s | some (.error e, s) => some (.error e, s)
instance : Monad (L E S) where
  pure a := ⟨fun _ s => some (.ok a, s), fun _ h => h⟩
  bind m k := ⟨fun n s => bindR (m.run n s) fun a s => (k a).run n s, by
    intro n n' s y l h
    rcases hm : m.run n s with _ | ⟨e | a, s'⟩ <;> simp only [hm, bindR] at h
    · cases h
    · simp only [m.mono l hm, bindR]; exact h
    · simp only [m.mono l hm, bindR]; exact (k a).mono l h⟩
/-- An exception that the function makes -/
def fail (cls msg : String) : L E S α := ⟨fun _ s => some (.error (.new cls msg), s), fun _ h => h⟩
def throwX (e : Exc E) : L E S α := ⟨fun _ s => some (.error e, s), fun _ h => h⟩
def up (r : Except E α × S) : Res E S α := match r with | (.ok a, s) => (.ok a, s) | (.error e, s) => (.error (.out e), s)
/-- A step of the outside whose exception ends the function -/
def op (f : Op E S α) : L E S α := ⟨fun _ s => some (up (f s)), fun _ h => h⟩
/-- A step of the outside whose exception the function looks at -/
def try_ (f : Op E S α) : L E S (Except E α) := ⟨fun _ s => some (.ok (f s).1, (f s).2), fun _ h => h⟩

/-- `for (;;)`: a turn gives the state of the next one (`.inl`) or the end of the loop (`.inr`). -/
def loopR (step : σ → L E S (σ ⊕ α)) : Nat → σ → S → Option (Res E S α)
  | 0, _, _ => none
  | n + 1, a, s => bindR ((step a).run n s) fun r s => match r with | .inl b => loopR step n b s | .inr v => some (.ok v, s)
theorem loopR_mono (step : σ → L E S (σ ⊕ α)) : ∀ {n m a s y}, n ≤ m → loopR step n a s = some y → loopR step m a s = some y
  | 0, _, _, _, _, _, h => by cases h
  | n + 1, 0, _, _, _, l, _ => by cases l
  | n + 1, m + 1, a, s, y, l, h => by
    have l' := Nat.le_of_succ_le_succ l
    unfold loopR at h ⊢
    rcases hm : (step a).run n s with _ | ⟨e | (b | v), s'⟩ <;> simp only [hm, bindR] at h
    · cases h
    · simp only [(step a).mono l' hm, bindR]; exact h
    · simp only [(step a).mono l' hm, bindR]; exact loopR_mono step l' h
    · simp only [(step a).mono l' hm, bindR]; exact h
def loop (step : σ → L E S (σ ⊕ α)) (a : σ) : L E S α := ⟨fun n s => loopR step n a s, loopR_mono step⟩

/-! ### What the laws say it with -/
/-- r is what a step of the outside gives: its exception goes on as it is, else K holds of the answer and the state behind it; y is the result of the whole. -/
def Ask (r : Except E α × S) (y : Res E S β) (K : α → S → Prop) : Prop := match r with | (.error e, s) => y = (.error (.out e), s) | (.ok a, s) => K a s
/-- The same for the result of a part of the function -/
def On (r : Res E S α) (y : Res E S β) (K : α → S → Prop) : Prop := match r with | (.error e, s) => y = (.error e, s) | (.ok a, s) => K a s
/-- A part of the function that A tells the result of, and what comes behind it -/
def Behind (A : Res E S α → Prop) (y : Res E S β) (K : α → S → Prop) : Prop := ∃ r, A r ∧ On r y K
/-- At says of one turn what it gives: an exception, the end with an answer, or the next turn. -/
inductive Runs (At : σ → S → Res E S (σ ⊕ α) → Prop) : σ → S → Res E S α → Prop
  | fails {a s e s'} : At a s (.error e, s') → Runs At a s (.error e, s')
  | ends {a s r s'} : At a s (.ok (.inr r), s') → Runs At a s (.ok r, s')
  | goes {a s b s' y} : At a s (.ok (.inl b), s') → Runs At b s' y → Runs At a s y

theorem gives_pure {a : α} {s : S} {y : Res E S α} : y = (.ok a, s) ↔ Gives (pure a) s y := ⟨fun h => ⟨0, by rw [h]; rfl⟩, fun ⟨_, h⟩ => (Option.some.inj h).symm⟩
theorem gives_fail {c m} {s : S} {y : Res E S α} : y = (.error (.new c m), s) ↔ Gives (fail c m) s y := ⟨fun h => ⟨0, by rw [h]; rfl⟩, fun ⟨_, h⟩ => (Option.some.inj h).symm⟩
theorem gives_throw {e} {s : S} {y : Res E S α} : y = (.error e, s) ↔ Gives (throwX e) s y := ⟨fun h => ⟨0, by rw [h]; rfl⟩, fun ⟨_, h⟩ => (Option.some.inj h).symm⟩
theorem gives_bind {m : L E S α} {k : α → L E S β} {s y} : Gives (m >>= k) s y ↔ Behind (Gives m s) y fun a s => Gives (k a) s y := by
  constructor
  · rintro ⟨n, h⟩
    have h : bindR (m.run n s) (fun a s => (k a).run n s) = some y := h
    rcases hm : m.run n s with _ | ⟨e | a, s'⟩ <;> simp only [hm, bindR] at h
    · cases h
    · exact ⟨_, ⟨n, hm⟩, (Option.some.inj h).symm⟩
    · exact ⟨_, ⟨n, hm⟩, ⟨n, h⟩⟩
  · rintro ⟨⟨e | a, s'⟩, ⟨n, hm⟩, h⟩
    · exact ⟨n, show bindR _ _ = _ by rw [hm]; exact congrArg some h.symm⟩
    · obtain ⟨m', h⟩ := h
      refine ⟨max n m', show bindR _ _ = _ from ?_⟩
      rw [m.mono (Nat.le_max_left n m') hm]; exact (k a).mono (Nat.le_max_right n m') h
theorem behind_iff {A : Res E S α → Prop} {m : L E S α} {k : α → L E S β} {K : α → S → Prop} {s y} (h1 : ∀ r, A r ↔ Gives m s r) (h2 : ∀ a s, K a s ↔ Gives (k a) s y) : Behind A y K ↔ Gives (m >>= k) s y := by
  rw [gives_bind]; refine exists_congr fun r => and_congr (h1 r) ?_
  rcases r with ⟨_ | a, s⟩
  · exact Iff.rfl
  · exact h2 a s
theorem gives_of_run {m : L E S α} {k : α → L E S β} {s y r} (h : ∀ n, m.run n s = some r) : Gives (m >>= k) s y ↔ On r y fun a s => Gives (k a) s y := by
  rw [gives_bind]; constructor
  · rintro ⟨r', ⟨n, g⟩, q⟩; rw [h n] at g; cases g; exact q
  · exact fun q => ⟨r, ⟨0, h 0⟩, q⟩
theorem pure_bind_iff {a : α} {k : α → L E S β} {s y} : Gives (pure a >>= k) s y ↔ Gives (k a) s y := gives_of_run (r := (.ok a, s)) fun _ => rfl
theorem ask_iff {f : Op E S α} {k : α → L E S β} {K : α → S → Prop} {s y} (h : ∀ a s, K a s ↔ Gives (k a) s y) : Ask (f s) y K ↔ Gives (op f >>= k) s y := by
  rw [gives_of_run (r := up (f s)) fun _ => rfl]
  rcases f s with ⟨_ | a, s⟩
  · exact Iff.rfl
  · exact h a s
/-- A last step of the outside, whose answer is that of the function -/
theorem ask_last {f : Op E S α} {s y} : Ask (f s) y (fun a s => y = (.ok a, s)) ↔ Gives (op f) s y := by
  constructor
  · intro h; refine ⟨0, congrArg some ?_⟩; rcases hf : f s with ⟨_ | _, _⟩ <;> rw [hf] at h <;> exact h.symm
  · rintro ⟨_, h⟩; have h := Option.some.inj h; rcases hf : f s with ⟨_ | _, _⟩ <;> rw [hf] at h <;> exact h.symm
theorem fail_bind {c m} {k : α → L E S β} {s : S} {y} : y = (.error (.new c m), s) ↔ Gives (fail c m >>= k) s y := (gives_of_run (r := (.error (.new c m), s)) fun _ => rfl).symm
/-- The step whose exception is looked at -/
def Try (r : Except E α × S) (Kx : E → S → Prop) (K : α → S → Prop) : Prop := match r with | (.error e, s) => Kx e s | (.ok a, s) => K a s
theorem try_iff {f : Op E S α} {k : Except E α → L E S β} {Kx : E → S → Prop} {K : α → S → Prop} {s y} (h1 : ∀ e s, Kx e s ↔ Gives (k (.error e)) s y) (h2 : ∀ a s, K a s ↔ Gives (k (.ok a)) s y) : Try (f s) Kx K ↔ Gives (try_ f >>= k) s y := by
  rw [gives_of_run (r := (.ok (f s).1, (f s).2)) fun _ => rfl]
  rcases f s with ⟨e | a, s⟩
  · exact h1 e s
  · exact h2 a s
theorem if_iff {c : Prop} [Decidable c] {p q : L E S α} {A B : Prop} {s y} (h1 : A ↔ Gives p s y) (h2 : B ↔ Gives q s y) : ((c → A) ∧ (¬c → B)) ↔ Gives (if c then p else q) s y := by
  by_cases h : c
  · rw [ite_eq_left h]; exact ⟨fun l => h1.1 (l.1 h), fun l => ⟨fun _ => h1.2 l, fun k => absurd h k⟩⟩
  · rw [ite_eq_right h]; exact ⟨fun l => h2.1 (l.2 h), fun l => ⟨fun k => absurd k h, fun _ => h2.2 l⟩⟩
/-- An optional answer: `none` is NULL without an exception, or an argument that is left out. -/
def Opt (v : Option α) (K0 : Prop) (K1 : α → Prop) : Prop := (v = none → K0) ∧ ∀ a, v = some a → K1 a
theorem opt_iff {v : Option α} {p : L E S β} {q : α → L E S β} {K0 : Prop} {K1 : α → Prop} {s y} (h1 : K0 ↔ Gives p s y) (h2 : ∀ a, K1 a ↔ Gives (q a) s y) : Opt v K0 K1 ↔ Gives (match v with | none => p | some a => q a) s y := by
  cases v with
  | none => exact ⟨fun l => h1.1 (l.1 rfl), fun l => ⟨fun _ => h1.2 l, nofun⟩⟩
  | some a => exact ⟨fun l => (h2 a).1 (l.2 a rfl), fun l => ⟨nofun, fun _ e => by cases e; exact (h2 a).2 l⟩⟩
theorem loop_iff {At : σ → S → Res E S (σ ⊕ α) → Prop} {step : σ → L E S (σ ⊕ α)} (h : ∀ a s x, At a s x ↔ Gives (step a) s x) {a s y} : Runs At a s y ↔ Gives (loop step a) s y := by
  constructor
  · intro r; induction r with
    | fails q => obtain ⟨n, q⟩ := (h _ _ _).1 q; exact ⟨n + 1, show loopR _ _ _ _ = _ by unfold loopR; rw [q]; rfl⟩
    | ends q => obtain ⟨n, q⟩ := (h _ _ _).1 q; exact ⟨n + 1, show loopR _ _ _ _ = _ by unfold loopR; rw [q]; rfl⟩
    | @goes a s b s' y q _ ih =>
      obtain ⟨n, q⟩ := (h _ _ _).1 q; obtain ⟨m, ih⟩ := ih
      refine ⟨max n m + 1, show loopR _ _ _ _ = _ from ?_⟩
      unfold loopR; rw [(step a).mono (Nat.le_max_left n m) q]; exact loopR_mono step (Nat.le_max_right n m) ih
  · rintro ⟨n, q0⟩; have q : loopR step n a s = some y := q0; clear q0
    induction n generalizing a s with
    | zero => cases q
    | succ n ih =>
      unfold loopR at q
      rcases hm : (step a).run n s with _ | ⟨e | (b | v), s'⟩ <;> simp only [hm, bindR] at q
      · cases q
      · cases q; exact .fails ((h _ _ _).2 ⟨n, hm⟩)
      · exact .goes ((h _ _ _).2 ⟨n, hm⟩) (ih q)
      · cases q; exact .ends ((h _ _ _).2 ⟨n, hm⟩)

/-! ### Wrong functions -/
/-- p and q end with two results. -/
def differ [DecidableEq E] [DecidableEq S] [DecidableEq α] (p q : L E S α) (n : Nat) (s : S) : Bool :=
  match p.run n s, q.run n s with | some y, some z => decide (y ≠ z) | _, _ => false
theorem no_law [DecidableEq E] [DecidableEq S] [DecidableEq α] {A : Res E S α → Prop} {p q : L E S α} {s} (h : ∀ y, A y ↔ Gives p s y) (n : Nat) (d : differ q p n s = true) : ¬∀ y, A y ↔ Gives q s y := by
  intro l; unfold differ at d
  cases hq : q.run n s with
  | none => rw [hq] at d; cases d
  | some y => cases hp : p.run n s with
    | none => rw [hq, hp] at d; cases d
    | some z =>
      rw [hq, hp] at d; exact of_decide_eq_true d (gives_one ((h y).1 ((l y).2 ⟨n, hq⟩)) ⟨n, hp⟩)

/-- One step of a proof that a law tells what its function gives -/
macro "bl1" : tactic => `(tactic| first
  | with_reducible exact Iff.rfl
  | with_reducible exact gives_pure
  | with_reducible exact gives_fail
  | with_reducible exact gives_throw
  | with_reducible exact fail_bind
  | with_reducible exact ask_last
  | with_reducible refine ask_iff fun _ _ => ?_
  | with_reducible refine try_iff (fun _ _ => ?_) fun _ _ => ?_
  | with_reducible refine if_iff ?_ ?_
  | with_reducible refine opt_iff ?_ fun _ => ?_
  | with_reducible refine loop_iff fun _ _ _ => ?_
  | dsimp only
  | refine opt_iff ?_ fun _ => ?_
  | exact Iff.rfl)
macro "bl" : tactic => `(tactic| repeat' bl1)
end PyLean.CoreLibs.Blt
