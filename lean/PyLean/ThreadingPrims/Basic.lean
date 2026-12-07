import PyLean.ThreadingPrims.Model

/-!
Proof tools: `Guar R m` says every run of `m` relates its start and end worlds by `R`. For a
preorder `R` it is closed under the monad's combinators, so a function's guarantee follows from
its primitives' (`guar` tactic).
-/

namespace PyLean.ThreadingPrims

structure Guar (R : World → World → Prop) {α} (m : M α) : Prop where
  run : ∀ w, R w (m w).1

structure Pre (R : World → World → Prop) : Prop where
  refl : ∀ w, R w w
  trans : ∀ {a b c}, R a b → R b c → R a c

theorem tryCatch_run {α} (m : M α) (h : Exc → M α) (w : World) :
    (tryCatch m h : M α) w = match m w with
      | (w', .ok a) => (w', .ok a)
      | (w', .error e) => h e w' := rfl

section
variable {R : World → World → Prop}

theorem Guar.pure (hR : Pre R) {α} (a : α) : Guar R (pure a : M α) := ⟨fun w => hR.refl w⟩

theorem Guar.throw (hR : Pre R) {α} (e : Exc) : Guar R (throw e : M α) := ⟨fun w => hR.refl w⟩

theorem Guar.bind (hR : Pre R) {α β} {m : M α} {k : α → M β} (h1 : Guar R m)
    (h2 : ∀ a, Guar R (k a)) : Guar R (m >>= k) := by
  constructor; intro w
  have h := h1.run w
  rw [M.bind_run]
  rcases e : m w with ⟨w', r⟩
  rw [e] at h
  cases r with
  | ok a => exact hR.trans h ((h2 a).run w')
  | error e => exact h

theorem Guar.tryCatch (hR : Pre R) {α} {m : M α} {h : Exc → M α} (h1 : Guar R m)
    (h2 : ∀ e, Guar R (h e)) : Guar R (tryCatch m h) := by
  constructor; intro w
  have hm := h1.run w
  rw [tryCatch_run]
  rcases e : m w with ⟨w', r⟩
  rw [e] at hm
  cases r with
  | ok a => exact hm
  | error x => exact hR.trans hm ((h2 x).run w')

theorem Guar.ite {α} {c : Prop} [Decidable c] {a b : M α} (ha : Guar R a) (hb : Guar R b) :
    Guar R (if c then a else b) := by
  by_cases h : c <;> simp [h, ha, hb]

theorem Guar.read (hR : Pre R) {α} (f : World → α) : Guar R (read f) := ⟨fun w => hR.refl w⟩

theorem Guar.rethrow (hR : Pre R) {α} (r : Except Exc α) : Guar R (rethrow r) := by
  cases r
  · exact Guar.throw hR _
  · exact Guar.pure hR _

theorem Guar.seg {m : M Res} (h : Guar R m) : Guar R (seg m) := by
  constructor; intro w
  have hm := h.run w
  unfold PyLean.ThreadingPrims.seg
  rcases e : m w with ⟨w', r⟩
  rw [e] at hm
  cases r <;> exact hm

theorem Guar.barFinally (hR : Pre R) {b : Nat} {body : M Res} (h : Guar R body)
    (hfin : Guar R (do
      let x ← getB b
      setB b { x with count := x.count - 1 }
      barExit b : M Unit)) :
    Guar R (barFinally b body) := by
  constructor; intro w
  have hb := h.run w
  unfold PyLean.ThreadingPrims.barFinally
  rcases e : body w with ⟨w1, r⟩
  rw [e] at hb
  rcases r with e' | (⟨p, k⟩ | r' | _)
  · simp only
    rcases e2 : (do
      let x ← getB b
      setB b { x with count := x.count - 1 }
      barExit b : M Unit) w1 with ⟨w2, r2⟩
    have := hfin.run w1; rw [e2] at this
    cases r2 <;> exact hR.trans hb this
  · exact hb
  · simp only
    rcases e2 : (do
      let x ← getB b
      setB b { x with count := x.count - 1 }
      barExit b : M Unit) w1 with ⟨w2, r2⟩
    have := hfin.run w1; rw [e2] at this
    cases r2 <;> exact hR.trans hb this
  · simp only
    rcases e2 : (do
      let x ← getB b
      setB b { x with count := x.count - 1 }
      barExit b : M Unit) w1 with ⟨w2, r2⟩
    have := hfin.run w1; rw [e2] at this
    cases r2 <;> exact hR.trans hb this

end

/-! ### Worlds whose `sems` are unchanged -/

def SameS (w w' : World) : Prop := w'.sems = w.sems

theorem SameS.pre : Pre SameS := ⟨fun _ => rfl, fun h1 h2 => h2.trans h1⟩

theorem sameS_setL (l : Nat) (x : LockSt) : Guar SameS (setL l x) := ⟨fun _ => rfl⟩
theorem sameS_setC (c : Nat) (x : CondSt) : Guar SameS (setC c x) := ⟨fun _ => rfl⟩
theorem sameS_setE (e : Nat) (x : EvSt) : Guar SameS (setE e x) := ⟨fun _ => rfl⟩
theorem sameS_setB (b : Nat) (x : BarSt) : Guar SameS (setB b x) := ⟨fun _ => rfl⟩
theorem sameS_alloc : Guar SameS allocLock := ⟨fun _ => rfl⟩
theorem sameS_getL (l : Nat) : Guar SameS (getL l) := ⟨fun _ => rfl⟩
theorem sameS_getC (c : Nat) : Guar SameS (getC c) := ⟨fun _ => rfl⟩
theorem sameS_getS (s : Nat) : Guar SameS (getS s) := ⟨fun _ => rfl⟩
theorem sameS_getE (e : Nat) : Guar SameS (getE e) := ⟨fun _ => rfl⟩
theorem sameS_getB (b : Nat) : Guar SameS (getB b) := ⟨fun _ => rfl⟩
theorem sameS_readCur : Guar SameS (read (·.cur)) := ⟨fun _ => rfl⟩

/-- Decompose a `Guar` goal along the program's structure. -/
macro "guar_step" hR:term : tactic => `(tactic| first
  | (intro)
  | with_reducible exact Guar.pure $hR _
  | with_reducible exact Guar.throw $hR _
  | with_reducible exact Guar.read $hR _
  | with_reducible exact Guar.rethrow $hR _
  | with_reducible apply Guar.bind $hR
  | with_reducible apply Guar.tryCatch $hR
  | with_reducible apply Guar.ite
  | with_reducible apply Guar.seg
  | split
  | dsimp only)

end PyLean.ThreadingPrims
