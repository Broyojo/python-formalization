import PyLean.TextLibs.Mq.Entries

/-! Functions that may run for ever: a function of the kind `L` has a bound for the number of turns of its loops, and more turns do not change what it gives. `Gives p w s y` says that p ends with y under some bound. The laws of Lib/concurrent/futures/process.py and Lib/multiprocessing/connection.py are said with it: a law is a relation on the result y that holds of y exactly when the function gives y; when the function does not end, it holds of no y. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

structure L (α : Type) where
  run : Nat → World → S → Option (R α)
  mono : ∀ {n m w s y}, n ≤ m → run n w s = some y → run m w s = some y
def lift {α : Type} (m : M α) : L α := ⟨fun _ w s => some (m w s), fun _ h => h⟩
def andThen {α β : Type} (r : Option (R α)) (k : α → S → Option (R β)) : Option (R β) := match r with | none => none | some (.ok a, s) => k a s | some (.error e, s) => some (.error e, s)
theorem andThen_mono {α β : Type} {r r' : Option (R α)} {k k' : α → S → Option (R β)} {y} (h : ∀ x, r = some x → r' = some x) (g : ∀ a s x, k a s = some x → k' a s = some x) : andThen r k = some y → andThen r' k' = some y := by
  rcases r with _ | ⟨e | a, s⟩
  · intro q; cases q
  · intro q; rw [h _ rfl]; exact q
  · intro q; rw [h _ rfl]; exact g _ _ _ q
instance : Monad L where
  pure a := lift (pure a)
  bind m k := ⟨fun n w s => andThen (m.run n w s) fun a s => (k a).run n w s, fun l => andThen_mono (fun _ => m.mono l) fun a _ _ => (k a).mono l⟩
/-- p ends with y. -/
def Gives {α : Type} (p : L α) (w : World) (s : S) (y : R α) : Prop := ∃ n, p.run n w s = some y
theorem gives_one {α : Type} {p : L α} {w s y z} (h : Gives p w s y) (g : Gives p w s z) : y = z := by
  obtain ⟨n, h⟩ := h; obtain ⟨m, g⟩ := g
  exact Option.some.inj ((p.mono (Nat.le_max_left n m) h).symm.trans (p.mono (Nat.le_max_right n m) g))
theorem gives_lift {α : Type} {m : M α} {w s y} : y = m w s ↔ Gives (lift m) w s y := ⟨fun h => ⟨0, congrArg some h.symm⟩, fun ⟨_, h⟩ => (Option.some.inj h).symm⟩
theorem gives_pure {α : Type} {a : α} {w s y} : y = (.ok a, s) ↔ Gives (pure a : L α) w s y := gives_lift (m := fun _ s => (.ok a, s))
theorem gives_raise {α : Type} {e : X} {w s} {y : R α} : y = (.error e, s) ↔ Gives (lift (raise e : M α)) w s y := gives_lift (m := raise e)
/-- What follows the outcome r of a first part -/
def Next {α β : Type} (r : R α) (k : α → L β) (w : World) (y : R β) : Prop := match r with | (.ok a, s) => Gives (k a) w s y | (.error e, s) => y = (.error e, s)
theorem gives_bind {α β : Type} {m : L α} {k : α → L β} {w s y} : Gives (m >>= k) w s y ↔ ∃ r, Gives m w s r ∧ Next r k w y := by
  constructor
  · rintro ⟨n, h⟩
    replace h : andThen (m.run n w s) (fun a s => (k a).run n w s) = some y := h
    rcases e : m.run n w s with _ | ⟨x | a, t⟩ <;> rw [e] at h
    · cases h
    · exact ⟨_, ⟨n, e⟩, (Option.some.inj h).symm⟩
    · exact ⟨_, ⟨n, e⟩, n, h⟩
  · rintro ⟨⟨x | a, t⟩, ⟨n, e⟩, g⟩
    · exact ⟨n, by show andThen (m.run n w s) _ = _; rw [e]; exact congrArg some g.symm⟩
    · obtain ⟨l, g⟩ := g
      refine ⟨max n l, ?_⟩; show andThen (m.run (max n l) w s) _ = _
      rw [m.mono (Nat.le_max_left n l) e]; exact (k a).mono (Nat.le_max_right n l) g
theorem next_iff {α β : Type} {r : R α} {k : α → L β} {w y} {K : α → S → Prop} (h : ∀ v s, K v s ↔ Gives (k v) w s y) : On r y K ↔ Next r k w y := by
  rcases r with ⟨e | a, s⟩
  · exact ⟨fun l => l.1 e s rfl, fun l => ⟨fun _ _ q => (by cases q; exact l), fun _ _ q => by cases q⟩⟩
  · exact ⟨fun l => (h a s).1 (l.2 a s rfl), fun l => ⟨fun _ _ q => (by cases q), fun _ _ q => by cases q; exact (h a s).2 l⟩⟩
/-- A step whose law is known for functions that end is a step here. -/
theorem step_iff {α β : Type} {m : M α} {P : Prop} {K : α → S → Prop} {k : α → L β} {w s y} (hm : ∀ k' : α → S → R β, (∀ v s, K v s ↔ y = k' v s) → (P ↔ y = Then (m w s) k')) (h : ∀ v s, K v s ↔ Gives (k v) w s y) : P ↔ Gives (lift m >>= k) w s y := by
  classical
  obtain ⟨z, hz⟩ : ∃ z : R β, y ≠ z := by
    by_cases q : y.1 = .error ⟨[], []⟩
    · exact ⟨(.error ⟨[[]], []⟩, y.2), fun e => by rw [e] at q; cases q⟩
    · exact ⟨(.error ⟨[], []⟩, y.2), fun e => q (by rw [e])⟩
  have e := hm (fun v s => if Gives (k v) w s y then y else z) fun v s => by rw [h]; by_cases g : Gives (k v) w s y <;> simp [g, hz]
  rw [e, gives_bind]
  have o : ∀ r, Gives (lift m) w s r ↔ r = m w s := fun r => gives_lift.symm
  simp only [o, exists_eq_left]
  rcases m w s with ⟨x | a, t⟩
  · exact Iff.rfl
  · show (y = if Gives (k a) w t y then y else z) ↔ Gives (k a) w t y
    by_cases g : Gives (k a) w t y <;> simp [g, hz]
/-- The same when nothing follows the step -/
theorem last_iff {α : Type} {m : M α} {P : Prop} {w s y} (hm : P ↔ y = Then (m w s) fun v s => (.ok v, s)) : P ↔ Gives (lift m) w s y := by rw [hm, then_pure]; exact gives_lift
theorem gives_if {α : Type} {c : Prop} [Decidable c] {a b : L α} {A B : Prop} {w s y} (h : A ↔ Gives a w s y) (g : B ↔ Gives b w s y) : ((c → A) ∧ (¬c → B)) ↔ Gives (if c then a else b) w s y := by
  by_cases q : c
  · rw [if_pos q, ← h]; exact ⟨fun l => l.1 q, fun l => ⟨fun _ => l, fun n => absurd q n⟩⟩
  · rw [if_neg q, ← g]; exact ⟨fun l => l.2 q, fun l => ⟨fun n => absurd n q, fun _ => l⟩⟩

/-! ### A part that has a law of its own, try, with and finally around parts that may not end -/
/-- A says which outcomes the part has; behind an answer K holds, and an exception goes on. -/
def Behind {α β : Type} (A : R α → Prop) (y : R β) (K : α → S → Prop) : Prop := ∃ r, A r ∧ On r y K
theorem behind_iff {α β : Type} {A : R α → Prop} {m : L α} {k : α → L β} {w s y K} (hA : ∀ r, A r ↔ Gives m w s r) (h : ∀ v s, K v s ↔ Gives (k v) w s y) : Behind A y K ↔ Gives (m >>= k) w s y := by
  unfold Behind; rw [gives_bind]; simp only [hA, next_iff h]
def tryL {α : Type} (m : L α) (c : List String) : L (X ⊕ α) := ⟨fun n w s => (m.run n w s).map fun r => match r with | (.ok a, s) => (.ok (.inr a), s) | (.error e, s) => if c.any e.is = true then (.ok (.inl e), s) else (.error e, s), fun l h => by
  obtain ⟨r, g, e⟩ := Option.map_eq_some_iff.1 h; exact Option.map_eq_some_iff.2 ⟨r, m.mono l g, e⟩⟩
/-- H holds for an exception of one of the classes c, K for an answer; another exception goes on. -/
def Caught {α β : Type} (A : R α → Prop) (c : List String) (y : R β) (H : X → S → Prop) (K : α → S → Prop) : Prop := ∃ r, A r ∧ Or r c y H K
theorem caught_iff {α β : Type} {A : R α → Prop} {m : L α} {c} {k : X ⊕ α → L β} {w s y H K} (hA : ∀ r, A r ↔ Gives m w s r) (g : ∀ e s, H e s ↔ Gives (k (.inl e)) w s y) (h : ∀ v s, K v s ↔ Gives (k (.inr v)) w s y) : Caught A c y H K ↔ Gives (tryL m c >>= k) w s y := by
  rw [gives_bind]; unfold Caught; simp only [hA]
  have one : ∀ r : R α, Or r c y H K ↔ Next (match r with | (.ok a, s) => (.ok (.inr a), s) | (.error e, s) => if c.any e.is = true then (.ok (.inl e), s) else (.error e, s)) k w y := by
    rintro ⟨e | a, t⟩
    · dsimp only; by_cases q : c.any e.is = true
      · rw [if_pos q]; exact ⟨fun l => (g e t).1 ((l.1 e t rfl).1 q), fun l => ⟨fun _ _ x => (by cases x; exact ⟨fun _ => (g e t).2 l, fun x => by rw [q] at x; cases x⟩), fun _ _ x => by cases x⟩⟩
      · rw [if_neg q]; exact ⟨fun l => (l.1 e t rfl).2 (by simpa using q), fun l => ⟨fun _ _ x => (by cases x; exact ⟨fun x => absurd x q, fun _ => l⟩), fun _ _ x => by cases x⟩⟩
    · exact ⟨fun l => (h a t).1 (l.2 a t rfl), fun l => ⟨fun _ _ x => (by cases x), fun _ _ x => by cases x; exact (h a t).2 l⟩⟩
  constructor
  · rintro ⟨r, ⟨n, e⟩, o⟩; exact ⟨_, ⟨n, by show Option.map _ (m.run n w s) = _; rw [e]; rfl⟩, (one r).1 o⟩
  · rintro ⟨r, ⟨n, e⟩, o⟩; obtain ⟨r', e', q⟩ := Option.map_eq_some_iff.1 (show Option.map _ (m.run n w s) = _ from e); subst q; exact ⟨r', ⟨n, e'⟩, (one r').2 o⟩
/-- `with f: ...`: a value that is no object is no context manager; what __exit__() gives is not looked at. -/
def withL {α : Type} (f : V) (m : L α) : L α := do
  if plain f = true then lift (raise (noWithX f)) else do
    let _ ← lift (call "with" [f])
    match ← tryL m ["BaseException"] with
    | .inl e => do let _ ← lift (call "with end" [f, excObj e]); lift (raise e)
    | .inr v => do let _ ← lift (call "with end" [f, .none]); return v
def WithL {α β : Type} (f : V) (A : S → R α → Prop) (w : World) (s : S) (y : R β) (K : α → S → Prop) : Prop := (plain f = true → y = (.error (builtinX "TypeError" [] (cs "'" ++ (kindName f ++ cs "' object does not support the context manager protocol (missed __exit__ method)"))), s)) ∧
  (¬plain f = true → On (w.ask "with" [f] s) y fun _ s => Caught (A s) ["BaseException"] y (fun e s => On (w.ask "with end" [f, excObj e] s) y fun _ s => y = (.error e, s)) fun v s => On (w.ask "with end" [f, .none] s) y fun _ s => K v s)
theorem bind_bind {α β γ : Type} (m : L α) (k : α → L β) (l : β → L γ) {w s y} : Gives ((m >>= k) >>= l) w s y ↔ Gives (m >>= fun a => k a >>= l) w s y := by
  simp only [gives_bind]; constructor
  · rintro ⟨r, ⟨q, h, g⟩, i⟩; refine ⟨q, h, ?_⟩; rcases q with ⟨e | a, t⟩
    · cases g; exact i
    · exact gives_bind.2 ⟨r, g, i⟩
  · rintro ⟨q, h, g⟩; rcases q with ⟨e | a, t⟩
    · exact ⟨_, ⟨_, h, rfl⟩, g⟩
    · obtain ⟨r, g, i⟩ := gives_bind.1 g; exact ⟨r, ⟨_, h, g⟩, i⟩
theorem raise_bind {α β : Type} {e : X} {k : α → L β} {w s y} : y = (.error e, s) ↔ Gives (lift (raise e : M α) >>= k) w s y := by
  rw [gives_bind]; exact ⟨fun h => ⟨_, gives_raise.1 rfl, h⟩, fun ⟨r, g, h⟩ => by rw [← gives_raise] at g; subst g; exact h⟩
theorem pure_bind' {α β : Type} {a : α} {k : α → L β} {w s y} : Gives (k a) w s y ↔ Gives ((pure a : L α) >>= k) w s y := by
  rw [gives_bind]; exact ⟨fun h => ⟨_, gives_pure.1 rfl, h⟩, fun ⟨r, g, h⟩ => by rw [← gives_pure] at g; subst g; exact h⟩
theorem gives_ite {α β : Type} {c : Prop} [Decidable c] {a b : L α} {k : α → L β} {w s y} : Gives ((if c then a else b) >>= k) w s y ↔ Gives (if c then a >>= k else b >>= k) w s y := by split <;> exact Iff.rfl
theorem withL_iff {α β : Type} {f : V} {A : S → R α → Prop} {m : L α} {k : α → L β} {w s y K} (hA : ∀ s r, A s r ↔ Gives m w s r) (h : ∀ v s, K v s ↔ Gives (k v) w s y) : WithL f A w s y K ↔ Gives (withL f m >>= k) w s y := by
  unfold WithL withL; rw [gives_ite]; refine gives_if raise_bind ?_
  rw [bind_bind]; refine step_iff (fun _ h => on_iff h) fun _ s => ?_
  rw [bind_bind]; refine caught_iff (hA _) (fun e s => ?_) fun v s => ?_
  · dsimp only; rw [bind_bind]; exact step_iff (fun _ h => on_iff h) fun _ _ => raise_bind
  · dsimp only; rw [bind_bind]; exact step_iff (fun _ h => on_iff h) fun _ _ => (h _ _).trans pure_bind'

/-! ### Loops -/
def loopR {σ α : Type} (step : σ → L (σ ⊕ α)) (n : Nat) : Nat → σ → World → S → Option (R α)
  | 0, _, _, _ => none
  | c + 1, a, w, s => match (step a).run n w s with
    | none => none
    | some (.error e, s) => some (.error e, s)
    | some (.ok (.inr r), s) => some (.ok r, s)
    | some (.ok (.inl b), s) => loopR step n c b w s
theorem loopR_mono {σ α : Type} {step : σ → L (σ ⊕ α)} {n m w} (l : n ≤ m) {y} : ∀ {c d a s}, c ≤ d → loopR step n c a w s = some y → loopR step m d a w s = some y
  | 0, _, _, _, _, h => by cases h
  | c + 1, 0, _, _, h, _ => by omega
  | c + 1, d + 1, a, s, g, h => by
    unfold loopR at h ⊢
    rcases e : (step a).run n w s with _ | ⟨x | b | r, t⟩ <;> rw [e] at h
    · cases h
    · rw [(step a).mono l e]; exact h
    · rw [(step a).mono l e]; exact loopR_mono l (by omega) h
    · rw [(step a).mono l e]; exact h
/-- step gives the next turn or the end. -/
def loop {σ α : Type} (step : σ → L (σ ⊕ α)) (a : σ) : L α := ⟨fun n w s => loopR step n n a w s, fun l h => loopR_mono l l h⟩
theorem gives_loop {σ α : Type} {At : σ → S → R (σ ⊕ α) → Prop} {step : σ → L (σ ⊕ α)} {w} (h : ∀ a s x, At a s x ↔ Gives (step a) w s x) {a s y} : Runs At a s y ↔ Gives (loop step a) w s y := by
  have k : ∀ {c n m d a s} {y : R α}, c ≤ m → n ≤ m → c ≤ d → loopR step n c a w s = some y → loopR step m d a w s = some y := fun _ l i j => loopR_mono l i j
  constructor
  · intro r
    suffices ∃ n c, loopR step n c a w s = some y by obtain ⟨n, c, e⟩ := this; exact ⟨max n c, loopR_mono (Nat.le_max_left ..) (Nat.le_max_right ..) e⟩
    induction r with
    | fails q => obtain ⟨n, q⟩ := (h _ _ _).1 q; exact ⟨n, 1, by unfold loopR; rw [q]⟩
    | ends q => obtain ⟨n, q⟩ := (h _ _ _).1 q; exact ⟨n, 1, by unfold loopR; rw [q]⟩
    | goes q _ ih =>
      obtain ⟨n, q⟩ := (h _ _ _).1 q; obtain ⟨m, c, e⟩ := ih
      exact ⟨max n m, c + 1, by unfold loopR; rw [(step _).mono (Nat.le_max_left n m) q]; exact loopR_mono (Nat.le_max_right ..) (Nat.le_refl _) e⟩
  · rintro ⟨n, e⟩
    have e : loopR step n n a w s = some y := e
    generalize hc : loopR step n n a w s = z at e
    clear k
    suffices ∀ c a s, loopR step n c a w s = some y → Runs At a s y from this n a s (hc.trans e)
    intro c; induction c with
    | zero => intro a s q; cases q
    | succ c ih =>
      intro a s q; unfold loopR at q
      rcases g : (step a).run n w s with _ | ⟨x | b | r, t⟩ <;> rw [g] at q
      · cases q
      · cases q; exact .fails ((h _ _ _).2 ⟨n, g⟩)
      · exact .goes ((h _ _ _).2 ⟨n, g⟩) (ih _ _ q)
      · cases q; exact .ends ((h _ _ _).2 ⟨n, g⟩)

/-! ### `for x in v:`, one member at a time -/
/-- The members of a tuple, list, dict, text or bytes that are still to come, or an iterator of the outside -/
abbrev Src := List V ⊕ V
/-- `iter(v)`; the iterator of an object is an object. -/
def srcM (v : V) : M Src := if isObj v = true then do return .inr (← call "iter" [v]) else do return .inl (← iterZ v)
def Source {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : Src → S → Prop) : Prop := (isObj v = true → On (w.ask "iter" [v] s) y fun i s => K (.inr i) s) ∧ (¬isObj v = true → IterZ v w s y fun l s => K (.inl l) s)
theorem source_iff {β : Type} {v w s} {y : R β} {K} {k : Src → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Source v w s y K ↔ y = Then (srcM v w s) k := by
  unfold Source srcM; rw [ite_run, then_ite]; simp only [bind_run, then_then, pure_run, then_ok]; exact if_iff (on_iff fun _ _ => h _ _) (iterZ_iff fun _ _ => h _ _)
/-- The next member and what is behind it; none at the end. A StopIteration of the iterator is the end, whoever raised it. -/
def nextM : Src → M (Option (V × Src))
  | .inl [] => return none
  | .inl (x :: l) => return some (x, .inl l)
  | .inr i => tryX (do return some (← call "next" [i], .inr i)) ["StopIteration"] fun _ => return none
def Member {β : Type} (q : Src) (w : World) (s : S) (y : R β) (Stop : S → Prop) (K : V → Src → S → Prop) : Prop := (q = .inl [] → Stop s) ∧ (∀ x l, q = .inl (x :: l) → K x (.inl l) s) ∧ ∀ i, q = .inr i → Or (w.ask "next" [i] s) ["StopIteration"] y (fun _ s => Stop s) fun x s => K x (.inr i) s
theorem member_iff {β : Type} {q w s} {y : R β} {Stop K} {k : Option (V × Src) → S → R β} (g : ∀ s, Stop s ↔ y = k none s) (h : ∀ x q s, K x q s ↔ y = k (some (x, q)) s) : Member q w s y Stop K ↔ y = Then (nextM q w s) k := by
  unfold Member; rcases q with (_ | ⟨x, l⟩) | i
  · exact ⟨fun t => (g _).1 (t.1 rfl), fun t => ⟨fun _ => (g _).2 t, fun _ _ e => (by cases e), fun _ e => by cases e⟩⟩
  · exact ⟨fun t => (h _ _ _).1 (t.2.1 _ _ rfl), fun t => ⟨fun e => (by cases e), fun _ _ e => (by cases e; exact (h _ _ _).2 t), fun _ e => by cases e⟩⟩
  · have e : nextM (.inr i) w s = Else (w.ask "next" [i] s) ["StopIteration"] (fun _ s => (.ok none, s)) fun x s => (.ok (some (x, .inr i)), s) := by
      show tryX _ _ _ w s = _; rw [try_run, bind_run]; show Else (Then (w.ask "next" [i] s) _) _ _ _ = _; unfold Else; rcases w.ask "next" [i] s with ⟨_ | _, _⟩ <;> rfl
    rw [e, then_else]; exact Iff.trans ⟨fun t => t.2.2 i rfl, fun t => ⟨fun e => (by cases e), fun _ _ e => (by cases e), fun _ e => by cases e; exact t⟩⟩ (or_iff (fun _ s => g s) fun x s => h x _ s)
/-- One turn of a for statement: the end with what the turns before have made, or a run of the body for the next member -/
def ForTurn {σ : Type} (B : σ → V → S → R σ → Prop) (w : World) (p : Src × σ) (s : S) (y : R ((Src × σ) ⊕ σ)) : Prop := Member p.1 w s y (fun s => y = (.ok (.inr p.2), s)) fun x q s => Behind (B p.2 x s) y fun a s => y = (.ok (.inl (q, a)), s)
def forTurn {σ : Type} (b : σ → V → L σ) (p : Src × σ) : L ((Src × σ) ⊕ σ) := do match ← lift (nextM p.1) with | none => return .inr p.2 | some (x, q) => do let a ← b p.2 x; return .inl (q, a)
theorem forTurn_iff {σ : Type} {B : σ → V → S → R σ → Prop} {b : σ → V → L σ} {w} (h : ∀ a x s r, B a x s r ↔ Gives (b a x) w s r) (p s y) : ForTurn B w p s y ↔ Gives (forTurn b p) w s y :=
  step_iff (K := fun o s => match o with | none => y = (.ok (.inr p.2), s) | some (x, q) => Behind (B p.2 x s) y fun a s => y = (.ok (.inl (q, a)), s)) (fun _ h => member_iff (fun s => h none s) fun x q s => h (some (x, q)) s) fun o s => by
    rcases o with _ | ⟨x, q⟩
    · exact gives_pure
    · exact behind_iff (h _ _ _) fun _ _ => gives_pure
/-- `for x in v: ...`; a is what the turns make, B says what the body does with it for x. -/
def For {σ β : Type} (v : V) (a : σ) (B : σ → V → S → R σ → Prop) (w : World) (s : S) (y : R β) (K : σ → S → Prop) : Prop := Source v w s y fun q s => Behind (Runs (ForTurn B w) (q, a) s) y K
def forL {σ : Type} (v : V) (a : σ) (b : σ → V → L σ) : L σ := do let q ← lift (srcM v); loop (forTurn b) (q, a)
theorem for_iff {σ β : Type} {v} {a : σ} {B : σ → V → S → R σ → Prop} {b : σ → V → L σ} {k : σ → L β} {w s y K} (hB : ∀ a x s r, B a x s r ↔ Gives (b a x) w s r) (h : ∀ v s, K v s ↔ Gives (k v) w s y) : For v a B w s y K ↔ Gives (forL v a b >>= k) w s y := by
  unfold For forL; rw [bind_bind]; exact step_iff (fun _ h => source_iff h) fun q s => behind_iff (fun r => gives_loop (forTurn_iff hB)) h

/-- `list(v)`, one member after the other -/
def listL (v : V) : L (List V) := forL v [] fun l x => return l ++ [x]
def ListOf {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : List V → S → Prop) : Prop := For v [] (fun l x s r => r = (.ok (l ++ [x]), s)) w s y K
theorem listOf_iff {β : Type} {v} {k : List V → L β} {w s y K} (h : ∀ v s, K v s ↔ Gives (k v) w s y) : ListOf v w s y K ↔ Gives (listL v >>= k) w s y := for_iff (fun _ _ _ _ => gives_pure) h

/-! ### Comparisons of an int with a value on its right -/
def noRightX (op : String) (v : V) : X := typeX (cs ("'" ++ op ++ "' not supported between instances of 'int' and '") ++ (kindName v ++ cs "'"))
/-- `n < v` and `n >= v`: an object is asked for the comparison that is turned round, which is what Python does; r is what holds of a number, and an infinity counts when its sign is low. -/
def rightM (op back : String) (r : Rat → Bool) (low : Bool) (n : Int) (v : V) : M Bool := if isObj v = true then isA back [v, .int n] else match numQ v with
  | some q => return r q
  | none => match fltOf v with | some x => return x.isInf && x.sign == low | none => raise (noRightX op v)
def Right {β : Type} (op back : String) (r : Rat → Bool) (low : Bool) (n : Int) (v : V) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := (isObj v = true → IsA back [v, .int n] w s y K) ∧ (¬isObj v = true → (∀ q, numQ v = some q → K (r q) s) ∧
  (numQ v = none → (∀ x, fltOf v = some x → K (x.isInf && x.sign == low) s) ∧ (fltOf v = none → y = (.error (typeX (cs ("'" ++ op ++ "' not supported between instances of 'int' and '") ++ (kindName v ++ cs "'"))), s))))
theorem right_iff {β : Type} {op back r low n v w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Right op back r low n v w s y K ↔ y = Then (rightM op back r low n v w s) k := by
  unfold Right rightM; rw [ite_run, then_ite]; refine if_iff (isA_iff h) ?_
  rw [opt_two, opt_two]; cases numQ v with
  | some q => exact h _ _
  | none => cases fltOf v with | some x => exact h _ _ | none => exact Iff.rfl
/-- `n < v` -/
def below (n : Int) (v : V) : M Bool := rightM "<" ">" (fun q => decide ((n : Rat) < q)) false n v
/-- `n >= v` -/
def reached (n : Int) (v : V) : M Bool := rightM ">=" "<=" (fun q => decide (q ≤ (n : Rat))) true n v
/-- `v < n`, `v > n`, `v >= n`; no name of the outside is a number here. -/
def noPlat : Sk.Plat := fun _ => none
def lessI (v : V) (n : Int) : M Bool := Sk.cmpP noPlat "<" (fun q => decide (q < (n : Rat))) true v n
def moreI (v : V) (n : Int) : M Bool := Sk.cmpP noPlat ">" (fun q => decide ((n : Rat) < q)) false v n
def leastI (v : V) (n : Int) : M Bool := Sk.cmpP noPlat ">=" (fun q => decide ((n : Rat) ≤ q)) false v n
def Below {β : Type} (n : Int) (v : V) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := Right "<" ">" (fun q => decide ((n : Rat) < q)) false n v w s y K
def Reached {β : Type} (n : Int) (v : V) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := Right ">=" "<=" (fun q => decide (q ≤ (n : Rat))) true n v w s y K
def LessI {β : Type} (v : V) (n : Int) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := Sk.CmpP noPlat "<" (fun q => decide (q < (n : Rat))) true v n w s y K
def MoreI {β : Type} (v : V) (n : Int) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := Sk.CmpP noPlat ">" (fun q => decide ((n : Rat) < q)) false v n w s y K
def LeastI {β : Type} (v : V) (n : Int) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := Sk.CmpP noPlat ">=" (fun q => decide ((n : Rat) ≤ q)) false v n w s y K

/-! ### What the laws are, and how a wrong function is refused -/
/-- At holds of y exactly when p ends with y. -/
def Law {α β : Type} (At : α → World → S → R β → Prop) (p : α → L β) : Prop := ∀ a w s y, At a w s y ↔ Gives (p a) w s y
theorem no_law {α β : Type} [DecidableEq β] {At : α → World → S → R β → Prop} {f p : α → L β} (h : ∀ {a w s y}, At a w s y ↔ Gives (f a) w s y) (n : Nat) (a : α) (w : World)
    (d : (seen [] ((p a).run n w s0)).isSome = true ∧ (seen [] ((f a).run n w s0)).isSome = true ∧ seen [] ((p a).run n w s0) ≠ seen [] ((f a).run n w s0)) : ¬Law At p := fun l => by
  obtain ⟨h1, h2, h3⟩ := d
  cases hp : (p a).run n w s0 with
  | none => rw [hp] at h1; cases h1
  | some y => cases hf : (f a).run n w s0 with
    | none => rw [hf] at h2; cases h2
    | some z => exact h3 (by rw [hp, hf, gives_one (h.1 ((l a w s0 y).2 ⟨n, hp⟩)) ⟨n, hf⟩])
/-- p does not end where f does. -/
theorem no_law' {α β : Type} {At : α → World → S → R β → Prop} {f p : α → L β} (h : ∀ {a w s y}, At a w s y ↔ Gives (f a) w s y) (n : Nat) (a : α) (w : World) (s : S) (q : ∀ y, ¬Gives (p a) w s y) (d : ((f a).run n w s).isSome = true) : ¬Law At p := fun l => by
  obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 d; exact q y ((l a w s y).1 (h.2 ⟨n, e⟩))

/-! ### Short names, the globals of process.py, join, `f(*a, **k)`, range, `del d[k]` -/
abbrev rd (o : V) (n : String) : L V := lift (readP o n)
abbrev me (o : V) (n : String) (args : List V := []) (kw : Names := []) : L V := lift (methK o n args kw)
abbrev fn (f : String) (args : List V := []) (kw : Names := []) : L V := lift (call f args kw)
abbrev app (f : V) (args : List V := []) (kw : Names := []) : L V := lift (callV f args kw)
abbrev sets (o : V) (n : String) (v : V) : L V := lift (setV o n v)
abbrev is (v : V) : L Bool := lift (truthM v)
abbrev fail {α : Type} (e : X) : L α := lift (raise e : M α)
def gP (n : String) : M V := heldM ("process." ++ n) (noGlobalX n)
def GPAt {β : Type} (n : String) (s : S) (y : R β) (K : V → S → Prop) : Prop := Held s ("process." ++ n) (builtinX "NameError" [] (cs "name '" ++ (cs n ++ cs "' is not defined"))) y fun v => K v s
theorem gP_iff {β : Type} {n w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : GPAt n s y K ↔ y = Then (gP n w s) k := held_iff fun _ => h _ _
def nowP (n : String) (v : V) (s : S) : S := s.put [(cs ("process." ++ n), v)]
def setP (n : String) (v : V) : M V := fun _ s => (.ok .none, nowP n v s)
/-- The global n is v now. -/
def PutP (n : String) (v : V) (s : S) (K : S → Prop) : Prop := K (nowP n v s)
theorem putP_iff {β : Type} {n v} {w : World} {s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K s ↔ y = k v s) : PutP n v s K ↔ y = Then (setP n v w s) k := h .none _
/-- The members for join: a TypeError of the asking gets another text. -/
def iterJz (v : V) : M (List V) := tryX (iterZ v) ["TypeError"] fun _ => raise joinX
def IterJz {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : List V → S → Prop) : Prop := Attempt (fun r => IterZ v w s r fun l s => r = (.ok l, s)) ["TypeError"] y (fun _ s => y = (.error (builtinX "TypeError" [] (cs "can only join an iterable")), s)) K
theorem iterJz_iff {β : Type} {v w s} {y : R β} {K} {k : List V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : IterJz v w s y K ↔ y = Then (iterJz v w s) k := by
  unfold IterJz iterJz; rw [try_run, then_else]
  exact attempt_iff (fun r => (iterZ_iff (k := fun v s => (.ok v, s)) fun _ _ => Iff.rfl).trans (by rw [then_pure])) (fun _ _ => Iff.rfl) h
def notTextX (i : Nat) (v : V) : X := if isObj v = true then badShape else typeX (cs "sequence item " ++ (Bd.num i ++ (cs ": expected str instance, " ++ (kindName v ++ cs " found"))))
theorem notText_iff {β : Type} {i : Nat} {v} {s : S} {y : R β} : ((isObj v = true → y = (.error badShape, s)) ∧ (¬isObj v = true → y = (.error (builtinX "TypeError" [] (cs "sequence item " ++ (Bd.num i ++ (cs ": expected str instance, " ++ (kindName v ++ cs " found"))))), s))) ↔ y = (.error (notTextX i v), s) := by
  unfold notTextX; by_cases h : isObj v = true
  · rw [ite_eq_left h]; exact ⟨fun g => g.1 h, fun g => ⟨fun _ => g, fun n => absurd h n⟩⟩
  · rw [ite_eq_right h]; exact ⟨fun g => g.2 h, fun g => ⟨fun n => absurd n h, fun _ => g⟩⟩
/-- The members as texts; i counts those before. -/
def textsM : Nat → List V → M (List T) | _, [] => return [] | i, v :: l => match v with | .str t => do let r ← textsM (i + 1) l; return t :: r | v => raise (notTextX i v)
def Texts {β : Type} (s : S) (y : R β) : Nat → List V → (List T → Prop) → Prop
  | _, [], K => K []
  | i, v :: l, K => (∀ t, v = .str t → Texts s y (i + 1) l fun r => K (t :: r)) ∧ ((∀ t, v ≠ .str t) → (isObj v = true → y = (.error badShape, s)) ∧ (¬isObj v = true → y = (.error (builtinX "TypeError" [] (cs "sequence item " ++ (Bd.num i ++ (cs ": expected str instance, " ++ (kindName v ++ cs " found"))))), s)))
theorem texts_iff {β : Type} {w s} {y : R β} : ∀ {l i K} {k : List T → S → R β}, (∀ t, K t ↔ y = k t s) → (Texts s y i l K ↔ y = Then (textsM i l w s) k)
  | [], _, _, _, h => h _
  | v :: l, i, K, k, h => by
    unfold Texts textsM; cases v with
    | str t => dsimp only; rw [bind_run, then_then]; exact Iff.trans ⟨fun g => g.1 t rfl, fun g => ⟨fun _ e => (by cases e; exact g), fun n => absurd rfl (n t)⟩⟩ (texts_iff fun _ => h _)
    | _ => exact Iff.trans ⟨fun g => g.2 fun _ e => (by cases e), fun g => ⟨fun _ e => (by cases e), fun _ => g⟩⟩ notText_iff
/-- `''.join(v)` -/
def joinV (v : V) : M T := do let l ← iterJz v; let t ← textsM 0 l; return t.flatten
def JoinAt {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : T → S → Prop) : Prop := IterJz v w s y fun l s => Texts s y 0 l fun t => K t.flatten s
theorem joinV_iff {β : Type} {v w s} {y : R β} {K} {k : T → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : JoinAt v w s y K ↔ y = Then (joinV v w s) k := by
  unfold JoinAt joinV; simp only [bind_run, then_then, pure_run, then_ok]; exact iterJz_iff fun _ _ => texts_iff fun _ => h _ _
/-- `*v` in a call: what is no iterable is refused by the kind of its type. -/
def argsM (v : V) : M (List V) := if isObj v = false ∧ itemsU v = none ∧ rawIn v = none then raise (typeX (cs "Value after * must be an iterable, not " ++ kindName v)) else iterZ v
def ArgsAt {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : List V → S → Prop) : Prop := (isObj v = false ∧ itemsU v = none ∧ rawIn v = none → y = (.error (builtinX "TypeError" [] (cs "Value after * must be an iterable, not " ++ kindName v)), s)) ∧
  (¬(isObj v = false ∧ itemsU v = none ∧ rawIn v = none) → IterZ v w s y K)
theorem argsM_iff {β : Type} {v w s} {y : R β} {K} {k : List V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : ArgsAt v w s y K ↔ y = Then (argsM v w s) k := by unfold ArgsAt argsM; rw [ite_run, then_ite]; exact if_iff Iff.rfl (iterZ_iff h)
/-- The names and values of `**k`; k is a dict of the test or no mapping. -/
def namesM (k : V) : M (List (V × V)) := match pairsIn k with | some l => return l | none => if isObj k = true then raise badShape else raise (typeX (cs "Value after ** must be a mapping, not " ++ kindName k))
def NamesAt {β : Type} (k : V) (s : S) (y : R β) (K : List (V × V) → S → Prop) : Prop := (∀ l, pairsIn k = some l → K l s) ∧
  (pairsIn k = none → (isObj k = true → y = (.error badShape, s)) ∧ (¬isObj k = true → y = (.error (builtinX "TypeError" [] (cs "Value after ** must be a mapping, not " ++ kindName k)), s)))
theorem namesM_iff {β : Type} {v} {w : World} {s} {y : R β} {K} {k : List (V × V) → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : NamesAt v s y K ↔ y = Then (namesM v w s) k := by
  unfold NamesAt namesM; cases pairsIn v with
  | some l => exact ⟨fun g => (h _ _).1 (g.1 _ rfl), fun g => ⟨fun _ e => (by cases e; exact (h _ _).2 g), fun e => by cases e⟩⟩
  | none => refine Iff.trans ⟨fun g => g.2 rfl, fun g => ⟨fun _ e => (by cases e), fun _ => g⟩⟩ ?_; dsimp only; rw [ite_run, then_ite]; exact if_iff Iff.rfl Iff.rfl
/-- `f(*a, **k)` with the values at hand: `**` is looked at first, then `*` is gone through, then f is called. -/
def starCall (f a k : V) : M V := do
  let l ← namesM k; let a ← argsM a
  if plain f = true then raise (notCallable f) else match textKeys l with | none => raise (typeX (cs "keywords must be strings")) | some n => call "()" (f :: a) n
def StarCall {β : Type} (f a k : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := NamesAt k s y fun l s => ArgsAt a w s y fun a s =>
  (plain f = true → y = (.error (builtinX "TypeError" [] (cs "'" ++ (typeName f ++ cs "' object is not callable"))), s)) ∧ (¬plain f = true → (∀ n : Names, l = n.map (fun x => (.str x.1, x.2)) → On (w.ask "()" (f :: a) s n) y K) ∧
    ((¬∃ n : Names, l = n.map (fun x => (.str x.1, x.2))) → y = (.error (builtinX "TypeError" [] (cs "keywords must be strings")), s)))
theorem starCall_iff {β : Type} {f a c w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : StarCall f a c w s y K ↔ y = Then (starCall f a c w s) k := by
  unfold StarCall starCall; simp only [bind_run, then_then]; refine namesM_iff fun l s => argsM_iff fun a s => ?_
  rw [ite_run, then_ite]; refine if_iff Iff.rfl ?_
  cases e : textKeys l with
  | none => exact ⟨fun g => g.2 fun ⟨n, q⟩ => (by rw [textKeys_iff.2 q] at e; cases e), fun g => ⟨fun n q => (by rw [textKeys_iff.2 q] at e; cases e), fun _ => g⟩⟩
  | some n => exact Iff.trans ⟨fun g => g.1 n (textKeys_iff.1 e), fun g => ⟨fun n' q => (by rw [textKeys_iff.2 q] at e; cases e; exact g), fun q => absurd ⟨n, textKeys_iff.1 e⟩ q⟩⟩ (on_iff h)
/-- `del d[k]` -/
def itemDel (d k : V) : M V := if plain d = true then raise (typeX (cs "'" ++ (typeName d ++ cs "' object does not support item deletion"))) else call "del []" [d, k]
def ItemDel {β : Type} (d k : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (plain d = true → y = (.error (builtinX "TypeError" [] (cs "'" ++ (typeName d ++ cs "' object does not support item deletion"))), s)) ∧ (¬plain d = true → On (w.ask "del []" [d, k] s) y K)
theorem itemDel_iff {β : Type} {d k' w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : ItemDel d k' w s y K ↔ y = Then (itemDel d k' w s) k := by unfold ItemDel itemDel; rw [ite_run, then_ite]; exact if_iff Iff.rfl (on_iff h)

/-- `a, b = v` -/
theorem unpack2_iff {β : Type} {v : V} {w s} {y : R β} {K : V → V → S → Prop} {k : V × V → L β} (h : ∀ a b s, K a b s ↔ Gives (k (a, b)) w s y) : UnpackTwo v w s y K ↔ Gives (lift (unpackTwo v) >>= k) w s y :=
  step_iff (K := fun p s => K p.1 p.2 s) (fun _ h => unpackTwo_iff fun a b s => h (a, b) s) fun p s => h p.1 p.2 s
/-- What `%T` writes for the type of v; the class of an object is called AnObject here. -/
def tName (v : V) : T := typeBy (fun _ => cs "AnObject") v
/-- What the __index__() of the object v gave, r, as an int (Objects/abstract.c:1426-1450) -/
def intOf (v r : V) : M Int := match numOf r with | some i => return i | none => raise (typeX (tName v ++ (cs ".__index__() must return an int, not " ++ tName r)))
/-- `v` as an int, as range() takes it: an object is asked for its __index__(). -/
def indexM (v : V) : M Int := match numOf v with
  | some i => return i
  | none => if isObj v = true then (do let r ← call "__index__" [v]; intOf v r) else raise (typeX (cs "'" ++ (kindName v ++ cs "' object cannot be interpreted as an integer")))
def IndexAt {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : Int → S → Prop) : Prop := (∀ i, numOf v = some i → K i s) ∧ (numOf v = none →
  (isObj v = true → On (w.ask "__index__" [v] s) y fun r s => (∀ i, numOf r = some i → K i s) ∧ (numOf r = none → y = (.error (builtinX "TypeError" [] (tName v ++ (cs ".__index__() must return an int, not " ++ tName r))), s))) ∧
  (¬isObj v = true → y = (.error (builtinX "TypeError" [] (cs "'" ++ (kindName v ++ cs "' object cannot be interpreted as an integer"))), s)))
theorem indexM_iff {β : Type} {v} {w : World} {s} {y : R β} {K} {k : Int → S → R β} (h : ∀ n s, K n s ↔ y = k n s) : IndexAt v w s y K ↔ y = Then (indexM v w s) k := by
  unfold IndexAt indexM; rw [opt_two]; cases numOf v with
  | some i => exact h _ _
  | none =>
    dsimp only; rw [ite_run, then_ite]; refine if_iff ?_ Iff.rfl
    rw [bind_run, then_then]; refine on_iff fun r s => ?_
    unfold intOf; rw [opt_two]; cases numOf r with | some i => exact h _ _ | none => exact Iff.rfl
/-- `for _ in range(a, v)`: K gets the number of turns. -/
def turnsM (a : Int) (v : V) : M Nat := do let i ← indexM v; return (i - a).toNat
def Turns {β : Type} (a : Int) (v : V) (w : World) (s : S) (y : R β) (K : Nat → S → Prop) : Prop := IndexAt v w s y fun i s => ∀ n : Nat, (a ≤ i → (n : Int) = i - a) → (i < a → n = 0) → K n s
theorem turns_iff {β : Type} {a v} {w : World} {s} {y : R β} {K} {k : Nat → S → R β} (h : ∀ n s, K n s ↔ y = k n s) : Turns a v w s y K ↔ y = Then (turnsM a v w s) k := by
  unfold Turns turnsM; rw [bind_run, then_then]; refine indexM_iff fun i s => ?_
  refine Iff.trans ⟨fun g => g (i - a).toNat (fun p => Int.toNat_of_nonneg (by omega)) (fun p => by omega), fun g n p q => ?_⟩ (h _ _)
  rwa [show n = (i - a).toNat by omega]

macro "cp1" : tactic => `(tactic| first
  | with_reducible exact Iff.rfl
  | with_reducible exact gives_pure
  | with_reducible exact gives_raise
  | with_reducible exact raise_bind
  | with_reducible exact last_iff (readP_iff fun _ _ => Iff.rfl)
  | with_reducible exact last_iff (methK_iff' fun _ _ => Iff.rfl)
  | with_reducible exact last_iff (called_iff fun _ _ => Iff.rfl)
  | with_reducible exact last_iff (on_iff fun _ _ => Iff.rfl)
  | with_reducible exact last_iff (starCall_iff fun _ _ => Iff.rfl)
  | with_reducible exact last_iff (truth_iff fun _ _ => Iff.rfl)
  | with_reducible exact last_iff (itemGet_iff fun _ _ => Iff.rfl)
  | with_reducible refine gives_if ?_ ?_
  | with_reducible refine step_iff (fun _ h => readP_iff h) fun _ _ => ?_
  | with_reducible refine withL_iff (fun _ _ => ?_) fun _ _ => ?_
  | with_reducible refine caught_iff (fun _ => ?_) (fun _ _ => ?_) fun _ _ => ?_
  | with_reducible refine listOf_iff fun _ _ => ?_
  | with_reducible refine for_iff (fun _ _ _ _ => ?_) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => gP_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => putP_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => joinV_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => argsM_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => starCall_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => itemDel_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => turns_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => unpackZ_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => methK_iff' h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => meth_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => called_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => on_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => put_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => truth_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => itemSet_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => itemGet_iff h) fun _ _ => ?_
  | with_reducible refine unpack2_iff fun _ _ _ => ?_
  | with_reducible refine step_iff (fun _ h => unpackN_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => compared_iff' h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => notSame_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => isWin_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => leZero_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => right_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => Sk.cmpP_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => plusAt_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => repW_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => fmtA_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => strA_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => lenZ_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => in_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => inC_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => iterZ_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => star_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => readAll_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => setAll_iff fun s => h _ s) fun _ _ => ?_
  | exact gives_pure
  | dsimp only)
macro "cp" : tactic => `(tactic| (try simp only [below, reached, lessI, moreI, leastI, Below, Reached, LessI, MoreI, LeastI]) <;> repeat' cp1)
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp
