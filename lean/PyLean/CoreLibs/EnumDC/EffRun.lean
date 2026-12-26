import PyLean.CoreLibs.Functools.EffUnique

/-!
`[f(x) for x in xs]` over steps that run user code (`EM σ` of CoreLibs/Functools/Eff.lean): what its outcome is, whatever
the steps do. Used by the bodies of Lib/dataclasses.py and by the match methods of Modules/_sre/sre.c.
-/

namespace PyLean.CoreLibs.Functools.Eff

open PyLean

section
variable {σ α β γ : Type}

/-- Every step ran without an exception, each in the state the one before it left, and gave these values. -/
def AllRun (f : α → EM σ β) : List α → σ → List β → σ → Prop
  | [], s, ys, s1 => ys = [] ∧ s1 = s
  | x :: xs, s, ys, s1 => ∃ y ys' s2, ys = y :: ys' ∧ f x s = (.ok y, s2) ∧ AllRun f xs s2 ys' s1

/-- The next step of a body with the outcome `R` runs `f` on each of `xs` in order: when all of them give a value the rest
`k` gets the values in order; the first one that raises ends the body with its exception and its state, and no later one
runs. -/
def MapThen (f : α → EM σ β) (xs : List α) (s : σ) (R : Py γ × σ) (k : List β → σ → Prop) : Prop :=
  (∀ ys s1, AllRun f xs s ys s1 → k ys s1) ∧
  (∀ pre x post ys s1, xs = pre ++ x :: post → AllRun f pre s ys s1 → Stops (f x s1) R)

theorem allRun_mapE (f : α → EM σ β) : ∀ (xs : List α) (s : σ) (ys : List β) (s1 : σ),
    AllRun f xs s ys s1 → mapE f xs s = (.ok ys, s1)
  | [], s, ys, s1, h => by obtain ⟨rfl, rfl⟩ := h; rfl
  | x :: xs, s, ys, s1, h => by
    obtain ⟨y, ys', s2, rfl, h1, h2⟩ := h
    simp only [mapE, bind_run, h1, allRun_mapE f xs s2 ys' s1 h2, pure_run]

theorem allRun_length (f : α → EM σ β) : ∀ (xs : List α) (s : σ) (ys : List β) (s1 : σ),
    AllRun f xs s ys s1 → ys.length = xs.length
  | [], _, _, _, h => by obtain ⟨rfl, _⟩ := h; rfl
  | x :: xs, _, _, _, h => by
    obtain ⟨y, ys', s2, rfl, _, h2⟩ := h
    simp [allRun_length f xs _ _ _ h2]

theorem mapE_stop (f : α → EM σ β) (x : α) (post : List α) (e : PyExc) (s1 s2 : σ) (hx : f x s1 = (.error e, s2)) :
    ∀ (pre : List α) (s : σ) (ys : List β), AllRun f pre s ys s1 → mapE f (pre ++ x :: post) s = (.error e, s2)
  | [], s, ys, h => by
    obtain ⟨rfl, rfl⟩ := h
    simp only [List.nil_append, mapE, bind_run, hx]
  | p :: pre, s, ys, h => by
    obtain ⟨y, ys', s3, rfl, h1, h2⟩ := h
    simp only [List.cons_append, mapE, bind_run, h1, mapE_stop f x post e s1 s2 hx pre s3 ys' h2]

theorem map_then {f : α → EM σ β} {xs : List α} {g : List β → EM σ γ} {s : σ} {R : Py γ × σ} {k : List β → σ → Prop}
    (hR : R = (mapE f xs >>= g) s) (h : ∀ ys s1, AllRun f xs s ys s1 → R = g ys s1 → k ys s1) : MapThen f xs s R k := by
  subst hR
  refine ⟨fun ys s1 hr => h ys s1 hr ?_, fun pre x post ys s1 hx hr e s2 he => ?_⟩
  · rw [bind_run, allRun_mapE f xs s ys s1 hr]
  · subst hx
    rw [bind_run, mapE_stop f x post e s1 s2 he pre s ys hr]

theorem allRun_or (f : α → EM σ β) : ∀ (xs : List α) (s : σ), (∃ ys s1, AllRun f xs s ys s1) ∨
    ∃ pre x post ys s1 e s2, xs = pre ++ x :: post ∧ AllRun f pre s ys s1 ∧ f x s1 = (.error e, s2)
  | [], s => .inl ⟨[], s, rfl, rfl⟩
  | x :: xs, s => by
    rcases hx : f x s with ⟨e | y, s2⟩
    · exact .inr ⟨[], x, xs, [], s, e, s2, rfl, ⟨rfl, rfl⟩, hx⟩
    · rcases allRun_or f xs s2 with ⟨ys, s1, h⟩ | ⟨pre, x', post, ys, s1, e, s3, h1, h2, h3⟩
      · exact .inl ⟨y :: ys, s1, y, ys, s2, rfl, hx, h⟩
      · exact .inr ⟨x :: pre, x', post, y :: ys, s1, e, s3, by rw [h1]; rfl, ⟨y, ys, s2, rfl, hx, h2⟩, h3⟩

theorem map_det {f : α → EM σ β} {xs : List α} {s : σ} {R R' : Py γ × σ} {k k' : List β → σ → Prop}
    (h : MapThen f xs s R k) (h' : MapThen f xs s R' k') (hk : ∀ ys s, k ys s → k' ys s → R = R') : R = R' := by
  rcases allRun_or f xs s with ⟨ys, s1, hr⟩ | ⟨pre, x, post, ys, s1, e, s2, h1, h2, h3⟩
  · exact hk ys s1 (h.1 ys s1 hr) (h'.1 ys s1 hr)
  · exact (h.2 pre x post ys s1 h1 h2 e s2 h3).trans (h'.2 pre x post ys s1 h1 h2 e s2 h3).symm

end

end PyLean.CoreLibs.Functools.Eff
