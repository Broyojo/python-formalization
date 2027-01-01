import PyLean.CoreLibs.Cdl.Model

/-! What code_dealloc() does (Objects/codeobject.c, CPython 3.15.2), its proof, and functions that the law refuses -/

namespace PyLean.CoreLibs.Cdl

section
variable {O X F S : Type} (W : World O X F S)
/-- From s to s': for each place i on, in this order, the free function that is registered for it at this moment is called with the pointer there; no call for a place without one. -/
inductive Freed (l : List X) : Nat → S → S → Prop
  | fin {i : Nat} {s : S} : l.length ≤ i → Freed l i s s
  | skip {i : Nat} {s s' : S} : i < l.length → W.freefunc i s = none → Freed l (i + 1) s s' → Freed l i s s'
  | call {i : Nat} {s s' : S} {x : X} {f : F} : l[i]? = some x → W.freefunc i s = some f → Freed l (i + 1) (W.free f x s) s' → Freed l i s s'
/-- The references that the object gives up, in this order; a field that is NULL has none. -/
def held (co : Co O X) : List O :=
  [co.consts, co.names, co.lnames, co.lkinds, co.filename, co.name, co.qualname, co.linetable, co.exctable].filterMap id ++
  match co.cached with | none => [] | some (code, cellvars, freevars, varnames) => [code, cellvars, freevars, varnames].filterMap id
end

structure Fns where
  dealloc : ∀ {O X F S : Type}, World O X F S → Co O X → Nat → S → Bool × Nat × S
def fns : Fns := ⟨fun W => dealloc_ W⟩
/-- g is the number after the step, which the watchers see already. -/
structure Law (F : Fns) : Prop where
  dealloc : ∀ {O X G S : Type} (W : World O X G S) co n s g, (n < 2 ^ 64 - 1 → g = n + 1) → (n = 2 ^ 64 - 1 → g = 0) → n < 2 ^ 64 → ∀ co' refs s1, W.destroy g co s = (co', refs, s1) → 1 ≤ refs →
    (1 < refs → F.dealloc W co n s = (false, g, s1)) ∧
    (refs = 1 → ∃ s2, (co'.extra = none → s2 = W.clearVersion co'.version s1) ∧ (∀ l, co'.extra = some l → Freed W l 0 (W.clearVersion co'.version s1) s2) ∧
      let s3 := (held co').foldl (fun s o => W.drop o s) s2
      F.dealloc W co n s = (true, g, if co'.weak = true then W.clearWeak s3 else s3))

section
variable {O X G S : Type} (W : World O X G S)
theorem extras_ok (l : List X) : ∀ (r : List X) i s, l.drop i = r → Freed W l i s (extras_ W r i s)
  | [], i, s, h => .fin (by simpa using h)
  | x :: r, i, s, h => by
    have hi : l[i]? = some x := by rw [← List.head?_drop, h]; rfl
    have ht : l.drop (i + 1) = r := by rw [← List.tail_drop, h]; rfl
    unfold extras_
    split
    · next q => exact .skip (List.getElem?_eq_some_iff.mp hi).1 q (extras_ok l r (i + 1) _ ht)
    · next f q => exact .call hi q (extras_ok l r (i + 1) _ ht)
/-- The relation leaves one state. -/
theorem freed_det (l : List X) {i s a} (h : Freed W l i s a) : ∀ {b}, Freed W l i s b → a = b := by
  induction h with
  | fin h => intro b k; cases k with
    | fin => rfl
    | skip h' => omega
    | call h' => have := (List.getElem?_eq_some_iff.mp h').1; omega
  | skip h q _ ih => intro b k; cases k with
    | fin h' => omega
    | skip _ _ k => exact ih k
    | call _ q' => rw [q] at q'; cases q'
  | call h q _ ih => intro b k; cases k with
    | fin h' => have := (List.getElem?_eq_some_iff.mp h).1; omega
    | skip _ q' => rw [q] at q'; cases q'
    | call h' q' k => rw [q] at q'; cases q'; rw [h] at h'; cases h'; exact ih k
theorem drops_ok : ∀ (l : List (Option O)) (s : S), (l.filterMap id).foldl (fun s o => W.drop o s) s = l.foldl (fun s o => xdrop W o s) s
  | [], _ => rfl
  | none :: l, s => drops_ok l s
  | some o :: l, s => drops_ok l (W.drop o s)
end
theorem law : Law fns where
  dealloc := by
    intro O X G S W co n s g h1 h2 h3 co' refs s1 hd hr
    have hg : (n + 1) % 2 ^ 64 = g := by
      by_cases q : n = 2 ^ 64 - 1
      · rw [h2 q, q]
      · rw [h1 (by omega)]; exact Nat.mod_eq_of_lt (by omega)
    dsimp only [fns]
    unfold dealloc_
    simp only [hg, hd]
    refine ⟨fun h => if_pos (by omega), fun h => ?_⟩
    have h0 : ¬(refs - 1 ≠ 0) := by omega
    refine ⟨match co'.extra with | none => W.clearVersion co'.version s1 | some l => extras_ W l 0 (W.clearVersion co'.version s1), fun q => by rw [q], fun l q => by rw [q]; exact extras_ok W l l 0 _ rfl, ?_⟩
    simp only [if_neg h0]
    rcases co' with ⟨v, ex, a1, a2, a3, a4, a5, a6, a7, a8, a9, c, w⟩
    dsimp only [held]
    rcases c with _ | ⟨c1, c2, c3, c4⟩
    · rw [List.foldl_append, drops_ok]; rfl
    · dsimp only
      rw [List.foldl_append, drops_ok, drops_ok]; rfl

/-! ### Wrong functions, in a world that writes down each call -/
namespace Wrong
def W0 (refs : Nat) : World Nat Nat Nat (List (List Nat)) where
  destroy g co s := ({ co with weak := true }, refs, s ++ [[0, g]])
  clearVersion v s := s ++ [[1, v]]
  freefunc i _ := if i = 1 then none else some (i + 50)
  free f x s := s ++ [[2, f, x]]
  drop o s := s ++ [[3, o]]
  clearWeak s := s ++ [[4]]
def co0 : Co Nat Nat := ⟨9, some [5, 6, 7], some 1, some 2, some 3, some 4, some 5, some 6, some 7, some 8, none, some (some 11, none, some 13, some 14), false⟩
/-- What an ordinary end looks like -/
theorem use : dealloc_ (W0 1) co0 41 [] = (true, 42, [[0, 42], [1, 9], [2, 50, 5], [2, 52, 7], [3, 1], [3, 2], [3, 3], [3, 4], [3, 5], [3, 6], [3, 7], [3, 8], [3, 11], [3, 13], [3, 14], [4]]) := by decide +kernel
/-- The laws leave one answer. -/
theorem dealloc_det {F : Fns} (q : Law F) {O X G S : Type} (W : World O X G S) co n s (hn : n < 2 ^ 64) (hr : 1 ≤ (W.destroy ((n + 1) % 2 ^ 64) co s).2.1) : F.dealloc W co n s = dealloc_ W co n s := by
  have g1 : n < 2 ^ 64 - 1 → (n + 1) % 2 ^ 64 = n + 1 := fun h => Nat.mod_eq_of_lt (by omega)
  have g2 : n = 2 ^ 64 - 1 → (n + 1) % 2 ^ 64 = 0 := fun h => by rw [h]
  have a := q.dealloc W co n s _ g1 g2 hn _ _ _ rfl hr
  have b := law.dealloc W co n s _ g1 g2 hn _ _ _ rfl hr
  by_cases h : 1 < (W.destroy ((n + 1) % 2 ^ 64) co s).2.1
  · exact (a.1 h).trans (b.1 h).symm
  · obtain ⟨x, x1, x2, x3⟩ := a.2 (Nat.le_antisymm (Nat.not_lt.1 h) hr)
    obtain ⟨y, y1, y2, y3⟩ := b.2 (Nat.le_antisymm (Nat.not_lt.1 h) hr)
    have : x = y := by
      cases he : (W.destroy ((n + 1) % 2 ^ 64) co s).1.extra with
      | none => rw [x1 he, y1 he]
      | some l => exact freed_det W l (x2 l he) (y2 l he)
    subst this
    exact x3.trans y3.symm
/-- An object that a watcher keeps is given up all the same; the number is not counted; the fields of before the watchers; each place has a free function; no weak references; the cached objects stay; consts last -/
theorem wrong1 : ¬Law { dealloc := fun W => dealloc_ { W with destroy := fun g co s => let r := W.destroy g co s; (r.1, 1, r.2.2) } } := fun q => absurd (dealloc_det q (W0 2) co0 41 [] (by decide) (by decide)) (by decide +kernel)
theorem wrong2 : ¬Law { dealloc := fun W co n s => let r := dealloc_ W co n s; (r.1, n, r.2.2) } := fun q => absurd (dealloc_det q (W0 1) co0 41 [] (by decide) (by decide)) (by decide +kernel)
theorem wrong3 : ¬Law { dealloc := fun W => dealloc_ { W with destroy := fun g co s => let r := W.destroy g co s; (co, r.2) } } := fun q => absurd (dealloc_det q (W0 1) co0 41 [] (by decide) (by decide)) (by decide +kernel)
theorem wrong4 : ¬Law { dealloc := fun W => dealloc_ { W with freefunc := fun _ => W.freefunc 0 } } := fun q => absurd (dealloc_det q (W0 1) co0 41 [] (by decide) (by decide)) (by decide +kernel)
theorem wrong5 : ¬Law { dealloc := fun W => dealloc_ { W with clearWeak := id } } := fun q => absurd (dealloc_det q (W0 1) co0 41 [] (by decide) (by decide)) (by decide +kernel)
theorem wrong6 : ¬Law { dealloc := fun W => dealloc_ { W with destroy := fun g co s => let r := W.destroy g co s; ({ r.1 with cached := none }, r.2) } } := fun q => absurd (dealloc_det q (W0 1) co0 41 [] (by decide) (by decide)) (by decide +kernel)
theorem wrong7 : ¬Law { dealloc := fun W => dealloc_ { W with destroy := fun g co s => let r := W.destroy g co s; ({ r.1 with consts := none, exctable := r.1.consts }, r.2) } } := fun q => absurd (dealloc_det q (W0 1) co0 41 [] (by decide) (by decide)) (by decide +kernel)
end Wrong
end PyLean.CoreLibs.Cdl
