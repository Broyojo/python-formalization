import PyLean.CoreLibs.Cll.Proofs

/-! The ordinary calls: what the laws give when nothing goes wrong -/

namespace PyLean.CoreLibs.Cll

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt

structure Deep (F : Fns) : Prop where
  /-- f(), by vectorcall: the function is called with no arguments, no flag and no names, and its object is the answer. -/
  noArgs : ∀ {O E S : Type} (W : World O E S) c x s s1, W.hasFlag c s = true → W.hasPtr c s = true → W.vec c none 0 none s = (.ok (.val x), s1) → Gives (F.callNoArgs W c) s (.ok x, s1)
  /-- f(*t, **kw) of an object without vectorcall: tp_call gets this tuple and this dict, one level deeper, and its object is the answer. -/
  slot : ∀ {O E S : Type} [Inhabited O] (W : World O E S) c t kw x s s1 s2, W.hasFlag c s = false → W.callable c s = true → W.enter " while calling a Python object" s = (.ok (), s1) → W.tp c t kw s1 = (.ok (.val x), s2) → Gives (F.call W c t kw) s (.ok (.val x), W.leave s2)
  /-- o.n(*l) of a function of the class: it is called with o before the arguments. -/
  method : ∀ {O E S : Type} (W : World O E S) o n l m x a s s1 s2 s3, W.method o n s = (.ok (some o, m), s1) → W.newArr (o :: l) s1 = (a, s2) → W.hasFlag m s2 = true → W.hasPtr m s2 = true →
    W.vec m (some ⟨a, 0⟩) (l.length + 1) none s2 = (.ok (.val x), s3) → Gives (F.methodObjArgs W none (some o) (some n) l) s (.ok x, s3)

theorem deep : Deep fns where
  noArgs W c x s s1 f p v := (law.callNoArgs W c s _).1 ⟨fun _ => by rw [v]; exact rfl, fun h => absurd ⟨f, p⟩ h⟩
  slot W c t kw x s s1 s2 f c' e v := by
    refine (law.call W c t kw s _).1 ⟨fun h => ?_, fun _ => ⟨fun h => ?_, fun _ => ?_⟩⟩
    · rw [f] at h; cases h.1
    · rw [c'] at h; cases h
    · unfold SlotAt
      rw [e]
      show (match W.tp c t kw s1 with | (.error e, s) => _ | (.ok r, s) => _)
      rw [v]
      exact rfl
  method W o n l m x a s s1 s2 s3 g b f p v := by
    refine (law.methodObjArgs W none (some o) (some n) l s _ (.inl rfl)).1 ⟨fun h => ?_, fun _ _ e e' => ?_⟩
    · rcases h with h | h <;> cases h
    · cases e; cases e'
      rw [g]
      intro a' s' h
      have h : W.newArr (o :: l) s1 = (a', s') := h
      rw [b] at h; cases h
      refine ⟨fun _ => ?_, fun h => absurd ⟨f, p⟩ h⟩
      show Asks (W.vec m (some ⟨a, 0⟩) (l.length + 1) none s2) _ _
      rw [v]
      exact rfl
end PyLean.CoreLibs.Cll
