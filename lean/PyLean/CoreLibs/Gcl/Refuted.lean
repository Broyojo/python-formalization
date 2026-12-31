import PyLean.CoreLibs.Gcl.Wrong
import PyLean.CoreLibs.Gcl.Real

/-! What gen_close() leaves set beside its answer -/

namespace PyLean.CoreLibs.Gcl
open PyLean.CoreLibs.Flp (Exc T cs)

/-- An answer of gen.close() never has an exception beside it that is still set. The world is that of the difftest. -/
def NothingLeft : Prop := ∀ (rs : List Real.Recipe) (g : Real.O) (s : Real.R) (v : Real.O) (e : Exc Real.O), (close_ (Real.world rs) g s).1 ≠ .value v (some e)
/-- `lambda it: (yield from it)` waits in `yield from`: its RESUME has the oparg 2 | 8. The close() of the sub-iterator raises E0. -/
theorem nothingLeft_refuted : ¬NothingLeft := fun h => by
  let r : Real.Recipe := ⟨0, false, 2, (128, 10), none, "", true, some 0⟩
  let s : Real.R := { ifr := fun _ => ⟨1, "code0", none, none, none, none, [some "it0", some "it0", none], some 3, 9, none, []⟩, objs := fun _ => ⟨"", none, false⟩, gens := fun _ => ⟨2, none⟩, prof := none, seq := 0, out := {} }
  exact h [r] "g0" s "None" (.out "E0") (by decide +kernel)
/-- It happens only there: with an exception left, a sub-iterator was closed in `yield from`, its closing has failed, and the generator stood at a RESUME with the bit 8. -/
theorem left_only {O S : Type} [DecidableEq O] (W : World O S) (g : O) (s : St O S) (v : O) (e : Exc O) (h : (close_ W g s).1 = .value v (some e)) : (s.gens g).state ≠ 0 ∧ (s.gens g).state ≠ 4 ∧ (s.gens g).state ≠ 5 ∧ (s.gens g).state = 2 ∧
    ∃ y s1, W.closeIter y (s.onGen g fun q => { q with state := 4 }) = (.error e, s1) ∧ Quick W g s1 := by
  have rest : ∀ (x : Option (Exc O)) (t : St O S), (closeRest_ W g x t).1 = .value v (some e) → x = some e ∧ Quick W g t := by
    intro x t h
    have q : (isResume_ (W.unit t.out (t.ifr (W.frameOf g)).code (t.ifr (W.frameOf g)).lasti).1 = true ∧ (W.unit t.out (t.ifr (W.frameOf g)).code (t.ifr (W.frameOf g)).lasti).2 &&& 8 ≠ 0 ∧ W.noTools t.out (W.frameOf g) = true) → Quick W g t := by
      unfold Quick isResume_; rw [bit3, decide_eq_true_iff]; exact id
    unfold closeRest_ at h; dsimp only at h
    split at h
    · next c => exact ⟨by injection h, q c⟩
    · split at h <;> first | (split at h <;> simp at h) | simp at h
  unfold close_ at h; dsimp only at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · split at h
      · simp at h
      · split at h
        · next a b c d =>
          split at h
          · next x s1 k => have := rest _ _ h; exact ⟨a, c, b, d, _, s1, by rw [k]; cases this.1; rfl, this.2⟩
          · next s1 k => exact absurd (rest _ _ h).1 (by simp)
        · exact absurd (rest _ _ h).1 (by simp)
end PyLean.CoreLibs.Gcl
