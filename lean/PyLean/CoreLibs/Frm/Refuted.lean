import PyLean.CoreLibs.Frm.Wrong
import PyLean.CoreLibs.Frm.Real

/-! What frame.clear() leaves in the frame of a generator that was not started -/

namespace PyLean.CoreLibs.Frm

/-- Behind a frame.clear() that has succeeded no variable of the frame has a value. The world is that of the difftest: the frame of a generator that was not started moves to the frame object, with its variables (take_ownership() in Python/frame.c). -/
def ClearEmpties : Prop := ∀ tab codes prevs gens d (o : Nat) (s s' : Real.R), (s.of o).owner ≤ 2 → clear_ (Real.world tab codes prevs gens d) o s = (.ok 0, s') → ∀ i, value (Real.world tab codes prevs gens d) (s'.of o) i s' = none
/-- `def g(x): yield x`, and the value of x is the object 1. -/
theorem clearEmpties_refuted : ¬ClearEmpties := fun h => by
  let c : Real.Code := ⟨[3], [0x26], true, 0, false, 2, 1, 12, 0, 0, 1, []⟩
  let s : Real.R := { ifr := fun _ => ⟨1, 700, none, none, none, [some 1], some 1, 2, some [], some 5, 6, 0⟩, objs := fun _ => ⟨500, none, none, true, false, 0, none, none, none⟩, cells := fun _ => none, out := {} }
  have := h [.none, .bool true, .bool false, .str "x"] [c] [[]] [6] 0 5 s _ (by decide) rfl 0
  revert this; decide +kernel
/-- For a frame that belongs to its frame object it is so: nothing is found below or above stackpointer, if there was nothing above it. -/
theorem clear_empties {O S : Type} [DecidableEq O] (W : World O S) (o : O) (s : St O S) (h : (s.of o).owner = 2) (n : (s.of o).fast.length ≤ (s.of o).sp.getD 0) (i : Nat) : ∃ s', clear_ W o s = (.ok W.none, s') ∧ value W (s'.of o) i s' = none := by
  refine ⟨tpClear_ o s, (law.clear W o s).2.2 (by rw [h]; decide) (by rw [h]; decide), ?_⟩
  obtain ⟨l, e, a, b⟩ := law.tpClear o s
  have e : tpClear_ o s = _ := e
  have z : l.getD i none = none := by
    rw [List.getD_eq_getElem?_getD]
    by_cases k : i < l.length
    · rw [(b i k).1 (by omega)]; rfl
    · rw [List.getElem?_eq_none (by omega)]; rfl
  rw [e]; unfold value; simp only [St.of, St.onFrame, St.onObj, if_true]; rw [z]; rfl
end PyLean.CoreLibs.Frm
