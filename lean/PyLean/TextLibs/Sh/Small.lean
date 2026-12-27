import PyLean.TextLibs.Sh.WrongCopy
import PyLean.TextLibs.Sh.WrongTree
import PyLean.TextLibs.Sh.WrongArch

/-! The order of the format lists, and the functions with a constant body -/

namespace PyLean.TextLibs.Sh

open PyLean
open PyLean.CoreLibs.Cli (raise)

section
variable {O : Type} (key : O → T)
theorem insert_perm (x : O × O) : ∀ l, (insertBy key x l).Perm (x :: l)
  | [] => .refl _
  | y :: r => by
    unfold insertBy; split
    · exact .refl _
    · exact ((insert_perm x r).cons y).trans (.swap x y r)
theorem insert_sorted (x : O × O) : ∀ l, l.Pairwise (fun a b => key a.1 ≤ key b.1) → (insertBy key x l).Pairwise fun a b => key a.1 ≤ key b.1
  | [], _ => List.pairwise_singleton _ _
  | y :: r, h => by
    unfold insertBy; rw [List.pairwise_cons] at h; split
    · rename_i c
      have c : key x.1 ≤ key y.1 := List.le_of_lt c
      exact .cons (fun b hb => by rcases List.mem_cons.1 hb with rfl | hb; exact c; exact List.le_trans c (h.1 b hb)) (.cons h.1 h.2)
    · rename_i c
      refine .cons (fun b hb => ?_) (insert_sorted x r h.2)
      rcases List.mem_cons.1 ((insert_perm key x r).mem_iff.1 hb) with rfl | hb
      · exact List.not_lt.1 c
      · exact h.1 b hb
/-- The list of formats has each format once, and the names go up. -/
theorem sorted_formats (l : List (O × O)) : (sortBy key l).Perm l ∧ (sortBy key l).Pairwise fun a b => key a.1 ≤ key b.1 := by
  suffices H : ∀ l r : List (O × O), r.Pairwise (fun a b => key a.1 ≤ key b.1) → (l.foldl (fun r x => insertBy key x r) r).Perm (l ++ r) ∧ (l.foldl (fun r x => insertBy key x r) r).Pairwise fun a b => key a.1 ≤ key b.1 by
    have := H l [] .nil; rwa [List.append_nil] at this
  intro l
  induction l with
  | nil => intro r h; exact ⟨.refl _, h⟩
  | cons x l ih =>
    intro r h
    have := ih (insertBy key x r) (insert_sorted key x r h)
    exact ⟨this.1.trans (((insert_perm key x r).append_left l).trans List.perm_middle), this.2⟩
end

/-- The second `_copyxattr` gives None and looks at nothing: a function that raises, or changes the state, is another one. -/
theorem copyxattrNone_wrong1 : Refuted (noxattr_only (U := Nat) (O := V)) (fun _ => raise (.at 3 [])) := fun h => by have := h ([], []) 0 (.ok (), 0) |>.1 rfl; cases this
theorem copyxattrNone_wrong2 : Refuted (noxattr_only (U := Nat) (O := V)) (fun _ s => (.ok (), s + 1)) := fun h => by have := h ([], []) 0 (.ok (), 0) |>.1 rfl; cases this
end PyLean.TextLibs.Sh
