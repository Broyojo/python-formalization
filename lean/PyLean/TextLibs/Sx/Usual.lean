import PyLean.TextLibs.Sx.KeysWrong

/-! The limit on keys: no object has a hash of a text together with an == of its own -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os (Settled)

/-- No object has an entry "hash of" in the state, which stands for the hash of a text and an == of its own, and no call of the outside makes one. A key of a dict, and a value that is looked up in one, is then a value that is known, an instance of a subclass of str with the hash and the == of its text, or an object that is equal to itself only. -/
def Usual (w : World) (s : S) : Prop := (∀ n, s.attrs (hashSlot n) = none) ∧ ∀ c t, (∀ n, t.attrs (hashSlot n) = none) → ∀ n, (w.run c t).2 (hashSlot n) = none
/-- A name of the state that is no such entry -/
def noHash (l : List (String × V)) : Bool := l.all fun x => !(cs "hash of ").isPrefixOf (cs x.1)
theorem lookup_none : ∀ {l : List (String × V)}, noHash l = true → ∀ n, (have_ l).attrs (hashSlot n) = none
  | [], _, _ => rfl
  | x :: l, h, n => by
    unfold noHash at h; rw [List.all_cons, Bool.and_eq_true] at h
    have ih := lookup_none (l := l) h.2 n
    show ((cs x.1, x.2) :: l.map fun x => (cs x.1, x.2)).lookup (hashSlot n) = none
    have ne : (hashSlot n == cs x.1) = false := by
      rw [beq_eq_false_iff_ne]; intro e
      have := h.1; rw [← e] at this
      have p : (cs "hash of ").isPrefixOf (hashSlot n) = true := List.isPrefixOf_iff_prefix.2 ⟨_, rfl⟩
      rw [p] at this; cases this
    rw [List.lookup_cons, ne]; exact ih
/-- The states and worlds of the wrong functions are so. -/
theorem usual_tell {l : List A} {f} {k : List (String × V)} (h : noHash k = true) : Usual (tell l f) (have_ k) := ⟨lookup_none h, fun _ _ h => h⟩
macro "usual" : tactic => `(tactic| exact usual_tell (by decide +kernel))
/-- L0 and Loops for such a world and state -/
def U0 (At : World → S → R V → Prop) (p : M V) : Prop := ∀ w s, Usual w s → At w s (p w s)
def ULoops (At : Nat → World → S → R V → Prop) (p : Nat → M V) : Prop := (∀ n, U0 (At n) (p n)) ∧ Settled p
theorem nu0 {At : World → S → R V → Prop} {p m : M V} (h : ∀ {w s y}, At w s y ↔ y = m w s) (ns w s) (d : look ns (p w s) ≠ look ns (m w s)) (u : Usual w s := by usual) : ¬U0 At p := fun L => law_wrong (fun _ _ _ => h) ns w s d (L w s u)
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx
