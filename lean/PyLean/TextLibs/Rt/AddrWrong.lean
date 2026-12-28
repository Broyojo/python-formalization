import PyLean.TextLibs.Rt.Addr

/-! Wrong functions for the laws of Addr.lean, each with actual lists for which its result is another one -/

set_option linter.unusedVariables false
namespace PyLean.TextLibs.Rt.Ad

open PyLean PyLean.JsonMod PyLean.JsonMod.Any PyLean.TextLibs.Gp PyLean.TextLibs.Ck PyLean.TextLibs.Em
open PyLean.JsonMod.DecObj (JM Exn Out raise bind_run pure_run raise_run ite_run)

local macro "no" h:term : term => `(absurd $h (by decide +kernel))
def a1 (n : Nat) : P := ([n], [n])
/-- The AddressLists 0 and 1 with these addresses -/
def two (a b : List Nat) : St := { lists := fun k => if k = 0 then a.map a1 else if k = 1 then b.map a1 else [], dat := id, top := 2 }
/-- The addresses of the result -/
def res (r : Out St O O) : Option (List P) := match r with | (.ok (.al k), s) => some (s.of k) | _ => none
theorem new_at {g : F} {l : List P} {a b : List Nat} (h : Fresh (two a b) (g 9 (.al 0, .al 1) (two a b)) l) : res (g 9 (.al 0, .al 1) (two a b)) = some l := by
  obtain ⟨k, s', e, _, e2, _⟩ := h; rw [e]; exact congrArg some e2
theorem good_two (a b : List Nat) : (two a b).good := fun k hk => hk
theorem add_at {g : F} (h : AddLaw g) (a b : List Nat) (hb : b.length < 9) : res (g 9 (.al 0, .al 1) (two a b)) = some (a.map a1 ++ (b.map a1).filter (· ∉ a.map a1)) := new_at (h (two a b) 9 0 1 (good_two a b) (show 0 < 2 by decide) (show 1 < 2 by decide) (by simpa [St.of, two] using hb))
theorem sub_at {g : F} (h : SubLaw g) (a b : List Nat) (hb : a.length < 9) : res (g 9 (.al 0, .al 1) (two a b)) = some ((a.map a1).filter (· ∉ b.map a1)) := new_at (h (two a b) 9 0 1 (good_two a b) (show 0 < 2 by decide) (show 1 < 2 by decide) (by simpa [St.of, two] using hb))
theorem chg_at {c : List P → List P → List P} {g : F} (h : Changes c g) (a b : List Nat) (hb : b.length < 9) : res (g 9 (.al 0, .al 1) (two a b)) = some (c (a.map a1) (b.map a1)) := by
  obtain ⟨s', e, e2, _⟩ := h (two a b) 9 0 1 (show 0 ≠ 1 by decide) (by simpa [St.of, two] using hb); rw [e]; exact congrArg some e2
/-- A function that makes a new AddressList with `c a b`, and one that sets the addresses of `a` -/
def newOf (c : List P → List P → List P) : F := fun _ x s => match x with | (.al a, .al b) => (.ok (.al s.top), { s with lists := upd s.lists s.top (c (s.of a) (s.of b)), dat := upd s.dat s.top s.top, top := s.top + 1 }) | _ => lost s
def setOf (c : List P → List P → List P) : F := fun _ x s => match x with | (.al a, .al b) => (.ok (.al a), { s with lists := upd s.lists (s.dat a) (c (s.of a) (s.of b)) }) | _ => lost s
/-- All of `b` behind `a`; each address once; the addresses of `b` first -/
theorem add_wrong : ¬AddLaw (newOf (· ++ ·)) ∧ ¬AddLaw (newOf fun a b => a ++ b.eraseDups.filter (· ∉ a)) ∧ ¬AddLaw (newOf fun a b => b ++ a.filter (· ∉ b)) :=
  ⟨fun h => no add_at h [1] [1] (by decide), fun h => no add_at h [1] [2, 2] (by decide), fun h => no add_at h [1] [2] (by decide)⟩
/-- One for one, as `-=` does it; the common ones; those of `b` that are not in `a` too -/
theorem sub_wrong : ¬SubLaw (newOf strike) ∧ ¬SubLaw (newOf fun a b => a.filter (· ∈ b)) ∧ ¬SubLaw (newOf fun a b => a.filter (· ∉ b) ++ b.filter (· ∉ a)) :=
  ⟨fun h => no sub_at h [1, 1] [1] (by decide), fun h => no sub_at h [1] [] (by decide), fun h => no sub_at h [1] [2] (by decide)⟩
def freshly (a b : List P) : List P := a ++ (b.filter (· ∉ a)).reverse.eraseDups.reverse
/-- As `a + b` does it, with an address that is twice in `b` twice; all of `b`; each at its last place -/
theorem iadd_wrong : ¬IaddLaw (setOf fun a b => a ++ b.filter (· ∉ a)) ∧ ¬IaddLaw (setOf (· ++ ·)) ∧ ¬IaddLaw (setOf freshly) :=
  ⟨fun h => absurd ((chg_at h [1] [2, 2] (by decide)).symm.trans rfl) (by simp [fresh, a1, res, setOf, St.of, two, upd]), fun h => absurd ((chg_at h [1] [1] (by decide)).symm.trans rfl) (by simp [fresh, a1, res, setOf, St.of, two, upd]),
    fun h => absurd ((chg_at h [1] [2, 3, 2] (by decide)).symm.trans rfl) (by simp [fresh, a1, res, setOf, St.of, two, upd, freshly]; decide)⟩
/-- As `a - b` does it; the last equal one goes; at most one address goes -/
theorem isub_wrong : ¬IsubLaw (setOf fun a b => a.filter (· ∉ b)) ∧ ¬IsubLaw (setOf fun a b => (strike a.reverse b).reverse) ∧ ¬IsubLaw (setOf fun a b => strike a (b.take 1)) :=
  ⟨fun h => no chg_at h [1, 1] [1] (by decide), fun h => no chg_at h [1, 2, 1] [1] (by decide), fun h => no chg_at h [1, 2] [1, 2] (by decide)⟩
end PyLean.TextLibs.Rt.Ad
