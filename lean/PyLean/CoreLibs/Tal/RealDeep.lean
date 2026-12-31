import PyLean.CoreLibs.Tal.Deep
import PyLean.CoreLibs.Tal.Real

/-! The world of the difftest is one that the laws of Deep are about, whatever its objects and functions do. -/

namespace PyLean.CoreLibs.Tal.Real

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt PyLean.CoreLibs.Tal
open PyLean.CoreLibs.Tva.Real hiding level heap
open PyLean.CoreLibs.Tva (Al)

def IsAl (x : V) (s : St) : Prop := ∃ n, x = .al n ∧ n < s.als.size
theorem heap (C : Case) (quals : List (Nat × String)) (gen : Bool) (n : Nat) : Heap (level C quals gen (n + 1)) IsAl where
  newAl r s := ⟨⟨_, rfl, by show s.als.size < (s.als.push r).size; simp⟩, at_push⟩
  putAl x v s := by rintro ⟨n, rfl, h⟩; exact ⟨⟨n, rfl, by show n < (s.als.setIfInBounds n v).size; rw [size_set]; exact h⟩, at_set h⟩
  newTuple l s := by
    show itemsOf (newTup l s).1 (newTup l s).2 = l
    unfold newTup; by_cases e : l = []
    · rw [if_pos e, e]; rfl
    · rw [if_neg e]; exact at_push

/-- typing as it is, and `F(0)`, which raises at its first call and then gives a class; it stands in the statement `type A = F(0)` in a function f. -/
def Wt : World V X St := level { evs := #[⟨[.exc "Boom", .val (.ty "int")], none⟩] } [(0, "f.<locals>.A")] true 2
/-- A = TypeAliasType('A', int), with nothing else -/
theorem made : ∃ x s', Gives (fns.new Wt (.str "A") (.ty "int") none none) {} (.ok x, s') ∧ Gives (fns.value Wt x) s' (.ok (.ty "int"), s') ∧ Gives (fns.module Wt x) s' (.ok (.str "m"), s') := by
  obtain ⟨x, s', a, _, _, b, c, _⟩ := deep.plain Wt (heap _ _ _ _) (.str "A") (.ty "int") {} rfl
  exact ⟨x, s', a, b, c⟩
/-- `type A = F(0)`: nothing is called; the first `A.__value__` raises, the second one calls again, the third one does not. -/
theorem lazily : ∃ x s1 s2 s3 e, Gives (fns.make Wt (.str "A") .none (.f 0)) {} (.ok x, s1) ∧ s1.log = #[] ∧ Gives (fns.repr Wt x) s1 (.ok (.str "f.<locals>.A"), s1) ∧ Gives (fns.value Wt x) s1 (.error e, s2) ∧ Gives (fns.value Wt x) s2 (.ok (.ty "int"), s3) ∧ Gives (fns.value Wt x) s3 (.ok (.ty "int"), s3) ∧ s3.log = #["call f0", "call f0"] :=
  ⟨.al 0, _, _, _, _, ⟨9, rfl⟩, rfl, ⟨9, rfl⟩, ⟨9, rfl⟩, ⟨9, rfl⟩, ⟨9, rfl⟩, rfl⟩
/-- `class C[T, *Ts]`: the base is Generic[T, typing.Unpack[Ts]]. -/
theorem unpacked : ∃ t s1, Gives (fns.subscriptGeneric Wt (.t 1)) { tvs := #[⟨.str "T", none, none, none, none, none, none, false, false, true⟩], pss := #[(.ty "typing.TypeVarTuple", ⟨.str "Ts", none, none, none, false, false, true⟩)], tups := #[[.x 0, .p 0]] } (.ok (.ga .generic t), s1) ∧ itemsOf t s1 = [.x 0, .unp (.p 0)] :=
  ⟨.t 2, _, ⟨30, rfl⟩, rfl⟩
end PyLean.CoreLibs.Tal.Real
