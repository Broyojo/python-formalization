import PyLean.CoreLibs.Tva.Deep
import PyLean.CoreLibs.Tva.Real

/-! The world of the difftest is one that the laws of Deep are about, whatever its objects and evaluators do. -/

namespace PyLean.CoreLibs.Tva.Real

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt PyLean.CoreLibs.Tva

def IsT (x : V) (s : St) : Prop := ∃ n, x = .x n ∧ n < s.tvs.size
def IsP (x : V) (s : St) : Prop := ∃ n, x = .p n ∧ n < s.pss.size
def IsA (x : V) (s : St) : Prop := ∃ n, x = .at n ∧ n < s.ats.size
def IsU (x : V) (s : St) : Prop := x = .t 0 ∨ ∃ n, x = .t (n + 1) ∧ n < s.tups.size
theorem at_push {α : Type} {a : Array α} {x d : α} : (a.push x).getD a.size d = x := by simp [Array.getD]
theorem at_set {α : Type} {a : Array α} {n : Nat} {x d : α} (h : n < a.size) : (a.setIfInBounds n x).getD n d = x := by simp [Array.getD, h]
theorem at_old {α : Type} {a : Array α} {n : Nat} {x d : α} (h : n < a.size) : (a.push x).getD n d = a.getD n d := by
  have g : n < a.size + 1 := by omega
  simp [Array.getD, h, g, Array.getElem_push_lt]
theorem size_set {α : Type} {a : Array α} {n : Nat} {x : α} : (a.setIfInBounds n x).size = a.size := by simp

theorem heap0 (C : Case) (W : World V X St) : Heap (level.base C W) IsT IsP IsA IsU where
  newTv r s := ⟨⟨_, rfl, by show s.tvs.size < (s.tvs.push r).size; simp⟩, at_push, fun t u => ⟨u, rfl⟩⟩
  putTv x v s := by rintro ⟨n, rfl, h⟩; exact ⟨⟨n, rfl, by show n < (s.tvs.setIfInBounds n v).size; rw [size_set]; exact h⟩, at_set h⟩
  typeTv x s := by rintro ⟨n, rfl, h⟩; rfl
  newPs t r s := by
    have e : (s.pss.push (t, r)).getD s.pss.size ps0 = (t, r) := at_push
    exact ⟨⟨_, rfl, by show s.pss.size < (s.pss.push (t, r)).size; simp⟩, congrArg Prod.snd e, congrArg Prod.fst e⟩
  putPs x v s := by
    rintro ⟨n, rfl, h⟩
    have e : (s.pss.setIfInBounds n ((psOf (.p n) s).1, v)).getD n ps0 = ((psOf (.p n) s).1, v) := at_set h
    exact ⟨⟨n, rfl, by show n < (s.pss.setIfInBounds n _).size; rw [size_set]; exact h⟩, congrArg Prod.snd e⟩
  moduleT x m s h := ⟨_, rfl, h, rfl, fun _ _ => rfl⟩
  moduleP x m s h := ⟨_, rfl, h, rfl⟩
  newTuple l s := by
    show IsU (newTup l s).1 (newTup l s).2 ∧ itemsOf (newTup l s).1 (newTup l s).2 = l
    unfold newTup; by_cases e : l = []
    · rw [if_pos e, e]; exact ⟨.inl rfl, rfl⟩
    · rw [if_neg e]; exact ⟨.inr ⟨_, rfl, by show s.tups.size < (s.tups.push l).size; simp⟩, at_push⟩
  newConst v s := at_push
  newAttr t o s := by
    have e : (s.ats.push (t, o)).getD s.ats.size (.none, .none) = (t, o) := at_push
    refine ⟨⟨_, rfl, by show s.ats.size < (s.ats.push (t, o)).size; simp⟩, congrArg Prod.snd e, congrArg Prod.fst e, ?_⟩
    rintro x ⟨n, rfl, h⟩
    have g : (s.ats.push (t, o)).getD n (.none, .none) = s.ats.getD n (.none, .none) := at_old h
    exact ⟨fun q => by have := V.at.inj q; omega, congrArg Prod.snd g, congrArg Prod.fst g⟩
  three := ⟨fun h => absurd (show V.ty "typing.TypeVar" = V.ty "typing.ParamSpec" from h) (by decide), fun h => absurd (show V.ty "typing.TypeVar" = V.ty "typing.TypeVarTuple" from h) (by decide), fun h => absurd (show V.ty "typing.ParamSpec" = V.ty "typing.TypeVarTuple" from h) (by decide)⟩
theorem heap (C : Case) : ∀ n, Heap (level C n) IsT IsP IsA IsU
  | 0 => heap0 C _
  | n + 1 => heap0 C _

/-- The module typing as it is, and an evaluator that gives a class -/
def Wt : World V X St := level { evs := #[⟨[.val (.ty "int")], none⟩] } 2
/-- T = TypeVar('T', bound='X'): the bound is ForwardRef('X'), which evaluate_bound(1) gives too. -/
theorem forward : ∃ x s', Gives (fns.typevarNew Wt (.str "T") [] (some (.str "X")) none none none none) {} (.ok x, s') ∧ Gives (fns.typevarBound Wt x) s' (.ok (.fr "X"), s') ∧ ∃ c s2, Gives (fns.typevarEvBound Wt x) s' (.ok c, s2) ∧ Gives (fns.constCall Wt c [.i 1] []) s2 (.ok (.fr "X"), s2) := by
  obtain ⟨x, s', a, b, c, s2, d, e⟩ := deep.bounded Wt (heap _ _) (.str "T") (.str "X") (.fr "X") {} {} rfl nofun ⟨0, rfl⟩
  exact ⟨x, s', a, b, c, s2, d, e (.i 1) 1 rfl (by decide) (by decide) (by decide)⟩
/-- `[T: A()]`: the first `T.__bound__` calls A, and the second one does not. -/
theorem lazily : ∃ x s1 s2, Gives (fns.makeTypevar Wt (.str "T") (some (.f 0)) none) {} (.ok x, s1) ∧ Gives (fns.typevarBound Wt x) s1 (.ok (.ty "int"), s2) ∧ Gives (fns.typevarBound Wt x) s2 (.ok (.ty "int"), s2) ∧ s2.log = #["call f0"] := ⟨.x 0, _, _, ⟨0, rfl⟩, ⟨0, rfl⟩, ⟨0, rfl⟩, rfl⟩
/-- `==` of P with itself is True and changes nothing, so P.args == P.args is True. -/
theorem same_args (n : Nat) (s : St) : ∃ a s1 b s2, Gives (fns.paramspecArgs Wt (.p n)) s (.ok a, s1) ∧ Gives (fns.paramspecArgs Wt (.p n)) s1 (.ok b, s2) ∧ a ≠ b ∧ Gives (fns.attrCompare Wt a b .eq) s2 (.ok (.b true), s2) := by
  obtain ⟨a, s1, b, s2, h1, h2, h3, _, _, h⟩ := deep.args Wt (heap _ _) (.p n) s
  exact ⟨a, s1, b, s2, h1, h2, h3, h _ _ (by simp [Wt, level, level.base, richCompare, ret, num])⟩
end PyLean.CoreLibs.Tva.Real
