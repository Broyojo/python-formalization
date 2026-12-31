import PyLean.CoreLibs.Gal.Real
import PyLean.CoreLibs.Gal.Deep

/-! The hypotheses of the laws of Gal/Deep.lean hold in the world of the difftest, and some plain programs run there. -/

namespace PyLean.CoreLibs.Gal.Real
open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt PyLean.CoreLibs.Gal

/-- The objects that are there: those without a number always are; a tuple or a list is one when it is no instance of a subclass. -/
def old (x : V) (s : St) : Prop := match x with | .t n => n < s.tups.size ∧ (s.tups.getD n ([], false)).2 = false | .l n => n < s.lists.size ∧ (s.lists.getD n ([], false)).2 = false | .a n => n < s.als.size | .it n => n < s.its.size | _ => True
theorem push_lt {α : Type} {l : Array α} {n : Nat} {x d : α} (h : n < l.size) : (l.push x).getD n d = l.getD n d := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_push, ite_eq_right (by omega)]
theorem push_new {α : Type} {l : Array α} {x d : α} : (l.push x).getD l.size d = x := by rw [Array.getD_eq_getD_getElem?, Array.getElem?_push, ite_eq_left rfl]; rfl
theorem mod_at {α : Type} {l : Array α} {n : Nat} {f : α → α} {d : α} (h : n < l.size) : (l.modify n f).getD n d = f (l.getD n d) := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_modify, ite_eq_left rfl, Array.getElem?_eq_getElem h]; rfl
theorem mod_ne {α : Type} {l : Array α} {n m : Nat} {f : α → α} {d : α} (h : n ≠ m) : (l.modify n f).getD m d = l.getD m d := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_modify, ite_eq_right h]
section
variable (os : Array Obj) (W : World V X St) (bare : Bool) (pv : V → List V)
theorem kept_ga {n : Nat} {s t : St} (l : n < t.als.size) (e : gaOf (.a n) t = gaOf (.a n) s) : Kept (world os W bare) old pv (.a n) s t :=
  ⟨l, rfl, rfl, rfl, rfl, rfl, congrArg Ga.origin e, congrArg Ga.args e, congrArg Ga.starred e, .inl (congrArg Ga.params e)⟩
theorem heap : Heap (world os W bare) old pv where
  tuple := by
    rintro l s _ _ ⟨⟩
    refine ⟨fun x h => ?_, ⟨by show s.tups.size < (s.tups.push _).size; rw [Array.size_push]; omega, by show ((s.tups.push (l, false)).getD s.tups.size ([], false)).2 = false; rw [push_new]⟩, rfl, by show ((s.tups.push (l, false)).getD s.tups.size ([], false)).1 = l; rw [push_new]⟩
    cases x <;> first | exact ⟨h, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, .inl rfl⟩ | (obtain ⟨h, f⟩ : _ < s.tups.size ∧ _ := h; refine ⟨⟨by show _ < (s.tups.push _).size; rw [Array.size_push]; omega, by show ((s.tups.push (l, false)).getD _ ([], false)).2 = _; rw [push_lt h]; exact f⟩, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, .inl rfl⟩; show ((s.tups.push (l, false)).getD _ ([], false)).1 = _; rw [push_lt h]; rfl)
  list := by
    rintro l s _ _ ⟨⟩
    refine ⟨fun x h => ?_, ⟨by show s.lists.size < (s.lists.push _).size; rw [Array.size_push]; omega, by show ((s.lists.push (l, false)).getD s.lists.size ([], false)).2 = false; rw [push_new]⟩, rfl, rfl, by show ((s.lists.push (l, false)).getD s.lists.size ([], false)).1 = l; rw [push_new]⟩
    cases x <;> first | exact ⟨h, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, .inl rfl⟩ | (obtain ⟨h, f⟩ : _ < s.lists.size ∧ _ := h; refine ⟨⟨by show _ < (s.lists.push _).size; rw [Array.size_push]; omega, by show ((s.lists.push (l, false)).getD _ ([], false)).2 = _; rw [push_lt h]; exact f⟩, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, .inl rfl⟩; show ((s.lists.push (l, false)).getD _ ([], false)).1 = _; rw [push_lt h]; rfl)
  alias := by
    rintro k g s _ _ ⟨⟩
    refine ⟨fun x h => ?_, by show s.als.size < (s.als.push _).size; rw [Array.size_push]; omega, rfl, by show ((s.als.push _).getD s.als.size ("", noGa)).2 = g; rw [push_new]⟩
    cases x <;> first | exact ⟨h, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, .inl rfl⟩ | (have h : _ < s.als.size := h; refine kept_ga os W bare pv (by show _ < (s.als.push _).size; rw [Array.size_push]; omega) ?_; show ((s.als.push _).getD _ ("", noGa)).2 = _; rw [push_lt h]; rfl)
  params a p s h i op tp ip := by
    cases a with
    | a n =>
      have h : n < s.als.size := h
      have e : gaOf (.a n) ((world os W bare).putParams (.a n) p s) = { gaOf (.a n) s with params := some p } := by show ((s.als.modify _ _).getD _ ("", noGa)).2 = _; rw [mod_at h]; rfl
      have z : ∀ {f}, (s.als.modify n f).size = s.als.size := Array.size_modify
      refine ⟨e, fun x o => ?_⟩
      cases x with
      | a m =>
        by_cases c : n = m
        · subst c
          refine ⟨by show n < (s.als.modify _ _).size; rw [z]; exact h, rfl, rfl, rfl, rfl, rfl, by have := congrArg Ga.origin e; exact this, by have := congrArg Ga.args e; exact this, by have := congrArg Ga.starred e; exact this, .inr ⟨p, congrArg Ga.params e, ?_, tp, ?_⟩⟩
          · cases p <;> first | exact op | cases tp
          · cases p <;> first | exact ip | cases tp
        · exact kept_ga os W bare pv (by show m < (s.als.modify _ _).size; rw [z]; exact o) (by show ((s.als.modify _ _).getD _ ("", noGa)).2 = _; rw [mod_ne c]; rfl)
      | _ => exact ⟨o, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, .inl rfl⟩
    | _ => cases i
  iter := by
    rintro a s _ _ ⟨⟩
    refine ⟨fun x h => ?_, by show (s.its.push (some a)).getD s.its.size Option.none = _; rw [push_new]⟩
    cases x <;> first | exact ⟨h, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, .inl rfl⟩ | (have h : _ < s.its.size := h; exact ⟨by show _ < (s.its.push _).size; rw [Array.size_push]; omega, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, .inl rfl⟩)
  used i a s h := by
    cases i with
    | it n =>
      have h : s.its.getD n Option.none = some a := h
      have l : n < s.its.size := by
        rcases Nat.lt_or_ge n s.its.size with g | g
        · exact g
        · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none g] at h; cases h
      refine ⟨by show (s.its.modify n _).getD n Option.none = _; rw [mod_at l], fun x h => ?_⟩
      cases x <;> first | exact ⟨h, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, .inl rfl⟩ | (have h : _ < s.its.size := h; exact ⟨by show _ < (s.its.modify _ _).size; rw [Array.size_modify]; exact h, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, .inl rfl⟩)
    | _ => cases h
  stays _ _ _ i h := by cases i <;> exact ⟨h, fun _ => h⟩
end

section
variable (os : Array Obj) (W0 : World V X St) (bare : Bool) (pv : V → List V)
/-- The aliases in aliases are in a world that is like the one around them. -/
abbrev one : World V X St := world os W0 bare
abbrev two : World V X St := world os (one os W0 bare) bare
/-- What is there does not depend on the world of the aliases inside. -/
theorem view {W1 W2 : World V X St} {s t : St} (h : Later (world os W1 bare) old pv s t) : Later (world os W2 bare) old pv s t := fun x o => let k := h x o; ⟨k.old, k.type, k.tuple, k.list, k.items, k.alias, k.origin, k.args, k.starred, k.params⟩
theorem fit_view {W1 W2 : World V X St} {s : St} : ∀ {q : List (V → St → Prop)} {l : List V}, Fit (world os W1 bare) old pv s q l → Fit (world os W2 bare) old pv s q l
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨a, b⟩ => ⟨fun t h => a t (view os bare pv h), fit_view b⟩

/-! #### Type variables -/
/-- A class has no type variables, a TypeVar, a TypeVarTuple and a ParamSpec is one, `*Ts` has Ts, and None, `...`, int, str and functions have none. -/
theorem vars (s : St) (n : Nat) : (∀ t, Vars (one os W0 bare) old pv s (n + 1) (.ty t) []) ∧ (∀ k, Vars (one os W0 bare) old pv s (n + 1) (.tv k) [.tv k] ∧ Vars (one os W0 bare) old pv s (n + 1) (.tvt k) [.tvt k] ∧ Vars (one os W0 bare) old pv s (n + 1) (.ps k) [.ps k] ∧ Vars (one os W0 bare) old pv s (n + 1) (.unp k) [.tvt k]) ∧
    ∀ x, x = .none ∨ x = .ell ∨ (∃ k, x = .i k) ∨ (∃ t, x = .str t) ∨ (∃ k, x = .fn k) → Vars (one os W0 bare) old pv s (n + 1) x [] := by
  refine ⟨fun t => ⟨trivial, .inl ⟨rfl, rfl⟩⟩, fun k => ⟨⟨trivial, .inr ⟨rfl, .inl ⟨fun _ _ => rfl, rfl⟩⟩⟩, ⟨trivial, .inr ⟨rfl, .inl ⟨fun _ _ => rfl, rfl⟩⟩⟩, ⟨trivial, .inr ⟨rfl, .inl ⟨fun _ _ => rfl, rfl⟩⟩⟩, ⟨trivial, .inr ⟨rfl, .inr ⟨fun _ _ => rfl, .inl fun s _ => ?_⟩⟩⟩⟩, fun x h => ?_⟩
  · obtain ⟨h, _, t, i⟩ := (heap os W0 bare pv).tuple [.tvt k] s _ _ rfl
    exact ⟨_, _, rfl, h, t, i⟩
  · rcases h with rfl | rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> exact ⟨trivial, .inr ⟨rfl, .inr ⟨fun _ _ => rfl, .inr ⟨fun _ _ => rfl, .inl ⟨rfl, rfl, rfl⟩⟩⟩⟩⟩
/-- The items of a list that is there, by iteration -/
theorem seq_list {k : Nat} {s : St} (o : old (.l k) s) : ∀ t, Later (one os W0 bare) old pv s t → (one os W0 bare).seq (.l k) t = (.ok ((one os W0 bare).items (.l k) s), t) := fun t h => by
  have q := h _ o
  show (if isSub (.l k) t = true then _ else (Except.ok (tupOf (.l k) t), t)) = _
  rw [ite_eq_right (by rw [show isSub (.l k) t = false from q.old.2]; decide), show tupOf (.l k) t = tupOf (.l k) s from q.items]; rfl
/-- A tuple and a list have those of their items. -/
theorem vars_box (s : St) (n : Nat) (x : V) (c : (∃ k, x = .t k) ∨ ∃ k, x = .l k) (o : old x s) (r : List (List V)) (e : Each (Vars (one os W0 bare) old pv s n) (tupOf x s) r) : Vars (one os W0 bare) old pv s (n + 1) x r.flatten := by
  rcases c with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨o, .inr ⟨rfl, .inr ⟨fun _ _ => rfl, .inr ⟨fun _ _ => rfl, .inr ⟨.inl rfl, nofun, r, e, rfl⟩⟩⟩⟩⟩
  · exact ⟨o, .inr ⟨rfl, .inr ⟨fun _ _ => rfl, .inr ⟨fun _ _ => rfl, .inr ⟨.inr rfl, fun _ => seq_list os W0 bare pv o, r, e, rfl⟩⟩⟩⟩⟩
/-- An alias of a class whose parameters are not made: pv has the type variables of its arguments. -/
theorem ready {n k : Nat} {s : St} (l : n < 60) (np : (gaOf (.a k) s).params = Option.none) (og : old (gaOf (.a k) s).args s) (g : ∃ j, (gaOf (.a k) s).args = .t j) (r : List (List V)) (e : Each (Vars (one os W0 bare) old pv s n) (tupOf (gaOf (.a k) s).args s) r) (h : pv (.a k) = fresh [] r.flatten) : Ready (one os W0 bare) old pv n (.a k) s := by
  obtain ⟨j, g⟩ := g
  refine .inr ⟨rfl, np, og, fun c => ?_, fun k s h => ?_, r, e, h⟩
  · have c : (match (gaOf (.a k) s).args with | .l _ => true | _ => false) = true := c
    rw [g] at c; cases c
  · show (if k < 60 then ret () else err _ _) s = _; rw [ite_eq_left (by omega)]; rfl
/-- a.__parameters__ for an alias a inside, whose parameters are made or not -/
theorem params_two {n k : Nat} {s : St} (l : n < 5000) (o : old (.a k) s) (rd : Ready (one os W0 bare) old pv n (.a k) s) : ∃ p s1, (two os W0 bare).getOpt (.a k) "__parameters__" s = (.ok (some p), s1) ∧ Later (one os W0 bare) old pv s s1 ∧ old p s1 ∧ (one os W0 bare).isTuple p s1 = true ∧ tupOf p s1 = pv (.a k) := by
  obtain ⟨p, s1, h1, o1, t1, i1, _, _, r⟩ := params_run (heap os W0 bare pv) n _ s o rd
  refine ⟨p, s1, ?_, h1, o1, t1, i1⟩
  show thn (runOp (fns.parameters (one os W0 bare) (.a k))) (fun v => ret (some v)) s = _
  unfold thn runOp; rw [show (fns.parameters (one os W0 bare) (.a k)).run 5000 s = _ from r 5000 l]; rfl
/-- The classes whose attributes are asked for in the place of those of the alias: KP has the names of a type variable. -/
def Plain (o : V) : Prop := ∃ t, o = .ty t ∧ t ≠ "KP"
theorem own_none {n : String} {o : V} (c : Plain o) (h : n = "__typing_subst__" ∨ n = "__typing_is_unpacked_typevartuple__") (s : St) : (one os W0 bare).getOpt o n s = (.ok Option.none, s) := by
  obtain ⟨t, rfl, ne⟩ := c
  rcases h with rfl | rfl
  · show attr os W0 (.ty t) "__typing_subst__" s = _
    simp [attr, ret]
  · show attr os W0 (.ty t) "__typing_is_unpacked_typevartuple__" s = _
    simp [attr, ret]
theorem alias_none {n : String} {k : Nat} {s : St} (c : Plain (gaOf (.a k) s).origin) (h : n = "__typing_subst__" ∨ n = "__typing_is_unpacked_typevartuple__") : (two os W0 bare).getOpt (.a k) n s = (.ok Option.none, s) := by
  have e := own_none os W0 bare c h s
  rcases h with rfl | rfl <;> exact e
/-- An alias of a class, such as list[T], has the type variables pv of it, made or not. -/
theorem vars_alias {n m k : Nat} {s : St} (l : n < 5000) (o : old (.a k) s) (c : Plain (gaOf (.a k) s).origin) (rd : Ready (one os W0 bare) old pv n (.a k) s) : Vars (two os W0 bare) old pv s (m + 1) (.a k) (pv (.a k)) := by
  refine ⟨o, .inr ⟨rfl, .inr ⟨fun t h => ?_, .inl fun t h => ?_⟩⟩⟩
  · have q := h _ o
    have c : Plain (gaOf (.a k) t).origin := by rw [show (gaOf (.a k) t).origin = _ from q.origin]; exact c
    show thn ((two os W0 bare).getOpt (.a k) "__typing_subst__") _ t = _
    unfold thn; rw [alias_none os W0 bare c (.inl rfl)]; rfl
  · have h' := view (W2 := W0) os bare pv h
    obtain ⟨p, s1, e, h1, _, t1, i1⟩ := params_two os W0 bare pv l (h' _ o).old (rd.later h' o)
    exact ⟨p, s1, e, view os bare pv h1, t1, i1⟩

/-! #### Values -/
/-- One argument that stands for itself: a class, None, `...`, an int, a str, a type variable, a function, or an alias without a star -/
def Single (v : V) (s : St) : Prop := match v with | .ty _ | .none | .ell | .i _ | .str _ | .tv _ | .tvt _ | .ps _ | .fn _ => True | .a _ => (gaOf v s).starred = false | _ => False
theorem single_args {v : V} {s : St} (h : Single v s) : (two os W0 bare).getOpt v "__typing_unpacked_tuple_args__" s = (.ok Option.none, s) ∨ (two os W0 bare).getOpt v "__typing_unpacked_tuple_args__" s = (.ok (some .none), s) := by
  cases v with
  | a k =>
    have e : (tupleArgs_ (one os W0 bare) (.a k)).run 5000 s = some (.ok .none, s) := by
      unfold tupleArgs_ withS; dsimp only
      rw [ite_eq_right (by rw [show ((one os W0 bare).alias (.a k) s).starred = false from h]; exact fun c => nomatch c.1)]; rfl
    refine .inr ?_
    show thn (runOp (tupleArgs_ (one os W0 bare) (.a k))) (fun v => ret (some v)) s = _
    unfold thn runOp; rw [e]; rfl
  | ty t => 
    left; show attr os (one os W0 bare) (.ty t) "__typing_unpacked_tuple_args__" s = _
    by_cases c : t = "KP"
    · subst c; rfl
    · simp [attr, ret]
  | _ => first | exact .inl rfl | exact h.elim
theorem single_type {v : V} {s : St} (h : Single v s) : (two os W0 bare).isType v s = true ∨ (two os W0 bare).isType v s = false := by cases v <;> simp
theorem single_splits {v : V} {s : St} (h : Single v s) : Splits (two os W0 bare) s v [v] := by
  cases c : (two os W0 bare).isType v s
  · refine .inr ⟨c, Option.none, fun f => ?_, fun _ => ?_, .inr ⟨nofun, rfl⟩⟩
    · cases v <;> first | (cases f.1; done) | (have g := f.2.1; rw [show ((two os W0 bare).alias _ s).starred = false from h] at g; cases g)
    · rcases single_args os W0 bare h with e | e
      · exact .inl ⟨e, nofun⟩
      · exact .inr ⟨e, rfl⟩
  · exact .inl ⟨c, rfl⟩
/-- What a description that only single arguments fit says -/
def Singles (V : List (V → St → Prop)) : Prop := ∀ P ∈ V, ∀ v s, P v s → Single v s
theorem Fit.all {W : World V X St} {s : St} {R : V → St → Prop} : ∀ {q : List (V → St → Prop)} {l : List V}, Fit W old pv s q l → (∀ P ∈ q, ∀ v s, P v s → R v s) → ∀ v ∈ l, R v s
  | [], [], _, _, _, m => nomatch m
  | P :: q, x :: l, ⟨a, b⟩, h, v, m => by
    rcases List.mem_cons.1 m with rfl | m
    · exact h P List.mem_cons_self _ _ (a s .refl)
    · exact Fit.all b (fun P m => h P (List.mem_cons_of_mem _ m)) v m
theorem splits_all {s : St} : ∀ {l : List V}, (∀ v ∈ l, Single v s) → Each (Splits (two os W0 bare) s) l (l.map fun v => [v])
  | [], _ => trivial
  | _ :: _, h => ⟨single_splits os W0 bare (h _ List.mem_cons_self), splits_all fun v m => h v (List.mem_cons_of_mem _ m)⟩
theorem flatten_ones : ∀ l : List V, (l.map fun v => [v]).flatten = l
  | [] => rfl
  | x :: l => congrArg (x :: ·) (flatten_ones l)
/-- What an alias self asks its own `__parameters__` for from a method of a type variable -/
theorem paramsOf_two {n k : Nat} {s : St} (l : n < 5000) (o : old (.a k) s) (rd : Ready (one os W0 bare) old pv n (.a k) s) : ∃ s1, paramsOf os (one os W0 bare) (.a k) s = (.ok (pv (.a k)), s1) ∧ Later (one os W0 bare) old pv s s1 := by
  obtain ⟨p, s1, e, h1, _, _, i⟩ := params_two os W0 bare pv l o rd
  refine ⟨s1, ?_, h1⟩
  unfold paramsOf thn; rw [show attr os (one os W0 bare) (.a k) "__parameters__" s = _ from e]
  show (Except.ok (tupOf p s1), s1) = _; rw [i]
/-- A TypeVar whose place there are arguments for leaves them as they are; self is the alias, whose type variables are pv. -/
theorem step_tv {n k j : Nat} {s : St} (l : n < 5000) (o : old (.a k) s) (rd : Ready (one os W0 bare) old pv n (.a k) s) (m : V.tv j ∈ pv (.a k)) {Vs : List (V → St → Prop)} (len : (pv (.a k)).idxOf (.tv j) < Vs.length) : Step (two os W0 bare) old pv s (.a k) (.tv j) Vs Vs := by
  intro t h
  refine .inr ⟨.m true (.tv j), nofun, rfl, fun i oi ti f => ?_⟩
  have h' := view (W2 := W0) os bare pv h
  obtain ⟨s1, e, h1⟩ := paramsOf_two os W0 bare pv l (h' _ o).old (rd.later h' o)
  have q := h1 i oi
  refine ⟨i, s1, ?_, view os bare pv h1, q.old, q.tuple.trans ti, by rw [show (two os W0 bare).items i s1 = _ from q.items]; exact f.later (view os bare pv h1)⟩
  show tvPrep os (one os W0 bare) (.tv j) (.a k) i t = _
  unfold tvPrep thn; rw [e]
  have li : (tupOf i s1).length = Vs.length := by rw [show tupOf i s1 = tupOf i t from q.items]; exact f.len
  show (if V.tv j ∉ pv (.a k) then _ else if (pv (.a k)).idxOf (.tv j) < (tupOf i s1).length then _ else _) = _
  rw [ite_eq_right (by simpa using m), ite_eq_left (by rw [li]; exact len)]
theorem idx_at {x : V} {b : List V} : ∀ a : List V, x ∉ a → (a ++ x :: b).idxOf x = a.length
  | [], _ => by simp
  | y :: a, h => by
    have ne : y ≠ x := fun e => h (e ▸ List.mem_cons_self)
    rw [List.cons_append, List.idxOf_cons, show (y == x) = false by simpa using ne, idx_at a fun m => h (List.mem_cons_of_mem _ m)]; rfl
theorem fill_none {s : St} : ∀ (l : List V) (k : Nat), (∀ v ∈ l, Single v s) → fillOf os (one os W0 bare) l k Option.none s = (.ok Option.none, s)
  | [], _, _ => rfl
  | x :: l, k, h => by
    have ih := fill_none l (k + 1) fun v m => h v (List.mem_cons_of_mem _ m)
    have e := single_args os W0 bare (h x List.mem_cons_self)
    unfold fillOf
    split
    · exact ih
    · rw [ite_eq_right Bool.false_ne_true]; unfold thn
      rcases e with e | e <;> rw [show attr os (one os W0 bare) x "__typing_unpacked_tuple_args__" s = _ from e] <;> exact ih
/-- A TypeVarTuple, the only one, makes one tuple of the arguments that the parameters before and behind it leave. -/
theorem step_tvt {n k j : Nat} {s : St} (l : n < 5000) (o : old (.a k) s) (rd : Ready (one os W0 bare) old pv n (.a k) s) {a b : List V} (pe : pv (.a k) = a ++ .tvt j :: b) (na : V.tvt j ∉ a) (nb : ∀ i, V.tvt i ∉ b) {A M B : List (V → St → Prop)} (la : A.length = a.length) (lb : B.length = b.length) (si : Singles (A ++ M ++ B)) :
    Step (two os W0 bare) old pv s (.a k) (.tvt j) (A ++ M ++ B) (A ++ [Box (two os W0 bare) old pv true M] ++ B) := by
  intro t h
  refine .inr ⟨.m true (.tvt j), nofun, rfl, fun i oi ti f => ?_⟩
  have h' := view (W2 := W0) os bare pv h
  obtain ⟨s1, e, h1⟩ := paramsOf_two os W0 bare pv l (h' _ o).old (rd.later h' o)
  have q := h1 i oi
  have h1' := view (W2 := one os W0 bare) os bare pv h1
  have f1 : Fit (two os W0 bare) old pv s1 (A ++ M ++ B) (tupOf i s1) := by rw [show tupOf i s1 = tupOf i t from q.items]; exact f.later h1'
  have hl := f1.len; simp only [List.length_append] at hl
  have id : (pv (.a k)).idxOf (.tvt j) = a.length := by rw [pe, idx_at a na]
  have me : V.tvt j ∈ pv (.a k) := by rw [pe]; simp
  have pl : (pv (.a k)).length = a.length + b.length + 1 := by rw [pe]; simp; omega
  have dr : (pv (.a k)).drop (a.length + 1) = b := by rw [pe]; simp
  obtain ⟨h2, o2, t2, i2⟩ := (heap os (one os W0 bare) bare pv).tuple (((tupOf i s1).take (A.length + M.length)).drop A.length) s1 _ _ rfl
  obtain ⟨h3, o3, t3, i3⟩ := (heap os (one os W0 bare) bare pv).tuple ((tupOf i s1).take A.length ++ [(mkTup (((tupOf i s1).take (A.length + M.length)).drop A.length) s1).1] ++ (tupOf i s1).drop (A.length + M.length)) (mkTup (((tupOf i s1).take (A.length + M.length)).drop A.length) s1).2 _ _ rfl
  refine ⟨_, _, ?_, h1'.trans (h2.trans h3), o3, t3, ?_⟩
  · show tvtPrep os (one os W0 bare) (.tvt j) (.a k) i t = _
    unfold tvtPrep thn; rw [e]; dsimp only
    rw [ite_eq_right (by simpa using me), id, dr, ite_eq_right (by
      intro c; obtain ⟨x, m, e⟩ := List.any_eq_true.1 c; cases x <;> first | exact absurd m (nb _) | exact Bool.false_ne_true e)]
    rw [fill_none os W0 bare _ _ (Fit.all pv f1 si)]; dsimp only
    rw [pl, ite_eq_right (by intro c; have := c.2; omega)]
    have e1 : (tupOf i s1).length - (a.length + b.length + 1 - a.length - 1) = A.length + M.length := by omega
    have e2 : a.length + b.length + 1 - (a.length + b.length + 1 - a.length - 1) - a.length - a.length - 1 = 0 := by omega
    rw [e1, e2, Nat.sub_self, ← la]; simp only [List.replicate_zero, List.append_nil]; rfl
  · have fA : Fit (two os W0 bare) old pv s1 A ((tupOf i s1).take A.length) := by
      have g := f1.take A.length; rwa [List.append_assoc, List.take_left] at g
    have fB : Fit (two os W0 bare) old pv s1 B ((tupOf i s1).drop (A.length + M.length)) := by
      have g := f1.drop (A.length + M.length); rw [← List.length_append, List.drop_left, List.length_append] at g; exact g
    have fM : Fit (two os W0 bare) old pv s1 M (((tupOf i s1).take (A.length + M.length)).drop A.length) := by
      have g := (f1.take (A.length + M.length)).drop A.length; rwa [← List.length_append, List.take_left, List.length_append, List.drop_left] at g
    rw [i3]
    refine ((fA.later (h2.trans h3)).app (q' := [Box (two os W0 bare) old pv true M]) (l' := [_]) ?_).app (fB.later (h2.trans h3))
    refine ⟨fun u g => ?_, trivial⟩
    have k2 := (h3.trans g) _ o2
    exact ⟨k2.tuple.trans t2, nofun, by have e := k2.items.trans i2; have z := fM.later (h2.trans (h3.trans g)); rw [← e] at z; exact z⟩
/-- With single arguments the values are what the parameters make of these. -/
theorem values_of {s : St} {self : V} {ps : List V} {Vs V' : List (V → St → Prop)} (si : Singles Vs) (st : Steps (two os W0 bare) old pv s self ps Vs V') : Values (two os W0 bare) old pv s self ps Vs V' :=
  ⟨Vs, fun s _ vs f => ⟨vs.map fun v => [v], splits_all os W0 bare (Fit.all pv f si), by rw [flatten_ones]; exact f⟩, st⟩
theorem steps_app {s : St} {self : V} {U V' : List (V → St → Prop)} {m : List V} : ∀ {l : List V} {Vs : List (V → St → Prop)}, Steps (two os W0 bare) old pv s self l Vs U → Steps (two os W0 bare) old pv s self m U V' → Steps (two os W0 bare) old pv s self (l ++ m) Vs V'
  | [], _, rfl, h => h
  | _ :: _, _, ⟨X, a, b⟩, h => ⟨X, a, steps_app b h⟩
/-- TypeVars leave as many arguments as there are parameters. -/
theorem steps_tv {n k : Nat} {s : St} (l : n < 5000) (o : old (.a k) s) (rd : Ready (one os W0 bare) old pv n (.a k) s) {Vs : List (V → St → Prop)} (len : (pv (.a k)).length ≤ Vs.length) : ∀ m : List V, (∀ q ∈ m, q ∈ pv (.a k) ∧ ∃ j, q = .tv j) → Steps (two os W0 bare) old pv s (.a k) m Vs Vs
  | [], _ => rfl
  | q :: m, h => by
    obtain ⟨a, j, rfl⟩ := h q List.mem_cons_self
    exact ⟨Vs, step_tv os W0 bare pv l o rd a (Nat.lt_of_lt_of_le (List.idxOf_lt_length_iff.2 a) len), steps_tv l o rd len m fun q m => h q (List.mem_cons_of_mem _ m)⟩
/-- One `*Ts` among TypeVars: its value is a new tuple of the arguments that the others leave. -/
theorem steps_tvt {n k j : Nat} {s : St} (l : n < 5000) (o : old (.a k) s) (rd : Ready (one os W0 bare) old pv n (.a k) s) {a b : List V} (pe : pv (.a k) = a ++ .tvt j :: b) (ta : ∀ q ∈ a, ∃ j, q = .tv j) (tb : ∀ q ∈ b, ∃ j, q = .tv j) {A M B : List (V → St → Prop)} (la : A.length = a.length) (lb : B.length = b.length) (si : Singles (A ++ M ++ B))
    (ia : ∀ q ∈ a, (pv (.a k)).idxOf q < (A ++ M ++ B).length) : Steps (two os W0 bare) old pv s (.a k) (a ++ .tvt j :: b) (A ++ M ++ B) (A ++ [Box (two os W0 bare) old pv true M] ++ B) := by
  refine steps_app os W0 bare pv (U := A ++ M ++ B) ?_ ⟨_, step_tvt os W0 bare pv l o rd pe (fun m => by obtain ⟨_, e⟩ := ta _ m; cases e) (fun i m => by obtain ⟨_, e⟩ := tb _ m; cases e) la lb si, steps_tv os W0 bare pv l o rd (by rw [pe]; simp; omega) b fun q m => ⟨by rw [pe]; simp [m], tb q m⟩⟩
  have go : ∀ m : List V, (∀ q ∈ m, q ∈ a) → Steps (two os W0 bare) old pv s (.a k) m (A ++ M ++ B) (A ++ M ++ B) := by
    intro m; induction m with
    | nil => exact fun _ => rfl
    | cons q m ih =>
      intro h; have qa := h q List.mem_cons_self
      obtain ⟨j', rfl⟩ := ta q qa
      exact ⟨_, step_tv os W0 bare pv l o rd (by rw [pe]; simp [qa]) (ia _ qa), ih fun q m => h q (List.mem_cons_of_mem _ m)⟩
  exact go a fun _ m => m

/-! #### What an argument becomes -/
/-- What typing makes of a value of a TypeVar: None is its class, and a str a ForwardRef. -/
def checked (x : V) : V := match x with | .none => .ty "NoneType" | .str s => .fr s | x => x
theorem subst_checked {v : V} {s : St} (h : Single v s) : tvSubst os (one os W0 bare) v s = (.ok (checked v), s) := by
  cases v with
  | a k => 
    show (if (gaOf (.a k) s).starred = true then _ else (Except.ok (V.a k), s)) = _
    rw [ite_eq_right (by rw [show (gaOf (.a k) s).starred = false from h]; decide)]; rfl
  | _ => first | rfl | exact h.elim
/-- A class, None, `...`, an int, a str and a function stay; a TypeVar becomes its value as typing gives it; `*Ts` becomes the items of the value of Ts. -/
theorem becomes (s : St) (self : V) (ps : List V) (n : Nat) (Vs : List (V → St → Prop)) : (∀ x, (∃ t, x = .ty t) ∨ x = .none ∨ x = .ell ∨ (∃ k, x = .i k) ∨ (∃ t, x = .str t) ∨ (∃ k, x = .fn k) → Becomes (two os W0 bare) old pv s self ps (n + 1) Vs x [This x]) ∧
    (∀ k Q, bound ps Vs (.tv k) = some Q → (∀ v s, Q v s → Single v s) → Becomes (two os W0 bare) old pv s self ps (n + 1) Vs (.tv k) [fun r s => ∃ v, Q v s ∧ r = checked v]) ∧
    ∀ k M, bound ps Vs (.tvt k) = some (Box (two os W0 bare) old pv true M) → Becomes (two os W0 bare) old pv s self ps (n + 1) Vs (.unp k) M := by
  refine ⟨fun x h => ?_, fun k Q b si => ⟨trivial, .inr ⟨rfl, .inr ⟨rfl, rfl, false, fun t _ vs f => ⟨.inl ⟨rfl, rfl⟩, ?_⟩⟩⟩⟩, fun k M b => ⟨trivial, .inr ⟨rfl, .inr ⟨rfl, rfl, true, fun t _ vs f => ⟨.inr ⟨.b true, rfl, rfl⟩, ?_⟩⟩⟩⟩⟩
  · rcases h with ⟨t, rfl⟩ | h
    · exact ⟨trivial, .inl ⟨rfl, rfl⟩⟩
    · have key : ∀ x : V, x = .none ∨ x = .ell ∨ (∃ k, x = .i k) ∨ (∃ t, x = .str t) ∨ (∃ k, x = .fn k) → (∀ s, (two os W0 bare).getOpt x "__typing_subst__" s = (.ok Option.none, s) ∧ (two os W0 bare).getOpt x "__parameters__" s = (.ok Option.none, s) ∧ (two os W0 bare).getOpt x "__typing_is_unpacked_typevartuple__" s = (.ok Option.none, s)) ∧ (two os W0 bare).isType x s = false ∧ (two os W0 bare).isTuple x s = false ∧ (two os W0 bare).isList x s = false ∧ old x s := by
        rintro x (rfl | rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩) <;> exact ⟨fun _ => ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, trivial⟩
      obtain ⟨g, a, b, c, d⟩ := key x h
      exact ⟨d, .inr ⟨a, .inr ⟨b, c, false, fun t _ vs _ => ⟨.inl ⟨(g t).2.2, rfl⟩, x, t, .inr ⟨t, (g t).1, .inl ⟨(g t).2.1, rfl⟩⟩, .refl, fun _ => ⟨fun _ _ => rfl, trivial⟩, nofun⟩⟩⟩⟩
  · obtain ⟨v, e, _, q⟩ := f.bound b
    exact ⟨checked v, t, .inl ⟨.m false (.tv k), v, t, rfl, e, subst_checked os W0 bare (si v t (q t .refl))⟩, .refl, fun _ => ⟨fun u h => ⟨v, q u h, rfl⟩, trivial⟩, nofun⟩
  · obtain ⟨v, e, _, q⟩ := f.bound b
    obtain ⟨h1, _, t1, i1⟩ := (heap os (one os W0 bare) bare pv).tuple [.tvt k] t _ _ rfl
    obtain ⟨a, _, c⟩ := q _ h1
    have pk : picked (two os W0 bare) ps vs (mkTup [V.tvt k] t).2 [.tvt k] = tupOf v (mkTup [V.tvt k] t).2 := by
      unfold picked; rw [e]; dsimp only; rw [ite_eq_left ⟨rfl, a⟩]; exact List.append_nil _
    obtain ⟨h2, _, t2, i2⟩ := (heap os (one os W0 bare) bare pv).tuple (tupOf v (mkTup [V.tvt k] t).2) (mkTup [V.tvt k] t).2 _ _ rfl
    refine ⟨_, _, .inr ⟨t, rfl, .inr (.inr ⟨_, _, _, _, rfl, rfl, ?_, rfl, rfl⟩)⟩, ?_, nofun, fun _ => ?_⟩
    · rw [show (two os W0 bare).items (mkTup [V.tvt k] t).1 (mkTup [V.tvt k] t).2 = _ from i1]; exact nofun
    · rw [show (two os W0 bare).items (mkTup [V.tvt k] t).1 (mkTup [V.tvt k] t).2 = _ from i1, pk]; exact h1.trans h2
    · rw [show (two os W0 bare).items (mkTup [V.tvt k] t).1 (mkTup [V.tvt k] t).2 = _ from i1, pk]; exact ⟨rfl, by rw [i2]; exact c.later h2⟩
/-- What comes for the type variables l of an alias inside: the value of each, and itself for one that is no parameter of the alias around it -/
def picks (ps : List V) (Vs : List (V → St → Prop)) (l : List V) : List (V → St → Prop) := l.map fun y => (bound ps Vs y).getD (This y)
theorem bound_none {x : V} {W : World V X St} {s : St} : ∀ {ps : List V} {Vs : List (V → St → Prop)} {vs : List V}, Fit W old pv s Vs vs → bound ps Vs x = Option.none → bound ps vs x = Option.none
  | [], _, _, _, _ => by simp [bound]
  | _ :: _, [], [], _, _ => by simp [bound]
  | p :: ps, P :: Vs, v :: vs, ⟨_, b⟩, e => by
    unfold bound at e ⊢; by_cases c : p = x
    · rw [ite_eq_left c] at e; cases e
    · rw [ite_eq_right c] at e ⊢; exact bound_none b e
theorem picked_tv {ps vs : List V} {Vs : List (V → St → Prop)} {s : St} (f : Fit (two os W0 bare) old pv s Vs vs) : ∀ l : List V, (∀ q ∈ l, ∃ j, q = .tv j) → Fit (two os W0 bare) old pv s (picks ps Vs l) (picked (two os W0 bare) ps vs s l)
  | [], _ => trivial
  | x :: l, h => by
    have ih := picked_tv (ps := ps) f l fun q m => h q (List.mem_cons_of_mem _ m)
    obtain ⟨j, rfl⟩ := h x List.mem_cons_self
    unfold picked picks; rw [List.map_cons]
    cases b : bound ps Vs (.tv j) with
    | none => rw [bound_none pv f b]; exact ⟨fun _ _ => rfl, ih⟩
    | some Q =>
      obtain ⟨v, e, _, q⟩ := f.bound b
      rw [e]; dsimp only; rw [ite_eq_right (fun c => nomatch c.1)]; exact ⟨q, ih⟩
theorem run_op {α : Type} {p : L X St α} {a : α} {s t : St} (h : p.run 5000 s = some (.ok a, t)) : runOp p s = (.ok a, t) := by unfold runOp; rw [h]
theorem item_two (k : Nat) (u : V) (s : St) : (two os W0 bare).getItem (.a k) u s = runOp (getitem_ (one os W0 bare) (.a k) u) s := by
  have e : ∀ p : L X St V, p = getitem_ (one os W0 bare) (.a k) u → runOp p s = runOp (getitem_ (one os W0 bare) (.a k) u) s := fun p h => by rw [h]
  exact e (fns.getitem (one os W0 bare) (.a k) u) rfl
theorem item_run {n m k : Nat} {u r : V} {s t : St} (ln : n < 5000) (lm : m < 5000) (g : ∀ N, n < N → m < N → (getitem_ (one os W0 bare) (.a k) u).run N s = some (.ok r, t)) : (two os W0 bare).getItem (.a k) u s = (.ok r, t) :=
  (item_two os W0 bare k u s).trans (run_op (g 5000 ln lm))
/-- An alias of a class inside, with TypeVars, such as list[T] in dict[str, list[T]]: it becomes the alias that x[values] is, whose parameters are made or not. -/
theorem becomes_alias {n m j k : Nat} {s : St} {self : V} {ps : List V} {Vs V' : List (V → St → Prop)} (ln : n < 5000) (lm : m < 5000) (o : old (.a k) s) (c : Plain (gaOf (.a k) s).origin) (rd : Ready (one os W0 bare) old pv n (.a k) s) (og : old (gaOf (.a k) s).args s) (g : ∃ j, (gaOf (.a k) s).args = .t j)
    (ne : pv (.a k) ≠ []) (tv : ∀ q ∈ pv (.a k), ∃ j, q = .tv j) (va : Values (one os W0 bare) old pv s (.a k) (pv (.a k)) (picks ps Vs (pv (.a k))) V') (len : V'.length = (pv (.a k)).length) {qs} (bc : Each (Becomes (one os W0 bare) old pv s (.a k) (pv (.a k)) m V') (tupOf (gaOf (.a k) s).args s) qs) :
    Becomes (two os W0 bare) old pv s self ps (j + 1) Vs (.a k) [Alias (one os W0 bare) old pv (gaOf (.a k) s).origin (gaOf (.a k) s).starred qs.flatten] := by
  refine ⟨o, .inr ⟨rfl, .inr ⟨rfl, rfl, false, fun t h vs f => ?_⟩⟩⟩
  have h' := view (W2 := W0) os bare pv h
  have q := h' _ o
  have ct : Plain (gaOf (.a k) t).origin := by rw [show (gaOf (.a k) t).origin = _ from q.origin]; exact c
  refine ⟨.inl ⟨alias_none os W0 bare ct (.inr rfl), rfl⟩, ?_⟩
  obtain ⟨p, s1, e, h1, o1, t1, i1⟩ := params_two os W0 bare pv ln q.old (rd.later h' o)
  have h1' := view (W2 := one os W0 bare) os bare pv h1
  obtain ⟨u, s2, mk'⟩ : ∃ u s2, (one os W0 bare).newTuple (picked (two os W0 bare) ps vs s1 (pv (.a k))) s1 = (u, s2) := ⟨_, _, rfl⟩
  obtain ⟨h2, o2, t2, i2⟩ := (heap os W0 bare pv).tuple _ _ _ _ mk'
  have h3 := h'.trans (h1.trans h2)
  have q3 := h3 _ o; have a3 := h3 _ og
  have ea : ((one os W0 bare).alias (.a k) s2).args = (gaOf (.a k) s).args := q3.args
  have eo : ((one os W0 bare).alias (.a k) s2).origin = (gaOf (.a k) s).origin := q3.origin
  have es : ((one os W0 bare).alias (.a k) s2).starred = (gaOf (.a k) s).starred := q3.starred
  have fp : Fit (one os W0 bare) old pv s2 (picks ps Vs (pv (.a k))) (given (one os W0 bare) u s2) := by
    rw [given_tup t2, i2]; exact (fit_view (W2 := W0) os bare pv (picked_tv os W0 bare pv (f.later h1') _ tv)).later h2
  obtain ⟨r, s4, gi, h4, al, _⟩ := getitem_run (heap os W0 bare pv) n m (.a k) _ _ q3.old o2 (rd.later h3 o) (by rw [ea]; exact a3.old) (fun l => by
    obtain ⟨j, g⟩ := g; rw [ea, g] at l; cases l) ne fp (va.later h3) len (qs := qs) (by rw [ea, a3.items]; exact bc.imp fun _ _ w => w.later h3)
  rw [eo, es] at al
  refine ⟨r, s4, .inr ⟨t, alias_none os W0 bare ct (.inl rfl), .inr (.inr ⟨p, s1, u, s2, e, t1, by rw [show (two os W0 bare).items p s1 = _ from i1]; exact ne, by rw [show (two os W0 bare).items p s1 = _ from i1]; exact mk', ?_⟩)⟩, h1'.trans ((view os bare pv h2).trans (view os bare pv h4)), fun _ => ⟨fun u h => al.later (view os bare pv h), trivial⟩, nofun⟩
  exact item_run os W0 bare ln lm gi
/-- A tuple or a list inside becomes a new tuple or list of what its items become. -/
theorem becomes_box {n : Nat} {x self : V} {s : St} (c : (∃ k, x = .t k) ∨ ∃ k, x = .l k) (o : old x s) {ps : List V} {Vs V' : List (V → St → Prop)} (va : Values (one os W0 bare) old pv s self ps Vs V') (len : V'.length = ps.length) {qs} (bc : Each (Becomes (one os W0 bare) old pv s self ps n V') (tupOf x s) qs) :
    Becomes (one os W0 bare) old pv s self ps (n + 1) Vs x [Box (one os W0 bare) old pv ((one os W0 bare).isTuple x s) qs.flatten] := by
  rcases c with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨o, .inr ⟨rfl, .inl ⟨.inl rfl, nofun, V', qs, va, len, bc, rfl⟩⟩⟩
  · exact ⟨o, .inr ⟨rfl, .inl ⟨.inr rfl, fun _ => seq_list os W0 bare pv o, V', qs, va, len, bc, rfl⟩⟩⟩

/-! #### Two programs with all hypotheses -/
theorem fit_one {s : St} {P : V → St → Prop} {W : World V X St} : ∀ {l : List V}, Fit W old pv s [P] l → ∃ a, l = [a] ∧ P a s
  | [a], ⟨p, _⟩ => ⟨a, rfl, p _ .refl⟩
theorem fit_two {s : St} {P Q : V → St → Prop} {W : World V X St} : ∀ {l : List V}, Fit W old pv s [P, Q] l → ∃ a b, l = [a, b] ∧ P a s ∧ Q b s
  | [a, b], ⟨p, q, _⟩ => ⟨a, b, rfl, p _ .refl, q _ .refl⟩
/-- The state behind a = list[T]; b = dict[str, a] and the tuple (v,): no parameters are made yet. -/
def begin_ (v : V) : St := { tups := #[([.tv 0], false), ([.ty "str", .a 0], false), ([v], false)], als := #[("GenericAlias", ⟨.ty "list", .t 0, Option.none, false, true⟩), ("GenericAlias", ⟨.ty "dict", .t 1, Option.none, false, true⟩)] }
/-- dict[str, list[T]][v] is dict[str, list[v]] with v as typing gives it, for each single v, in any world that has two levels of aliases in aliases. -/
theorem nested (v : V) (h : ∀ s, Single v s) : ∃ x s1 a, Gives (fns.getitem (two os (one os W0 bare) bare) (.a 1) (.t 2)) (begin_ v) (.ok x, s1) ∧ (gaOf x s1).origin = .ty "dict" ∧ tupOf (gaOf x s1).args s1 = [.ty "str", a] ∧ (gaOf a s1).origin = .ty "list" ∧ tupOf (gaOf a s1).args s1 = [checked v] := by
  let pv : V → List V := fun _ => [.tv 0]
  have r0 : ∀ W1, Ready (one os W1 bare) old pv 1 (.a 0) (begin_ v) := fun W1 => ready os W1 bare pv (by decide) rfl ⟨Nat.zero_lt_succ _, rfl⟩ ⟨0, rfl⟩ [[.tv 0]] ⟨((vars os W1 bare pv _ 0).2.1 0).1, trivial⟩ rfl
  have o0 : old (.a 0) (begin_ v) := by show 0 < 2; decide
  have o1 : old (.a 1) (begin_ v) := by show 1 < 2; decide
  have r1 : ∀ W1, Ready (two os W1 bare) old pv 1 (.a 1) (begin_ v) := fun W1 => ready os (one os W1 bare) bare pv (by decide) rfl ⟨show 1 < 3 by decide, rfl⟩ ⟨1, rfl⟩ [[], [.tv 0]] ⟨(vars os (one os W1 bare) bare pv _ 0).1 _, vars_alias os W1 bare pv (by decide) o0 ⟨"list", rfl, by decide⟩ (r0 W1), trivial⟩ rfl
  have si : Singles [This v] := fun P m a s e => by cases List.mem_singleton.1 m; cases e; exact h s
  have tv : ∀ q ∈ [V.tv 0], q ∈ [V.tv 0] ∧ ∃ j, q = V.tv j := fun q m => ⟨m, 0, List.mem_singleton.1 m⟩
  have key := ((deep.getitem (two os (one os W0 bare) bare) old pv (heap os _ bare pv) (.a 1) (.t 2) (begin_ v) 1 o1 ⟨show 2 < 3 by decide, rfl⟩ (r1 _) ⟨show 1 < 3 by decide, rfl⟩ nofun).1 nofun [This v]
    (values_of os (one os W0 bare) bare pv si (steps_tv os (one os W0 bare) bare pv (by decide) o1 (Vs := [This v]) (r1 W0) (Nat.le_refl 1) _ tv))).1 rfl 1 [[This (.ty "str")], [_]]
    ⟨(becomes os (one os W0 bare) bare pv _ _ _ 0 _).1 _ (.inl ⟨_, rfl⟩), becomes_alias os (one os W0 bare) bare pv (m := 1) (ps := [.tv 0]) (Vs := [This v]) (V' := [This v]) (by decide) (by decide) o0 ⟨"list", rfl, by decide⟩ (r0 _) ⟨show 0 < 3 by decide, rfl⟩ ⟨0, rfl⟩ nofun (fun q m => ⟨0, List.mem_singleton.1 m⟩)
      (values_of os W0 bare pv (Vs := [This v]) si (steps_tv os W0 bare pv (by decide) o0 (Vs := [This v]) (r0 W0) (Nat.le_refl 1) _ tv)) rfl (qs := [[_]]) ⟨(becomes os W0 bare pv _ _ _ 0 _).2.1 0 (This v) rfl fun _ s e => by cases e; exact h s, trivial⟩, trivial⟩
  obtain ⟨x, s1, g, _, ⟨_, _, o, _, _, _, f⟩, _⟩ := key
  obtain ⟨a, b, e, rfl, ⟨_, _, o', _, _, _, f'⟩⟩ := fit_two pv f
  refine ⟨x, s1, b, g, o, e, o', ?_⟩
  obtain ⟨c, e, v', rfl, rfl⟩ := fit_one pv f'
  exact e
end

/-! ### Equal aliases -/
/-- The classes, type variables, functions and ints, and the hash of one -/
def base : V → Bool | .ty _ | .tv _ | .fn _ | .i _ => true | _ => false
def hashB : V → Int | .i v => let r := (if v < 0 then -1 else 1) * ((v.natAbs % 2305843009213693951 : Nat) : Int); if r = -1 then -2 else r | _ => 1000
/-- These, and the tuples of these -/
def Known (s0 : St) (x : V) : Prop := base x = true ∨ (∃ k, x = .t k) ∧ isSub x s0 = false ∧ ∀ y ∈ tupOf x s0, base y = true
def hashK (s0 : St) (x : V) : Int := match x with | .t _ => mixHash ((tupOf x s0).map hashB) | x => hashB x
def eqK (s0 : St) (x y : V) : Bool := match x, y with | .t _, .t _ => decide (tupOf x s0 = tupOf y s0) | x, y => decide (x = y)
/-- The states with the tuples and aliases of s0, in which the hashes that are kept are right -/
def Near (s0 s : St) : Prop := s.tups = s0.tups ∧ s.als = s0.als ∧ ∀ k h, s.hashes.lookup k = some h → h = hashK s0 (.t k)
section
variable (os : Array Obj) (W : World V X St) (bare : Bool)
theorem hash_base (n : Nat) {x : V} (h : base x = true) (s : St) : hashV os W (n + 1) x s = (.ok (hashB x), s) := by cases x <;> first | rfl | cases h
theorem each_base (n : Nat) : ∀ (l : List V) (s : St), (∀ y ∈ l, base y = true) → each (hashV os W (n + 1)) l s = (.ok (l.map hashB), s)
  | [], _, _ => rfl
  | x :: l, s, h => by
    show thn _ _ s = _; unfold thn; rw [hash_base os W n (h x List.mem_cons_self)]
    show thn _ _ s = _; unfold thn; rw [each_base n l s fun y m => h y (List.mem_cons_of_mem _ m)]; rfl
theorem eq_base (n : Nat) {x y : V} (h : base x = true) (g : base y = true) (s : St) : eqV os W (n + 1) x y s = (.ok (decide (x = y)), s) := by
  cases x <;> first | (cases h; done) | (cases y <;> first | (cases g; done) | rfl)
theorem eqL_base (n : Nat) : ∀ (l r : List V) (s : St), (∀ y ∈ l, base y = true) → (∀ y ∈ r, base y = true) → eqL (eqV os W (n + 1)) l r s = (.ok (decide (l = r)), s)
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, _ => rfl
  | _ :: _, [], _, _, _ => rfl
  | p :: l, q :: r, s, h, g => by
    have ih := eqL_base n l r s (fun y m => h y (List.mem_cons_of_mem _ m)) fun y m => g y (List.mem_cons_of_mem _ m)
    have e : (if p = q then ret true else eqV os W (n + 1) p q) s = (.ok (decide (p = q)), s) := by
      by_cases c : p = q
      · rw [ite_eq_left c, decide_eq_true c]; rfl
      · rw [ite_eq_right c]; exact eq_base os W n (h p List.mem_cons_self) (g q List.mem_cons_self) s
    show thn _ _ s = _; unfold thn; rw [e]
    by_cases c : p = q
    · subst c; rw [decide_eq_true rfl]; show eqL _ l r s = _; rw [ih]; simp
    · rw [decide_eq_false c]; show (Except.ok false, s) = _; simp [c]
/-- The hypothesis Calm holds for the aliases of builtin classes, functions, type variables and ints with arguments of these kinds, but for bool and int, which are not told apart here. -/
theorem calm (s0 : St) : Calm (world os W bare) (Near s0) (Known s0) (hashK s0) (eqK s0) where
  hash x s n k := by
    rcases k with b | ⟨⟨k, rfl⟩, _, a⟩
    · refine ⟨s, ?_, n⟩; show hashV os W 40 x s = _; rw [hash_base os W 39 b]; cases x <;> first | rfl | cases b
    · have ti : tupOf (.t k) s = tupOf (.t k) s0 := by show (s.tups.getD _ _).1 = _; rw [n.1]; rfl
      cases c : s.hashes.lookup k with
      | some h => refine ⟨s, ?_, n⟩; show (match s.hashes.lookup k with | some h => _ | Option.none => _) = _; rw [c]; show (Except.ok h, s) = _; rw [n.2.2 k h c]
      | none =>
        refine ⟨{ s with hashes := (k, hashK s0 (.t k)) :: s.hashes }, ?_, n.1, n.2.1, fun j h e => ?_⟩
        · show (match s.hashes.lookup k with | some h => _ | Option.none => _) = _; rw [c]
          show thn (each (hashV os W 39) (tupOf (.t k) s)) _ s = _
          unfold thn; rw [ti, each_base os W 38 _ s a]; rfl
        · have e : List.lookup j ((k, hashK s0 (.t k)) :: s.hashes) = some h := e
          rw [List.lookup_cons] at e
          by_cases c' : j = k
          · subst c'; simp at e; exact e.symm
          · rw [show (j == k) = false by simpa using c'] at e; exact n.2.2 j h e
  eq x y s n k l := by
    have main : eqV os W 40 x y s = (.ok (eqK s0 x y), s) := by
      have ti : ∀ k, tupOf (.t k) s = tupOf (.t k) s0 := fun k => by show (s.tups.getD _ _).1 = _; rw [n.1]; rfl
      rcases k with b | ⟨⟨i, rfl⟩, u, a⟩ <;> rcases l with c | ⟨⟨j, rfl⟩, v, d⟩
      · rw [eq_base os W 39 b c]; cases x <;> first | rfl | cases b
      · cases x <;> first | (cases b; done) | (unfold eqV; rw [ite_eq_right (fun h => Bool.noConfusion h.2.2)]; rfl)
      · cases y <;> first | (cases c; done) | (unfold eqV; rw [ite_eq_right (fun h => Bool.noConfusion h.2.2)]; rfl)
      · have v' : sub? os (.t j) s = false := by show (s.tups.getD _ _).2 = _; rw [n.1]; exact v
        unfold eqV; rw [v']; simp only [Bool.false_eq_true, false_and, and_false, ite_false]
        rw [ti, ti]; exact eqL_base os W 38 _ _ s a d
    refine ⟨main, ?_⟩
    show thn (eqV os W 40 x y) _ s = _; unfold thn; rw [main]; rfl
  refl x := by cases x <;> exact decide_eq_true rfl
  same x y e := by
    cases x <;> cases y <;> first | (have e := of_decide_eq_true e; cases e; rfl) | (have e : tupOf _ s0 = tupOf _ s0 := of_decide_eq_true e; show mixHash _ = mixHash _; rw [e]) | cases e
  bool := nofun
end

/-! ### Plain programs -/
/-- The text of what a program gives, or its exception -/
def out (p : M V) (s : St) : String := match thn p (repr #[] (level #[] false 4)) s with | (.ok t, _) => t | (.error e, _) => e.cls ++ ": " ++ e.msg
abbrev W4 : World V X St := level #[] false 5
def tup (l : List V) : M V := new (mkTup l)
def lst (l : List V) : M V := new (mkList l)
def ga (o : V) (l : List V) : M V := do let t ← tup l; runOp (fns.new W4 (.ty "GenericAlias") [o, t] [])
def sub (a : M V) (l : List V) : M V := do let a ← a; let i ← tup l; runOp (fns.getitem W4 a i)
def T : V := .tv 0
def U : V := .tv 1
def int : V := .ty "int"
def str : V := .ty "str"
/-- dict[T, U][int, str], dict[T, T][int], list[T][list[U]], and with too many -/
theorem run1 : out (sub (ga (.ty "dict") [T, U]) [int, str]) {} = "dict[int, str]" ∧ out (sub (ga (.ty "dict") [T, T]) [int]) {} = "dict[int, int]" ∧ out (do let a ← ga (.ty "list") [U]; sub (ga (.ty "list") [T]) [a]) {} = "list[list[~T1]]" ∧
    out (sub (ga (.ty "dict") [T, T]) [int, str]) {} = "TypeError: Too many arguments for dict[~T0, ~T0]; actual 2, expected 1" ∧ out (sub (ga (.ty "list") [int]) [int]) {} = "TypeError: list[int] is not a generic class" := by decide +kernel
/-- dict[U, list[T]].__parameters__, dict[U, list[T]][int, None], dict[int, [T, U]][str, int], tuple[()] -/
theorem run2 : out (do let a ← ga (.ty "list") [T]; let b ← ga (.ty "dict") [U, a]; runOp (fns.parameters W4 b)) {} = "(~T1, ~T0)" ∧ out (do let a ← ga (.ty "list") [T]; sub (ga (.ty "dict") [U, a]) [int, .none]) {} = "dict[int, list[None]]" ∧
    out (do let l ← lst [T, U]; sub (ga (.ty "dict") [int, l]) [str, int]) {} = "dict[int, [str, int]]" ∧ out (ga (.ty "tuple") []) {} = "tuple[()]" := by decide +kernel
/-- tuple[T, *Ts][int, str, int], *tuple[int], dict[T, P][int, [str]] -/
theorem run3 : out (sub (ga (.ty "tuple") [T, .unp 0]) [int, str, int]) {} = "tuple[int, str, int]" ∧ out (do let a ← ga (.ty "tuple") [int]; let i ← runOp (fns.iter W4 a); runOp (fns.iternext W4 i)) {} = "*tuple[int]" ∧
    out (do let l ← lst [str]; sub (ga (.ty "dict") [T, .ps 0]) [int, l]) {} = "dict[int, (<class 'str'>,)]" := by decide +kernel
end PyLean.CoreLibs.Gal.Real
