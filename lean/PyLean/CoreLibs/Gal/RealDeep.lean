import PyLean.CoreLibs.Gal.Real
import PyLean.CoreLibs.Gal.Deep

/-! The hypotheses of the laws of Gal/Deep.lean hold in the world of the difftest, and some plain programs run there. -/

namespace PyLean.CoreLibs.Gal.Real
open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt PyLean.CoreLibs.Gal

/-- The objects that are there: those without a number always are. -/
def old (x : V) (s : St) : Prop := match x with | .t n => n < s.tups.size | .l n => n < s.lists.size | .a n => n < s.als.size | .it n => n < s.its.size | _ => True
theorem push_lt {α : Type} {l : Array α} {n : Nat} {x d : α} (h : n < l.size) : (l.push x).getD n d = l.getD n d := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_push, ite_eq_right (by omega)]
theorem push_new {α : Type} {l : Array α} {x d : α} : (l.push x).getD l.size d = x := by rw [Array.getD_eq_getD_getElem?, Array.getElem?_push, ite_eq_left rfl]; rfl
theorem mod_at {α : Type} {l : Array α} {n : Nat} {f : α → α} {d : α} (h : n < l.size) : (l.modify n f).getD n d = f (l.getD n d) := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_modify, ite_eq_left rfl, Array.getElem?_eq_getElem h]; rfl
theorem heap (os : Array Obj) (W : World V X St) (bare : Bool) : Heap (world os W bare) old where
  tuple := by
    rintro l s _ _ ⟨⟩
    refine ⟨fun x h => ?_, by show s.tups.size < (s.tups.push _).size; rw [Array.size_push]; omega, rfl, by show ((s.tups.push (l, false)).getD s.tups.size ([], false)).1 = l; rw [push_new]⟩
    cases x <;> first | exact ⟨h, rfl, rfl, rfl, rfl, rfl, rfl⟩ | (have h : _ < s.tups.size := h; refine ⟨by show _ < (s.tups.push _).size; rw [Array.size_push]; omega, rfl, rfl, rfl, ?_, rfl, rfl⟩; show ((s.tups.push (l, false)).getD _ ([], false)).1 = _; rw [push_lt h]; rfl)
  alias := by
    rintro k g s _ _ ⟨⟩
    refine ⟨fun x h => ?_, by show s.als.size < (s.als.push _).size; rw [Array.size_push]; omega, rfl, by show ((s.als.push _).getD s.als.size ("", noGa)).2 = g; rw [push_new]⟩
    cases x <;> first | exact ⟨h, rfl, rfl, rfl, rfl, rfl, rfl⟩ | (have h : _ < s.als.size := h; refine ⟨by show _ < (s.als.push _).size; rw [Array.size_push]; omega, rfl, rfl, rfl, rfl, rfl, ?_⟩; show ((s.als.push _).getD _ ("", noGa)).2 = _; rw [push_lt h]; rfl)
  params a p s h i := by
    cases a <;> first | (cases i; done) | (show ((s.als.modify _ _).getD _ ("", noGa)).2 = _; rw [mod_at h]; rfl)
  iter := by
    rintro a s _ _ ⟨⟩
    refine ⟨fun x h => ?_, by show (s.its.push (some a)).getD s.its.size Option.none = _; rw [push_new]⟩
    cases x <;> first | exact ⟨h, rfl, rfl, rfl, rfl, rfl, rfl⟩ | (have h : _ < s.its.size := h; exact ⟨by show _ < (s.its.push _).size; rw [Array.size_push]; omega, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  used i a s h := by
    cases i with
    | it n =>
      have h : s.its.getD n Option.none = some a := h
      have l : n < s.its.size := by
        rcases Nat.lt_or_ge n s.its.size with g | g
        · exact g
        · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none g] at h; cases h
      refine ⟨by show (s.its.modify n _).getD n Option.none = _; rw [mod_at l], fun x h => ?_⟩
      cases x <;> first | exact ⟨h, rfl, rfl, rfl, rfl, rfl, rfl⟩ | (have h : _ < s.its.size := h; exact ⟨by show _ < (s.its.modify _ _).size; rw [Array.size_modify]; exact h, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    | _ => cases h
  stays _ _ _ i h := by cases i <;> exact ⟨h, fun _ => h⟩

section
variable (os : Array Obj) (W0 : World V X St) (bare : Bool)
/-- The aliases in aliases are in a world that is like the one around them. -/
abbrev two : World V X St := world os (world os W0 bare) bare
/-- A class has no type variables, a TypeVar, a TypeVarTuple and a ParamSpec is one, and None, `...`, int, str and functions have none. -/
theorem vars (s : St) (n : Nat) : (∀ t, Vars (two os W0 bare) old s (n + 1) (.ty t) []) ∧ (∀ k, Vars (two os W0 bare) old s (n + 1) (.tv k) [.tv k] ∧ Vars (two os W0 bare) old s (n + 1) (.tvt k) [.tvt k] ∧ Vars (two os W0 bare) old s (n + 1) (.ps k) [.ps k]) ∧
    ∀ x, x = .none ∨ x = .ell ∨ (∃ k, x = .i k) ∨ (∃ t, x = .str t) ∨ (∃ k, x = .fn k) → Vars (two os W0 bare) old s (n + 1) x [] := by
  refine ⟨fun t => ⟨trivial, .inl ⟨rfl, rfl⟩⟩, fun k => ⟨⟨trivial, .inr ⟨rfl, .inl ⟨fun _ _ => rfl, rfl⟩⟩⟩, ⟨trivial, .inr ⟨rfl, .inl ⟨fun _ _ => rfl, rfl⟩⟩⟩, ⟨trivial, .inr ⟨rfl, .inl ⟨fun _ _ => rfl, rfl⟩⟩⟩⟩, fun x h => ?_⟩
  rcases h with rfl | rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> exact ⟨trivial, .inr ⟨rfl, .inr ⟨fun _ _ => rfl, .inr ⟨fun _ _ => rfl, .inl ⟨rfl, rfl, rfl⟩⟩⟩⟩⟩
/-- A tuple, and a list that is no instance of a subclass, has those of its items. -/
theorem vars_tuple (s : St) (n k : Nat) (h : k < s.tups.size) (r : List (List V)) (e : Each (Vars (two os W0 bare) old s n) (s.tups.getD k ([], false)).1 r) : Vars (two os W0 bare) old s (n + 1) (.t k) r.flatten :=
  ⟨h, .inr ⟨rfl, .inr ⟨fun _ _ => rfl, .inr ⟨fun _ _ => rfl, .inr ⟨.inl rfl, nofun, r, e, rfl⟩⟩⟩⟩⟩
/-- An alias whose parameters are made has these. -/
theorem params_two (a : Nat) (p : V) (s : St) (h : (gaOf (.a a) s).params = some p) (o : old (.a a) s) : (two os W0 bare).getOpt (.a a) "__parameters__" s = (.ok (some p), s) := by
  have r : ((fns.parameters (world os W0 bare) (.a a)).run 5000 s) = some (.ok p, s) := by
    show (paramsHeld_ (world os W0 bare) (.a a)).run 5000 s = _
    unfold paramsHeld_ withS; dsimp only
    rw [show ((world os W0 bare).alias (.a a) s).params = some p from h]; rfl
  show thn (runOp (fns.parameters (world os W0 bare) (.a a))) (fun v => ret (some v)) s = _
  unfold thn runOp; rw [r]; rfl
/-- What is given for a parameter is one argument: a class, None, `...`, an int, a str, a type variable, or an alias without a star. -/
theorem whole (s : St) : ∀ x, (∃ t, x = .ty t) ∨ x = .none ∨ x = .ell ∨ (∃ k, x = .i k) ∨ (∃ t, x = .str t) ∨ (∃ k, x = .tv k) ∨ (∃ k, x = .fn k) → Whole (two os W0 bare) old s x := by
  rintro x (⟨t, rfl⟩ | rfl | rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩)
  · exact ⟨trivial, .inl rfl⟩
  all_goals exact ⟨trivial, .inr ⟨rfl, fun h => (nomatch h.1), fun _ _ => .inl rfl⟩⟩
/-- A TypeVar of the alias, whose parameters are made, leaves as many arguments as there are parameters. -/
theorem leaves (a k : Nat) (p : V) (s : St) (vs : List V) (o : old (.a a) s) (op : old p s) (h : (gaOf (.a a) s).params = some p) (m : V.tv k ∈ tupOf p s) (len : vs.length = (tupOf p s).length) : Leaves (two os W0 bare) old s (.a a) vs (.tv k) := by
  intro t l
  have la := l (.a a) o; have lp := l p op
  refine .inr (.inr ⟨.m true (.tv k), nofun, rfl, fun i ti ei => ?_⟩)
  have ha : (gaOf (.a a) t).params = some p := by have := la.2.2.2.2.2.2; show ((two os W0 bare).alias (.a a) t).params = _; rw [this]; exact h
  have hp : tupOf p t = tupOf p s := lp.2.2.2.2.1
  have r : attr os (world os W0 bare) (.a a) "__parameters__" t = (.ok (some p), t) := params_two os W0 bare a p t ha la.1
  show thn (thn (attr os (world os W0 bare) (.a a) "__parameters__") fun p => look fun s => tupOf (p.getD .none) s) _ t = _
  unfold thn; rw [r]; show (if V.tv k ∉ tupOf p t then _ else if (tupOf p t).idxOf (.tv k) < (tupOf i t).length then _ else _) = _
  have ei : tupOf i t = vs := ei
  rw [hp, ei, ite_eq_right (by simpa using m), ite_eq_left (by rw [len]; exact List.idxOf_lt_length_iff.2 m)]; rfl
/-- What typing makes of a value of a TypeVar: None is its class, and a str a ForwardRef. -/
def checked (x : V) : V := match x with | .none => .ty "NoneType" | .str s => .fr s | x => x
/-- In list[T, int, None][v]: int, None and other objects stay, T becomes v as typing gives it. -/
theorem becomes (s : St) (ps vs : List V) : (∀ t, Becomes (two os W0 bare) old s ps vs (.ty t) (.ty t)) ∧ (∀ k v, bound ps vs (.tv k) = some v → (∃ t, v = .ty t) ∨ v = .none ∨ v = .ell ∨ (∃ k, v = .i k) ∨ (∃ t, v = .str t) ∨ (∃ k, v = .tv k) ∨ (∃ k, v = .fn k) → Becomes (two os W0 bare) old s ps vs (.tv k) (checked v)) ∧
    ∀ x, x = .none ∨ x = .ell ∨ (∃ k, x = .i k) ∨ (∃ t, x = .str t) ∨ (∃ k, x = .fn k) → Becomes (two os W0 bare) old s ps vs x x := by
  refine ⟨fun t => ⟨trivial, .inl ⟨rfl, rfl⟩⟩, fun k v b h => ⟨trivial, .inr ⟨rfl, rfl, rfl, fun _ _ => rfl, .inl ⟨.m false (.tv k), v, fun s _ => ⟨rfl, ?_⟩, b⟩⟩⟩, fun x h => ?_⟩
  · rcases h with ⟨t, rfl⟩ | rfl | rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> rfl
  · rcases h with rfl | rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> exact ⟨trivial, .inr ⟨rfl, rfl, rfl, fun _ _ => rfl, .inr ⟨fun _ _ => ⟨rfl, rfl⟩, rfl⟩⟩⟩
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
