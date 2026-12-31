import PyLean.CoreLibs.Uni.Real
import PyLean.CoreLibs.Wkr.Deep

/-! What Union[...] gives for a program: the arguments in their order, a union opened, each one once. -/

namespace PyLean.CoreLibs.Uni

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt
open PyLean.CoreLibs.Cvar (step)

variable {O E S : Type}

/-- hash() and `==` of the objects of K do what a program expects: H says which have a hash, q which are equal; nothing else is changed by them; and a set finds what is equal. -/
structure Quiet (W : World O E S) (K : O → Prop) (H : O → Bool) (q : O → O → Bool) : Prop where
  hash : ∀ x s, K x → (H x = true → ∃ h, W.hash x s = (.ok h, s)) ∧ (H x = false → ∃ e, W.hash x s = (.error e, s))
  eq : ∀ x y s, K x → K y → x ≠ y → W.eq x y s = (.ok (q x y), s)
  refl : ∀ x, q x x = true
  has : ∀ l x s, (∀ y ∈ l, K y ∧ H y = true) → K x → H x = true → W.setHas l x s = (.ok (l.any fun y => q y x), s)
  add : ∀ l x s, (∀ y ∈ l, K y ∧ H y = true) → K x → H x = true → (l.any fun y => q y x) = false → W.setAdd l x s = (.ok (l ++ [x]), s)
/-- The arguments x that are new: no earlier one is equal, where one with a hash and one without are never equal. -/
def keep (H : O → Bool) (q : O → O → Bool) : List O → List O → List O
  | acc, [] => acc
  | acc, x :: l => keep H q (if (acc.any fun y => (H y == H x) && q y x) = true then acc else acc ++ [x]) l
/-- What an argument stands for: None for its class, a union for its arguments -/
def opened [DecidableEq O] (W : World O E S) (s : S) (x : O) : List O := if x = W.none then [W.noneType] else if W.isUnion x s = true then W.items (W.union x s).args s else [x]
/-- An argument that needs no help of typing -/
def Fine (W : World O E S) (K : O → Prop) (s : S) (x : O) : Prop := K x ∧ x ≠ W.none ∧ W.isUnion x s = false ∧ Unionable W x s
/-- The builder has these arguments: in the set those with a hash, in the other list those without. -/
structure Has (H : O → Bool) (b : Ub O) (l : List O) : Prop where
  args : b.args = l
  hashable : b.hashable = l.filter H
  unhashable : b.unhashable = none ∧ (l.filter fun x => !H x) = [] ∨ b.unhashable = some (l.filter fun x => !H x)
variable [DecidableEq O] {W : World O E S} {K : O → Prop} {H : O → Bool} {q : O → O → Bool}
theorem has_run (Q : Quiet W K H q) {x : O} (kx : K x) {β : Type} {y : Res E S β} {k : Bool → S → Prop} : ∀ (l : List O) (s : S), (∀ z ∈ l, K z) → (HasAt W x l s y k ↔ k (l.any fun z => q z x) s)
  | [], _, _ => Iff.rfl
  | a :: l, s, h => by
    have ih := has_run Q kx (y := y) (k := k) l s fun z m => h z (List.mem_cons_of_mem _ m)
    have split : ∀ r, ((r = true → k true s) ∧ (r = false → HasAt W x l s y k)) ↔ k (r || l.any fun z => q z x) s := by
      intro r; cases r
      · exact ⟨fun g => ih.1 (g.2 rfl), fun g => ⟨nofun, fun _ => ih.2 g⟩⟩
      · exact ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, nofun⟩⟩
    show SameAt W a x s y _ ↔ k (q a x || _) s
    unfold SameAt; by_cases e : a = x
    · subst e; rw [Q.refl]; exact ⟨fun g => (split true).1 (g.1 rfl), fun g => ⟨fun _ => (split true).2 g, fun n => absurd rfl n⟩⟩
    · rw [Q.eq a x s (h a List.mem_cons_self) kx e]; exact ⟨fun g => (split _).1 (g.2 e), fun g => ⟨fun z => absurd z e, fun _ => (split _).2 g⟩⟩
omit [DecidableEq O] in
theorem any_part (l : List O) (x : O) : ((l.filter fun y => H y == H x).any fun y => q y x) = l.any fun y => (H y == H x) && q y x := by rw [List.any_filter]
theorem add_run (Q : Quiet W K H q) {b : Ub O} {l : List O} (h : Has H b l) (kl : ∀ z ∈ l, K z) {x : O} (kx : K x) (s : S) : ∃ b', Has H b' (if (l.any fun y => (H y == H x) && q y x) = true then l else l ++ [x]) ∧ b'.checked = b.checked ∧
    ∀ {β : Type} {y : Res E S β} {k : Ub O → S → Prop}, AddAt W b x s y k ↔ k b' s := by
  obtain ⟨ba, bh, bu, bc⟩ := b
  obtain ⟨h1, h2, h3⟩ := h; dsimp only at h1 h2 h3; subst h1 h2
  cases hx : H x
  · obtain ⟨e, he⟩ := (Q.hash x s kx).2 hx
    have eqf : (ba.filter fun y => H y == false) = ba.filter fun y => !H y := List.filter_congr fun y _ => by cases H y <;> rfl
    have ap := any_part (H := H) (q := q) ba x; rw [hx, eqf] at ap
    rcases h3 with ⟨rfl, h3⟩ | rfl
    · rw [h3] at ap
      refine ⟨⟨ba ++ [x], ba.filter H, some [x], bc⟩, ⟨?_, ?_, .inr ?_⟩, rfl, fun {β y k} => ?_⟩
      · rw [← ap]; rfl
      · rw [← ap]; show _ = (ba ++ [x]).filter H; rw [List.filter_append]; simp [hx]
      · rw [← ap]; show _ = some ((ba ++ [x]).filter _); rw [List.filter_append, h3]; simp [hx]
      · unfold AddAt; rw [he]; exact PyLean.CoreLibs.Wkr.opt_none rfl
    · cases r : ba.any fun y => (H y == false) && q y x
      · refine ⟨⟨ba ++ [x], ba.filter H, some ((ba.filter fun y => !H y) ++ [x]), bc⟩, ⟨rfl, ?_, .inr ?_⟩, rfl, fun {β y k} => ?_⟩
        · show _ = (ba ++ [x]).filter H; rw [List.filter_append]; simp [hx]
        · show _ = some ((ba ++ [x]).filter _); rw [List.filter_append]; simp [hx]
        · unfold AddAt; rw [he]; refine (PyLean.CoreLibs.Wkr.opt_some rfl).trans ((has_run Q kx _ _ fun z m => kl z (List.mem_filter.1 m).1).trans ?_)
          rw [ap, r]; exact ⟨fun g => g.2 rfl, fun g => ⟨nofun, fun _ => g⟩⟩
      · refine ⟨⟨ba, ba.filter H, some (ba.filter fun y => !H y), bc⟩, ⟨rfl, rfl, .inr rfl⟩, rfl, fun {β y k} => ?_⟩
        unfold AddAt; rw [he]; refine (PyLean.CoreLibs.Wkr.opt_some rfl).trans ((has_run Q kx _ _ fun z m => kl z (List.mem_filter.1 m).1).trans ?_)
        rw [ap, r]; exact ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, nofun⟩⟩
  · obtain ⟨n, he⟩ := (Q.hash x s kx).1 hx
    have eqf : (ba.filter fun y => H y == true) = ba.filter H := List.filter_congr fun y _ => by cases H y <;> rfl
    have ap := any_part (H := H) (q := q) ba x; rw [hx, eqf] at ap
    have kh : ∀ y ∈ ba.filter H, K y ∧ H y = true := fun y m => ⟨kl y (List.mem_filter.1 m).1, (List.mem_filter.1 m).2⟩
    have hs := Q.has _ x s kh kx hx; rw [ap] at hs
    cases r : ba.any fun y => (H y == true) && q y x
    · have ad := Q.add _ x s kh kx hx (ap.trans r)
      rw [r] at hs
      refine ⟨⟨ba ++ [x], ba.filter H ++ [x], bu, bc⟩, ⟨rfl, ?_, ?_⟩, rfl, fun {β y k} => ?_⟩
      · show _ = (ba ++ [x]).filter H; rw [List.filter_append]; simp [hx]
      · show bu = none ∧ (ba ++ [x]).filter _ = [] ∨ bu = some ((ba ++ [x]).filter _); rw [List.filter_append]; simpa [hx] using h3
      · unfold AddAt; rw [he]; show Ask _ y _ ↔ _; rw [hs]; show _ ∧ (_ → Ask _ y _) ↔ _; rw [ad]; exact ⟨fun g => g.2 rfl, fun g => ⟨nofun, fun _ => g⟩⟩
    · rw [r] at hs
      refine ⟨⟨ba, ba.filter H, bu, bc⟩, ⟨rfl, rfl, h3⟩, rfl, fun {β y k} => ?_⟩
      unfold AddAt; rw [he]; show Ask _ y _ ↔ _; rw [hs]; exact ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, nofun⟩⟩
theorem keep_mem {P : O → Prop} : ∀ (l acc : List O), (∀ z ∈ acc, P z) → (∀ z ∈ l, P z) → ∀ z ∈ keep H q acc l, P z
  | [], _, a, _ => a
  | x :: l, acc, a, b => by
    refine keep_mem l _ ?_ fun z m => b z (List.mem_cons_of_mem _ m)
    intro z m; split at m
    · exact a z m
    · rcases List.mem_append.1 m with m | m
      · exact a z m
      · rw [List.mem_singleton.1 m]; exact b x List.mem_cons_self
/-- The arguments that need no help, behind each other, and then the rest -/
theorem fine_run (Q : Quiet W K H q) {s : S} : ∀ (l : List O) (b : Ub O) (acc : List O), Has H b acc → (∀ x ∈ acc, K x) → (∀ x ∈ l, Fine W K s x) →
    ∃ b', Has H b' (keep H q acc l) ∧ b'.checked = b.checked ∧ ∀ (more : List O) (z : Res E S (Ub O)), Runs (AddTurn W) (b', more) s z → Runs (AddTurn W) (b, l ++ more) s z
  | [], b, acc, h, _, _ => ⟨b, h, rfl, fun _ _ => id⟩
  | x :: l, b, acc, h, ka, kl => by
    obtain ⟨kx, nn, nu, un⟩ := kl x List.mem_cons_self
    obtain ⟨b1, h1, c1, a1⟩ := add_run Q h ka kx s
    obtain ⟨b2, h2, c2, a2⟩ := fine_run Q l b1 _ h1 (by
      intro z m; split at m
      · exact ka z m
      · rcases List.mem_append.1 m with m | m
        · exact ka z m
        · rw [List.mem_singleton.1 m]; exact kx) fun y m => kl y (List.mem_cons_of_mem _ m)
    refine ⟨b2, h2, c2.trans c1, fun more z g => .goes ⟨nofun, fun a l' e => ?_⟩ (a2 more z g)⟩
    cases e
    refine ⟨fun _ u => by rw [nu] at u; (cases u), fun _ a' _ e2 => ?_⟩
    rw [e2 nn]
    exact ⟨fun _ => ⟨fun h => absurd h nn, fun _ => ⟨fun _ => a1.2 rfl, fun n => absurd un n⟩⟩, fun _ => a1.2 rfl⟩
theorem open_run (Q : Quiet W K H q) {s : S} (nt : K W.noneType ∧ W.noneType ≠ W.none ∧ Unionable W W.noneType s) : ∀ (l : List O) (b : Ub O) (acc : List O), Has H b acc → (∀ x ∈ acc, K x) → (∀ x ∈ l, x ≠ W.none → ∀ y ∈ opened W s x, Fine W K s y) →
    ∃ b', Has H b' (keep H q acc (l.flatMap (opened W s))) ∧ b'.checked = b.checked ∧ Runs (AddTurn W) (b, l) s (.ok b', s)
  | [], b, acc, h, _, _ => ⟨b, h, rfl, .ends ⟨fun _ => rfl, nofun⟩⟩
  | x :: l, b, acc, h, ka, kl => by
    have ap : ∀ (m n acc : List O), keep H q acc (m ++ n) = keep H q (keep H q acc m) n := by
      intro m n; induction m with
      | nil => exact fun _ => rfl
      | cons a m ih => exact fun acc => ih _
    rw [List.flatMap_cons, ap]
    have kl' := fun y m => kl y (List.mem_cons_of_mem x m)
    by_cases nn : x = W.none
    · have op1 : opened W s x = [W.noneType] := by unfold opened; rw [ite_eq_left nn]
      rw [op1]
      obtain ⟨b1, h1, c1, a1⟩ := add_run Q h ka nt.1 s
      obtain ⟨b2, h2, c2, a2⟩ := open_run Q nt l b1 _ h1 (keep_mem (H := H) (q := q) [W.noneType] acc ka fun z m => by rw [List.mem_singleton.1 m]; exact nt.1) kl'
      refine ⟨b2, h2, c2.trans c1, .goes ⟨nofun, fun a l' e => ?_⟩ a2⟩
      cases e
      refine ⟨fun n => absurd nn n, fun _ a' e1 _ => ?_⟩
      rw [e1 nn]
      exact ⟨fun _ => ⟨fun h => absurd h nt.2.1, fun _ => ⟨fun _ => a1.2 rfl, fun n => absurd nt.2.2 n⟩⟩, fun _ => a1.2 rfl⟩
    · have fx := kl x List.mem_cons_self nn
      cases iu : W.isUnion x s
      · have op1 : opened W s x = [x] := by unfold opened; rw [ite_eq_right nn, iu]; rfl
        rw [op1] at fx ⊢
        obtain ⟨b1, h1, c1, a1⟩ := fine_run Q [x] b acc h ka fx
        obtain ⟨b2, h2, c2, a2⟩ := open_run Q nt l b1 _ h1 (keep_mem (H := H) (q := q) [x] acc ka fun z m => (fx z m).1) kl'
        exact ⟨b2, h2, c2.trans c1, a1 l _ a2⟩
      · have op1 : opened W s x = W.items (W.union x s).args s := by unfold opened; rw [ite_eq_right nn, iu]; rfl
        rw [op1] at fx ⊢
        obtain ⟨b1, h1, c1, a1⟩ := fine_run Q _ b acc h ka fx
        obtain ⟨b2, h2, c2, a2⟩ := open_run Q nt l b1 _ h1 (keep_mem (H := H) (q := q) _ acc ka fun z m => (fx z m).1) kl'
        refine ⟨b2, h2, c2.trans c1, .goes ⟨nofun, fun a l' e => ?_⟩ (a1 l _ a2)⟩
        cases e; exact ⟨fun _ _ => rfl, fun h => by rcases h with h | h; exact absurd h nn; rw [iu] at h; cases h⟩
/-- What a program can rely on -/
structure Deep (F : Fns) : Prop where
  /-- Union[t] for a tuple t whose arguments, when None is its class and each union is opened, are types without special behaviour: they come in their order, each once, those with a hash into the set and the others into the tuple of the unhashable ones. -/
  build : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) K H q t s, Quiet W K H q → Fine W K s W.noneType → W.isTuple t s = true → (∀ x ∈ W.items t s, x ≠ W.none → ∀ y ∈ opened W s x, Fine W K s y) →
    ∃ b : Ub O, Has H b (keep H q [] ((W.items t s).flatMap (opened W s))) ∧ ∀ y, MakeAt W b s y ↔ Gives (F.fromTuple W t) s y
  /-- a | b between types and unions is Union[a, b]: the same arguments. -/
  pipe : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) K H q a b s, Quiet W K H q → Fine W K s W.noneType → Unionable W a s → Unionable W b s → (∀ x ∈ [a, b], x ≠ W.none → ∀ y ∈ opened W s x, Fine W K s y) →
    ∃ u : Ub O, Has H u (keep H q [] (opened W s a ++ opened W s b)) ∧ ∀ y, (MakeAt W u s y ↔ Gives (F.typeOr W a b) s y)
omit [DecidableEq O] in
theorem empty_has {H : O → Bool} {c : Bool} : Has H (⟨[], [], none, c⟩ : Ub O) [] := ⟨rfl, rfl, .inl ⟨rfl, rfl⟩⟩
omit [DecidableEq O] in
theorem keep_app : ∀ (m n acc : List O), keep H q acc (m ++ n) = keep H q (keep H q acc m) n
  | [], _, _ => rfl
  | _ :: m, n, _ => keep_app m n _
theorem deep : Deep fns where
  build W K H q t s Q nt it fine := by
    obtain ⟨b, h, _, r⟩ := open_run Q ⟨nt.1, nt.2.1, nt.2.2.2⟩ (W.items t s) ⟨[], [], none, true⟩ [] empty_has nofun fine
    refine ⟨b, h, fun y => Iff.trans ?_ (law.fromTuple W t s y)⟩
    refine Iff.trans ?_ (⟨fun g => ⟨fun _ => g, fun n => by rw [it] at n; cases n⟩, fun g => g.1 it⟩ : AddsAt W ⟨[], [], none, true⟩ (W.items t s) s y (fun b s => MakeAt W b s y) ↔ _)
    exact (PyLean.CoreLibs.Wkr.behind_known (K := fun b s => MakeAt W b s y) (fun _ => loop_iff turn_iff) r).symm
  pipe W K H q a b s Q nt ua ub fine := by
    obtain ⟨b1, h1, _, r1⟩ := open_run Q ⟨nt.1, nt.2.1, nt.2.2.2⟩ [a] ⟨[], [], none, false⟩ [] empty_has nofun fun x m => fine x (by rw [List.mem_singleton.1 m]; exact List.mem_cons_self)
    have k1 : ∀ z ∈ keep H q [] ([a].flatMap (opened W s)), K z := keep_mem _ _ nofun fun z m => by
      rw [List.flatMap_cons, List.flatMap_nil, List.append_nil] at m
      by_cases n : a = W.none
      · unfold opened at m; rw [ite_eq_left n] at m; rw [List.mem_singleton.1 m]; exact nt.1
      · exact (fine a List.mem_cons_self n z m).1
    obtain ⟨b2, h2, _, r2⟩ := open_run Q ⟨nt.1, nt.2.1, nt.2.2.2⟩ [b] b1 _ h1 k1 fun x m => fine x (by rw [List.mem_singleton.1 m]; exact List.mem_cons_of_mem _ List.mem_cons_self)
    refine ⟨b2, by rw [keep_app]; simpa using h2, fun y => Iff.trans ?_ (law.typeOr W a b s y)⟩
    refine Iff.trans ?_ (⟨fun g => ⟨fun n => absurd ⟨ua, ub⟩ n, fun _ => g⟩, fun g => g.2 ⟨ua, ub⟩⟩ : AddsAt W ⟨[], [], none, false⟩ [a] s y (fun u s => AddsAt W u [b] s y fun u s => MakeAt W u s y) ↔ _)
    exact ((PyLean.CoreLibs.Wkr.behind_known (fun _ => loop_iff turn_iff) r1).trans (PyLean.CoreLibs.Wkr.behind_known (fun _ => loop_iff turn_iff) r2)).symm

namespace Real
/-- Everything but the classes whose metaclass has methods of its own, and the frozensets of the unions -/
def Builtin (x : V) : Prop := (∀ n, x ≠ .k n) ∧ ∀ n, x ≠ .fs n
theorem hash_builtin (cs : Array Cls) {x : V} (h : Builtin x) (s : St) : hashOf cs x s = (if hashable x then .ok 0 else .error ⟨"TypeError", "unhashable type: 'dict'"⟩, s) := by
  cases x <;> first | rfl | exact absurd rfl (h.1 _) | exact absurd rfl (h.2 _)
theorem find_builtin (cs : Array Cls) {x : V} (h : Builtin x) : ∀ (l : List V) (s : St), find cs x l s = (.ok (l.any fun y => decide (y = x)), s)
  | [], _ => rfl
  | y :: l, s => by
    unfold find; by_cases e : y = x
    · rw [ite_eq_left e, List.any_cons, decide_eq_true e]; rfl
    · rw [ite_eq_right e, List.any_cons, decide_eq_false e, Bool.false_or]
      cases x <;> first | exact absurd rfl (h.1 _) | exact find_builtin cs h l s | (cases y <;> exact find_builtin cs h l s)
/-- The hypothesis of the laws of Deep holds for the builtin objects of the world of the difftest. -/
theorem quiet (cs : Array Cls) (how : Nat) : Quiet (world cs how) Builtin hashable fun a b => decide (a = b) where
  hash x s h := ⟨fun t => ⟨0, by show hashOf cs x s = _; rw [hash_builtin cs h, t]; rfl⟩, fun t => ⟨_, by show hashOf cs x s = _; rw [hash_builtin cs h, t]; rfl⟩⟩
  eq x y s h _ _ := by cases x <;> first | rfl | exact absurd rfl (h.1 _) | exact absurd rfl (h.2 _)
  refl _ := decide_eq_true rfl
  has l x s _ k t := by show (match hashOf cs x s with | (.error e, s) => _ | (.ok _, s) => find cs x l s) = _; rw [hash_builtin cs k, t]; exact find_builtin cs k l s
  add l x s _ k t n := by
    show (match hashOf cs x s with | (.error e, s) => _ | (.ok _, s) => match find cs x l s with | (.ok true, s) => _ | (.ok false, s) => _ | (.error e, s) => _) = _
    rw [hash_builtin cs k, t]; show (match find cs x l s with | (.ok true, s) => _ | (.ok false, s) => _ | (.error e, s) => _) = _; rw [find_builtin cs k, n]
/-- int, None, list[...] and the like need no help of typing. -/
theorem fine (cs : Array Cls) (how : Nat) (s : St) : (∀ n, Fine (world cs how) Builtin s (.ty n)) ∧ (∀ x, Fine (world cs how) Builtin s (.ga x)) ∧ Fine (world cs how) Builtin s .sen ∧ Fine (world cs how) Builtin s .ta :=
  ⟨fun _ => ⟨⟨nofun, nofun⟩, nofun, rfl, .inr (.inl rfl)⟩, fun _ => ⟨⟨nofun, nofun⟩, nofun, rfl, .inr (.inr (.inr (.inl rfl)))⟩, ⟨⟨nofun, nofun⟩, nofun, rfl, .inr (.inr (.inl rfl))⟩, ⟨⟨nofun, nofun⟩, nofun, rfl, .inr (.inr (.inr (.inr (.inr rfl))))⟩⟩
end Real
end PyLean.CoreLibs.Uni

namespace PyLean.CoreLibs.Uni.Real
open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt PyLean.CoreLibs.Uni
def text (p : L X St String) : Option (Option String) := (p.run 100 {}).map fun r => match r.1 with | .ok t => some t | .error _ => none
/-- int | str == str | int, and != -/
theorem order_free : let W := world #[] 0; (text do let a ← fns.typeOr W (.ty "int") (.ty "str"); let b ← fns.typeOr W (.ty "str") (.ty "int"); let r ← fns.compare W a b .eq; let q ← fns.compare W a b .ne; return shown r ++ shown q) = some (some "truefalse") := by decide +kernel
/-- repr(Union[int, None, int | str, list[int]]) -/
theorem shows : let W := world #[] 0; (text do
    let a ← fns.typeOr W (.ty "int") (.ty "str"); let t ← make (W.newTuple [.ty "int", .none, a, .ga (.ty "int")]); let u ← fns.fromTuple W t; fns.repr W u) = some (some "int | None | str | list[int]") := by decide +kernel
end PyLean.CoreLibs.Uni.Real
