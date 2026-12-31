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
/-- typing._type_check(x, msg), found in the module typing, gives c x and changes nothing. A str becomes its ForwardRef in this way; type variables, typing.List[int], Annotated[...] and Literal[...] stay as they are. -/
def Checked (W : World O E S) (c : O → O) (x : O) (s : S) : Prop := ∃ m t f, W.str "Union[arg, ...]: each arg must be a type." s = (m, s) ∧ W.imp "typing" s = (.ok t, s) ∧ W.getAttrString t "_type_check" s = (.ok f, s) ∧ W.call f [x, m] s = (.ok (c x), s)
/-- What becomes an argument for x when it is checked: x itself for a class, a sentinel, a types.GenericAlias or a type alias, else what typing gives -/
def stand [DecidableEq O] (W : World O E S) (c : O → O) (s : S) (x : O) : O := if unionable_ W x s = true then x else c x
/-- An argument that is neither None nor a union, and for which typing, when it is asked, has an answer -/
def Ready [DecidableEq O] (W : World O E S) (K : O → Prop) (c : O → O) (s : S) (x : O) : Prop := x ≠ W.none ∧ W.isUnion x s = false ∧ K (stand W c s x) ∧ (¬Unionable W x s → Checked W c x s)
/-- The same where typing is not asked at all -/
def Plain (W : World O E S) (K : O → Prop) (s : S) (x : O) : Prop := x ≠ W.none ∧ W.isUnion x s = false ∧ K x
/-- One argument x of a builder that checks or not gives g x. -/
def Takes (W : World O E S) (K : O → Prop) (s : S) (chk : Bool) (g : O → O) (x : O) : Prop := x ≠ W.none ∧ W.isUnion x s = false ∧ K (g x) ∧
  (chk = true → ∀ {β : Type} {y : Res E S β} {k : O → S → Prop}, CheckAt W x "Union[arg, ...]: each arg must be a type." s y k ↔ k (g x) s) ∧ (chk = false → g x = x)
/-- The builder has these arguments: in the set those with a hash, in the other list those without. -/
structure Has (H : O → Bool) (b : Ub O) (l : List O) : Prop where
  args : b.args = l
  hashable : b.hashable = l.filter H
  unhashable : b.unhashable = none ∧ (l.filter fun x => !H x) = [] ∨ b.unhashable = some (l.filter fun x => !H x) ∧ (l.filter fun x => !H x) ≠ []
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
    rcases h3 with ⟨rfl, h3⟩ | ⟨rfl, h4⟩
    · rw [h3] at ap
      refine ⟨⟨ba ++ [x], ba.filter H, some [x], bc⟩, ⟨?_, ?_, .inr ⟨?_, ?_⟩⟩, rfl, fun {β y k} => ?_⟩
      · rw [← ap]; rfl
      · rw [← ap]; show _ = (ba ++ [x]).filter H; rw [List.filter_append]; simp [hx]
      · rw [← ap]; show _ = some ((ba ++ [x]).filter _); rw [List.filter_append, h3]; simp [hx]
      · rw [← ap]; show (ba ++ [x]).filter _ ≠ []; rw [List.filter_append, h3]; simp [hx]
      · unfold AddAt; rw [he]; exact PyLean.CoreLibs.Wkr.opt_none rfl
    · cases r : ba.any fun y => (H y == false) && q y x
      · refine ⟨⟨ba ++ [x], ba.filter H, some ((ba.filter fun y => !H y) ++ [x]), bc⟩, ⟨rfl, ?_, .inr ⟨?_, ?_⟩⟩, rfl, fun {β y k} => ?_⟩
        · show _ = (ba ++ [x]).filter H; rw [List.filter_append]; simp [hx]
        · show _ = some ((ba ++ [x]).filter _); rw [List.filter_append]; simp [hx]
        · show (ba ++ [x]).filter _ ≠ []; rw [List.filter_append]; simp [hx]
        · unfold AddAt; rw [he]; refine (PyLean.CoreLibs.Wkr.opt_some rfl).trans ((has_run Q kx _ _ fun z m => kl z (List.mem_filter.1 m).1).trans ?_)
          rw [ap, r]; exact ⟨fun g => g.2 rfl, fun g => ⟨nofun, fun _ => g⟩⟩
      · refine ⟨⟨ba, ba.filter H, some (ba.filter fun y => !H y), bc⟩, ⟨rfl, rfl, .inr ⟨rfl, h4⟩⟩, rfl, fun {β y k} => ?_⟩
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
      · show bu = none ∧ (ba ++ [x]).filter _ = [] ∨ bu = some ((ba ++ [x]).filter _) ∧ (ba ++ [x]).filter _ ≠ []; rw [List.filter_append]; simpa [hx] using h3
      · unfold AddAt; rw [he]; show Ask _ y _ ↔ _; rw [hs]; show _ ∧ (_ → Ask _ y _) ↔ _; rw [ad]; exact ⟨fun g => g.2 rfl, fun g => ⟨nofun, fun _ => g⟩⟩
    · rw [r] at hs
      refine ⟨⟨ba, ba.filter H, bu, bc⟩, ⟨rfl, rfl, h3⟩, rfl, fun {β y k} => ?_⟩
      unfold AddAt; rw [he]; show Ask _ y _ ↔ _; rw [hs]; exact ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, nofun⟩⟩
omit [DecidableEq O] in
theorem keep_mem {P : O → Prop} : ∀ (l acc : List O), (∀ z ∈ acc, P z) → (∀ z ∈ l, P z) → ∀ z ∈ keep H q acc l, P z
  | [], _, a, _ => a
  | x :: l, acc, a, b => by
    refine keep_mem l _ ?_ fun z m => b z (List.mem_cons_of_mem _ m)
    intro z m; split at m
    · exact a z m
    · rcases List.mem_append.1 m with m | m
      · exact a z m
      · rw [List.mem_singleton.1 m]; exact b x List.mem_cons_self
omit [DecidableEq O] in
theorem keep_app : ∀ (m n acc : List O), keep H q acc (m ++ n) = keep H q (keep H q acc m) n
  | [], _, _ => rfl
  | _ :: m, n, _ => keep_app m n _
theorem unionable_dec {x : O} {s : S} : unionable_ W x s = true ↔ Unionable W x s := unionable_iff
theorem ready_takes {c : O → O} {s : S} {x : O} (h : Ready W K c s x) : Takes W K s true (stand W c s) x := by
  obtain ⟨nn, nu, kx, ch⟩ := h
  refine ⟨nn, nu, kx, fun _ {β y k} => ?_, nofun⟩
  unfold CheckAt stand
  by_cases u : Unionable W x s
  · rw [ite_eq_left (unionable_dec.2 u)]; exact ⟨fun g => (g.2 nn).1 u, fun g => ⟨fun e => absurd e nn, fun _ => ⟨fun _ => g, fun n => absurd u n⟩⟩⟩
  · rw [ite_eq_right fun z => u (unionable_dec.1 z)]
    obtain ⟨m, t, f, e1, e2, e3, e4⟩ := ch u
    have key : TypingAt W "_type_check" [x, m] s y k ↔ k (c x) s := by
      unfold TypingAt; rw [e2]; show Ask (W.getAttrString t "_type_check" s) y _ ↔ _; rw [e3]; show Ask (W.call f [x, m] s) y k ↔ _; rw [e4]; exact Iff.rfl
    exact ⟨fun g => key.1 ((g.2 nn).2 u m s e1), fun g => ⟨fun e => absurd e nn, fun _ => ⟨fun z => absurd z u, fun _ m1 s1 e => by rw [e1] at e; cases e; exact key.2 g⟩⟩⟩
omit [DecidableEq O] in
theorem plain_takes {s : S} {x : O} (h : Plain W K s x) : Takes W K s false id x := ⟨h.1, h.2.1, h.2.2, nofun, fun _ => rfl⟩
/-- The arguments that are neither None nor a union, behind each other, and then the rest -/
theorem fine_run (Q : Quiet W K H q) {s : S} {g : O → O} : ∀ (l : List O) (b : Ub O) (acc : List O), Has H b acc → (∀ x ∈ acc, K x) → (∀ x ∈ l, Takes W K s b.checked g x) →
    ∃ b', Has H b' (keep H q acc (l.map g)) ∧ b'.checked = b.checked ∧ ∀ (more : List O) (z : Res E S (Ub O)), Runs (AddTurn W) (b', more) s z → Runs (AddTurn W) (b, l ++ more) s z
  | [], b, acc, h, _, _ => ⟨b, h, rfl, fun _ _ => id⟩
  | x :: l, b, acc, h, ka, kl => by
    obtain ⟨nn, nu, kx, t1, t2⟩ := kl x List.mem_cons_self
    obtain ⟨b1, h1, c1, a1⟩ := add_run Q h ka kx s
    obtain ⟨b2, h2, c2, a2⟩ := fine_run Q (g := g) l b1 _ h1 (by
      intro z m; split at m
      · exact ka z m
      · rcases List.mem_append.1 m with m | m
        · exact ka z m
        · rw [List.mem_singleton.1 m]; exact kx) fun y m => by rw [c1]; exact kl y (List.mem_cons_of_mem _ m)
    refine ⟨b2, h2, c2.trans c1, fun more z r => .goes ⟨nofun, fun a l' e => ?_⟩ (a2 more z r)⟩
    cases e
    refine ⟨fun _ u => by rw [nu] at u; (cases u), fun _ a' _ e2 => ?_⟩
    rw [e2 nn]
    exact ⟨fun c => (t1 c).2 (a1.2 rfl), fun c => by have := t2 c; rw [this] at a1; exact a1.2 rfl⟩
/-- What stands for x is taken, whatever x is. -/
def AllTakes (W : World O E S) (K : O → Prop) (s : S) (chk : Bool) (g : O → O) (l : List O) : Prop := Takes W K s chk g W.noneType ∧ ∀ x ∈ l, x ≠ W.none → ∀ y ∈ opened W s x, Takes W K s chk g y
theorem open_run (Q : Quiet W K H q) {s : S} {g : O → O} : ∀ (l : List O) (b : Ub O) (acc : List O), Has H b acc → (∀ x ∈ acc, K x) → AllTakes W K s b.checked g l →
    ∃ b', Has H b' (keep H q acc ((l.flatMap (opened W s)).map g)) ∧ b'.checked = b.checked ∧ Runs (AddTurn W) (b, l) s (.ok b', s)
  | [], b, acc, h, _, _ => ⟨b, h, rfl, .ends ⟨fun _ => rfl, nofun⟩⟩
  | x :: l, b, acc, h, ka, ⟨nt, kl⟩ => by
    rw [List.flatMap_cons, List.map_append, keep_app]
    have kl' := fun y m => kl y (List.mem_cons_of_mem x m)
    by_cases nn : x = W.none
    · have op1 : opened W s x = [W.noneType] := by unfold opened; rw [ite_eq_left nn]
      rw [op1]
      obtain ⟨b1, h1, c1, a1⟩ := add_run Q h ka nt.2.2.1 s
      obtain ⟨b2, h2, c2, a2⟩ := open_run Q (g := g) l b1 _ h1 (keep_mem (H := H) (q := q) [g W.noneType] acc ka fun z m => by rw [List.mem_singleton.1 m]; exact nt.2.2.1) (by rw [c1]; exact ⟨nt, kl'⟩)
      refine ⟨b2, h2, c2.trans c1, .goes ⟨nofun, fun a l' e => ?_⟩ a2⟩
      cases e
      refine ⟨fun n => absurd nn n, fun _ a' e1 _ => ?_⟩
      rw [e1 nn]
      exact ⟨fun c => (nt.2.2.2.1 c).2 (a1.2 rfl), fun c => by have := nt.2.2.2.2 c; rw [this] at a1; exact a1.2 rfl⟩
    · have fx := kl x List.mem_cons_self nn
      have kg : ∀ m : List O, (∀ z ∈ m, Takes W K s b.checked g z) → ∀ z ∈ m.map g, K z := fun m h z mz => by obtain ⟨w, a, e⟩ := List.mem_map.1 mz; rw [← e]; exact (h w a).2.2.1
      cases iu : W.isUnion x s
      · have op1 : opened W s x = [x] := by unfold opened; rw [ite_eq_right nn, iu]; rfl
        rw [op1] at fx ⊢
        obtain ⟨b1, h1, c1, a1⟩ := fine_run Q [x] b acc h ka fx
        obtain ⟨b2, h2, c2, a2⟩ := open_run Q (g := g) l b1 _ h1 (keep_mem (H := H) (q := q) _ acc ka (kg _ fx)) (by rw [c1]; exact ⟨nt, kl'⟩)
        exact ⟨b2, h2, c2.trans c1, a1 l _ a2⟩
      · have op1 : opened W s x = W.items (W.union x s).args s := by unfold opened; rw [ite_eq_right nn, iu]; rfl
        rw [op1] at fx ⊢
        obtain ⟨b1, h1, c1, a1⟩ := fine_run Q _ b acc h ka fx
        obtain ⟨b2, h2, c2, a2⟩ := open_run Q (g := g) l b1 _ h1 (keep_mem (H := H) (q := q) _ acc ka (kg _ fx)) (by rw [c1]; exact ⟨nt, kl'⟩)
        refine ⟨b2, h2, c2.trans c1, .goes ⟨nofun, fun a l' e => ?_⟩ (a1 l _ a2)⟩
        cases e; exact ⟨fun _ _ => rfl, fun h => by rcases h with h | h; exact absurd h nn; rw [iu] at h; cases h⟩
omit [DecidableEq O] in
theorem empty_has {c : Bool} : Has H (⟨[], [], none, c⟩ : Ub O) [] := ⟨rfl, rfl, .inl ⟨rfl, rfl⟩⟩
/-- One operand and then the other one, as the two functions behind `|` do it -/
theorem two_run (Q : Quiet W K H q) {s : S} {g : O → O} {a b : O} {chk : Bool} (t : AllTakes W K s chk g [a, b]) : ∃ u : Ub O, Has H u (keep H q [] ((opened W s a ++ opened W s b).map g)) ∧
    ∀ y, MakeAt W u s y ↔ AddsAt W ⟨[], [], none, chk⟩ [a] s y (fun u s => AddsAt W u [b] s y fun u s => MakeAt W u s y) := by
  obtain ⟨nt, fine⟩ := t
  obtain ⟨b1, h1, c1, r1⟩ := open_run Q (g := g) [a] ⟨[], [], none, chk⟩ [] empty_has nofun ⟨nt, fun x m => fine x (by rw [List.mem_singleton.1 m]; exact List.mem_cons_self)⟩
  have k1 : ∀ z ∈ keep H q [] (([a].flatMap (opened W s)).map g), K z := keep_mem _ _ nofun fun z m => by
    rw [List.flatMap_cons, List.flatMap_nil, List.append_nil] at m
    obtain ⟨w, m, e⟩ := List.mem_map.1 m; rw [← e]
    by_cases n : a = W.none
    · unfold opened at m; rw [ite_eq_left n] at m; rw [List.mem_singleton.1 m]; exact nt.2.2.1
    · exact (fine a List.mem_cons_self n w m).2.2.1
  obtain ⟨b2, h2, _, r2⟩ := open_run Q (g := g) [b] b1 _ h1 k1 (by rw [c1]; exact ⟨nt, fun x m => fine x (by rw [List.mem_singleton.1 m]; exact List.mem_cons_of_mem _ List.mem_cons_self)⟩)
  refine ⟨b2, by rw [List.map_append, keep_app]; simpa using h2, fun y => ?_⟩
  exact ((PyLean.CoreLibs.Wkr.behind_known (fun _ => loop_iff turn_iff) r1).trans (PyLean.CoreLibs.Wkr.behind_known (fun _ => loop_iff turn_iff) r2)).symm

/-! ### Two unions with the same arguments -/
/-- What is there already: the items of the tuples, the elements of the frozensets and the fields of the unions; `none` where there is no such object -/
structure Look (O S : Type) where
  tup : O → S → Option (List O)
  fs : O → S → Option (List O)
  un : O → S → Option (Uobj O)
/-- All of these are there still, with the same contents. -/
def More (K : Look O S) (s s' : S) : Prop := (∀ o l, K.tup o s = some l → K.tup o s' = some l) ∧ (∀ o l, K.fs o s = some l → K.fs o s' = some l) ∧ ∀ o x, K.un o s = some x → K.un o s' = some x
/-- A new tuple, frozenset or union has the contents that it was made with, and changes no other one. -/
structure Heap (W : World O E S) (L : Look O S) : Prop where
  items : ∀ o l s, L.tup o s = some l → W.items o s = l
  union : ∀ o x s, L.un o s = some x → W.isUnion o s = true ∧ W.union o s = x
  newTuple : ∀ l s, L.tup (W.newTuple l s).1 (W.newTuple l s).2 = some l ∧ More L s (W.newTuple l s).2
  newFrozen : ∀ l s, L.fs (W.newFrozen l s).1 (W.newFrozen l s).2 = some l ∧ More L s (W.newFrozen l s).2
  newUnion : ∀ x s, L.un (W.newUnion x s).1 (W.newUnion x s).2 = some x ∧ L.un (W.newUnion x s).1 s = none ∧ More L s (W.newUnion x s).2
/-- u is a union with these arguments: the tuple of them all, the frozenset of those with a hash, and the tuple of the others when there are any. -/
def Holds (L : Look O S) (H : O → Bool) (u : O) (l : List O) (s : S) : Prop := ∃ x, L.un u s = some x ∧ L.tup x.args s = some l ∧ L.fs x.hashable s = some (l.filter H) ∧
  (x.unhashable = none ∧ (l.filter fun x => !H x) = [] ∨ ∃ t, x.unhashable = some t ∧ L.tup t s = some (l.filter fun x => !H x) ∧ (l.filter fun x => !H x) ≠ [])
/-- Each of l has an equal one in m. -/
def inside (H : O → Bool) (q : O → O → Bool) (l m : List O) : Bool := l.all fun x => m.any fun y => (H y == H x) && q y x
/-- The same arguments, whatever their order -/
def alike2 (H : O → Bool) (q : O → O → Bool) (l m : List O) : Bool := inside H q l m && inside H q m l
/-- No two of them are equal. -/
def Distinct (H : O → Bool) (q : O → O → Bool) (l : List O) : Prop := l.Pairwise fun a b => ((H a == H b) && q a b) = false
/-- `==` and hash() of frozensets: they are equal when each element of one is in the other, and equal ones have one hash. -/
structure Frozens (W : World O E S) (L : Look O S) (K : O → Prop) (H : O → Bool) (q : O → O → Bool) : Prop where
  symm : ∀ a b, q a b = q b a
  trans : ∀ a b c, q a b = true → q b c = true → q a c = true
  eq : ∀ a b l m s, L.fs a s = some l → L.fs b s = some m → a ≠ b → (∀ x ∈ l, K x ∧ H x = true) → (∀ x ∈ m, K x ∧ H x = true) → Distinct H q l → Distinct H q m → W.eq a b s = (.ok (alike2 H q l m), s)
  hash : ∀ a b l m s, L.fs a s = some l → L.fs b s = some m → (∀ x ∈ l, K x ∧ H x = true) → (∀ x ∈ m, K x ∧ H x = true) → Distinct H q l → Distinct H q m → alike2 H q l m = true → ∃ n s1 s2, W.hash a s = (.ok n, s1) ∧ W.hash b s = (.ok n, s2)
omit [DecidableEq O] in
theorem More.refl {L : Look O S} {s} : More L s s := ⟨fun _ _ => id, fun _ _ => id, fun _ _ => id⟩
omit [DecidableEq O] in
theorem More.trans {L : Look O S} {s s' s''} (a : More L s s') (b : More L s' s'') : More L s s'' := ⟨fun o l h => b.1 o l (a.1 o l h), fun o l h => b.2.1 o l (a.2.1 o l h), fun o l h => b.2.2 o l (a.2.2 o l h)⟩
omit [DecidableEq O] in
theorem holds_more {L : Look O S} {u l s s'} (h : Holds L H u l s) (m : More L s s') : Holds L H u l s' := by
  obtain ⟨x, a, b, c, d⟩ := h
  exact ⟨x, m.2.2 _ _ a, m.1 _ _ b, m.2.1 _ _ c, d.imp id fun ⟨t, e, f, g⟩ => ⟨t, e, m.1 _ _ f, g⟩⟩
/-- What make_union() gives for these arguments -/
def Made (L : Look O S) (H : O → Bool) (l : List O) (s : S) (y : Res E S O) : Prop := (l = [] → y = (.error (.new "TypeError" "Cannot take a Union of no types."), s)) ∧ (∀ x, l = [x] → y = (.ok x, s)) ∧
  (1 < l.length → ∃ u s', y = (.ok u, s') ∧ Holds L H u l s' ∧ L.un u s = none ∧ More L s s')
omit [DecidableEq O] in
theorem un_back {L : Look O S} {o s s'} (m : More L s s') (h : L.un o s' = none) : L.un o s = none := by
  cases e : L.un o s with
  | none => rfl
  | some x => rw [m.2.2 _ _ e] at h; cases h
omit [DecidableEq O] in
theorem make_made {L : Look O S} (A : Heap W L) {b : Ub O} {l : List O} (h : Has H b l) {s y} (g : MakeAt W b s y) : Made L H l s y := by
  obtain ⟨g1, g2, g3⟩ := g
  rw [h.args] at g1 g2 g3
  refine ⟨g1, g2, fun n => ?_⟩
  obtain ⟨t1, t2⟩ := A.newTuple l s
  obtain ⟨f1, f2⟩ := A.newFrozen b.hashable (W.newTuple l s).2
  have g4 := g3 n _ _ _ _ rfl rfl
  rcases h.unhashable with ⟨e, r⟩ | ⟨e, r⟩
  · obtain ⟨u1, u2, u3⟩ := A.newUnion ⟨(W.newTuple l s).1, (W.newFrozen b.hashable (W.newTuple l s).2).1, none, none⟩ (W.newFrozen b.hashable (W.newTuple l s).2).2
    refine ⟨_, _, g4.1 e, ⟨_, u1, u3.1 _ _ (f2.1 _ _ t1), by rw [← h.hashable]; exact u3.2.1 _ _ f1, .inl ⟨rfl, r⟩⟩, un_back (t2.trans f2) u2, (t2.trans f2).trans u3⟩
  · obtain ⟨r1, r2⟩ := A.newTuple (l.filter fun x => !H x) (W.newFrozen b.hashable (W.newTuple l s).2).2
    obtain ⟨u1, u2, u3⟩ := A.newUnion ⟨(W.newTuple l s).1, (W.newFrozen b.hashable (W.newTuple l s).2).1, some (W.newTuple (l.filter fun x => !H x) (W.newFrozen b.hashable (W.newTuple l s).2).2).1, none⟩ (W.newTuple (l.filter fun x => !H x) (W.newFrozen b.hashable (W.newTuple l s).2).2).2
    refine ⟨_, _, g4.2 _ e _ _ rfl, ⟨_, u1, u3.1 _ _ (r2.1 _ _ (f2.1 _ _ t1)), by rw [← h.hashable]; exact u3.2.1 _ _ (r2.2.1 _ _ f1), .inr ⟨_, rfl, u3.1 _ _ r1, r⟩⟩, un_back ((t2.trans f2).trans r2) u2, ((t2.trans f2).trans r2).trans u3⟩
omit [DecidableEq O] in
/-- The builder's answer exists, so that the law of make_union() gives the call its result. -/
theorem made_gives {T : Look O S} (A : Heap W T) {b : Ub O} {l : List O} (h : Has H b l) {p : L E S O} {s : S} (g : ∀ y, MakeAt W b s y ↔ Gives p s y) : ∃ y, Gives p s y ∧ Made T H l s y := by
  suffices ∃ y, MakeAt W b s y by obtain ⟨y, m⟩ := this; exact ⟨y, (g y).1 m, make_made A h m⟩
  suffices ∃ y, (make_ W b).run 0 s = some y by obtain ⟨y, m⟩ := this; exact ⟨y, make_ok.2 ⟨0, m⟩⟩
  unfold make_
  rcases b.args with _ | ⟨a, _ | ⟨c, l⟩⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · cases b.unhashable <;> exact ⟨_, rfl⟩

section
omit [DecidableEq O]
def like1 (H : O → Bool) (q : O → O → Bool) (a b : O) : Bool := (H a == H b) && q a b
theorem like1_symm {H : O → Bool} {q : O → O → Bool} (sy : ∀ a b, q a b = q b a) (a b : O) : like1 H q a b = like1 H q b a := by unfold like1; rw [sy a b]; cases H a <;> cases H b <;> rfl
theorem like1_trans {H : O → Bool} {q : O → O → Bool} (tr : ∀ a b c, q a b = true → q b c = true → q a c = true) {a b c : O} (h : like1 H q a b = true) (g : like1 H q b c = true) : like1 H q a c = true := by
  unfold like1 at *; simp only [Bool.and_eq_true, beq_iff_eq] at *; exact ⟨h.1.trans g.1, tr _ _ _ h.2 g.2⟩
theorem inside_iff {l m : List O} : inside H q l m = true ↔ ∀ x ∈ l, ∃ y ∈ m, like1 H q y x = true := by unfold inside like1; simp only [List.all_eq_true, List.any_eq_true]
/-- When no two of l are equal and each has an equal one in m, then m is at least as long. -/
theorem short (sy : ∀ a b, q a b = q b a) (tr : ∀ a b c, q a b = true → q b c = true → q a c = true) : ∀ (l m : List O), Distinct H q l → (∀ x ∈ l, ∃ y ∈ m, like1 H q y x = true) → l.length ≤ m.length
  | [], _, _, _ => Nat.zero_le _
  | a :: l, m, d, h => by
    obtain ⟨b, mb, e⟩ := h a List.mem_cons_self
    obtain ⟨m1, m2, rfl⟩ := List.append_of_mem mb
    have d2 := List.pairwise_cons.1 d
    have := short sy tr l (m1 ++ m2) d2.2 fun x mx => by
      obtain ⟨y, my, ey⟩ := h x (List.mem_cons_of_mem _ mx)
      rcases List.mem_append.1 my with my | my
      · exact ⟨y, List.mem_append.2 (.inl my), ey⟩
      · rcases List.mem_cons.1 my with rfl | my
        · have : like1 H q a x = true := like1_trans tr (by rw [like1_symm sy]; exact e) ey
          have n : like1 H q a x = false := d2.1 x mx
          rw [n] at this; cases this
        · exact ⟨y, List.mem_append.2 (.inr my), ey⟩
    simp only [List.length_append, List.length_cons] at this ⊢; omega
theorem distinct_part {l : List O} (p : O → Bool) (d : Distinct H q l) : Distinct H q (l.filter p) := List.Pairwise.filter p d
theorem inside_parts {l m : List O} : inside H q l m = (inside H q (l.filter H) (m.filter H) && inside H q (l.filter fun x => !H x) (m.filter fun x => !H x)) := by
  rw [Bool.eq_iff_iff, Bool.and_eq_true, inside_iff, inside_iff, inside_iff]
  constructor
  · intro h; refine ⟨fun x mx => ?_, fun x mx => ?_⟩ <;>
    · obtain ⟨a, b⟩ := List.mem_filter.1 mx
      obtain ⟨y, my, e⟩ := h x a
      refine ⟨y, List.mem_filter.2 ⟨my, ?_⟩, e⟩
      have : H y = H x := by unfold like1 at e; simp only [Bool.and_eq_true, beq_iff_eq] at e; exact e.1
      rw [this]; exact b
  · intro ⟨h, g⟩ x mx
    cases e : H x
    · obtain ⟨y, my, z⟩ := g x (List.mem_filter.2 ⟨mx, by rw [e]; rfl⟩); exact ⟨y, (List.mem_filter.1 my).1, z⟩
    · obtain ⟨y, my, z⟩ := h x (List.mem_filter.2 ⟨mx, e⟩); exact ⟨y, (List.mem_filter.1 my).1, z⟩
theorem keep_distinct (sy : ∀ a b, q a b = q b a) : ∀ (l acc : List O), Distinct H q acc → Distinct H q (keep H q acc l)
  | [], _, d => d
  | x :: l, acc, d => by
    refine keep_distinct sy l _ ?_
    split
    · exact d
    · rename_i n
      refine List.pairwise_append.2 ⟨d, List.pairwise_singleton _ _, fun a ma b mb => ?_⟩
      rw [List.mem_singleton.1 mb]
      cases e : (H a == H x) && q a x with
      | false => rfl
      | true => exact absurd (List.any_eq_true.2 ⟨a, ma, e⟩) n
theorem keep_cons {acc l : List O} {a : O} : keep H q acc (a :: l) = keep H q (if (acc.any fun y => (H y == H a) && q y a) = true then acc else acc ++ [a]) l := rfl
/-- Each argument has an equal one among those that are kept, and each that is kept was an argument. -/
theorem keep_has (rf : ∀ a, q a a = true) : ∀ (l acc : List O) (x : O), (x ∈ l ∨ x ∈ acc) → ∃ y ∈ keep H q acc l, like1 H q y x = true
  | [], acc, x, h => ⟨x, h.resolve_left nofun, by unfold like1; rw [rf]; simp⟩
  | a :: l, acc, x, h => by
    by_cases e : (acc.any fun y => (H y == H a) && q y a) = true
    · rw [keep_cons, ite_eq_left e]
      rcases h with h | h
      · rcases List.mem_cons.1 h with rfl | h
        · obtain ⟨y, my, z⟩ := List.any_eq_true.1 e
          exact ⟨y, keep_old l acc y my, z⟩
        · exact keep_has rf l acc x (.inl h)
      · exact keep_has rf l acc x (.inr h)
    · rw [keep_cons, ite_eq_right e]
      rcases h with h | h
      · rcases List.mem_cons.1 h with rfl | h
        · exact keep_has rf l _ x (.inr (List.mem_append.2 (.inr List.mem_cons_self)))
        · exact keep_has rf l _ x (.inl h)
      · exact keep_has rf l _ x (.inr (List.mem_append.2 (.inl h)))
where keep_old : ∀ (l acc : List O) (y : O), y ∈ acc → y ∈ keep H q acc l
  | [], _, _, h => h
  | a :: l, acc, y, h => by
    refine keep_old l _ y ?_
    split
    · exact h
    · exact List.mem_append.2 (.inl h)
end
theorem all_run (Q : Quiet W K H q) {β : Type} {y : Res E S β} {k : Bool → S → Prop} {m : List O} {s : S} (km : ∀ z ∈ m, K z) : ∀ (l : List O), (∀ z ∈ l, K z) → (AllAt W m l s y k ↔ k (l.all fun x => m.any fun z => q z x) s)
  | [], _ => Iff.rfl
  | x :: l, h => by
    unfold AllAt
    refine (has_run Q (h x List.mem_cons_self) m s km).trans ?_
    have ih := all_run Q (y := y) (k := k) (s := s) km l fun z m => h z (List.mem_cons_of_mem _ m)
    show _ ↔ k ((m.any fun z => q z x) && _) s
    cases m.any fun z => q z x
    · exact ⟨fun g => g.2 rfl, fun g => ⟨nofun, fun _ => g⟩⟩
    · exact ⟨fun g => ih.1 (g.1 rfl), fun g => ⟨fun _ => ih.2 g, nofun⟩⟩
omit [DecidableEq O] in
theorem inside_flat {l m : List O} {v : Bool} (hl : ∀ x ∈ l, H x = v) (hm : ∀ x ∈ m, H x = v) : (l.all fun x => m.any fun z => q z x) = inside H q l m := by
  rw [Bool.eq_iff_iff, inside_iff]; simp only [List.all_eq_true, List.any_eq_true]
  refine forall_congr' fun x => forall_congr' fun mx => exists_congr fun y => and_congr_right fun my => ?_
  unfold like1; rw [hl x mx, hm y my]; simp
/-- The comparison of two unions: it is about the same arguments in any order. -/
theorem equal_run {L : Look O S} (Q : Quiet W K H q) (A : Heap W L) (Z : Frozens W L K H q) {u v : O} {l m : List O} {s : S} (hu : Holds L H u l s) (hv : Holds L H v m s) (kl : ∀ x ∈ l, K x) (km : ∀ x ∈ m, K x) (dl : Distinct H q l) (dm : Distinct H q m)
    {β : Type} {y : Res E S β} {k : Bool → S → Prop} : EqualAt W u v s y k ↔ k (alike2 H q l m) s := by
  obtain ⟨a, a1, a2, a3, a4⟩ := hu; obtain ⟨b, b1, b2, b3, b4⟩ := hv
  have ka : ∀ x ∈ l.filter H, K x ∧ H x = true := fun x h => ⟨kl x (List.mem_filter.1 h).1, (List.mem_filter.1 h).2⟩
  have kb : ∀ x ∈ m.filter H, K x ∧ H x = true := fun x h => ⟨km x (List.mem_filter.1 h).1, (List.mem_filter.1 h).2⟩
  have fa : ∀ {n : List O}, ∀ x ∈ n.filter fun x => !H x, H x = false := fun x h => by have := (List.mem_filter.1 h).2; cases e : H x; rfl; rw [e] at this; cases this
  have parts : alike2 H q l m = (alike2 H q (l.filter H) (m.filter H) && alike2 H q (l.filter fun x => !H x) (m.filter fun x => !H x)) := by
    unfold alike2; rw [inside_parts (l := l), inside_parts (l := m)]
    generalize inside H q (l.filter H) (m.filter H) = c1; generalize inside H q (m.filter H) (l.filter H) = c2; generalize inside H q (l.filter fun x => !H x) (m.filter fun x => !H x) = c3; generalize inside H q (m.filter fun x => !H x) (l.filter fun x => !H x) = c4
    cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> rfl
  have refl2 : ∀ n : List O, inside H q n n = true := fun n => inside_iff.2 fun x h => ⟨x, h, by unfold like1; rw [Q.refl]; simp⟩
  unfold EqualAt; rw [(A.union _ _ _ a1).2, (A.union _ _ _ b1).2]
  have first : ∀ {k' : Bool → S → Prop}, SameAt W a.hashable b.hashable s y k' ↔ k' (alike2 H q (l.filter H) (m.filter H)) s := by
    intro k'; unfold SameAt
    by_cases e : a.hashable = b.hashable
    · have : l.filter H = m.filter H := by rw [e, b3] at a3; exact (Option.some.inj a3).symm
      rw [this, show alike2 H q (m.filter H) (m.filter H) = true by unfold alike2; rw [refl2]; rfl]
      exact ⟨fun g => g.1 e, fun g => ⟨fun _ => g, fun n => absurd e n⟩⟩
    · rw [Z.eq _ _ _ _ s a3 b3 e ka kb (distinct_part _ dl) (distinct_part _ dm)]
      exact ⟨fun g => g.2 e, fun g => ⟨fun z => absurd z e, fun _ => g⟩⟩
  refine first.trans ?_
  rw [parts]
  cases alike2 H q (l.filter H) (m.filter H)
  · exact ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, nofun⟩⟩
  refine (⟨fun g => g.2 rfl, fun g => ⟨nofun, fun _ => g⟩⟩ : _ ↔ _).trans ?_
  show _ ↔ k (alike2 _ _ _ _) s
  rw [(A.union _ _ _ a1).2, (A.union _ _ _ b1).2]
  rcases a4 with ⟨p1, p2⟩ | ⟨t, p1, p2, p3⟩ <;> rcases b4 with ⟨r1, r2⟩ | ⟨t', r1, r2, r3⟩
  · rw [p1, r1, p2, r2]; exact ⟨fun g => g.1 rfl rfl, fun g => ⟨fun _ _ => g, nofun, nofun, nofun⟩⟩
  · rw [p1, r1, p2]
    have : alike2 H q [] (m.filter fun x => !H x) = false := by
      cases e : m.filter fun x => !H x with
      | nil => exact absurd e r3
      | cons c n => rfl
    rw [this]; exact ⟨fun g => g.2.2.1 _ rfl rfl, fun g => ⟨nofun, nofun, fun _ _ _ => g, nofun⟩⟩
  · rw [p1, r1, r2]
    have : alike2 H q (l.filter fun x => !H x) [] = false := by
      cases e : l.filter fun x => !H x with
      | nil => exact absurd e p3
      | cons c n => rfl
    rw [this]; exact ⟨fun g => g.2.1 _ rfl rfl, fun g => ⟨nofun, fun _ _ _ => g, nofun, nofun⟩⟩
  · rw [p1, r1]
    refine (⟨fun g => g.2.2.2 _ _ rfl rfl, fun g => ⟨nofun, nofun, nofun, fun _ _ e f => by cases e; cases f; exact g⟩⟩ : _ ↔ _).trans ?_
    rw [A.items _ _ _ p2, A.items _ _ _ r2]
    have kx : ∀ x ∈ l.filter fun x => !H x, K x := fun x h => kl x (List.mem_filter.1 h).1
    have ky : ∀ x ∈ m.filter fun x => !H x, K x := fun x h => km x (List.mem_filter.1 h).1
    by_cases len : (l.filter fun x => !H x).length = (m.filter fun x => !H x).length
    · refine (⟨fun g => g.2 len, fun g => ⟨fun n => absurd len n, fun _ => g⟩⟩ : _ ↔ _).trans ((all_run Q ky _ kx).trans ?_)
      rw [inside_flat fa fa]; unfold alike2
      cases inside H q (l.filter fun x => !H x) (m.filter fun x => !H x)
      · exact ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, nofun⟩⟩
      · refine (⟨fun g => g.2 rfl, fun g => ⟨nofun, fun _ => g⟩⟩ : _ ↔ _).trans ((all_run Q kx _ ky).trans ?_)
        rw [inside_flat fa fa]; exact Iff.rfl
    · have : alike2 H q (l.filter fun x => !H x) (m.filter fun x => !H x) = false := by
        cases e : alike2 H q (l.filter fun x => !H x) (m.filter fun x => !H x) with
        | false => rfl
        | true =>
          unfold alike2 at e; obtain ⟨e1, e2⟩ := Bool.and_eq_true_iff.1 e
          exact absurd (Nat.le_antisymm (short Z.symm Z.trans _ _ (distinct_part _ dl) (inside_iff.1 e1)) (short Z.symm Z.trans _ _ (distinct_part _ dm) (inside_iff.1 e2))) len
      rw [this]; exact ⟨fun g => g.1 len, fun g => ⟨fun _ => g, fun e => absurd e len⟩⟩

/-- What a program can rely on. l is what Union[...] is made of; `keep` leaves out what is there already. -/
structure Deep (F : Fns) : Prop where
  /-- Union[t] for a tuple t: None stands for its class, a union for its arguments, and each argument that is no class, sentinel, types.GenericAlias or type alias for what typing._type_check() makes of it. They come in their order, each once: none is TypeError, one is the answer itself, and more give a new union that holds them. -/
  build : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) K H q c L t cls s, Quiet W K H q → Heap W L → Ready W K c s W.noneType → W.isTuple t s = true → (∀ x ∈ W.items t s, x ≠ W.none → ∀ y ∈ opened W s x, Ready W K c s y) →
    ∃ y, Gives (F.fromTuple W t) s y ∧ Gives (F.classGetitem W cls t) s y ∧ Made L H (keep H q [] (((W.items t s).flatMap (opened W s)).map (stand W c s))) s y
  /-- Union[x] for one that is not a tuple -/
  one : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) K H q c L x cls s, Quiet W K H q → Heap W L → Ready W K c s W.noneType → W.isTuple x s = false → (x ≠ W.none → ∀ y ∈ opened W s x, Ready W K c s y) →
    ∃ y, Gives (F.fromTuple W x) s y ∧ Gives (F.classGetitem W cls x) s y ∧ Made L H (keep H q [] ((opened W s x).map (stand W c s))) s y
  /-- a | b by the slot of a union: what Union[a, b] gives, the check by typing included -/
  nbOr : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) K H q c L a b s, Quiet W K H q → Heap W L → Ready W K c s W.noneType → (∀ x ∈ [a, b], x ≠ W.none → ∀ y ∈ opened W s x, Ready W K c s y) →
    ∃ y, Gives (F.nbOr W a b) s y ∧ Made L H (keep H q [] ((opened W s a ++ opened W s b).map (stand W c s))) s y
  /-- a | b by the slot of classes, None, aliases, sentinels and type aliases: the arguments themselves, typing is not asked -/
  pipe : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) K H q L a b s, Quiet W K H q → Heap W L → Plain W K s W.noneType → Unionable W a s → Unionable W b s → (∀ x ∈ [a, b], x ≠ W.none → ∀ y ∈ opened W s x, Plain W K s y) →
    ∃ y, Gives (F.typeOr W a b) s y ∧ Made L H (keep H q [] (opened W s a ++ opened W s b)) s y
  /-- u == v and u != v for two unions: whether each argument of one is equal to one of the other. -/
  equal : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) K H q L u v l m s, Quiet W K H q → Heap W L → Frozens W L K H q → Holds L H u l s → Holds L H v m s → (∀ x ∈ l, K x) → (∀ x ∈ m, K x) → Distinct H q l → Distinct H q m →
    Gives (F.compare W u v .eq) s (.ok (W.ofBool (alike2 H q l m)), s) ∧ Gives (F.compare W u v .ne) s (.ok (W.ofBool (!alike2 H q l m)), s)
  /-- Unions made of the same members in any order, and any number of times, are equal, and their hashes are equal when each member has one. When one has none, hash() raises for both. -/
  order : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) K H q L u v l m s, Quiet W K H q → Heap W L → Frozens W L K H q → Holds L H u (keep H q [] l) s → Holds L H v (keep H q [] m) s → (∀ x ∈ l, K x) → (∀ x, x ∈ l ↔ x ∈ m) →
    Gives (F.compare W u v .eq) s (.ok (W.ofBool true), s) ∧ Gives (F.compare W u v .ne) s (.ok (W.ofBool false), s) ∧
    ((∀ x ∈ l, H x = true) → ∃ n s1 s2, Gives (F.hash W u) s (.ok n, s1) ∧ Gives (F.hash W v) s (.ok n, s2)) ∧ ((∃ x ∈ l, H x = false) → ∃ e, Gives (F.hash W u) s (.error e, s))
theorem equal_law {L : Look O S} (Q : Quiet W K H q) (A : Heap W L) (Z : Frozens W L K H q) {u v : O} {l m : List O} {s : S} (hu : Holds L H u l s) (hv : Holds L H v m s) (kl : ∀ x ∈ l, K x) (km : ∀ x ∈ m, K x) (dl : Distinct H q l) (dm : Distinct H q m) :
    Gives (compare_ W u v .eq) s (.ok (W.ofBool (alike2 H q l m)), s) ∧ Gives (compare_ W u v .ne) s (.ok (W.ofBool (!alike2 H q l m)), s) := by
  have iv : W.isUnion v s = true := by obtain ⟨x, a, _⟩ := hv; exact (A.union _ _ _ a).1
  constructor
  · refine (law.compare W u v .eq s _).1 ⟨fun n => absurd ⟨iv, .inl rfl⟩ n, fun _ => (equal_run Q A Z hu hv kl km dl dm).2 ⟨fun _ => rfl, nofun⟩⟩
  · refine (law.compare W u v .ne s _).1 ⟨fun n => absurd ⟨iv, .inr rfl⟩ n, fun _ => (equal_run Q A Z hu hv kl km dl dm).2 ⟨nofun, fun _ => rfl⟩⟩
theorem deep : Deep fns where
  build W K H q c L t cls s Q A nt it fine := by
    obtain ⟨b, h, _, r⟩ := open_run Q (g := stand W c s) (W.items t s) ⟨[], [], none, true⟩ [] empty_has nofun ⟨ready_takes nt, fun x m n y my => ready_takes (fine x m n y my)⟩
    have key : ∀ y, MakeAt W b s y ↔ Gives (fromTuple_ W t) s y := fun y => by
      refine Iff.trans ?_ (law.fromTuple W t s y)
      refine Iff.trans ?_ (⟨fun g => ⟨fun _ => g, fun n => by rw [it] at n; cases n⟩, fun g => g.1 it⟩ : AddsAt W ⟨[], [], none, true⟩ (W.items t s) s y (fun b s => MakeAt W b s y) ↔ _)
      exact (PyLean.CoreLibs.Wkr.behind_known (K := fun b s => MakeAt W b s y) (fun _ => loop_iff turn_iff) r).symm
    obtain ⟨y, g, m⟩ := made_gives A h key; exact ⟨y, g, g, m⟩
  one W K H q c L x cls s Q A nt it fine := by
    obtain ⟨b, h, _, r⟩ := open_run Q (g := stand W c s) [x] ⟨[], [], none, true⟩ [] empty_has nofun ⟨ready_takes nt, fun z m n y my => by rw [List.mem_singleton.1 m] at n my; exact ready_takes (fine n y my)⟩
    have key : ∀ y, MakeAt W b s y ↔ Gives (fromTuple_ W x) s y := fun y => by
      refine Iff.trans ?_ (law.fromTuple W x s y)
      refine Iff.trans ?_ (⟨fun g => ⟨fun n => (by rw [it] at n; cases n), fun _ => g⟩, fun g => g.2 it⟩ : AddsAt W ⟨[], [], none, true⟩ [x] s y (fun b s => MakeAt W b s y) ↔ _)
      exact (PyLean.CoreLibs.Wkr.behind_known (K := fun b s => MakeAt W b s y) (fun _ => loop_iff turn_iff) r).symm
    obtain ⟨y, g, m⟩ := made_gives A h key; exact ⟨y, g, g, by simpa using m⟩
  nbOr W K H q c L a b s Q A nt fine := by
    obtain ⟨u, h, r⟩ := two_run Q (g := stand W c s) (chk := true) ⟨ready_takes nt, fun x m n y my => ready_takes (fine x m n y my)⟩
    exact made_gives A h fun y => (r y).trans (law.nbOr W a b s y)
  pipe W K H q L a b s Q A nt ua ub fine := by
    obtain ⟨u, h, r⟩ := two_run Q (g := id) (chk := false) ⟨plain_takes nt, fun x m n y my => plain_takes (fine x m n y my)⟩
    rw [List.map_id] at h
    refine made_gives A h fun y => (r y).trans (Iff.trans ?_ (law.typeOr W a b s y))
    exact ⟨fun g => ⟨fun n => absurd ⟨ua, ub⟩ n, fun _ => g⟩, fun g => g.2 ⟨ua, ub⟩⟩
  equal _ _ _ _ _ _ _ _ _ _ Q A Z hu hv kl km dl dm := equal_law Q A Z hu hv kl km dl dm
  order W K H q L u v l m s Q A Z hu hv kl same := by
    have km : ∀ x ∈ m, K x := fun x h => kl x ((same x).2 h)
    have kl' := keep_mem (H := H) (q := q) (P := K) l [] nofun kl
    have km' := keep_mem (H := H) (q := q) (P := K) m [] nofun km
    have dl := keep_distinct (H := H) Z.symm l [] List.Pairwise.nil
    have dm := keep_distinct (H := H) Z.symm m [] List.Pairwise.nil
    have ins : ∀ {l m : List _}, (∀ x ∈ l, x ∈ m) → inside H q (keep H q [] l) (keep H q [] m) = true := fun {l m} h => inside_iff.2 fun x mx =>
      keep_has Q.refl m [] x (.inl (h x (keep_mem (H := H) (q := q) (P := (· ∈ l)) l [] nofun (fun _ => id) x mx)))
    have al : alike2 H q (keep H q [] l) (keep H q [] m) = true := by unfold alike2; rw [ins fun x h => (same x).1 h, ins fun x h => (same x).2 h]; rfl
    have e := equal_law Q A Z hu hv kl' km' dl dm
    rw [al] at e
    refine ⟨e.1, e.2, fun ha => ?_, fun ⟨x, mx, hx⟩ => ?_⟩
    · have fin : ∀ {w n}, (∀ x ∈ n, H x = true) → Holds L H w (keep H q [] n) s → ∃ f, W.union w s = ⟨(W.union w s).args, f, none, (W.union w s).params⟩ ∧ L.fs f s = some (keep H q [] n) := fun {w n} hn ⟨x, a, _, c, d⟩ => by
        have all := keep_mem (H := H) (q := q) (P := fun x => H x = true) n [] nofun hn
        rw [List.filter_eq_self.2 all] at c
        have r : ((keep H q [] n).filter fun x => !H x) = [] := List.filter_eq_nil_iff.2 fun x h => by rw [all x h]; decide
        rw [(A.union _ _ _ a).2]
        rcases d with ⟨d, _⟩ | ⟨t, _, _, d⟩
        · exact ⟨x.hashable, by rw [← d], c⟩
        · exact absurd r d
      obtain ⟨f, e1, e2⟩ := fin ha hu
      obtain ⟨g, e3, e4⟩ := fin (fun x h => ha x ((same x).2 h)) hv
      obtain ⟨n, s1, s2, h1, h2⟩ := Z.hash f g _ _ s e2 e4 (fun x h => ⟨kl' x h, keep_mem (H := H) (q := q) (P := fun x => H x = true) l [] nofun ha x h⟩)
        (fun x h => ⟨km' x h, keep_mem (H := H) (q := q) (P := fun x => H x = true) m [] nofun (fun x h => ha x ((same x).2 h)) x h⟩) dl dm al
      refine ⟨n, s1, s2, (law.hash W u s _).1 ?_, (law.hash W v s _).1 ?_⟩
      · rw [e1]; exact ⟨fun _ => by show Ask (W.hash f s) _ _; rw [h1]; rfl, nofun⟩
      · rw [e3]; exact ⟨fun _ => by show Ask (W.hash g s) _ _; rw [h2]; rfl, nofun⟩
    · obtain ⟨y, my, ly⟩ := keep_has (H := H) Q.refl l [] x (.inl mx)
      have hy : H y = false := by unfold like1 at ly; simp only [Bool.and_eq_true, beq_iff_eq] at ly; rw [ly.1]; exact hx
      obtain ⟨z, a, _, _, d⟩ := hu
      rcases d with ⟨_, d⟩ | ⟨t, d1, d2, _⟩
      · have : y ∈ (keep H q [] l).filter fun x => !H x := List.mem_filter.2 ⟨my, by rw [hy]; rfl⟩
        rw [d] at this; cases this
      · have ne : (keep H q [] l).filter (fun x => !H x) ≠ [] := List.ne_nil_of_mem (List.mem_filter.2 ⟨my, by rw [hy]; rfl⟩)
        cases r : (keep H q [] l).filter fun x => !H x with
        | nil => exact absurd r ne
        | cons w n =>
          have mw : w ∈ (keep H q [] l).filter fun x => !H x := by rw [r]; exact List.mem_cons_self
          have hw : H w = false := by have := (List.mem_filter.1 mw).2; cases e : H w; rfl; rw [e] at this; cases this
          obtain ⟨e, he⟩ := (Q.hash w s (kl' w (List.mem_filter.1 mw).1)).2 hw
          refine ⟨.out e, (law.hash W u s _).1 ?_⟩
          rw [(A.union _ _ _ a).2]; refine ⟨fun n => (by rw [d1] at n; cases n), fun t' e' => ?_⟩
          rw [d1] at e'; cases e'; rw [A.items _ _ _ d2, r]; show Ask (W.hash w s) _ _; rw [he]; rfl
end PyLean.CoreLibs.Uni
