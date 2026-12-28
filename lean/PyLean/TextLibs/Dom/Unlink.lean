import PyLean.TextLibs.Dom.Rename

/-! `unlink`: the whole tree is taken apart, and nothing else is touched -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace PyLean.TextLibs.Dom

open PyLean PyLean.CoreLibs.Cli

/-- y is x or below it. -/
inductive Under (h : H) : Nat → Nat → Prop
  | refl (x : Nat) : Under h x x
  | kid {x c y : Nat} : c ∈ (h.nd x).kids → Under h c y → Under h x y
/-- Nothing links y with other nodes any more. -/
def Bare (g : H) (y : Nat) : Prop := (g.nd y).parent = none ∧ (g.nd y).doc = none ∧ (g.nd y).prev = none ∧ (g.nd y).next = none ∧ (g.nd y).kids = [] ∧ ((g.nd y).ty = 1 → (g.nd y).attrs = none ∧ (g.nd y).attrsNS = none)
/-- y belongs to the tree at x: it is x or below it, or an attribute of such a node, or the Text of such an attribute. -/
def Touch (h : H) (x y : Nat) : Prop := Under h x y ∨ ∃ c la a, Under h x c ∧ Has h c la ∧ a ∈ la ∧ (y = a ∨ y ∈ (h.nd a).kids)
/-- A tree: a rank that falls from each node to its children (so there is no cycle), no Attr and no Document as a child, a Text without children, and attributes in both dicts of each Element -/
structure WellTree (h : H) (rk : Nat → Nat) : Prop where
  down : ∀ p k, (h.nd p).ty ≠ 2 → k ∈ (h.nd p).kids → rk k < rk p ∧ (h.nd k).ty ≠ 2 ∧ (h.nd k).ty ≠ 9
  text : ∀ t, (h.nd t).ty = 3 → (h.nd t).kids = []
  attrs : ∀ c, (h.nd c).ty = 1 → ∃ la, Has h c la

/-- What changes: the types stay, an ownerDocument stays or goes, every node that is no Attr is as before or is bare. -/
structure Go (g g' : H) (S : Nat → Prop) : Prop where
  top : g'.top = g.top
  ty : ∀ y, (g'.nd y).ty = (g.nd y).ty
  doc : ∀ y, (g'.nd y).doc = (g.nd y).doc ∨ (g'.nd y).doc = none
  frame : ∀ y, ¬ S y → But (g.nd y) (g'.nd y)
theorem Go.refl (g : H) (S : Nat → Prop) : Go g g S := ⟨rfl, fun _ => rfl, fun _ => .inl rfl, fun _ _ => rfl⟩
theorem Go.trans {a b c : H} {S S' T : Nat → Prop} (h1 : Go a b S) (h2 : Go b c S') (s1 : ∀ y, S y → T y) (s2 : ∀ y, S' y → T y) : Go a c T :=
  ⟨h2.top.trans h1.top, fun y => (h2.ty y).trans (h1.ty y), fun y => by rcases h2.doc y with e | e; rw [e]; exact h1.doc y; exact .inr e,
    fun y hy => (h1.frame y fun h => hy (s1 y h)).trans (h2.frame y fun h => hy (s2 y h))⟩
theorem Bare.but {g g' : H} {y : Nat} (b : Bare g y) (e : But (g.nd y) (g'.nd y)) : Bare g' y := by
  unfold Bare; unfold But at e; rw [e]; exact b
theorem Has.go {g g' : H} {S : Nat → Prop} {c : Nat} {la : List Nat} (w : Has g c la) (G : Go g g' S) (hc : But (g.nd c) (g'.nd c)) (ha : ∀ a ∈ la, But (g.nd a) (g'.nd a)) : Has g' c la := by
  have fc := hc.f
  have n : ∀ a ∈ la, (g'.nd a).name = (g.nd a).name := fun a h => (ha a h).f.2.1
  have k : ∀ a ∈ la, keyOf g' a = keyOf g a := fun a h => have f := (ha a h).f; keyOf_eq f.1 f.2.2.2.2.2.1 f.2.1 f.2.2.2.1
  refine ⟨fc.1.trans w.ty, ?_, by rw [List.map_congr_left n]; exact w.names, by rw [List.map_congr_left k]; exact w.keys, fun a h => (ha a h).f.2.2.2.2.2.2.2.2.1.trans (w.own a h), fun a h => ⟨(ha a h).f.1.trans (w.attr a h).1, fun t ht => ?_⟩, fun a h hi => ?_, fun x d hd => ?_⟩
  · rw [fc.2.2.2.2.2.2.2.2.2.2.1, fc.2.2.2.2.2.2.2.2.2.2.2, table_congr _ n, table_congr _ k]; exact w.dicts
  · rw [(ha a h).f.2.2.2.2.2.2.2.1] at ht; exact (G.ty t).trans ((w.attr a h).2 t ht)
  · have f := (ha a h).f; rw [f.2.2.2.2.2.2.2.2.2.1] at hi; rw [f.2.2.2.2.2.2.1]; exact w.idDoc a h hi
  · rcases G.doc x with e | e
    · rw [e] at hd; exact (G.ty d).trans (w.docs x d hd)
    · rw [e] at hd; cases hd

/-- The attributes la of c, one after the other -/
theorem attrs_gone (c : Nat) : ∀ (la : List Nat) (g : H), Has g c la → ∃ g1, each attrUnlink la g = (.ok (), g1) ∧ Has g1 c [] ∧ Go g g1 (fun y => y = c ∨ ∃ a ∈ la, y = a ∨ y ∈ (g.nd a).kids) ∧ (g1.nd c).kids = (g.nd c).kids ∧
    ∀ y, (g.nd y).ty ≠ 2 → y ≠ c → But (g.nd y) (g1.nd y) ∨ ((g.nd y).ty = 3 ∧ (g1.nd y).kids = (g.nd y).kids ∧ (g1.nd y).parent = none ∧ (g1.nd y).doc = none ∧ (g1.nd y).prev = none ∧ (g1.nd y).next = none)
  | [], g, w => ⟨g, rfl, w, Go.refl _ _, rfl, fun _ _ _ => .inl rfl⟩
  | a :: r, g, w => by
    obtain ⟨g1, e1, w1, t1, s1, a1, x1, o1, _, _⟩ := unlinkAttrLaw_proven g c (a :: r) a w (.head _)
    have er : (a :: r).erase a = r := by simp
    rw [er] at w1 s1
    have wa := w.attr a (.head _)
    have ac : a ≠ c := by rintro rfl; rw [w.ty] at wa; cases wa.1
    have kc : c ∉ (g.nd a).kids := fun hm => by have := wa.2 c hm; rw [w.ty] at this; cases this
    have fc : But { g.nd c with attrs := (g1.nd c).attrs, attrsNS := (g1.nd c).attrsNS, magic := (g1.nd c).magic } (g1.nd c) := by
      have s := s1; unfold Shrunk But at s; unfold But; rw [s]
    have go1 : Go g g1 (fun y => y = c ∨ y = a ∨ y ∈ (g.nd a).kids) := by
      refine ⟨t1, fun y => ?_, fun y => ?_, fun y hy => o1 y (fun h => hy (.inl h)) (fun h => hy (.inr (.inl h))) (fun h => hy (.inr (.inr h)))⟩
      · by_cases y1 : y = c
        · subst y1; rw [fc]
        · by_cases y2 : y = a
          · subst y2; rw [a1]
          · by_cases y3 : y ∈ (g.nd a).kids
            · rw [x1 y y3]
            · rw [o1 y y1 y2 y3]
      · by_cases y1 : y = c
        · subst y1; rw [fc]; exact .inl rfl
        · by_cases y2 : y = a
          · subst y2; rw [a1]; exact .inl rfl
          · by_cases y3 : y ∈ (g.nd a).kids
            · rw [x1 y y3]; exact .inr rfl
            · rw [o1 y y1 y2 y3]; exact .inl rfl
    obtain ⟨g2, e2, w2, go2, k2, r2⟩ := attrs_gone c r g1 w1
    have nr : ∀ b ∈ r, b ≠ a := fun b hb h => by
      have := nodup_of_map _ w.names; rw [List.nodup_cons] at this; exact this.1 (h ▸ hb)
    have kr : ∀ b ∈ r, (g1.nd b).kids = (g.nd b).kids := fun b hb => by
      have tb := (w.attr b (.tail _ hb)).1
      rw [o1 b (by rintro rfl; rw [w.ty] at tb; cases tb) (nr b hb) (fun hm => by have := wa.2 b hm; rw [tb] at this; cases this)]
    refine ⟨g2, by unfold each; rw [e1, bnd_ok]; exact e2, w2, go1.trans go2 ?_ ?_, k2.trans (by rw [fc]), fun y ty yc => ?_⟩
    · rintro y (h | h | h)
      · exact .inl h
      · exact .inr ⟨a, .head _, .inl h⟩
      · exact .inr ⟨a, .head _, .inr h⟩
    · rintro y (h | ⟨b, hb, h⟩)
      · exact .inl h
      · rw [kr b hb] at h; exact .inr ⟨b, .tail _ hb, h⟩
    · have ya : y ≠ a := by rintro rfl; exact ty wa.1
      have q := r2 y (by rw [go1.ty]; exact ty) yc
      by_cases y3 : y ∈ (g.nd a).kids
      · have f := x1 y y3
        rcases q with q | q
        · exact .inr ⟨wa.2 y y3, by rw [q, f], by rw [q, f], by rw [q, f], by rw [q, f], by rw [q, f]⟩
        · exact .inr ⟨wa.2 y y3, by rw [q.2.1, f], q.2.2⟩
      · have f := o1 y yc ya y3
        rcases q with q | q
        · exact .inl (f.trans q)
        · exact .inr ⟨by rw [← go1.ty]; exact q.1, by rw [q.2.1, f], q.2.2⟩

/-- y is bare already, or has the children and attributes that it had in h. -/
def State (h g : H) (y : Nat) : Prop := Bare g y ∨ ((g.nd y).kids = (h.nd y).kids ∧ ((h.nd y).ty = 1 → ∃ la, Has h y la ∧ Has g y la ∧ ∀ a ∈ la, (g.nd a).kids = (h.nd a).kids))
/-- When y is bare, all below it is. -/
def Clos (h g : H) (y : Nat) : Prop := Bare g y → ∀ z, Under h y z → Bare g z
theorem Under.trans {h : H} {x y z : Nat} (u : Under h x y) (v : Under h y z) : Under h x z := by
  induction u with
  | refl => exact v
  | kid c _ ih => exact .kid c (ih v)
theorem Bare.back {g g' : H} {y : Nat} (b : Bare g' y) (e : But (g.nd y) (g'.nd y)) : Bare g y := by
  have f := e.f; unfold Bare at *; unfold But at e; rw [e] at b; exact b
theorem under_text {h : H} {rk : Nat → Nat} (T : WellTree h rk) {y z : Nat} (t : (h.nd y).ty = 3) (u : Under h y z) : z = y := by
  cases u with
  | refl => rfl
  | kid hc _ => rw [T.text y t] at hc; cases hc
theorem Under.ty {h : H} {rk : Nat → Nat} (T : WellTree h rk) {x y : Nat} (u : Under h x y) : (h.nd x).ty ≠ 2 → (h.nd y).ty ≠ 2 ∧ rk y ≤ rk x := by
  induction u with
  | refl x => exact fun h => ⟨h, Nat.le_refl _⟩
  | kid hc _ ih => intro hx; have d := T.down _ _ hx hc; have := ih d.2.1; exact ⟨this.1, by omega⟩
theorem has_nil {g : H} {c : Nat} {l m : List Nat} (w1 : Has g c l) (w2 : Has g c m) : l = m := by
  rcases w1.dicts with d | d <;> rcases w2.dicts with d' | d'
  · have := Option.some.inj (d.1.symm.trans d'.1)
    have := congrArg (List.map (·.2)) this; simpa [table, Function.comp_def] using this
  · rw [d'.1] at d; cases d.1
  · rw [d.1] at d'; cases d'.1
  · rw [d.2.2, d'.2.2]
/-- What `unlink` of the nodes in ks does to a heap g that comes from h -/
structure Cut3 (h g g' : H) (ks : List Nat) : Prop where
  go : Go g g' (fun y => ∃ k ∈ ks, Touch h k y)
  bare : ∀ k ∈ ks, ∀ y, Under h k y → Bare g' y
  keep : ∀ y, (h.nd y).ty ≠ 2 → State h g y → Bare g' y ∨ But (g.nd y) (g'.nd y)
/-- A node that comes later is in one of the two states still. -/
theorem Cut3.state {h g g' : H} {rk : Nat → Nat} {ks : List Nat} (T : WellTree h rk) (tk : ∀ k ∈ ks, (h.nd k).ty ≠ 2) (tyg : ∀ y, (g.nd y).ty = (h.nd y).ty) (C : Cut3 h g g' ks) {y : Nat} (ty : (h.nd y).ty ≠ 2) (s : State h g y) : State h g' y := by
  by_cases hb : Bare g' y
  · exact .inl hb
  rcases C.keep y ty s with b | b
  · exact .inl b
  rcases s with s | ⟨s1, s2⟩
  · exact .inl (s.but b)
  refine .inr ⟨b.f.2.2.2.2.2.2.2.1.trans s1, fun t1 => ?_⟩
  obtain ⟨la, w, w', kk⟩ := s2 t1
  have un : ∀ a ∈ la, But (g.nd a) (g'.nd a) := fun a ha => C.go.frame a (by
    rintro ⟨k, hk, u | ⟨c, lb, a', u, wc, ha', e⟩⟩
    · exact (u.ty T (tk k hk)).1 (w.attr a ha).1
    · rcases e with rfl | e
      · have := (wc.own a ha').symm.trans (w.own a ha); cases this; exact hb (C.bare k hk _ u)
      · have := (wc.attr a' ha').2 a e; rw [(w.attr a ha).1] at this; cases this)
  exact ⟨la, w, w'.go C.go b un, fun a ha => (un a ha).f.2.2.2.2.2.2.2.1.trans (kk a ha)⟩

theorem Cut3.clos {h g g' : H} {rk : Nat → Nat} {ks : List Nat} (T : WellTree h rk) (tk : ∀ k ∈ ks, (h.nd k).ty ≠ 2) (C : Cut3 h g g' ks) {y : Nat} (ty : (h.nd y).ty ≠ 2) (c : Clos h g y) : Clos h g' y := by
  intro b z u
  by_cases t : ∃ k ∈ ks, Touch h k y
  · obtain ⟨k, hk, v | ⟨c, la, a, v, w, ha, e⟩⟩ := t
    · exact C.bare k hk z (v.trans u)
    · rcases e with rfl | e
      · exact absurd (w.attr y ha).1 ty
      · rw [under_text T ((w.attr a ha).2 y e) u]; exact b
  · have q := c (b.back (C.go.frame y t)) z u
    rcases C.keep z (u.ty T ty).1 (.inl q) with r | r
    · exact r
    · exact q.but r

theorem loop_ok {h : H} {rk : Nat → Nat} (T : WellTree h rk) (n : Nat) (IH : ∀ x g, (h.nd x).ty ≠ 2 → (h.nd x).ty ≠ 9 → rk x < n → (∀ y, (g.nd y).ty = (h.nd y).ty) → (∀ y, Under h x y → State h g y ∧ Clos h g y) → ∃ g', unlink n x g = (.ok (), g') ∧ Cut3 h g g' [x]) :
    ∀ (ks : List Nat) (g : H), (∀ k ∈ ks, (h.nd k).ty ≠ 2 ∧ (h.nd k).ty ≠ 9 ∧ rk k < n) → (∀ y, (g.nd y).ty = (h.nd y).ty) → (∀ k ∈ ks, ∀ y, Under h k y → State h g y ∧ Clos h g y) → ∃ g', each (unlink n) ks g = (.ok (), g') ∧ Cut3 h g g' ks
  | [], g, _, _, _ => ⟨g, rfl, Go.refl _ _, (fun _ h => by cases h), fun _ _ _ => .inr rfl⟩
  | k :: r, g, hk, tyg, st => by
    have k0 := hk k (.head _)
    obtain ⟨g1, e1, C1⟩ := IH k g k0.1 k0.2.1 k0.2.2 tyg (st k (.head _))
    have ty1 : ∀ y, (g1.nd y).ty = (h.nd y).ty := fun y => (C1.go.ty y).trans (tyg y)
    have tk : ∀ j ∈ [k], (h.nd j).ty ≠ 2 := fun j hj => by rw [List.mem_singleton.1 hj]; exact k0.1
    have pass : ∀ y, (h.nd y).ty ≠ 2 → State h g y → State h g1 y := fun y ty s => C1.state T tk tyg ty s
    obtain ⟨g2, e2, C2⟩ := loop_ok T n IH r g1 (fun j hj => hk j (.tail _ hj)) ty1 (fun j hj y u => ⟨pass y (u.ty T (hk j (.tail _ hj)).1).1 (st j (.tail _ hj) y u).1, C1.clos T tk (u.ty T (hk j (.tail _ hj)).1).1 (st j (.tail _ hj) y u).2⟩)
    have stay : ∀ y, (h.nd y).ty ≠ 2 → Bare g1 y → Bare g2 y := fun y ty b => by
      rcases C2.keep y ty (.inl b) with q | q
      · exact q
      · exact b.but q
    refine ⟨g2, by unfold each; rw [e1, bnd_ok]; exact e2, C1.go.trans C2.go ?_ ?_, ?_, fun y ty s => ?_⟩
    · rintro y ⟨j, hj, t⟩; rw [List.mem_singleton.1 hj] at t; exact ⟨k, .head _, t⟩
    · rintro y ⟨j, hj, t⟩; exact ⟨j, .tail _ hj, t⟩
    · intro j hj y u
      rcases List.mem_cons.1 hj with rfl | hj
      · exact stay y (u.ty T k0.1).1 (C1.bare j (.head _) y u)
      · exact C2.bare j hj y u
    · rcases C1.keep y ty s with q | q
      · exact .inl (stay y ty q)
      · rcases C2.keep y ty (pass y ty s) with q' | q'
        · exact .inl q'
        · exact .inr (q.trans q')

/-- The end of `Node.unlink`, after the attributes: g1 comes from g, and x has its children still, or none. -/
theorem node_ok {h : H} {rk : Nat → Nat} (T : WellTree h rk) (n : Nat) (IH : ∀ x g, (h.nd x).ty ≠ 2 → (h.nd x).ty ≠ 9 → rk x < n → (∀ y, (g.nd y).ty = (h.nd y).ty) → (∀ y, Under h x y → State h g y ∧ Clos h g y) → ∃ g', unlink n x g = (.ok (), g') ∧ Cut3 h g g' [x])
    (x : Nat) (g g1 : H) (t2 : (h.nd x).ty ≠ 2) (rx : rk x < n + 1) (tyg : ∀ y, (g.nd y).ty = (h.nd y).ty) (st : ∀ y, Under h x y → State h g y ∧ Clos h g y) (go : Go g g1 (Touch h x)) (at1 : (h.nd x).ty = 1 → (g1.nd x).attrs = none ∧ (g1.nd x).attrsNS = none)
    (kx : (g1.nd x).kids = (g.nd x).kids) (kp : ∀ y, y ≠ x → (h.nd y).ty ≠ 2 → State h g y → Bare g1 y ∨ But (g.nd y) (g1.nd y)) (st1 : ∀ y, y ≠ x → (h.nd y).ty ≠ 2 → State h g y → State h g1 y) (cl1 : ∀ y, y ≠ x → (h.nd y).ty ≠ 2 → Clos h g y → Clos h g1 y) :
    ∃ g', bnd (each (unlink n) ((g1.upd x fun x => { x with parent := none, doc := none }).nd x).kids (g1.upd x fun x => { x with parent := none, doc := none })) (fun _ h => ((.ok (), (h.sKids x []).upd x fun x => { x with prev := none, next := none }) : R Unit)) = (.ok (), g') ∧ Cut3 h g g' [x] ∧ (g'.nd x).doctype = (g1.nd x).doctype := by
  generalize hm : (g1.upd x fun x => { x with parent := none, doc := none }) = m
  have m0 : m.nd x = { g1.nd x with parent := none, doc := none } := by rw [← hm, upd_nd, if_pos rfl]
  have m1 : ∀ y, y ≠ x → m.nd y = g1.nd y := fun y hy => by rw [← hm, upd_nd, if_neg hy]
  have ux : Touch h x x := .inl (.refl x)
  have gm : Go g1 m (Touch h x) := ⟨by rw [← hm]; rfl, fun y => by
    by_cases e : y = x
    · rw [e, m0]
    · rw [m1 y e], fun y => by
    by_cases e : y = x
    · rw [e, m0]; exact .inr rfl
    · rw [m1 y e]; exact .inl rfl, fun y hy => by rw [m1 y (fun e : y = x => hy (by rw [e]; exact ux))]; rfl⟩
  have go2 := go.trans gm (T := Touch h x) (fun _ h => h) (fun _ h => h)
  have tym : ∀ y, (m.nd y).ty = (h.nd y).ty := fun y => (go2.ty y).trans (tyg y)
  have ks : (m.nd x).kids = [] ∨ (m.nd x).kids = (h.nd x).kids := by
    rw [m0]; show (g1.nd x).kids = [] ∨ (g1.nd x).kids = _
    rw [kx]; rcases (st x (.refl x)).1 with s | s
    · exact .inl s.2.2.2.2.1
    · exact .inr s.1
  have sub : ∀ k ∈ (m.nd x).kids, k ∈ (h.nd x).kids := fun k hk => by 
    rcases ks with e | e <;> rw [e] at hk
    · cases hk
    · exact hk
  have ne : ∀ k ∈ (m.nd x).kids, ∀ y, Under h k y → y ≠ x := fun k hk y u e => by
    have d := T.down x k t2 (sub k hk); have := (u.ty T d.2.1).2; rw [e] at this; omega
  have stm : ∀ y, y ≠ x → (h.nd y).ty ≠ 2 → State h g1 y → State h m y := fun y yx ty s => by
    rcases s with s | ⟨s1, s2⟩
    · exact .inl (by unfold Bare; rw [m1 y yx]; exact s)
    · refine .inr ⟨by rw [m1 y yx]; exact s1, fun t => ?_⟩
      obtain ⟨la, w, w', kk⟩ := s2 t
      have ax : ∀ a ∈ la, a ≠ x := fun a ha e => t2 (e ▸ (w.attr a ha).1)
      exact ⟨la, w, w'.go gm (by rw [m1 y yx]; rfl) (fun a ha => by rw [m1 a (ax a ha)]; rfl), fun a ha => by rw [m1 a (ax a ha)]; exact kk a ha⟩
  obtain ⟨g2, e2, C⟩ := loop_ok T n IH (m.nd x).kids m (fun k hk => by have d := T.down x k t2 (sub k hk); exact ⟨d.2.1, d.2.2, by omega⟩) tym
    (fun k hk y u => by
      have d := T.down x k t2 (sub k hk)
      have ty := (u.ty T d.2.1).1; have yx := ne k hk y u
      have q := st y (.kid (sub k hk) u)
      refine ⟨stm y yx ty (st1 y yx ty q.1), fun b z v => ?_⟩
      have zx : z ≠ x := ne k hk z (u.trans v)
      have := cl1 y yx ty q.2 (by unfold Bare at *; rw [m1 y yx] at b; exact b) z v
      unfold Bare at *; rw [m1 z zx]; exact this)
  have fx : But (m.nd x) (g2.nd x) := C.go.frame x (by
    rintro ⟨k, hk, u | ⟨c, la, a, u, w, ha, e⟩⟩
    · exact ne k hk x u rfl
    · rcases e with rfl | e
      · exact t2 (w.attr x ha).1
      · have := (w.attr a ha).2 x e
        have hk' := sub k hk; rw [T.text x this] at hk'; cases hk')
  have F : ∀ y, ((g2.sKids x []).upd x fun x => { x with prev := none, next := none }).nd y = if y = x then { g2.nd x with kids := [], prev := none, next := none } else g2.nd y := fun y => by
    simp only [H.sKids, upd_nd]; by_cases e : y = x <;> simp [e]
  have bx : Bare ((g2.sKids x []).upd x fun x => { x with prev := none, next := none }) x := by
    unfold Bare; rw [F, if_pos rfl]; unfold But at fx; rw [fx, m0]
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun t => at1 (by rw [← tyg x, ← go.ty x]; exact t)⟩
  have up : ∀ y, y ≠ x → Bare g2 y → Bare ((g2.sKids x []).upd x fun x => { x with prev := none, next := none }) y := fun y e b => by unfold Bare; rw [F, if_neg e]; exact b
  refine ⟨_, by rw [e2, bnd_ok], ⟨?_, fun k hk y u => ?_, fun y ty s => ?_⟩, by rw [F, if_pos rfl]; unfold But at fx; rw [fx, m0]⟩
  · have gl : Go g2 ((g2.sKids x []).upd x fun x => { x with prev := none, next := none }) (Touch h x) := ⟨rfl, fun y => by
      by_cases e : y = x
      · rw [F, if_pos e, e]
      · rw [F, if_neg e], fun y => by
      by_cases e : y = x
      · rw [F, if_pos e, e]; exact .inl rfl
      · rw [F, if_neg e]; exact .inl rfl, fun y hy => by rw [F, if_neg (fun e : y = x => hy (by rw [e]; exact ux))]; rfl⟩
    refine (go2.trans C.go (T := Touch h x) (fun _ h => h) ?_).trans gl (fun y h => ⟨x, .head _, h⟩) (fun y h => ⟨x, .head _, h⟩)
    rintro y ⟨k, hk, u | ⟨c, la, a, u, q⟩⟩
    · exact .inl (.kid (sub k hk) u)
    · exact .inr ⟨c, la, a, .kid (sub k hk) u, q⟩
  · rw [List.mem_singleton.1 hk] at u
    by_cases yx : y = x
    · rw [yx]; exact bx
    · cases u with
      | refl => exact absurd rfl yx
      | @kid _ c _ hc u =>
        rcases (st x (.refl x)).1 with s | s
        · have d := T.down x c t2 hc
          have z0 := (st x (.refl x)).2 s y (.kid hc u)
          have ty := (u.ty T d.2.1).1
          rcases kp y yx ty (.inl z0) with q | q
          · rcases C.keep y ty (stm y yx ty (.inl q)) with b | b
            · exact up y yx b
            · rw [m1 y yx] at b; exact up y yx (q.but b)
          · rcases C.keep y ty (stm y yx ty (.inl (z0.but q))) with b | b
            · exact up y yx b
            · rw [m1 y yx] at b; exact up y yx ((z0.but q).but b)
        · exact up y yx (C.bare c (by rw [m0]; show c ∈ (g1.nd x).kids; rw [kx, s.1]; exact hc) y u)
  · by_cases yx : y = x
    · rw [yx]; exact .inl bx
    · have q := kp y yx ty s
      rcases C.keep y ty (stm y yx ty (st1 y yx ty s)) with b | b
      · exact .inl (up y yx b)
      · rw [m1 y yx] at b
        rcases q with q | q
        · exact .inl (up y yx (q.but b))
        · refine .inr ?_; rw [F, if_neg yx]; exact q.trans b

/-- `unlink` of a node that is neither an Attr nor a Document -/
theorem unlink_ok {h : H} {rk : Nat → Nat} (T : WellTree h rk) : ∀ (n x : Nat) (g : H), (h.nd x).ty ≠ 2 → (h.nd x).ty ≠ 9 → rk x < n → (∀ y, (g.nd y).ty = (h.nd y).ty) → (∀ y, Under h x y → State h g y ∧ Clos h g y) → ∃ g', unlink n x g = (.ok (), g') ∧ Cut3 h g g' [x]
  | 0, _, _, _, _, hr, _, _ => absurd hr (Nat.not_lt_zero _)
  | n + 1, x, g, t2, t9, hr, tyg, st => by
    have IH := unlink_ok T n
    unfold unlink
    rw [if_neg (by rw [tyg]; exact t2)]
    by_cases t1 : (h.nd x).ty = 1
    · rw [if_pos (by rw [tyg]; exact t1)]
      -- the attributes go
      obtain ⟨g0, e0, go0, k0, r0⟩ : ∃ g0, unlinkAttrs x g = (.ok (), g0) ∧ Go g g0 (Touch h x) ∧ (g0.nd x).kids = (g.nd x).kids ∧
          ∀ y, (h.nd y).ty ≠ 2 → y ≠ x → But (g.nd y) (g0.nd y) ∨ ((h.nd y).ty = 3 ∧ (g0.nd y).kids = (g.nd y).kids ∧ (g0.nd y).parent = none ∧ (g0.nd y).doc = none ∧ (g0.nd y).prev = none ∧ (g0.nd y).next = none) := by
        unfold unlinkAttrs
        rcases (st x (.refl x)).1 with s | ⟨_, s⟩
        · have := (s.2.2.2.2.2 (by rw [tyg]; exact t1)).1
          rw [this]; exact ⟨g, rfl, Go.refl _ _, rfl, fun _ _ _ => .inl rfl⟩
        · obtain ⟨la, w, w', kk⟩ := s t1
          obtain ⟨g0, e0, w0, go0, k0, r0⟩ := attrs_gone x la g w'
          have go0' : Go g g0 (Touch h x) := (Go.refl g (Touch h x)).trans go0 (fun _ h => h) (by
            rintro y (rfl | ⟨a, ha, e⟩)
            · exact .inl (.refl y)
            · rw [kk a ha] at e; exact .inr ⟨x, la, a, .refl x, w, ha, e⟩)
          rcases w'.dicts with d | d
          · rw [d.1]; refine ⟨g0, ?_, go0', k0, fun y ty yx => by have := r0 y (by rw [tyg]; exact ty) yx; rw [tyg] at this; exact this⟩
            have : (table (fun a => (g.nd a).name) la).map (·.2) = la := by simp [table, Function.comp_def]
            simp only [this]; exact e0
          · rw [d.1]; exact ⟨g, rfl, Go.refl _ _, rfl, fun _ _ _ => .inl rfl⟩
      simp only [e0, bnd_ok]
      generalize hg1 : sAttrsNS x none (sAttrs x none g0) = g1
      have F : ∀ y, g1.nd y = if y = x then { g0.nd x with attrs := none, attrsNS := none } else g0.nd y := fun y => by
        rw [← hg1]; simp only [sAttrsNS, sAttrs, upd_nd]; by_cases e : y = x <;> simp [e]
      have ux : Touch h x x := .inl (.refl x)
      have go1 : Go g0 g1 (Touch h x) := ⟨by rw [← hg1]; rfl, fun y => by
        by_cases e : y = x
        · rw [F, if_pos e, e]
        · rw [F, if_neg e], fun y => by
        by_cases e : y = x
        · rw [F, if_pos e, e]; exact .inl rfl
        · rw [F, if_neg e]; exact .inl rfl, fun y hy => by rw [F, if_neg (fun e : y = x => hy (by rw [e]; exact ux))]; rfl⟩
      have go2 := go0.trans go1 (T := Touch h x) (fun _ h => h) (fun _ h => h)
      have kp : ∀ y, y ≠ x → (h.nd y).ty ≠ 2 → State h g y → ((h.nd y).ty = 3 ∧ Bare g1 y) ∨ But (g.nd y) (g1.nd y) := fun y yx ty s => by
        rcases r0 y ty yx with q | ⟨q, q1, q2⟩
        · exact .inr (by rw [F, if_neg yx]; exact q)
        · refine .inl ⟨q, ?_⟩
          have kn : (g.nd y).kids = [] := by
            rcases s with s | s
            · exact s.2.2.2.2.1
            · rw [s.1]; exact T.text y q
          unfold Bare; rw [F, if_neg yx]
          exact ⟨q2.1, q2.2.1, q2.2.2.1, q2.2.2.2, q1.trans kn, fun t => by rw [go0.ty, tyg, q] at t; cases t⟩
      have ow : ∀ y, y ≠ x → ∀ la, Has h y la → ∀ a ∈ la, But (g.nd a) (g1.nd a) := fun y yx la w a ha => by
        have ax : a ≠ x := fun e => t2 (e ▸ (w.attr a ha).1)
        rw [F, if_neg ax]
        rcases (st x (.refl x)).1 with s | ⟨_, s⟩
        · have := (s.2.2.2.2.2 (by rw [tyg]; exact t1)).1
          unfold unlinkAttrs at e0; rw [this] at e0; simp only [Prod.mk.injEq, true_and] at e0; rw [← e0]; rfl
        · obtain ⟨lx, wx, wx', kk⟩ := s t1
          obtain ⟨g0', e0', w0, go0', _, _⟩ := attrs_gone x lx g wx'
          have same : g0' = g0 := by
            unfold unlinkAttrs at e0
            rcases wx'.dicts with d | d
            · rw [d.1] at e0
              have : (table (fun a => (g.nd a).name) lx).map (·.2) = lx := by simp [table, Function.comp_def]
              simp only [this, e0'] at e0; simpa using e0
            · rw [d.1] at e0; simp only [Prod.mk.injEq, true_and] at e0
              rw [d.2.2] at e0'; simp only [each, Prod.mk.injEq, true_and] at e0'; rw [← e0', ← e0]
          rw [← same]
          refine go0'.frame a ?_
          rintro (e | ⟨b, hb, e | e⟩)
          · exact ax e
          · subst e; have := (wx.own a hb).symm.trans (w.own a ha); cases this; exact yx rfl
          · rw [kk b hb] at e; have := (wx.attr b hb).2 a e; rw [(w.attr a ha).1] at this; cases this
      obtain ⟨g', q1, q2, _⟩ := node_ok T n IH x g g1 t2 hr tyg st go2 (fun _ => by rw [F, if_pos rfl]; exact ⟨rfl, rfl⟩) (by rw [F, if_pos rfl]; exact k0)
        (fun y yx ty s => (kp y yx ty s).imp (·.2) id) (fun y yx ty s => by
          rcases kp y yx ty s with q | q
          · exact .inl q.2
          · rcases s with s | ⟨s1, s2⟩
            · exact .inl (s.but q)
            · refine .inr ⟨q.f.2.2.2.2.2.2.2.1.trans s1, fun t => ?_⟩
              obtain ⟨la, w, w', kk⟩ := s2 t
              exact ⟨la, w, w'.go go2 q (ow y yx la w), fun a ha => (ow y yx la w a ha).f.2.2.2.2.2.2.2.1.trans (kk a ha)⟩)
        (fun y yx ty c b z v => by
          by_cases t3 : (h.nd y).ty = 3
          · rw [under_text T t3 v]; exact b
          · have q : But (g.nd y) (g1.nd y) := by
              rcases r0 y ty yx with q | q
              · rw [F, if_neg yx]; exact q
              · exact absurd q.1 t3
            have bz := c (b.back q) z v
            by_cases zx : z = x
            · subst zx
              unfold Bare at bz ⊢; rw [F, if_pos rfl]
              have ex : unlinkAttrs z g = (.ok (), g) := by unfold unlinkAttrs; rw [(bz.2.2.2.2.2 (by rw [tyg]; exact t1)).1]
              rw [ex] at e0; simp only [Prod.mk.injEq, true_and] at e0; rw [← e0]
              exact ⟨bz.1, bz.2.1, bz.2.2.1, bz.2.2.2.1, bz.2.2.2.2.1, fun _ => ⟨rfl, rfl⟩⟩
            · rcases kp z zx (v.ty T ty).1 (.inl bz) with q | q
              · exact q.2
              · exact bz.but q)
      exact ⟨g', q1, q2⟩
    · rw [if_neg (by rw [tyg]; exact t1), if_neg (by rw [tyg]; exact t9)]
      simp only [bnd_ok]
      obtain ⟨g', q1, q2, _⟩ := node_ok T n IH x g g t2 hr tyg st (Go.refl _ _) (fun t => absurd t t1) rfl (fun _ _ _ _ => .inr rfl) (fun _ _ _ s => s) (fun _ _ _ c => c)
      exact ⟨g', q1, q2⟩
/-- `unlink` of a Document whose doctype, if there is one, is among its children -/
theorem unlinkDoc_ok {h : H} {rk : Nat → Nat} (T : WellTree h rk) (n x : Nat) (t9 : (h.nd x).ty = 9) (hr : rk x < n + 1) (dt : ∀ d, (h.nd x).doctype = some d → d ∈ (h.nd x).kids) (st : ∀ y, State h h y ∧ Clos h h y) :
    ∃ g', unlink (n + 1) x h = (.ok (), g') ∧ Cut3 h h g' [x] ∧ (g'.nd x).doctype = none := by
  have t2 : (h.nd x).ty ≠ 2 := by rw [t9]; decide
  have t1 : (h.nd x).ty ≠ 1 := by rw [t9]; decide
  have dty : ∀ (g g' : H) (S : Nat → Prop), Go g g' S → (h.nd x).ty = 9 := fun _ _ _ _ => t9
  unfold unlink
  rw [if_neg t2, if_neg t1, if_pos t9]
  cases hd : (h.nd x).doctype with
  | none =>
    simp only [bnd_ok]
    obtain ⟨g', e, C, D⟩ := node_ok T n (unlink_ok T n) x h h t2 hr (fun _ => rfl) (fun y _ => st y) (Go.refl _ _) (fun t => absurd t t1) rfl (fun _ _ _ _ => .inr rfl) (fun _ _ _ s => s) (fun _ _ _ c => c)
    exact ⟨g', e, C, D.trans hd⟩
  | some d =>
    have dk := dt d hd
    have dd := T.down x d t2 dk
    obtain ⟨g0, e0, C0⟩ := unlink_ok T n d h dd.2.1 dd.2.2 (by omega) (fun _ => rfl) (fun y _ => st y)
    have tk : ∀ k ∈ [d], (h.nd k).ty ≠ 2 := fun k hk => by rw [List.mem_singleton.1 hk]; exact dd.2.1
    simp only [e0, bnd_ok]
    generalize hg1 : (g0.upd x fun x => { x with doctype := none }) = g1
    have F : ∀ y, y ≠ x → g1.nd y = g0.nd y := fun y e => by rw [← hg1, upd_nd, if_neg e]
    have F0 : g1.nd x = { g0.nd x with doctype := none } := by rw [← hg1, upd_nd, if_pos rfl]
    have ux : Touch h x x := .inl (.refl x)
    have go0 : Go h g0 (Touch h x) := (Go.refl h (Touch h x)).trans C0.go (fun _ h => h) (by
      rintro y ⟨k, hk, u | ⟨c, la, a, u, q⟩⟩
      · rw [List.mem_singleton.1 hk] at u; exact .inl (.kid dk u)
      · rw [List.mem_singleton.1 hk] at u; exact .inr ⟨c, la, a, .kid dk u, q⟩)
    have go1 : Go g0 g1 (Touch h x) := ⟨by rw [← hg1]; rfl, fun y => by
      by_cases e : y = x
      · rw [e, F0]
      · rw [F y e], fun y => by
      by_cases e : y = x
      · rw [e, F0]; exact .inl rfl
      · rw [F y e]; exact .inl rfl, fun y hy => by rw [F y (fun e : y = x => hy (by rw [e]; exact ux))]; rfl⟩
    have go2 := go0.trans go1 (T := Touch h x) (fun _ h => h) (fun _ h => h)
    have nx : ¬ ∃ k ∈ [d], Touch h k x := by
      rintro ⟨k, hk, u | ⟨c, la, a, u, w, ha, e⟩⟩
      · rw [List.mem_singleton.1 hk] at u; have := (u.ty T dd.2.1).2; omega
      · rcases e with rfl | e
        · exact t2 (w.attr x ha).1
        · have := (w.attr a ha).2 x e; rw [t9] at this; cases this
    have fx := (C0.go.frame x nx).f
    have B : ∀ y, y ≠ x → (Bare g1 y ↔ Bare g0 y) := fun y e => by unfold Bare; rw [F y e]
    obtain ⟨g', e, C, D⟩ := node_ok T n (unlink_ok T n) x h g1 t2 hr (fun _ => rfl) (fun y _ => st y) go2 (fun t => absurd t t1) (by rw [F0]; exact fx.2.2.2.2.2.2.2.1)
      (fun y yx ty s => by
        rcases C0.keep y ty s with q | q
        · exact .inl ((B y yx).2 q)
        · exact .inr (by rw [F y yx]; exact q))
      (fun y yx ty s => by
        rcases C0.state T tk (fun _ => rfl) ty s with q | ⟨q, q'⟩
        · exact .inl ((B y yx).2 q)
        · refine .inr ⟨by rw [F y yx]; exact q, fun t => ?_⟩
          obtain ⟨la, w, w', kk⟩ := q' t
          have ax : ∀ a ∈ la, a ≠ x := fun a ha e => t2 (e ▸ (w.attr a ha).1)
          exact ⟨la, w, w'.go go1 (by rw [F y yx]; rfl) (fun a ha => by rw [F a (ax a ha)]; rfl), fun a ha => by rw [F a (ax a ha)]; exact kk a ha⟩)
      (fun y yx ty c b z v => by
        have q := C0.clos T tk ty c ((B y yx).1 b) z v
        by_cases zx : z = x
        · subst zx; unfold Bare at q ⊢; rw [F0]; exact q
        · exact (B z zx).2 q)
    exact ⟨g', e, C, by rw [D, F0]⟩
/-- `x.unlink()`, and the end of `with x:`, for a node x that is no Attr, in a tree without cycles: it returns None, and x and every node below it have no parent, no ownerDocument, no siblings, no children, and the Elements no attributes any more. What is neither in the tree nor an attribute of it (or the Text of one) is as before, but for the id caches and counts of ids. So x itself stays in the list of its old parent. A Document has no doctype any more. No node changes its type. -/
def UnlinkLaw : Prop := ∀ (h : H) (rk : Nat → Nat) (n x : Nat), WellTree h rk → (h.nd x).ty ≠ 2 → rk x < n → ((h.nd x).ty = 9 → ∀ d, (h.nd x).doctype = some d → d ∈ (h.nd x).kids) →
  ∃ g, unlink n x h = (.ok (), g) ∧ (∀ et ev tb, nodeExit n x et ev tb h = (.ok (), g)) ∧ g.top = h.top ∧ (∀ y, Under h x y → Bare g y) ∧ (∀ y, ¬ Touch h x y → But (h.nd y) (g.nd y)) ∧ (∀ y, (g.nd y).ty = (h.nd y).ty) ∧
    ((h.nd x).ty = 9 → (g.nd x).doctype = none)
theorem unlinkLaw_proven : UnlinkLaw := by
  intro h rk n x T t2 hr dt
  have st : ∀ y, State h h y ∧ Clos h h y := fun y => ⟨.inr ⟨rfl, fun t => by obtain ⟨la, w⟩ := T.attrs y t; exact ⟨la, w, w, fun _ _ => rfl⟩⟩, fun b z u => by
    cases u with
    | refl => exact b
    | kid hc _ => rw [b.2.2.2.2.1] at hc; cases hc⟩
  obtain ⟨g, e, C, D⟩ : ∃ g, unlink n x h = (.ok (), g) ∧ Cut3 h h g [x] ∧ ((h.nd x).ty = 9 → (g.nd x).doctype = none) := by
    by_cases t9 : (h.nd x).ty = 9
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      obtain ⟨g, e, C, D⟩ := unlinkDoc_ok T m x t9 hr (dt t9) st
      exact ⟨g, e, C, fun _ => D⟩
    · obtain ⟨g, e, C⟩ := unlink_ok T n x h t2 t9 hr (fun _ => rfl) (fun y _ => st y)
      exact ⟨g, e, C, fun t => absurd t t9⟩
  exact ⟨g, e, fun _ _ _ => by unfold nodeExit; rw [e]; rfl, C.go.top, fun y u => C.bare x (.head _) y u, fun y hy => C.go.frame y (fun ⟨k, hk, t⟩ => hy (by rw [List.mem_singleton.1 hk] at t; exact t)), C.go.ty, D⟩

/-! ### `m[name] = text` for an attribute map -/
theorem newAttr_made (h : H) (e : Nat) (q : T) (he : e < h.top) : (match newAttr q none none none h with | (a, h) => (a, h.upd a fun x => { x with doc := (h.nd e).doc })) = (h.top, made h e q none none none []) := by
  unfold newAttr newText alloc made H.sKids H.upd
  simp only [if_true, Prod.mk.injEq, H.mk.injEq, true_and, and_true]
  funext j
  have e1 : e ≠ h.top := by omega
  have e2 : e ≠ h.top + 1 := by omega
  by_cases j1 : j = h.top
  · subst j1; simp [e1, e2]
  · by_cases j2 : j = h.top + 1
    · subst j2; simp
    · simp [j1, j2]
/-- `e.attributes[q] = v` for a text v. If e has an attribute of that name, it is `attr.value = v`. Else e has a new attribute after the others, with name q, no namespace, value v, one Text with v, and the ownerDocument of e; the others are as they were. This is for a q whose pair (None, local name) no other attribute has. -/
def SetTextItemLaw : Prop := ∀ (h : H) (e : Nat) (l : List Nat) (q v : T), Has h e l → Free h e l → Made h e →
  (∀ a ∈ l, (h.nd a).name = q → setItemText e q v h = setValue a v h) ∧
  ((q ∉ l.map fun a => (h.nd a).name) → ((none, some (afterColon q)) ∉ l.map (keyOf h)) → ∃ g, setItemText e q v h = (.ok (), g) ∧ Has g e (l ++ [h.top]) ∧ Fresh h g e q none none none v ∧
    ∀ x < h.top, (g.nd x).name = (h.nd x).name ∧ (g.nd x).data = (h.nd x).data ∧ keyOf g x = keyOf h x)
theorem setTextItemLaw_proven : SetTextItemLaw := by
  intro h e l q v w f m
  obtain ⟨d1, d2⟩ := made_dicts w m
  constructor
  · intro a ha hn
    unfold setItemText; rw [d1, ← hn, dget_mem (fun a => (h.nd a).name) w.names ha]
  · intro n1 n2
    have E := newAttr_made h e q f.elem
    obtain ⟨w1, o⟩ := made_has w f q none none none []
    generalize hm : made h e q none none none [] = m0 at E w1 o
    have t0 : m0.nd h.top = { ty := 2, name := q, data := [], kids := [h.top + 1], doc := (h.nd e).doc } := by rw [← hm]; simp [made]
    have t1 : m0.nd (h.top + 1) = { ty := 3, name := cs "#text", data := [] } := by rw [← hm]; simp [made]
    have ie := (o e f.elem).1
    have M1 : Made m0 e := by unfold Made; rw [ie]; exact m
    have k0 : keyOf m0 h.top = (none, some (afterColon q)) := by unfold keyOf localName; rw [t0]; rfl
    have ne : h.top ≠ e := by have := f.elem; omega
    have old : dget (m0.nd h.top).name (attrsOf m0 e) = none := by
      unfold attrsOf; rw [ie, t0]; have := d1; unfold attrsOf at this; rw [this]; exact dget_none (f := fun a => (h.nd a).name) n1
    obtain ⟨g1, e1, _, W1, _, K1⟩ := (mapSetLaw_proven m0 e l h.top w1 M1).2 (by rw [t0]) (by rw [t0]; intro t ht; simp only [List.mem_singleton] at ht; rw [ht, t1]) (by rw [t0]; intro hh; cases hh)
      (fun b hb _ hk => n2 (by rw [(o b (f.attr b hb).1).2, k0] at hk; rw [← hk]; exact List.mem_map_of_mem hb))
    have fl : (l.filter fun b => (m0.nd b).name ≠ (m0.nd h.top).name) = l := by
      rw [List.filter_eq_self]; intro b hb; rw [(o b (f.attr b hb).1).1, t0]; simp only [ne_eq, decide_not, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
      exact fun hh => n1 (List.mem_map.2 ⟨b, hb, hh⟩)
    rw [fl] at W1
    -- setNamedItem written out, for the fields of the new attribute
    have X : (∀ x, x ≠ e → x ≠ h.top → But (m0.nd x) (g1.nd x)) ∧ But { m0.nd h.top with owner := some e } (g1.nd h.top) := by
      have e2 := e1; unfold setNamedItem at e2
      rw [if_neg (by rw [t0]; exact (by decide : ¬ ((2 : Nat) ≠ 2)))] at e2; simp only [old, bnd_ok, Prod.mk.injEq] at e2
      have e3 := e2.2
      constructor
      · intro x x1 x2; rw [← e3]; have := (clearId_but e ((sAttrsNS e (some (dput (keyOf (sAttrs e (some (dput (m0.nd h.top).name h.top (attrsOf m0 e))) m0) h.top) h.top (attrsNSOf (sAttrs e (some (dput (m0.nd h.top).name h.top (attrsOf m0 e))) m0) e))) (sAttrs e (some (dput (m0.nd h.top).name h.top (attrsOf m0 e))) m0)).upd h.top fun x => { x with owner := some e }) x).1
        simp only [sAttrs, sAttrsNS, upd_nd, if_neg x1, if_neg x2] at this ⊢; exact this
      · rw [← e3]; have := (clearId_but e ((sAttrsNS e (some (dput (keyOf (sAttrs e (some (dput (m0.nd h.top).name h.top (attrsOf m0 e))) m0) h.top) h.top (attrsNSOf (sAttrs e (some (dput (m0.nd h.top).name h.top (attrsOf m0 e))) m0) e))) (sAttrs e (some (dput (m0.nd h.top).name h.top (attrsOf m0 e))) m0)).upd h.top fun x => { x with owner := some e }) h.top).1
        simp only [sAttrs, sAttrsNS, upd_nd, if_neg ne, if_true] at this ⊢; exact this
    have k1 : (g1.nd h.top).kids = [h.top + 1] := X.2.f.2.2.2.2.2.2.2.1.trans (by rw [t0])
    obtain ⟨g2, e2, t2, _, RR⟩ := (setValueLaw_proven g1 h.top v).2 (h.top + 1) [] k1 (by omega)
    have b0 := X.2; rw [t0] at b0
    have b1 := X.1 (h.top + 1) (by have := f.elem; omega) (by omega); rw [t1] at b1
    refine ⟨g2, ?_, W1.same (fun x => ?_) (fun x hx => ?_) (fun a ha hi => ?_), ⟨?_, ?_⟩, fun x hx => ?_⟩
    · unfold setItemText; rw [d1, dget_none (f := fun a => (h.nd a).name) n1]
      have : ∀ (F : Nat → H → R Unit), (match newAttr q none none none h with | (a, h) => F a (h.upd a fun x => { x with doc := (h.nd e).doc })) = F h.top m0 := fun F => by
        have := congrArg (fun p : Nat × H => F p.1 p.2) E; exact this
      have := this fun a h => bnd (setNamedItem e a h) fun _ h => setValue a v h
      simp only [e1, bnd_ok, e2] at this; exact this
    · have := (RR x).2.1.f; exact ⟨this.1, this.2.2.2.2.2.2.1⟩
    · have := (RR x).2.1.f; exact ⟨this.2.1, keyOf_eq this.1 this.2.2.2.2.2.1 this.2.1 this.2.2.2.1, this.2.2.2.2.2.2.2.2.1, this.2.2.2.2.2.2.2.1, this.2.2.2.2.2.2.2.2.2.2.1, this.2.2.2.2.2.2.2.2.2.2.2⟩
    · have := (RR a).2.1.f; rw [this.2.2.2.2.2.2.2.2.2.1] at hi; rw [this.2.2.2.2.2.2.1]; exact W1.idDoc a ha hi
    · have := (RR h.top).2.1; rw [if_pos (.inl rfl)] at this; unfold But at this b0 ⊢; rw [this, b0]; rfl
    · have := (RR (h.top + 1)).2.1; rw [if_pos (.inr rfl)] at this; unfold But at this b1 ⊢; rw [this, b1]
    · have b := (RR x).2.1.f
      rw [if_neg (by omega)] at b
      exact ⟨b.2.1.trans ((K1 x).1.trans (by rw [(o x hx).1])), b.2.2.1.trans ((K1 x).2.1.trans (by rw [(o x hx).1])), (keyOf_eq b.1 b.2.2.2.2.2.1 b.2.1 b.2.2.2.1).trans ((K1 x).2.2.trans (o x hx).2)⟩
end PyLean.TextLibs.Dom
