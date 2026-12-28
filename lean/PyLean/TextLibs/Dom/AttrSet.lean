import PyLean.TextLibs.Dom.AttrLaw

/-! Reading attributes, and putting them into an element -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace PyLean.TextLibs.Dom

open PyLean PyLean.CoreLibs.Cli

/-! ### Reading -/
/-- An attribute of e is found under its name and under its (namespaceURI, localName) by each of the six methods; without one they give the empty text, None and False. Nothing in the heap changes, as these are functions of it. -/
def GetAttrLaw : Prop := ∀ (h : H) (e : Nat) (l : List Nat), Has h e l →
  (∀ a ∈ l, getAttributeNode e (h.nd a).name h = some a ∧ getAttribute e (h.nd a).name h = (h.nd a).data ∧ hasAttribute e (h.nd a).name h = true ∧
    getAttributeNodeNS e (keyOf h a) h = some a ∧ getAttributeNS e (keyOf h a) h = (h.nd a).data ∧ hasAttributeNS e (keyOf h a) h = true) ∧
  (∀ n, n ∉ l.map (fun a => (h.nd a).name) → getAttributeNode e n h = none ∧ getAttribute e n h = [] ∧ hasAttribute e n h = false) ∧
  (∀ k, k ∉ l.map (keyOf h) → getAttributeNodeNS e k h = none ∧ getAttributeNS e k h = [] ∧ hasAttributeNS e k h = false) ∧
  (hasAttributes e h = true ↔ l ≠ [])
theorem getAttr_eq (h : H) (e : Nat) (n : T) : getAttribute e n h = (match getAttributeNode e n h with | some a => (h.nd a).data | none => []) ∧ hasAttribute e n h = (getAttributeNode e n h).isSome := by
  unfold getAttribute hasAttribute getAttributeNode; cases (h.nd e).attrs <;> exact ⟨rfl, rfl⟩
theorem getAttrNS_eq (h : H) (e : Nat) (n : Key) : getAttributeNS e n h = (match getAttributeNodeNS e n h with | some a => (h.nd a).data | none => []) ∧ hasAttributeNS e n h = (getAttributeNodeNS e n h).isSome := by
  unfold getAttributeNS hasAttributeNS getAttributeNodeNS; cases (h.nd e).attrsNS <;> exact ⟨rfl, rfl⟩
theorem getAttrLaw_proven : GetAttrLaw := by
  intro h e l w
  obtain ⟨g1, g2⟩ := get_node w
  refine ⟨fun a ha => ?_, fun n hn => ?_, fun k hk => ?_, ?_⟩
  · have a1 : getAttributeNode e (h.nd a).name h = some a := by rw [g1]; exact dget_mem (fun a => (h.nd a).name) w.names ha
    have a2 : getAttributeNodeNS e (keyOf h a) h = some a := by rw [g2]; exact dget_mem (keyOf h) w.keys ha
    simp [getAttr_eq, getAttrNS_eq, a1, a2]
  · have a1 : getAttributeNode e n h = none := by rw [g1]; exact dget_none _ hn
    simp [getAttr_eq, a1]
  · have a1 : getAttributeNodeNS e k h = none := by rw [g2]; exact dget_none _ hk
    simp [getAttrNS_eq, a1]
  · unfold hasAttributes
    rcases w.dicts with d | ⟨d1, _, d3⟩
    · rw [d.1]; cases l <;> simp [table]
    · simp [d1, d3]

/-! ### `_ensure_attributes` -/
theorem ensure_nd (e : Nat) (h : H) (x : Nat) : (ensure e h).nd x = if x = e ∧ (h.nd e).attrs = none then { h.nd e with attrs := some [], attrsNS := some [] } else h.nd x := by
  unfold ensure
  by_cases h1 : (h.nd e).attrs = none
  · by_cases h2 : x = e
    · subst h2; simp [h1, sAttrs, sAttrsNS, upd_nd]
    · simp [h1, h2, sAttrs, sAttrsNS, upd_nd]
  · simp [h1]
theorem ensure_top (e : Nat) (h : H) : (ensure e h).top = h.top := by unfold ensure; split <;> rfl
theorem same_has {h h' : H} {e : Nat} {l : List Nat} (w : Has h e l) (K : Keeps h h')
    (d : ((h'.nd e).attrs = some (table (fun a => (h.nd a).name) l) ∧ (h'.nd e).attrsNS = some (table (keyOf h) l)) ∨ ((h'.nd e).attrs = none ∧ (h'.nd e).attrsNS = none ∧ l = []))
    (kd : ∀ a ∈ l, (h'.nd a).kids = (h.nd a).kids) (i : ∀ a ∈ l, (h'.nd a).isId = (h.nd a).isId ∧ (h'.nd a).doc = (h.nd a).doc) (dd : Docs h') : Has h' e l := by
  have ke : keyOf h' = keyOf h := funext K.key
  refine ⟨by rw [K.ty]; exact w.ty, ?_, ?_, ?_, ?_, ?_, ?_, dd⟩
  · rw [ke]; simp only [K.name]; exact d
  · simp only [K.name]; exact w.names
  · rw [ke]; exact w.keys
  · intro a ha; rw [K.owner]; exact w.own a ha
  · intro a ha; rw [K.ty, kd a ha]; exact ⟨(w.attr a ha).1, fun t ht => by rw [K.ty]; exact (w.attr a ha).2 t ht⟩
  · intro a ha hi; rw [(i a ha).2]; rw [(i a ha).1] at hi; exact w.idDoc a ha hi
theorem ensure_has {h : H} {e : Nat} {l : List Nat} (w : Has h e l) : Has (ensure e h) e l ∧ Keeps h (ensure e h) ∧ (∀ x, x ≠ e → (ensure e h).nd x = h.nd x) ∧
    ((ensure e h).nd e).attrs = some (table (fun a => (h.nd a).name) l) ∧ ((ensure e h).nd e).attrsNS = some (table (keyOf h) l) := by
  have f : ∀ x, x ≠ e → (ensure e h).nd x = h.nd x := fun x hx => by rw [ensure_nd, if_neg (fun hh => hx hh.1)]
  have a : ∀ x, ((ensure e h).nd x).ty = (h.nd x).ty ∧ ((ensure e h).nd x).name = (h.nd x).name ∧ ((ensure e h).nd x).loc = (h.nd x).loc ∧ ((ensure e h).nd x).ns = (h.nd x).ns ∧
      ((ensure e h).nd x).owner = (h.nd x).owner ∧ ((ensure e h).nd x).data = (h.nd x).data ∧ ((ensure e h).nd x).doc = (h.nd x).doc := by
    intro x; rw [ensure_nd]; split
    · next hh => rw [hh.1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have K : Keeps h (ensure e h) := ⟨fun x => (a x).1, fun x => (a x).2.1, fun x => keyOf_eq (a x).1 (a x).2.2.1 (a x).2.1 (a x).2.2.2.1, fun x => (a x).2.2.2.2.1, fun x => (a x).2.2.2.2.2.1⟩
  have d : ((ensure e h).nd e).attrs = some (table (fun a => (h.nd a).name) l) ∧ ((ensure e h).nd e).attrsNS = some (table (keyOf h) l) := by
    rcases w.dicts with d | ⟨d1, d2, rfl⟩
    · rw [ensure_nd, if_neg (by rw [d.1]; simp)]; exact d
    · rw [ensure_nd, if_pos ⟨rfl, d1⟩]; exact ⟨rfl, rfl⟩
  have ne : ∀ b ∈ l, b ≠ e := fun b hb he => by have := (w.attr b hb).1; rw [he, w.ty] at this; cases this
  refine ⟨same_has w K (.inl d) (fun a ha => by rw [f a (ne a ha)]) (fun a ha => by rw [f a (ne a ha)]; exact ⟨rfl, rfl⟩) ?_, K, f, d⟩
  intro n x hx; rw [(a n).2.2.2.2.2.2] at hx; rw [(a x).1]; exact w.docs n x hx

/-! ### `setAttributeNode` -/
/-- What stays of `l` when the attribute a comes in: the others that have neither its name nor its key -/
def others (h : H) (l : List Nat) (a : Nat) : List Nat := l.filter fun b => b ≠ a ∧ (h.nd b).name ≠ (h.nd a).name ∧ keyOf h b ≠ keyOf h a
/-- Every node but e, a, the attributes that had to go and their Texts is as before. -/
def Quiet (h h' : H) (e a : Nat) (l : List Nat) : Prop := ∀ x, x ≠ e → x ≠ a → (∀ b ∈ l, b ∉ others h l a → x ≠ b ∧ x ∉ (h.nd b).kids) → But (h.nd x) (h'.nd x)
theorem Keeps.trans {a b c : H} (h1 : Keeps a b) (h2 : Keeps b c) : Keeps a c :=
  ⟨fun x => (h2.ty x).trans (h1.ty x), fun x => (h2.name x).trans (h1.name x), fun x => (h2.key x).trans (h1.key x), fun x => (h2.owner x).trans (h1.owner x), fun x => (h2.data x).trans (h1.data x)⟩
theorem Keeps.refl (a : H) : Keeps a a := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- `if old: self.removeAttributeNode(old)` -/
def drop (e : Nat) (o : Option Nat) (h : H) : R Unit := match o with | some o => bnd (removeAttributeNode e (some o) h) fun _ h => (.ok (), h) | none => (.ok (), h)
def cut1 (o : Option Nat) (l : List Nat) : List Nat := l.filter fun b => some b ≠ o
theorem drop_ok {h : H} {e : Nat} {l : List Nat} (w : Has h e l) (d0 : (h.nd e).attrs ≠ none) (o : Option Nat) (ho : ∀ b, o = some b → b ∈ l) :
    ∃ h', drop e o h = (.ok (), h') ∧ Has h' e (cut1 o l) ∧ Keeps h h' ∧ (h'.nd e).attrs ≠ none ∧ h'.top = h.top ∧
      (∀ x, x ≠ e → (∀ b, o = some b → x ≠ b ∧ x ∉ (h.nd b).kids) → But (h.nd x) (h'.nd x)) ∧ (∀ x, ∀ k ∈ (h'.nd x).kids, k ∈ (h.nd x).kids) ∧
      ((h'.nd e).doc = (h.nd e).doc) ∧ (∀ x, (h.nd x).ty = 2 → (h'.nd x).isId = true → (h.nd x).isId = true ∧ (h'.nd x).doc = (h.nd x).doc) := by
  cases o with
  | none =>
    have c0 : cut1 none l = l := by unfold cut1; rw [List.filter_eq_self]; simp
    exact ⟨h, rfl, by rw [c0]; exact w, .refl _, d0, rfl, fun _ _ _ => rfl, fun _ _ h => h, rfl, fun _ _ h => ⟨h, rfl⟩⟩
  | some o =>
    have hm := ho o rfl
    obtain ⟨h', e1, L, d1, d2⟩ := removeAttr_ok w hm
    obtain ⟨w', K⟩ := left_has w hm L d1 d2
    have ec : cut1 (some o) l = l.erase o := by
      unfold cut1; rw [(nodup_of_map _ w.names).erase_eq_filter]; apply List.filter_congr; intro x _; simp [bne, decide_not]; rfl
    have ho2 := w.attr o hm
    have tcase : ∀ x, x = o ∨ x = e ∨ x ∈ (h.nd o).kids ∨ (x ≠ e ∧ x ≠ o ∧ x ∉ (h.nd o).kids) := fun x => by
      by_cases x1 : x = o; · exact .inl x1
      by_cases x2 : x = e; · exact .inr (.inl x2)
      by_cases x3 : x ∈ (h.nd o).kids; · exact .inr (.inr (.inl x3))
      exact .inr (.inr (.inr ⟨x2, x1, x3⟩))
    refine ⟨h', by unfold drop; simp only [e1, bnd_ok], by rw [ec]; exact w', K, by rw [d1]; simp, L.top, fun x x1 x2 => L.other x x1 (x2 o rfl).1 (x2 o rfl).2, ?_, ?_, ?_⟩
    · intro x k hk
      rcases tcase x with rfl | rfl | x3 | ⟨x1, x2, x3⟩
      · rw [L.attr] at hk; cases hk
      · rw [L.elem] at hk; exact hk
      · rw [L.text x x3] at hk; exact hk
      · rw [L.other x x1 x2 x3] at hk; exact hk
    · rw [L.elem]
    · intro x t2 hi
      rcases tcase x with rfl | rfl | x3 | ⟨x1, x2, x3⟩
      · rw [L.attr] at hi; cases hi
      · rw [L.elem] at hi ⊢; exact ⟨hi, rfl⟩
      · have := ho2.2 x x3; rw [t2] at this; cases this
      · rw [L.other x x1 x2 x3] at hi ⊢; exact ⟨hi, rfl⟩

/-- `setAttributeNode(a)` (and `setAttributeNodeNS`, the same function): an attribute that another element owns is refused and nothing changes. Else e has the old attributes without those of the same name or the same key, and then a; the result is another one that had the name, or None, also when one that had the key had to go. Those that left keep their data and their ownerElement and lose their Text. -/
def SetNodeLaw : Prop := ∀ (h : H) (e a : Nat) (l : List Nat), Has h e l → (h.nd a).ty = 2 → (∀ t ∈ (h.nd a).kids, (h.nd t).ty = 3) → ((h.nd a).isId = true → (h.nd a).doc ≠ none) →
  ((h.nd a).owner ≠ none → (h.nd a).owner ≠ some e → setAttributeNode e a h = (.error (err "InuseAttributeErr" "attribute node already owned"), h)) ∧
  ((h.nd a).owner = none ∨ (h.nd a).owner = some e → ∃ h' r, setAttributeNode e a h = (.ok r, h') ∧ Has h' e (others h l a ++ [a]) ∧
    r = ((l.filter (· ≠ a)).find? fun b => (h.nd b).name = (h.nd a).name) ∧
    (∀ x, (h'.nd x).name = (h.nd x).name ∧ keyOf h' x = keyOf h x ∧ (h'.nd x).data = (h.nd x).data ∧ (h'.nd x).owner = (if x = a then some e else (h.nd x).owner) ∧ (h'.nd x).ty = (h.nd x).ty ∧ (x = e → (h'.nd x).doc = (h.nd x).doc)) ∧
    (∀ x, x ≠ e → x ≠ a → (∀ b ∈ l, b ∉ others h l a → x ≠ b ∧ x ∉ (h.nd b).kids) → But (h.nd x) (h'.nd x)) ∧
    (a ∉ l → a ≠ e → (∀ b ∈ l, a ∉ (h.nd b).kids) → But { h.nd a with owner := some e } (h'.nd a)))

theorem setNode_eq (e a : Nat) (h : H) (h1 : (h.nd a).owner = none ∨ (h.nd a).owner = some e) : setAttributeNode e a h =
    bnd (drop e (dget (h.nd a).name (attrsOf (ensure e h) e)) (ensure e h)) fun _ h2 =>
    bnd (if dget (keyOf h2 a) (attrsNSOf h2 e) ≠ none ∧ dget (keyOf h2 a) (attrsNSOf h2 e) ≠ dget (h.nd a).name (attrsOf (ensure e h) e) then drop e (dget (keyOf h2 a) (attrsNSOf h2 e)) h2 else (.ok (), h2)) fun _ h3 =>
    if dget (h.nd a).name (attrsOf (ensure e h) e) ≠ some a then (.ok (dget (h.nd a).name (attrsOf (ensure e h) e)), putAttr e a h3)
    else if dget (keyOf h2 a) (attrsNSOf h2 e) ≠ some a then (.ok (dget (keyOf h2 a) (attrsNSOf h2 e)), putAttr e a h3) else (.ok none, putAttr e a h3) := by
  unfold setAttributeNode
  rw [if_neg (by rcases h1 with h1 | h1 <;> simp [h1])]
  have nm : ((ensure e h).nd a).name = (h.nd a).name := by rw [ensure_nd]; split <;> simp_all
  simp only [nm]
  congr 1
  · funext _ h2
    congr 1
    split
    · next hh =>
      cases hd : dget (keyOf h2 a) (attrsNSOf h2 e) with
      | none => exact absurd hd hh.1
      | some o => rfl
    · rfl

theorem putAttr_nd (e a : Nat) (h : H) (h0 : (h.nd e).attrs ≠ none) (ae : a ≠ e) :
    (∀ x, x ≠ e → x ≠ a → But (h.nd x) ((putAttr e a h).nd x)) ∧ But { h.nd a with owner := some e } ((putAttr e a h).nd a) ∧
    But { h.nd e with attrs := some (dput (h.nd a).name a (attrsOf h e)), attrsNS := some (dput (keyOf h a) a (attrsNSOf h e)) } ((putAttr e a h).nd e) := by
  have b := fun x => (clearId_but e h x).1
  have a0 : ((clearId e h).nd e).attrs ≠ none := by rw [b e]; exact h0
  have E : ensure e (clearId e h) = clearId e h := by unfold ensure; rw [if_neg a0]
  have k : keyOf (sAttrs e (some (dput ((clearId e h).nd a).name a (attrsOf (clearId e h) e))) (clearId e h)) a = keyOf h a := by
    apply keyOf_eq <;> simp only [sAttrs, upd_nd, if_neg ae] <;> rw [b a]
  have ea := Ne.symm ae
  have o1 : attrsOf (clearId e h) e = attrsOf h e := by unfold attrsOf; rw [b e]
  have o2 : ∀ v, attrsNSOf (sAttrs e v (clearId e h)) e = attrsNSOf h e := fun v => by unfold attrsNSOf; simp only [sAttrs, upd_nd, if_true]; rw [b e]
  have n1 : ((clearId e h).nd a).name = (h.nd a).name := by rw [b a]
  unfold putAttr
  simp only [E, k, o2]
  rw [o1, n1]
  refine ⟨fun x x1 x2 => ?_, ?_, ?_⟩
  · simp only [sAttrs, sAttrsNS, upd_nd, if_neg x1, if_neg x2]; exact b x
  · simp only [sAttrs, sAttrsNS, upd_nd, if_neg ae, if_true]; rw [b a]; rfl
  · simp only [sAttrs, sAttrsNS, upd_nd, if_neg ea, if_true]; rw [b e]; rfl

theorem find_eq_dget {κ : Type} [DecidableEq κ] (f : Nat → κ) (l : List Nat) (k : κ) : dget k (table f l) = l.find? fun b => f b = k := by
  induction l with
  | nil => rfl
  | cons x r ih =>
    simp only [table, List.map_cons, dget, List.find?_cons]
    by_cases e : f x = k
    · simp [e]
    · simp [e]; exact ih

theorem setNodeLaw_proven : SetNodeLaw := by
  intro h e a l w ta tk hi
  refine ⟨fun h1 h2 => by unfold setAttributeNode; rw [if_pos ⟨h1, h2⟩], fun h1 => ?_⟩
  have ae : a ≠ e := by rintro rfl; rw [w.ty] at ta; cases ta
  obtain ⟨w1, K1, f1, d1, d2⟩ := ensure_has w
  rw [setNode_eq e a h h1]
  have o1e : dget (h.nd a).name (attrsOf (ensure e h) e) = l.find? fun b => (h.nd b).name = (h.nd a).name := by
    unfold attrsOf; rw [d1]; exact find_eq_dget _ _ _
  rw [o1e]
  generalize ho1 : (l.find? fun b => decide ((h.nd b).name = (h.nd a).name)) = o1
  have m1 : ∀ b, o1 = some b → b ∈ l ∧ (h.nd b).name = (h.nd a).name := fun b hb => by
    rw [hb] at ho1; exact ⟨List.mem_of_find?_eq_some ho1, by simpa using List.find?_some ho1⟩
  have m1' : ∀ b ∈ l, (h.nd b).name = (h.nd a).name → o1 = some b := fun b hb he => by
    rw [← ho1, ← find_eq_dget (fun b => (h.nd b).name), ← he]; exact dget_mem (fun b => (h.nd b).name) w.names hb
  obtain ⟨h2, e2, w2, K2, n2, _, q2, kk2, dd2, i2⟩ := drop_ok w1 (by rw [d1]; simp) o1 (fun b hb => (m1 b hb).1)
  rw [e2, bnd_ok]
  have K12 := K1.trans K2
  have ke2 : keyOf h2 = keyOf h := funext K12.key
  have o2e : dget (keyOf h2 a) (attrsNSOf h2 e) = (cut1 o1 l).find? fun b => keyOf h b = keyOf h a := by
    unfold attrsNSOf
    rcases w2.dicts with d | d
    · rw [d.2, ke2]; exact find_eq_dget _ _ _
    · exact absurd d.1 n2
  rw [o2e]
  generalize ho2 : ((cut1 o1 l).find? fun b => decide (keyOf h b = keyOf h a)) = o2
  have m2 : ∀ b, o2 = some b → b ∈ cut1 o1 l ∧ keyOf h b = keyOf h a := fun b hb => by
    rw [hb] at ho2; exact ⟨List.mem_of_find?_eq_some ho2, by simpa using List.find?_some ho2⟩
  have hc : ∀ b, b ∈ cut1 o1 l ↔ b ∈ l ∧ some b ≠ o1 := fun b => by simp [cut1]
  have kn : ((cut1 o1 l).map (keyOf h)).Nodup := w.keys.sublist ((List.filter_sublist).map _)
  have m2' : ∀ b ∈ cut1 o1 l, keyOf h b = keyOf h a → o2 = some b := fun b hb he => by
    rw [← ho2, ← find_eq_dget (keyOf h), ← he]; exact dget_mem (keyOf h) kn hb
  have same : (if o2 ≠ none ∧ o2 ≠ o1 then drop e o2 h2 else (.ok (), h2)) = drop e o2 h2 := by
    cases ho : o2 with
    | none => rw [if_neg (by simp)]; rfl
    | some b => rw [if_pos ⟨by simp, ((hc b).1 (m2 b ho).1).2⟩]
  rw [same]
  obtain ⟨h3, e3, w3, K3, n3, _, q3, kk3, dd3, i3⟩ := drop_ok w2 n2 o2 (fun b hb => (m2 b hb).1)
  rw [e3, bnd_ok]
  have K := K12.trans K3
  have ke3 : keyOf h3 = keyOf h := funext K.key
  have la : cut1 o2 (cut1 o1 l) = others h l a := by
    unfold cut1 others
    rw [List.filter_filter]
    apply List.filter_congr
    intro b hb
    have x1 : o1 = some b ↔ (h.nd b).name = (h.nd a).name := ⟨fun hh => (m1 b hh).2, m1' b hb⟩
    by_cases y1 : o1 = some b
    · have := x1.1 y1; simp [y1, this]
    · have z1 : (h.nd b).name ≠ (h.nd a).name := fun hh => y1 (x1.2 hh)
      have hb1 : b ∈ cut1 o1 l := (hc b).2 ⟨hb, fun hh => y1 hh.symm⟩
      have x2 : o2 = some b ↔ keyOf h b = keyOf h a := ⟨fun hh => (m2 b hh).2, m2' b hb1⟩
      have z2 : b ≠ a := by rintro rfl; exact z1 rfl
      by_cases y2 : o2 = some b
      · have := x2.1 y2; simp [y2, this]
      · have z3 : keyOf h b ≠ keyOf h a := fun hh => y2 (x2.2 hh)
        simp [Ne.symm y1, Ne.symm y2, z1, z2, z3]
  rw [la] at w3
  obtain ⟨p1, p2, p3⟩ := putAttr_nd e a h3 n3 ae
  have na : a ∉ others h l a := by simp [others]
  have D : (h3.nd e).attrs = some (table (fun b => (h3.nd b).name) (others h l a)) ∧ (h3.nd e).attrsNS = some (table (keyOf h3) (others h l a)) := by
    rcases w3.dicts with d | d
    · exact d
    · exact absurd d.1 n3
  have nn : (h3.nd a).name ∉ (others h l a).map fun b => (h3.nd b).name := by
    simp only [K.name, List.mem_map, not_exists, not_and]; intro b hb; exact (by simpa [others] using hb : b ∈ l ∧ b ≠ a ∧ _ ∧ _).2.2.1
  have nk : keyOf h3 a ∉ (others h l a).map (keyOf h3) := by
    rw [ke3]; simp only [List.mem_map, not_exists, not_and]; intro b hb; exact (by simpa [others] using hb : b ∈ l ∧ b ≠ a ∧ _ ∧ _).2.2.2
  have fin : ∀ x, ((putAttr e a h3).nd x).ty = (h3.nd x).ty ∧ ((putAttr e a h3).nd x).name = (h3.nd x).name ∧ ((putAttr e a h3).nd x).loc = (h3.nd x).loc ∧ ((putAttr e a h3).nd x).ns = (h3.nd x).ns ∧
      ((putAttr e a h3).nd x).owner = (if x = a then some e else (h3.nd x).owner) ∧ ((putAttr e a h3).nd x).data = (h3.nd x).data ∧ ((putAttr e a h3).nd x).doc = (h3.nd x).doc ∧ ((putAttr e a h3).nd x).kids = (h3.nd x).kids ∧ ((putAttr e a h3).nd x).isId = (h3.nd x).isId := by
    intro x
    by_cases x1 : x = a
    · subst x1; rw [p2]; simp
    · by_cases x2 : x = e
      · subst x2; rw [p3]; simp [x1]
      · rw [p1 x x2 x1]; simp [x1]
  have keF : ∀ x, keyOf (putAttr e a h3) x = keyOf h3 x := fun x => keyOf_eq (fin x).1 (fin x).2.2.1 (fin x).2.1 (fin x).2.2.2.1
  have keF' : keyOf (putAttr e a h3) = keyOf h3 := funext keF
  have ty3 : ∀ x, ((putAttr e a h3).nd x).ty = (h.nd x).ty := fun x => by rw [(fin x).1, K.ty]
  have W : Has (putAttr e a h3) e (others h l a ++ [a]) := by
    refine ⟨by rw [ty3]; exact w.ty, .inl ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [(fin _).2.1]; rw [p3]; simp only [attrsOf, D.1, Option.getD_some]; congr 1; exact dput_new (fun b => (h3.nd b).name) nn
    · rw [keF', p3]; simp only [attrsNSOf, D.2, Option.getD_some]; congr 1; exact dput_new (keyOf h3) nk
    · simp only [(fin _).2.1, List.map_append, List.map_cons, List.map_nil]
      rw [List.nodup_append]; exact ⟨w3.names, by simp, by rintro x hx y hy rfl; simp only [List.mem_singleton] at hy; exact nn (hy ▸ hx)⟩
    · rw [keF']; simp only [List.map_append, List.map_cons, List.map_nil]
      rw [List.nodup_append]; exact ⟨w3.keys, by simp, by rintro x hx y hy rfl; simp only [List.mem_singleton] at hy; exact nk (hy ▸ hx)⟩
    · intro b hb; rw [(fin b).2.2.2.2.1]; split
      · rfl
      · next hh => exact w3.own b (by simpa [hh] using hb)
    · intro b hb
      by_cases hba : b = a
      · subst hba; refine ⟨by rw [ty3]; exact ta, fun t ht => ?_⟩
        rw [(fin b).2.2.2.2.2.2.2.1] at ht
        have := kk2 _ _ (kk3 _ _ ht)
        rw [f1 b ae] at this; rw [ty3]; exact tk t this
      · have hb' : b ∈ others h l a := by simpa [hba] using hb
        refine ⟨by rw [(fin b).1]; exact (w3.attr b hb').1, fun t ht => ?_⟩
        rw [(fin b).2.2.2.2.2.2.2.1] at ht; rw [(fin t).1]; exact (w3.attr b hb').2 t ht
    · intro b hb hib
      rw [(fin b).2.2.2.2.2.2.2.2] at hib; rw [(fin b).2.2.2.2.2.2.1]
      by_cases hba : b = a
      · subst hba
        obtain ⟨j1, j2⟩ := i3 b (by rw [K12.ty]; exact ta) hib
        obtain ⟨j3, j4⟩ := i2 b (by rw [K1.ty]; exact ta) j1
        rw [f1 b ae] at j3 j4
        rw [j2, j4]; exact hi j3
      · exact w3.idDoc b (by simpa [hba] using hb) hib
    · intro n d hd; rw [(fin n).2.2.2.2.2.2.1] at hd; rw [(fin d).1]; exact w3.docs n d hd
  have R : (if o1 ≠ some a then ((.ok o1, putAttr e a h3) : R (Option Nat)) else if o2 ≠ some a then (.ok o2, putAttr e a h3) else (.ok none, putAttr e a h3)) =
      (.ok ((l.filter (· ≠ a)).find? fun b => (h.nd b).name = (h.nd a).name), putAttr e a h3) := by
    by_cases al : a ∈ l
    · have h1a := m1' a al rfl
      have u1 : ((l.filter (· ≠ a)).find? fun b => (h.nd b).name = (h.nd a).name) = none := by
        rw [List.find?_eq_none]; intro b hb hh
        have hb' : b ∈ l ∧ b ≠ a := by simpa using hb
        have := m1' b hb'.1 (by simpa using hh); rw [h1a] at this; exact hb'.2 (Option.some.inj this).symm
      have u3 : o2 = none := by
        cases ho : o2 with
        | none => rfl
        | some b =>
          have x0 := (hc b).1 (m2 b ho).1
          have x1 := dget_mem (keyOf h) w.keys x0.1
          rw [(m2 b ho).2, dget_mem (keyOf h) w.keys al] at x1
          exact absurd (by rw [h1a, Option.some.inj x1]) x0.2
      rw [u1, h1a, u3]; simp
    · have fa : l.filter (· ≠ a) = l := by rw [List.filter_eq_self]; intro b hb; simp; rintro rfl; exact al hb
      rw [fa, ho1]
      have h1a : o1 ≠ some a := fun hh => al (m1 a hh).1
      rw [if_pos h1a]
  rw [R]
  refine ⟨_, _, rfl, W, rfl, fun x => ⟨by rw [(fin x).2.1, K.name], by rw [keF, K.key], by rw [(fin x).2.2.2.2.2.1, K.data], by rw [(fin x).2.2.2.2.1, K.owner], ty3 x, fun hx => by
    subst hx; rw [(fin x).2.2.2.2.2.2.1, dd3, dd2, ensure_nd]; split
    · rfl
    · rfl⟩, ?_, ?_⟩
  · intro x x1 x2 hx
    refine .trans ?_ (p1 x x1 x2)
    have g1 : ∀ b, o1 = some b → x ≠ b ∧ x ∉ (h.nd b).kids := fun b hb => hx b (m1 b hb).1 (by simp [others, (m1 b hb).2])
    have g2 : ∀ b, o2 = some b → x ≠ b ∧ x ∉ (h.nd b).kids := fun b hb => hx b ((hc b).1 (m2 b hb).1).1 (by simp [others, (m2 b hb).2])
    have lift : ∀ b ∈ l, ∀ k ∈ ((ensure e h).nd b).kids, k ∈ (h.nd b).kids := fun b hb k hk => by
      rw [f1 b (fun hh => by have := (w.attr b hb).1; rw [hh, w.ty] at this; cases this)] at hk; exact hk
    have s1 := q2 x x1 fun b hb => ⟨(g1 b hb).1, fun hh => (g1 b hb).2 (lift b (m1 b hb).1 _ hh)⟩
    have s2 := q3 x x1 fun b hb => ⟨(g2 b hb).1, fun hh => (g2 b hb).2 (lift b ((hc b).1 (m2 b hb).1).1 _ (kk2 _ _ hh))⟩
    rw [f1 x x1] at s1; exact s1.trans s2
  · intro al _ hk
    have g : ∀ o : Option Nat, (∀ b, o = some b → b ∈ l) → ∀ b, o = some b → a ≠ b ∧ a ∉ ((ensure e h).nd b).kids := fun o ho b hb =>
      ⟨by rintro rfl; exact al (ho _ hb), by
        rw [f1 b (fun hh => by have := (w.attr b (ho b hb)).1; rw [hh, w.ty] at this; cases this)]; exact hk b (ho b hb)⟩
    have s1 := q2 a ae (g o1 fun b hb => (m1 b hb).1)
    have s2 := q3 a ae fun b hb => ⟨(g o2 (fun b hb => ((hc b).1 (m2 b hb).1).1) b hb).1, fun hh => (g o2 (fun b hb => ((hc b).1 (m2 b hb).1).1) b hb).2 (kk2 _ _ hh)⟩
    rw [f1 a ae] at s1
    have s := s1.trans s2
    unfold But at s p2 ⊢; rw [p2, s]
end PyLean.TextLibs.Dom
